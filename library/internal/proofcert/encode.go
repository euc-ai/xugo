// Package proofcert serializes the reachable inference DAG of a set of
// section certificates and a final theorem. A file contains instructions
// for the kernel, never a way to construct a ThmCert without a rule.
package proofcert

import (
	"cmp"
	"encoding/binary"
	"fmt"
	"slices"

	"github.com/euc-ai/xugo/core"
)

const Magic = "XUGOPF\x01"

// All IDs start at one. Both tables are in postorder, so decoding is a
// forward pass and cannot resolve a cycle or a forward reference.
type packet []byte

func (p *packet) put(xs ...int) {
	for _, x := range xs {
		*p = binary.AppendUvarint(*p, uint64(x))
	}
}
func (p *packet) str(s string) { p.put(len(s)); *p = append(*p, s...) }

type encoder struct {
	nodes, steps packet
	seen         map[any]int
	structural   map[string]int
	proved       map[core.Derivation]int // A shared derivation is visited once.
	rules        map[string]int          // Equal instructions share one wire ID.
}

// Types and terms share one postorder table, with structural interning.
func (w *encoder) node(obj any) int {
	if n, ok := w.seen[obj]; ok {
		return n
	}
	var r packet
	switch x := obj.(type) {
	case core.VarType:
		r.put(1)
		r.str(string(x.Name()))
	case core.CompositeType:
		r.put(2)
		r.str(string(x.Meta().Name()))
		r.put(x.Meta().Arity())
		for i := range x.Meta().Arity() {
			r.put(w.node(x.SubType(i)))
		}
	case core.VarTerm:
		r.put(3)
		r.str(string(x.Name()))
		r.put(w.node(x.Type()))
	case core.ConstTerm:
		r.put(4)
		r.str(string(x.Name()))
		r.put(w.node(x.Type()))
	case core.AppliedTerm:
		r.put(5, w.node(x.Fun()), w.node(x.Arg()))
	case core.AbsTerm:
		r.put(6, w.node(x.Var()), w.node(x.Body()))
	default:
		panic("bad node")
	}
	id, ok := w.structural[string(r)]
	if !ok {
		id = len(w.structural) + 1
		w.structural[string(r)] = id
		w.nodes = append(w.nodes, r...)
	}
	w.seen[obj] = id
	return id
}

// Inspect supplies private substitution slices. Sort them before assigning
// node IDs, keeping the first binding of each variable first as in the kernel.
func (w *encoder) rule(d core.Derivation) int {
	if id, ok := w.proved[d]; ok {
		return id
	}
	if d.IsZero() {
		panic("proofcert: missing derivation (recording off or TestThm)")
	}
	op, left, right, arg := d.Inspect()
	var a, b int
	if !left.IsZero() {
		a = w.rule(left)
	}
	if !right.IsZero() {
		b = w.rule(right)
	}
	start := len(w.steps)
	w.steps.put(int(op))
	switch op {
	case core.RuleRefl, core.RuleAssume, core.RuleBeta, core.RuleEta, core.RuleSelect:
		w.steps.put(w.node(arg))
	case core.RuleApply, core.RuleEqMP, core.RuleDeduct, core.RuleDeriveTrans, core.RuleEqTrans:
		w.steps.put(a, b)
	case core.RuleLeftApply, core.RuleRightApply, core.RuleAbs:
		w.steps.put(a, w.node(arg))
	case core.RuleTypeInst:
		subst := arg.([]core.TypeSubst)
		slices.SortStableFunc(subst, func(x, y core.TypeSubst) int {
			return x.VarType.CompareVar(y.VarType)
		})
		w.steps.put(a, len(subst))
		for _, x := range subst {
			w.steps.put(w.node(x.VarType), w.node(x.HolType))
		}
	case core.RuleTermInst:
		subst := arg.([]core.TermSubst)
		slices.SortStableFunc(subst, func(x, y core.TermSubst) int {
			if c := cmp.Compare(x.VarTerm.Name(), y.VarTerm.Name()); c != 0 {
				return c
			}
			return x.VarTerm.Type().Compare(y.VarTerm.Type())
		})
		w.steps.put(a, len(subst))
		for _, x := range subst {
			w.steps.put(w.node(x.VarTerm), w.node(x.Term))
		}
	case core.RuleEqSym:
		w.steps.put(a)
	case core.RuleTypeAbs, core.RuleTypeRep:
		w.steps.put(a)
		w.steps.str(string(arg.(core.ConstTermMeta).Name()))
	case core.RuleDefinition:
		w.steps.str(string(arg.(core.ConstTermMeta).Name()))
	case core.RuleAxiom, core.RuleBoundary:
		p := arg.(core.Prop)
		if p.NumHyps() != 0 {
			panic("proofcert: imported statement has hypotheses")
		}
		w.steps.put(w.node(p.Conclusion()))
	default:
		panic("proofcert: unknown rule")
	}
	// The premise and term IDs are already interned. The instruction bytes
	// identify the whole derivation, independent of sharing in the prover.
	key := w.steps[start:]
	id, ok := w.rules[string(key)]
	if ok {
		w.steps = w.steps[:start]
	} else {
		id = len(w.rules) + 1
		w.rules[string(key)] = id
	}
	w.proved[d] = id
	return id
}

// Encode requires a recording process and realized roots. The last
// certificate must be the theorem named by the member.
func Encode(member string, roots []core.ThmCert) []byte {
	if len(roots) == 0 {
		panic("proofcert: no roots")
	}
	w := encoder{
		seen:       make(map[any]int),
		structural: make(map[string]int),
		proved:     make(map[core.Derivation]int),
		rules:      make(map[string]int),
	}
	var end packet
	end.put(len(roots))
	for _, c := range roots {
		end.put(w.rule(c.Derivation()))
	}
	out := packet(Magic)
	out.str(member)
	out.put(len(w.structural), len(w.rules))
	out = append(out, w.nodes...)
	out = append(out, w.steps...)
	return append(out, end...)
}

// Compare checks the recording against its source, including the door
// each assumption came through. Assumption IDs are local to a process.
func Compare(want, got []core.ThmCert) error {
	if len(want) != len(got) {
		return fmt.Errorf("got %d roots, want %d", len(got), len(want))
	}
	for i, c := range got {
		a, b := want[i].Assumes(), c.Assumes()
		if !want[i].AlphaEquals(c) || len(a) != len(b) {
			return fmt.Errorf("root %d differs from source", i)
		}
		for _, x := range a {
			found := false
			for _, y := range b {
				if x.Door == y.Door && x.Statement.AlphaEquals(y.Statement) {
					found = true
					break
				}
			}
			if !found {
				return fmt.Errorf("assumption of root %d differs from source", i)
			}
		}
	}
	return nil
}
