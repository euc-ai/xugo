package proofcert

import (
	"encoding/binary"
	"fmt"

	"github.com/euc-ai/xugo/core"
)

// Resolve supplies a dependency from the caller's current trust frontier.
// An absent proof or a statement mismatch is a failed import.
type Resolve func(core.Prop, core.AssumptionDoor) core.ThmCert

func (p *packet) get() int {
	x, n := binary.Uvarint(*p)
	if n <= 0 || x > uint64(^uint(0)>>1) {
		panic("invalid integer")
	}
	*p = (*p)[n:]
	return int(x)
}

// Every element needs at least one byte. Check lengths before allocating.
func (p *packet) count() int {
	n := p.get()
	if n > len(*p) {
		panic("impossible length")
	}
	return n
}
func (p *packet) name() string {
	n := p.count()
	v := string((*p)[:n])
	*p = (*p)[n:]
	return v
}
func (p *packet) symbol() core.ConstTermMeta {
	name := core.TermName(p.name())
	m, ok := core.DefinedConstant(name)
	if !ok {
		panic(fmt.Sprintf("undefined constant %q", name))
	}
	return m
}

// Replay reads a file already authenticated against the source audit.
// Malformed instructions and rejected kernel applications invalidate the
// whole input. No partially verified result leaves this boundary.
func Replay(data []byte, member string, resolve Resolve) (roots []core.ThmCert, err error) {
	p := packet(data)
	defer func() {
		if r := recover(); r != nil {
			roots = nil
			err = fmt.Errorf("proofcert: %s at byte %d: %v", member, len(data)-len(p), r)
		}
	}()
	if len(p) < len(Magic) || string(p[:len(Magic)]) != Magic {
		return nil, fmt.Errorf("invalid proof format")
	}
	p = p[len(Magic):]
	if p.name() != member {
		return nil, fmt.Errorf("proof is not for %s", member)
	}
	n, m := p.count(), p.count()
	nodes := make([]any, 1, min(n, 4096)+1)
	ty := func() core.HolType { return nodes[p.get()].(core.HolType) }
	tm := func() core.Term { return nodes[p.get()].(core.Term) }
	for range n {
		var node any
		switch p.get() {
		case 1:
			node = core.MakeVarType(p.name())
		case 2:
			name := p.name()
			ts := make([]core.HolType, p.count())
			for i := range ts {
				ts[i] = ty()
			}
			node = core.MakeCompositeType(core.MakeMetaType(name, len(ts)), ts...)
		case 3:
			node = core.DerivationVar(p.name(), ty())
		case 4:
			node = core.MakeConstTerm(p.symbol(), ty())
		case 5:
			node = core.Apply(tm(), tm())
		case 6:
			node = core.Abs(tm().(core.VarTerm), tm())
		default:
			panic("unknown node")
		}
		nodes = append(nodes, node)
	}
	proved := make([]core.ThmCert, 1, min(m, 4096)+1)
	premise := func() core.ThmCert {
		i := p.get()
		if i == 0 || i >= len(proved) {
			panic("invalid premise")
		}
		return proved[i]
	}
	for range m {
		var q core.Prop
		op := core.InferenceRule(p.get())
		switch op {
		case core.RuleRefl:
			q = core.Refl(tm())
		case core.RuleAssume:
			q = core.Assume(tm())
		case core.RuleBeta:
			q = core.Beta(tm().(core.AppliedTerm))
		case core.RuleEta:
			q = core.Eta(tm().(core.AppliedTerm))
		case core.RuleSelect:
			q = core.Select(tm().(core.AppliedTerm))
		case core.RuleApply:
			q = core.PropApply(premise(), premise())
		case core.RuleLeftApply:
			a := premise()
			q = core.PropLeftApply(tm(), a)
		case core.RuleRightApply:
			q = core.PropRightApply(premise(), tm())
		case core.RuleAbs:
			a := premise()
			q = core.PropAbs(tm().(core.VarTerm), a)
		case core.RuleEqMP:
			q = core.EqMP(premise(), premise())
		case core.RuleDeduct:
			q = core.Deduct(premise(), premise())
		case core.RuleTypeInst:
			a := premise()
			subst := make([]core.TypeSubst, p.count())
			for j := range subst {
				subst[j] = core.MakeTypeSubst(ty().(core.VarType), ty())
			}
			q = core.PropTypeInst(a, subst...)
		case core.RuleTermInst:
			a := premise()
			subst := make([]core.TermSubst, p.count())
			for j := range subst {
				subst[j] = core.MakeTermSubst(tm().(core.VarTerm), tm())
			}
			q = core.PropTermInst(a, subst...)
		case core.RuleDeriveTrans:
			q = core.DeriveTrans(premise(), premise())
		case core.RuleEqTrans:
			q = core.EqTrans(premise(), premise())
		case core.RuleEqSym:
			q = core.EqSym(premise())
		case core.RuleTypeAbs, core.RuleTypeRep:
			a := premise()
			l, r := p.symbol().TypeDefExpand(a)
			if op == core.RuleTypeAbs {
				q = l
			} else {
				q = r
			}
		case core.RuleDefinition:
			q = p.symbol().DefThm()
		case core.RuleAxiom, core.RuleBoundary:
			want := core.MakeProp(tm())
			door := core.BoundaryDoor
			if op == core.RuleAxiom {
				door = core.AxiomDoor
			}
			got := resolve(want, door)
			if got.IsZero() || !got.AlphaEquals(want) {
				panic("invalid import")
			}
			assumptions := got.Assumes()
			if len(assumptions) != 1 || assumptions[0].Door != door || !assumptions[0].Statement.AlphaEquals(want) {
				panic("wrong import door")
			}
			q = got
		default:
			panic("unknown rule")
		}
		proved = append(proved, q.AsThmCert())
	}
	count := p.count()
	if count == 0 {
		panic("missing theorem")
	}
	roots = make([]core.ThmCert, count)
	for i := range roots {
		roots[i] = premise()
	}
	if len(p) != 0 {
		panic("trailing bytes")
	}
	return roots, nil
}
