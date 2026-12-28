// Package proofcert serializes the reachable inference DAG of a set of
// section certificates and a final theorem. A file contains instructions
// for the kernel, never a way to construct a ThmCert without a rule.
//
// A program runs on two stacks, one of types and terms and one of
// theorems. An instruction takes its operands off the stacks and leaves
// its result there: a type or a term takes its parts, a rule its
// premises and its terms. An operand used once is therefore written
// where it is used and has no name. An operand used again is kept when
// it is first written and named afterwards by its distance from the
// latest one kept. The types and terms used most go to a table of their
// own and are named by one byte. The theorems left on the stack when
// the program ends are its roots, in order.
package proofcert

import (
	"cmp"
	"encoding/binary"
	"fmt"
	"slices"

	"github.com/euc-ai/xugo/core"
)

const Magic = "XUGOPF\x02"

// The instructions, one byte each. A name is an index into the
// program's name table, and every number is a varint.
const (
	opEnd = 0 // the program is over

	// 1–6 build a type or a term.
	opVarType   = 1 // name
	opType      = 2 // name, arity; takes the arguments
	opVar       = 3 // name; takes the type
	opConst     = 4 // name; takes the type
	opApply     = 5 // takes the function and the argument
	opAbs       = 6 // takes the variable and the body
	lastNode    = opAbs
	opRule      = 6 // opRule+r applies rule r, 7–27
	lastRule    = opRule + int(core.RuleBoundary)
	opKeptNode  = 28 // distance: a kept type or term
	opKeptThm   = 29 // distance: a kept theorem
	keep        = 30 // keep+i is instruction i of 1–27, its result kept
	keepInTable = 57 // keepInTable+i is instruction i of 1–6, its result put in the table
	opTable     = 64 // opTable+i is entry i of the table
	tableSize   = 256 - opTable
)

// The codes after the rules are taken: a rule added to the kernel has
// to move them first.
const _ = uint(opKeptNode - 1 - lastRule)

type packet []byte

func (p *packet) put(xs ...int) {
	for _, x := range xs {
		*p = binary.AppendUvarint(*p, uint64(x))
	}
}
func (p *packet) str(s string) { p.put(len(s)); *p = append(*p, s...) }

// A node is a type or a term, a step one application of a rule. Both
// tables start at one and hold each entry after the entries it refers
// to.
type node struct {
	op   byte
	name string
	args []int32
}

type step struct {
	rule core.InferenceRule
	a, b int32   // The premises, zero for none.
	args []int32 // Types and terms. An instantiation lists its pairs.
	name string  // The constant of a definition.
}

// tables is a derivation with its sharing made explicit: equal types
// and terms are one node, and equal instructions one step.
type tables struct {
	nodes []node
	steps []step
}

type encoder struct {
	tables
	seen       map[any]int32
	structural map[string]int32
	proved     map[core.Derivation]int32 // A shared derivation is visited once.
	rules      map[string]int32          // Equal instructions share one step.
	key        packet
}

func (w *encoder) node(obj any) int32 {
	if n, ok := w.seen[obj]; ok {
		return n
	}
	var n node
	switch x := obj.(type) {
	case core.VarType:
		n = node{op: opVarType, name: string(x.Name())}
	case core.CompositeType:
		n = node{op: opType, name: string(x.Meta().Name()), args: make([]int32, x.Meta().Arity())}
		for i := range n.args {
			n.args[i] = w.node(x.SubType(i))
		}
	case core.VarTerm:
		n = node{op: opVar, name: string(x.Name()), args: []int32{w.node(x.Type())}}
	case core.ConstTerm:
		n = node{op: opConst, name: string(x.Name()), args: []int32{w.node(x.Type())}}
	case core.AppliedTerm:
		n = node{op: opApply, args: []int32{w.node(x.Fun()), w.node(x.Arg())}}
	case core.AbsTerm:
		n = node{op: opAbs, args: []int32{w.node(x.Var()), w.node(x.Body())}}
	default:
		panic("bad node")
	}
	w.key = append(w.key[:0], n.op)
	w.key.str(n.name)
	w.key.put(len(n.args))
	for _, a := range n.args {
		w.key.put(int(a))
	}
	id, ok := w.structural[string(w.key)]
	if !ok {
		w.nodes = append(w.nodes, n)
		id = int32(len(w.nodes) - 1)
		w.structural[string(w.key)] = id
	}
	w.seen[obj] = id
	return id
}

// Inspect supplies private substitution slices. Sort them before assigning
// nodes, keeping the first binding of each variable first as in the kernel.
func (w *encoder) rule(d core.Derivation) int32 {
	if id, ok := w.proved[d]; ok {
		return id
	}
	if d.IsZero() {
		panic("proofcert: missing derivation (recording off or TestThm)")
	}
	op, left, right, arg := d.Inspect()
	s := step{rule: op}
	if !left.IsZero() {
		s.a = w.rule(left)
	}
	if !right.IsZero() {
		s.b = w.rule(right)
	}
	switch op {
	case core.RuleRefl, core.RuleAssume, core.RuleBeta, core.RuleEta, core.RuleSelect,
		core.RuleLeftApply, core.RuleRightApply, core.RuleAbs:
		s.args = []int32{w.node(arg)}
	case core.RuleApply, core.RuleEqMP, core.RuleDeduct, core.RuleDeriveTrans, core.RuleEqTrans, core.RuleEqSym:
	case core.RuleTypeInst:
		subst := arg.([]core.TypeSubst)
		slices.SortStableFunc(subst, func(x, y core.TypeSubst) int {
			return x.VarType.CompareVar(y.VarType)
		})
		for _, x := range subst {
			s.args = append(s.args, w.node(x.VarType), w.node(x.HolType))
		}
	case core.RuleTermInst:
		subst := arg.([]core.TermSubst)
		slices.SortStableFunc(subst, func(x, y core.TermSubst) int {
			if c := cmp.Compare(x.VarTerm.Name(), y.VarTerm.Name()); c != 0 {
				return c
			}
			return x.VarTerm.Type().Compare(y.VarTerm.Type())
		})
		for _, x := range subst {
			s.args = append(s.args, w.node(x.VarTerm), w.node(x.Term))
		}
	case core.RuleTypeAbs, core.RuleTypeRep, core.RuleDefinition:
		s.name = string(arg.(core.ConstTermMeta).Name())
	case core.RuleAxiom, core.RuleBoundary:
		p := arg.(core.Prop)
		if p.NumHyps() != 0 {
			panic("proofcert: imported statement has hypotheses")
		}
		s.args = []int32{w.node(p.Conclusion())}
	default:
		panic("proofcert: unknown rule")
	}
	// The premises and terms are already interned. The key identifies
	// the whole derivation, independent of sharing in the prover.
	w.key = w.key[:0]
	w.key.put(int(s.rule), int(s.a), int(s.b), len(s.args))
	for _, a := range s.args {
		w.key.put(int(a))
	}
	w.key = append(w.key, s.name...)
	id, ok := w.rules[string(w.key)]
	if !ok {
		w.steps = append(w.steps, s)
		id = int32(len(w.steps) - 1)
		w.rules[string(w.key)] = id
	}
	w.proved[d] = id
	return id
}

// writer turns tables into a program. Position zero of a kept list
// means not written yet.
type writer struct {
	*tables
	out                  packet
	names                map[string]int
	nameTable            []string
	nodeUses, stepUses   []int32
	inTable              []bool
	nodeAt, stepAt       []int32 // The position among the kept, from one.
	tableAt              []int16 // The position in the table, from one.
	keptNodes, keptSteps int32
	tabled               int16
}

func (w *writer) name(s string) int {
	i, ok := w.names[s]
	if !ok {
		i = len(w.nameTable)
		w.names[s] = i
		w.nameTable = append(w.nameTable, s)
	}
	return i
}

func (w *writer) node(i int32) {
	if at := w.tableAt[i]; at != 0 {
		w.out = append(w.out, byte(opTable+int(at)-1))
		return
	}
	if at := w.nodeAt[i]; at != 0 {
		w.out.put(opKeptNode, int(w.keptNodes-at))
		return
	}
	n := &w.nodes[i]
	for _, a := range n.args {
		w.node(a)
	}
	op := n.op
	switch {
	case w.inTable[i]:
		op += keepInTable
		w.tabled++
		w.tableAt[i] = w.tabled
	case w.nodeUses[i] > 1:
		op += keep
		w.keptNodes++
		w.nodeAt[i] = w.keptNodes
	}
	w.out = append(w.out, op)
	switch n.op {
	case opVarType, opVar, opConst:
		w.out.put(w.name(n.name))
	case opType:
		w.out.put(w.name(n.name), len(n.args))
	}
}

func (w *writer) step(i int32) {
	if at := w.stepAt[i]; at != 0 {
		w.out.put(opKeptThm, int(w.keptSteps-at))
		return
	}
	s := &w.steps[i]
	if s.a != 0 {
		w.step(s.a)
	}
	if s.b != 0 {
		w.step(s.b)
	}
	for _, a := range s.args {
		w.node(a)
	}
	op := opRule + int(s.rule)
	if w.stepUses[i] > 1 {
		op += keep
		w.keptSteps++
		w.stepAt[i] = w.keptSteps
	}
	w.out = append(w.out, byte(op))
	switch s.rule {
	case core.RuleTypeInst, core.RuleTermInst:
		w.out.put(len(s.args) / 2)
	case core.RuleTypeAbs, core.RuleTypeRep, core.RuleDefinition:
		w.out.put(w.name(s.name))
	}
}

// written numbers the nodes in the order a program for the roots first
// writes them, from one. A program is thereby settled by what the roots
// reach and never by an entry's place in its table.
func (t *tables) written(roots []int32) []int32 {
	at := make([]int32, len(t.nodes))
	seen := make([]bool, len(t.steps))
	var count int32
	var node func(int32)
	node = func(i int32) {
		if at[i] != 0 {
			return
		}
		for _, a := range t.nodes[i].args {
			node(a)
		}
		count++
		at[i] = count
	}
	var step func(int32)
	step = func(i int32) {
		if i == 0 || seen[i] {
			return
		}
		seen[i] = true
		s := &t.steps[i]
		step(s.a)
		step(s.b)
		for _, a := range s.args {
			node(a)
		}
	}
	for _, r := range roots {
		step(r)
	}
	return at
}

// program writes the steps the roots reach and counts a use only from
// those. The table takes the nodes with the most uses, the one written
// first among equals.
func (t *tables) program(member string, roots []int32) []byte {
	w := writer{
		tables:   t,
		names:    make(map[string]int),
		nodeUses: make([]int32, len(t.nodes)),
		stepUses: make([]int32, len(t.steps)),
		inTable:  make([]bool, len(t.nodes)),
		nodeAt:   make([]int32, len(t.nodes)),
		stepAt:   make([]int32, len(t.steps)),
		tableAt:  make([]int16, len(t.nodes)),
	}
	for _, r := range roots {
		w.stepUses[r]++
	}
	// An entry comes after the entries it refers to, so one pass from
	// the end has counted every use of an entry before reaching it.
	for i := len(t.steps) - 1; i > 0; i-- {
		if w.stepUses[i] == 0 {
			continue
		}
		s := &t.steps[i]
		if s.a != 0 {
			w.stepUses[s.a]++
		}
		if s.b != 0 {
			w.stepUses[s.b]++
		}
		for _, a := range s.args {
			w.nodeUses[a]++
		}
	}
	for i := len(t.nodes) - 1; i > 0; i-- {
		if w.nodeUses[i] == 0 {
			continue
		}
		for _, a := range t.nodes[i].args {
			w.nodeUses[a]++
		}
	}
	var shared []int32
	for i, n := range w.nodeUses {
		if n > 1 {
			shared = append(shared, int32(i))
		}
	}
	written := t.written(roots)
	slices.SortFunc(shared, func(x, y int32) int {
		if c := cmp.Compare(w.nodeUses[y], w.nodeUses[x]); c != 0 {
			return c
		}
		return cmp.Compare(written[x], written[y])
	})
	for _, i := range shared[:min(len(shared), tableSize)] {
		w.inTable[i] = true
	}
	for _, r := range roots {
		w.step(r)
	}
	out := packet(Magic)
	out.str(member)
	out.put(len(w.nameTable))
	for _, s := range w.nameTable {
		out.str(s)
	}
	out = append(out, w.out...)
	return append(out, opEnd)
}

// Encode requires a recording process and realized roots. The last
// certificate must be the theorem named by the member. The program
// holds one step for each theorem the derivations pass through: resolve
// supplies their imports while the steps are run to tell which prove
// the same.
func Encode(member string, roots []core.ThmCert, resolve Resolve) []byte {
	if len(roots) == 0 {
		panic("proofcert: no roots")
	}
	w := encoder{
		tables:     tables{nodes: make([]node, 1), steps: make([]step, 1)},
		seen:       make(map[any]int32),
		structural: make(map[string]int32),
		proved:     make(map[core.Derivation]int32),
		rules:      make(map[string]int32),
	}
	ends := make([]int32, len(roots))
	for i, c := range roots {
		ends[i] = w.rule(c.Derivation())
	}
	w.reduce(ends, resolve)
	return w.program(member, ends)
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
