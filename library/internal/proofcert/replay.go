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

// machine holds what a program has built and not yet used.
type machine struct {
	names            []string
	nodes            []any // The stack of types and terms.
	thms             []core.ThmCert
	keptNodes, table []any
	keptThms         []core.ThmCert
	in               packet
	resolve          Resolve
}

func (m *machine) node() any {
	if len(m.nodes) == 0 {
		panic("missing type or term")
	}
	n := m.nodes[len(m.nodes)-1]
	m.nodes = m.nodes[:len(m.nodes)-1]
	return n
}
func (m *machine) ty() core.HolType { return m.node().(core.HolType) }
func (m *machine) tm() core.Term    { return m.node().(core.Term) }

func (m *machine) premise() core.ThmCert {
	if len(m.thms) == 0 {
		panic("missing premise")
	}
	t := m.thms[len(m.thms)-1]
	m.thms = m.thms[:len(m.thms)-1]
	return t
}

func symbol(name string) core.ConstTermMeta {
	meta, ok := core.DefinedConstant(core.TermName(name))
	if !ok {
		panic(fmt.Sprintf("undefined constant %q", name))
	}
	return meta
}

// build makes the type or the term of an instruction 1–6 from the
// stack. Only a composite type reads n, its arity.
func (m *machine) build(op byte, name string, n int) any {
	switch op {
	case opVarType:
		return core.MakeVarType(name)
	case opType:
		if n > len(m.nodes) {
			panic("missing type argument")
		}
		ts := make([]core.HolType, n)
		for i := n - 1; i >= 0; i-- {
			ts[i] = m.ty()
		}
		return core.MakeCompositeType(core.MakeMetaType(name, n), ts...)
	case opVar:
		return core.DerivationVar(name, m.ty())
	case opConst:
		return core.MakeConstTerm(symbol(name), m.ty())
	case opApply:
		arg := m.tm()
		return core.Apply(m.tm(), arg)
	default:
		body := m.tm()
		return core.Abs(m.tm().(core.VarTerm), body)
	}
}

// apply runs one rule on the operands the stacks hold for it. An
// instantiation reads n, its number of bindings, and a rule of a
// definition the constant's name.
func (m *machine) apply(rule core.InferenceRule, n int, name string) core.Prop {
	switch rule {
	case core.RuleRefl:
		return core.Refl(m.tm())
	case core.RuleAssume:
		return core.Assume(m.tm())
	case core.RuleBeta:
		return core.Beta(m.tm().(core.AppliedTerm))
	case core.RuleEta:
		return core.Eta(m.tm().(core.AppliedTerm))
	case core.RuleSelect:
		return core.Select(m.tm().(core.AppliedTerm))
	case core.RuleApply:
		b := m.premise()
		return core.PropApply(m.premise(), b)
	case core.RuleLeftApply:
		return core.PropLeftApply(m.tm(), m.premise())
	case core.RuleRightApply:
		return core.PropRightApply(m.premise(), m.tm())
	case core.RuleAbs:
		return core.PropAbs(m.tm().(core.VarTerm), m.premise())
	case core.RuleEqMP:
		b := m.premise()
		return core.EqMP(m.premise(), b)
	case core.RuleDeduct:
		b := m.premise()
		return core.Deduct(m.premise(), b)
	case core.RuleTypeInst:
		if n > len(m.nodes)/2 {
			panic("missing binding")
		}
		subst := make([]core.TypeSubst, n)
		for i := n - 1; i >= 0; i-- {
			to := m.ty()
			subst[i] = core.MakeTypeSubst(m.ty().(core.VarType), to)
		}
		return core.PropTypeInst(m.premise(), subst...)
	case core.RuleTermInst:
		if n > len(m.nodes)/2 {
			panic("missing binding")
		}
		subst := make([]core.TermSubst, n)
		for i := n - 1; i >= 0; i-- {
			to := m.tm()
			subst[i] = core.MakeTermSubst(m.tm().(core.VarTerm), to)
		}
		return core.PropTermInst(m.premise(), subst...)
	case core.RuleDeriveTrans:
		b := m.premise()
		return core.DeriveTrans(m.premise(), b)
	case core.RuleEqTrans:
		b := m.premise()
		return core.EqTrans(m.premise(), b)
	case core.RuleEqSym:
		return core.EqSym(m.premise())
	case core.RuleTypeAbs, core.RuleTypeRep:
		abs, rep := symbol(name).TypeDefExpand(m.premise())
		if rule == core.RuleTypeAbs {
			return abs
		}
		return rep
	case core.RuleDefinition:
		return symbol(name).DefThm()
	case core.RuleAxiom, core.RuleBoundary:
		want := core.MakeProp(m.tm())
		door := core.BoundaryDoor
		if rule == core.RuleAxiom {
			door = core.AxiomDoor
		}
		got := m.resolve(want, door)
		if got.IsZero() || !got.AlphaEquals(want) {
			panic("invalid import")
		}
		assumptions := got.Assumes()
		if len(assumptions) != 1 || assumptions[0].Door != door || !assumptions[0].Statement.AlphaEquals(want) {
			panic("wrong import door")
		}
		return got
	default:
		panic("unknown rule")
	}
}

// start reads what precedes the instructions: the format, the member
// and the names.
func (m *machine) start(member string) error {
	if len(m.in) < len(Magic) || string(m.in[:len(Magic)]) != Magic {
		return fmt.Errorf("invalid proof format")
	}
	m.in = m.in[len(Magic):]
	if m.in.name() != member {
		return fmt.Errorf("proof is not for %s", member)
	}
	m.names = make([]string, m.in.count())
	for i := range m.names {
		m.names[i] = m.in.name()
	}
	return nil
}

// run reads instructions up to the end mark, which must be the last byte.
func (m *machine) run() []core.ThmCert {
	for {
		if len(m.in) == 0 {
			panic("missing end")
		}
		op := m.in[0]
		m.in = m.in[1:]
		how := byte(0)
		switch {
		case op >= opTable:
			if int(op-opTable) >= len(m.table) {
				panic("unknown table entry")
			}
			m.nodes = append(m.nodes, m.table[op-opTable])
			continue
		case op == opEnd:
			if len(m.in) != 0 {
				panic("trailing bytes")
			}
			if len(m.nodes) != 0 {
				panic("unused type or term")
			}
			if len(m.thms) == 0 {
				panic("missing theorem")
			}
			return m.thms
		case op == opKeptNode:
			d := m.in.get()
			if d >= len(m.keptNodes) {
				panic("unknown kept type or term")
			}
			m.nodes = append(m.nodes, m.keptNodes[len(m.keptNodes)-1-d])
			continue
		case op == opKeptThm:
			d := m.in.get()
			if d >= len(m.keptThms) {
				panic("unknown kept theorem")
			}
			m.thms = append(m.thms, m.keptThms[len(m.keptThms)-1-d])
			continue
		case op > keepInTable:
			op, how = op-keepInTable, keepInTable
		case op > keep:
			op, how = op-keep, keep
		}
		switch {
		case op >= opVarType && op <= lastNode:
			var name string
			var arity int
			if op != opApply && op != opAbs {
				name = m.names[m.in.get()]
			}
			if op == opType {
				arity = m.in.get()
			}
			n := m.build(op, name, arity)
			m.nodes = append(m.nodes, n)
			switch how {
			case keep:
				m.keptNodes = append(m.keptNodes, n)
			case keepInTable:
				if len(m.table) == tableSize {
					panic("full table")
				}
				m.table = append(m.table, n)
			}
		case op > opRule && int(op) <= lastRule:
			rule := core.InferenceRule(op - opRule)
			var name string
			var bindings int
			switch rule {
			case core.RuleTypeInst, core.RuleTermInst:
				bindings = m.in.get()
			case core.RuleTypeAbs, core.RuleTypeRep, core.RuleDefinition:
				name = m.names[m.in.get()]
			}
			t := m.apply(rule, bindings, name).AsThmCert()
			m.thms = append(m.thms, t)
			if how == keep {
				m.keptThms = append(m.keptThms, t)
			}
		default:
			panic("unknown instruction")
		}
	}
}

// Replay reads a file already authenticated against the source audit.
// Malformed instructions and rejected kernel applications invalidate the
// whole input. No partially verified result leaves this boundary.
func Replay(data []byte, member string, resolve Resolve) (roots []core.ThmCert, err error) {
	m := machine{in: packet(data), resolve: resolve}
	defer func() {
		if r := recover(); r != nil {
			roots = nil
			err = fmt.Errorf("proofcert: %s at byte %d: %v", member, len(data)-len(m.in), r)
		}
	}()
	if err := m.start(member); err != nil {
		return nil, err
	}
	return m.run(), nil
}
