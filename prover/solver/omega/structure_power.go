package omega

// structure_power.go — a structure ring's power under a name of its own.
//
// A chapter names the power of its ring's multiplication by a constant
// defined as it: `polynomial_pow(add, zero, mul, one, p, n) =
// monoid_pow(polynomial_mul(add, zero, mul), basis_vector(zero, one, 0),
// p, n)`. At a ring whose multiplication and one are the monoid power's
// operation and identity at a term's arguments, the term is that ring's
// power: the matcher reads its base and exponent (Domain.matchPow), and
// a proof that reads it starts from the definition's instance, `⊢ W(…)
// = monoid_pow(mul, one, p, n)` (powerSpelling) — the ring's normalizers
// and the signed normalizer through ringVocab.powUnfolded, the
// membership of a power, the field's power law. At any other ring the
// term is an atom, as the monoid power of another operation is.
//
// The definitions are installed with the laws
// (StructureRingLaws.PowerDefinitions; library/serve lists every
// definition whose value is a monoid power). A proof reads a definition
// as it reads a record equation, through its reader, so its recorded
// dependencies hold the definitions it read a power through.

import (
	"fmt"
	"slices"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
)

// PowerDefinition is a definition that names a monoid power.
type PowerDefinition struct {
	// Entry is the definition's registered name, the name a proof reads
	// it by (LibraryRead).
	Entry string
	// Equation is the definition as stated, ∀-closed: `∀x̄. W(x̄) =
	// monoid_pow(M, E, p, n)`, the left side the defined constant at its
	// binders, each once. It is the theorem read where no proof is being
	// built.
	Equation *prop.PropWrapper
}

// powerDefinition is a PowerDefinition as the matcher reads it.
type powerDefinition struct {
	PowerDefinition
	// head is the defined constant, at the type the equation states it.
	head core.ConstTerm
	// argument[i] is the position, among the constant's arguments, of
	// the equation's i-th binder.
	argument []int
}

// readPowerDefinitions indexes the installed definitions by the constant
// each defines; a statement that is not a monoid power's name panics.
func (l *StructureRingLaws) readPowerDefinitions() {
	l.powerDefinitions = nil
	if len(l.PowerDefinitions) == 0 {
		return
	}
	pow, _ := l.monoidPow.AsConst()
	l.powerDefinitions = make(map[core.ConstTermMeta]*powerDefinition, len(l.PowerDefinitions))
	for _, def := range l.PowerDefinitions {
		malformed := func(why string) {
			panic(fmt.Sprintf("omega.SetStructureRingLaws: the power definition %s %s: %s",
				def.Entry, why, ext.PrintTerm(def.Equation.Conclusion())))
		}
		if def.Equation.NumHyps() != 0 {
			malformed("has hypotheses")
		}
		body, binders := def.Equation.StripConclForAll()
		lhs, rhs, ok := prop.MatchesEQ(body.Conclusion())
		if !ok {
			malformed("is not an equation")
		}
		head, args := ext.MatchesApply(lhs)
		named, isConst := head.AsConst()
		if !isConst || len(args) != len(binders) {
			malformed("does not state a constant at its binders")
		}
		argument := make([]int, len(binders))
		for i, binder := range binders {
			argument[i] = slices.IndexFunc(args, binder.Equals)
			if argument[i] < 0 {
				malformed("does not state a constant at its binders")
			}
		}
		value, powArgs := ext.MatchesApply(rhs)
		if c, isConst := value.AsConst(); !isConst || c.Meta() != pow.Meta() || len(powArgs) != 4 {
			malformed("does not define a monoid power")
		}
		if _, twice := l.powerDefinitions[named.Meta()]; twice {
			malformed("defines a constant another installed definition defines")
		}
		l.powerDefinitions[named.Meta()] = &powerDefinition{PowerDefinition: def, head: named, argument: argument}
	}
}

// instance reads t as d's constant at all its arguments: the binders'
// values in the equation's order, the type instance, and the monoid
// power the equation gives t there. ok is false for any other term.
func (d *powerDefinition) instance(t Term) (values []Term, types []core.TypeSubst, power Term, ok bool) {
	head, args := ext.MatchesApply(t)
	h, isConst := head.AsConst()
	if !isConst || h.Meta() != d.head.Meta() || len(args) != len(d.argument) {
		return nil, nil, nil, false
	}
	if !core.MatchTypeInto(d.head.Type(), h.Type(), func(core.VarType) bool { return true }, &types) {
		return nil, nil, nil, false
	}
	types = slices.DeleteFunc(types, func(s core.TypeSubst) bool { return s.HolType.Equals(s.VarType) })
	statement := d.Equation.Conclusion()
	if len(types) > 0 {
		statement = statement.TypeSubstitute(types...)
	}
	values = make([]Term, len(d.argument))
	for i, position := range d.argument {
		values[i] = args[position]
		binder := ext.MatchesFORALL(statement)
		statement = binder.Body().Substitute(core.MakeTermSubst(binder.Var(), values[i]))
	}
	_, power, _ = prop.MatchesEQ(statement)
	return values, types, power, true
}

// namedPower reads t as this ring's power under a definition's name: the
// definition, and the monoid power `monoid_pow(mul, one, base,
// exponent)` it gives t, whose operation and identity are this ring's
// multiplication and one as the ring spells them. ok is false for any
// other term — the name of another ring's power among them.
func (sr *structureRing) namedPower(t Term) (d *powerDefinition, base, exponent Term, ok bool) {
	definitions := sr.laws.powerDefinitions
	if len(definitions) == 0 {
		return nil, nil, nil, false
	}
	head, _ := ext.MatchesApply(t)
	h, isConst := head.AsConst()
	if !isConst {
		return nil, nil, nil, false
	}
	d = definitions[h.Meta()]
	if d == nil {
		return nil, nil, nil, false
	}
	_, _, power, ok := d.instance(t)
	if !ok {
		return nil, nil, nil, false
	}
	_, args := ext.MatchesApply(power)
	if !args[0].AlphaEquals(sr.comps.mul) || !args[1].AlphaEquals(sr.comps.one) {
		return nil, nil, nil, false
	}
	return d, args[2], args[3], true
}

// powerSpelling is `⊢ t = monoid_pow(mul, one, base, exponent)` for a
// term t this ring reads as its power under a definition's name
// (namedPower): the definition's instance at t's arguments, the
// definition read through the ring's reader. nil for any other term.
func (sr *structureRing) powerSpelling(t Term) *prop.PropWrapper {
	d, _, _, ok := sr.namedPower(t)
	if !ok {
		return nil
	}
	values, types, power, _ := d.instance(t)
	w := sr.powerEquation(d)
	if len(types) > 0 {
		w = w.TypeInst(types...)
	}
	w = w.ConclForAllInsts(values...)
	if !prop.Lhs(w).AlphaEquals(t) || !prop.Rhs(w).AlphaEquals(power) {
		panic(fmt.Sprintf("omega: the power definition %s at %s reads %s, not the power %s the matcher read",
			d.Entry, ext.PrintTerm(t), ext.PrintTerm(w.Conclusion()), ext.PrintTerm(power)))
	}
	return w
}

// powerEquation is d's equation as this ring's reader reads it, read
// once for the ring: a proof's own read of the definition, or the
// installed theorem where no proof is being built.
func (sr *structureRing) powerEquation(d *powerDefinition) *prop.PropWrapper {
	sr.powerMu.Lock()
	defer sr.powerMu.Unlock()
	if w, ok := sr.powerEquations[d.Entry]; ok {
		return w
	}
	w := d.Equation
	if sr.laws.read != nil {
		w = sr.laws.read(d.Entry)
		if w.NumHyps() != 0 || !w.Conclusion().AlphaEquals(d.Equation.Conclusion()) {
			panic(fmt.Sprintf("omega: the power definition %s is read as %s, installed as %s",
				d.Entry, ext.PrintTerm(w.Conclusion()), ext.PrintTerm(d.Equation.Conclusion())))
		}
	}
	if sr.powerEquations == nil {
		sr.powerEquations = map[string]*prop.PropWrapper{}
	}
	sr.powerEquations[d.Entry] = w
	return w
}
