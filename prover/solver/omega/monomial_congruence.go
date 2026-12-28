package omega

import (
	"slices"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext/prop"
)

// An equation, read at the monomials a product of its own divides.
//
// The linear core combines its rows by numbers. An equation that holds a
// product — `x ^ c = x ^ a * x ^ b`, `c * c = &1` — is to it a row over
// unknowns, and says nothing of a monomial that holds one of those
// products as a factor: `y * x ^ a * x ^ b = y * x ^ c` and `c * c * y =
// y` are the equations times the cofactor y, and a cofactor is not a
// number. So an equation is read once more at every monomial of the
// constraint set that a product of its own divides — base by base, the
// product's exponent taken out of the monomial's — with both its sides
// times the cofactor. The rows so read are read again at the monomials
// they bring, the equations in the order the set holds them, up to
// monomialCongruenceCap rows, and the linear core combines them as it does
// any row.
//
// A monomial divides only as a product: more than one factor, or one
// factor under an exponent. An equation that gives a bare atom defines it
// or folds into it, which is the substitution rules' (variable_subst.go,
// congruence_subst.go).

// monomialCongruenceCap bounds the rows one constraint set is given.
const monomialCongruenceCap = 16

// _DividingEquation is an equation of the constraint set that holds a
// product: the constraint that states it, the factors of each product its
// sides read as a monomial, and the cofactors it has been read at.
type _DividingEquation struct {
	from     LinConstraint
	products [][]_PowerFactor
	read     []Term
}

// productsOf is the products among the monomials the two sides of c read
// as, each once; ok=false where a side has no linear form.
func (d *Domain) productsOf(c LinConstraint) (products []Term, ok bool) {
	for _, side := range []Term{c.Lhs, c.Rhs} {
		lf, ok := d.linOf(side)
		if !ok {
			return nil, false
		}
		for _, mono := range lf.monos {
			if d.isProductAtom(mono.atom) && !slices.ContainsFunc(products, mono.atom.AlphaEquals) {
				products = append(products, mono.atom)
			}
		}
	}
	return products, true
}

// cofactorOf is what is left of the factors of a monomial with the factors
// of a product taken out; ok=false where the product does not divide the
// monomial, or is the whole of it.
func cofactorOf(monomial, product []_PowerFactor) ([]_PowerFactor, bool) {
	for _, s := range product {
		if !slices.ContainsFunc(monomial, func(f _PowerFactor) bool { return f.base.Compare(s.base) == 0 }) {
			return nil, false
		}
	}
	left := slices.Clone(monomial)
	for _, s := range product {
		i := slices.IndexFunc(left, func(f _PowerFactor) bool { return f.base.Compare(s.base) == 0 })
		if i < 0 {
			return nil, false
		}
		rest, ok := linSub(left[i].exp, s.exp)
		if !ok {
			return nil, false
		}
		if summands(rest) == 0 {
			left = slices.Delete(left, i, i+1)
			continue
		}
		left[i].exp = rest
	}
	return left, len(left) > 0
}

// monomialCongruences is the rows the equations of cs give at the
// monomials their products divide: each `Lhs * cofactor = Rhs * cofactor`,
// proved from its equation by congruence.
func (v *ringVocab) monomialCongruences(cs []LinConstraint) []LinConstraint {
	d := v.dom
	var equations []_DividingEquation
	for _, c := range cs {
		if c.Op != opEQ {
			continue
		}
		products, ok := d.productsOf(c)
		if !ok || len(products) == 0 {
			continue
		}
		e := _DividingEquation{from: c}
		for _, p := range products {
			e.products = append(e.products, mergeFactors(d.powerFactors(p)))
		}
		equations = append(equations, e)
	}
	if len(equations) == 0 {
		return nil
	}
	var monomials []Term
	for _, atom := range d.atomsOf(cs) {
		if d.isProductAtom(atom) {
			monomials = append(monomials, atom)
		}
	}
	var rows []LinConstraint
	// A row brings monomials an earlier equation has not been read at, so
	// the equations are gone through until a pass brings none.
	for brought := true; brought; {
		brought = false
		for i := range equations {
			e := &equations[i]
			for at := 0; at < len(monomials); at++ {
				factors := mergeFactors(d.powerFactors(monomials[at]))
				for _, product := range e.products {
					left, ok := cofactorOf(factors, product)
					if !ok {
						continue
					}
					cofactor := d.monomialOf(left)
					if slices.ContainsFunc(e.read, cofactor.AlphaEquals) {
						continue
					}
					e.read = append(e.read, cofactor)
					row := LinConstraint{Lhs: d.star(e.from.Lhs, cofactor), Rhs: d.star(e.from.Rhs, cofactor), Op: opEQ}
					products, ok := d.productsOf(row)
					if !ok {
						continue
					}
					row.HypProof = e.from.assumeEq().LeftApply(v.starOp).RightApply(cofactor)
					if !row.HypProof.Conclusion().AlphaEquals(eqT(row.Lhs, row.Rhs)) {
						panic("omega: an equation's congruence under a cofactor does not spell its two sides times it (" + d.name + ")")
					}
					rows = append(rows, row)
					if len(rows) == monomialCongruenceCap {
						return rows
					}
					for _, m := range products {
						if !slices.ContainsFunc(monomials, m.AlphaEquals) {
							monomials = append(monomials, m)
							brought = true
						}
					}
				}
			}
		}
	}
	return rows
}

// An equationMultiple names an equation of a constraint set read at a
// cofactor: the constraint, and the monomial its two sides are multiplied
// by.
type equationMultiple struct {
	constraint int
	cofactor   Term
}

// equationMultiples is every equation of cs at every cofactor the monomials
// of sight give it. Where a monomial of the equation — a product or a bare
// atom, on either side — divides a monomial of sight and is not the whole
// of it, what is left is a cofactor, and the equation times it is a row
// that holds that monomial of sight. Every equation with two linear sides
// is read, at each of its cofactors once: the equations in the order of
// cs, an equation's cofactors in the order sight gives them. It is one
// round — the monomials the rows bring are not read at in turn. ok=false
// where the rows are more than bound: none is then given, which rows to
// leave out being nothing the order of a context decides.
func (d *Domain) equationMultiples(cs []LinConstraint, sight []Term, bound int) (multiples []equationMultiple, ok bool) {
	var monomials [][]_PowerFactor
	factored := false
	for i, c := range cs {
		if c.Op != opEQ {
			continue
		}
		lf, ok1 := d.linOf(c.Lhs)
		rf, ok2 := d.linOf(c.Rhs)
		if !ok1 || !ok2 {
			continue
		}
		if !factored {
			factored = true
			for _, atom := range sight {
				if d.isProductAtom(atom) {
					monomials = append(monomials, mergeFactors(d.powerFactors(atom)))
				}
			}
		}
		var own [][]_PowerFactor
		for _, side := range []linForm{lf, rf} {
			for _, mono := range side.monos {
				own = append(own, mergeFactors(d.powerFactors(mono.atom)))
			}
		}
		read := map[core.TermKey]bool{}
		for _, monomial := range monomials {
			for _, divisor := range own {
				left, divides := cofactorOf(monomial, divisor)
				if !divides {
					continue
				}
				cofactor := d.monomialOf(left)
				key := cofactor.AlphaKey()
				if read[key] {
					continue
				}
				read[key] = true
				if len(multiples) == bound {
					return nil, false
				}
				multiples = append(multiples, equationMultiple{constraint: i, cofactor: cofactor})
			}
		}
	}
	return multiples, true
}

// multipleFacts proves the multiples, in their order: `{…} ⊢ Lhs * cofactor
// = Rhs * cofactor` from the equation of cs each one names, by congruence.
func (v *ringVocab) multipleFacts(cs []LinConstraint, multiples []equationMultiple) []*prop.PropWrapper {
	d := v.dom
	facts := make([]*prop.PropWrapper, 0, len(multiples))
	for _, m := range multiples {
		c := cs[m.constraint]
		fact := c.assumeEq().LeftApply(v.starOp).RightApply(m.cofactor)
		if !fact.Conclusion().AlphaEquals(eqT(d.star(c.Lhs, m.cofactor), d.star(c.Rhs, m.cofactor))) {
			panic("omega: an equation's congruence under a cofactor does not spell its two sides times it (" + d.name + ")")
		}
		facts = append(facts, fact)
	}
	return facts
}
