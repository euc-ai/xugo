package omega

import "slices"

// The factors two products share.
//
// The linear core reads a product up to the order and the grouping of its
// factors, and a power as its base under the exponent (monomial.go), so
// `x * y * w` and `w * (x * z)` hold the factors x and w in common however
// each is spelled, and `x ^ 1000` and `x ^ 850 * y` hold `x ^ 850`. The
// handlers that scale a comparison by a common factor, or cancel one, read
// the two sides by the factors of each base and hand the linear prover the
// comparison respelled `P * a ⋈ P * b`, P the product of the shared
// factors and a, b the products of the rest.

// factors lists the factors of t, the leaves of its tree of products.
func (d *Domain) factors(t Term) []Term {
	if a, b, ok := d.matchStar(t); ok {
		return append(d.factors(a), d.factors(b)...)
	}
	return []Term{t}
}

// productOf is the product of factors in order, and the literal 1 for
// none.
func (d *Domain) productOf(factors []Term) Term {
	if len(factors) == 0 {
		return d.numeral(integerOne)
	}
	t := factors[0]
	for _, f := range factors[1:] {
		t = d.star(t, f)
	}
	return t
}

// sharedFactors splits the factors of l and of r into the ones the two
// sides share and what is left of each: of a base both hold, the base
// under the part of its exponent the two have in common — as often as
// both hold it, for a base that stands bare or under a small exponent —
// and under what is left of each side's exponent. A literal factor is a coefficient, to a linear
// core and to a structure ring's combination alike, and is never taken
// for a shared one.
func (d *Domain) sharedFactors(l, r Term) (shared, restL, restR []Term) {
	literal := func(f Term) bool {
		_, shaped, _ := d.asLiteral(f)
		return shaped
	}
	// The factors of one side, those of one base joined, and its literal
	// leaves apart.
	read := func(t Term) (factors []_PowerFactor, literals []Term) {
		for _, f := range d.factors(t) {
			if literal(f) {
				literals = append(literals, f)
				continue
			}
			pf := d.writtenFactor(f)
			if i := slices.IndexFunc(factors, func(g _PowerFactor) bool { return g.base.AlphaEquals(pf.base) }); i >= 0 {
				factors[i].exp = linAdd(factors[i].exp, pf.exp)
				continue
			}
			factors = append(factors, pf)
		}
		return factors, literals
	}
	// A factor is listed unrolled (Domain.unrolled), its base as often as
	// a small exponent says: the handlers compare what is left of two
	// sides factor by factor.
	list := func(factors []Term, base Term, exp linForm) []Term {
		f := _PowerFactor{base: base, exp: exp}
		if summands(exp) == 0 {
			return factors
		}
		if parts := d.unrolled(f, flatFactorMax); parts != nil {
			return append(factors, parts...)
		}
		return append(factors, d.factorTerm(f))
	}
	left, restL := read(l)
	right, restR := read(r)
	for _, f := range left {
		i := slices.IndexFunc(right, func(g _PowerFactor) bool { return g.base.AlphaEquals(f.base) })
		if i < 0 {
			restL = list(restL, f.base, f.exp)
			continue
		}
		common := linMin(f.exp, right[i].exp)
		shared = list(shared, f.base, common)
		over, _ := linSub(f.exp, common)
		restL = list(restL, f.base, over)
		right[i].exp, _ = linSub(right[i].exp, common)
	}
	for _, g := range right {
		restR = list(restR, g.base, g.exp)
	}
	return shared, restL, restR
}

// writtenFactor reads a factor as its author spelled it: a power, or a
// cast the basis reads as one, is its base under the form of its exponent,
// whatever the exponent's spelling, and any other term is itself to the
// first power — a literal to a literal exponent among them, which is a
// coefficient.
func (d *Domain) writtenFactor(f Term) _PowerFactor {
	power := f
	if d.castSplit != nil {
		if split, ok := d.castSplit(f); ok {
			power = split
		}
	}
	if base, exp, ok := d.readPower(power); ok && summands(exp) > 0 {
		if _, literal, _ := d.asLiteral(base); !literal || !exp.isConst() {
			return _PowerFactor{base: base, exp: exp}
		}
	}
	return _PowerFactor{base: f, exp: linConst(integerOne)}
}

// linMin is the largest form below both x and y: the smaller constant and,
// of each atom the two hold, the smaller coefficient.
func linMin(x, y linForm) linForm {
	out := linForm{konst: x.konst}
	if y.konst.cmp(x.konst) < 0 {
		out.konst = y.konst
	}
	for _, m := range x.monos {
		i, found := slices.BinarySearchFunc(y.monos, m.atom, func(o monomialL, a Term) int { return atomCmp(o.atom, a) })
		if !found {
			continue
		}
		coeff := m.coeff
		if y.monos[i].coeff.cmp(coeff) < 0 {
			coeff = y.monos[i].coeff
		}
		out.monos = append(out.monos, monomialL{coeff: coeff, atom: m.atom})
	}
	return out
}
