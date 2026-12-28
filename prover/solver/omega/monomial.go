package omega

import (
	"slices"

	"github.com/euc-ai/xugo/ext/prop"
)

// A monomial and the exponents of its factors.
//
// A monomial atom is a product of POWER FACTORS over distinct bases, sorted
// by base: the base alone where its exponent is one, `pow(base, e)`
// otherwise, e the exponent's own normal form over num — a numeral, or the
// sum of monomials a symbolic exponent normalizes to. `x·x·y` is spelled
// `pow(x, 2)·y` and `x·pow(x, n)` is `pow(x, n + 1)`. A power is one factor
// whatever its exponent, and two powers of one base multiply by adding
// their exponents (the domain's PowAdd), where a flat product would hold
// the base as many times as the exponent says.
//
// A base is a term the normalizer holds as an atom, and besides:
//   - a literal, under an exponent that is symbolic or under one whose
//     power is past the length a literal power is computed to (nat_norm.go
//     literalPowBits): `10^1000` and `2^n` are factors, `2^10` is 1024;
//   - a sum in its own normal form, under an exponent its power is not
//     multiplied out at (opaquePower): `(a + b)^1000`, whose expansion is
//     past the product fuse.
//
// The model half is the Domain's (powerOf and what it calls), the proof half
// the ringVocab's (powerProof), and the two take every decision through the
// same readings — expandedPower, symbolicPowerSplits — so they agree branch
// for branch; normalizeProof asserts it.

// _PowerFactor is one factor of a monomial: base to the exponent exp, a
// form over num that is not zero.
type _PowerFactor struct {
	base Term
	exp  linForm
}

// bare reports whether the factor is its base alone.
func (f _PowerFactor) bare() bool { return f.exp.isConst() && f.exp.konst.isOne() }

// exponentTerm is the spelling of an exponent's form: the form's normal
// spelling over num with unit coefficients and a zero constant elided.
func exponentTerm(exp linForm) Term { return natDomain.prettyTerm(exp) }

// readExponent is the form of an exponent spelled as exponentTerm spells
// it; ok=false for any other spelling.
func readExponent(e Term) (linForm, bool) {
	exp, ok := natDomain.linOf(e)
	if !ok || !exponentTerm(exp).AlphaEquals(e) {
		return linForm{}, false
	}
	return exp, true
}

// powerFactor reads a leaf of a product as a factor: a power in the
// domain's own spelling under a normal exponent other than 0 and 1 is its
// base to that exponent, and any other leaf is itself to the first power —
// a power under a symbolic exponent among them, in a domain that reads
// literal exponents only.
func (d *Domain) powerFactor(leaf Term) _PowerFactor {
	if d.matchPow != nil && d.pow != nil {
		if base, e, ok := d.matchPow(leaf); ok {
			exp, normal := readExponent(e)
			if normal && !(exp.isConst() && exp.konst.cmp(integerOne) <= 0) && d.pow(base, e).AlphaEquals(leaf) &&
				(exp.isConst() || !d.literalPowersOnly) {
				return _PowerFactor{base: base, exp: exp}
			}
		}
	}
	return _PowerFactor{base: leaf, exp: linConst(integerOne)}
}

// powerFactors is the factors of a product, in the order of its leaves.
func (d *Domain) powerFactors(m Term) []_PowerFactor {
	var out []_PowerFactor
	var walk func(Term)
	walk = func(t Term) {
		if l, r, ok := d.matchStar(t); ok {
			walk(l)
			walk(r)
			return
		}
		out = append(out, d.powerFactor(t))
	}
	walk(m)
	return out
}

// factorTerm spells a factor.
func (d *Domain) factorTerm(f _PowerFactor) Term {
	if f.bare() {
		return f.base
	}
	return d.pow(f.base, exponentTerm(f.exp))
}

// monomialOf is the product of the factors in order, left-nested; at least
// one factor.
func (d *Domain) monomialOf(factors []_PowerFactor) Term {
	res := d.factorTerm(factors[0])
	for _, f := range factors[1:] {
		res = d.star(res, d.factorTerm(f))
	}
	return res
}

// mergeFactors sorts factors by base and adds the exponents of the factors
// of one base: the factors of a monomial in normal form.
func mergeFactors(factors []_PowerFactor) []_PowerFactor {
	sorted := slices.Clone(factors)
	slices.SortStableFunc(sorted, func(a, b _PowerFactor) int { return a.base.Compare(b.base) })
	out := make([]_PowerFactor, 0, len(sorted))
	for _, f := range sorted {
		if n := len(out); n > 0 && out[n-1].base.Compare(f.base) == 0 {
			out[n-1].exp = linAdd(out[n-1].exp, f.exp)
			continue
		}
		out = append(out, f)
	}
	return out
}

// flatFactorMax bounds the factors a monomial is unrolled to for a reader
// that takes its factors one occurrence at a time (flatFactors).
const flatFactorMax = expUnfoldMax

// unrolled is a factor as the product of factors it denotes, one for each
// unit of its exponent: the base as often as the exponent's literal part
// says, and `pow(base, ν)` as often as the coefficient of each monomial ν
// of its symbolic part says — `pow(x, 3)` is x, x, x and `pow(x, 2·n + 1)`
// is x, pow(x, n), pow(x, n). nil where that is more than limit factors.
func (d *Domain) unrolled(f _PowerFactor, limit int) []Term {
	count := f.exp.konst
	for _, m := range f.exp.monos {
		count = count.add(m.coeff)
	}
	if count.cmp(integerOf(int64(limit))) > 0 {
		return nil
	}
	parts := make([]Term, 0, count.word)
	for i := int64(0); i < f.exp.konst.word; i++ {
		parts = append(parts, f.base)
	}
	for _, m := range f.exp.monos {
		part := d.pow(f.base, m.atom)
		for i := int64(0); i < m.coeff.word; i++ {
			parts = append(parts, part)
		}
	}
	return parts
}

// flatFactors is a monomial's factors with their exponents unrolled
// (unrolled): what the readers that fold a sign factor by factor, cover a
// monomial by pieces, or take a cofactor out of it go through. A factor
// that would take the list past flatFactorMax stands as one factor in its
// own spelling. monoProductOf is the way back.
func (d *Domain) flatFactors(m Term) []Term {
	var out []Term
	for _, f := range d.powerFactors(m) {
		if parts := d.unrolled(f, flatFactorMax-len(out)); parts != nil {
			out = append(out, parts...)
			continue
		}
		out = append(out, d.factorTerm(f))
	}
	return out
}

// isProductAtom reports whether an atom is a monomial the ring multiplied
// out: a product of factors, or one factor under an exponent.
func (d *Domain) isProductAtom(atom Term) bool {
	if _, _, ok := d.matchStar(atom); ok {
		return true
	}
	return !d.powerFactor(atom).bare()
}

// monoMulTerm is the normal monomial of the product of two monomials.
func (d *Domain) monoMulTerm(m, n Term) Term {
	return d.monomialOf(mergeFactors(append(d.powerFactors(m), d.powerFactors(n)...)))
}

// prettyTerm is buildTerm's spelling with unit coefficients and a zero
// constant elided; a form with no monomial is its constant.
func (d *Domain) prettyTerm(lf linForm) Term {
	if len(lf.monos) == 0 {
		return d.numeral(lf.konst)
	}
	mono := func(m monomialL) Term {
		if m.coeff.isOne() {
			return m.atom
		}
		return d.star(d.numeral(m.coeff), m.atom)
	}
	res := mono(lf.monos[0])
	for _, m := range lf.monos[1:] {
		res = d.plus(res, mono(m))
	}
	if !lf.konst.isZero() {
		res = d.plus(res, d.numeral(lf.konst))
	}
	return res
}

// ── the form of a power (model) ──────────────────────────────────────────────

// readPower reads t as a power the domain reads: its base and its
// exponent's form over num. ok=false for any other term and for an
// exponent num does not read.
func (d *Domain) readPower(t Term) (base Term, exp linForm, ok bool) {
	if d.matchPow == nil || d.pow == nil {
		return nil, linForm{}, false
	}
	if d.literalPowersOnly {
		base, c, ok := d.powLiteral(t)
		if !ok {
			return nil, linForm{}, false
		}
		return base, linConst(integerOfUint(c)), true
	}
	base, e, isPow := d.matchPow(t)
	if !isPow {
		return nil, linForm{}, false
	}
	exp, ok = natDomain.linOf(e)
	return base, exp, ok
}

// timesForm is the product of two forms: a scaling where one is a
// constant, the monomial basis's product otherwise. ok=false where the
// domain has no product basis or the product is past the fuse.
func (d *Domain) timesForm(la, lb linForm) (linForm, bool) {
	switch {
	case la.isConst():
		return linScale(la.konst, lb), true
	case lb.isConst():
		return linScale(lb.konst, la), true
	case d.polyMul == nil:
		return linForm{}, false
	}
	return d.polyMul(la, lb)
}

// summands counts the summands of a form: its monomials and a constant
// that is not zero.
func summands(lf linForm) int {
	n := len(lf.monos)
	if !lf.konst.isZero() {
		n++
	}
	return n
}

// expandedPower is lb to the literal exponent c ≥ 2, multiplied out; ok=false
// where the power is not multiplied out and stands as one factor over lb as
// its base (opaquePower): a monomial or a literal whose coefficient's power
// is past the length a literal power is computed to, and a sum whose
// expansion, at some product along the bits of c, is past the product fuse.
func (d *Domain) expandedPower(lb linForm, c _Integer) (linForm, bool) {
	switch summands(lb) {
	case 0:
		return linForm{}, true // a power of zero is zero
	case 1:
		coeff := lb.konst
		if len(lb.monos) == 1 {
			coeff = lb.monos[0].coeff
		}
		if !coeff.isOne() && !literalPowFits(coeff.bigInt(), c.bigInt()) {
			return linForm{}, false
		}
	}
	return d.powerBySquaring(lb, c)
}

// symbolicPowerSplits reports whether lb to a symbolic exponent is read
// factor by factor: lb is one monomial, and the domain supplies the law
// of a product's power where the monomial has more than one factor or a
// coefficient, and the law of a power's power where a factor has an
// exponent of its own. Where it answers no — a sum, a literal, a law the
// domain has not — the power is one factor over lb as its base.
func (d *Domain) symbolicPowerSplits(lb linForm) bool {
	if len(lb.monos) != 1 || !lb.konst.isZero() {
		return false
	}
	factors := mergeFactors(d.powerFactors(lb.monos[0].atom))
	if (len(factors) > 1 || !lb.monos[0].coeff.isOne()) && !d.powerOfProduct {
		return false
	}
	return d.powerOfPower || !slices.ContainsFunc(factors, func(f _PowerFactor) bool { return !f.bare() })
}

// opaquePower is the one-factor monomial of lb, as a base, to exp.
func (d *Domain) opaquePower(lb, exp linForm) linForm {
	return linAtom(d.monomialOf([]_PowerFactor{{base: d.prettyTerm(lb), exp: exp}}))
}

// exponentProduct is the product of two exponent forms over num; ok=false
// past num's own fuse.
func exponentProduct(a, b linForm) (linForm, bool) { return natDomain.timesForm(a, b) }

// powerBySquaring is lb to the literal c ≥ 1, multiplied out along the
// bits of c: the square of the power at c/2, times lb once more where c is
// odd.
func (d *Domain) powerBySquaring(lb linForm, c _Integer) (linForm, bool) {
	if c.isOne() {
		return lb, true
	}
	half, odd := c.divMod(integerOf(2))
	if !odd.isZero() {
		even, ok := d.powerBySquaring(lb, c.sub(integerOne))
		if !ok {
			return linForm{}, false
		}
		return d.timesForm(even, lb)
	}
	root, ok := d.powerBySquaring(lb, half)
	if !ok {
		return linForm{}, false
	}
	return d.timesForm(root, root)
}

// literalPower is lb to the literal exponent c ≥ 1.
func (d *Domain) literalPower(lb linForm, c _Integer) linForm {
	if c.isOne() {
		return lb
	}
	if res, ok := d.expandedPower(lb, c); ok {
		return res
	}
	return d.opaquePower(lb, linConst(c))
}

// symbolicPower is lb to a symbolic exponent sym, a form with no constant.
func (d *Domain) symbolicPower(lb, sym linForm) linForm {
	if !d.symbolicPowerSplits(lb) {
		return d.opaquePower(lb, sym)
	}
	factors := mergeFactors(d.powerFactors(lb.monos[0].atom))
	for i, f := range factors {
		exp, ok := exponentProduct(f.exp, sym)
		if !ok {
			return d.opaquePower(lb, sym)
		}
		factors[i].exp = exp
	}
	if coeff := lb.monos[0].coeff; !coeff.isOne() {
		factors = mergeFactors(append(factors, _PowerFactor{base: d.numeral(coeff), exp: sym}))
	}
	return linAtom(d.monomialOf(factors))
}

// powerOf is the form of the power of lb at the exponent exp: its
// symbolic part and its literal part, multiplied.
func (d *Domain) powerOf(lb, exp linForm) linForm {
	if exp.isConst() {
		if exp.konst.isZero() {
			return linConst(integerOne)
		}
		return d.literalPower(lb, exp.konst)
	}
	sym := linForm{monos: exp.monos}
	res := d.symbolicPower(lb, sym)
	if exp.konst.isZero() {
		return res
	}
	if product, ok := d.timesForm(res, d.literalPower(lb, exp.konst)); ok {
		return product
	}
	return d.opaquePower(lb, exp)
}

// ── the proof of a power ─────────────────────────────────────────────────────

// timesProof is ⊢ toTerm(la)·toTerm(lb) = toTerm(la·lb), the proof half of
// timesForm; ok=false where timesForm declines.
func (v *ringVocab) timesProof(la, lb linForm) (linForm, *prop.PropWrapper, bool) {
	switch {
	case la.isConst():
		return linScale(la.konst, lb), v.scaleProof(la.konst, lb), true
	case lb.isConst():
		// toTerm(la)·numeral(k) → numeral(k)·toTerm(la) → scale
		flip := v.commuteMUL(v.dom.buildTerm(la), v.dom.numeral(lb.konst))
		return linScale(lb.konst, la), flip.EqTrans(v.scaleProof(lb.konst, la)), true
	case v.dom.polyMul == nil:
		return linForm{}, nil, false
	}
	// The checked model multiply takes the branch the untrusted extraction
	// took, and the full ring's multiplication supplies the proof. The
	// assert is drift detection: the two products are computed by different
	// code over the same forms, and a divergence would surface later as an
	// opaque kernel mismatch in the certificate replay.
	res, ok := v.dom.polyMul(la, lb)
	if !ok {
		return linForm{}, nil, false
	}
	resP, mul := v.mulProofFull(la, lb)
	if !sameLinForm(res, resP) {
		panic("omega: polyMul model diverged from mulProofFull on a nonlinear product")
	}
	return resP, mul, true
}

// powHead is `pow(base, ·)`, for a congruence in the exponent.
func (v *ringVocab) powHead(base Term) Term {
	app, _ := v.dom.pow(base, natZero).AsAppliedTerm()
	return app.Fun()
}

// powBaseCong is ⊢ pow(l, e) = pow(r, e) from eq: ⊢ l = r.
func (v *ringVocab) powBaseCong(eq *prop.PropWrapper, e Term) *prop.PropWrapper {
	app, _ := v.powHead(prop.Lhs(eq)).AsAppliedTerm()
	return eq.LeftApply(app.Fun()).RightApply(e)
}

// powOneProof is ⊢ pow(m, 1) = m: the ring's own leaf, or the unfold at
// one, `m·1`, with the unit dropped.
func (v *ringVocab) powOneProof(m Term) *prop.PropWrapper {
	if v.powOne != nil {
		return v.powOne(m)
	}
	one := v.dom.numeral(integerOne)
	return v.powUnfold(m, 1).EqTrans(v.commuteMUL(m, one)).EqTrans(v.oneMul(m))
}

// powZeroProof is ⊢ pow(m, 0) = numeral(1): the ring's own leaf, or the
// unfold at zero.
func (v *ringVocab) powZeroProof(m Term) *prop.PropWrapper {
	if v.powZero != nil {
		return v.powZero(m)
	}
	return v.powUnfold(m, 0)
}

// exponentNormal is ⊢ e = exponentTerm(form of e), for an exponent num
// reads.
func exponentNormal(e Term) *prop.PropWrapper {
	exp, w, ok := natRing.normalizeProof(e)
	if !ok {
		panic("omega: num read an exponent its normalizer declines")
	}
	return w.EqTrans(natRing.prettyProof(exp))
}

// exponentSum is ⊢ a + b = exponentTerm(the sum of the two forms): num's
// numeral addition for two literals, its normalizer otherwise.
func exponentSum(a, b Term) *prop.PropWrapper {
	if w, ok := NormNatAdd(a, b); ok {
		return w
	}
	return exponentNormal(plus(a, b))
}

// powSplit is ⊢ pow(m, a + b) = pow(m, a)·pow(m, b) at two literals, the
// exponent on the left the numeral of their sum.
func (v *ringVocab) powSplit(m Term, a, b _Integer) *prop.PropWrapper {
	an, bn := numeralOf(a), numeralOf(b)
	sum, _ := NormNatAdd(an, bn) // ⊢ a + b = c
	return sum.LeftApply(v.powHead(m)).EqSym().EqTrans(v.powAdd(m, an, bn))
}

// squaringProof is ⊢ pow(m, c) = toTerm(lb^c) for a literal c ≥ 1, where
// wb is ⊢ m = toTerm(lb): the proof half of powerBySquaring.
func (v *ringVocab) squaringProof(m Term, lb linForm, wb *prop.PropWrapper, c _Integer) (linForm, *prop.PropWrapper) {
	if c.isOne() {
		return lb, v.powOneProof(m).EqTrans(wb)
	}
	half, odd := c.divMod(integerOf(2))
	var la, lr linForm
	var wa, wr, split *prop.PropWrapper
	if odd.isZero() {
		la, wa = v.squaringProof(m, lb, wb, half)
		lr, wr = la, wa
		split = v.powSplit(m, half, half)
	} else {
		even := c.sub(integerOne)
		la, wa = v.squaringProof(m, lb, wb, even)
		lr, wr = v.squaringProof(m, lb, wb, integerOne)
		split = v.powSplit(m, even, integerOne)
	}
	product, mul, ok := v.timesProof(la, lr)
	if !ok {
		panic("omega: a power read as expanding is past the product fuse (" + v.dom.name + ")")
	}
	cong := wa.LeftApply(v.starOp).Apply(wr) // ⊢ pow(m, a)·pow(m, b) = toTerm(la)·toTerm(lr)
	return product, split.EqTrans(cong).EqTrans(mul)
}

// opaquePowerProof is ⊢ pow(m, e) = toTerm(opaquePower(lb, exp)), where wb
// is ⊢ m = toTerm(lb) and e is exponentTerm(exp).
func (v *ringVocab) opaquePowerProof(lb linForm, wb *prop.PropWrapper, exp linForm, e Term) (linForm, *prop.PropWrapper) {
	base := wb.EqTrans(v.prettyProof(lb)) // ⊢ m = prettyTerm(lb)
	lf := v.dom.opaquePower(lb, exp)
	atom := lf.monos[0].atom
	return lf, v.powBaseCong(base, e).EqTrans(v.atomProof(atom))
}

// literalPowerProof is ⊢ pow(m, numeral(c)) = toTerm(literalPower(lb, c))
// for a literal c ≥ 1, where wb is ⊢ m = toTerm(lb).
func (v *ringVocab) literalPowerProof(m Term, lb linForm, wb *prop.PropWrapper, c _Integer) (linForm, *prop.PropWrapper) {
	if !c.isOne() {
		if _, expands := v.dom.expandedPower(lb, c); !expands {
			return v.opaquePowerProof(lb, wb, linConst(c), numeralOf(c))
		}
	}
	return v.squaringProof(m, lb, wb, c)
}

// factorPowerProof is ⊢ pow(leaf, s) = factorTerm(leaf's factor to the
// exponent sym), s being exponentTerm(sym): a bare base's power is the
// factor itself, and a power's power multiplies the exponents (PowPow).
func (v *ringVocab) factorPowerProof(leaf Term, sym linForm, s Term) *prop.PropWrapper {
	f := v.dom.powerFactor(leaf)
	if f.bare() {
		return prop.Refl(v.dom.pow(leaf, s))
	}
	e := exponentTerm(f.exp)
	law := v.powPow(f.base, e, s)          // ⊢ pow(pow(b, e), s) = pow(b, e·s)
	exponent := exponentNormal(star(e, s)) // ⊢ e·s = the product's spelling
	return law.EqTrans(exponent.LeftApply(v.powHead(f.base)))
}

// monomialPowerProof is ⊢ pow(M, s) = the product of M's leaves each to the
// exponent sym, in M's order: the law of a product's power along M's
// nesting.
func (v *ringVocab) monomialPowerProof(m Term, sym linForm, s Term) *prop.PropWrapper {
	l, r, ok := v.dom.matchStar(m)
	if !ok {
		return v.factorPowerProof(m, sym, s)
	}
	split := v.mulPow(l, r, s) // ⊢ pow(l·r, s) = pow(l, s)·pow(r, s)
	cong := v.monomialPowerProof(l, sym, s).LeftApply(v.starOp).Apply(v.monomialPowerProof(r, sym, s))
	return split.EqTrans(cong)
}

// symbolicPowerProof is ⊢ pow(m, s) = toTerm(symbolicPower(lb, sym)), where
// wb is ⊢ m = toTerm(lb) and s is exponentTerm(sym).
func (v *ringVocab) symbolicPowerProof(lb linForm, wb *prop.PropWrapper, sym linForm, s Term) (linForm, *prop.PropWrapper) {
	lf := v.dom.symbolicPower(lb, sym)
	if !v.dom.symbolicPowerSplits(lb) || sameLinForm(lf, v.dom.opaquePower(lb, sym)) {
		return v.opaquePowerProof(lb, wb, sym, s)
	}
	base := wb.EqTrans(v.prettyProof(lb)) // ⊢ m = M, or k·M under a coefficient
	w := v.powBaseCong(base, s)           // ⊢ pow(m, s) = pow(prettyTerm(lb), s)
	mono := lb.monos[0]
	if mono.coeff.isOne() {
		w = w.EqTrans(v.monomialPowerProof(mono.atom, sym, s))
	} else {
		k := v.dom.numeral(mono.coeff)
		split := v.mulPow(k, mono.atom, s) // ⊢ pow(k·M, s) = pow(k, s)·pow(M, s)
		w = w.EqTrans(split).EqTrans(v.monomialPowerProof(mono.atom, sym, s).LeftApply(v.starLeft(v.dom.pow(k, s))))
	}
	// The product stands in the leaves' order; its normal monomial sorts
	// them and joins the factors of one base.
	atom := lf.monos[0].atom
	normal := v.monomialNormal(prop.Rhs(w))
	if !prop.Rhs(normal).AlphaEquals(atom) {
		panic("omega: a symbolic power's proof drifted from the monomial the model reads (" + v.dom.name + ")")
	}
	return lf, w.EqTrans(normal).EqTrans(v.atomProof(atom))
}

// powerOfProof is ⊢ pow(m, e) = toTerm(powerOf(lb, exp)), where wb is
// ⊢ m = toTerm(lb) and exp is the form of e: the proof half of powerOf.
func (v *ringVocab) powerOfProof(m, e Term, lb linForm, wb *prop.PropWrapper, exp linForm) (linForm, *prop.PropWrapper) {
	head := v.powHead(m)
	_, we, ok := natRing.normalizeProof(e) // ⊢ e = num's term of exp
	if !ok {
		panic("omega: num read an exponent its normalizer declines")
	}
	if exp.isConst() {
		w := we.LeftApply(head) // ⊢ pow(m, e) = pow(m, numeral(c))
		if exp.konst.isZero() {
			return linConst(integerOne), w.EqTrans(v.powZeroProof(m))
		}
		lf, lit := v.literalPowerProof(m, lb, wb, exp.konst)
		return lf, w.EqTrans(lit)
	}
	sym := linForm{monos: exp.monos}
	s := exponentTerm(sym)
	if exp.konst.isZero() {
		w := we.EqTrans(natRing.prettyProof(exp)).LeftApply(head) // ⊢ pow(m, e) = pow(m, s)
		lf, symbolic := v.symbolicPowerProof(lb, wb, sym, s)
		return lf, w.EqTrans(symbolic)
	}
	// num's term of exp is `chain + numeral(c)`, chain the sum of exp's
	// monomials: the power splits there (PowAdd), and the chain is spelled s.
	chain := natRing.monoChainTerm(exp.monos)
	c := numeralOf(exp.konst)
	spelled := natRing.addZeroR(chain).EqSym().EqTrans(natRing.prettyProof(sym)) // ⊢ chain = s
	split := we.LeftApply(head).EqTrans(v.powAdd(m, chain, c))                   // ⊢ pow(m, e) = pow(m, chain)·pow(m, c)
	ls, symbolic := v.symbolicPowerProof(lb, wb, sym, s)
	ll, literal := v.literalPowerProof(m, lb, wb, exp.konst)
	w := split.EqTrans(spelled.LeftApply(head).EqTrans(symbolic).LeftApply(v.starOp).Apply(literal))
	if product, mul, ok := v.timesProof(ls, ll); ok {
		return product, w.EqTrans(mul)
	}
	lf, opaque := v.opaquePowerProof(lb, wb, exp, exponentTerm(exp))
	return lf, we.EqTrans(natRing.prettyProof(exp)).LeftApply(head).EqTrans(opaque)
}

// powerProof is the proof half of linOf's reading of a power t: the form
// and ⊢ t = toTerm(form), the base normalized by norm. read=false where t
// is not a power the domain reads; ok=false where its base is not read.
func (v *ringVocab) powerProof(t Term, norm func(Term) (linForm, *prop.PropWrapper, bool)) (lf linForm, w *prop.PropWrapper, ok, read bool) {
	base, exp, read := v.dom.readPower(t)
	if !read {
		return linForm{}, nil, false, false
	}
	lb, wb, ok := norm(base)
	if !ok {
		return linForm{}, nil, false, true
	}
	spelled := prop.Refl(t)
	if v.powSpelling != nil {
		if s := v.powSpelling(t); s != nil {
			spelled = s // ⊢ t = pow(base, e), in the domain's own spelling
		}
	}
	_, e, _ := v.dom.matchPow(prop.Rhs(spelled))
	lf, w = v.powerOfProof(base, e, lb, wb, exp)
	if model := v.dom.powerOf(lb, exp); !sameLinForm(model, lf) {
		panic("omega: a power's proof drifted from the form the model reads (" + v.dom.name + ")")
	}
	return lf, spelled.EqTrans(w), true, true
}

// ── the product of two monomials ─────────────────────────────────────────────

// compareFactors orders two leaves of a product by their bases.
func (d *Domain) compareFactors(a, b Term) int {
	return d.powerFactor(a).base.Compare(d.powerFactor(b).base)
}

// asPower is ⊢ leaf = pow(base, e) for a factor's leaf: Refl for a power,
// the first power for a bare base.
func (v *ringVocab) asPower(leaf Term, f _PowerFactor) *prop.PropWrapper {
	if f.bare() {
		return v.powOneProof(leaf).EqSym() // ⊢ b = pow(b, 1)
	}
	return prop.Refl(leaf)
}

// joinFactors is ⊢ g·f = the factor of their base to the sum of their
// exponents, for two leaves of one base: PowAdd, and the sum of the two
// exponents in num's normal spelling.
func (v *ringVocab) joinFactors(g, f Term) *prop.PropWrapper {
	fg, ff := v.dom.powerFactor(g), v.dom.powerFactor(f)
	eg, ef := exponentTerm(fg.exp), exponentTerm(ff.exp)
	lift := v.asPower(g, fg).LeftApply(v.starOp).Apply(v.asPower(f, ff)) // ⊢ g·f = pow(b, eg)·pow(b, ef)
	law := v.powAdd(fg.base, eg, ef).EqSym()                             // ⊢ pow(b, eg)·pow(b, ef) = pow(b, eg + ef)
	sum := exponentSum(eg, ef)                                           // ⊢ eg + ef = the sum's spelling
	return lift.EqTrans(law).EqTrans(sum.LeftApply(v.powHead(fg.base)))
}

// joinChain is ⊢ chain = the monomial of its leaves, for a left-nested
// product whose leaves stand sorted by base: the leaves of one base,
// adjacent, are joined left to right. nil where no two leaves share a base.
func (v *ringVocab) joinChain(chain Term) *prop.PropWrapper {
	leaves := v.decomposeStar(chain)
	// acc is the product of the leaves read so far, joined, and w is
	// ⊢ (their product as chain nests it) = acc.
	acc := leaves[0]
	last := leaves[0] // acc's last factor
	var head Term     // acc without its last factor; nil where acc is one factor
	w := prop.Refl(acc)
	joined := false
	for _, f := range leaves[1:] {
		step := w.LeftApply(v.starOp).RightApply(f) // ⊢ prefix·f = acc·f
		if v.dom.compareFactors(last, f) != 0 {
			head, last = acc, f
			acc = v.dom.star(acc, f)
			w = step
			continue
		}
		joined = true
		join := v.joinFactors(last, f) // ⊢ last·f = j
		j := prop.Rhs(join)
		if head == nil {
			acc, last, w = j, j, step.EqTrans(join)
			continue
		}
		// (head·last)·f = head·(last·f) = head·j
		regroup := v.associateMUL(head, last, f).EqTrans(join.LeftApply(v.starLeft(head)))
		acc, last, w = v.dom.star(head, j), j, step.EqTrans(regroup)
	}
	if !joined {
		return nil
	}
	if !prop.Lhs(w).AlphaEquals(chain) {
		panic("omega: a product whose leaves are joined is not nested to the left (" + v.dom.name + ")")
	}
	return w
}

// monomialNormal is ⊢ m = the normal monomial of m's leaves: the leaves
// sorted by base (the domain's AC sort), then joined base by base.
func (v *ringVocab) monomialNormal(m Term) *prop.PropWrapper {
	w := prop.Refl(m)
	if s := v.mulSort(m); s != nil {
		w = s
	}
	if j := v.joinChain(prop.Rhs(w)); j != nil {
		w = w.EqTrans(j)
	}
	return w
}
