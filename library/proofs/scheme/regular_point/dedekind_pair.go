// dedekind_pair.go — a Dedekind pair of charts: two subrings A₀, A₁ glued along
// their common localization A₀₁ = A₀[1/t] = A₁[t], every nonzero ideal of each
// invertible and of finite colength over the constants k. Its rational points
// are regular, the order at each is a discrete valuation with a uniformizer,
// a nonzero function has finitely many zeros and poles and is regular on both
// charts exactly when its order is nowhere negative, and over an algebraically
// closed k with A₀ of finite type over k[t] there are infinitely many points.

package regular_point

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/chart_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/residue_points"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/signed_power"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// DedekindPairRationalPointRegular — on a Dedekind pair of charts a rational
// point whose first ideal is not zero is regular. Each of its ideals is an
// ideal of its chart, and the second is not zero either, since over the
// overlap it spans what the first spans; so both are invertible, and two
// invertible ideals with one span over the overlap glue to a lattice pair.
var DedekindPairRationalPointRegular = dedekindPairRationalPointRegularThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairRationalPointRegular",
	Key:  "prop_30799e74b56ca615",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)).",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(«overlap», A₀, A₁, t, L.inv(t))",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
			"biaffine_rational_point(«overlap», k, A₀, A₁, P)",
			"fst(P) ≠ {L.zero}",
		},
		Conclusion: "biaffine_regular_point(field_ring(L), k, A₀, A₁, A₀₁, P)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		P *Expr[Prod[Set[A], Set[A]]],
		inField, pair, dedekind0, dedekind1, rational, firstNonzero Fact,
	) {
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		O := a.TermAs[RingOps[A]]("«overlap»")
		V := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))")
		first, second := a.TermAs[Set[A]]("fst(P)"), a.TermAs[Set[A]]("snd(P)")
		chart0, chart1 :=
			a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₀)"),
			a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₁)")
		charts := a.Have(
			"the charts, the overlap and P's ideals",
			"A₀ ⊆ A₀₁ ∧ "+
				"A₁ ⊆ A₀₁ ∧ "+
				"subring(field_ring(L), A₀₁) ∧ "+
				"subring(field_ring(L), A₀) ∧ "+
				"subring(field_ring(L), A₁) ∧ "+
				"ring_ideal(restrict_ring(field_ring(L), A₀), fst(P)) ∧ "+
				"ring_ideal(restrict_ring(field_ring(L), A₁), snd(P))",
			By(
				Normalized,
				inField,
				pair,
				rational,
				invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t),
				biaffine_rational_point.RationalPointChartIdeals.At(O, A0, A1, t, a.TermAs[A]("L.inv(t)"), k, P),
				module_record.RestrictRingTwice.At(R, A01, A0),
				module_record.RestrictRingTwice.At(R, A01, A1)))
		overlapRing := a.Have(
			"the overlap is a commutative ring",
			"comm_ring_on(«overlap»)",
			By(pair, lattice_pair.BiaffineDef))
		point := a.Unfolded(rational, biaffine_rational_point.BiaffineRationalPointDef)
		spanned := a.Have(
			"the first ideal inside the second's span",
			"fst(P) ⊆ ideal_span(«overlap», snd(P)) ∧ L.zero ∈ fst(P)",
			By(
				Normalized,
				point,
				charts,
				ring_ideal.SpanContains.At(O, first),
				ring_ideal.IdealZero.At(chart0, first)))
		secondNonzero := a.Have(
			"so the second ideal is not zero either",
			"snd(P) ≠ {L.zero}",
			BySets(
				firstNonzero,
				spanned,
				ring_ideal.ZeroIdeal.Read(overlapRing),
				ring_ideal.SpanLeast.At(O, second, a.TermAs[Set[A]]("{L.zero}"))))
		invertible := a.Have(
			"both are invertible in their Dedekind charts",
			"invertible_fractional(field_ring(L), A₀, fst(P)) ∧ "+
				"invertible_fractional(field_ring(L), A₁, snd(P))",
			By(
				firstNonzero,
				secondNonzero,
				charts,
				a.Unfolded(dedekind0, chart_ideal.DedekindChartDef).At(first),
				a.Unfolded(dedekind1, chart_ideal.DedekindChartDef).At(second)))
		modules := a.Have(
			"L is a module over the overlap",
			"module_on(«overlap», regular_module(field_ring(L)))",
			By(charts, module.RegularModuleOverSubring.Read(field.RingOn.Read(L)).At(A01)))
		inOverlap := a.Have(
			"both ideals lie in the overlap",
			"fst(P) ⊆ A₀₁ ∧ snd(P) ⊆ A₀₁",
			BySets(charts, ring_ideal.IdealSubset.At(chart0, first), ring_ideal.IdealSubset.At(chart1, second)))
		lattice := a.Have(
			"the ideals glue to a lattice pair",
			"lattice_pair(«overlap», A₀, A₁, regular_module(field_ring(L)), P)",
			By(
				modules,
				inOverlap,
				charts,
				point,
				invertible,
				fractional_ideal.InvertibleFractionalDef.At(R, A0, first),
				fractional_ideal.InvertibleFractionalDef.At(R, A1, second),
				module_record.RestrictRingTwice.At(R, A01, A0),
				module_record.RestrictRingTwice.At(R, A01, A1),
				fractional_ideal.SpanInSubringIsIdealSpan.Read(L).At(A01, first),
				fractional_ideal.SpanInSubringIsIdealSpan.Read(L).At(A01, second),
				lattice_pair.LatticePairDef.At(O, A0, A1, V, P)))
		a.Show(
			"so P is regular",
			By(
				invertible,
				rational,
				lattice,
				invertible_lattice_pair.InvertibleLatticePairDef.At(R, A0, A1, A01, P),
				lattice_pair_twist.BiaffineRegularPointDef.At(R, k, A0, A1, A01, P)))
	}),
})}

// DedekindPairChartData — the charts of a Dedekind pair whose overlap has L
// for its field of fractions are subrings of L, L is the field of fractions
// of each, and each nonzero principal ideal of either chart has finite
// colength over k. The overlap is each chart with one element inverted, t on
// chart zero and its inverse on chart one, and a ring has the field of
// fractions of the ring it becomes with one element inverted; a nonzero
// principal ideal is a nonzero ideal of a Dedekind chart.
var DedekindPairChartData = dedekindPairChartDataThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairChartData",
	Key:  "prop_3d001774f3700163",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"fraction_field_carrier(field_ring(L), A₀₁)",
			"biaffine(«overlap», A₀, A₁, t, L.inv(t))",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
		},
		Conclusion: "subring(field_ring(L), A₀) ∧ " +
			"subring(field_ring(L), A₁) ∧ " +
			"fraction_field_carrier(field_ring(L), A₀) ∧ " +
			"fraction_field_carrier(field_ring(L), A₁) ∧ " +
			"(∀a:A. a ∈ A₀ ∧ a ≠ L.zero ⇒ «principalFinite»(A₀, a)) ∧ " +
			"(∀a:A. a ∈ A₁ ∧ a ≠ L.zero ⇒ «principalFinite»(A₁, a))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A ring has the field of fractions of any ring between it and the
		// ring it becomes with one nonzero element d inverted: each member of
		// that ring lies in the field E the first ring generates, so its
		// fractions do, and E is L.
		throughAway := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀S T:set(A). ∀d:A.",
			Hypotheses: []string{
				"subring(field_ring(L), S)",
				"d ∈ S",
				"d ≠ L.zero",
				"T ⊆ ring_away(field_ring(L), S, d)",
				"fraction_field_carrier(field_ring(L), T)",
			},
			Conclusion: "fraction_field_carrier(field_ring(L), S)",
		}, func(a *Argument, L field.FieldFact[on.L], S, T *Expr[Set[A]], d *Expr[A], h Fact) {
			R := a.TermAs[RingOps[A]]("field_ring(L)")
			E := a.TermAs[Set[A]]("field_adjoin(L, S, ∅)")
			ops := a.TermAs[FieldOps[A]]("L")
			generated := a.Have(
				"the subfield E that S generates",
				"subfield(L, field_adjoin(L, S, ∅)) ∧ "+
					"T ⊆ field_adjoin(L, S, ∅) ∧ "+
					"fraction_field_carrier(restrict_ring(field_ring(L), field_adjoin(L, S, ∅)), S)",
				BySets(
					h,
					ring_away.RingAwaySubring.Read(field.RingOn.Read(L)).At(S, d),
					ring_away.RingAwayFractionField.Read(L).At(S, d),
					integral_element.SubringFractionField.Read(L).At(S),
					integral_element.SubringFractionField.Read(L).At(
						a.TermAs[Set[A]]("ring_away(field_ring(L), S, d)"))))
			insideE := a.Have(
				"E holds the fractions of T, so all of L",
				"∀z:A. z ∈ L.carrier ⇒ z ∈ field_adjoin(L, S, ∅)",
				Derive(func(b *Argument) {
					b.FixAs[A]("z")
					zIn := b.Assume()
					p, q, fraction := b.Obtain2As[A, A](
						"z is a fraction p / q of members of T",
						"∃p q:A. p ∈ T ∧ q ∈ T ∧ q ≠ L.zero ∧ z * q = p",
						By(zIn, h, field.FractionFieldCarrierDef.At(R, T)))
					members := b.Have(
						"p and q lie in E, and in L",
						"p ∈ field_adjoin(L, S, ∅) ∧ q ∈ field_adjoin(L, S, ∅) ∧ p ∈ L.carrier ∧ q ∈ L.carrier",
						BySets(generated, fraction, field.SubfieldSubset.At(ops, E)))
					quotient := b.Have(
						"so z is the quotient p / q",
						"z = p / q",
						ByArith(L, zIn, fraction, members))
					b.Show(
						"a quotient of members of the subfield E lies in E",
						By(Normalized, quotient, generated, members, field.SubfieldDiv.Read(L).At(E, p, q)))
				}))
			whole := a.Have(
				"so E is all of L",
				"field_adjoin(L, S, ∅) = L.carrier",
				BySets(insideE, generated, field.SubfieldSubset.At(ops, E)))
			a.Show(
				"S is a ring of fractions of E, which is L",
				whole.Rw(),
				By(Normalized, generated, module_record.RestrictRingCarrier.At(R)))
		})
		// A nonzero principal ideal of a Dedekind chart is a nonzero ideal of
		// it, so of finite colength.
		principal := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀k S:set(A). ∀a:A.",
			Hypotheses: []string{
				"subring(field_ring(L), S)",
				"dedekind_chart(L, k, S)",
				"a ∈ S",
				"a ≠ L.zero",
			},
			Conclusion: "finite_dimensional(restrict_ring(field_ring(L), k), " +
				"    quotient_module(restrict_module(regular_module(field_ring(L)), S), image(L.mul(a), S)))",
		}, func(
			arg *Argument,
			L field.FieldFact[on.L],
			k, S *Expr[Set[A]],
			a *Expr[A],
			subring, dedekind, aIn, nonzero Fact,
		) {
			R := arg.TermAs[RingOps[A]]("field_ring(L)")
			multiples := arg.TermAs[Set[A]]("image(L.mul(a), S)")
			times := arg.TermAs[Fun[A, A]]("L.mul(a)")
			aInL := arg.Have(
				"a lies in L",
				"a ∈ L.carrier",
				BySets(subring, aIn, comm_ring.SubringSubset.At(R, S)))
			unit := arg.Have(
				"a is a times one",
				"a * L.one = a",
				ByArith(L, aInL))
			module := arg.Have(
				"the multiples of a form a submodule of L over S",
				"submodule(restrict_ring(field_ring(L), S), regular_module(field_ring(L)), image(L.mul(a), S))",
				By(
					subring,
					set_order.SubsetRefl.At(S),
					fractional_ideal.SubringSubmodule.Read(L).At(S, S),
					fractional_ideal.ScaleSubmodule.Read(L).At(S, S, arg.MemberOf[on.L](a, aInL))))
			inside := arg.Have(
				"the multiples lie in S and hold a",
				"image(L.mul(a), S) ⊆ S ∧ a ∈ image(L.mul(a), S)",
				BySets(
					subring,
					aIn,
					unit,
					comm_ring.SubringOne.At(R, S),
					comm_ring.SubringMul,
					set_image.FunInImage.At(times, S, arg.TermAs[A]("L.one"))))
			ideal := arg.Have(
				"so they form a nonzero ideal of S",
				"ring_ideal(restrict_ring(field_ring(L), S), image(L.mul(a), S)) ∧ image(L.mul(a), S) ≠ {L.zero}",
				BySets(
					nonzero,
					subring,
					module,
					inside,
					fractional_ideal.IntegralIdealFractional.Read(L).At(S, multiples)))
			arg.Show(
				"so they have finite colength",
				By(ideal, arg.Unfolded(dedekind, chart_ideal.DedekindChartDef).At(multiples)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			fractions, pair, dedekind0, dedekind1 Fact,
		) {
			R := a.TermAs[RingOps[A]]("field_ring(L)")
			O := a.TermAs[RingOps[A]]("«overlap»")
			ops := a.TermAs[FieldOps[A]]("L")
			s := a.TermAs[A]("L.inv(t)")
			inField := a.Have(
				"the overlap lies in L",
				"A₀₁ ⊆ L.carrier",
				By(fractions, field.FractionFieldCarrierDef.At(R, A01)))
			charts := a.Have(
				"the charts inside the overlap",
				"A₀ ⊆ A₀₁ ∧ A₁ ⊆ A₀₁ ∧ subring(field_ring(L), A₀) ∧ subring(field_ring(L), A₁)",
				By(inField, pair, invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)))
			glued := a.Have(
				"the gluing of the charts",
				"t ∈ A₀ ∧ "+
					"L.inv(t) ∈ A₁ ∧ "+
					"t * L.inv(t) = L.one ∧ "+
					"A₀₁ = ring_away(«overlap», A₀, t) ∧ "+
					"A₀₁ = ring_away(«overlap», A₁, L.inv(t))",
				By(pair, lattice_pair.BiaffineDef.At(O, A0, A1, t, s)))
			away := a.Have(
				"so the same holds inverting inside L",
				"A₀₁ ⊆ ring_away(field_ring(L), A₀, t) ∧ A₀₁ ⊆ ring_away(field_ring(L), A₁, L.inv(t))",
				BySets(
					inField,
					glued,
					ring_away.RingAwayDef.At(O, A0, t),
					ring_away.RingAwayDef.At(R, A0, t),
					ring_away.RingAwayDef.At(O, A1, s),
					ring_away.RingAwayDef.At(R, A1, s)))
			coordinates := a.Have(
				"t and its inverse lie in L",
				"t ∈ L.carrier ∧ L.inv(t) ∈ L.carrier",
				BySets(inField, charts, glued))
			nonzero := a.Have(
				"neither is zero, their product being one",
				"t ≠ L.zero ∧ L.inv(t) ≠ L.zero",
				ByArith(L, coordinates, glued))
			a.Show(
				"the data, chart by chart",
				By(
					L,
					charts,
					glued,
					away,
					nonzero,
					fractions,
					dedekind0,
					dedekind1,
					At(throughAway, ops, A0, A01, t),
					At(throughAway, ops, A1, A01, s),
					At(principal, ops, k, A0),
					At(principal, ops, k, A1)))
		})
	}),
})}

// RegularPointDiscreteValuation — at a regular rational point of two charts
// that are subrings of L holding the subfield k, with L the field of fractions
// of each and every nonzero principal ideal of finite colength, the order is a
// discrete valuation of L: the local ring at the point is the set of
// functions of order at least zero, a member of the point's ideal outside its
// square has order one, and such a uniformizer exists. The order is a
// valuation (OrderAtRegularPoint) whose powers of the maximal ideal the
// functions read (OrderReadsPowers); a member of the point's ideal outside its
// square generates the maximal ideal of the local ring
// (subring_localization.OrderAtChartPoint), its first power, and the square of
// the ideal in the chart is its second fractional power.
var RegularPointDiscreteValuation = regularPointDiscreteValuationThm{family.Add(registry.ProofEntry{
	Name: "RegularPointDiscreteValuation",
	Key:  "prop_acd9e038ff81a056",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀P:prod(set(A), set(A)).",
		Hypotheses: []string{
			"subfield(L, k)",
			"subring(field_ring(L), A₀)",
			"subring(field_ring(L), A₁)",
			"k ⊆ A₀",
			"k ⊆ A₁",
			"fraction_field_carrier(field_ring(L), A₀)",
			"fraction_field_carrier(field_ring(L), A₁)",
			"∀a:A. a ∈ A₀ ∧ a ≠ L.zero ⇒ «principalFinite»(A₀, a)",
			"∀a:A. a ∈ A₁ ∧ a ≠ L.zero ⇒ «principalFinite»(A₁, a)",
			"biaffine_regular_point(field_ring(L), k, A₀, A₁, A₀₁, P)",
		},
		Conclusion: "valuation_order(field_ring(L), «rpOrder») ∧ " +
			"(∀g:A. g ∈ L.carrier ∧ g ≠ L.zero ⇒ (g ∈ «local» ⇔ &0 ≤ «rpOrder»(g))) ∧ " +
			"(∀g:A. g ∈ point_ideal(A₀, P) ∧ g ∉ «square» ⇒ «rpOrder»(g) = &1) ∧ " +
			"(∃g:A. g ∈ L.carrier ∧ g ≠ L.zero ∧ «rpOrder»(g) = &1)",
		Abbrev: Abbrev{
			{Name: "square", Text: "ideal_mul(restrict_ring(field_ring(L), point_chart(A₀, A₁, P)), " +
				"    point_ideal(A₀, P), " +
				"    point_ideal(A₀, P))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		P *Expr[Prod[Set[A], Set[A]]],
		data Fact,
	) {
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		chart, ideal := a.TermAs[Set[A]]("point_chart(A₀, A₁, P)"), a.TermAs[Set[A]]("point_ideal(A₀, P)")
		local := a.TermAs[Set[A]]("«local»")
		maximal := a.TermAs[Set[A]]("ideal_span(restrict_ring(field_ring(L), «local»), point_ideal(A₀, P))")
		order := a.Conjuncts(
			GroupPremises(data, OrderAtRegularPoint.Read(L).AsFact().At(k, A0, A1, A01, P)),
			"the order is a valuation",
			"each nonzero function generates one power",
			"the powers decrease strictly")
		localRing := a.Conjuncts(
			GroupPremises(data, RegularPointLocalRing.Read(L).AsFact().At(k, A0, A1, A01, P)),
			"P's chart is a subring",
			"P's ideal is maximal there",
			"and invertible",
			"the local ring is a subring",
			"it holds the chart",
			"its maximal ideal is invertible",
			"P's powers inside the maximal ideal's",
			"those powers are fractional ideals of the local ring")
		powers := a.Conjuncts(
			GroupPremises(
				localRing[3], localRing[5], signed_power.SignedIdealPowerLaws.Read(L).At(local, maximal)),
			"the zeroth power of the maximal ideal is the local ring",
			"its first power is the maximal ideal",
			"its natural powers are its products",
			"its powers are fractional ideals",
			"its powers multiply by adding exponents")
		criterion := a.Have(
			"the local ring, read by the order",
			"∀g:A. g ∈ L.carrier ∧ g ≠ L.zero ⇒ (g ∈ «local» ⇔ &0 ≤ «rpOrder»(g))",
			Derive(func(b *Argument) {
				g := b.FixAs[A]("g")
				nonzero := b.Conjuncts(
					b.Assume(),
					"g lies in L",
					"g is not zero")
				b.Show(
					"the zeroth power of the maximal ideal is the local ring",
					By(
						powers[0],
						OrderReadsPowers.Read(L).AsFact().At(k, A0, A1, A01, P, g, b.TermAs[Int]("&0")),
						data,
						nonzero[0],
						nonzero[1]))
			}))
		chartData := a.Simplified(
			GroupPremises(data, RegularPointChart.Read(L).AsFact().At(k, A0, A1, A01, P)))
		localization := a.Have(
			"the local ring as a localization",
			"«local» = subring_localization(field_ring(L), point_chart(A₀, A₁, P), point_ideal(A₀, P))",
			Simp(Fwd(PointLocalRingDef)),
			Refl())
		atChart := a.Conjuncts(
			a.Simplified(
				GroupPremises(data, chartData, subring_localization.OrderAtChartPoint.Read(L).At(k, chart, ideal)),
				Rev(localization)),
			"each nonzero function generates one power",
			"the powers decrease strictly",
			"a uniformizer: P's ideal off its square",
			"P's ideal holds such a member",
			"the exponent is a valuation of the local ring")
		chartRing := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), point_chart(A₀, A₁, P))")
		square := a.TermAs[Set[A]]("«square»")
		commutative := a.Have(
			"P's chart is a commutative ring",
			"comm_ring_on(restrict_ring(field_ring(L), point_chart(A₀, A₁, P)))",
			By(localRing[0], comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(chart)))
		idealIn := a.Have(
			"P's ideal in its chart",
			"ring_ideal(restrict_ring(field_ring(L), point_chart(A₀, A₁, P)), point_ideal(A₀, P)) ∧ "+
				"point_ideal(A₀, P) ⊆ point_chart(A₀, A₁, P)",
			By(
				localRing[1],
				ring_ideal.MaximalIdealIdeal.At(chartRing, ideal),
				ring_ideal.IdealSubset.At(chartRing, ideal)))
		fractionals := a.Have(
			"the monoid of fractional ideals of P's chart",
			"comm_monoid_on({M:set(A) | "+
				"        submodule(restrict_ring(field_ring(L), point_chart(A₀, A₁, P)), "+
				"            regular_module(field_ring(L)), "+
				"            M)}, "+
				"    λX:set(A). λY:set(A). fractional_mul(field_ring(L), point_chart(A₀, A₁, P), X, Y), "+
				"    point_chart(A₀, A₁, P)) ∧ "+
				"submodule(restrict_ring(field_ring(L), point_chart(A₀, A₁, P)), "+
				"    regular_module(field_ring(L)), "+
				"    point_ideal(A₀, P))",
			By(
				localRing[0],
				localRing[2],
				fractional_ideal.FractionalIdealsCommMonoid.Read(L).At(chart),
				fractional_ideal.InvertibleFractionalDef.At(R, chart, ideal)))
		parts := a.Conjuncts(
			fractionals,
			"the fractional ideals form a commutative monoid",
			"P's ideal is one of them")
		power := a.Have(
			"the square as a power in that monoid",
			"«square» = "+
				"monoid_pow(λX:set(A). λY:set(A). fractional_mul(field_ring(L), point_chart(A₀, A₁, P), X, Y), "+
				"    point_chart(A₀, A₁, P), "+
				"    point_ideal(A₀, P), "+
				"    2)",
			By(
				localRing[0],
				idealIn,
				parts[1],
				At(Read(comm_monoid.PowTwoOn, parts[0]), ideal),
				ideal_factorization.IntegralMulAsFractional.Read(L).At(chart, ideal, ideal)))
		zeroIn := a.Have(
			"the square is an ideal of the chart, so it holds zero",
			"L.zero ∈ «square»",
			By(
				commutative,
				idealIn,
				At(Read(ring_ideal.IdealMulIdeal, commutative), ideal, ideal),
				ring_ideal.IdealZero.At(chartRing, square)))
		uniformizer := a.Have(
			"the uniformizers have order one",
			"∀g:A. g ∈ point_ideal(A₀, P) ∧ g ∉ «square» ⇒ g ∈ L.carrier ∧ g ≠ L.zero ∧ «rpOrder»(g) = &1",
			Derive(func(b *Argument) {
				g := b.FixAs[A]("g")
				off := b.Conjuncts(
					b.Assume(),
					"g lies in P's ideal",
					"g lies outside its square")
				generates := b.Have(
					"g generates the first power",
					"image(L.mul(g), «local») = "+
						"signed_ideal_power(field_ring(L), "+
						"    «local», "+
						"    ideal_span(restrict_ring(field_ring(L), «local»), point_ideal(A₀, P)), "+
						"    &1)",
					By(off[0], off[1], power, atChart[2], powers[1]))
				member := b.Have(
					"g is a nonzero member of L",
					"g ∈ L.carrier ∧ g ≠ L.zero",
					BySets(off[0], off[1], idealIn, zeroIn, localRing[0], comm_ring.SubringSubset.At(R, chart)))
				named := b.Have(
					"g generates the power its order names",
					"image(L.mul(g), «local») = "+
						"signed_ideal_power(field_ring(L), "+
						"    «local», "+
						"    ideal_span(restrict_ring(field_ring(L), «local»), point_ideal(A₀, P)), "+
						"    «rpOrder»(g))",
					By(member, order[1], RegularPointOrderDef.At(R, A0, A1, P, g)))
				one, exponent := b.TermAs[Int]("&1"), b.TermAs[Int]("«rpOrder»(g)")
				bounds := b.Have(
					"the powers decrease strictly",
					"&1 ≤ «rpOrder»(g) ∧ «rpOrder»(g) ≤ &1",
					BySets(named, generates, order[2].At(exponent, one), order[2].At(one, exponent)))
				b.Show(
					"so the order of g is one",
					ByArith(member, bounds))
			}))
		g, off := a.ObtainAs[A](
			"P's ideal holds a member outside its square",
			"∃g:A. g ∈ point_ideal(A₀, P) ∧ g ∉ «square»",
			By(power, atChart[3]))
		a.Show(
			"the order, its local ring and a uniformizer",
			By(order[0], criterion, uniformizer, uniformizer.At(g), off))
	}),
})}

// DedekindPairMaximalPoint — over an algebraically closed field of constants
// every nonzero maximal ideal m of the first chart of a Dedekind pair is the
// first ideal of a regular point. The residue field of m is finite over k, so
// it is k, and taking residues is a k-character of the chart with kernel m
// (residue_points.ClosedConstantsResidues,
// quotient_ring.FieldResiduesHomomorphism); a k-character of the first chart
// is a rational point (biaffine_rational_point.AffineCharacterTransition), and
// with m not zero the point is regular (DedekindPairRationalPointRegular).
var DedekindPairMaximalPoint = dedekindPairMaximalPointThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairMaximalPoint",
	Key:  "prop_793f76cdef76ba7",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀m:set(A).",
		Hypotheses: []string{
			"subfield(L, k)",
			"algebraically_closed_field(restrict_field(L, k))",
			"A₀₁ ⊆ L.carrier",
			"biaffine(«overlap», A₀, A₁, t, L.inv(t))",
			"k ⊆ A₀",
			"k ⊆ A₁",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
			"maximal_ideal(restrict_ring(field_ring(L), A₀), m)",
			"m ≠ {L.zero}",
		},
		Conclusion: "∃P:prod(set(A), set(A)). " +
			"    biaffine_regular_point(field_ring(L), k, A₀, A₁, A₀₁, P) ∧ fst(P) = m",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		m *Expr[Set[A]],
		subfield, closed, inField, pair, kIn0, kIn1, dedekind0, dedekind1, maximal, nonzero Fact,
	) {
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		O := a.TermAs[RingOps[A]]("«overlap»")
		chart0 := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₀)")
		inverse := a.TermAs[Fun[A, A]]("L.inv")
		charts := a.Have(
			"the charts inside the overlap",
			"A₀ ⊆ A₀₁ ∧ "+
				"A₁ ⊆ A₀₁ ∧ "+
				"subring(field_ring(L), A₀) ∧ "+
				"subring(field_ring(L), A₁) ∧ "+
				"subring(«overlap», A₀) ∧ "+
				"comm_ring_on(«overlap»)",
			By(
				inField,
				pair,
				invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t),
				lattice_pair.BiaffineDef))
		ideal := a.Have(
			"m has finite colength over k",
			"ring_ideal(restrict_ring(field_ring(L), A₀), m) ∧ "+
				"finite_dimensional(restrict_ring(field_ring(L), k), "+
				"    quotient_module(restrict_module(regular_module(field_ring(L)), A₀), m))",
			By(
				maximal,
				nonzero,
				ring_ideal.MaximalIdealIdeal.At(chart0, m),
				a.Unfolded(dedekind0, chart_ideal.DedekindChartDef).At(m)))
		rational := a.Have(
			"m is rational, k being algebraically closed",
			"rational_ideal(field_ring(L), k, A₀, m) ∧ rational_ideal(«overlap», k, A₀, m)",
			By(
				closed,
				subfield,
				charts,
				kIn0,
				maximal,
				ideal,
				residue_points.ClosedConstantsResidues.Read(L).At(k, A0, m),
				quotient_ring.RationalIdealDef.At(R, k, A0, m),
				quotient_ring.RationalIdealDef.At(O, k, A0, m),
				module_record.RestrictRingTwice.At(R, A01, A0)))
		constants := a.Have(
			"k is a subfield of the overlap",
			"ring_subfield(«overlap», L.inv, k)",
			By(subfield, field.SubfieldRingSubfield.Read(L).At(k, A01)))
		φ, character := a.ObtainAs[Fun[A, A]](
			"taking residues modulo m is a k-character of the first chart with kernel m",
			"∃φ:(A → A). "+
				"    ring_homomorphism(restrict_ring(«overlap», A₀), restrict_ring(«overlap», k), φ) ∧ "+
				"    (∀c:A. c ∈ k ⇒ φ(c) = c) ∧ "+
				"    m = ring_kernel(L.zero, A₀, φ)",
			By(
				charts,
				constants,
				kIn0,
				rational,
				quotient_ring.FieldResiduesHomomorphism.At(O, k, inverse, A0, m)),
			Named("φ"))
		point := a.Have(
			"the rational point over m",
			"biaffine_rational_point(«overlap», k, A₀, A₁, (m, A₁ ∩ ideal_span(«overlap», m)))",
			By(
				pair,
				constants,
				kIn0,
				kIn1,
				character,
				biaffine_rational_point.AffineCharacterTransition.At(
					O, A0, A1, t, a.TermAs[A]("L.inv(t)"), k, inverse, φ)))
		witness := a.TermAs[Prod[Set[A], Set[A]]]("(m, A₁ ∩ ideal_span(«overlap», m))")
		first := a.Have(
			"the point's first ideal is m, which is not zero",
			"fst((m, A₁ ∩ ideal_span(«overlap», m))) = m ∧ fst((m, A₁ ∩ ideal_span(«overlap», m))) ≠ {L.zero}",
			By(Normalized, nonzero, pairs.Fst.At(m, a.TermAs[Set[A]]("A₁ ∩ ideal_span(«overlap», m)"))))
		a.Take(witness)
		a.Show(
			"so the point is regular",
			By(
				inField,
				pair,
				dedekind0,
				dedekind1,
				point,
				first,
				At(Read(DedekindPairRationalPointRegular, L), k, A0, A1, A01, t, witness)))
	}),
})}

// DedekindPairZerosPolesFinite — a nonzero function on a Dedekind pair whose
// overlap has L for its field of fractions has nonzero order at finitely many
// regular points. Where its order is not zero, the function or its inverse
// lies outside the local ring (RegularPointDiscreteValuation,
// valuation_order.InverseOrder), whose chart and ideal are a chart and one of
// its finitely many maximal ideals where that happens
// (chart_ideal.ZerosAndPolesFinite); a point off the first chart is the
// first chart with that ideal of the second, and a point on it is its first
// ideal and the second chart's share of the span of that ideal
// (biaffine_rational_point.RationalPointHomomorphism).
var DedekindPairZerosPolesFinite = dedekindPairZerosPolesFiniteThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairZerosPolesFinite",
	Key:  "prop_1d3223f1c9c40e10",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t g:A.",
		Hypotheses: []string{
			"subfield(L, k)",
			"fraction_field_carrier(field_ring(L), A₀₁)",
			"biaffine(«overlap», A₀, A₁, t, L.inv(t))",
			"k ⊆ A₀",
			"k ⊆ A₁",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
			"g ∈ L.carrier",
			"g ≠ L.zero",
		},
		Conclusion: "finite({P:prod(set(A), set(A)) | " +
			"        «rpPoint»(P) ∧ regular_point_order(field_ring(L), A₀, A₁, P, g) ≠ &0})",
		Abbrev: Abbrev{
			{Name: "bad", Text: "λS:set(A). " +
				"    {m:set(A) | " +
				"        maximal_ideal(restrict_ring(field_ring(L), S), m) ∧ " +
				"        (g ∉ subring_localization(field_ring(L), S, m) ∨ " +
				"            L.inv(g) ∉ subring_localization(field_ring(L), S, m))}"},
			{Name: "offFirst", Text: "λn:set(A). (A₀, n)"},
			{Name: "onFirst", Text: "λm:set(A). (m, A₁ ∩ ideal_span(«overlap», m))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t, g *Expr[A],
		subfield, fractions, pair, kIn0, kIn1, dedekind0, dedekind1, gIn, gNonzero Fact,
	) {
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		O := a.TermAs[RingOps[A]]("«overlap»")
		inverse := a.TermAs[Fun[A, A]]("L.inv")
		s := a.TermAs[A]("L.inv(t)")
		charts := a.Conjuncts(
			GroupPremises(
				fractions, pair, dedekind0, dedekind1, Read(DedekindPairChartData, L).At(k, A0, A1, A01, t)),
			"chart zero is a subring of L",
			"so is chart one",
			"L is the field of fractions of chart zero",
			"and of chart one",
			"chart zero's principal ideals have finite colength",
			"so do those of chart one")
		data := a.Have(
			"the chart data the order reads",
			"subfield(L, k) ∧ "+
				"subring(field_ring(L), A₀) ∧ "+
				"subring(field_ring(L), A₁) ∧ "+
				"k ⊆ A₀ ∧ "+
				"k ⊆ A₁ ∧ "+
				"fraction_field_carrier(field_ring(L), A₀) ∧ "+
				"fraction_field_carrier(field_ring(L), A₁) ∧ "+
				"(∀a:A. "+
				"    a ∈ A₀ ∧ a ≠ L.zero ⇒ "+
				"    finite_dimensional(restrict_ring(field_ring(L), k), "+
				"        quotient_module(restrict_module(regular_module(field_ring(L)), A₀), "+
				"            image(L.mul(a), A₀)))) ∧ "+
				"(∀a:A. "+
				"    a ∈ A₁ ∧ a ≠ L.zero ⇒ "+
				"    finite_dimensional(restrict_ring(field_ring(L), k), "+
				"        quotient_module(restrict_module(regular_module(field_ring(L)), A₁), "+
				"            image(L.mul(a), A₁))))",
			By(subfield, kIn0, kIn1, charts[0], charts[1], charts[2], charts[3], charts[4], charts[5]))
		gm := a.MemberOf[on.L](g, gIn)
		finite0 := a.Have(
			"finitely many bad maximal ideals of chart zero",
			"finite(«bad»(A₀))",
			By(
				subfield,
				kIn0,
				charts[0],
				charts[2],
				dedekind0,
				gIn,
				gNonzero,
				chart_ideal.ZerosAndPolesFinite.Read(L).At(k, A0, gm)))
		finite1 := a.Have(
			"and of chart one",
			"finite(«bad»(A₁))",
			By(
				subfield,
				kIn1,
				charts[1],
				charts[3],
				dedekind1,
				gIn,
				gNonzero,
				chart_ideal.ZerosAndPolesFinite.Read(L).At(k, A1, gm)))
		constants := a.Have(
			"k is a subfield of the overlap",
			"ring_subfield(«overlap», L.inv, k)",
			By(subfield, field.SubfieldRingSubfield.Read(L).At(k, A01)))
		inverseIn := a.Have(
			"the inverse of g lies in L",
			"L.inv(g) ∈ L.carrier",
			By(field.InvIn.Read(L).At(gm)))
		inverseOf := a.Have(
			"and is not zero",
			"L.inv(g) ≠ L.zero",
			ByArith(L, gIn, gNonzero, inverseIn))
		covered := a.Have(
			"a point of nonzero order comes from a bad ideal",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"«rpPoint»(P)", "regular_point_order(field_ring(L), A₀, A₁, P, g) ≠ &0"},
				Conclusion: "P ∈ image(«onFirst», «bad»(A₀)) ∪ image(«offFirst», «bad»(A₁))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				given := b.Conjuncts(
					b.Assume(),
					"P is a regular point",
					"g has nonzero order at P")
				point, nonzeroOrder := given[0], given[1]
				valuation := b.Conjuncts(
					GroupPremises(data, point, At(Read(RegularPointDiscreteValuation, L), k, A0, A1, A01, P)),
					"the order at P is a valuation",
					"the local ring by the order",
					"a member of P's ideal outside its square has order one",
					"P has a uniformizer")
				local := b.Conjuncts(
					GroupPremises(data, point, RegularPointLocalRing.Read(L).AsFact().At(k, A0, A1, A01, P)),
					"P's chart is a subring",
					"P's ideal is maximal there",
					"and invertible",
					"the local ring is a subring",
					"it holds the chart",
					"its maximal ideal is invertible",
					"P's powers inside the maximal ideal's",
					"those powers are fractional ideals of the local ring")
				order := b.TermAs[Fun[A, Int]]("regular_point_order(field_ring(L), A₀, A₁, P)")
				inverseOrder := b.Have(
					"the order of the inverse",
					"regular_point_order(field_ring(L), A₀, A₁, P, L.inv(g)) = "+
						"-regular_point_order(field_ring(L), A₀, A₁, P, g)",
					By(valuation[0], gIn, gNonzero, valuation_order.InverseOrder.Read(L).At(order)))
				outside := b.Have(
					"so g or its inverse leaves the local ring",
					"g ∉ point_local_ring(field_ring(L), A₀, A₁, P) ∨ "+
						"L.inv(g) ∉ point_local_ring(field_ring(L), A₀, A₁, P)",
					ByArith(
						nonzeroOrder,
						inverseOrder,
						GroupPremises(gIn, gNonzero, valuation[1].At(g)),
						GroupPremises(inverseIn, inverseOf, valuation[1].At(b.TermAs[A]("L.inv(g)")))))
				unit := b.Have(
					"the local ring as a localization",
					"g ∉ subring_localization(field_ring(L), point_chart(A₀, A₁, P), point_ideal(A₀, P)) ∨ "+
						"L.inv(g) ∉ subring_localization(field_ring(L), point_chart(A₀, A₁, P), point_ideal(A₀, P))",
					By(outside, PointLocalRingDef.At(R, A0, A1, P)))
				rational := b.Have(
					"P is a rational point",
					"biaffine_rational_point(«overlap», k, A₀, A₁, P)",
					By(point, lattice_pair_twist.BiaffineRegularPointDef.At(R, k, A0, A1, A01, P)))
				b.Cases(b.TermAs[Bool]("fst(P) = A₀"))
				b.When(
					"off the first chart, P comes from chart one",
					func(c *Argument, off Fact) {
						c.Show(
							"P is the image of its second ideal",
							BySets(
								off,
								unit,
								local[1],
								biaffine_rational_point.PointOffChartZero.At(A0, A1, P),
								pairs.PairEta.At(P)))
					})
				b.Otherwise(
					"on the first chart, P comes from chart zero",
					func(c *Argument, on0 Fact) {
						_, character := c.ObtainAs[Fun[A, A]](
							"P is the point of a k-character of the first chart",
							"∃φ:(A → A). "+
								"    ring_homomorphism(restrict_ring(«overlap», A₀), restrict_ring(«overlap», k), φ) ∧ "+
								"    (∀c:A. c ∈ k ⇒ φ(c) = c) ∧ "+
								"    P = (ring_kernel(L.zero, A₀, φ), A₁ ∩ ideal_span(«overlap», ring_kernel(L.zero, A₀, φ)))",
							By(
								rational,
								on0,
								pair,
								constants,
								kIn0,
								kIn1,
								biaffine_rational_point.RationalPointHomomorphism.At(O, A0, A1, t, s, k, inverse, P)),
							Named("φ"))
						shape := c.Have(
							"so P is the point over its first ideal",
							"P = (fst(P), A₁ ∩ ideal_span(«overlap», fst(P)))",
							By(
								Normalized,
								character,
								pairs.Fst.At(
									c.TermAs[Set[A]]("ring_kernel(L.zero, A₀, φ)"),
									c.TermAs[Set[A]]("A₁ ∩ ideal_span(«overlap», ring_kernel(L.zero, A₀, φ))"))))
						c.Show(
							"P is the image of its first ideal",
							BySets(on0, shape, unit, local[1], biaffine_rational_point.PointOnChartZero.At(A0, A1, P)))
					})
			}))
		zeros := a.TermAs[Set[Prod[Set[A], Set[A]]]](
			"{P:prod(set(A), set(A)) | «rpPoint»(P) ∧ regular_point_order(field_ring(L), A₀, A₁, P, g) ≠ &0}")
		images := a.TermAs[Set[Prod[Set[A], Set[A]]]](
			"image(«onFirst», «bad»(A₀)) ∪ image(«offFirst», «bad»(A₁))")
		onImage := a.TermAs[Set[Prod[Set[A], Set[A]]]]("image(«onFirst», «bad»(A₀))")
		offImage := a.TermAs[Set[Prod[Set[A], Set[A]]]]("image(«offFirst», «bad»(A₁))")
		finiteImages := a.Have(
			"the points of the bad ideals are finite",
			"finite(image(«onFirst», «bad»(A₀)) ∪ image(«offFirst», «bad»(A₁)))",
			By(
				finite0,
				finite1,
				finite_set.FiniteImage.At(
					a.TermAs[Fun[Set[A], Prod[Set[A], Set[A]]]]("«onFirst»"), a.TermAs[Set[Set[A]]]("«bad»(A₀)")),
				finite_set.FiniteImage.At(
					a.TermAs[Fun[Set[A], Prod[Set[A], Set[A]]]]("«offFirst»"), a.TermAs[Set[Set[A]]]("«bad»(A₁)")),
				finite_set.FiniteUnionImp.At(onImage, offImage)))
		inside := a.Have(
			"the points of nonzero order lie there",
			"{P:prod(set(A), set(A)) | "+
				"    «rpPoint»(P) ∧ regular_point_order(field_ring(L), A₀, A₁, P, g) ≠ &0} ⊆ "+
				"image(«onFirst», «bad»(A₀)) ∪ image(«offFirst», «bad»(A₁))",
			BySets(covered))
		a.Show(
			"so they are finitely many",
			By(finiteImages, inside, finite_set.FiniteSubset.At(zeros, images)))
	}),
})}

// DedekindPairIntegrality — over an algebraically closed field of constants a
// nonzero function on a Dedekind pair whose overlap has L for its field of
// fractions lies in both charts exactly when its order at every regular point
// is at least zero. A function of both charts lies in the local ring at every
// point. Conversely a ring is the meet of its localizations at its maximal
// ideals (subring_localization.IntersectionOfMaximalLocalizations): a nonzero
// maximal ideal of the first chart is the first ideal of a point
// (DedekindPairMaximalPoint), and one of the second chart holding the inverse
// of t is the second ideal of the point whose first ideal is the whole first
// chart; at a maximal ideal of the second chart missing the inverse of t the
// overlap, holding the first chart, already lies in the localization.
var DedekindPairIntegrality = dedekindPairIntegralityThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairIntegrality",
	Key:  "prop_d961fafbef291225",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t g:A.",
		Hypotheses: []string{
			"subfield(L, k)",
			"algebraically_closed_field(restrict_field(L, k))",
			"fraction_field_carrier(field_ring(L), A₀₁)",
			"biaffine(«overlap», A₀, A₁, t, L.inv(t))",
			"k ⊆ A₀",
			"k ⊆ A₁",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
			"g ∈ L.carrier",
			"g ≠ L.zero",
		},
		Conclusion: "g ∈ A₀ ∩ A₁ ⇔ " +
			"(∀P:prod(set(A), set(A)). «rpPoint»(P) ⇒ &0 ≤ regular_point_order(field_ring(L), A₀, A₁, P, g))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t, g *Expr[A],
		subfield, closed, fractions, pair, kIn0, kIn1, dedekind0, dedekind1, gIn, gNonzero Fact,
	) {
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		O := a.TermAs[RingOps[A]]("«overlap»")
		s := a.TermAs[A]("L.inv(t)")
		charts := a.Conjuncts(
			GroupPremises(
				fractions, pair, dedekind0, dedekind1, Read(DedekindPairChartData, L).At(k, A0, A1, A01, t)),
			"chart zero is a subring of L",
			"so is chart one",
			"L is the field of fractions of chart zero",
			"and of chart one",
			"chart zero's principal ideals have finite colength",
			"so do those of chart one")
		data := a.Have(
			"the chart data the order reads",
			"subfield(L, k) ∧ "+
				"subring(field_ring(L), A₀) ∧ "+
				"subring(field_ring(L), A₁) ∧ "+
				"k ⊆ A₀ ∧ "+
				"k ⊆ A₁ ∧ "+
				"fraction_field_carrier(field_ring(L), A₀) ∧ "+
				"fraction_field_carrier(field_ring(L), A₁) ∧ "+
				"(∀a:A. "+
				"    a ∈ A₀ ∧ a ≠ L.zero ⇒ "+
				"    finite_dimensional(restrict_ring(field_ring(L), k), "+
				"        quotient_module(restrict_module(regular_module(field_ring(L)), A₀), "+
				"            image(L.mul(a), A₀)))) ∧ "+
				"(∀a:A. "+
				"    a ∈ A₁ ∧ a ≠ L.zero ⇒ "+
				"    finite_dimensional(restrict_ring(field_ring(L), k), "+
				"        quotient_module(restrict_module(regular_module(field_ring(L)), A₁), "+
				"            image(L.mul(a), A₁))))",
			By(subfield, kIn0, kIn1, charts[0], charts[1], charts[2], charts[3], charts[4], charts[5]))
		inField := a.Have(
			"the overlap lies in L",
			"A₀₁ ⊆ L.carrier",
			By(fractions, field.FractionFieldCarrierDef.At(R, A01)))
		glued := a.Have(
			"the charts in the overlap, glued along t",
			"A₀ ⊆ A₀₁ ∧ A₁ ⊆ A₀₁ ∧ t ∈ A₀ ∧ L.inv(t) ∈ A₁ ∧ A₀₁ = ring_away(«overlap», A₁, L.inv(t))",
			By(
				inField,
				pair,
				invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t),
				lattice_pair.BiaffineDef.At(O, A0, A1, t, s)))
		coordinates := a.Have(
			"t and its nonzero inverse lie in L",
			"t ∈ L.carrier ∧ L.inv(t) ∈ L.carrier ∧ L.inv(t) ≠ L.zero",
			Derive(func(b *Argument) {
				members := b.Have(
					"t and its inverse lie in the overlap, so in L",
					"t ∈ L.carrier ∧ L.inv(t) ∈ L.carrier",
					BySets(inField, glued))
				b.Show(
					"t times its inverse is one",
					ByArith(L, members, pair, lattice_pair.BiaffineDef.At(O, A0, A1, t, s)))
			}))
		coordinateParts := a.Conjuncts(
			coordinates,
			"t lies in L",
			"so does its inverse",
			"which is not zero")
		inverseNonzero := coordinateParts[2]
		exchanged := a.Have(
			"exchanging the charts exchanges t and its inverse",
			"biaffine(«overlap», A₁, A₀, L.inv(t), L.inv(L.inv(t)))",
			By(
				Normalized,
				pair,
				lattice_pair.BiaffineSwap.At(O, A0, A1, t, s),
				field.InvInvOn.Read(L).At(a.MemberOf[on.L](t, coordinateParts[0]))))
		constants := a.Have(
			"k is a subfield of the overlap",
			"ring_subfield(«overlap», L.inv, k)",
			By(subfield, field.SubfieldRingSubfield.Read(L).At(k, A01)))
		atPoint := a.Have(
			"the local ring by the order, point by point",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"«rpPoint»(P)"},
				Conclusion: "point_chart(A₀, A₁, P) ⊆ point_local_ring(field_ring(L), A₀, A₁, P) ∧ " +
					"(g ∈ point_local_ring(field_ring(L), A₀, A₁, P) ⇔ " +
					"    &0 ≤ regular_point_order(field_ring(L), A₀, A₁, P, g))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				point := b.Assume()
				b.Show(
					"the local ring holds the chart, and the order reads it",
					By(
						gIn,
						gNonzero,
						GroupPremises(data, point, RegularPointLocalRing.Read(L).AsFact().At(k, A0, A1, A01, P)),
						GroupPremises(data, point, At(Read(RegularPointDiscreteValuation, L), k, A0, A1, A01, P))))
			}))
		a.Iff()
		a.Forward(
			"a function of both charts is regular everywhere",
			func(b *Argument, both Fact) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				point := b.Assume()
				inChart := b.Have(
					"P's chart is one of the two charts, both holding g",
					"g ∈ point_chart(A₀, A₁, P)",
					BySets(both, biaffine_rational_point.PointChartDef.At(A0, A1, P)))
				inLocal := b.Have(
					"so g lies in the local ring at P",
					"g ∈ point_local_ring(field_ring(L), A₀, A₁, P)",
					BySets(point, inChart, atPoint.At(P)))
				b.Show(
					"where its order is at least zero",
					By(point, inLocal, atPoint.At(P)))
			})
		a.Backward(
			"regular everywhere: in every localization",
			func(b *Argument, everywhere Fact) {
				local := b.Have(
					"g lies in the local ring at every regular point",
					Statement{
						Binders:    "∀P:prod(set(A), set(A)).",
						Hypotheses: []string{"«rpPoint»(P)"},
						Conclusion: "g ∈ subring_localization(field_ring(L), point_chart(A₀, A₁, P), point_ideal(A₀, P))",
					},
					Derive(func(c *Argument) {
						P := c.FixAs[Prod[Set[A], Set[A]]]("P")
						point := c.Assume()
						c.Show(
							"its order there is at least zero",
							By(point, everywhere.At(P), atPoint.At(P), PointLocalRingDef.At(R, A0, A1, P)))
					}))
				// a function of L lies in the localization of a chart at its
				// zero ideal, the chart's field of fractions being L
				atZero := b.Have(
					"g in both localizations at zero",
					"g ∈ subring_localization(field_ring(L), A₀, {L.zero}) ∧ "+
						"g ∈ subring_localization(field_ring(L), A₁, {L.zero})",
					Derive(func(c *Argument) {
						_, _, first := c.Obtain2As[A, A](
							"g is a fraction p / q of chart zero",
							"∃p q:A. p ∈ A₀ ∧ q ∈ A₀ ∧ q ≠ L.zero ∧ g * q = p",
							By(gIn, charts[2], field.FractionFieldCarrierDef.At(R, A0)))
						_, _, second := c.Obtain2As[A, A](
							"and a fraction u / v of chart one",
							"∃u v:A. u ∈ A₁ ∧ v ∈ A₁ ∧ v ≠ L.zero ∧ g * v = u",
							By(gIn, charts[3], field.FractionFieldCarrierDef.At(R, A1)))
						zero := c.TermAs[Set[A]]("{L.zero}")
						c.Show(
							"a nonzero denominator lies off the zero ideal",
							BySets(
								gIn,
								first,
								second,
								subring_localization.SubringLocalizationDef.At(R, A0, zero),
								subring_localization.SubringLocalizationDef.At(R, A1, zero)))
					}))
				inFirst := b.Have(
					"so g lies in the first chart",
					"g ∈ A₀",
					Derive(func(c *Argument) {
						allMaximal := c.Have(
							"at each maximal ideal of the first chart",
							Statement{
								Binders:    "∀m:set(A).",
								Hypotheses: []string{"maximal_ideal(restrict_ring(field_ring(L), A₀), m)"},
								Conclusion: "g ∈ subring_localization(field_ring(L), A₀, m)",
							},
							Derive(func(d *Argument) {
								m := d.FixAs[Set[A]]("m")
								maximal := d.Assume()
								d.Cases(d.TermAs[Bool]("m = {L.zero}"))
								d.When(
									"at the zero ideal g is a fraction of the chart",
									func(e *Argument, zero Fact) {
										e.Show(
											"g is a fraction of the first chart",
											By(Normalized, zero, atZero))
									})
								d.Otherwise(
									"a nonzero m: the regular point over m",
									func(e *Argument, nonzero Fact) {
										P, point := e.ObtainAs[Prod[Set[A], Set[A]]](
											"a regular point with first ideal m",
											"∃P:prod(set(A), set(A)). «rpPoint»(P) ∧ fst(P) = m",
											By(
												subfield,
												closed,
												inField,
												pair,
												kIn0,
												kIn1,
												dedekind0,
												dedekind1,
												maximal,
												nonzero,
												At(Read(DedekindPairMaximalPoint, L), k, A0, A1, A01, t, m)),
											Named("P"))
										proper := e.Have(
											"m is proper, so P lies on the first chart with ideal m",
											"point_chart(A₀, A₁, P) = A₀ ∧ point_ideal(A₀, P) = m",
											By(
												point,
												maximal,
												charts[0],
												comm_ring.SubringOne.At(R, A0),
												ring_ideal.MaximalIdealProper.At(a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₀)"), m),
												biaffine_rational_point.PointOnChartZero.At(A0, A1, P)))
										e.Show(
											"g lies in the local ring at P",
											By(point, proper, local.At(P)))
									})
							}))
						c.Show(
							"the chart is the meet of its localizations",
							By(
								gIn,
								charts[0],
								allMaximal,
								subring_localization.IntersectionOfMaximalLocalizations.Read(L).At(A0, a.MemberOf[on.L](g, gIn))))
					}))
				inSecond := b.Have(
					"so g lies in the second chart",
					"g ∈ A₁",
					Derive(func(c *Argument) {
						chart1 := c.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₁)")
						commutative := c.Have(
							"the second chart is a commutative ring",
							"comm_ring_on(restrict_ring(field_ring(L), A₁))",
							By(charts[1], comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(A1)))
						allMaximal := c.Have(
							"at each maximal ideal of the second chart",
							Statement{
								Binders:    "∀n:set(A).",
								Hypotheses: []string{"maximal_ideal(restrict_ring(field_ring(L), A₁), n)"},
								Conclusion: "g ∈ subring_localization(field_ring(L), A₁, n)",
							},
							Derive(func(d *Argument) {
								n := d.FixAs[Set[A]]("n")
								maximal := d.Assume()
								d.Cases(d.TermAs[Bool]("L.inv(t) ∈ n"))
								d.When(
									"the inverse of t in n: a point off the first chart",
									func(e *Argument, holds Fact) {
										nonzero := e.Have(
											"so n is not zero",
											"n ≠ {L.zero}",
											BySets(holds, inverseNonzero))
										Q, swapped := e.ObtainAs[Prod[Set[A], Set[A]]](
											"n as a point of the exchanged charts",
											"∃Q:prod(set(A), set(A)). biaffine_regular_point(field_ring(L), k, A₁, A₀, A₀₁, Q) ∧ fst(Q) = n",
											By(
												subfield,
												closed,
												inField,
												exchanged,
												kIn0,
												kIn1,
												dedekind0,
												dedekind1,
												maximal,
												nonzero,
												At(Read(DedekindPairMaximalPoint, L), k, A1, A0, A01, s, n)),
											Named("Q"))
										rationalQ := e.Have(
											"Q on the exchanged charts",
											"biaffine_rational_point(«overlap», k, A₁, A₀, Q) ∧ snd(Q) = A₀",
											By(
												swapped,
												holds,
												maximal,
												charts[1],
												exchanged,
												constants,
												kIn0,
												kIn1,
												comm_ring.SubringOne.At(R, A1),
												ring_ideal.MaximalIdealProper.At(chart1, n),
												lattice_pair_twist.BiaffineRegularPointDef.At(R, k, A1, A0, A01, Q),
												biaffine_rational_point.RationalPointOverlap.At(
													O, A1, A0, s, e.TermAs[A]("L.inv(L.inv(t))"), k, e.TermAs[Fun[A, A]]("L.inv"), Q)))
										off := e.TermAs[Prod[Set[A], Set[A]]]("(A₀, n)")
										exchangedParts := e.Conjuncts(
											rationalQ,
											"Q is a rational point of the exchanged charts",
											"its second ideal is all of the first chart")
										swappedParts := e.Conjuncts(
											swapped,
											"Q is a regular point of the exchanged charts",
											"its first ideal is n")
										rationalP := e.Simplified(
											GroupPremises(
												exchangedParts[0],
												biaffine_rational_point.RationalPointSwap.At(O, k, A1, A0, Q)),
											Fwd(exchangedParts[1]),
											Fwd(swappedParts[1]))
										firstNonzero := e.Have(
											"its first ideal, the first chart, is not zero",
											"fst((A₀, n)) ≠ {L.zero}",
											BySets(charts[0], field.OneNotZeroOn.Read(L), comm_ring.SubringOne.At(R, A0), pairs.Fst.At(A0, n)))
										regular := e.Have(
											"so it is a regular point",
											"«rpPoint»((A₀, n))",
											By(
												inField,
												pair,
												dedekind0,
												dedekind1,
												rationalP,
												firstNonzero,
												At(Read(DedekindPairRationalPointRegular, L), k, A0, A1, A01, t, off)))
										e.Show(
											"so g lies in the localization at n",
											By(
												regular,
												local.At(off),
												pairs.Fst.At(A0, n),
												pairs.Snd.At(A0, n),
												biaffine_rational_point.PointOffChartZero.At(A0, A1, off)))
									})
								d.Otherwise(
									"the inverse of t misses n",
									func(e *Argument, misses Fact) {
										away := e.Have(
											"g in the second chart, t's inverse inverted",
											"g ∈ ring_away(«overlap», A₁, L.inv(t))",
											BySets(inFirst, glued))
										power, cleared := e.ObtainAs[Nat](
											"a power of the inverse of t carries g into the second chart",
											"∃j:num. monoid_pow(L.mul, L.one, L.inv(t), j) * g ∈ A₁",
											By(away, ring_away.RingAwayMember.At(O, A1, s, g)),
											Named("j"))
										inverseIn := e.Have(
											"the inverse of t lies in the second chart",
											"L.inv(t) ∈ A₁",
											By(glued))
										prime := e.Have(
											"n is a prime ideal of the second chart",
											"prime_ideal(restrict_ring(field_ring(L), A₁), n)",
											By(maximal, ring_ideal.MaximalIsPrime.Read(commutative).At(n)))
										denominator := e.Have(
											"its powers lie in the chart, outside n",
											"monoid_pow(L.mul, L.one, L.inv(t), j) ∈ A₁ ∧ monoid_pow(L.mul, L.one, L.inv(t), j) ∉ n",
											By(
												misses,
												inverseIn,
												prime,
												comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(commutative)).At(
													e.MemberOf[on.Any](s, inverseIn), power),
												At(Read(ring_ideal.PrimeIdealPow, commutative), n, s, power)))
										powerIn := e.Have(
											"that power lies in L",
											"monoid_pow(L.mul, L.one, L.inv(t), j) ∈ L.carrier",
											BySets(denominator, charts[1], comm_ring.SubringSubset.At(R, A1)))
										commute := e.Have(
											"g times the power is the power times g",
											"g * monoid_pow(L.mul, L.one, L.inv(t), j) = monoid_pow(L.mul, L.one, L.inv(t), j) * g",
											ByArith(L, gIn, powerIn))
										e.Show(
											"so g is a fraction with denominator off n",
											BySets(
												gIn,
												cleared,
												denominator,
												commute,
												subring_localization.SubringLocalizationDef.At(R, A1, n)))
									})
							}))
						c.Show(
							"the chart is the meet of its localizations",
							By(
								gIn,
								charts[1],
								allMaximal,
								subring_localization.IntersectionOfMaximalLocalizations.Read(L).At(A1, a.MemberOf[on.L](g, gIn))))
					}))
				b.Show(
					"so g lies in both charts",
					BySets(inFirst, inSecond))
			})
	}),
})}

// DedekindPairInSubfield — a Dedekind pair of charts in L whose overlap has
// the subfield K for its field of fractions is a Dedekind pair over K: L
// restricted to K is a field whose ring is L's ring restricted to K, k is a
// subfield of it with the same restriction, the overlap has it for field of
// fractions, the charts glue over it as over L, and each chart is a Dedekind
// chart over it. Restriction to K changes no ring structure on a subset of K,
// and a nonzero ideal of a chart inside K invertible over L is invertible over
// K (fractional_ideal.InvertibleFieldRestriction).
var DedekindPairInSubfield = dedekindPairInSubfieldThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairInSubfield",
	Key:  "prop_41e8c446e66349ce",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀k K A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"subfield(L, k)",
			"subfield(L, K)",
			"fraction_field_carrier(«functions», A₀₁)",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
			"k ⊆ A₀",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
		},
		Conclusion: "field_on(restrict_field(L, K)) ∧ " +
			"«functions» = field_ring(restrict_field(L, K)) ∧ " +
			"restrict_field(L, K).carrier = K ∧ " +
			"restrict_field(L, K).zero = L.zero ∧ " +
			"restrict_field(L, K).inv = L.inv ∧ " +
			"subfield(restrict_field(L, K), k) ∧ " +
			"restrict_field(restrict_field(L, K), k) = restrict_field(L, k) ∧ " +
			"fraction_field_carrier(field_ring(restrict_field(L, K)), A₀₁) ∧ " +
			"biaffine(restrict_ring(field_ring(restrict_field(L, K)), A₀₁), " +
			"    A₀, " +
			"    A₁, " +
			"    t, " +
			"    restrict_field(L, K).inv(t)) ∧ " +
			"dedekind_chart(restrict_field(L, K), k, A₀) ∧ " +
			"dedekind_chart(restrict_field(L, K), k, A₁)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A Dedekind chart of L inside a subfield K is a Dedekind chart of L
		// restricted to K: its ideals and their colengths do not change, and an
		// invertible ideal stays invertible.
		restricts := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀k K S:set(A).",
			Hypotheses: []string{
				"subfield(L, K)",
				"subring(field_ring(L), S)",
				"S ⊆ K",
				"dedekind_chart(L, k, S)",
			},
			Conclusion: "dedekind_chart(restrict_field(L, K), k, S)",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, K, S *Expr[Set[A]],
			subfield, subring, inside, dedekind Fact,
		) {
			lops := a.TermAs[FieldOps[A]]("L")
			restricted := a.TermAs[FieldOps[A]]("restrict_field(L, K)")
			records := a.Have(
				"restriction to K keeps the structures",
				"restrict_ring(«ringK», S) = restrict_ring(field_ring(L), S) ∧ "+
					"restrict_module(regular_module(«ringK»), S) = "+
					"restrict_module(regular_module(field_ring(L)), S) ∧ "+
					"restrict_ring(«ringK», k) = restrict_ring(field_ring(L), k) ∧ "+
					"restrict_field(L, K).zero = L.zero",
				By(
					field.RestrictFieldRecords.At(lops, K, S),
					field.RestrictFieldRecords.At(lops, K, k),
					field.RestrictFieldDef.At(lops, K)))
			ideals := a.Have(
				"the nonzero ideals of S over K",
				Statement{
					Binders: "∀I:set(A).",
					Hypotheses: []string{
						"ring_ideal(restrict_ring(«ringK», S), I)",
						"I ≠ {restrict_field(L, K).zero}",
					},
					Conclusion: "invertible_fractional(«ringK», S, I) ∧ " +
						"finite_dimensional(restrict_ring(«ringK», k), " +
						"    quotient_module(restrict_module(regular_module(«ringK»), S), I))",
				},
				Derive(func(b *Argument) {
					I := b.FixAs[Set[A]]("I")
					given := b.Conjuncts(
						b.Simplified(b.Assume(), Fwd(records)),
						"I is an ideal of S",
						"I is not zero")
					overL := b.Have(
						"over L, as an ideal of a Dedekind chart",
						"invertible_fractional(field_ring(L), S, I) ∧ "+
							"finite_dimensional(restrict_ring(field_ring(L), k), "+
							"    quotient_module(restrict_module(regular_module(field_ring(L)), S), I))",
						By(given[0], given[1], b.Unfolded(dedekind, chart_ideal.DedekindChartDef).At(I)))
					subsetK := b.Have(
						"and I lies in S, so in K",
						"I ⊆ K",
						BySets(
							given[0],
							inside,
							ring_ideal.IdealSubset.At(b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), S)"), I)))
					b.Show(
						"invertibility restricts to K",
						By(
							Normalized,
							records,
							overL,
							subsetK,
							subfield,
							subring,
							inside,
							given[1],
							At(Read(fractional_ideal.InvertibleFieldRestriction, L), K, S, I)))
				}))
			a.Show(
				"so S is a Dedekind chart over K",
				By(ideals, chart_ideal.DedekindChartDef.At(restricted, k, S)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, K, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			subfieldk, subfieldK, fractions, pair, kIn0, dedekind0, dedekind1 Fact,
		) {
			lops := a.TermAs[FieldOps[A]]("L")
			functions := a.TermAs[RingOps[A]]("«functions»")
			ring := a.Have(
				"the field L restricted to K",
				"field_on(restrict_field(L, K)) ∧ "+
					"«functions» = «ringK» ∧ "+
					"restrict_field(L, K).carrier = K ∧ "+
					"restrict_field(L, K).zero = L.zero ∧ "+
					"restrict_field(L, K).inv = L.inv ∧ "+
					"K ⊆ L.carrier",
				By(
					subfieldK,
					field.SubfieldFieldOn.Read(L).At(K),
					field.RestrictFieldRing.At(lops, K),
					field.RestrictFieldDef.At(lops, K)))
			inK := a.Have(
				"the pair inside K",
				"A₀₁ ⊆ K ∧ A₀ ⊆ K ∧ A₁ ⊆ K ∧ k ⊆ K ∧ subring(field_ring(L), A₀) ∧ subring(field_ring(L), A₁)",
				Derive(func(b *Argument) {
					overlap := b.Have(
						"the overlap lies in K, the ring of fractions it has",
						"A₀₁ ⊆ K",
						By(fractions, field.FractionFieldCarrierDef.At(functions, A01)))
					inField := b.Have(
						"so it lies in L",
						"A₀₁ ⊆ L.carrier",
						BySets(overlap, ring))
					charts := b.Have(
						"the charts inside the overlap",
						"A₀ ⊆ A₀₁ ∧ A₁ ⊆ A₀₁ ∧ subring(field_ring(L), A₀) ∧ subring(field_ring(L), A₁)",
						By(pair, inField, invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)))
					b.Show(
						"so do the charts and k",
						BySets(overlap, charts, kIn0))
				}))
			restricted := a.Have(
				"k and the pair over K",
				"subfield(restrict_field(L, K), k) ∧ "+
					"restrict_field(restrict_field(L, K), k) = restrict_field(L, k) ∧ "+
					"fraction_field_carrier(«ringK», A₀₁) ∧ "+
					"biaffine(restrict_ring(«ringK», A₀₁), A₀, A₁, t, restrict_field(L, K).inv(t))",
				By(
					Normalized,
					subfieldk,
					inK,
					ring,
					fractions,
					pair,
					field.SubfieldRestrict.At(lops, K, k),
					field.RestrictFieldTwice.At(lops, K, k),
					field.RestrictFieldRecords.At(lops, K, A01)))
			a.Show(
				"and each chart is a Dedekind chart over K",
				By(
					L,
					ring,
					restricted,
					subfieldK,
					inK,
					dedekind0,
					dedekind1,
					At(restricts, lops, k, K, A0),
					At(restricts, lops, k, K, A1)))
		})
	}),
})}

// DedekindPairPoints — on a Dedekind pair of charts over an algebraically
// closed field of constants k, with function field K, the order at each
// regular point is a discrete valuation of K: the local ring at the point is
// the functions of order at least zero, a member of the point's ideal outside
// its square has order one, and such a uniformizer exists. A nonzero function
// has nonzero order at finitely many points, and it lies in both charts
// exactly when its order is nowhere negative. Over K the pair is a Dedekind
// pair whose overlap has K for its field of fractions
// (DedekindPairInSubfield), whose charts carry the data the order reads
// (DedekindPairChartData); there the order is a discrete valuation
// (RegularPointDiscreteValuation), zeros and poles are finite
// (DedekindPairZerosPolesFinite), and the charts are cut out by the orders
// (DedekindPairIntegrality).
var DedekindPairPoints = dedekindPairPointsThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairPoints",
	Key:  "prop_589dbfc7985fa60b",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k K A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"subfield(L, k)",
			"algebraically_closed_field(restrict_field(L, k))",
			"subfield(L, K)",
			"fraction_field_carrier(«functions», A₀₁)",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
			"k ⊆ A₀",
			"k ⊆ A₁",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
		},
		Conclusion: "(∀P:prod(set(A), set(A)). " +
			"    «pointK»(P) ⇒ " +
			"    valuation_order(«functions», «orderK»(P)) ∧ " +
			"    (∀g:A. " +
			"        g ∈ K ∧ g ≠ L.zero ⇒ " +
			"        (g ∈ point_local_ring(«functions», A₀, A₁, P) ⇔ &0 ≤ «orderK»(P, g))) ∧ " +
			"    (∀g:A. " +
			"        g ∈ point_ideal(A₀, P) ∧ " +
			"        g ∉ " +
			"        ideal_mul(restrict_ring(«functions», point_chart(A₀, A₁, P)), " +
			"            point_ideal(A₀, P), " +
			"            point_ideal(A₀, P)) ⇒ " +
			"        «orderK»(P, g) = &1) ∧ " +
			"    (∃g:A. g ∈ K ∧ g ≠ L.zero ∧ «orderK»(P, g) = &1)) ∧ " +
			"(∀g:A. " +
			"    g ∈ K ∧ g ≠ L.zero ⇒ " +
			"    finite({P:prod(set(A), set(A)) | «pointK»(P) ∧ «orderK»(P, g) ≠ &0}) ∧ " +
			"    (g ∈ A₀ ∩ A₁ ⇔ (∀P:prod(set(A), set(A)). «pointK»(P) ⇒ &0 ≤ «orderK»(P, g))))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, K, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		subfieldk, closed, subfieldK, fractions, pair, kIn0, kIn1, dedekind0, dedekind1 Fact,
	) {
		over := a.Conjuncts(
			GroupPremises(
				subfieldk,
				subfieldK,
				fractions,
				pair,
				kIn0,
				dedekind0,
				dedekind1,
				Read(DedekindPairInSubfield, L).At(k, K, A0, A1, A01, t)),
			"L restricted to K is a field",
			"whose ring is the ring of functions",
			"with carrier K",
			"with L's zero",
			"and L's inverse",
			"k is a subfield of it",
			"with the same restriction",
			"the overlap has K for its field of fractions",
			"the charts glue over K",
			"chart zero is a Dedekind chart over K",
			"so is chart one")
		fieldK := over[0]
		charts := a.Conjuncts(
			GroupPremises(
				over[7], over[8], over[9], over[10], Read(DedekindPairChartData, fieldK).At(k, A0, A1, A01, t)),
			"chart zero is a subring of K",
			"so is chart one",
			"K is the field of fractions of chart zero",
			"and of chart one",
			"chart zero's principal ideals have finite colength",
			"so do those of chart one")
		data := a.Have(
			"the chart data over K",
			"subfield(restrict_field(L, K), k) ∧ "+
				"subring(«ringK», A₀) ∧ "+
				"subring(«ringK», A₁) ∧ "+
				"k ⊆ A₀ ∧ "+
				"k ⊆ A₁ ∧ "+
				"fraction_field_carrier(«ringK», A₀) ∧ "+
				"fraction_field_carrier(«ringK», A₁) ∧ "+
				"(∀a:A. "+
				"    a ∈ A₀ ∧ a ≠ restrict_field(L, K).zero ⇒ "+
				"    finite_dimensional(restrict_ring(«ringK», k), "+
				"        quotient_module(restrict_module(regular_module(«ringK»), A₀), "+
				"            image(restrict_field(L, K).mul(a), A₀)))) ∧ "+
				"(∀a:A. "+
				"    a ∈ A₁ ∧ a ≠ restrict_field(L, K).zero ⇒ "+
				"    finite_dimensional(restrict_ring(«ringK», k), "+
				"        quotient_module(restrict_module(regular_module(«ringK»), A₁), "+
				"            image(restrict_field(L, K).mul(a), A₁))))",
			By(over[5], kIn0, kIn1, charts[0], charts[1], charts[2], charts[3], charts[4], charts[5]))
		closedK := a.Have(
			"k is algebraically closed over K too",
			"algebraically_closed_field(restrict_field(restrict_field(L, K), k))",
			By(Normalized, closed, over[6]))
		a.Do(over[1].Rw())
		pointwise := a.Have(
			"the order at each point over K",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"biaffine_regular_point(«ringK», k, A₀, A₁, A₀₁, P)"},
				Conclusion: "valuation_order(«ringK», regular_point_order(«ringK», A₀, A₁, P)) ∧ " +
					"(∀g:A. " +
					"    g ∈ K ∧ g ≠ L.zero ⇒ " +
					"    (g ∈ point_local_ring(«ringK», A₀, A₁, P) ⇔ " +
					"        &0 ≤ regular_point_order(«ringK», A₀, A₁, P, g))) ∧ " +
					"(∀g:A. " +
					"    g ∈ point_ideal(A₀, P) ∧ " +
					"    g ∉ " +
					"    ideal_mul(restrict_ring(«ringK», point_chart(A₀, A₁, P)), " +
					"        point_ideal(A₀, P), " +
					"        point_ideal(A₀, P)) ⇒ " +
					"    regular_point_order(«ringK», A₀, A₁, P, g) = &1) ∧ " +
					"(∃g:A. g ∈ K ∧ g ≠ L.zero ∧ regular_point_order(«ringK», A₀, A₁, P, g) = &1)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				point := b.Assume()
				b.Show(
					"the order at a regular point of the charts over K",
					By(
						over[2],
						over[3],
						GroupPremises(data, point, At(Read(RegularPointDiscreteValuation, fieldK), k, A0, A1, A01, P))))
			}))
		functions := a.Have(
			"zeros, poles and regularity over K",
			Statement{
				Binders:    "∀g:A.",
				Hypotheses: []string{"g ∈ K", "g ≠ L.zero"},
				Conclusion: "finite({P:prod(set(A), set(A)) | " +
					"        biaffine_regular_point(«ringK», k, A₀, A₁, A₀₁, P) ∧ " +
					"        regular_point_order(«ringK», A₀, A₁, P, g) ≠ &0}) ∧ " +
					"(g ∈ A₀ ∩ A₁ ⇔ " +
					"    (∀P:prod(set(A), set(A)). " +
					"        biaffine_regular_point(«ringK», k, A₀, A₁, A₀₁, P) ⇒ " +
					"        &0 ≤ regular_point_order(«ringK», A₀, A₁, P, g)))",
			},
			Derive(func(b *Argument) {
				g := b.FixAs[A]("g")
				given := b.Conjuncts(
					b.Assume(),
					"g lies in K",
					"g is not zero")
				inK := b.Have(
					"g is a nonzero member of L restricted to K",
					"g ∈ restrict_field(L, K).carrier ∧ g ≠ restrict_field(L, K).zero",
					By(over[2], over[3], given[0], given[1]))
				b.Show(
					"the two theorems over K",
					By(
						GroupPremises(
							over[5],
							over[7],
							over[8],
							kIn0,
							kIn1,
							over[9],
							over[10],
							inK,
							At(Read(DedekindPairZerosPolesFinite, fieldK), k, A0, A1, A01, t, g)),
						GroupPremises(
							over[5],
							closedK,
							over[7],
							over[8],
							kIn0,
							kIn1,
							over[9],
							over[10],
							inK,
							At(Read(DedekindPairIntegrality, fieldK), k, A0, A1, A01, t, g))))
			}))
		a.Show(
			"the theorem over K",
			By(pointwise, functions))
	}),
})}

// DedekindPairInfinitelyManyPoints — a Dedekind pair over an algebraically
// closed field of constants k, whose first chart is of finite type over the
// polynomials k[t] in a transcendental t and whose function field K is finite
// over k(t), has infinitely many regular points. Over each of the infinitely
// many constants c avoiding the roots of one nonzero polynomial lies a
// maximal ideal of k[t], the kernel of the evaluation at c, and the first
// chart has a maximal ideal over it (ring_away.GenericLyingOver), the first
// ideal of a regular point (DedekindPairMaximalPoint) holding t - c; and t - c
// lies in a proper ideal for one constant c at most.
var DedekindPairInfinitelyManyPoints = dedekindPairInfinitelyManyPointsThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairInfinitelyManyPoints",
	Key:  "prop_47f27a2c484ecb9c",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀k K A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"subfield(L, k)",
			"algebraically_closed_field(restrict_field(L, k))",
			"subfield(L, K)",
			"fraction_field_carrier(«functions», A₀₁)",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
			"k ⊆ A₀",
			"k ⊆ A₁",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
			"¬algebraic_over(L, k, t)",
			"∃G:set(A). " +
				"    finite(G) ∧ A₀ = generated_subring(field_ring(L), polynomial_image(field_ring(L), k, t), G)",
			"finite_extension(L, field_adjoin(L, k, {t}), K)",
		},
		Conclusion: "infinite( " +
			"    {P:prod(set(A), set(A)) | biaffine_regular_point(«functions», k, A₀, A₁, A₀₁, P)})",
		Abbrev: Abbrev{
			{Name: "evaluations", Text: "λc:A. λφ:(A → A). " +
				"    ring_homomorphism(restrict_ring(field_ring(L), «line»), " +
				"        restrict_ring(field_ring(L), k), " +
				"        φ) ∧ " +
				"    (∀x:A. x ∈ k ⇒ φ(x) = x) ∧ " +
				"    φ(t) = c"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Over an algebraically closed k, a nonzero polynomial in a
		// transcendental t survives evaluation at all but finitely many
		// constants, and k is infinite.
		survives := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀k:set(A). ∀t d:A.",
			Hypotheses: []string{
				"subfield(L, k)",
				"algebraically_closed_field(restrict_field(L, k))",
				"t ∈ L.carrier",
				"¬algebraic_over(L, k, t)",
				"d ∈ polynomial_image(field_ring(L), k, t)",
				"d ≠ L.zero",
			},
			Conclusion: "infinite({c:A | " +
				"        c ∈ k ∧ " +
				"        (∃φ:(A → A). " +
				"            ring_homomorphism( " +
				"                restrict_ring(field_ring(L), polynomial_image(field_ring(L), k, t)), " +
				"                restrict_ring(field_ring(L), k), " +
				"                φ) ∧ " +
				"            (∀x:A. x ∈ k ⇒ φ(x) = x) ∧ " +
				"            φ(t) = c ∧ " +
				"            φ(d) ≠ L.zero)})",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k *Expr[Set[A]],
			t, d *Expr[A],
			subfield, closed, tIn, transcendental, dIn, dNonzero Fact,
		) {
			lops := a.TermAs[FieldOps[A]]("L")
			constants := a.Have(
				"k is an infinite subfield",
				"subring(field_ring(L), k) ∧ field_on(restrict_field(L, k)) ∧ infinite(k)",
				Derive(func(b *Argument) {
					fieldOn := b.Have(
						"k is a subring of L and a field",
						"subring(field_ring(L), k) ∧ field_on(restrict_field(L, k))",
						By(subfield, field.SubfieldSubring.At(lops, k), field.SubfieldFieldOn.Read(L).At(k)))
					parts := b.Conjuncts(
						fieldOn,
						"k is a subring of L",
						"k is a field")
					b.Show(
						"an algebraically closed field is infinite",
						By(
							fieldOn,
							closed,
							Read(finite_field.ClosedFieldInfinite, parts[1]),
							field.RestrictFieldDef.At(lops, k)))
				}))
			kParts := a.Conjuncts(
				constants,
				"k is a subring of L",
				"k is a field",
				"k is infinite")
			p, polynomial := a.ObtainAs[Fun[Nat, A]](
				"d as a polynomial p in t",
				"∃p:(num → A). "+
					"    polynomial_over(L.zero, k, p) ∧ "+
					"    polynomial_eval(L.add, L.zero, L.mul, L.one, p, t) = d ∧ "+
					"    (∀c:A. ∀v:(A → A). "+
					"        c ∈ k ∧ "+
					"        ring_homomorphism(restrict_ring(field_ring(L), polynomial_image(field_ring(L), k, t)), "+
					"            restrict_ring(field_ring(L), k), "+
					"            v) ∧ "+
					"        (∀x:A. x ∈ k ⇒ v(x) = x) ∧ "+
					"        v(t) = c ⇒ "+
					"        v(d) = polynomial_eval(L.add, L.zero, L.mul, L.one, p, c))",
				By(
					subfield,
					tIn,
					dIn,
					algebraic_element.PolynomialImageSpecializations.Read(L).At(k, a.MemberOf[on.L](t, tIn), d)),
				Named("p"))
			parts := a.Conjuncts(
				polynomial,
				"p is a polynomial over k",
				"its value at t is d",
				"evaluations read it")
			nonzero := a.Have(
				"p is not the zero polynomial, d not being zero",
				"p ≠ vec_zero(L.zero)",
				By(
					Normalized,
					dNonzero,
					parts[1],
					polynomial_evaluation.EvalVecZero.Read(field.RingOn.Read(L)).At(a.MemberOf[on.L](t, tIn))))
			domain := a.Have(
				"k is an integral domain",
				"integral_domain_on(restrict_ring(field_ring(L), k))",
				By(kParts[0], integral_domain.SubringOfFieldDomain.Read(L).At(k)))
			roots := a.Have(
				"p has finitely many roots in k",
				"finite(polynomial_roots(L.add, L.zero, L.mul, L.one, k, p))",
				By(parts[0], nonzero, At(Read(polynomial_roots.RootBound, domain), p)))
			rest := a.Have(
				"so infinitely many constants are no root of p",
				"infinite(k ∖ polynomial_roots(L.add, L.zero, L.mul, L.one, k, p))",
				By(
					kParts[2],
					roots,
					finite_set.InfiniteDiffFinite.At(
						k, a.TermAs[Set[A]]("polynomial_roots(L.add, L.zero, L.mul, L.one, k, p)"))))
			commutative := a.Have(
				"k is a commutative ring",
				"comm_ring_on(restrict_ring(field_ring(L), k))",
				By(kParts[0], comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(k)))
			identity := a.Have(
				"the identity of k is a ring map",
				"ring_homomorphism(restrict_ring(field_ring(L), k), restrict_ring(field_ring(L), k), λx:A. x)",
				By(commutative, Read(ring_homomorphism.RingHomIdentity, commutative)))
			lifts := a.Have(
				"evaluation off the roots of p",
				Statement{
					Binders:    "∀c:A.",
					Hypotheses: []string{"c ∈ k ∖ polynomial_roots(L.add, L.zero, L.mul, L.one, k, p)"},
					Conclusion: "c ∈ k ∧ " +
						"(∃φ:(A → A). " +
						"    ring_homomorphism(restrict_ring(field_ring(L), polynomial_image(field_ring(L), k, t)), " +
						"        restrict_ring(field_ring(L), k), " +
						"        φ) ∧ " +
						"    (∀x:A. x ∈ k ⇒ φ(x) = x) ∧ " +
						"    φ(t) = c ∧ " +
						"    φ(d) ≠ L.zero)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[A]("c")
					off := b.Have(
						"c is a constant that is no root of p",
						"c ∈ k ∧ polynomial_eval(L.add, L.zero, L.mul, L.one, p, c) ≠ L.zero",
						BySets(
							b.Assume(),
							polynomial_roots.PolynomialRootsDef.At(
								b.TermAs[Fun2[A, A, A]]("L.add"),
								b.TermAs[A]("L.zero"),
								b.TermAs[Fun2[A, A, A]]("L.mul"),
								b.TermAs[A]("L.one"),
								k,
								p)))
					φ, evaluation := b.ObtainAs[Fun[A, A]](
						"k[t] has a k-character sending t to c, t being transcendental",
						"∃φ:(A → A). "+
							"    ring_homomorphism(restrict_ring(field_ring(L), polynomial_image(field_ring(L), k, t)), "+
							"        restrict_ring(field_ring(L), k), "+
							"        φ) ∧ "+
							"    (∀x:A. x ∈ k ⇒ φ(x) = x) ∧ "+
							"    φ(t) = c",
						By(
							kParts[0],
							tIn,
							transcendental,
							identity,
							off,
							algebraic_element.TranscendentalLift.Read(L).At(
								b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), k)"),
								k,
								b.TermAs[Fun[A, A]]("λx:A. x"),
								b.MemberOf[on.L](t, tIn),
								c)),
						Named("φ"))
					b.Show(
						"it sends d to p(c), which is not zero",
						By(off, evaluation, parts[2].At(c, φ)))
				}))
			offRoots := a.TermAs[Set[A]]("k ∖ polynomial_roots(L.add, L.zero, L.mul, L.one, k, p)")
			surviving := a.TermAs[Set[A]]("{c:A | " +
				"    c ∈ k ∧ " +
				"    (∃φ:(A → A). " +
				"        ring_homomorphism(restrict_ring(field_ring(L), polynomial_image(field_ring(L), k, t)), " +
				"            restrict_ring(field_ring(L), k), " +
				"            φ) ∧ " +
				"        (∀x:A. x ∈ k ⇒ φ(x) = x) ∧ " +
				"        φ(t) = c ∧ " +
				"        φ(d) ≠ L.zero)}")
			inside := a.Have(
				"the constants off the roots of p",
				"k ∖ polynomial_roots(L.add, L.zero, L.mul, L.one, k, p) ⊆ "+
					"{c:A | "+
					"    c ∈ k ∧ "+
					"    (∃φ:(A → A). "+
					"        ring_homomorphism(restrict_ring(field_ring(L), polynomial_image(field_ring(L), k, t)), "+
					"            restrict_ring(field_ring(L), k), "+
					"            φ) ∧ "+
					"        (∀x:A. x ∈ k ⇒ φ(x) = x) ∧ "+
					"        φ(t) = c ∧ "+
					"        φ(d) ≠ L.zero)}",
				BySets(lifts))
			a.Show(
				"so such constants are infinitely many",
				By(
					rest,
					inside,
					finite_set.InfiniteDef.At(offRoots),
					finite_set.InfiniteDef.At(surviving),
					finite_set.FiniteSubset.At(offRoots, surviving)))
		})
		// A proper ideal of a chart holding k holds t - c for one constant c
		// at most: the difference of two such is a constant in the ideal.
		fibres := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀k S H:set(A). ∀t c d:A.",
			Hypotheses: []string{
				"subfield(L, k)",
				"subring(field_ring(L), S)",
				"k ⊆ S",
				"maximal_ideal(restrict_ring(field_ring(L), S), H)",
				"t ∈ S",
				"c ∈ k",
				"d ∈ k",
				"t - c ∈ H",
				"t - d ∈ H",
			},
			Conclusion: "c = d",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, S, H *Expr[Set[A]],
			t, c, d *Expr[A],
			subfield, subring, kIn, maximal, tIn, cIn, dIn, first, second Fact,
		) {
			chart := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), S)")
			lops := a.TermAs[FieldOps[A]]("L")
			commutative := a.Have(
				"S is a commutative ring",
				"comm_ring_on(restrict_ring(field_ring(L), S))",
				By(subring, comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(S)))
			distinct := a.SupposeNot()
			ideal := a.Have(
				"H is an ideal of S missing one",
				"ring_ideal(restrict_ring(field_ring(L), S), H) ∧ L.one ∉ H",
				By(maximal, ring_ideal.MaximalIdealIdeal.At(chart, H), ring_ideal.MaximalIdealProper.At(chart, H)))
			inField := a.Have(
				"c, d and t lie in L",
				"c ∈ L.carrier ∧ d ∈ L.carrier ∧ t ∈ L.carrier",
				BySets(
					subring,
					kIn,
					cIn,
					dIn,
					tIn,
					comm_ring.SubringSubset.At(a.TermAs[RingOps[A]]("field_ring(L)"), S)))
			members := a.Have(
				"c - d and its inverse are constants",
				"c - d ∈ k ∧ L.inv(c - d) ∈ k",
				By(
					subfield,
					cIn,
					dIn,
					field.SubfieldSub.Read(L).At(k, c, d),
					field.SubfieldInv.At(lops, k, a.TermAs[A]("c - d"))))
			difference := a.Have(
				"so c - d lies in H",
				"c - d ∈ H",
				Derive(func(b *Argument) {
					equal := b.Have(
						"(t - d) - (t - c) is c - d",
						"(t - d) + -(t - c) = c - d",
						ByArith(L, inField))
					b.Show(
						"H is closed under differences",
						By(
							equal,
							first,
							second,
							ideal,
							At(Read(ring_ideal.IdealSub, commutative), H, a.TermAs[A]("t - d"), a.TermAs[A]("t - c"))))
				}))
			inverseIn := a.Have(
				"the inverse of c - d is a constant, so lies in S",
				"L.inv(c - d) ∈ S",
				BySets(kIn, members))
			unit := a.Have(
				"the inverse of c - d times c - d is one",
				"L.inv(c - d) * (c - d) = L.one",
				ByArith(L, inField, distinct))
			a.Show(
				"so one lies in H, a contradiction",
				By(
					ideal,
					unit,
					difference,
					inverseIn,
					ring_ideal.IdealMul.At(chart, H, a.TermAs[A]("L.inv(c - d)"), a.TermAs[A]("c - d"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, K, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			subfieldk, closed, subfieldK, fractions, pair, kIn0, kIn1, dedekind0, dedekind1, transcendental, finiteType, finite Fact,
		) {
			lops := a.TermAs[FieldOps[A]]("L")
			R := a.TermAs[RingOps[A]]("field_ring(L)")
			line := a.TermAs[Set[A]]("«line»")
			rational := a.TermAs[Set[A]]("field_adjoin(L, k, {t})")
			over := a.Conjuncts(
				GroupPremises(
					subfieldk,
					subfieldK,
					fractions,
					pair,
					kIn0,
					dedekind0,
					dedekind1,
					Read(DedekindPairInSubfield, L).At(k, K, A0, A1, A01, t)),
				"L restricted to K is a field",
				"whose ring is the ring of functions",
				"with carrier K",
				"with L's zero",
				"and L's inverse",
				"k is a subfield of it",
				"with the same restriction",
				"the overlap has K for its field of fractions",
				"the charts glue over K",
				"chart zero is a Dedekind chart over K",
				"so is chart one")
			fieldK := over[0]
			restricted := a.TermAs[FieldOps[A]]("restrict_field(L, K)")
			G, generated := a.UnpackAs[Set[A]](finiteType, "G")
			generators := a.Conjuncts(
				generated,
				"G is finite",
				"the first chart is generated over k[t] by G")
			inK := a.Have(
				"the overlap lies in K, which lies in L",
				"A₀₁ ⊆ K ∧ K ⊆ L.carrier",
				By(
					fractions,
					subfieldK,
					field.FractionFieldCarrierDef.At(a.TermAs[RingOps[A]]("«functions»"), A01),
					field.SubfieldSubset.At(lops, K)))
			charts := a.Have(
				"t, the first chart and the overlap",
				"A₀ ⊆ A₀₁ ∧ subring(field_ring(L), A₀) ∧ t ∈ A₀ ∧ A₀₁ ⊆ L.carrier",
				Derive(func(b *Argument) {
					inField := b.Have(
						"the overlap lies in L",
						"A₀₁ ⊆ L.carrier",
						BySets(inK))
					b.Show(
						"the chart rings of the pair",
						By(
							inField,
							pair,
							invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t),
							lattice_pair.BiaffineDef))
				}))
			tIn := a.Have(
				"t lies in K and in L",
				"t ∈ K ∧ t ∈ L.carrier",
				BySets(inK, charts))
			tParts := a.Conjuncts(
				tIn,
				"t lies in K",
				"t lies in L")
			tm := a.MemberOf[on.L](t, tParts[1])
			polynomials := a.Have(
				"k[t] is a subring of L holding k and t",
				"subring(field_ring(L), «line») ∧ k ⊆ «line» ∧ t ∈ «line»",
				By(subfieldk, algebraic_element.PolynomialImageRing.Read(L).At(k, tm)))
			inChart := a.Have(
				"k[t] and G lie in the first chart, which they generate",
				"«line» ∪ G ⊆ A₀",
				By(
					generators[1],
					charts,
					set_order.SubsetRefl.At(A0),
					algebraic_element.GeneratedSubringLeast.At(R, line, G, A0)))
			functions := a.Have(
				"k(t) inside K, the fractions of k[t]",
				"subfield(L, field_adjoin(L, k, {t})) ∧ "+
					"field_adjoin(L, k, {t}) ⊆ K ∧ "+
					"fraction_field_carrier(restrict_ring(field_ring(L), field_adjoin(L, k, {t})), «line»)",
				Derive(func(b *Argument) {
					adjoined := b.Have(
						"k(t) is a subfield of L",
						"subfield(L, field_adjoin(L, k, {t}))",
						By(subfieldk, algebraic_element.AdjoinElementSubfield.Read(L).At(k, tm)))
					within := b.Have(
						"K holds k and t, so k(t)",
						"k ⊆ K ∧ {t} ⊆ K",
						BySets(kIn0, charts, inK, tParts[0]))
					b.Show(
						"and k[t] has it for its field of fractions",
						By(
							adjoined,
							subfieldK,
							within,
							subfieldk,
							algebraic_element.AdjoinLeast.Read(L).At(k, b.TermAs[Set[A]]("{t}"), K),
							integral_element.RationalFunctionsFractionField.Read(L).At(k, tm)))
				}))
			overK := a.Have(
				"the tower k[t] ⊆ k(t) ⊆ K, over K",
				"subfield(restrict_field(L, K), field_adjoin(L, k, {t})) ∧ "+
					"subring(«ringK», «line») ∧ "+
					"fraction_field_carrier(restrict_ring(«ringK», field_adjoin(L, k, {t})), «line») ∧ "+
					"finite_extension(restrict_field(L, K), field_adjoin(L, k, {t}), restrict_field(L, K).carrier) ∧ "+
					"G ⊆ restrict_field(L, K).carrier",
				Derive(func(b *Argument) {
					sizes := b.Have(
						"k[t] and G lie in K",
						"«line» ⊆ K ∧ G ⊆ K",
						BySets(inChart, charts, inK))
					b.Show(
						"restriction to K keeps these",
						By(
							functions,
							polynomials,
							sizes,
							finite,
							over[2],
							field.SubfieldRestrict.At(lops, K, rational),
							comm_ring.SubringRestrict.At(R, line, K),
							field.RestrictFieldRing.At(lops, K),
							field.RestrictFieldRecords.At(lops, K, rational),
							field.RestrictFieldRecords.At(lops, K, K),
							field_extension.FiniteExtensionDef.At(lops, rational, K),
							field_extension.FiniteExtensionDef.At(
								restricted, rational, a.TermAs[Set[A]]("restrict_field(L, K).carrier"))))
				}))
			lifting := a.Have(
				"the generated subring over K is the first chart",
				"generated_subring(«ringK», «line», G) = A₀",
				Derive(func(b *Argument) {
					overKParts := b.Conjuncts(
						overK,
						"k(t) is a subfield over K",
						"k[t] is a subring over K",
						"of fraction field k(t)",
						"K is finite over k(t)",
						"G lies in K")
					structure := b.Conjuncts(
						GroupPremises(
							overKParts[1],
							overKParts[4],
							At(Read(algebraic_element.GeneratedSubringStructure, fieldK), line, G)),
						"the generated subring is a subring over K",
						"holding k[t] and G",
						"inside every subring over K holding them")
					chartInK := b.Have(
						"the first chart lies in K",
						"A₀ ⊆ K",
						BySets(charts, inK))
					chartOverK := b.Have(
						"the first chart, inside K",
						"subring(«ringK», A₀)",
						By(
							Normalized,
							charts,
							chartInK,
							comm_ring.SubringRestrict.At(R, A0, K),
							field.RestrictFieldRing.At(lops, K)))
					overL := b.Have(
						"the generated subring over K is a subring of L",
						"subring(field_ring(L), generated_subring(«ringK», «line», G))",
						By(
							inK,
							structure[0],
							field.RestrictFieldRing.At(lops, K),
							comm_ring.SubringOfRestrict.At(
								R, K, b.TermAs[Set[A]]("generated_subring(«ringK», «line», G)"))))
					b.Show(
						"each lies in the other",
						BySets(
							generators[1],
							inChart,
							structure[1],
							structure[2],
							chartOverK,
							overL,
							algebraic_element.GeneratedSubringLeast.At(
								R, line, G, b.TermAs[Set[A]]("generated_subring(«ringK», «line», G)"))))
				}))
			d, lyingOver := a.ObtainAs[A](
				"a d off which maximal ideals of k[t] lift",
				"∃d:A. "+
					"    d ∈ «line» ∧ "+
					"    d ≠ L.zero ∧ "+
					"    (∀m:set(A). "+
					"        maximal_ideal(restrict_ring(field_ring(L), «line»), m) ∧ d ∉ m ⇒ "+
					"        ∃n:set(A). maximal_ideal(restrict_ring(field_ring(L), A₀), n) ∧ «line» ∩ n = m)",
				By(
					over[3],
					lifting,
					overK,
					generators[0],
					field.RestrictFieldRecords.At(lops, K, line),
					field.RestrictFieldRecords.At(lops, K, A0),
					At(Read(ring_away.GenericLyingOver, fieldK), rational, line, G)),
				Named("d"))
			dParts := a.Conjuncts(
				lyingOver,
				"d lies in k[t]",
				"d is not zero",
				"maximal ideals off d lift to the chart")
			good := a.Have(
				"infinitely many constants avoid d",
				"infinite({c:A | c ∈ k ∧ (∃φ:(A → A). «evaluations»(c, φ) ∧ φ(d) ≠ L.zero)})",
				By(
					L,
					subfieldk,
					closed,
					tParts[1],
					transcendental,
					dParts[0],
					dParts[1],
					At(survives, lops, k, t, d)))
			constantsSub := a.Have(
				"k a subfield, and t no constant",
				"ring_subfield(field_ring(L), L.inv, k) ∧ subring(field_ring(L), k) ∧ t ∉ k",
				By(
					subfieldk,
					transcendental,
					field.SubfieldRingSubfield.Read(L).At(k, line),
					field.RingSubfieldRestrict.At(R, line, a.TermAs[Fun[A, A]]("L.inv"), k),
					field.SubfieldSubring.At(lops, k),
					algebraic_element.MemberAlgebraic.Read(L).At(k, t)))
			closedK := a.Have(
				"k is algebraically closed over K too",
				"algebraically_closed_field(restrict_field(restrict_field(L, K), k))",
				By(Normalized, closed, over[6]))
			inFieldK := a.Have(
				"the overlap lies in L restricted to K",
				"A₀₁ ⊆ restrict_field(L, K).carrier",
				By(inK, over[2]))
			fibre := a.TermAs[Fun2[A, Prod[Set[A], Set[A]], Bool]](
				"λc:A. λP:prod(set(A), set(A)). " +
					"    maximal_ideal(restrict_ring(field_ring(L), A₀), fst(P)) ∧ t - c ∈ fst(P)")
			above := a.Have(
				"a regular point over each such constant",
				Statement{
					Binders:    "∀c:A.",
					Hypotheses: []string{"c ∈ {c:A | c ∈ k ∧ (∃φ:(A → A). «evaluations»(c, φ) ∧ φ(d) ≠ L.zero)}"},
					Conclusion: "∃P:prod(set(A), set(A)). " +
						"    P ∈ {P:prod(set(A), set(A)) | biaffine_regular_point(«functions», k, A₀, A₁, A₀₁, P)} ∧ " +
						"    maximal_ideal(restrict_ring(field_ring(L), A₀), fst(P)) ∧ " +
						"    t - c ∈ fst(P)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[A]("c")
					given := b.Conjuncts(
						b.Simplified(b.Assume()),
						"c is a constant",
						"with an evaluation at c not killing d")
					φ, evaluation := b.UnpackAs[Fun[A, A]](given[1], "φ")
					evalParts := b.Conjuncts(
						evaluation,
						"φ is a ring map of k[t] to k",
						"fixing k",
						"sending t to c",
						"not killing d")
					kernel := b.TermAs[Set[A]]("ring_kernel(L.zero, «line», φ)")
					maximal := b.Have(
						"the kernel of φ is a rational, so maximal, ideal of k[t]",
						"maximal_ideal(restrict_ring(field_ring(L), «line»), ring_kernel(L.zero, «line», φ))",
						By(
							field.RingOn.Read(L),
							constantsSub,
							polynomials,
							evalParts[0],
							evalParts[1],
							quotient_ring.KernelFieldResidues.At(R, k, b.TermAs[Fun[A, A]]("L.inv"), line, φ),
							quotient_ring.FieldResiduesMaximal.At(R, k, b.TermAs[Fun[A, A]]("L.inv"), line, kernel)))
					cInLine := b.Have(
						"c is a constant, in k[t] and in L",
						"c ∈ «line» ∧ c ∈ L.carrier",
						BySets(polynomials, given[0], subfieldk, field.SubfieldSubset.At(lops, k)))
					cParts := b.Conjuncts(
						cInLine,
						"c lies in k[t]",
						"c lies in L")
					minus := b.Have(
						"t - c is t plus the negative of c",
						"t - c = t + -c",
						ByArith(L, tParts[1], cParts[1]))
					tcInLine := b.Have(
						"so t - c lies in k[t]",
						"t - c ∈ «line»",
						By(
							Normalized,
							minus,
							polynomials,
							cParts[0],
							comm_ring.SubringNeg.At(R, line, c),
							comm_ring.SubringAdd.At(R, line, t, b.TermAs[A]("-c"))))
					killed := b.Have(
						"φ sends t - c to φ(t) - φ(c), which is c - c, zero",
						"φ(t - c) = L.zero",
						ByArith(
							L,
							cParts[1],
							evalParts[2],
							GroupPremises(given[0], evalParts[1].At(c)),
							GroupPremises(polynomials, cParts[0], At(Read(ring_homomorphism.MapSub, evalParts[0]), t, c))))
					kernelFacts := b.Have(
						"so t - c lies in the kernel of φ, and d does not",
						"t - c ∈ ring_kernel(L.zero, «line», φ) ∧ d ∉ ring_kernel(L.zero, «line», φ)",
						BySets(
							tcInLine,
							killed,
							evalParts[3],
							ring_homomorphism.RingKernelDef.At(b.TermAs[A]("L.zero"), line, φ)))
					n, nFacts := b.ObtainAs[Set[A]](
						"the kernel of φ lies under a maximal ideal n of the first chart",
						"∃n:set(A). "+
							"    maximal_ideal(restrict_ring(field_ring(L), A₀), n) ∧ "+
							"    «line» ∩ n = ring_kernel(L.zero, «line», φ)",
						By(maximal, kernelFacts, dParts[2].At(kernel)),
						Named("n"))
					nParts := b.Conjuncts(
						nFacts,
						"n is maximal in the first chart",
						"k[t] meets n in the kernel of φ")
					tcIn := b.Have(
						"so t - c lies in n",
						"t - c ∈ n",
						BySets(nParts[1], kernelFacts))
					tcNonzero := b.Have(
						"t - c is not zero, t being no constant",
						"t - c ≠ L.zero",
						Derive(func(e *Argument) {
							apart := e.Have(
								"t is not c, as c is a constant and t is not",
								"t ≠ c",
								BySets(constantsSub, given[0]))
							e.Show(
								"so their difference is not zero",
								ByArith(L, tParts[1], cParts[1], apart))
						}))
					nonzero := b.Have(
						"so n is not zero",
						"n ≠ {L.zero}",
						BySets(tcIn, tcNonzero))
					maximalK := b.Have(
						"n over K",
						"maximal_ideal(restrict_ring(«ringK», A₀), n) ∧ n ≠ {restrict_field(L, K).zero}",
						By(Normalized, nParts[0], nonzero, over[3], field.RestrictFieldRecords.At(lops, K, A0)))
					_, point := b.ObtainAs[Prod[Set[A], Set[A]]](
						"n is the first ideal of a regular point over K",
						"∃P:prod(set(A), set(A)). biaffine_regular_point(«ringK», k, A₀, A₁, A₀₁, P) ∧ fst(P) = n",
						By(
							over[5],
							closedK,
							inFieldK,
							over[8],
							kIn0,
							kIn1,
							over[9],
							over[10],
							maximalK,
							At(Read(DedekindPairMaximalPoint, fieldK), k, A0, A1, A01, t, n)),
						Named("P"))
					b.Show(
						"the point over n, in the ring of functions",
						By(point, over[1], nParts[0], tcIn))
				}))
			unique := a.Have(
				"one constant per point",
				Statement{
					Binders: "∀P:prod(set(A), set(A)). ∀x y:A.",
					Hypotheses: []string{
						"x ∈ k",
						"y ∈ k",
						"maximal_ideal(restrict_ring(field_ring(L), A₀), fst(P))",
						"t - x ∈ fst(P)",
						"t - y ∈ fst(P)",
					},
					Conclusion: "x = y",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Set[A], Set[A]]]("P")
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					b.Show(
						"two constants would put a unit in the ideal",
						By(
							L,
							subfieldk,
							charts,
							kIn0,
							b.Assume(),
							At(fibres, lops, k, A0, b.TermAs[Set[A]]("fst(P)"), t, x, y)))
				}))
			uniqueOn := a.Have(
				"so each point lies over one constant at most",
				Statement{
					Binders: "∀P:prod(set(A), set(A)). ∀x y:A.",
					Hypotheses: []string{
						"P ∈ {P:prod(set(A), set(A)) | biaffine_regular_point(«functions», k, A₀, A₁, A₀₁, P)}",
						"x ∈ {c:A | c ∈ k ∧ (∃φ:(A → A). «evaluations»(c, φ) ∧ φ(d) ≠ L.zero)}",
						"y ∈ {c:A | c ∈ k ∧ (∃φ:(A → A). «evaluations»(c, φ) ∧ φ(d) ≠ L.zero)}",
						"maximal_ideal(restrict_ring(field_ring(L), A₀), fst(P)) ∧ t - x ∈ fst(P)",
						"maximal_ideal(restrict_ring(field_ring(L), A₀), fst(P)) ∧ t - y ∈ fst(P)",
					},
					Conclusion: "x = y",
				},
				BySets(unique))
			constants, _ := a.LetAs[Set[A]](
				"C", "{c:A | c ∈ k ∧ (∃φ:(A → A). «evaluations»(c, φ) ∧ φ(d) ≠ L.zero)}")
			points, _ := a.LetAs[Set[Prod[Set[A], Set[A]]]](
				"X",
				"{P:prod(set(A), set(A)) | biaffine_regular_point(«functions», k, A₀, A₁, A₀₁, P)}")
			a.Show(
				"infinitely many constants, so infinitely many points",
				By(good, above, uniqueOn, finite_set.InfiniteDisjointFibres.At(constants, points, fibre)))
		})
	}),
})}
