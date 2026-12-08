// dedekind_pair_chart.go — the first chart of a Dedekind pair with infinitely
// many regular points is not a field.

package regular_point

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// DedekindPairChartNotField — the first chart of a Dedekind pair over an
// algebraically closed field of constants k, of finite type over k[t] for a
// transcendental t, with function field K finite over k(t), is not a field.
// The pair has infinitely many regular points
// (DedekindPairInfinitelyManyPoints). One off the first chart holds t⁻¹ in its
// ideal, where t⁻¹ then has positive order (DedekindPairIdealOrderPositive),
// and t⁻¹ has finitely many zeros and poles (DedekindPairPoints). So some
// regular point lies on the first chart, and its ideal there is a nonzero
// maximal ideal (DedekindPairPointIdeal), which zero, were it maximal, would
// be (ring_ideal.ZeroMaximalIdealUnique).
var DedekindPairChartNotField = dedekindPairChartNotFieldThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairChartNotField",
	Key:  "prop_ab698289bc945bca",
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
			"¬algebraic_over(L, k, t)",
			"∃G:set(A). " +
				"    finite(G) ∧ A₀ = generated_subring(field_ring(L), polynomial_image(field_ring(L), k, t), G)",
			"finite_extension(L, field_adjoin(L, k, {t}), K)",
		},
		Conclusion: "¬maximal_ideal(restrict_ring(field_ring(L), A₀), {L.zero})",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, K, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		subfieldk, closed, subfieldK, fractions, pair, kIn0, kIn1, dedekind0, dedekind1,
		transcendental, finiteType, finiteDegree Fact,
	) {
		lops := a.TermAs[FieldOps[A]]("L")
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		overlap := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₀₁)")
		functions := a.TermAs[RingOps[A]]("«functions»")
		inverse := a.TermAs[Fun[A, A]]("L.inv")
		tInv := a.TermAs[A]("L.inv(t)")
		points := a.TermAs[Set[Prod[Set[A], Set[A]]]]("{P:prod(set(A), set(A)) | «pointK»(P)}")
		poles := a.TermAs[Set[Prod[Set[A], Set[A]]]](
			"{P:prod(set(A), set(A)) | «pointK»(P) ∧ «orderK»(P, L.inv(t)) ≠ &0}")
		infinitely := a.Have(
			"the pair has infinitely many regular points",
			"infinite({P:prod(set(A), set(A)) | «pointK»(P)})",
			By(
				subfieldk,
				closed,
				subfieldK,
				fractions,
				pair,
				kIn0,
				kIn1,
				dedekind0,
				dedekind1,
				transcendental,
				finiteType,
				finiteDegree,
				DedekindPairInfinitelyManyPoints.Read(L).At(k, K, A0, A1, A01, t)))
		pointsK := a.Conjuncts(
			GroupPremises(
				subfieldk,
				closed,
				subfieldK,
				fractions,
				pair,
				kIn0,
				kIn1,
				dedekind0,
				dedekind1,
				DedekindPairPoints.Read(L).At(k, K, A0, A1, A01, t)),
			"at each regular point the order is a discrete valuation with a uniformizer",
			"a nonzero function of K has finitely many zeros and poles")
		overK := a.Conjuncts(
			GroupPremises(
				subfieldk,
				subfieldK,
				fractions,
				pair,
				kIn0,
				dedekind0,
				dedekind1,
				DedekindPairInSubfield.Read(L).At(k, K, A0, A1, A01, t)),
			"L restricted to K is a field",
			"whose ring is L's ring restricted to K",
			"with carrier K",
			"with L's zero",
			"and L's inverse",
			"k is a subfield of it",
			"with the same restriction",
			"the overlap A₀₁ has K for its field of fractions",
			"the pair glues over K",
			"A₀ is a Dedekind chart over K",
			"so is A₁")
		charts := a.Have(
			"the charts lie in the overlap, inside K, which lies in L",
			"A₀₁ ⊆ K ∧ K ⊆ L.carrier ∧ A₀ ⊆ A₀₁ ∧ A₁ ⊆ A₀₁",
			BySets(
				fractions,
				subfieldK,
				pair,
				field.FractionFieldCarrierDef.At(functions, A01),
				field.SubfieldDef.At(lops, K),
				invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)))
		units := a.Conjuncts(
			a.Have(
				"t lies in A₀ and t⁻¹ in A₁, both in K, with t·t⁻¹ = 1",
				"t ∈ L.carrier ∧ L.inv(t) ∈ K ∧ L.inv(t) ∈ L.carrier ∧ t * L.inv(t) = L.one",
				BySets(charts, pair, lattice_pair.BiaffineDef.At(overlap, A0, A1, t, tInv))),
			"t lies in L",
			"t⁻¹ lies in K",
			"and in L",
			"t·t⁻¹ = 1")
		inverseNonzero := a.Have(
			"so t⁻¹ is not zero",
			"L.inv(t) ≠ L.zero",
			ByArith(L, units[0], units[2], units[3]))
		subfields := a.Have(
			"k is a subfield of the overlap A₀₁",
			"ring_subfield(restrict_ring(field_ring(L), A₀₁), L.inv, k)",
			By(subfieldk, field.SubfieldRingSubfield.Read(L).At(k, A01)))
		rationalPoints := a.Have(
			"a regular point is a rational point over the overlap",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"«pointK»(P)"},
				Conclusion: "biaffine_rational_point(restrict_ring(field_ring(L), A₀₁), k, A₀, A₁, P)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				point := b.Assume()
				b.Show(
					"by the definition of a regular point",
					By(
						point,
						lattice_pair_twist.BiaffineRegularPointDef.At(functions, k, A0, A1, A01, P),
						module_record.RestrictRingTwice.At(ring, K, A01)))
			}))
		idealOrder := a.Have(
			"a nonzero member of the ideal of a regular point has positive order there",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)). ∀g:A.",
				Hypotheses: []string{"«pointK»(P)", "g ∈ point_ideal(A₀, P)", "g ≠ L.zero"},
				Conclusion: "&0 < «orderK»(P, g)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				g := b.FixAs[A]("g")
				given := b.Conjuncts(
					b.Assume(),
					"P is a regular point",
					"g lies in its ideal",
					"g is not zero")
				b.Show(
					"over K the pair is a Dedekind pair, where the order is read in the ring of functions of K",
					By(
						overK[1],
						overK[3],
						overK[5],
						overK[7],
						overK[8],
						overK[9],
						overK[10],
						kIn0,
						kIn1,
						given[0],
						given[1],
						given[2],
						DedekindPairIdealOrderPositive.Read(overK[0]).At(k, A0, A1, A01, t, P, g)))
			}))
		offChart := a.Have(
			"a regular point off the first chart is a zero of t⁻¹",
			"∀P:prod(set(A), set(A)). «pointK»(P) ∧ fst(P) = A₀ ⇒ «orderK»(P, L.inv(t)) ≠ &0",
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				given := b.Conjuncts(
					b.Assume(),
					"P is a regular point",
					"off the first chart")
				swapped := b.TermAs[Prod[Set[A], Set[A]]]("(snd(P), fst(P))")
				unit := b.Have(
					"read on the swapped pair, P is not on both charts, so its ideal snd(P) holds t⁻¹",
					"L.inv(t) ∈ point_ideal(A₀, P)",
					By(
						given[1],
						kIn0,
						kIn1,
						subfields,
						pair,
						given[0],
						rationalPoints.At(P),
						lattice_pair.BiaffineSwap.At(overlap, A0, A1, t, tInv),
						biaffine_rational_point.RationalPointSwap.At(overlap, k, A0, A1, P),
						biaffine_rational_point.RationalPointOverlap.At(overlap, A1, A0, tInv, t, k, inverse, swapped),
						biaffine_rational_point.PointOffChartZero.At(A0, A1, P),
						pairs.Fst,
						pairs.Snd))
				b.Show(
					"so t⁻¹ has positive order at P",
					ByArith(given[0], unit, inverseNonzero, idealOrder.At(P, tInv)))
			}))
		finitePoles := a.Have(
			"t⁻¹, a nonzero function of K, has finitely many zeros and poles",
			"finite({P:prod(set(A), set(A)) | «pointK»(P) ∧ «orderK»(P, L.inv(t)) ≠ &0})",
			By(units[1], inverseNonzero, pointsK[1].At(tInv)))
		rest := a.Have(
			"so infinitely many regular points are no zero of t⁻¹",
			"infinite({P:prod(set(A), set(A)) | «pointK»(P)} ∖ "+
				"    {P:prod(set(A), set(A)) | «pointK»(P) ∧ «orderK»(P, L.inv(t)) ≠ &0})",
			By(infinitely, finitePoles, finite_set.InfiniteDiffFinite.At(points, poles)))
		nonempty := a.Have(
			"an infinite set is not empty",
			"¬({P:prod(set(A), set(A)) | «pointK»(P)} ∖ "+
				"    {P:prod(set(A), set(A)) | «pointK»(P) ∧ «orderK»(P, L.inv(t)) ≠ &0} = "+
				"    ∅)",
			By(rest, finite_set.InfiniteDef, finite_set.FiniteRules))
		P, outside := a.ObtainAs[Prod[Set[A], Set[A]]](
			"take a regular point P that is no zero of t⁻¹",
			"∃P:prod(set(A), set(A)). "+
				"    P ∈ "+
				"    {P:prod(set(A), set(A)) | «pointK»(P)} ∖ "+
				"    {P:prod(set(A), set(A)) | «pointK»(P) ∧ «orderK»(P, L.inv(t)) ≠ &0}",
			BySets(nonempty),
			Named("P"))
		parts := a.Conjuncts(
			a.Have(
				"so P lies on the first chart",
				"«pointK»(P) ∧ fst(P) ≠ A₀",
				BySets(outside, offChart.At(P))),
			"P is a regular point",
			"on the first chart")
		maximal := a.Have(
			"the ideal of P there, fst(P), is a nonzero maximal ideal of A₀",
			"maximal_ideal(restrict_ring(field_ring(L), A₀), fst(P)) ∧ fst(P) ≠ {L.zero}",
			By(
				Normalized,
				parts[1],
				subfieldk,
				subfieldK,
				fractions,
				pair,
				kIn0,
				kIn1,
				dedekind0,
				dedekind1,
				parts[0],
				biaffine_rational_point.PointOnChartZero.At(A0, A1, P),
				L,
				DedekindPairPointIdeal.At(lops, k, K, A0, A1, A01, t, P)))
		a.Show(
			"were zero a maximal ideal of A₀ it would be the only one",
			By(
				maximal,
				ring_ideal.ZeroMaximalIdealUnique.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₀)"), a.TermAs[Set[A]]("fst(P)"))))
	}),
})}
