// dedekind_pair_embedding.go — an embedding of the function field of one
// Dedekind pair into that of another, fixing a common base pair of charts over
// which both pairs are unramified: the preimages of the ideals of a regular
// point of the second pair form a regular point of the first, orders are kept
// along the embedding, and each point of the first pair is the preimage of
// finitely many points of the second; when the first chart of the second pair
// is of finite type over k[t] and its function field finite over k(t), all
// but finitely many points of the first pair are such preimages. Beside them, the facts about a
// single point they read: its ideal is a nonzero maximal ideal of its chart,
// and a nonzero member of it has positive order there.

package regular_point

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/chart_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// DedekindPairPointIdeal — the ideal of a regular point P of a Dedekind pair
// whose overlap has the subfield K for its field of fractions is a nonzero
// maximal ideal of P's chart, a subring of L inside K. Over K the pair is a
// Dedekind pair (DedekindPairInSubfield), where the ideal of a regular point
// is maximal and invertible in its chart (RegularPointLocalRing), and an
// invertible ideal is not zero; the chart, read off the rational point, is a
// subring of L (biaffine_rational_point.RationalPointChart).
var DedekindPairPointIdeal = dedekindPairPointIdealThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairPointIdeal",
	Key:  "prop_ae03596c59c275c2",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k K A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)).",
		Hypotheses: []string{
			"subfield(L, k)",
			"subfield(L, K)",
			"fraction_field_carrier(restrict_ring(field_ring(L), K), A₀₁)",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
			"k ⊆ A₀",
			"k ⊆ A₁",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
			"biaffine_regular_point(restrict_ring(field_ring(L), K), k, A₀, A₁, A₀₁, P)",
		},
		Conclusion: "subring(field_ring(L), point_chart(A₀, A₁, P)) ∧ " +
			"point_chart(A₀, A₁, P) ⊆ K ∧ " +
			"maximal_ideal(restrict_ring(field_ring(L), point_chart(A₀, A₁, P)), point_ideal(A₀, P)) ∧ " +
			"point_ideal(A₀, P) ≠ {L.zero}",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, K, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		P *Expr[Prod[Set[A], Set[A]]],
		subfieldk, subfieldK, fractions, pair, kIn0, kIn1, dedekind0, dedekind1, point Fact,
	) {
		lops := a.TermAs[FieldOps[A]]("L")
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		functions := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), K)")
		chart := a.TermAs[Set[A]]("point_chart(A₀, A₁, P)")
		ideal := a.TermAs[Set[A]]("point_ideal(A₀, P)")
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
			"whose ring is L's ring restricted to K",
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
		data := a.Conjuncts(
			GroupPremises(
				over[7], over[8], over[9], over[10], Read(DedekindPairChartData, fieldK).At(k, A0, A1, A01, t)),
			"chart zero is a subring of K",
			"so is chart one",
			"K is the field of fractions of chart zero",
			"and of chart one",
			"nonzero principal ideals of chart zero have finite colength",
			"so do those of chart one")
		local := a.Have(
			"over K the point's ideal is a maximal and invertible ideal of its chart, a subring of K",
			"subring(field_ring(restrict_field(L, K)), point_chart(A₀, A₁, P)) ∧ "+
				"maximal_ideal(restrict_ring(field_ring(restrict_field(L, K)), point_chart(A₀, A₁, P)), "+
				"    point_ideal(A₀, P)) ∧ "+
				"invertible_fractional(field_ring(restrict_field(L, K)), "+
				"    point_chart(A₀, A₁, P), "+
				"    point_ideal(A₀, P))",
			By(
				over[1],
				over[5],
				kIn0,
				kIn1,
				data[0],
				data[1],
				data[2],
				data[3],
				data[4],
				data[5],
				point,
				Read(RegularPointLocalRing, fieldK).At(k, A0, A1, A01, P)))
		charts := a.Have(
			"so the chart lies in K, and with the ideals of the charts inside the overlap it is a subring of L",
			"point_chart(A₀, A₁, P) ⊆ K ∧ subring(field_ring(L), point_chart(A₀, A₁, P))",
			Derive(func(b *Argument) {
				inField := b.Have(
					"the overlap lies in K, so in L, and the charts are subrings of L",
					"A₀₁ ⊆ L.carrier ∧ subring(field_ring(L), A₀) ∧ subring(field_ring(L), A₁)",
					BySets(
						fractions,
						subfieldK,
						pair,
						field.FractionFieldCarrierDef.At(functions, A01),
						field.SubfieldDef.At(lops, K),
						invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)))
				b.Show(
					"a rational point's chart is a subring of L, lying in K as a subring of K",
					By(
						inField,
						kIn0,
						kIn1,
						point,
						local,
						comm_ring.SubringDef.At(a.TermAs[RingOps[A]]("field_ring(restrict_field(L, K))"), chart),
						lattice_pair_twist.BiaffineRegularPointDef.At(functions, k, A0, A1, A01, P),
						module_record.RestrictRingTwice.At(ring, K, A01),
						biaffine_rational_point.RationalPointChart.Read(L).At(k, A0, A1, A01, P)))
			}))
		nonzero := a.Have(
			"an invertible ideal is not inside zero",
			"¬(point_ideal(A₀, P) ⊆ {L.zero})",
			By(local, Read(fractional_ideal.InvertibleFractionalNonzero, fieldK).At(chart, ideal)))
		a.Show(
			"so the ideal is a nonzero maximal ideal of its chart",
			BySets(charts, local, nonzero, field.RestrictFieldRecords.At(lops, K, chart)))
	}),
})}

// DedekindPairIdealOrderPositive — at a regular point P of a Dedekind pair
// whose overlap has L for its field of fractions, every nonzero member g of
// P's ideal has positive order. Were the order of g at most zero, its inverse
// would have order at least zero and so lie in the local ring at P
// (RegularPointDiscreteValuation, valuation_order.InverseOrder): a fraction
// a/b of P's chart with b outside P's ideal. But then b = a·g lies in P's
// ideal.
var DedekindPairIdealOrderPositive = dedekindPairIdealOrderPositiveThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairIdealOrderPositive",
	Key:  "prop_facad4ff2b4c5b75",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)). ∀g:A.",
		Hypotheses: []string{
			"subfield(L, k)",
			"fraction_field_carrier(field_ring(L), A₀₁)",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
			"k ⊆ A₀",
			"k ⊆ A₁",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
			"«rpPoint»(P)",
			"g ∈ point_ideal(A₀, P)",
			"g ≠ L.zero",
		},
		Conclusion: "&0 < regular_point_order(field_ring(L), A₀, A₁, P, g)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		P *Expr[Prod[Set[A], Set[A]]],
		g *Expr[A],
		subfield, fractions, pair, kIn0, kIn1, dedekind0, dedekind1, point, inIdeal, nonzero Fact,
	) {
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		chart := a.TermAs[Set[A]]("point_chart(A₀, A₁, P)")
		chartRing := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), point_chart(A₀, A₁, P))")
		ideal := a.TermAs[Set[A]]("point_ideal(A₀, P)")
		charts := a.Conjuncts(
			GroupPremises(
				fractions, pair, dedekind0, dedekind1, Read(DedekindPairChartData, L).At(k, A0, A1, A01, t)),
			"chart zero is a subring of L",
			"so is chart one",
			"L is the field of fractions of chart zero",
			"and of chart one",
			"nonzero principal ideals of chart zero have finite colength",
			"so do those of chart one")
		valued := a.Conjuncts(
			GroupPremises(
				subfield,
				charts[0],
				charts[1],
				kIn0,
				kIn1,
				charts[2],
				charts[3],
				charts[4],
				charts[5],
				point,
				RegularPointDiscreteValuation.Read(L).At(k, A0, A1, A01, P)),
			"the order at P is a valuation of L",
			"nonnegative exactly on the local ring at P",
			"one off the square of P's ideal",
			"and somewhere one")
		local := a.Conjuncts(
			GroupPremises(
				subfield,
				charts[0],
				charts[1],
				kIn0,
				kIn1,
				charts[2],
				charts[3],
				charts[4],
				charts[5],
				point,
				RegularPointLocalRing.Read(L).AsFact().At(k, A0, A1, A01, P)),
			"P's chart is a subring",
			"P's ideal is maximal there",
			"and invertible",
			"the local ring is a subring",
			"it holds the chart",
			"its maximal ideal is invertible",
			"each signed power of P's ideal lies in the same power of the maximal ideal",
			"those powers are fractional ideals of the local ring")
		idealIn := a.Have(
			"P's ideal is an ideal of P's chart, a subring of L, so g lies in L",
			"ring_ideal(restrict_ring(field_ring(L), point_chart(A₀, A₁, P)), point_ideal(A₀, P)) ∧ "+
				"g ∈ L.carrier",
			BySets(
				local[0],
				local[1],
				inIdeal,
				ring_ideal.MaximalIdealIdeal.At(chartRing, ideal),
				ring_ideal.IdealSubset.At(chartRing, ideal),
				comm_ring.SubringSubset.At(ring, chart)))
		notPositive := a.SupposeNot()
		inverse := a.Have(
			"the inverse of g is a nonzero member of L",
			"L.inv(g) ∈ L.carrier ∧ L.inv(g) ≠ L.zero",
			ByArith(L, idealIn, nonzero, field.InvIn.Read(L).AsFact().At(g)))
		nonnegative := a.Have(
			"its order is minus the order of g, so at least zero",
			"&0 ≤ regular_point_order(field_ring(L), A₀, A₁, P, L.inv(g))",
			Derive(func(b *Argument) {
				negated := b.Have(
					"the order of the inverse is minus the order",
					"regular_point_order(field_ring(L), A₀, A₁, P, L.inv(g)) = "+
						"-regular_point_order(field_ring(L), A₀, A₁, P, g)",
					By(
						valued[0],
						idealIn,
						nonzero,
						valuation_order.InverseOrder.Read(L).At(
							b.TermAs[Fun[A, Int]]("regular_point_order(field_ring(L), A₀, A₁, P)"))))
				b.Show(
					"and the order of g is not positive",
					ByArith(notPositive, negated))
			}))
		inLocal := a.Have(
			"so the inverse of g lies in the local ring at P, the localization of P's chart at P's ideal",
			"L.inv(g) ∈ subring_localization(field_ring(L), point_chart(A₀, A₁, P), point_ideal(A₀, P))",
			By(
				inverse,
				nonnegative,
				valued[1].At(a.TermAs[A]("L.inv(g)")),
				PointLocalRingDef.At(ring, A0, A1, P)))
		parts := a.Conjuncts(
			a.Unfolded(inLocal, subring_localization.SubringLocalizationDef),
			"the inverse lies in L",
			"and is a fraction of P's chart with denominator outside P's ideal")
		num, _, quotient := a.Unpack2As[A, A](parts[1], "a", "b")
		members := a.Have(
			"a and b lie in P's chart, so in L",
			"a ∈ L.carrier ∧ b ∈ L.carrier",
			BySets(quotient, local[0], comm_ring.SubringSubset.At(ring, chart)))
		cleared := a.Have(
			"clearing the inverse, b = a·g",
			"b = a * g",
			ByArith(L, nonzero, idealIn, members, quotient))
		a.Show(
			"so b lies in P's ideal, which it does not",
			By(
				Normalized,
				cleared,
				idealIn,
				inIdeal,
				quotient,
				ring_ideal.IdealMul.At(chartRing, ideal, num, g)))
	}),
})}

// DedekindPairEmbedding — let σ embed the function field K of a Dedekind pair
// (A₀, A₁) into the function field M of a second one (B₀, B₁) over the same
// algebraically closed constants k and the same coordinate t, carrying each
// chart into its partner and fixing a base pair (C₀, C₁) inside both, with
// k[t] ⊆ C₀, over which every nonzero maximal ideal of the four charts is
// unramified. Then the preimages of the two ideals of a regular point Q of the
// second pair form a regular point of the first, the order at Q of σ(g) is
// the order of g at that point, and each regular point of the first pair is
// the preimage of finitely many. A proper ideal of Q pulls back to a rational
// ideal, since σ fixes k (quotient_ring.RationalIdealPreimage); off a chart
// the other ideal holds the unit t or t⁻¹,
// and on both charts the two preimages are the traces of one proper ideal of
// the overlap, the preimage of Q's. At corresponding points both ideals meet
// the base chart in one maximal ideal outside both squares, so some element of
// it is a uniformizer at both ends, and σ, mapping the one local ring into the
// other, keeps orders (valuation_order.UniformizerKeepsOrder). Such an element
// at a point of the first pair then has order one at every point over it,
// which are among its finitely many zeros.
var DedekindPairEmbedding = dedekindPairEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairEmbedding",
	Key:  "prop_17cba9216d2b5541",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀k C₀ C₁ K A₀ A₁ A₀₁ M B₀ B₁ B₀₁:set(A). ∀t:A. ∀σ:(A → A).",
		Hypotheses: []string{
			"subfield(L, k)",
			"algebraically_closed_field(restrict_field(L, k))",
			"subfield(L, K)",
			"fraction_field_carrier(restrict_ring(field_ring(L), K), A₀₁)",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
			"k ⊆ A₀",
			"k ⊆ A₁",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
			"subfield(L, M)",
			"fraction_field_carrier(restrict_ring(field_ring(L), M), B₀₁)",
			"biaffine(restrict_ring(field_ring(L), B₀₁), B₀, B₁, t, L.inv(t))",
			"k ⊆ B₀",
			"k ⊆ B₁",
			"dedekind_chart(L, k, B₀)",
			"dedekind_chart(L, k, B₁)",
			"subring(field_ring(L), C₀)",
			"subring(field_ring(L), C₁)",
			"polynomial_image(field_ring(L), k, t) ⊆ C₀",
			"C₀ ⊆ A₀ ∩ B₀",
			"C₁ ⊆ A₁ ∩ B₁",
			"«unramified»(C₀, A₀)",
			"«unramified»(C₁, A₁)",
			"«unramified»(C₀, B₀)",
			"«unramified»(C₁, B₁)",
			"ring_homomorphism(restrict_ring(field_ring(L), K), restrict_ring(field_ring(L), M), σ)",
			"∀x:A. x ∈ C₀ ∪ C₁ ⇒ σ(x) = x",
			"image(σ, A₀) ⊆ B₀",
			"image(σ, A₁) ⊆ B₁",
		},
		Conclusion: "(∀Q:prod(set(A), set(A)). " +
			"    «pointM»(Q) ⇒ " +
			"    «pointK»(«pullback»(Q)) ∧ " +
			"    (∀g:A. g ∈ K ∧ g ≠ L.zero ⇒ «orderM»(Q, σ(g)) = «orderK»(«pullback»(Q), g))) ∧ " +
			"(∀P:prod(set(A), set(A)). " +
			"    «pointK»(P) ⇒ finite({Q:prod(set(A), set(A)) | «pointM»(Q) ∧ «pullback»(Q) = P}))",
		Abbrev: Abbrev{
			{Name: "orderM", Text: "regular_point_order(restrict_ring(field_ring(L), M), B₀, B₁)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// An embedding σ of discretely valued fields K ⊆ M, mapping the local
		// ring of S at p into that of T at q, keeps orders once both ideals
		// meet a base subring C fixed by σ in one ideal outside both squares:
		// an element of it outside both squares is a uniformizer at both ends.
		ordersKept := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀K M S T C p q:set(A). ∀σ:(A → A). ∀v w:(A → int). ∀g:A.",
			Hypotheses: []string{
				"subfield(L, K)",
				"subfield(L, M)",
				"ring_homomorphism(restrict_ring(field_ring(L), K), restrict_ring(field_ring(L), M), σ)",
				"subring(field_ring(L), S)",
				"subring(field_ring(L), T)",
				"subring(field_ring(L), C)",
				"S ⊆ K",
				"T ⊆ M",
				"C ⊆ S",
				"C ⊆ T",
				"∀x:A. x ∈ C ⇒ σ(x) = x",
				"image(σ, S) ⊆ T",
				"∀x:A. x ∈ S ⇒ (x ∈ p ⇔ σ(x) ∈ q)",
				"maximal_ideal(restrict_ring(field_ring(L), S), p)",
				"maximal_ideal(restrict_ring(field_ring(L), T), q)",
				"unramified_over(L, C, S, p)",
				"unramified_over(L, C, T, q)",
				"valuation_order(restrict_ring(field_ring(L), K), v)",
				"valuation_order(restrict_ring(field_ring(L), M), w)",
				"∀x:A. " +
					"    x ∈ K ∧ x ≠ L.zero ⇒ " +
					"    (x ∈ subring_localization(restrict_ring(field_ring(L), K), S, p) ⇔ &0 ≤ v(x))",
				"∀y:A. " +
					"    y ∈ M ∧ y ≠ L.zero ⇒ " +
					"    (y ∈ subring_localization(restrict_ring(field_ring(L), M), T, q) ⇔ &0 ≤ w(y))",
				"∀x:A. x ∈ p ∧ x ∉ ideal_mul(restrict_ring(field_ring(L), S), p, p) ⇒ v(x) = &1",
				"∀y:A. y ∈ q ∧ y ∉ ideal_mul(restrict_ring(field_ring(L), T), q, q) ⇒ w(y) = &1",
				"g ∈ K",
				"g ≠ L.zero",
			},
			Conclusion: "w(σ(g)) = v(g)",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M, S, T, C, p, q *Expr[Set[A]],
			σ *Arrow[A, A],
			v, w *Arrow[A, Int],
			g *Expr[A],
			subfieldK, subfieldM, hom, subringS, subringT, subringC, sInK, tInM, cInS, cInT, fixes, maps, lies,
			maximalS, maximalT, unramifiedS, unramifiedT, valuedK, valuedM, localK, localM, uniformK, uniformM,
			gIn, gNonzero Fact,
		) {
			lops := a.TermAs[FieldOps[A]]("L")
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			ringS := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), S)")
			ringT := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), T)")
			squareS := a.TermAs[Set[A]]("ideal_mul(restrict_ring(field_ring(L), S), p, p)")
			squareT := a.TermAs[Set[A]]("ideal_mul(restrict_ring(field_ring(L), T), q, q)")
			rings := a.Conjuncts(
				a.Have(
					"C, S and T are commutative rings",
					"comm_ring_on(restrict_ring(field_ring(L), C)) ∧ "+
						"comm_ring_on(restrict_ring(field_ring(L), S)) ∧ "+
						"comm_ring_on(restrict_ring(field_ring(L), T))",
					By(subringC, subringS, subringT, comm_ring.SubringRingOn.Read(field.RingOn.Read(L)))),
				"C is a commutative ring",
				"so is S",
				"and so is T")
			ideals := a.Have(
				"q and the squares of p and q meet C in ideals of C",
				"ring_ideal(restrict_ring(field_ring(L), C), C ∩ q) ∧ "+
					"ring_ideal(restrict_ring(field_ring(L), C), "+
					"    C ∩ ideal_mul(restrict_ring(field_ring(L), S), p, p)) ∧ "+
					"ring_ideal(restrict_ring(field_ring(L), C), C ∩ ideal_mul(restrict_ring(field_ring(L), T), q, q))",
				By(
					maximalS,
					maximalT,
					subringC,
					cInS,
					cInT,
					ring_ideal.MaximalIdealIdeal.At(ringS, p),
					ring_ideal.MaximalIdealIdeal.At(ringT, q),
					ring_ideal.IdealSubset.At(ringS, p),
					ring_ideal.IdealSubset.At(ringT, q),
					ring_ideal.IdealMulIdeal.Read(rings[1]).At(p, p),
					ring_ideal.IdealMulIdeal.Read(rings[2]).At(q, q),
					ring_ideal.IdealContraction.At(ring, C, T, q),
					ring_ideal.IdealContraction.At(ring, C, S, squareS),
					ring_ideal.IdealContraction.At(ring, C, T, squareT)))
			contracted := a.Have(
				"p and q meet C alike, σ fixing C",
				"C ∩ p = C ∩ q",
				BySets(fixes, lies, cInS))
			π, uniformizer := a.ObtainAs[A](
				"neither square holds C ∩ p, so some π in it lies outside both",
				"∃π:A. "+
					"    π ∈ C ∧ "+
					"    π ∈ p ∧ "+
					"    π ∉ ideal_mul(restrict_ring(field_ring(L), S), p, p) ∧ "+
					"    π ∈ q ∧ "+
					"    π ∉ ideal_mul(restrict_ring(field_ring(L), T), q, q)",
				BySets(
					contracted,
					ideals,
					unramifiedS,
					unramifiedT,
					chart_ideal.UnramifiedOverDef.At(lops, C, S, p),
					chart_ideal.UnramifiedOverDef.At(lops, C, T, q),
					quotient_ring.IdealSubgroup.Read(rings[0]),
					ring_ideal.AvoidsTwoSubgroups.Read(rings[0]).At(
						a.TermAs[Set[A]]("C ∩ q"),
						a.TermAs[Set[A]]("C ∩ ideal_mul(restrict_ring(field_ring(L), S), p, p)"),
						a.TermAs[Set[A]]("C ∩ ideal_mul(restrict_ring(field_ring(L), T), q, q)"))),
				Named("π"))
			orderOne := a.Have(
				"π is a nonzero element of K of order one at both ends",
				"π ∈ K ∧ π ≠ L.zero ∧ v(π) = &1 ∧ w(σ(π)) = &1",
				BySets(
					cInS,
					sInK,
					uniformizer,
					fixes.At(π),
					uniformK.At(π),
					uniformM.At(π),
					maximalS,
					ring_ideal.MaximalIdealIdeal.At(ringS, p),
					ring_ideal.IdealSubset.At(ringS, p),
					ring_ideal.IdealMulIdeal.Read(rings[1]).At(p, p),
					ring_ideal.IdealZero.At(ringS, squareS)))
			fields := a.Have(
				"K and M are fields under the operations of L",
				"field_on(restrict_field(L, K)) ∧ "+
					"restrict_ring(field_ring(L), K) = field_ring(restrict_field(L, K)) ∧ "+
					"restrict_field(L, K).carrier = K ∧ "+
					"restrict_field(L, K).zero = L.zero ∧ "+
					"field_on(restrict_field(L, M)) ∧ "+
					"restrict_ring(field_ring(L), M) = field_ring(restrict_field(L, M)) ∧ "+
					"restrict_field(L, M).carrier = M ∧ "+
					"restrict_field(L, M).zero = L.zero",
				By(
					Normalized,
					subfieldK,
					subfieldM,
					field.SubfieldFieldOn.Read(L).At(K),
					field.SubfieldFieldOn.Read(L).At(M),
					field.RestrictFieldRing.At(lops, K),
					field.RestrictFieldRing.At(lops, M),
					field.RestrictFieldDef.At(lops, K),
					field.RestrictFieldDef.At(lops, M)))
			fieldK, fieldM :=
				a.TermAs[FieldOps[A]]("restrict_field(L, K)"), a.TermAs[FieldOps[A]]("restrict_field(L, M)")
			local := a.Have(
				"σ maps the local ring of S at p into that of T at q, so keeps orders nonnegative",
				"∀x:A. x ∈ K ∧ x ≠ L.zero ∧ &0 ≤ v(x) ⇒ &0 ≤ w(σ(x))",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					given := b.Assume()
					inLocal := b.Have(
						"x lies in the local ring of S at p",
						"x ∈ subring_localization(restrict_ring(field_ring(L), K), S, p)",
						By(given, localK.At(x)))
					localParts := b.Conjuncts(
						b.Unfolded(inLocal, subring_localization.SubringLocalizationDef),
						"x lies in K",
						"and is a fraction c/d of S with d off p")
					_, d, fraction := b.Unpack2As[A, A](localParts[1], "c", "d")
					image := b.Have(
						"σ(x) is a nonzero element of M",
						"σ(x) ∈ M ∧ σ(x) ≠ L.zero",
						By(
							given,
							fields,
							hom,
							ring_homomorphism.FieldHomomorphismInjective.At(fieldK, fieldM, σ),
							ring_homomorphism.ZeroIffImageZero.Read(hom).AsFact().At(x),
							ring_homomorphism.MapIn.Read(hom).AsFact().At(x)))
					imageLocal := b.Have(
						"σ(x)·σ(d) = σ(c) with σ(c), σ(d) in T and σ(d) outside q",
						"σ(x) ∈ subring_localization(restrict_ring(field_ring(L), M), T, q)",
						BySets(
							sInK,
							maps,
							image,
							given,
							fraction,
							lies.At(d),
							subring_localization.SubringLocalizationDef.At(
								b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), M)"), T, q),
							ring_homomorphism.MapMul.Read(hom).AsFact().At(x, d)))
					b.Show(
						"so σ(x) has nonnegative order",
						By(imageLocal, image, localM.At(σ.Apply(x))))
				}))
			a.Show(
				"π is a uniformizer at both ends, so σ keeps orders",
				By(
					gNonzero,
					local,
					gIn,
					valuedK,
					valuedM,
					orderOne,
					fields,
					hom,
					valuation_order.UniformizerKeepsOrder.At(fieldK, fieldM, σ, v, w, π, g)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, C0, C1, K, A0, A1, A01, M, B0, B1, B01 *Expr[Set[A]],
			t *Expr[A],
			σ *Arrow[A, A],
			subfieldk, closed, subfieldK, fractionsK, pairA, kInA0, kInA1, dedekindA0, dedekindA1,
			subfieldM, fractionsM, pairB, kInB0, kInB1, dedekindB0, dedekindB1,
			subringC0, subringC1, line, base0, base1, unramifiedA0, unramifiedA1, unramifiedB0, unramifiedB1,
			hom, fixes, maps0, maps1 Fact,
		) {
			lops := a.TermAs[FieldOps[A]]("L")
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			overlapA := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₀₁)")
			overlapB := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), B₀₁)")
			functionsK := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), K)")
			functionsM := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), M)")
			inverse := a.TermAs[Fun[A, A]]("L.inv")
			tInv := a.TermAs[A]("L.inv(t)")
			overK := a.Conjuncts(
				GroupPremises(
					subfieldk,
					subfieldK,
					fractionsK,
					pairA,
					kInA0,
					dedekindA0,
					dedekindA1,
					Read(DedekindPairInSubfield, L).At(k, K, A0, A1, A01, t)),
				"L restricted to K is a field",
				"whose ring is L's ring restricted to K",
				"with carrier K",
				"with L's zero",
				"and L's inverse",
				"k is a subfield of it",
				"with the same restriction",
				"the overlap A₀₁ has K for its field of fractions",
				"the first pair glues over K",
				"A₀ is a Dedekind chart over K",
				"so is A₁")
			overM := a.Conjuncts(
				GroupPremises(
					subfieldk,
					subfieldM,
					fractionsM,
					pairB,
					kInB0,
					dedekindB0,
					dedekindB1,
					Read(DedekindPairInSubfield, L).At(k, M, B0, B1, B01, t)),
				"L restricted to M is a field",
				"whose ring is L's ring restricted to M",
				"with carrier M",
				"with L's zero",
				"and L's inverse",
				"k is a subfield of it",
				"with the same restriction",
				"the overlap B₀₁ has M for its field of fractions",
				"the second pair glues over M",
				"B₀ is a Dedekind chart over M",
				"so is B₁")
			chartsA := a.Have(
				"the charts of the first pair lie in its overlap, inside K, and are subrings of L",
				"A₀₁ ⊆ K ∧ "+
					"A₀₁ ⊆ L.carrier ∧ "+
					"A₀ ⊆ A₀₁ ∧ "+
					"A₁ ⊆ A₀₁ ∧ "+
					"subring(field_ring(L), A₀₁) ∧ "+
					"subring(field_ring(L), A₀) ∧ "+
					"subring(field_ring(L), A₁)",
				BySets(
					fractionsK,
					subfieldK,
					pairA,
					field.FractionFieldCarrierDef.At(functionsK, A01),
					field.SubfieldDef.At(lops, K),
					invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)))
			chartsB := a.Have(
				"so do those of the second pair, inside M",
				"B₀₁ ⊆ M ∧ "+
					"B₀₁ ⊆ L.carrier ∧ "+
					"B₀ ⊆ B₀₁ ∧ "+
					"B₁ ⊆ B₀₁ ∧ "+
					"subring(field_ring(L), B₀₁) ∧ "+
					"subring(field_ring(L), B₀) ∧ "+
					"subring(field_ring(L), B₁)",
				BySets(
					fractionsM,
					subfieldM,
					pairB,
					field.FractionFieldCarrierDef.At(functionsM, B01),
					field.SubfieldDef.At(lops, M),
					invertible_lattice_pair.ChartRingsInField.Read(L).At(B0, B1, B01, t)))
			units := a.Have(
				"t lies in A₀ and B₀, its inverse in A₁ and B₁, and each overlap is its chart zero with t inverted",
				"t ∈ A₀ ∧ "+
					"t ∈ A₀₁ ∧ "+
					"t ∈ K ∧ "+
					"t ∈ M ∧ "+
					"L.inv(t) ∈ A₁ ∧ "+
					"L.inv(t) ∈ A₀₁ ∧ "+
					"L.inv(t) ∈ K ∧ "+
					"L.inv(t) ∈ M ∧ "+
					"t ∈ B₀₁ ∧ "+
					"L.inv(t) ∈ B₀₁ ∧ "+
					"A₀ ⊆ K ∧ "+
					"B₀ ⊆ M ∧ "+
					"t * L.inv(t) = L.one ∧ "+
					"A₀₁ = ring_away(restrict_ring(field_ring(L), A₀₁), A₀, t) ∧ "+
					"B₀₁ = ring_away(restrict_ring(field_ring(L), B₀₁), B₀, t)",
				BySets(
					chartsA,
					chartsB,
					pairA,
					pairB,
					lattice_pair.BiaffineDef.At(overlapA, A0, A1, t, tInv),
					lattice_pair.BiaffineDef.At(overlapB, B0, B1, t, tInv)))
			fixedBase := a.Have(
				"σ fixes k and t, which lie in k[t] ⊆ C₀",
				"σ(t) = t ∧ (∀c:A. c ∈ k ⇒ σ(c) = c)",
				BySets(
					subfieldk,
					fixes,
					line,
					chartsA,
					units,
					algebraic_element.PolynomialImageSubring.Read(L).AsFact().At(k, t),
					field.SubfieldSubring.Read(L).At(k)))
			fieldHom := a.Have(
				"σ is a homomorphism of the fields K and M",
				"ring_homomorphism(field_ring(restrict_field(L, K)), field_ring(restrict_field(L, M)), σ)",
				By(hom, overK[1], overM[1]))
			fixed := a.Have(
				"so σ fixes t⁻¹ too",
				"σ(t) = t ∧ σ(L.inv(t)) = L.inv(t) ∧ (∀c:A. c ∈ k ⇒ σ(c) = c)",
				By(
					fixedBase,
					units,
					overK[0],
					overM[0],
					fieldHom,
					Read(ring_homomorphism.FieldHomomorphismMapInv, overK[0]).At(
						a.TermAs[FieldOps[A]]("restrict_field(L, M)"), σ, t)))
			restricts := a.Have(
				"σ restricts to a homomorphism of subrings S ⊆ K and T ⊆ M with σ(S) ⊆ T",
				Statement{
					Binders: "∀S T:set(A).",
					Hypotheses: []string{
						"subring(field_ring(L), S)",
						"S ⊆ K",
						"subring(field_ring(L), T)",
						"T ⊆ M",
						"image(σ, S) ⊆ T",
					},
					Conclusion: "ring_homomorphism(restrict_ring(field_ring(L), S), " +
						"    restrict_ring(field_ring(L), T), " +
						"    σ)",
				},
				Derive(func(b *Argument) {
					S, T := b.FixAs[Set[A]]("S"), b.FixAs[Set[A]]("T")
					given := b.Assume()
					b.Show(
						"restricting the source and then the target of σ",
						BySets(
							given,
							hom,
							comm_ring.SubringRestrict.At(ring, S, K),
							comm_ring.SubringRestrict.At(ring, T, M),
							ring_homomorphism.RingHomRestrictSource.At(functionsK, functionsM, σ, S),
							ring_homomorphism.RingHomCorestrict.At(
								b.TermAs[RingOps[A]]("restrict_ring(restrict_ring(field_ring(L), K), S)"),
								functionsM,
								σ,
								T),
							module_record.RestrictRingTwice.At(ring, K, S),
							module_record.RestrictRingTwice.At(ring, M, T)))
				}))
			awayImage := a.Have(
				"σ maps A₀ with t inverted into B₀ with σ(t) = t inverted",
				"image(σ, ring_away(restrict_ring(field_ring(L), K), A₀, t)) ⊆ "+
					"ring_away(restrict_ring(field_ring(L), M), B₀, t)",
				By(maps0, fixed, units, ring_away.RingAwayImageSubset.Read(hom).AsFact().At(A0, B0, t)))
			mapsOverlap := a.Have(
				"so σ maps the overlap A₀₁ into the overlap B₀₁",
				"image(σ, A₀₁) ⊆ B₀₁",
				BySets(
					subfieldK,
					subfieldM,
					awayImage,
					chartsA,
					chartsB,
					units,
					field.SubfieldSubring.Read(L).At(K),
					field.SubfieldSubring.Read(L).At(M),
					ring_away.RingAwayInSubring.At(ring, K, A0, t, tInv),
					ring_away.RingAwayInSubring.At(ring, M, B0, t, tInv),
					ring_away.RingAwayInSubring.At(ring, A01, A0, t, tInv),
					ring_away.RingAwayInSubring.At(ring, B01, B0, t, tInv),
					field.RingOn.Read(L)))
			homs := a.Have(
				"σ restricts to homomorphisms A₀ → B₀, A₁ → B₁ and A₀₁ → B₀₁",
				"ring_homomorphism(restrict_ring(field_ring(L), A₀), restrict_ring(field_ring(L), B₀), σ) ∧ "+
					"ring_homomorphism(restrict_ring(field_ring(L), A₁), restrict_ring(field_ring(L), B₁), σ) ∧ "+
					"ring_homomorphism(restrict_ring(field_ring(L), A₀₁), restrict_ring(field_ring(L), B₀₁), σ)",
				BySets(
					maps0,
					maps1,
					mapsOverlap,
					chartsA,
					chartsB,
					restricts.At(A0, B0),
					restricts.At(A1, B1),
					restricts.At(A01, B01)))
			homParts := a.Conjuncts(
				homs,
				"σ maps A₀ to B₀",
				"σ maps A₁ to B₁",
				"σ maps A₀₁ to B₀₁")
			subfields := a.Have(
				"k is a subfield of each overlap",
				"ring_subfield(restrict_ring(field_ring(L), A₀₁), L.inv, k) ∧ "+
					"ring_subfield(restrict_ring(field_ring(L), B₀₁), L.inv, k)",
				By(
					subfieldk,
					field.SubfieldRingSubfield.Read(L).At(k, A01),
					field.SubfieldRingSubfield.Read(L).At(k, B01)))
			comm := a.Have(
				"the overlap A₀₁ is a commutative ring in which A₀ and A₁ are "+
					"subrings, A₀₁ being A₀ with t inverted and A₁ with t⁻¹ inverted",
				"comm_ring_on(restrict_ring(field_ring(L), A₀₁)) ∧ "+
					"subring(restrict_ring(field_ring(L), A₀₁), A₀) ∧ "+
					"subring(restrict_ring(field_ring(L), A₀₁), A₁) ∧ "+
					"A₀₁ = ring_away(restrict_ring(field_ring(L), A₀₁), A₁, L.inv(t))",
				By(pairA, lattice_pair.BiaffineDef.At(overlapA, A0, A1, t, tInv)))
			overlapRing := a.Conjuncts(
				comm,
				"A₀₁ is a commutative ring",
				"A₀ is a subring of it",
				"so is A₁",
				"A₀₁ is A₁ with t⁻¹ inverted")
			corr := a.Have(
				"Q's pullback is a regular point whose chart and ideal "+
					"correspond to Q's along σ, over a base chart σ fixes",
				Statement{
					Binders:    "∀Q:prod(set(A), set(A)).",
					Hypotheses: []string{"«pointM»(Q)"},
					Conclusion: "«pointK»(«pullback»(Q)) ∧ " +
						"image(σ, point_chart(A₀, A₁, «pullback»(Q))) ⊆ point_chart(B₀, B₁, Q) ∧ " +
						"(∀x:A. " +
						"    x ∈ point_chart(A₀, A₁, «pullback»(Q)) ⇒ " +
						"    (x ∈ point_ideal(A₀, «pullback»(Q)) ⇔ σ(x) ∈ point_ideal(B₀, Q))) ∧ " +
						"(∃C:set(A). " +
						"    subring(field_ring(L), C) ∧ " +
						"    C ⊆ point_chart(A₀, A₁, «pullback»(Q)) ∧ " +
						"    C ⊆ point_chart(B₀, B₁, Q) ∧ " +
						"    (∀x:A. x ∈ C ⇒ σ(x) = x) ∧ " +
						"    «unramified»(C, point_chart(A₀, A₁, «pullback»(Q))) ∧ " +
						"    «unramified»(C, point_chart(B₀, B₁, Q)))",
				},
				Derive(func(b *Argument) {
					Q := b.FixAs[Prod[Set[A], Set[A]]]("Q")
					point := b.Assume()
					P := b.TermAs[Prod[Set[A], Set[A]]]("«pullback»(Q)")
					first := b.TermAs[Set[A]]("{x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)}")
					second := b.TermAs[Set[A]]("{x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)}")
					fstQ, sndQ := b.TermAs[Set[A]]("fst(Q)"), b.TermAs[Set[A]]("snd(Q)")
					rationalQ := b.Have(
						"Q is a rational point of the second pair",
						"biaffine_rational_point(restrict_ring(field_ring(L), B₀₁), k, B₀, B₁, Q)",
						By(
							point,
							lattice_pair_twist.BiaffineRegularPointDef.At(functionsM, k, B0, B1, B01, Q),
							module_record.RestrictRingTwice.At(ring, M, B01)))
					regularFrom := func(c *Argument, rational, nonzero Fact) Fact {
						return c.Have(
							"a rational point of the first pair whose first ideal is not zero is regular",
							"«pointK»(«pullback»(Q))",
							By(
								nonzero,
								overK[1],
								chartsA,
								overK[9],
								overK[10],
								overK[8],
								rational,
								field.RestrictFieldRecords.At(lops, K, A01),
								Read(DedekindPairRationalPointRegular, overK[0]).At(k, A0, A1, A01, t, P)))
					}
					b.Cases(b.TermAs[Bool]("fst(Q) = B₀"))
					b.When(
						"Q lies off chart B₀; its pullback lies off A₀, and both second ideals hold t⁻¹",
						func(c *Argument, off Fact) {
							secondQ := c.Have(
								"Q's second ideal is a rational ideal of B₁",
								"rational_ideal(field_ring(L), k, B₁, snd(Q))",
								By(
									off,
									rationalQ,
									biaffine_rational_point.BiaffineRationalPointDef.At(overlapB, k, B0, B1, Q),
									quotient_ring.RationalIdealDef.At(overlapB, k, B1, sndQ),
									quotient_ring.RationalIdealDef.At(ring, k, B1, sndQ),
									module_record.RestrictRingTwice.At(ring, B01, B1)))
							swapped := c.TermAs[Prod[Set[A], Set[A]]]("(snd(Q), fst(Q))")
							unitQ := c.Have(
								"it holds t⁻¹: read on the swapped pair, Q is not on both charts",
								"L.inv(t) ∈ snd(Q)",
								By(
									off,
									kInB0,
									kInB1,
									subfields,
									rationalQ,
									pairB,
									lattice_pair.BiaffineSwap.At(overlapB, B0, B1, t, tInv),
									biaffine_rational_point.RationalPointSwap.At(overlapB, k, B0, B1, Q),
									biaffine_rational_point.RationalPointOverlap.At(overlapB, B1, B0, tInv, t, k, inverse, swapped),
									pairs.Fst,
									pairs.Snd))
							pulled := c.Have(
								"so the preimage of snd(Q) is a rational ideal of A₁ holding t⁻¹",
								"rational_ideal(field_ring(L), k, A₁, {x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)}) ∧ "+
									"L.inv(t) ∈ {x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)}",
								By(
									chartsA,
									kInA1,
									homParts[1],
									fixed,
									units,
									secondQ,
									unitQ,
									L,
									quotient_ring.RationalIdealPreimage.At(lops, k, A1, B1, sndQ, σ)))
							whole := c.Have(
								"σ maps A₀ into B₀ = fst(Q), so the first preimage is A₀",
								"{x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)} = A₀",
								BySets(off, maps0))
							overOverlap := c.Have(
								"the second preimage is a rational ideal over the overlap",
								"rational_ideal(restrict_ring(field_ring(L), A₀₁), k, A₁, {x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)})",
								By(
									pulled,
									quotient_ring.RationalIdealDef.At(overlapA, k, A1, second),
									quotient_ring.RationalIdealDef.At(ring, k, A1, second),
									module_record.RestrictRingTwice.At(ring, A01, A1)))
							proper := c.Have(
								"it misses one, so is not A₁",
								"{x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)} ≠ A₁",
								BySets(
									chartsA,
									pulled,
									quotient_ring.RationalIdealDef.At(ring, k, A1, second),
									comm_ring.SubringDef.At(ring, A1)))
							unitSpan := c.Have(
								"the span of the second preimage over A₀₁ holds t⁻¹",
								"L.inv(t) ∈ ideal_span(restrict_ring(field_ring(L), A₀₁), {x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)})",
								BySets(pulled, ring_ideal.SpanContains.At(overlapA, second)))
							inOverlap := c.Have(
								"the second preimage lies in A₁, so in A₀₁",
								"{x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)} ⊆ A₀₁",
								BySets(chartsA))
							spanFirst := c.Have(
								"the span of A₀ over A₀₁ holds one, so is all of A₀₁",
								"ideal_span(restrict_ring(field_ring(L), A₀₁), A₀) = A₀₁",
								BySets(
									chartsA,
									overlapRing[1],
									comm_ring.SubringDef.At(overlapA, A0),
									ring_ideal.SpanContains.At(overlapA, A0),
									ring_ideal.SpanIdeal.Read(overlapRing[0]).At(A0),
									ring_ideal.IdealOneIff.Read(overlapRing[0]).At(
										c.TermAs[Set[A]]("ideal_span(restrict_ring(field_ring(L), A₀₁), A₀)"))))
							spanSecond := c.Have(
								"the span of the second preimage holds t⁻¹, so t·t⁻¹ = 1, and is all of A₀₁",
								"ideal_span(restrict_ring(field_ring(L), A₀₁), {x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)}) = A₀₁",
								By(
									unitSpan,
									inOverlap,
									units,
									ring_ideal.SpanIdeal.Read(overlapRing[0]).At(second),
									ring_ideal.IdealMul.At(
										overlapA,
										c.TermAs[Set[A]]("ideal_span(restrict_ring(field_ring(L), A₀₁), {x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)})"),
										t,
										tInv),
									ring_ideal.IdealOneIff.Read(overlapRing[0]).At(
										c.TermAs[Set[A]]("ideal_span(restrict_ring(field_ring(L), A₀₁), {x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)})"))))
							rational := c.Have(
								"so the pullback is the rational point (A₀, its second preimage) of the first pair",
								"biaffine_rational_point(restrict_ring(field_ring(L), A₀₁), k, A₀, A₁, «pullback»(Q))",
								By(
									proper,
									whole,
									overOverlap,
									spanFirst,
									spanSecond,
									biaffine_rational_point.BiaffineRationalPointDef.At(overlapA, k, A0, A1, P),
									pairs.Fst,
									pairs.Snd))
							nonzero := c.Have(
								"its first ideal A₀ is not zero",
								"fst(«pullback»(Q)) ≠ {L.zero}",
								BySets(whole, chartsA, field.OneNotZeroOn.Read(L), comm_ring.SubringDef.At(ring, A0), pairs.Fst))
							regular := regularFrom(c, rational, nonzero)
							charts := c.Have(
								"so the pullback's chart is A₁ with ideal its second "+
									"preimage, and Q's chart is B₁ with ideal snd(Q)",
								"point_chart(A₀, A₁, «pullback»(Q)) = A₁ ∧ "+
									"point_ideal(A₀, «pullback»(Q)) = {x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)} ∧ "+
									"point_chart(B₀, B₁, Q) = B₁ ∧ "+
									"point_ideal(B₀, Q) = snd(Q)",
								By(
									off,
									whole,
									pairs.Fst,
									pairs.Snd,
									biaffine_rational_point.PointOffChartZero.At(A0, A1, P),
									biaffine_rational_point.PointOffChartZero.At(B0, B1, Q)))
							c1 := c.Have(
								"C₁ is a base chart for them",
								"∃C:set(A). "+
									"    subring(field_ring(L), C) ∧ "+
									"    C ⊆ A₁ ∧ "+
									"    C ⊆ B₁ ∧ "+
									"    (∀x:A. x ∈ C ⇒ σ(x) = x) ∧ "+
									"    «unramified»(C, A₁) ∧ "+
									"    «unramified»(C, B₁)",
								Derive(func(d *Argument) {
									d.Take(C1)
									d.Show(
										"C₁ lies in A₁ and B₁, is fixed by σ, and both charts are unramified over it",
										BySets(fixes, unramifiedA1, unramifiedB1, subringC1, base1))
								}))
							identities := c.Conjuncts(
								charts,
								"the pullback's chart is A₁",
								"its ideal is the second preimage",
								"Q's chart is B₁",
								"its ideal is snd(Q)")
							c.Do(identities[1].Rw(), identities[3].Rw(), identities[0].Rw(), identities[2].Rw())
							c.Show(
								"the pullback is regular, and its chart and ideal correspond to Q's over C₁",
								BySets(regular, maps1, c1))
						})
					b.Otherwise(
						"Q lies on chart B₀",
						func(c *Argument, on0 Fact) {
							pulled := c.Have(
								"the preimage of fst(Q) is a rational ideal of A₀",
								"rational_ideal(field_ring(L), k, A₀, {x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)})",
								Derive(func(d *Argument) {
									firstQ := d.Have(
										"fst(Q) is a rational ideal of B₀",
										"rational_ideal(field_ring(L), k, B₀, fst(Q))",
										By(
											on0,
											rationalQ,
											biaffine_rational_point.BiaffineRationalPointDef.At(overlapB, k, B0, B1, Q),
											quotient_ring.RationalIdealDef.At(overlapB, k, B0, fstQ),
											quotient_ring.RationalIdealDef.At(ring, k, B0, fstQ),
											module_record.RestrictRingTwice.At(ring, B01, B0)))
									d.Show(
										"and σ fixes k",
										By(
											L,
											chartsA,
											kInA0,
											homParts[0],
											fixed,
											firstQ,
											quotient_ring.RationalIdealPreimage.At(lops, k, A0, B0, fstQ, σ)))
								}))
							rationalFirst := c.Have(
								"so it is rational over the overlap too",
								"rational_ideal(restrict_ring(field_ring(L), A₀₁), k, A₀, {x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)})",
								By(
									pulled,
									quotient_ring.RationalIdealDef.At(overlapA, k, A0, first),
									quotient_ring.RationalIdealDef.At(ring, k, A0, first),
									module_record.RestrictRingTwice.At(ring, A01, A0)))
							properFirst := c.Have(
								"and it misses one, so is not A₀",
								"{x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)} ≠ A₀",
								BySets(
									chartsA,
									pulled,
									quotient_ring.RationalIdealDef.At(ring, k, A0, first),
									comm_ring.SubringDef.At(ring, A0)))
							charts := c.Have(
								"the pullback's chart is A₀ with ideal the first preimage, and Q's chart is B₀ with ideal fst(Q)",
								"point_chart(A₀, A₁, «pullback»(Q)) = A₀ ∧ "+
									"point_ideal(A₀, «pullback»(Q)) = {x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)} ∧ "+
									"point_chart(B₀, B₁, Q) = B₀ ∧ "+
									"point_ideal(B₀, Q) = fst(Q)",
								By(
									on0,
									properFirst,
									pairs.Fst,
									biaffine_rational_point.PointOnChartZero.At(A0, A1, P),
									biaffine_rational_point.PointOnChartZero.At(B0, B1, Q)))
							c0 := c.Have(
								"C₀ is a base chart for them",
								"∃C:set(A). "+
									"    subring(field_ring(L), C) ∧ "+
									"    C ⊆ A₀ ∧ "+
									"    C ⊆ B₀ ∧ "+
									"    (∀x:A. x ∈ C ⇒ σ(x) = x) ∧ "+
									"    «unramified»(C, A₀) ∧ "+
									"    «unramified»(C, B₀)",
								Derive(func(d *Argument) {
									d.Take(C0)
									d.Show(
										"C₀ lies in A₀ and B₀, is fixed by σ, and both charts are unramified over it",
										BySets(fixes, unramifiedA0, unramifiedB0, subringC0, base0))
								}))
							maximalQ := c.Have(
								"fst(Q) is a nonzero maximal ideal of B₀",
								"maximal_ideal(restrict_ring(field_ring(L), B₀), fst(Q)) ∧ fst(Q) ≠ {L.zero}",
								By(
									Normalized,
									on0,
									subfieldk,
									subfieldM,
									fractionsM,
									pairB,
									kInB0,
									kInB1,
									dedekindB0,
									dedekindB1,
									point,
									biaffine_rational_point.PointOnChartZero.At(B0, B1, Q),
									L,
									DedekindPairPointIdeal.At(lops, k, M, B0, B1, B01, t, Q)))
							baseQ := c.Have(
								"so fst(Q) meets C₀ in more than zero, B₀ being unramified over C₀",
								"fst(Q) ∩ C₀ ≠ {L.zero}",
								By(maximalQ, unramifiedB0.At(fstQ), chart_ideal.UnramifiedOverDef.At(lops, C0, B0, fstQ)))
							nonzero := c.Have(
								"and the first preimage holds fst(Q) ∩ C₀, which σ fixes, so is not zero",
								"fst(«pullback»(Q)) ≠ {L.zero}",
								BySets(
									baseQ,
									fixes,
									subringC0,
									base0,
									maximalQ,
									pairs.Fst,
									ring_ideal.MaximalIdealIdeal.At(c.TermAs[RingOps[A]]("restrict_ring(field_ring(L), B₀)"), fstQ),
									ring_ideal.IdealZero.At(c.TermAs[RingOps[A]]("restrict_ring(field_ring(L), B₀)"), fstQ),
									comm_ring.SubringDef.At(ring, C0)))
							rational := c.Have(
								"the pullback is a rational point of the first pair",
								"biaffine_rational_point(restrict_ring(field_ring(L), A₀₁), k, A₀, A₁, «pullback»(Q))",
								Derive(func(d *Argument) {
									d.Cases(d.TermAs[Bool]("snd(Q) = B₁"))
									d.When(
										"Q lies off chart B₁: fst(Q) holds t, so the pullback is (its first preimage, A₁)",
										func(e *Argument, off1 Fact) {
											unitQ := e.Have(
												"fst(Q) holds t, Q not lying on both charts",
												"t ∈ fst(Q)",
												By(
													Normalized,
													on0,
													off1,
													kInB0,
													kInB1,
													subfields,
													rationalQ,
													pairB,
													biaffine_rational_point.RationalPointOverlap.At(overlapB, B0, B1, t, tInv, k, inverse, Q)))
											whole := e.Have(
												"σ maps A₁ into B₁ = snd(Q), so the second preimage is A₁",
												"{x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)} = A₁",
												BySets(off1, maps1))
											unitFirst := e.Have(
												"the first preimage holds t, which σ fixes",
												"t ∈ {x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)}",
												By(units, fixed, unitQ))
											unitSpan := e.Have(
												"so does its span over A₀₁, while the span of A₁ holds one",
												"t ∈ ideal_span(restrict_ring(field_ring(L), A₀₁), {x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)}) ∧ "+
													"L.one ∈ ideal_span(restrict_ring(field_ring(L), A₀₁), A₁)",
												BySets(
													chartsA,
													unitFirst,
													ring_ideal.SpanContains.At(overlapA, first),
													ring_ideal.SpanContains.At(overlapA, A1),
													comm_ring.SubringDef.At(ring, A1)))
											firstIn := e.Have(
												"the first preimage lies in A₀, so in A₀₁",
												"{x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)} ⊆ A₀₁",
												BySets(chartsA))
											spans := e.Have(
												"so both spans over A₀₁ are all of A₀₁",
												"ideal_span(restrict_ring(field_ring(L), A₀₁), {x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)}) = A₀₁ ∧ "+
													"ideal_span(restrict_ring(field_ring(L), A₀₁), A₁) = A₀₁",
												By(
													chartsA,
													firstIn,
													unitSpan,
													units,
													ring_ideal.SpanIdeal.Read(overlapRing[0]).At(first),
													ring_ideal.SpanIdeal.Read(overlapRing[0]).At(A1),
													ring_ideal.IdealMul.At(
														overlapA,
														e.TermAs[Set[A]]("ideal_span(restrict_ring(field_ring(L), A₀₁), {x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)})"),
														tInv,
														t),
													comm_ring.MulCommOn.Read(overlapRing[0]).AsFact().At(t, tInv),
													ring_ideal.IdealOneIff.Read(overlapRing[0]).At(
														e.TermAs[Set[A]]("ideal_span(restrict_ring(field_ring(L), A₀₁), {x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)})")),
													ring_ideal.IdealOneIff.Read(overlapRing[0]).At(
														e.TermAs[Set[A]]("ideal_span(restrict_ring(field_ring(L), A₀₁), A₁)"))))
											e.Show(
												"so the pullback is a rational point",
												By(
													whole,
													rationalFirst,
													properFirst,
													spans,
													biaffine_rational_point.BiaffineRationalPointDef.At(overlapA, k, A0, A1, P),
													pairs.Fst,
													pairs.Snd))
										})
									d.Otherwise(
										"Q lies on both charts: both preimages are traces of one proper ideal of A₀₁",
										func(e *Argument, on1 Fact) {
											overlapQ := e.Have(
												"Q's ideals are the traces on B₀ and B₁ of a maximal "+
													"ideal N of B₀₁, and its second ideal is rational",
												"maximal_ideal(restrict_ring(field_ring(L), B₀₁), "+
													"    ideal_span(restrict_ring(field_ring(L), B₀₁), fst(Q))) ∧ "+
													"fst(Q) = B₀ ∩ ideal_span(restrict_ring(field_ring(L), B₀₁), fst(Q)) ∧ "+
													"snd(Q) = B₁ ∩ ideal_span(restrict_ring(field_ring(L), B₀₁), fst(Q))",
												By(
													on0,
													on1,
													kInB0,
													kInB1,
													subfields,
													rationalQ,
													pairB,
													biaffine_rational_point.RationalPointOverlap.At(overlapB, B0, B1, t, tInv, k, inverse, Q)))
											N, nDef := e.LetAs[Set[A]]("N", "ideal_span(restrict_ring(field_ring(L), B₀₁), fst(Q))")
											traces := e.Conjuncts(
												overlapQ,
												"N is a maximal ideal of B₀₁",
												"fst(Q) is its trace on B₀",
												"snd(Q) is its trace on B₁")
											secondQ := e.Have(
												"snd(Q) is a rational ideal of B₁",
												"rational_ideal(field_ring(L), k, B₁, snd(Q))",
												By(
													on1,
													rationalQ,
													biaffine_rational_point.BiaffineRationalPointDef.At(overlapB, k, B0, B1, Q),
													quotient_ring.RationalIdealDef.At(overlapB, k, B1, sndQ),
													quotient_ring.RationalIdealDef.At(ring, k, B1, sndQ),
													module_record.RestrictRingTwice.At(ring, B01, B1)))
											pre := e.TermAs[Set[A]]("{y:A | y ∈ A₀₁ ∧ σ(y) ∈ N}")
											preIdeal := e.Have(
												"the preimage of N in A₀₁ is a proper ideal",
												"ring_ideal(restrict_ring(field_ring(L), A₀₁), {y:A | y ∈ A₀₁ ∧ σ(y) ∈ N}) ∧ "+
													"L.one ∉ {y:A | y ∈ A₀₁ ∧ σ(y) ∈ N}",
												By(
													Normalized,
													traces[0],
													homParts[2],
													ring_ideal.MaximalIdealIdeal.At(overlapB, N),
													ring_ideal.MaximalIdealProper.At(overlapB, N),
													ring_homomorphism.PreimageIdeal.Read(homParts[2]).AsFact().At(N),
													ring_homomorphism.MapOne.Read(homParts[2]),
													functions.PreimageOnDef))
											splitPre := e.Conjuncts(
												preIdeal,
												"it is an ideal of A₀₁",
												"which misses one")
											asTraces := e.Have(
												"the preimages of fst(Q) and snd(Q) are its traces on A₀ and A₁",
												"{x:A | x ∈ A₀ ∧ σ(x) ∈ fst(Q)} = A₀ ∩ {y:A | y ∈ A₀₁ ∧ σ(y) ∈ N} ∧ "+
													"{x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)} = A₁ ∩ {y:A | y ∈ A₀₁ ∧ σ(y) ∈ N}",
												BySets(traces[1], traces[2], maps0, maps1, chartsA))
											spans := e.Have(
												"A₀₁ being A₀ with t inverted and A₁ with t⁻¹ inverted, each trace spans the preimage of N",
												"ideal_span(restrict_ring(field_ring(L), A₀₁), A₀ ∩ {y:A | y ∈ A₀₁ ∧ σ(y) ∈ N}) = "+
													"{y:A | y ∈ A₀₁ ∧ σ(y) ∈ N} ∧ "+
													"ideal_span(restrict_ring(field_ring(L), A₀₁), A₁ ∩ {y:A | y ∈ A₀₁ ∧ σ(y) ∈ N}) = "+
													"{y:A | y ∈ A₀₁ ∧ σ(y) ∈ N}",
												By(
													overlapRing[0],
													overlapRing[1],
													overlapRing[2],
													overlapRing[3],
													units,
													splitPre[0],
													comm_ring.MulCommOn.Read(overlapRing[0]).AsFact().At(t, tInv),
													ring_away.RingAwaySpanOfContraction.At(overlapA, A0, t, tInv, pre),
													ring_away.RingAwaySpanOfContraction.At(overlapA, A1, tInv, t, pre)))
											rationalPre := e.Have(
												"both preimages are rational ideals over the overlap",
												"rational_ideal(restrict_ring(field_ring(L), A₀₁), k, A₁, {x:A | x ∈ A₁ ∧ σ(x) ∈ snd(Q)})",
												By(
													chartsA,
													kInA1,
													homParts[1],
													fixed,
													secondQ,
													L,
													quotient_ring.RationalIdealPreimage.At(lops, k, A1, B1, sndQ, σ),
													quotient_ring.RationalIdealDef.At(overlapA, k, A1, second),
													quotient_ring.RationalIdealDef.At(ring, k, A1, second),
													module_record.RestrictRingTwice.At(ring, A01, A1)))
											e.Show(
												"so the pullback is a rational point of the first pair",
												By(
													asTraces,
													spans,
													splitPre[1],
													rationalFirst,
													properFirst,
													rationalPre,
													biaffine_rational_point.BiaffineRationalPointDef.At(overlapA, k, A0, A1, P),
													pairs.Fst,
													pairs.Snd))
											_ = nDef
										})
								}))
							regular := regularFrom(c, rational, nonzero)
							identities := c.Conjuncts(
								charts,
								"the pullback's chart is A₀",
								"its ideal is the first preimage",
								"Q's chart is B₀",
								"its ideal is fst(Q)")
							c.Do(identities[1].Rw(), identities[3].Rw(), identities[0].Rw(), identities[2].Rw())
							c.Show(
								"the pullback is regular, and its chart and ideal correspond to Q's over C₀",
								BySets(regular, maps0, c0))
						})
				}))
			pointsK := a.Conjuncts(
				GroupPremises(
					subfieldk,
					closed,
					subfieldK,
					fractionsK,
					pairA,
					kInA0,
					kInA1,
					dedekindA0,
					dedekindA1,
					Read(DedekindPairPoints, L).At(k, K, A0, A1, A01, t)),
				"at each regular point of the first pair the order is a discrete valuation with a uniformizer",
				"a nonzero function of K has finitely many zeros and poles")
			pointsM := a.Conjuncts(
				GroupPremises(
					subfieldk,
					closed,
					subfieldM,
					fractionsM,
					pairB,
					kInB0,
					kInB1,
					dedekindB0,
					dedekindB1,
					Read(DedekindPairPoints, L).At(k, M, B0, B1, B01, t)),
				"at each regular point of the second pair the order is a discrete valuation with a uniformizer",
				"a nonzero function of M has finitely many zeros and poles")
			keeps := a.Have(
				"σ keeps orders at corresponding points",
				Statement{
					Binders:    "∀Q:prod(set(A), set(A)).",
					Hypotheses: []string{"«pointM»(Q)"},
					Conclusion: "«pointK»(«pullback»(Q)) ∧ " +
						"(∀g:A. g ∈ K ∧ g ≠ L.zero ⇒ «orderM»(Q, σ(g)) = «orderK»(«pullback»(Q), g))",
				},
				Derive(func(b *Argument) {
					Q := b.FixAs[Prod[Set[A], Set[A]]]("Q")
					point := b.Assume()
					P := b.TermAs[Prod[Set[A], Set[A]]]("«pullback»(Q)")
					chartP, idealP :=
						b.TermAs[Set[A]]("point_chart(A₀, A₁, «pullback»(Q))"),
						b.TermAs[Set[A]]("point_ideal(A₀, «pullback»(Q))")
					chartQ, idealQ := b.TermAs[Set[A]]("point_chart(B₀, B₁, Q)"), b.TermAs[Set[A]]("point_ideal(B₀, Q)")
					parts := b.Conjuncts(
						GroupPremises(point, corr.At(Q)),
						"the pullback P of Q is regular",
						"σ maps P's chart into Q's",
						"their ideals correspond along σ",
						"over a base chart σ fixes")
					C, base := b.UnpackAs[Set[A]](parts[3], "C")
					baseParts := b.Conjuncts(
						base,
						"C is a subring of L",
						"inside P's chart",
						"and inside Q's",
						"fixed by σ",
						"P's chart is unramified over C",
						"and so is Q's")
					localP := b.Conjuncts(
						GroupPremises(
							subfieldk,
							subfieldK,
							fractionsK,
							pairA,
							kInA0,
							kInA1,
							dedekindA0,
							dedekindA1,
							parts[0],
							L,
							DedekindPairPointIdeal.At(lops, k, K, A0, A1, A01, t, P)),
						"P's chart is a subring of L",
						"inside K",
						"where P's ideal is maximal",
						"and not zero")
					localQ := b.Conjuncts(
						GroupPremises(
							subfieldk,
							subfieldM,
							fractionsM,
							pairB,
							kInB0,
							kInB1,
							dedekindB0,
							dedekindB1,
							point,
							L,
							DedekindPairPointIdeal.At(lops, k, M, B0, B1, B01, t, Q)),
						"Q's chart is a subring of L",
						"inside M",
						"where Q's ideal is maximal",
						"and not zero")
					valuedP := b.Conjuncts(
						b.Simplified(
							GroupPremises(parts[0], pointsK[0].At(P)),
							Fwd(PointLocalRingDef),
							Fwd(module_record.RestrictRingTwice)),
						"the order at P is a valuation of K",
						"nonnegative exactly on the local ring of P's chart at its ideal",
						"one off the square of the ideal",
						"and somewhere one")
					valuedQ := b.Conjuncts(
						b.Simplified(
							GroupPremises(point, pointsM[0].At(Q)),
							Fwd(PointLocalRingDef),
							Fwd(module_record.RestrictRingTwice)),
						"the order at Q is a valuation of M",
						"nonnegative exactly on the local ring of Q's chart at its ideal",
						"one off the square of the ideal",
						"and somewhere one")
					unramified := b.Have(
						"P's and Q's ideals are unramified over C",
						"unramified_over(L, C, point_chart(A₀, A₁, «pullback»(Q)), point_ideal(A₀, «pullback»(Q))) ∧ "+
							"unramified_over(L, C, point_chart(B₀, B₁, Q), point_ideal(B₀, Q))",
						By(baseParts[4], baseParts[5], localP[2], localP[3], localQ[2], localQ[3]))
					orders := b.Have(
						"so σ keeps orders at P and Q",
						"∀g:A. g ∈ K ∧ g ≠ L.zero ⇒ «orderM»(Q, σ(g)) = «orderK»(«pullback»(Q), g)",
						Derive(func(c *Argument) {
							g := c.FixAs[A]("g")
							given := c.Assume()
							c.Show(
								"the local rings correspond and C ∩ P's ideal = C ∩ Q's lies outside both squares",
								By(
									subfieldK,
									subfieldM,
									hom,
									localP[0],
									localQ[0],
									baseParts[0],
									localP[1],
									localQ[1],
									baseParts[1],
									baseParts[2],
									baseParts[3],
									parts[1],
									parts[2],
									localP[2],
									localQ[2],
									unramified,
									valuedP[0],
									valuedQ[0],
									valuedP[1],
									valuedQ[1],
									valuedP[2],
									valuedQ[2],
									given,
									L,
									At(
										ordersKept,
										lops,
										K,
										M,
										chartP,
										chartQ,
										C,
										idealP,
										idealQ,
										σ,
										c.TermAs[Fun[A, Int]]("«orderK»(«pullback»(Q))"),
										c.TermAs[Fun[A, Int]]("«orderM»(Q)"),
										g)))
						}))
					b.Show(
						"the pullback is regular, and σ keeps orders there",
						By(parts[0], orders))
				}))
			fibres := a.Have(
				"each regular point of the first pair is the pullback of finitely many",
				Statement{
					Binders:    "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{"«pointK»(P)"},
					Conclusion: "finite({Q:prod(set(A), set(A)) | «pointM»(Q) ∧ «pullback»(Q) = P})",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[Prod[Set[A], Set[A]]]("P")
					point := b.Assume()
					chartP := b.TermAs[Set[A]]("point_chart(A₀, A₁, P)")
					localP := b.Have(
						"P's ideal is a nonzero maximal ideal of its chart, a subring of K",
						"subring(field_ring(L), point_chart(A₀, A₁, P)) ∧ "+
							"point_chart(A₀, A₁, P) ⊆ K ∧ "+
							"maximal_ideal(restrict_ring(field_ring(L), point_chart(A₀, A₁, P)), point_ideal(A₀, P)) ∧ "+
							"point_ideal(A₀, P) ≠ {L.zero}",
						By(
							subfieldk,
							subfieldK,
							fractionsK,
							pairA,
							kInA0,
							kInA1,
							dedekindA0,
							dedekindA1,
							point,
							L,
							DedekindPairPointIdeal.At(lops, k, K, A0, A1, A01, t, P)))
					base := b.Have(
						"some base chart C fixed by σ lies in P's chart and in M, P's chart being unramified over it",
						"∃C:set(A). "+
							"    subring(field_ring(L), C) ∧ "+
							"    C ⊆ point_chart(A₀, A₁, P) ∧ "+
							"    C ⊆ M ∧ "+
							"    (∀x:A. x ∈ C ⇒ σ(x) = x) ∧ "+
							"    «unramified»(C, point_chart(A₀, A₁, P))",
						Derive(func(c *Argument) {
							c.Cases(c.TermAs[Bool]("fst(P) = A₀"))
							c.When(
								"P lies off chart A₀, so its chart is A₁, over C₁",
								func(d *Argument, off Fact) {
									d.Take(C1)
									d.Show(
										"C₁ lies in A₁ and in B₁ ⊆ M",
										BySets(
											off,
											fixes,
											unramifiedA1,
											subringC1,
											base1,
											chartsB,
											biaffine_rational_point.PointOffChartZero.At(A0, A1, P)))
								})
							c.Otherwise(
								"P lies on chart A₀, over C₀",
								func(d *Argument, on0 Fact) {
									d.Take(C0)
									d.Show(
										"C₀ lies in A₀ and in B₀ ⊆ M",
										BySets(
											on0,
											fixes,
											unramifiedA0,
											subringC0,
											base0,
											chartsB,
											biaffine_rational_point.PointOnChartZero.At(A0, A1, P)))
								})
						}))
					C, baseFacts := b.UnpackAs[Set[A]](base, "C")
					π, uniformizer := b.ObtainAs[A](
						"P's ideal meets C outside its square",
						"∃π:A. "+
							"    π ∈ C ∧ "+
							"    π ∈ point_ideal(A₀, P) ∧ "+
							"    π ∉ "+
							"    ideal_mul(restrict_ring(field_ring(L), point_chart(A₀, A₁, P)), "+
							"        point_ideal(A₀, P), "+
							"        point_ideal(A₀, P))",
						BySets(
							localP,
							baseFacts,
							chart_ideal.UnramifiedOverDef.At(lops, C, chartP, b.TermAs[Set[A]]("point_ideal(A₀, P)"))),
						Named("π"))
					inFields := b.Have(
						"π lies in K and in M, and σ fixes it",
						"π ∈ K ∧ π ∈ M ∧ σ(π) = π",
						BySets(uniformizer, localP, baseFacts))
					orderOne := b.Have(
						"π is a nonzero function of order one at P",
						"π ≠ L.zero ∧ «orderK»(P, π) = &1",
						By(
							point,
							pointsK[0],
							uniformizer,
							localP,
							module_record.RestrictRingTwice.At(ring, K, chartP),
							comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(chartP),
							ring_ideal.MaximalIdealIdeal.At(
								b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), point_chart(A₀, A₁, P))"),
								b.TermAs[Set[A]]("point_ideal(A₀, P)")),
							ring_ideal.IdealSubset.At(
								b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), point_chart(A₀, A₁, P))"),
								b.TermAs[Set[A]]("point_ideal(A₀, P)")),
							ring_ideal.IdealMulIdeal.At(
								b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), point_chart(A₀, A₁, P))"),
								b.TermAs[Set[A]]("point_ideal(A₀, P)"),
								b.TermAs[Set[A]]("point_ideal(A₀, P)")),
							ring_ideal.IdealZero.At(
								b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), point_chart(A₀, A₁, P))"),
								b.TermAs[Set[A]]("ideal_mul(restrict_ring(field_ring(L), point_chart(A₀, A₁, P)), "+
									"    point_ideal(A₀, P), "+
									"    point_ideal(A₀, P))"))))
					zeros := b.Have(
						"every point Q over P has order one at π, so is a zero of π",
						"∀Q:prod(set(A), set(A)). «pointM»(Q) ∧ «pullback»(Q) = P ⇒ «orderM»(Q, π) ≠ &0",
						Derive(func(c *Argument) {
							Q := c.FixAs[Prod[Set[A], Set[A]]]("Q")
							over := c.Assume()
							atQ := c.Have(
								"orders at Q read orders at P",
								"∀g:A. g ∈ K ∧ g ≠ L.zero ⇒ «orderM»(Q, σ(g)) = «orderK»(P, g)",
								By(over, keeps.At(Q)))
							c.Show(
								"σ fixes π, so its order at Q is its order one at P",
								ByArith(orderOne, inFields, atQ.At(π)))
						}))
					finiteZeros := b.Have(
						"π has finitely many zeros on the second pair, and the points over P are among them",
						"finite({Q:prod(set(A), set(A)) | «pointM»(Q) ∧ «orderM»(Q, π) ≠ &0}) ∧ "+
							"{Q:prod(set(A), set(A)) | «pointM»(Q) ∧ «pullback»(Q) = P} ⊆ "+
							"{Q:prod(set(A), set(A)) | «pointM»(Q) ∧ «orderM»(Q, π) ≠ &0}",
						BySets(orderOne, inFields, zeros, pointsM[1].At(π)))
					b.Show(
						"so they are finitely many",
						By(
							finiteZeros,
							finite_set.FiniteSubset.At(
								b.TermAs[Set[Prod[Set[A], Set[A]]]]("{Q:prod(set(A), set(A)) | «pointM»(Q) ∧ «pullback»(Q) = P}"),
								b.TermAs[Set[Prod[Set[A], Set[A]]]](
									"{Q:prod(set(A), set(A)) | «pointM»(Q) ∧ «orderM»(Q, π) ≠ &0}"))))
				}))
			a.Show(
				"σ pulls points back to points, keeps orders, and has finite fibres",
				By(keeps, fibres))
		})
	}),
})}

// DedekindPairEmbeddingCofiniteImage — in the setting of DedekindPairEmbedding,
// let B₀ be generated over k[t] by a finite set and M be finite over k(t).
// Then all but finitely many regular points of the first pair are pullbacks
// of regular points of the second. σ fixes k[t] ⊆ C₀, hence its field of
// fractions k(t), so M is finite over σ(K) and B₀ is generated over σ(A₀) by
// the same finite set. Generic lying over (ring_away.GenericLyingOverEmbedding)
// then gives a nonzero c ∈ A₀ such that every maximal ideal of A₀ missing c is
// the pullback of a maximal ideal of B₀. That ideal is the first ideal of a
// regular point of the second pair, whose pullback has the same proper first
// ideal and so is the point itself
// (biaffine_rational_point.RationalPointsSeparate). Every other point lies off
// chart A₀, where its ideal holds t⁻¹, or holds c in its first ideal; a
// nonzero member of a point's ideal has positive order there
// (DedekindPairIdealOrderPositive), so these points are among the finitely
// many zeros and poles of t⁻¹ and of c.
var DedekindPairEmbeddingCofiniteImage = dedekindPairEmbeddingCofiniteImageThm{family.Add(registry.ProofEntry{
	Name: "DedekindPairEmbeddingCofiniteImage",
	Key:  "prop_f5849e283e8864e3",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k C₀ C₁ K A₀ A₁ A₀₁ M B₀ B₁ B₀₁:set(A). ∀t:A. ∀σ:(A → A).",
		Hypotheses: []string{
			"subfield(L, k)",
			"algebraically_closed_field(restrict_field(L, k))",
			"subfield(L, K)",
			"fraction_field_carrier(restrict_ring(field_ring(L), K), A₀₁)",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
			"k ⊆ A₀",
			"k ⊆ A₁",
			"dedekind_chart(L, k, A₀)",
			"dedekind_chart(L, k, A₁)",
			"subfield(L, M)",
			"fraction_field_carrier(restrict_ring(field_ring(L), M), B₀₁)",
			"biaffine(restrict_ring(field_ring(L), B₀₁), B₀, B₁, t, L.inv(t))",
			"k ⊆ B₀",
			"k ⊆ B₁",
			"dedekind_chart(L, k, B₀)",
			"dedekind_chart(L, k, B₁)",
			"subring(field_ring(L), C₀)",
			"subring(field_ring(L), C₁)",
			"«line» ⊆ C₀",
			"C₀ ⊆ A₀ ∩ B₀",
			"C₁ ⊆ A₁ ∩ B₁",
			"«unramified»(C₀, A₀)",
			"«unramified»(C₁, A₁)",
			"«unramified»(C₀, B₀)",
			"«unramified»(C₁, B₁)",
			"ring_homomorphism(restrict_ring(field_ring(L), K), restrict_ring(field_ring(L), M), σ)",
			"∀x:A. x ∈ C₀ ∪ C₁ ⇒ σ(x) = x",
			"image(σ, A₀) ⊆ B₀",
			"image(σ, A₁) ⊆ B₁",
			"∃G:set(A). finite(G) ∧ B₀ = generated_subring(field_ring(L), «line», G)",
			"finite_extension(L, field_adjoin(L, k, {t}), M)",
		},
		Conclusion: "finite(«missed»)",
		Abbrev: Abbrev{
			{Name: "missed", Text: "{P:prod(set(A), set(A)) | " +
				"    «pointK»(P) ∧ ¬(∃Q:prod(set(A), set(A)). «pointM»(Q) ∧ «pullback»(Q) = P)}"},
			{Name: "support", Text: "λg:A. {P:prod(set(A), set(A)) | «pointK»(P) ∧ «orderK»(P, g) ≠ &0}"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, C0, C1, K, A0, A1, A01, M, B0, B1, B01 *Expr[Set[A]],
		t *Expr[A],
		σ *Arrow[A, A],
		subfieldk, closed, subfieldK, fractionsK, pairA, kInA0, kInA1, dedekindA0, dedekindA1,
		subfieldM, fractionsM, pairB, kInB0, kInB1, dedekindB0, dedekindB1,
		subringC0, subringC1, lineInBase, base0, base1, unramifiedA0, unramifiedA1, unramifiedB0, unramifiedB1,
		hom, fixes, maps0, maps1, finiteType, finiteDegree Fact,
	) {
		lops := a.TermAs[FieldOps[A]]("L")
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		overlapA := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₀₁)")
		functionsK := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), K)")
		functionsM := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), M)")
		inverse := a.TermAs[Fun[A, A]]("L.inv")
		tInv := a.TermAs[A]("L.inv(t)")
		line := a.TermAs[Set[A]]("«line»")
		rational := a.TermAs[Set[A]]("field_adjoin(L, k, {t})")
		imageK, imageA0 := a.TermAs[Set[A]]("image(σ, K)"), a.TermAs[Set[A]]("image(σ, A₀)")
		overK := a.Conjuncts(
			GroupPremises(
				subfieldk,
				subfieldK,
				fractionsK,
				pairA,
				kInA0,
				dedekindA0,
				dedekindA1,
				Read(DedekindPairInSubfield, L).At(k, K, A0, A1, A01, t)),
			"L restricted to K is a field",
			"whose ring is L's ring restricted to K",
			"with carrier K",
			"with L's zero",
			"and L's inverse",
			"k is a subfield of it",
			"with the same restriction",
			"the overlap A₀₁ has K for its field of fractions",
			"the first pair glues over K",
			"A₀ is a Dedekind chart over K",
			"so is A₁")
		overM := a.Conjuncts(
			GroupPremises(
				subfieldk,
				subfieldM,
				fractionsM,
				pairB,
				kInB0,
				dedekindB0,
				dedekindB1,
				Read(DedekindPairInSubfield, L).At(k, M, B0, B1, B01, t)),
			"L restricted to M is a field",
			"whose ring is L's ring restricted to M",
			"with carrier M",
			"with L's zero",
			"and L's inverse",
			"k is a subfield of it",
			"with the same restriction",
			"the overlap B₀₁ has M for its field of fractions",
			"the second pair glues over M",
			"B₀ is a Dedekind chart over M",
			"so is B₁")
		chartsA := a.Have(
			"the charts of the first pair lie in its overlap, inside K, and are subrings of L",
			"A₀₁ ⊆ K ∧ "+
				"K ⊆ L.carrier ∧ "+
				"A₀ ⊆ A₀₁ ∧ "+
				"A₀ ⊆ K ∧ "+
				"A₁ ⊆ A₀₁ ∧ "+
				"subring(field_ring(L), A₀) ∧ "+
				"subring(field_ring(L), A₁)",
			BySets(
				fractionsK,
				subfieldK,
				pairA,
				field.FractionFieldCarrierDef.At(functionsK, A01),
				field.SubfieldDef.At(lops, K),
				invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)))
		chartsB := a.Have(
			"so do those of the second pair, inside M, which lies in L",
			"B₀₁ ⊆ M ∧ B₀ ⊆ M ∧ subring(field_ring(L), B₀) ∧ M ⊆ L.carrier",
			BySets(
				fractionsM,
				subfieldM,
				pairB,
				field.FractionFieldCarrierDef.At(functionsM, B01),
				field.SubfieldDef.At(lops, M),
				invertible_lattice_pair.ChartRingsInField.Read(L).At(B0, B1, B01, t)))
		units := a.Conjuncts(
			a.Have(
				"t lies in A₀ and t⁻¹ in A₁, both in K, with t·t⁻¹ = 1",
				"t ∈ L.carrier ∧ t ∈ A₀ ∧ t ∈ K ∧ L.inv(t) ∈ K ∧ L.inv(t) ∈ L.carrier ∧ t * L.inv(t) = L.one",
				BySets(chartsA, pairA, lattice_pair.BiaffineDef.At(overlapA, A0, A1, t, tInv))),
			"t lies in L",
			"t lies in A₀",
			"and in K",
			"t⁻¹ lies in K",
			"and in L",
			"t·t⁻¹ = 1")
		inverseNonzero := a.Have(
			"so t⁻¹ is not zero",
			"L.inv(t) ≠ L.zero",
			ByArith(L, units[0], units[4], units[5]))
		tm := a.MemberOf[on.L](t, units[0])
		subfields := a.Have(
			"k is a subfield of the overlap A₀₁",
			"ring_subfield(restrict_ring(field_ring(L), A₀₁), L.inv, k)",
			By(subfieldk, field.SubfieldRingSubfield.Read(L).At(k, A01)))
		// σ fixes k(t), so maps K onto a subfield over which M is finite.
		fixedLine := a.Have(
			"σ fixes k[t], which lies in C₀",
			"∀x:A. x ∈ «line» ⇒ σ(x) = x",
			BySets(fixes, lineInBase))
		rationalIn := a.Have(
			"k(t) is a subfield of L inside K, and k[t] has it for its field of fractions",
			"subfield(L, field_adjoin(L, k, {t})) ∧ "+
				"field_adjoin(L, k, {t}) ⊆ K ∧ "+
				"fraction_field_carrier(restrict_ring(field_ring(L), field_adjoin(L, k, {t})), «line»)",
			Derive(func(b *Argument) {
				within := b.Have(
					"K holds k and t",
					"k ⊆ K ∧ {t} ⊆ K",
					BySets(kInA0, chartsA, units[2]))
				b.Show(
					"k(t) is the least subfield of L holding them",
					By(
						subfieldk,
						subfieldK,
						within,
						algebraic_element.AdjoinElementSubfield.Read(L).At(k, tm),
						algebraic_element.AdjoinLeast.Read(L).At(k, b.TermAs[Set[A]]("{t}"), K),
						integral_element.RationalFunctionsFractionField.Read(L).At(k, tm)))
			}))
		fixedRational := a.Have(
			"σ fixes k(t): from x·b = a with a, b in k[t] it follows that σ(x)·b = a",
			"∀x:A. x ∈ field_adjoin(L, k, {t}) ⇒ σ(x) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				num, den, fraction := b.Obtain2As[A, A](
					"x is a quotient a/b of members of k[t]",
					"∃a b:A. a ∈ «line» ∧ b ∈ «line» ∧ b ≠ L.zero ∧ x * b = a",
					By(
						rationalIn,
						xIn,
						field.FractionFieldCarrierDef.At(
							b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), field_adjoin(L, k, {t}))"), line)),
					Named("a", "b"))
				members := b.Have(
					"x and b lie in K, and x, a, b and σ(x) in L",
					"x ∈ K ∧ b ∈ K ∧ x ∈ L.carrier ∧ a ∈ L.carrier ∧ b ∈ L.carrier ∧ σ(x) ∈ L.carrier",
					BySets(
						xIn,
						fraction,
						rationalIn,
						lineInBase,
						base0,
						chartsA,
						chartsB,
						ring_homomorphism.MapIn.Read(hom).AsFact().At(x)))
				image := b.Have(
					"σ keeps the product x·b and fixes a and b",
					"σ(x) * b = a",
					By(
						Normalized,
						members,
						fraction,
						fixedLine.At(num),
						fixedLine.At(den),
						ring_homomorphism.MapMul.Read(hom).AsFact().At(x, den)))
				b.Show(
					"so σ(x) = x, b being nonzero",
					ByArith(L, members, fraction, image))
			}))
		intoL := a.Have(
			"σ is a ring map from K into L",
			"ring_homomorphism(restrict_ring(field_ring(L), K), field_ring(L), σ)",
			By(
				field.RingOn.Read(L),
				hom,
				chartsB,
				ring_homomorphism.RingHomExtendTarget.At(functionsK, ring, σ, M)))
		embedded := a.Have(
			"a ring map of fields is injective, so σ(K) is a subfield of L, inside M and holding k(t)",
			"subfield(L, image(σ, K)) ∧ "+
				"injective_on(K, σ) ∧ "+
				"image(σ, K) ⊆ M ∧ "+
				"field_adjoin(L, k, {t}) ⊆ image(σ, K)",
			BySets(
				ring_homomorphism.MapIn.Read(hom),
				L,
				subfieldK,
				intoL,
				rationalIn,
				fixedRational,
				ring_homomorphism.SubfieldHomomorphismEmbedding.At(lops, lops, K, σ)))
		finiteOver := a.Have(
			"M is finite over σ(K), being finite over k(t) ⊆ σ(K)",
			"finite_extension(L, image(σ, K), M)",
			By(
				rationalIn,
				embedded,
				subfieldM,
				finiteDegree,
				field_extension.TowerFinite.Read(L).At(rational, imageK, M)))
		// B₀ is generated over σ(A₀) by the finite set that generates it over k[t].
		G, generated := a.UnpackAs[Set[A]](finiteType, "G")
		generators := a.Conjuncts(
			generated,
			"G is finite",
			"B₀ is generated over k[t] by G")
		sg := a.TermAs[Set[A]]("generated_subring(field_ring(L), image(σ, A₀), G)")
		inB0 := a.Have(
			"k[t] and G lie in B₀, which they generate, so G lies in M and in L",
			"«line» ∪ G ⊆ B₀ ∧ G ⊆ M ∧ G ⊆ L.carrier",
			Derive(func(b *Argument) {
				lineAndG := b.Have(
					"k[t] and G lie in B₀",
					"«line» ∪ G ⊆ B₀",
					By(
						generators[1],
						chartsB,
						set_order.SubsetRefl.At(B0),
						algebraic_element.GeneratedSubringLeast.At(ring, line, G, B0)))
				b.Show(
					"and B₀ lies in M, inside L",
					BySets(lineAndG, chartsB))
			}))
		subringImage := a.Have(
			"σ(A₀) is a subring of L, the image of the subring A₀ of K",
			"subring(field_ring(L), image(σ, A₀))",
			By(
				chartsA,
				chartsB,
				hom,
				comm_ring.SubringRestrict.At(ring, A0, K),
				ring_homomorphism.SubringImage.At(functionsK, functionsM, σ, A0),
				comm_ring.SubringOfRestrict.At(ring, M, imageA0)))
		structure := a.Have(
			"σ(A₀)[G] is a subring of L holding G and k[t], which σ fixes inside A₀",
			"subring(field_ring(L), generated_subring(field_ring(L), image(σ, A₀), G)) ∧ "+
				"«line» ∪ G ⊆ generated_subring(field_ring(L), image(σ, A₀), G)",
			Derive(func(b *Argument) {
				generated := b.Have(
					"σ(A₀)[G] is a subring of L holding σ(A₀) and G",
					"subring(field_ring(L), generated_subring(field_ring(L), image(σ, A₀), G)) ∧ "+
						"image(σ, A₀) ∪ G ⊆ generated_subring(field_ring(L), image(σ, A₀), G)",
					By(subringImage, inB0, algebraic_element.GeneratedSubringStructure.Read(L).At(imageA0, G)))
				b.Show(
					"and k[t] lies in σ(A₀), σ fixing it inside C₀ ⊆ A₀",
					BySets(generated, fixedLine, lineInBase, base0))
			}))
		same := a.Have(
			"B₀ is σ(A₀)[G], each lying in the other",
			"B₀ = generated_subring(field_ring(L), image(σ, A₀), G)",
			Derive(func(b *Argument) {
				inside := b.Have(
					"σ(A₀) and G lie in B₀",
					"image(σ, A₀) ∪ G ⊆ B₀",
					BySets(maps0, inB0))
				b.Show(
					"so the two generated rings lie in each other",
					By(
						generators[1],
						chartsB,
						structure,
						inside,
						algebraic_element.GeneratedSubringLeast.At(ring, line, G, sg),
						algebraic_element.GeneratedSubringLeast.At(ring, imageA0, G, B0),
						set_order.SubsetAntisym.At(B0, sg)))
			}))
		fractionsA0 := a.Have(
			"A₀ has K for its field of fractions",
			"fraction_field_carrier(restrict_ring(field_ring(L), K), A₀)",
			By(
				Normalized,
				overK[1],
				overK[7],
				overK[8],
				overK[9],
				overK[10],
				Read(DedekindPairChartData, overK[0]).At(k, A0, A1, A01, t)))
		c, lyingOver := a.UnpackAs[A](
			GroupPremises(
				subfieldK,
				subfieldM,
				hom,
				chartsA,
				fractionsA0,
				finiteOver,
				generators[0],
				inB0,
				ring_away.GenericLyingOverEmbedding.Read(L).At(K, M, A0, G, σ)),
			"c")
		lying := a.Conjuncts(
			lyingOver,
			"c lies in A₀",
			"c is not zero",
			"every maximal ideal of A₀ missing c is the pullback of a maximal ideal of σ(A₀)[G]")
		cIn := a.Have(
			"c is a nonzero member of K",
			"c ∈ K ∧ c ≠ L.zero",
			BySets(lying[0], lying[1], chartsA))
		// The regular points of the first pair, their orders, and the points over them.
		pointsK := a.Conjuncts(
			GroupPremises(
				subfieldk,
				closed,
				subfieldK,
				fractionsK,
				pairA,
				kInA0,
				kInA1,
				dedekindA0,
				dedekindA1,
				Read(DedekindPairPoints, L).At(k, K, A0, A1, A01, t)),
			"at each regular point of the first pair the order is a discrete valuation with a uniformizer",
			"a nonzero function of K has finitely many zeros and poles")
		pullbacks := a.Conjuncts(
			GroupPremises(
				subfieldk,
				closed,
				subfieldK,
				fractionsK,
				pairA,
				kInA0,
				kInA1,
				dedekindA0,
				dedekindA1,
				subfieldM,
				fractionsM,
				pairB,
				kInB0,
				kInB1,
				dedekindB0,
				dedekindB1,
				subringC0,
				subringC1,
				lineInBase,
				base0,
				base1,
				unramifiedA0,
				unramifiedA1,
				unramifiedB0,
				unramifiedB1,
				hom,
				fixes,
				maps0,
				maps1,
				Read(DedekindPairEmbedding, L).At(k, C0, C1, K, A0, A1, A01, M, B0, B1, B01, t, σ)),
			"a regular point of the second pair pulls back to a regular point of the first, keeping orders",
			"each regular point of the first pair is the pullback of finitely many")
		rationalPoints := a.Have(
			"a regular point of the first pair is a rational point over its overlap",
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
						lattice_pair_twist.BiaffineRegularPointDef.At(functionsK, k, A0, A1, A01, P),
						module_record.RestrictRingTwice.At(ring, K, A01)))
			}))
		idealOrder := a.Have(
			"a nonzero member of the ideal of a regular point of the first pair has positive order there",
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
					"the first pair is a Dedekind pair over K, where the order is read in the ring of functions of K",
					By(
						overK[1],
						overK[3],
						overK[5],
						overK[7],
						overK[8],
						overK[9],
						overK[10],
						kInA0,
						kInA1,
						given[0],
						given[1],
						given[2],
						DedekindPairIdealOrderPositive.Read(overK[0]).At(k, A0, A1, A01, t, P, g)))
			}))
		lifts := a.Have(
			"every regular point on chart A₀ whose first ideal misses "+
				"c is the pullback of a regular point of the second pair",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"«pointK»(P)", "fst(P) ≠ A₀", "c ∉ fst(P)"},
				Conclusion: "∃Q:prod(set(A), set(A)). «pointM»(Q) ∧ «pullback»(Q) = P",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				given := b.Conjuncts(
					b.Assume(),
					"P is a regular point",
					"on chart A₀",
					"whose first ideal misses c")
				fstP := b.TermAs[Set[A]]("fst(P)")
				ringA0 := b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₀)")
				maximalP := b.Have(
					"fst(P) is a nonzero maximal ideal of A₀",
					"maximal_ideal(restrict_ring(field_ring(L), A₀), fst(P)) ∧ fst(P) ≠ {L.zero}",
					By(
						Normalized,
						given[1],
						subfieldk,
						subfieldK,
						fractionsK,
						pairA,
						kInA0,
						kInA1,
						dedekindA0,
						dedekindA1,
						given[0],
						biaffine_rational_point.PointOnChartZero.At(A0, A1, P),
						L,
						DedekindPairPointIdeal.At(lops, k, K, A0, A1, A01, t, P)))
				n, above := b.ObtainAs[Set[A]](
					"so fst(P) is the pullback of a maximal ideal n of B₀ = σ(A₀)[G]",
					"∃n:set(A). "+
						"    maximal_ideal(restrict_ring(field_ring(L), B₀), n) ∧ {x:A | x ∈ A₀ ∧ σ(x) ∈ n} = fst(P)",
					By(maximalP, given[2], same, lying[2].At(fstP)),
					Named("n"))
				nParts := b.Conjuncts(
					above,
					"n is a maximal ideal of B₀",
					"pulling back to fst(P)")
				x, xIn := b.ObtainAs[A](
					"the nonzero ideal fst(P) holds a nonzero x",
					"∃x:A. x ∈ fst(P) ∧ x ≠ L.zero",
					BySets(
						maximalP,
						ring_ideal.MaximalIdealIdeal.At(ringA0, fstP),
						ring_ideal.IdealZero.At(ringA0, fstP)),
					Named("x"))
				placed := b.Have(
					"x lies in A₀ ⊆ K, and σ(x) in n",
					"x ∈ K ∧ σ(x) ∈ n",
					BySets(xIn, nParts[1], chartsA))
				nonzero := b.Have(
					"σ(x) is not zero, σ being injective on K, so n is not zero",
					"n ≠ {L.zero}",
					BySets(xIn, placed, embedded, ring_homomorphism.ZeroIffImageZero.Read(hom).AsFact().At(x)))
				Q, over := b.ObtainAs[Prod[Set[A], Set[A]]](
					"n is the first ideal of a regular point Q of the second pair",
					"∃Q:prod(set(A), set(A)). «pointM»(Q) ∧ fst(Q) = n",
					By(
						closed,
						kInB0,
						kInB1,
						chartsB,
						nParts[0],
						nonzero,
						overM[1],
						overM[2],
						overM[3],
						overM[5],
						overM[6],
						overM[8],
						overM[9],
						overM[10],
						field.RestrictFieldRecords.At(lops, M, B0),
						Read(DedekindPairMaximalPoint, overM[0]).At(k, B0, B1, B01, t, n)),
					Named("Q"))
				qParts := b.Conjuncts(
					over,
					"Q is a regular point of the second pair",
					"with first ideal n")
				pbQ := b.TermAs[Prod[Set[A], Set[A]]]("«pullback»(Q)")
				pulled := b.Have(
					"Q's pullback is a regular point of the first pair with first ideal fst(P)",
					"«pointK»(«pullback»(Q)) ∧ fst(«pullback»(Q)) = fst(P)",
					By(qParts[0], qParts[1], nParts[1], pullbacks[0].At(Q), pairs.Fst))
				equal := b.Have(
					"two rational points of the first pair with one proper first ideal coincide, so Q's pullback is P",
					"«pullback»(Q) = P",
					Derive(func(d *Argument) {
						different := d.SupposeNot()
						d.Show(
							"else fst(P) would not hold the first ideal of Q's pullback, which is fst(P) itself",
							By(
								different,
								pulled,
								given[0],
								given[1],
								pairA,
								subfields,
								kInA0,
								kInA1,
								rationalPoints.At(P),
								rationalPoints.At(pbQ),
								set_order.SubsetRefl.At(fstP),
								biaffine_rational_point.RationalPointsSeparate.At(overlapA, A0, A1, t, tInv, k, inverse, P, pbQ)))
					}))
				b.Take(Q)
				b.Show(
					"Q is a regular point of the second pair pulling back to P",
					By(qParts[0], equal))
			}))
		covered := a.Have(
			"a regular point of the first pair that is no pullback is a zero or pole of t⁻¹ or of c",
			Statement{
				Binders: "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"«pointK»(P)",
					"¬(∃Q:prod(set(A), set(A)). «pointM»(Q) ∧ «pullback»(Q) = P)",
				},
				Conclusion: "«orderK»(P, L.inv(t)) ≠ &0 ∨ «orderK»(P, c) ≠ &0",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				given := b.Conjuncts(
					b.Assume(),
					"P is a regular point",
					"which no regular point of the second pair pulls back to")
				b.Cases(b.TermAs[Bool]("fst(P) = A₀"))
				b.When(
					"off chart A₀ the ideal of P is snd(P), which holds t⁻¹",
					func(d *Argument, off Fact) {
						swapped := d.TermAs[Prod[Set[A], Set[A]]]("(snd(P), fst(P))")
						unit := d.Have(
							"read on the swapped pair, P is not on both charts, so its ideal snd(P) holds t⁻¹",
							"L.inv(t) ∈ point_ideal(A₀, P)",
							By(
								off,
								kInA0,
								kInA1,
								subfields,
								pairA,
								given[0],
								rationalPoints.At(P),
								lattice_pair.BiaffineSwap.At(overlapA, A0, A1, t, tInv),
								biaffine_rational_point.RationalPointSwap.At(overlapA, k, A0, A1, P),
								biaffine_rational_point.RationalPointOverlap.At(overlapA, A1, A0, tInv, t, k, inverse, swapped),
								biaffine_rational_point.PointOffChartZero.At(A0, A1, P),
								pairs.Fst,
								pairs.Snd))
						d.Show(
							"so t⁻¹ has positive order at P",
							ByArith(given[0], unit, inverseNonzero, idealOrder.At(P, tInv)))
					})
				b.Otherwise(
					"on chart A₀ the ideal of P is fst(P)",
					func(d *Argument, on0 Fact) {
						d.Cases(d.TermAs[Bool]("c ∈ fst(P)"))
						d.When(
							"fst(P) holds c, which then has positive order at P",
							func(e *Argument, holds Fact) {
								ideal := e.Have(
									"on chart A₀ the ideal of P is fst(P), which holds c",
									"c ∈ point_ideal(A₀, P)",
									By(Normalized, on0, holds, biaffine_rational_point.PointOnChartZero.At(A0, A1, P)))
								e.Show(
									"so c has positive order at P",
									ByArith(given[0], ideal, cIn, idealOrder.At(P, c)))
							})
						d.Otherwise(
							"fst(P) misses c, so P is a pullback, which it is not",
							func(e *Argument, misses Fact) {
								e.Show(
									"P is the pullback of a regular point of the second pair",
									By(given[0], given[1], on0, misses, lifts.At(P)))
							})
					})
			}))
		missed := a.TermAs[Set[Prod[Set[A], Set[A]]]]("«missed»")
		poles, zeros := a.TermAs[Set[Prod[Set[A], Set[A]]]]("«support»(L.inv(t))"),
			a.TermAs[Set[Prod[Set[A], Set[A]]]]("«support»(c)")
		either := a.TermAs[Set[Prod[Set[A], Set[A]]]]("«support»(L.inv(t)) ∪ «support»(c)")
		finiteBoth := a.Have(
			"t⁻¹ and c, nonzero functions of K, have finitely many zeros and poles on the first pair",
			"finite(«support»(L.inv(t)) ∪ «support»(c))",
			By(
				units[3],
				inverseNonzero,
				cIn,
				pointsK[1].At(tInv),
				pointsK[1].At(c),
				finite_set.FiniteUnionImp.At(poles, zeros)))
		inside := a.Have(
			"the points that are no pullbacks lie among them",
			"«missed» ⊆ «support»(L.inv(t)) ∪ «support»(c)",
			BySets(covered))
		a.Show(
			"so they are finitely many",
			By(finiteBoth, inside, finite_set.FiniteSubset.At(missed, either)))
	}),
})}
