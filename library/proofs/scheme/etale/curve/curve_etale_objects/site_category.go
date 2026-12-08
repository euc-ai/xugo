// site_category.go — the étale site over any field and any base: it is a
// category, an inclusion of function fields that carries chart rings into
// chart rings is a morphism, and a biaffine base is its terminal object.

package curve_etale_objects

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartFieldSubfield — The function field of a triple whose overlap ring is a subring of the field is a subfield: the fractions of the overlap ring are the field it generates.
var ChartFieldSubfield = chartFieldSubfieldThm{family.Add(registry.ProofEntry{
	Name: "ChartFieldSubfield",
	Key:  "prop_9a84a12c16bad0af",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_on(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{"subring(field_ring(F), snd(snd(U)))"},
		Conclusion: "subfield(F, etale_chart_field(F, U))",
	}, func(a *Argument, F field.FieldFact[on.F], U *Expr[etaleChart], overlapRing Fact) {
		overlap := a.TermAs[Set[A]]("snd(snd(U))")
		a.Show(
			"the localization of the overlap ring at zero is the field it generates",
			By(
				overlapRing,
				EtaleChartFieldDef,
				subring_localization.SubringLocalizationAtZero.Read(F).At(overlap),
				integral_element.SubringFractionField.Read(F).At(overlap)))
	}),
})}

// ChartFieldIsFractionField — The function field of a triple is a subfield K of the field when the overlap ring lies in K and every member of K is a fraction of it: a fraction of the overlap ring is a quotient of members of K.
var ChartFieldIsFractionField = chartFieldIsFractionFieldThm{family.Add(registry.ProofEntry{
	Name: "ChartFieldIsFractionField",
	Key:  "prop_b0f3c8a9e591c117",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀K:set(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"subfield(F, K)",
			"fraction_field_carrier(restrict_ring(field_ring(F), K), snd(snd(U)))",
		},
		Conclusion: "etale_chart_field(F, U) = K",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		K *Expr[Set[A]],
		U *Expr[etaleChart],
		subfield, fractions Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(fractions, field.FractionFieldCarrierDef),
			"the overlap ring lies in K",
			"every member of K is a fraction of the overlap ring")
		quotients := a.Have(
			"a fraction of the overlap ring is a quotient of two members of K, so lies in K",
			"∀x y z:A. x ∈ F.carrier ∧ y ∈ snd(snd(U)) ∧ z ∈ snd(snd(U)) ∧ z ≠ F.zero ∧ x * z = y ⇒ x ∈ K",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				y := b.FixAs[A]("y")
				z := b.FixAs[A]("z")
				given := b.Assume()
				members := b.Have(
					"y and z lie in K, inside the field",
					"y ∈ K ∧ z ∈ K ∧ y ∈ F.carrier ∧ z ∈ F.carrier",
					BySets(given, subfield, parts[0], field.SubfieldSubset))
				quotient := b.Have(
					"x is y over z",
					"x = y / z",
					ByArith(F, members, given))
				b.Show(
					"a quotient of members of a subfield lies in it",
					By(Normalized, quotient, members, subfield, field.SubfieldDiv.Read(F).At(K, y, z)))
			}))
		a.Show(
			"the fractions of the overlap ring are exactly the members of K",
			Simp(Fwd(EtaleChartFieldDef), Fwd(subring_localization.SubringLocalizationDef)),
			BySets(quotients, parts[1], subfield, field.SubfieldSubset))
	}),
})}

// CurveEtaleCategory — The étale site over any field and any base is a category: the identity of the function field of an object, zero off it, is an embedding over the base, a composite of embeddings is one, the identities are units on either side, and composition of maps is associative.
var CurveEtaleCategory = curveEtaleCategoryThm{family.Add(registry.ProofEntry{
	Name: "CurveEtaleCategory",
	Key:  "prop_595f9cd890b85877",
	Build: family.Theorem(
		"∀F:field_on(A). ∀t:A. ∀A₀ A₁:set(A). category(curve_etale_category(F, t, A₀, A₁))",
		func(a *Argument, F field.FieldFact[on.F], t *Expr[A], A0, A1 *Expr[Set[A]]) {
			keepsZero := a.Have(
				"an embedding sends zero to zero and vanishes off the function field of its target",
				Statement{
					Binders:    "∀V U:prod(set(A), prod(set(A), set(A))). ∀σ:(A → A).",
					Hypotheses: []string{"etale_chart_embedding(F, A₀, A₁, V, U, σ)"},
					Conclusion: "σ(F.zero) = F.zero ∧ (∀x:A. x ∉ etale_chart_field(F, U) ⇒ σ(x) = F.zero)",
				},
				Derive(func(b *Argument) {
					b.FixAs[etaleChart]("V")
					b.FixAs[etaleChart]("U")
					b.FixAs[Fun[A, A]]("σ")
					parts := b.Conjuncts(
						b.Unfolded(b.Assume(), EtaleChartEmbeddingDef),
						"the map is zero off the function field of the target",
						"it is a ring homomorphism of function fields",
						"it fixes the base's charts",
						"it carries the first chart ring into the source's",
						"it carries the second chart ring into the source's")
					b.Show(
						"a ring homomorphism keeps zero, and the map is zero where it is normalized to be",
						SplitConj(
							Case(
								"zero goes to zero",
								By(ring_homomorphism.MapZero.Read(parts[1]))),
							Case(
								"off the function field the map is zero",
								By(parts[0], functions.NormalizeOnOut))))
				}))
			identity := a.Have(
				"the identity of the function field of an object, zero off it, is an embedding over the base",
				Statement{
					Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{"etale_chart_pair(F, t, A₀, A₁, U)"},
					Conclusion: "etale_chart_embedding(F, " +
						"    A₀, " +
						"    A₁, " +
						"    U, " +
						"    U, " +
						"    normalize_on(etale_chart_field(F, U), F.zero, λx:A. x))",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[etaleChart]("U")
					pair := b.Assume()
					rings := EtaleChartPairRings.Read(F).At(t, A0, A1, U)
					functionField := b.TermAs[Set[A]]("etale_chart_field(F, U)")
					comm := b.Have(
						"the function field is a subfield, so its ring is commutative",
						"comm_ring_on(restrict_ring(field_ring(F), etale_chart_field(F, U)))",
						By(
							pair,
							rings,
							At(ChartFieldSubfield, b.TermAs[FieldOps[A]]("F"), U),
							field.SubfieldCommRing.Read(F).At(functionField)))
					ring := b.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, U))")
					hom := b.Have(
						"the identity, zero off the function field, is a ring homomorphism of it",
						"ring_homomorphism(restrict_ring(field_ring(F), etale_chart_field(F, U)), "+
							"    restrict_ring(field_ring(F), etale_chart_field(F, U)), "+
							"    normalize_on(etale_chart_field(F, U), F.zero, λx:A. x))",
						By(
							ring_homomorphism.RingHomIdentity.Read(comm),
							ring_homomorphism.RingHomNormalize.At(
								ring,
								ring,
								b.TermAs[A]("F.zero"),
								b.TermAs[Fun[A, A]]("λx:A. x"))))
					b.Show(
						"the base's charts and the chart rings lie in the function field, where the map is the identity",
						Simp(Fwd(EtaleChartEmbeddingDef)),
						BySets(hom, pair, rings, functions.NormalizeOnIdempotent, functions.NormalizeOnDef))
				}))
			composite := a.Have(
				"a composite of embeddings is an embedding",
				Statement{
					Binders: "∀V W U:prod(set(A), prod(set(A), set(A))). ∀f g:(A → A).",
					Hypotheses: []string{
						"etale_chart_embedding(F, A₀, A₁, V, W, f)",
						"etale_chart_embedding(F, A₀, A₁, W, U, g)",
					},
					Conclusion: "etale_chart_embedding(F, A₀, A₁, V, U, f ∘ g)",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[etaleChart]("V")
					W := b.FixAs[etaleChart]("W")
					U := b.FixAs[etaleChart]("U")
					f := b.FixAs[Fun[A, A]]("f")
					g := b.FixAs[Fun[A, A]]("g")
					given := b.Conjuncts(
						b.Assume(),
						"f is an embedding",
						"g is an embedding")
					fParts := b.Conjuncts(
						b.Unfolded(given[0], EtaleChartEmbeddingDef),
						"f is zero off the function field of W",
						"f is a ring homomorphism from the function field of W to that of V",
						"f fixes the base's charts",
						"f carries the first chart ring of W into V's",
						"f carries the second chart ring of W into V's")
					gParts := b.Conjuncts(
						b.Unfolded(given[1], EtaleChartEmbeddingDef),
						"g is zero off the function field of U",
						"g is a ring homomorphism from the function field of U to that of W",
						"g fixes the base's charts",
						"g carries the first chart ring of U into W's",
						"g carries the second chart ring of U into W's")
					b.Show(
						"the five conditions of an embedding, each from those of f and g",
						Simp(Fwd(EtaleChartEmbeddingDef)),
						SplitConjAll(
							Case(
								"off the function field of U, g is zero and f keeps zero",
								By(
									keepsZero.At(V, W, f),
									given[0],
									keepsZero.At(W, U, g),
									given[1],
									functions.NormalizeOnDef,
									functions.ComposeApply)),
							Case(
								"a composite of ring homomorphisms is one",
								By(gParts[1], fParts[1], ring_homomorphism.RingHomCompose, functions.ComposeApply)),
							Case(
								"both fix the base's charts",
								By(fParts[2], gParts[2], functions.ComposeApply)),
							Case(
								"the first chart ring of U goes into W's and then into V's",
								BySets(fParts[3], gParts[3], functions.ComposeApply)),
							Case(
								"the second chart ring of U goes into W's and then into V's",
								BySets(fParts[4], gParts[4], functions.ComposeApply))))
				}))
			units := a.Have(
				"the identities are units on either side",
				Statement{
					Binders:    "∀V U:prod(set(A), prod(set(A), set(A))). ∀f:(A → A).",
					Hypotheses: []string{"etale_chart_embedding(F, A₀, A₁, V, U, f)"},
					Conclusion: "f ∘ normalize_on(etale_chart_field(F, U), F.zero, λx:A. x) = f ∧ " +
						"normalize_on(etale_chart_field(F, V), F.zero, λx:A. x) ∘ f = f",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[etaleChart]("V")
					U := b.FixAs[etaleChart]("U")
					f := b.FixAs[Fun[A, A]]("f")
					embedding := b.Assume()
					parts := b.Conjuncts(
						b.Unfolded(embedding, EtaleChartEmbeddingDef),
						"f is zero off the function field of U",
						"f is a ring homomorphism from the function field of U to that of V",
						"f fixes the base's charts",
						"f carries the first chart ring of U into V's",
						"f carries the second chart ring of U into V's")
					b.Show(
						"off the function field of U both sides are zero, and on it f lands in the function field of V",
						Simp(Fwd(functions.ComposeApply)),
						By(
							ring_homomorphism.MapIn.Read(parts[1]),
							keepsZero.At(V, U, f),
							embedding,
							functions.NormalizeOnDef))
				}))
			a.Show(
				"the laws of a category built from hom sets, composition of maps being associative",
				Unfold(CurveEtaleCategoryDef),
				By(category.CategoryFromHom, identity, composite, units, functions.ComposeAssoc))
		}),
})}

// InclusionMorphism — Over any field and base, when the chart rings of an object U lie in those of an object V, the inclusion of the function field of U in that of V, zero off it, is the map of a morphism from V to U, and that morphism carries a pair of ideals Q of V to their traces on the chart rings of U.
var InclusionMorphism = inclusionMorphismThm{family.Add(registry.ProofEntry{
	Name: "InclusionMorphism",
	Key:  "prop_af99f2ad56eb05ff",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁:set(A). ∀V U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"V ∈ «site».objects",
			"U ∈ «site».objects",
			"fst(U) ⊆ fst(V)",
			"fst(snd(U)) ⊆ fst(snd(V))",
		},
		Conclusion: "«inclusionArrow»(V, U) ∈ «site».morphisms ∧ " +
			"(∀Q:prod(set(A), set(A)). " +
			"    etale_point_image(«inclusionArrow»(V, U), Q) = (fst(U) ∩ fst(Q), fst(snd(U)) ∩ snd(Q)))",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		t *Expr[A],
		A0, A1 *Expr[Set[A]],
		V, U *Expr[etaleChart],
		objectV, objectU, first, second Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("F")
		fieldU := a.TermAs[Set[A]]("etale_chart_field(F, U)")
		fieldV := a.TermAs[Set[A]]("etale_chart_field(F, V)")
		ringU := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, U))")
		ringV := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, V))")
		identity := a.TermAs[Fun[A, A]]("λx:A. x")
		charts := a.Have(
			"both are chart pairs over the base",
			"etale_chart_pair(F, t, A₀, A₁, V) ∧ etale_chart_pair(F, t, A₀, A₁, U)",
			By(objectV, objectU, EtaleCategoryObjectIff))
		ringsU := EtaleChartPairRings.Read(F).At(t, A0, A1, U)
		ringsV := EtaleChartPairRings.Read(F).At(t, A0, A1, V)
		away := a.Conjuncts(
			a.Have(
				"each overlap ring is its first chart ring with t inverted",
				"snd(snd(U)) = ring_away(field_ring(F), fst(U), t) ∧ "+
					"snd(snd(V)) = ring_away(field_ring(F), fst(V), t)",
				By(charts, ringsU, ringsV)),
			"the overlap ring of U",
			"the overlap ring of V")
		overlap := a.Have(
			"so the overlap ring of U lies in that of V",
			"snd(snd(U)) ⊆ snd(snd(V))",
			away[0].Rw(),
			away[1].Rw(),
			BySets(first, ring_away.RingAwayDef))
		fields := a.Have(
			"and the function field of U, the fractions of its overlap ring, lies in that of V",
			"etale_chart_field(F, U) ⊆ etale_chart_field(F, V)",
			Simp(
				Fwd(EtaleChartFieldDef),
				Fwd(subring_localization.SubringLocalizationDef),
				Fwd(set_basic.SubsetDef)),
			BySets(overlap))
		subfields := a.Have(
			"both function fields are subfields",
			"subfield(F, etale_chart_field(F, U)) ∧ subfield(F, etale_chart_field(F, V))",
			By(charts, ringsU, ringsV, At(ChartFieldSubfield, ambient, U), At(ChartFieldSubfield, ambient, V)))
		hom := a.Have(
			"the inclusion of the function field of U in that of V, zero off it, is a ring homomorphism",
			"ring_homomorphism(restrict_ring(field_ring(F), etale_chart_field(F, U)), "+
				"    restrict_ring(field_ring(F), etale_chart_field(F, V)), "+
				"    normalize_on(etale_chart_field(F, U), F.zero, λx:A. x))",
			BySets(
				subfields,
				fields,
				ring_homomorphism.SubfieldInclusionHom.At(ambient, fieldU),
				field.SubfieldSubring.Read(F).At(fieldV),
				ring_homomorphism.RingHomCorestrict.At(
					ringU, a.TermAs[RingOps[A]]("field_ring(F)"), identity, fieldV),
				ring_homomorphism.RingHomNormalize.At(ringU, ringV, a.TermAs[A]("F.zero"), identity)))
		embedding := a.Have(
			"it fixes the base's charts and carries the chart rings of U into those of V",
			"etale_chart_embedding(F, A₀, A₁, V, U, normalize_on(etale_chart_field(F, U), F.zero, λx:A. x))",
			Simp(Fwd(EtaleChartEmbeddingDef)),
			BySets(
				hom,
				charts,
				ringsU,
				first,
				second,
				functions.NormalizeOnIdempotent,
				functions.NormalizeOnDef))
		a.Show(
			"a morphism, which on the chart rings of U is the identity",
			SplitConj(
				Case(
					"its ends are objects and its map an embedding",
					By(
						objectV,
						objectU,
						embedding,
						EtaleCategoryMorphismIff,
						category.TripleSourceDef,
						category.TripleTargetDef,
						category.TripleMapDef)),
				Case(
					"the chart rings of U lie in its function field, where the map is the identity",
					Derive(func(b *Argument) {
						b.FixAs[etalePoint]("Q")
						b.Show(
							"the preimages of the two ideals are their traces on the chart rings of U",
							Simp(
								Fwd(EtalePointImageDef),
								Fwd(category.TripleTargetDef),
								Fwd(category.TripleMapDef),
								Fwd(pairs.PairEq)),
							BySets(charts, ringsU, functions.NormalizeOnDef))
					}))))
	}),
})}

// BaseTerminal — Over any field, the triple of a base whose overlap ring lies in the field and is biaffine at t is an object of the étale site over it, and its terminal object: the only morphism from an object U to it is the inclusion of its function field in that of U. Its function field is the field its first chart ring generates, and an embedding of it over the base fixes that ring, so it fixes the fractions of the ring and is the inclusion.
var BaseTerminal = baseTerminalThm{family.Add(registry.ProofEntry{
	Name: "BaseTerminal",
	Key:  "prop_10a86af32439ceac",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ A₀₁:set(A).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
		},
		Conclusion: "«base» ∈ «site».objects ∧ " +
			"(∀U:prod(set(A), prod(set(A), set(A))). " +
			"    U ∈ «site».objects ⇒ category_hom(«site», U, «base») = {«inclusionArrow»(U, «base»)})",
		Abbrev: Abbrev{
			// The base as an object: its two chart rings and its overlap ring.
			{Name: "base", Text: "(A₀, A₁, A₀₁)"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		t *Expr[A],
		A0, A1, A01 *Expr[Set[A]],
		inField, biaffine Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("F")
		base := a.TermAs[etaleChart]("«base»")
		baseField := a.TermAs[Set[A]]("etale_chart_field(F, «base»)")
		glue := a.Conjuncts(
			a.Unfolded(biaffine, lattice_pair.BiaffineDef),
			"the overlap ring is a commutative ring",
			"the first chart ring is a subring of it",
			"the second chart ring is a subring of it",
			"t lies in the first chart ring",
			"its inverse lies in the second",
			"t times its inverse is one",
			"the overlap ring is the first chart ring with t inverted",
			"the overlap ring is the second chart ring with the inverse of t inverted")
		charts := a.Have(
			"the chart rings are subrings of the field, being subrings of the overlap ring",
			"subring(field_ring(F), A₀) ∧ subring(field_ring(F), A₁)",
			By(inField, glue[1], glue[2], comm_ring.SubringOfRestrict))
		pair := a.Have(
			"the base is a chart pair over itself, by towers of length zero",
			"etale_chart_pair(F, t, A₀, A₁, «base»)",
			Simp(Fwd(EtaleChartPairDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(
				inField,
				biaffine,
				charts,
				etale_algebra.StandardEtaleTowerCompose.Read(F).At(A0, A0, A0),
				etale_algebra.StandardEtaleTowerCompose.Read(F).At(A1, A1, A1)))
		overlap := a.Have(
			"its overlap ring is a subring of the field, the first chart ring with t inverted",
			"subring(field_ring(F), A₀₁) ∧ A₀₁ = ring_away(field_ring(F), A₀, t)",
			By(a.Simplified(
				GroupPremises(pair, EtaleChartPairRings.Read(F).At(t, A0, A1, base)),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd))))
		nonzero := a.Have(
			"t is not zero, having an inverse",
			"t ≠ F.zero",
			ByArith(F, glue[5]))
		functionField := a.Have(
			"the function field of the base is the field its first chart ring generates",
			"etale_chart_field(F, «base») = field_adjoin(F, A₀, ∅)",
			Simp(Fwd(EtaleChartFieldDef), Fwd(pairs.Snd)),
			By(
				glue[3],
				nonzero,
				charts,
				overlap,
				subring_localization.SubringLocalizationAtZero.Read(F).At(A01),
				ring_away.RingAwayFractionField.Read(F).At(A0, t)))
		fractions := a.Have(
			"so it is a subfield, the fractions of the first chart ring",
			"subfield(F, etale_chart_field(F, «base»)) ∧ "+
				"fraction_field_carrier(restrict_ring(field_ring(F), etale_chart_field(F, «base»)), A₀)",
			functionField.Rw(),
			By(charts, integral_element.SubringFractionField.Read(F).At(A0)))
		baseObject := a.Have(
			"so the base is an object",
			"«base» ∈ «site».objects",
			By(pair, EtaleCategoryObjectIff))
		a.Show(
			"the base is an object, and the inclusion is the only morphism into it",
			SplitConj(
				Case(
					"the base is an object",
					By(baseObject)),
				Case(
					"from every object the inclusion is the only morphism to the base",
					Derive(func(b *Argument) {
						U := b.FixAs[etaleChart]("U")
						object := b.Assume()
						ringsU := EtaleChartPairRings.Read(F).At(t, A0, A1, U)
						pairU := b.Have(
							"U is a chart pair over the base",
							"etale_chart_pair(F, t, A₀, A₁, U)",
							By(object, EtaleCategoryObjectIff))
						inCharts := b.Have(
							"the chart rings of U hold the base's",
							"fst(«base») ⊆ fst(U) ∧ fst(snd(«base»)) ⊆ fst(snd(U))",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(pairU, ringsU))
						arrow := b.TermAs[etaleArrow]("«inclusionArrow»(U, «base»)")
						inclusion := b.Have(
							"so the inclusion of the base's function field is a morphism from U to the base",
							"«inclusionArrow»(U, «base») ∈ «site».morphisms ∧ "+
								"«site».source(«inclusionArrow»(U, «base»)) = U ∧ "+
								"«site».target(«inclusionArrow»(U, «base»)) = «base»",
							By(
								F,
								object,
								baseObject,
								inCharts,
								At(InclusionMorphism, ambient, t, A0, A1, U, base),
								EtaleCategoryOperations.At(ambient, t, A0, A1, arrow, arrow, U),
								category.TripleSourceDef,
								category.TripleTargetDef))
						unique := b.Have(
							"a morphism from U to the base is the inclusion",
							Statement{
								Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
								Hypotheses: []string{
									"f ∈ «site».morphisms",
									"«site».source(f) = U",
									"«site».target(f) = «base»",
								},
								Conclusion: "f = «inclusionArrow»(U, «base»)",
							},
							Derive(func(c *Argument) {
								c.FixAs[etaleArrow]("f")
								ends := c.Conjuncts(
									c.Have(
										"its ends are U and the base, and its map embeds the base's function field in U's",
										"f.source = U ∧ f.target = «base» ∧ etale_chart_embedding(F, A₀, A₁, U, «base», f.map)",
										By(c.Assume(), EtaleCategoryMorphismIff, EtaleCategoryOperations)),
									"its source is U",
									"its target is the base",
									"its map is an embedding")
								parts := c.Conjuncts(
									c.Unfolded(ends[2], EtaleChartEmbeddingDef),
									"the map is zero off the base's function field",
									"it is a ring homomorphism into the function field of U",
									"it fixes the base's charts",
									"it carries the first chart ring of the base into U's",
									"it carries the second chart ring of the base into U's")
								fMap := c.TermAs[Fun[A, A]]("f.map")
								into := c.Have(
									"the map is a ring homomorphism of the base's function field into the field",
									"ring_homomorphism(restrict_ring(field_ring(F), etale_chart_field(F, «base»)), "+
										"    field_ring(F), "+
										"    f.map)",
									By(
										pairU,
										ringsU,
										parts[1],
										field.RingOn.Read(F),
										ring_homomorphism.RingHomExtendTarget.At(
											c.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, «base»))"),
											c.TermAs[RingOps[A]]("field_ring(F)"),
											fMap,
											c.TermAs[Set[A]]("etale_chart_field(F, U)"))))
								fixes := c.Have(
									"it fixes the first chart ring, so it fixes the fractions of that ring",
									"∀x:A. x ∈ etale_chart_field(F, «base») ⇒ f.map(x) = x",
									BySets(F, parts[2], fractions, into, field.SubfieldSubset, ring_homomorphism.FixesFractionField))
								c.Show(
									"so its map is the inclusion, and a triple is its source, target and map",
									By(
										fixes,
										parts[0],
										ends[0],
										ends[1],
										functions.NormalizedEqIff.At(
											baseField,
											c.TermAs[A]("F.zero"),
											fMap,
											c.TermAs[Fun[A, A]]("normalize_on(etale_chart_field(F, «base»), F.zero, λx:A. x)")),
										functions.NormalizeOnIdempotent,
										functions.NormalizeOnDef,
										category.MorphismTripleData.Ext,
										category.TripleSourceDef,
										category.TripleTargetDef,
										category.TripleMapDef))
							}))
						b.Show(
							"the hom set holds the inclusion and nothing else",
							BySets(unique, inclusion, category.CategoryHomDef))
					}))))
	}),
})}
