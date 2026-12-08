// composite_chart.go — the composite of finitely many objects of the étale
// site of the geometric curve under embeddings of their function fields:
// the rings their images generate, chart by chart, form an object that
// maps to each of them.

package curve_etale_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// GenericLiftAutomorphism — A lift of the generic point to an object of the étale site agrees, on the function field of the object, with an automorphism of the ambient field over the geometric function field: the lift fixes the fractions of the base's first chart, extends to an embedding of a finite Galois extension that holds the function field, which is an automorphism of it, and that extends to the separable closure.
var GenericLiftAutomorphism = genericLiftAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "GenericLiftAutomorphism",
	Key:  "prop_fc5d7c168dfaba2c",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀ι:(A → A).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"ι ∈ «placeLifts»(«separableField».carrier, U)",
		},
		Conclusion: "∃q:permutation(A). " +
			"    q ∈ field_automorphisms(X.ambient, «geometricField», «closure») ∧ " +
			"    (∀x:A. x ∈ «fieldOfU» ⇒ permutation_map(q, x) = ι(x))",
	}, func(
		a *Argument,
		x Fact,
		U *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]],
		ι *Arrow[A, A],
		object, lift Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		closed := curveX.Closed
		base := curveX.Subfield
		curve := curveX.Smooth
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		ringM := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
		G := a.TermAs[Set[A]]("«geometricField»")
		closure := a.TermAs[Set[A]]("«closure»")
		E := a.TermAs[Set[A]]("«fieldOfU»")
		line := a.Have(
			"the geometric function field is a subfield of M, the function field of a curve over its line",
			"subfield(X.ambient, «geometricField») ∧ "+
				"curve_over_line(«geometricFunctionField», "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    X.coordinate, "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    «geometricOverlap»)",
			By(M, base, curve, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)))
		fractions := a.Conjuncts(
			a.Have(
				"the base's first chart lies in the geometric function field, which is its field of fractions",
				"«geometricChart0» ⊆ «geometricField» ∧ fraction_field_carrier(«geometricRing», «geometricChart0»)",
				By(
					M,
					line,
					algebraic_curve.CurveOverLineFirstChart.Read(M).At(
						G,
						a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
						a.TermAs[Set[A]]("«geometricChart0»"),
						a.TermAs[Set[A]]("«geometricChart1»"),
						a.TermAs[Set[A]]("«geometricOverlap»"),
						t))),
			"the first chart lies in the geometric function field",
			"every member of the geometric function field is a fraction of the first chart")
		separable := a.Have(
			"the separable closure is a subfield of M that holds the geometric function field",
			"subfield(X.ambient, «closure») ∧ «geometricField» ⊆ «closure»",
			By(M, closed, line, separable_closure.SeparableClosureUnion.Read(M).At(G)))
		chart := a.Have(
			"the function field of U is a subfield of M, finite over the geometric function field",
			"subfield(X.ambient, «fieldOfU») ∧ "+
				"«geometricField» ⊆ «fieldOfU» ∧ "+
				"finite_extension(X.ambient, «geometricField», «fieldOfU»)",
			By(M, object, curve_etale_objects.EtaleChartIsCurve.Read(x).At(U)))
		lifted := a.Conjuncts(
			a.Unfolded(lift, curve_etale_objects.EtalePlaceLiftsDef),
			"ι is zero off the function field",
			"ι is a ring homomorphism from the function field to the ambient field",
			"ι fixes the base's two charts",
			"ι maps a chart ring of U into the ambient field")
		inClosure := a.Have(
			"the function field of U lies in the separable closure",
			"«fieldOfU» ⊆ «closure»",
			Simp(Fwd(curve_etale_objects.EtaleChartFieldDef), Fwd(subring_localization.SubringLocalizationDef)),
			BySets())
		intoM := a.Have(
			"read in M, ι is a ring homomorphism from the function field to M",
			"ring_homomorphism(restrict_ring(field_ring(X.ambient), «fieldOfU»), field_ring(X.ambient), ι)",
			By(
				M,
				lifted[1],
				separable,
				field.RestrictFieldRecords.At(ambient, closure, E),
				field.RestrictFieldRing.At(ambient, closure),
				field.RingOn.Read(M),
				field.SubfieldSubset.At(ambient, closure),
				ring_homomorphism.RingHomExtendTarget.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), «fieldOfU»)"), ringM, ι, closure)))
		fixes := a.Have(
			"ι fixes the geometric function field: it fixes numerator "+
				"and denominator of a fraction of the first chart",
			"∀c:A. c ∈ «geometricField» ⇒ ι(c) = c",
			Derive(func(b *Argument) {
				c := b.FixAs[A]("c")
				member := b.Assume()
				_, den, fraction := b.Obtain2As[A, A](
					"write c as a fraction of the first chart",
					"∃a b:A. a ∈ «geometricChart0» ∧ b ∈ «geometricChart0» ∧ b ≠ X.ambient.zero ∧ c * b = a",
					By(member, b.Unfolded(fractions[1], field.FractionFieldCarrierDef)))
				values := b.Have(
					"ι fixes numerator and denominator, and c and the denominator lie in the function field of U",
					"ι(a) = a ∧ ι(b) = b ∧ c ∈ «fieldOfU» ∧ b ∈ «fieldOfU»",
					BySets(lifted[2], fraction, member, fractions[0], chart))
				product := b.Have(
					"ι keeps the product of c and the denominator, with its value at c in M",
					"ι(c * b) = ι(c) * ι(b) ∧ ι(c) ∈ X.ambient.carrier",
					By(
						values,
						ring_homomorphism.MapMul.Read(intoM).AsFact().At(c, den),
						ring_homomorphism.MapIn.Read(intoM).AsFact().At(c)))
				inM := b.Have(
					"c and the denominator lie in M",
					"c ∈ X.ambient.carrier ∧ b ∈ X.ambient.carrier",
					BySets(values, chart, field.SubfieldSubset.At(ambient, E)))
				b.Show(
					"cancel the nonzero denominator",
					ByArith(M, inM, product, values, fraction))
			}))
		S, generators := a.ObtainAs[Set[A]](
			"take finitely many generators S of the function field of U over the geometric function field",
			"∃S:set(A). finite(S) ∧ S ⊆ «fieldOfU» ∧ field_adjoin(X.ambient, «geometricField», S) = «fieldOfU»",
			By(M, line, chart, algebraic_element.FiniteExtensionFinitelyGenerated.Read(M).At(G, E)))
		finitelyMany := a.Have(
			"they are finitely many members of the separable closure",
			"finite(S) ∧ S ⊆ «closure»",
			BySets(generators, inClosure))
		W, galois := a.ObtainAs[Set[A]](
			"so they lie in a finite Galois extension W of the geometric function field",
			"∃W:set(A). "+
				"    subfield(X.ambient, W) ∧ "+
				"    «geometricField» ⊆ W ∧ "+
				"    S ⊆ W ∧ "+
				"    galois_over(X.ambient, «geometricField», W) ∧ "+
				"    W ⊆ «closure»",
			By(M, closed, line, finitelyMany, separable_closure.SeparableFiniteGalois.Read(M).At(G, S)))
		inside := a.Have(
			"W holds the field the generators generate, the function field of U",
			"«fieldOfU» ⊆ W",
			By(M, generators, galois, algebraic_element.AdjoinLeast.Read(M).At(G, S, W)))
		finite := a.Have(
			"W is finite over the function field of U",
			"finite_extension(X.ambient, «fieldOfU», W)",
			By(
				M,
				line,
				chart,
				galois,
				inside,
				galois_correspondence.GaloisOverDef.At(ambient, G, W),
				field_extension.TowerFinite.Read(M).At(G, E, W)))
		y, extended := a.ObtainAs[Fun[A, A]](
			"extend ι to an embedding y of W in the algebraically closed M",
			"∃y:(A → A). "+
				"    ring_homomorphism(restrict_ring(field_ring(X.ambient), W), field_ring(X.ambient), y) ∧ "+
				"    (∀x:A. x ∈ «fieldOfU» ⇒ y(x) = ι(x))",
			By(
				M,
				closed,
				chart,
				galois,
				inside,
				finite,
				intoM,
				algebraic_closure.FiniteExtensionEmbedding.At(ambient, ambient, E, W, ι)))
		normal := a.Have(
			"W is normal and separable over the geometric function field",
			"normal_over(X.ambient, «geometricField», W) ∧ "+
				"(∀a:A. a ∈ W ⇒ separable_over(X.ambient, «geometricField», a))",
			By(galois, galois_correspondence.GaloisOverDef.At(ambient, G, W)))
		inclusion := a.Have(
			"the inclusion of W in M is an embedding too",
			"ring_homomorphism(restrict_ring(field_ring(X.ambient), W), field_ring(X.ambient), λa:A. a)",
			By(M, galois, ring_homomorphism.SubfieldInclusionHom.Read(M).At(W)))
		overBase := a.Have(
			"y fixes the geometric function field, as ι does",
			"∀c:A. c ∈ «geometricField» ⇒ y(c) = c",
			BySets(chart, extended, fixes))
		_, automorphism := a.ObtainAs[Permutation[A]](
			"two embeddings of a normal extension differ by an automorphism g of W, so y is one on W",
			"∃g:permutation(A). "+
				"    g ∈ field_automorphisms(X.ambient, «geometricField», W) ∧ "+
				"    (∀x:A. x ∈ W ⇒ permutation_map(g, x) = y(x))",
			By(
				M,
				line,
				galois,
				normal,
				inclusion,
				extended,
				overBase,
				galois_correspondence.NormalEmbeddingsDifferByAutomorphism.Read(M).At(
					G, W, a.TermAs[Fun[A, A]]("λa:A. a"), y),
				field_automorphism.GaloisGroupCarrier.At(ambient, G, W)))
		plain := a.Have(
			"g is an automorphism of W over the empty set",
			"g ∈ field_automorphisms(X.ambient, ∅, W)",
			BySets(
				M,
				automorphism,
				field_automorphism.AutomorphismsAntitone.Read(M).At(a.TermAs[Set[A]]("∅"), G, W)))
		q, extension := a.ObtainAs[Permutation[A]](
			"extend g to an automorphism q of the separable closure",
			"∃q:permutation(A). "+
				"    q ∈ field_automorphisms(X.ambient, ∅, «closure») ∧ "+
				"    (∀x:A. x ∈ W ⇒ permutation_map(q, x) = permutation_map(g, x))",
			By(M, closed, line, galois, plain, separable_closure.SeparableClosureUnion.Read(M).At(G)))
		agrees := a.Have(
			"on the function field of U, q is g, which is y, which is ι",
			"∀x:A. x ∈ «fieldOfU» ⇒ permutation_map(q, x) = ι(x)",
			BySets(inside, extension, automorphism, extended))
		fixed := a.Have(
			"q fixes the geometric function field, where it is ι",
			"∀c:A. c ∈ «geometricField» ⇒ permutation_map(q, c) = c",
			BySets(agrees, fixes, chart))
		over := a.Have(
			"q is an automorphism of the separable closure over the geometric function field",
			"q ∈ field_automorphisms(X.ambient, «geometricField», «closure»)",
			Derive(func(b *Argument) {
				parts := b.Conjuncts(
					extension,
					"q is an automorphism of the separable closure",
					"q agrees with g on W")
				opened := b.Unfolded(parts[0], field_automorphism.FieldAutomorphismsDef)
				b.Show(
					"an automorphism that fixes the geometric function field",
					Simp(Fwd(field_automorphism.FieldAutomorphismsDef)),
					BySets(opened, fixed))
			}))
		a.Take(q)
		a.Show(
			"q is the automorphism",
			By(over, agrees))
	}),
})}

// GenericLiftMorphism — A lift of the generic point to an object V that maps the two chart rings of V into those of an object W is the map of functions of a morphism from W to V: the overlap ring of V is its first chart ring with t inverted and the lift fixes t, so it maps the overlap ring of V into that of W; it carries a fraction of the overlap ring of V to the fraction of the images, the denominator staying nonzero under an embedding of fields, so it maps the function field of V into that of W.
var GenericLiftMorphism = genericLiftMorphismThm{family.Add(registry.ProofEntry{
	Name: "GenericLiftMorphism",
	Key:  "prop_fd9fe8c5efb75783",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀W V:prod(set(A), prod(set(A), set(A))). ∀ι:(A → A).",
		Hypotheses: []string{
			"W ∈ «etaleSite».objects",
			"V ∈ «etaleSite».objects",
			"ι ∈ «placeLifts»(«separableField».carrier, V)",
			"image(ι, fst(V)) ⊆ fst(W)",
			"image(ι, fst(snd(V))) ⊆ fst(snd(W))",
		},
		Conclusion: "mk_morphism(W, V, ι) ∈ «etaleSite».morphisms",
		Abbrev: Abbrev{
			{Name: "fieldOfV", Text: "etale_chart_field(«separableField», V)"},
			{Name: "fieldOfW", Text: "etale_chart_field(«separableField», W)"},
		},
	}, func(
		a *Argument,
		curveFact Fact,
		W, V *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]],
		ι *Arrow[A, A],
		target, source, lift, first, second Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		closed := curveX.Closed
		base := curveX.Subfield
		curve := curveX.Smooth
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		ringM := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
		site := a.TermAs[FieldOps[A]]("«separableField»")
		ringSite := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		G := a.TermAs[Set[A]]("«geometricField»")
		closure := a.TermAs[Set[A]]("«closure»")
		EV := a.TermAs[Set[A]]("«fieldOfV»")
		EW := a.TermAs[Set[A]]("«fieldOfW»")
		ringV := a.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), «fieldOfV»)")
		pairs := a.Have(
			"both triples are chart pairs over the base",
			"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», V) ∧ "+
				"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», W)",
			Derive(func(b *Argument) {
				atV := b.Simplified(
					source,
					Fwd(curve_etale_objects.CurveEtaleCategoryDef),
					Fwd(category.CategoryFromHomDef))
				atW := b.Simplified(
					target,
					Fwd(curve_etale_objects.CurveEtaleCategoryDef),
					Fwd(category.CategoryFromHomDef))
				b.Show(
					"the objects of the category are the chart pairs",
					BySets(atV, atW))
			}))
		geometric := a.Have(
			"the geometric function field is a subfield of M",
			"subfield(X.ambient, «geometricField»)",
			By(M, base, curve, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)))
		separable := a.Have(
			"the separable closure is a subfield of M that holds the geometric function field",
			"subfield(X.ambient, «closure») ∧ «geometricField» ⊆ «closure»",
			By(M, closed, geometric, separable_closure.SeparableClosureUnion.Read(M).At(G)))
		siteField := a.Have(
			"the ambient field of the site is a field",
			"field_on(«separableField»)",
			By(M, separable, field.SubfieldFieldOn.Read(M).At(closure)))
		rings := a.Have(
			"the overlap ring of V lies in its function field, "+
				"and both function fields lie in the ambient field",
			"snd(snd(V)) ⊆ «fieldOfV» ∧ «fieldOfV» ⊆ «closure» ∧ «fieldOfW» ⊆ «closure»",
			By(
				siteField,
				pairs,
				curve_etale_objects.EtaleChartPairRings.At(site, t, chart0, chart1, V),
				curve_etale_objects.EtaleChartPairRings.At(site, t, chart0, chart1, W)))
		chartV := a.Have(
			"the function field of V is a subfield of M",
			"subfield(X.ambient, «fieldOfV») ∧ «geometricField» ⊆ «fieldOfV»",
			By(M, source, curve_etale_objects.EtaleChartIsCurve.Read(curveFact).At(V)))
		chartW := a.Have(
			"the function field of W is a subfield of M",
			"subfield(X.ambient, «fieldOfW»)",
			By(M, target, curve_etale_objects.EtaleChartIsCurve.Read(curveFact).At(W)))
		lifted := a.Conjuncts(
			a.Unfolded(lift, curve_etale_objects.EtalePlaceLiftsDef),
			"ι is zero off the function field of V",
			"ι is a ring homomorphism from the function field of V to the ambient field",
			"ι fixes the base's two charts",
			"ι maps a chart ring of V into the ambient field")
		away := a.Have(
			"each overlap ring is the first chart ring with t inverted, and t lies in the base's first chart",
			"snd(snd(V)) = ring_away(field_ring(«separableField»), fst(V), X.coordinate) ∧ "+
				"snd(snd(W)) = ring_away(field_ring(«separableField»), fst(W), X.coordinate) ∧ "+
				"X.coordinate ∈ «geometricChart0»",
			By(
				M,
				base,
				curve,
				source,
				target,
				curve_etale_objects.PlaceChartRings.Read(curveFact).At(V),
				curve_etale_objects.PlaceChartRings.Read(curveFact).At(W),
				geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
				algebraic_curve.CurveOverLineFirstChart.Read(M).At(
					a.TermAs[Set[A]]("«geometricField»"),
					a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
					chart0,
					chart1,
					a.TermAs[Set[A]]("«geometricOverlap»"),
					t)))
		overlap := a.Have(
			"ι carries the overlap ring of V into that of W",
			"image(ι, snd(snd(V))) ⊆ snd(snd(W))",
			BySets(a.Have(
				"a power of t carries each member of the overlap "+
					"ring of V into its first chart ring, and ι fixes t",
				"∀x:A. x ∈ snd(snd(V)) ⇒ ι(x) ∈ snd(snd(W))",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					member := b.Assume()
					n, power := b.ObtainAs[Nat](
						"a power of t carries x into the first chart ring of V",
						"∃n:num. monoid_pow(X.ambient.mul, X.ambient.one, X.coordinate, n) * x ∈ fst(V)",
						By(member, away, ring_away.RingAwayMember.At(ringSite, a.TermAs[Set[A]]("fst(V)"), t, x)))
					inField := b.Have(
						"t and x lie in the function field of V, a subfield of the ambient field",
						"field_on(«separableField») ∧ "+
							"subfield(«separableField», «fieldOfV») ∧ "+
							"X.coordinate ∈ «fieldOfV» ∧ "+
							"x ∈ «fieldOfV»",
						BySets(source, member, curve_etale_objects.PlaceChartRings.Read(curveFact).At(V)))
					tn := b.TermAs[A]("monoid_pow(X.ambient.mul, X.ambient.one, X.coordinate, n)")
					product := b.Have(
						"ι carries tⁿ·x to tⁿ·ι(x), and ι(x) lies in the ambient field",
						"ι(monoid_pow(X.ambient.mul, X.ambient.one, X.coordinate, n) * x) = "+
							"monoid_pow(X.ambient.mul, X.ambient.one, X.coordinate, n) * ι(x) ∧ "+
							"ι(x) ∈ «separableField».carrier",
						BySets(
							inField,
							away,
							lifted[2],
							field.SubfieldPowerIn.At(site, EV, t, n),
							ring_homomorphism.MapMul.Read(lifted[1]).AsFact().At(tn, x),
							ring_homomorphism.RingMapPower.Read(lifted[1]).AsFact().At(n, t),
							ring_homomorphism.MapIn.Read(lifted[1]).AsFact().At(x)))
					b.Show(
						"so the same power of t carries ι(x) into the first chart ring of W",
						BySets(
							power,
							first,
							product,
							away,
							ring_away.RingAwayMember.At(ringSite, b.TermAs[Set[A]]("fst(W)"), t, b.TermAs[A]("ι(x)"))))
				}))))
		intoM := a.Have(
			"read in M, ι is a ring homomorphism from the function field of V to M",
			"ring_homomorphism(restrict_ring(field_ring(X.ambient), «fieldOfV»), field_ring(X.ambient), ι)",
			By(
				M,
				lifted[1],
				separable,
				field.RestrictFieldRecords.At(ambient, closure, EV),
				field.RestrictFieldRing.At(ambient, closure),
				field.RingOn.Read(M),
				field.SubfieldSubset.At(ambient, closure),
				ring_homomorphism.RingHomExtendTarget.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), «fieldOfV»)"), ringM, ι, closure)))
		injective := a.Have(
			"a homomorphism of fields is injective",
			"injective_on(«fieldOfV», ι)",
			By(M, chartV, intoM, ring_homomorphism.SubfieldHomomorphismEmbedding.At(ambient, ambient, EV, ι)))
		targetRing := a.Have(
			"the function field of W is a subring of the ambient field",
			"subring(field_ring(«separableField»), «fieldOfW»)",
			By(
				M,
				chartW,
				rings,
				field.SubfieldSubring.Read(M).At(EW),
				comm_ring.SubringRestrict.At(ringM, EW, closure),
				field.RestrictFieldRing.At(ambient, closure)))
		values := a.Have(
			"ι maps the function field of V into the function field of W",
			"∀x:A. x ∈ «fieldOfV» ⇒ ι(x) ∈ «fieldOfW»",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				member := b.Assume()
				opened := b.Conjuncts(
					b.Unfolded(
						b.Unfolded(member, curve_etale_objects.EtaleChartFieldDef),
						subring_localization.SubringLocalizationDef),
					"x lies in the ambient field",
					"x is a fraction of the overlap ring of V")
				_, den, fraction := b.Unpack2As[A, A](opened[1], "a", "b")
				parts := b.Have(
					"numerator and denominator lie in the function field of V, with images in the overlap ring of W",
					"a ∈ «fieldOfV» ∧ b ∈ «fieldOfV» ∧ b ≠ X.ambient.zero ∧ ι(a) ∈ snd(snd(W)) ∧ ι(b) ∈ snd(snd(W))",
					BySets(fraction, rings, overlap))
				product := b.Have(
					"ι keeps the product of x and the denominator, with its value at x in the ambient field",
					"ι(x * b) = ι(x) * ι(b) ∧ ι(x) ∈ «closure»",
					By(
						member,
						parts,
						ring_homomorphism.MapMul.Read(lifted[1]).AsFact().At(x, den),
						ring_homomorphism.MapIn.Read(lifted[1]).AsFact().At(x)))
				nonzero := b.Have(
					"the image of the denominator is not zero",
					"ι(b) ≠ X.ambient.zero",
					By(injective, parts, ring_homomorphism.ZeroIffImageZero.Read(intoM).AsFact().At(den)))
				quotient := b.Have(
					"ι(x) is the fraction of the images of numerator and denominator",
					"∃c d:A. c ∈ snd(snd(W)) ∧ d ∈ snd(snd(W)) ∧ d ≠ X.ambient.zero ∧ ι(x) * d = c",
					Derive(func(c *Argument) {
						c.Take(c.TermAs[A]("ι(a)"))
						c.Take(c.TermAs[A]("ι(b)"))
						c.Show(
							"the image of x times b is the image of a",
							By(fraction, parts, nonzero, product))
					}))
				b.Show(
					"a fraction of the overlap ring of W in the ambient field",
					Simp(Fwd(curve_etale_objects.EtaleChartFieldDef), Fwd(subring_localization.SubringLocalizationDef)),
					BySets(quotient, product))
			}))
		corestricted := a.Have(
			"so ι is a ring homomorphism from the function field of V to that of W",
			"ring_homomorphism(restrict_ring(field_ring(«separableField»), «fieldOfV»), "+
				"    restrict_ring(field_ring(«separableField»), «fieldOfW»), "+
				"    ι)",
			By(lifted[1], targetRing, values, ring_homomorphism.RingHomCorestrict.At(ringV, ringSite, ι, EW)))
		embedding := a.Have(
			"ι is the map of functions of a morphism from W to V",
			"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», W, V, ι)",
			Simp(Fwd(curve_etale_objects.EtaleChartEmbeddingDef)),
			By(lifted[0], corestricted, lifted[2], first, second))
		a.Show(
			"a morphism of the category is a pair of objects with such a map",
			Simp(Fwd(curve_etale_objects.CurveEtaleCategoryDef), Fwd(category.CategoryFromHomDef)),
			BySets(pairs, embedding))
	}),
})}

// CompositeChart — The rings that the images of finitely many objects under embeddings of their function fields generate, chart by chart, form an object, to which each embedding is a morphism: each embedding agrees on its function field with an automorphism of the ambient field, along which the chart rings generated are towers over the base's charts and the overlap ring generated is each of them with t, or its inverse, inverted.
var CompositeChart = compositeChartThm{family.Add(registry.ProofEntry{
	Name: "CompositeChart",
	Key:  "prop_73914cbc5d35d396",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀p:num. " +
			"∀V:(num → prod(set(A), prod(set(A), set(A)))). " +
			"∀τ:(num → A → A).",
		Hypotheses: []string{
			"∀j:num. j ≤ p ⇒ V(j) ∈ «etaleSite».objects ∧ τ(j) ∈ «placeLifts»(«separableField».carrier, V(j))",
		},
		Conclusion: "«composite» ∈ «etaleSite».objects ∧ " +
			"(∀j:num. j ≤ p ⇒ mk_morphism(«composite», V(j), τ(j)) ∈ «etaleSite».morphisms)",
		Abbrev: Abbrev{
			// The triple of the rings that the base's rings and the images of the rings of V(0), …, V(p) generate.
			{Name: "composite", Text: "(generated_subring(field_ring(«separableField»), " +
				"        «geometricChart0», " +
				"        ⋃{image(τ(j), fst(V(j))):set(A) | j:num | j ≤ p}), " +
				"    generated_subring(field_ring(«separableField»), " +
				"        «geometricChart1», " +
				"        ⋃{image(τ(j), fst(snd(V(j)))):set(A) | j:num | j ≤ p}), " +
				"    generated_subring(field_ring(«separableField»), " +
				"        «geometricOverlap», " +
				"        ⋃{image(τ(j), snd(snd(V(j)))):set(A) | j:num | j ≤ p}))"},
		},
	}, func(
		a *Argument,
		x Fact,
		p *Expr[Nat],
		V *Arrow[Nat, Prod[Set[A], Prod[Set[A], Set[A]]]],
		τ *Arrow2[Nat, A, A],
		members Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		closed := curveX.Closed
		base := curveX.Subfield
		curve := curveX.Smooth
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		ringM := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
		site := a.TermAs[FieldOps[A]]("«separableField»")
		ringSite := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		G := a.TermAs[Set[A]]("«geometricField»")
		closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		overlap := a.TermAs[Set[A]]("«geometricOverlap»")
		inverse := a.TermAs[A]("X.ambient.inv(X.coordinate)")
		firsts := a.TermAs[Fun[Nat, Set[A]]]("λj:num. fst(V(j))")
		seconds := a.TermAs[Fun[Nat, Set[A]]]("λj:num. fst(snd(V(j)))")
		overlaps := a.TermAs[Fun[Nat, Set[A]]]("λj:num. snd(snd(V(j)))")

		// The images of the rings of the objects, chart by chart, and the rings they generate.
		U0, firstImages := a.LetAs[Set[A]]("U₀", "⋃{image(τ(j), fst(V(j))):set(A) | j:num | j ≤ p}")
		U1, secondImages := a.LetAs[Set[A]]("U₁", "⋃{image(τ(j), fst(snd(V(j)))):set(A) | j:num | j ≤ p}")
		U2, overlapImages := a.LetAs[Set[A]]("U₂", "⋃{image(τ(j), snd(snd(V(j)))):set(A) | j:num | j ≤ p}")
		W0, firstRing := a.LetAs[Set[A]](
			"W₀", "generated_subring(field_ring(«separableField»), «geometricChart0», U₀)")
		W1, secondRing := a.LetAs[Set[A]](
			"W₁", "generated_subring(field_ring(«separableField»), «geometricChart1», U₁)")
		W2, overlapRing := a.LetAs[Set[A]](
			"W₂", "generated_subring(field_ring(«separableField»), «geometricOverlap», U₂)")
		ringW2 := a.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), W₂)")
		composite := a.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("(W₀, W₁, W₂)")

		// The base: the geometric curve over its line, read on each chart, inside the ambient field.
		line := a.Have(
			"the geometric function field is a subfield of M, the "+
				"function field of a curve over its line, biaffine at t",
			"subfield(X.ambient, «geometricField») ∧ "+
				"field_on(«geometricFunctionField») ∧ "+
				"curve_over_line(«geometricFunctionField», "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    X.coordinate, "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    «geometricOverlap») ∧ "+
				"biaffine(restrict_ring(«geometricRing», «geometricOverlap»), "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    X.coordinate, "+
				"    X.ambient.inv(X.coordinate))",
			By(M, base, curve, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)))
		first := a.Have(
			"the base's first chart: a subring in the overlap ring that holds "+
				"t, some power of which carries a member of the overlap ring into it",
			"subring(field_ring(X.ambient), «geometricChart0») ∧ "+
				"subring(field_ring(X.ambient), «geometricOverlap») ∧ "+
				"«geometricChart0» ⊆ «geometricField» ∧ "+
				"«geometricOverlap» ⊆ «geometricField» ∧ "+
				"«geometricChart0» ⊆ «geometricOverlap» ∧ "+
				"X.coordinate ∈ «geometricChart0» ∧ "+
				"(∀x:A. "+
				"    x ∈ «geometricOverlap» ⇒ "+
				"    ∃n:num. monoid_pow(X.ambient.mul, X.ambient.one, X.coordinate, n) * x ∈ «geometricChart0»)",
			By(
				M,
				line,
				algebraic_curve.CurveOverLineFirstChart.Read(M).At(G, constants, chart0, chart1, overlap, t)))
		swapped := a.Have(
			"with the charts exchanged the curve lies over the line of the inverse of t",
			"curve_over_line(«geometricFunctionField», "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    X.ambient.inv(X.coordinate), "+
				"    «geometricChart1», "+
				"    «geometricChart0», "+
				"    «geometricOverlap»)",
			By(
				line,
				algebraic_curve.CurveSwap.At(
					a.TermAs[FieldOps[A]]("«geometricFunctionField»"), constants, chart0, chart1, overlap, t)))
		second := a.Have(
			"the base's second chart: a subring in the overlap ring "+
				"that holds the inverse of t, with the same property",
			"subring(field_ring(X.ambient), «geometricChart1») ∧ "+
				"«geometricChart1» ⊆ «geometricField» ∧ "+
				"«geometricChart1» ⊆ «geometricOverlap» ∧ "+
				"X.ambient.inv(X.coordinate) ∈ «geometricChart1» ∧ "+
				"(∀x:A. "+
				"    x ∈ «geometricOverlap» ⇒ "+
				"    ∃n:num. "+
				"        monoid_pow(X.ambient.mul, X.ambient.one, X.ambient.inv(X.coordinate), n) * x ∈ "+
				"        «geometricChart1»)",
			By(
				M,
				line,
				swapped,
				algebraic_curve.CurveOverLineFirstChart.Read(M).At(G, constants, chart1, chart0, overlap, inverse)))
		separable := a.Have(
			"the separable closure is a subfield of M that holds the geometric function field",
			"subfield(X.ambient, separable_closure(X.ambient, «geometricField»)) ∧ "+
				"«geometricField» ⊆ separable_closure(X.ambient, «geometricField»)",
			By(M, closed, line, separable_closure.SeparableClosureUnion.Read(M).At(G)))
		siteField := a.Have(
			"the ambient field of the site is a field",
			"field_on(«separableField»)",
			By(M, separable, field.SubfieldFieldOn.Read(M).At(closure)))
		inClosure := a.Have(
			"the base's three rings lie in the ambient field",
			"«geometricChart0» ⊆ separable_closure(X.ambient, «geometricField») ∧ "+
				"«geometricChart1» ⊆ separable_closure(X.ambient, «geometricField») ∧ "+
				"«geometricOverlap» ⊆ separable_closure(X.ambient, «geometricField»)",
			BySets(first, second, separable))
		subrings := a.Have(
			"and are subrings of it",
			"subring(field_ring(«separableField»), «geometricChart0») ∧ "+
				"subring(field_ring(«separableField»), «geometricChart1») ∧ "+
				"subring(field_ring(«separableField»), «geometricOverlap»)",
			By(
				first,
				second,
				inClosure,
				comm_ring.SubringRestrict.At(ringM, chart0, closure),
				comm_ring.SubringRestrict.At(ringM, chart1, closure),
				comm_ring.SubringRestrict.At(ringM, overlap, closure),
				field.RestrictFieldRing.At(ambient, closure)))
		baseAway0 := a.Have(
			"the base's overlap ring lies in its first chart with t inverted",
			"«geometricOverlap» ⊆ ring_away(field_ring(«separableField»), «geometricChart0», X.coordinate)",
			BySets(first, inClosure, ring_away.RingAwayDef.At(ringSite, chart0, t)))
		baseAway1 := a.Have(
			"and in its second chart with the inverse of t inverted",
			"«geometricOverlap» ⊆ "+
				"ring_away(field_ring(«separableField»), «geometricChart1», X.ambient.inv(X.coordinate))",
			BySets(second, inClosure, ring_away.RingAwayDef.At(ringSite, chart1, inverse)))
		unit := a.Have(
			"t times its inverse is one",
			"X.coordinate * X.ambient.inv(X.coordinate) = X.ambient.one",
			By(
				line,
				lattice_pair.BiaffineDef.At(
					a.TermAs[RingOps[A]]("restrict_ring(«geometricRing», «geometricOverlap»)"),
					chart0,
					chart1,
					t,
					inverse)))

		// The objects: chart pairs whose rings lie in their function fields, and towers over the base's charts.
		chartPairs := a.Have(
			"each V(j) is a chart pair over the base",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ≤ p"},
				Conclusion: "etale_chart_pair(«separableField», " +
					"    X.coordinate, " +
					"    «geometricChart0», " +
					"    «geometricChart1», " +
					"    V(j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				object := b.Have(
					"V(j) is an object",
					"V(j) ∈ «etaleSite».objects",
					By(bound, members.At(j)))
				b.Show(
					"the objects of the category are the chart pairs",
					BySets(b.Simplified(
						object,
						Fwd(curve_etale_objects.CurveEtaleCategoryDef),
						Fwd(category.CategoryFromHomDef))))
			}))
		rings := a.Have(
			"the chart rings of V(j) lie in its overlap ring, that in its "+
				"function field and in each chart ring with t or its inverse inverted",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "fst(V(j)) ⊆ snd(snd(V(j))) ∧ " +
					"fst(snd(V(j))) ⊆ snd(snd(V(j))) ∧ " +
					"snd(snd(V(j))) ⊆ etale_chart_field(«separableField», V(j)) ∧ " +
					"etale_chart_field(«separableField», V(j)) ⊆ separable_closure(X.ambient, «geometricField») ∧ " +
					"snd(snd(V(j))) ⊆ ring_away(field_ring(«separableField»), fst(V(j)), X.coordinate) ∧ " +
					"snd(snd(V(j))) ⊆ " +
					"ring_away(field_ring(«separableField»), fst(snd(V(j))), X.ambient.inv(X.coordinate))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Show(
					"the rings of a chart pair",
					BySets(
						siteField,
						bound,
						chartPairs.At(j),
						curve_etale_objects.EtaleChartPairRings.At(
							site, t, chart0, chart1, b.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("V(j)"))))
			}))
		towers := a.Have(
			"the chart rings of V(j) are towers over the base's charts",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "standard_etale_tower(«separableField», «geometricChart0», fst(V(j))) ∧ " +
					"standard_etale_tower(«separableField», «geometricChart1», fst(snd(V(j))))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				pair := b.Have(
					"V(j) is a chart pair",
					"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», V(j))",
					By(bound, chartPairs.At(j)))
				b.Show(
					"two clauses of a chart pair",
					By(b.Unfolded(pair, curve_etale_objects.EtaleChartPairDef)))
			}))
		lifts := a.Have(
			"each τ(j) is a ring homomorphism from the function field "+
				"of V(j) to the ambient field that fixes the base's charts",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "ring_homomorphism( " +
					"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», V(j))), " +
					"    field_ring(«separableField»), " +
					"    τ(j)) ∧ " +
					"(∀x:A. x ∈ «geometricChart0» ∪ «geometricChart1» ⇒ τ(j, x) = x)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				lift := b.Have(
					"τ(j) is a lift of the generic point to V(j)",
					"τ(j) ∈ «placeLifts»(«separableField».carrier, V(j))",
					By(bound, members.At(j)))
				b.Show(
					"two clauses of a lift",
					BySets(b.Unfolded(lift, curve_etale_objects.EtalePlaceLiftsDef)))
			}))

		// Each embedding is the restriction of an automorphism of the ambient field.
		extensions := a.Have(
			"each τ(j) agrees on the function field of V(j) with an "+
				"automorphism of the ambient field over the geometric function field",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "∃q:permutation(A). " +
					"    q ∈ " +
					"    field_automorphisms(X.ambient, " +
					"        «geometricField», " +
					"        separable_closure(X.ambient, «geometricField»)) ∧ " +
					"    (∀x:A. x ∈ etale_chart_field(«separableField», V(j)) ⇒ permutation_map(q, x) = τ(j, x))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Show(
					"a lift of the generic point extends to an automorphism",
					By(
						M,
						bound,
						members.At(j),
						GenericLiftAutomorphism.Read(x).At(
							b.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("V(j)"),
							b.TermAs[Fun[A, A]]("τ(j)"))))
			}))
		_, automorphisms := a.ObtainAs[Fun[Nat, Permutation[A]]](
			"choose such an automorphism Q(j) for each j",
			"∃Q:(num → permutation(A)). ∀j:num. "+
				"    j ≤ p ⇒ "+
				"    Q(j) ∈ "+
				"    field_automorphisms(X.ambient, "+
				"        «geometricField», "+
				"        separable_closure(X.ambient, «geometricField»)) ∧ "+
				"    (∀x:A. x ∈ etale_chart_field(«separableField», V(j)) ⇒ permutation_map(Q(j), x) = τ(j, x))",
			By(extensions))
		maps := a.TermAs[Fun[Nat, Fun[A, A]]]("λj:num. permutation_map(Q(j))")
		homs := a.Have(
			"each Q(j) is a ring endomorphism of the ambient field",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "ring_homomorphism(field_ring(«separableField»), " +
					"    field_ring(«separableField»), " +
					"    permutation_map(Q(j)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Show(
					"an automorphism of a subfield is a ring homomorphism of it",
					By(
						M,
						separable,
						bound,
						automorphisms.At(j),
						field_automorphism.AutomorphismRingHomomorphism.Read(M).At(
							G, closure, b.TermAs[Permutation[A]]("Q(j)"))))
			}))
		fixed := a.Have(
			"each Q(j) fixes the base's charts, which lie in the geometric function field",
			"∀j:num. j ≤ p ⇒ (∀x:A. x ∈ «geometricChart0» ∪ «geometricChart1» ⇒ permutation_map(Q(j), x) = x)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				automorphism := b.Have(
					"Q(j) is an automorphism over the geometric function field",
					"Q(j) ∈ "+
						"field_automorphisms(X.ambient, «geometricField», separable_closure(X.ambient, «geometricField»))",
					By(bound, automorphisms.At(j)))
				b.Show(
					"it fixes the geometric function field",
					BySets(b.Unfolded(automorphism, field_automorphism.FieldAutomorphismsDef), first, second))
			}))
		agree := a.Have(
			"on the overlap ring of V(j), Q(j) is τ(j)",
			"∀j:num. j ≤ p ⇒ (∀x:A. x ∈ snd(snd(V(j))) ⇒ permutation_map(Q(j), x) = τ(j, x))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Show(
					"the overlap ring lies in the function field",
					BySets(bound, automorphisms.At(j), rings.At(j)))
			}))
		bridge0 := a.Have(
			"the images of the first rings under the automorphisms are their images under the embeddings",
			"⋃{image(permutation_map(Q(j)), fst(V(j))):set(A) | j:num | j ≤ p} = U₀",
			BySets(firstImages, agree, rings))
		bridge1 := a.Have(
			"so are the images of the second rings",
			"⋃{image(permutation_map(Q(j)), fst(snd(V(j)))):set(A) | j:num | j ≤ p} = U₁",
			BySets(secondImages, agree, rings))
		bridge2 := a.Have(
			"and of the overlap rings",
			"⋃{image(permutation_map(Q(j)), snd(snd(V(j)))):set(A) | j:num | j ≤ p} = U₂",
			BySets(overlapImages, agree))
		mapsCharts := a.Have(
			"each Q(j) maps each chart of the base into itself",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "image(permutation_map(Q(j)), «geometricChart0») ⊆ «geometricChart0» ∧ " +
					"image(permutation_map(Q(j)), «geometricChart1») ⊆ «geometricChart1»",
			},
			BySets(fixed))

		// The chart rings generated are towers over the base's charts.
		tower0 := a.Have(
			"the first ring generated is a tower over the base's first chart",
			"standard_etale_tower(«separableField», «geometricChart0», W₀)",
			By(
				a.Have(
					"the ring generated by the images of the first rings under the automorphisms is a tower",
					"standard_etale_tower(«separableField», "+
						"    «geometricChart0», "+
						"    generated_subring(field_ring(«separableField»), "+
						"        «geometricChart0», "+
						"        ⋃{image(permutation_map(Q(j)), fst(V(j))):set(A) | j:num | j ≤ p}))",
					By(
						siteField,
						towers,
						homs,
						mapsCharts,
						etale_algebra.CompositeTower.At(site, chart0, p, firsts, maps))),
				bridge0,
				firstRing))
		tower1 := a.Have(
			"the second ring generated is a tower over the base's second chart",
			"standard_etale_tower(«separableField», «geometricChart1», W₁)",
			By(
				a.Have(
					"the ring generated by the images of the second rings under the automorphisms is a tower",
					"standard_etale_tower(«separableField», "+
						"    «geometricChart1», "+
						"    generated_subring(field_ring(«separableField»), "+
						"        «geometricChart1», "+
						"        ⋃{image(permutation_map(Q(j)), fst(snd(V(j)))):set(A) | j:num | j ≤ p}))",
					By(
						siteField,
						towers,
						homs,
						mapsCharts,
						etale_algebra.CompositeTower.At(site, chart1, p, seconds, maps))),
				bridge1,
				secondRing))

		// The overlap ring generated lies in each chart ring generated with t, or its inverse, inverted.
		atFirst := a.Have(
			"each Q(j) fixes t, and the overlap ring of V(j) lies in its first ring with t inverted",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "ring_homomorphism(field_ring(«separableField»), " +
					"    field_ring(«separableField»), " +
					"    permutation_map(Q(j))) ∧ " +
					"permutation_map(Q(j), X.coordinate) = X.coordinate ∧ " +
					"fst(V(j)) ⊆ «separableField».carrier ∧ " +
					"snd(snd(V(j))) ⊆ ring_away(field_ring(«separableField»), fst(V(j)), X.coordinate)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Show(
					"t lies in the base's first chart",
					BySets(bound, homs.At(j), fixed.At(j), rings.At(j), first))
			}))
		atSecond := a.Have(
			"each Q(j) fixes the inverse of t, and the overlap "+
				"ring of V(j) lies in its second ring with that inverted",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "ring_homomorphism(field_ring(«separableField»), " +
					"    field_ring(«separableField»), " +
					"    permutation_map(Q(j))) ∧ " +
					"permutation_map(Q(j), X.ambient.inv(X.coordinate)) = X.ambient.inv(X.coordinate) ∧ " +
					"fst(snd(V(j))) ⊆ «separableField».carrier ∧ " +
					"snd(snd(V(j))) ⊆ " +
					"ring_away(field_ring(«separableField»), fst(snd(V(j))), X.ambient.inv(X.coordinate))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Show(
					"the inverse of t lies in the base's second chart",
					BySets(bound, homs.At(j), fixed.At(j), rings.At(j), second))
			}))
		away0 := a.Have(
			"the overlap ring generated lies in the first ring generated with t inverted",
			"W₂ ⊆ ring_away(field_ring(«separableField»), W₀, X.coordinate)",
			By(
				a.Have(
					"so it is for the rings generated by the images under the automorphisms",
					"generated_subring(field_ring(«separableField»), "+
						"    «geometricOverlap», "+
						"    ⋃{image(permutation_map(Q(j)), snd(snd(V(j)))):set(A) | j:num | j ≤ p}) ⊆ "+
						"ring_away(field_ring(«separableField»), "+
						"    generated_subring(field_ring(«separableField»), "+
						"        «geometricChart0», "+
						"        ⋃{image(permutation_map(Q(j)), fst(V(j))):set(A) | j:num | j ≤ p}), "+
						"    X.coordinate)",
					By(
						siteField,
						subrings,
						first,
						baseAway0,
						atFirst,
						etale_algebra.CompositeAway.At(site, t, chart0, overlap, p, firsts, overlaps, maps))),
				bridge0,
				bridge2,
				firstRing,
				overlapRing))
		away1 := a.Have(
			"and in the second ring generated with the inverse of t inverted",
			"W₂ ⊆ ring_away(field_ring(«separableField»), W₁, X.ambient.inv(X.coordinate))",
			By(
				a.Have(
					"so it is for the rings generated by the images under the automorphisms",
					"generated_subring(field_ring(«separableField»), "+
						"    «geometricOverlap», "+
						"    ⋃{image(permutation_map(Q(j)), snd(snd(V(j)))):set(A) | j:num | j ≤ p}) ⊆ "+
						"ring_away(field_ring(«separableField»), "+
						"    generated_subring(field_ring(«separableField»), "+
						"        «geometricChart1», "+
						"        ⋃{image(permutation_map(Q(j)), fst(snd(V(j)))):set(A) | j:num | j ≤ p}), "+
						"    X.ambient.inv(X.coordinate))",
					By(
						siteField,
						subrings,
						second,
						baseAway1,
						atSecond,
						etale_algebra.CompositeAway.At(site, inverse, chart1, overlap, p, seconds, overlaps, maps))),
				bridge1,
				bridge2,
				secondRing,
				overlapRing))

		// The three rings generated are subrings of the ambient field, the chart rings inside the overlap ring.
		inField := a.Have(
			"each τ(j) maps the overlap ring of V(j) into the ambient field",
			"∀j:num. "+
				"    j ≤ p ⇒ (∀x:A. x ∈ snd(snd(V(j))) ⇒ τ(j, x) ∈ separable_closure(X.ambient, «geometricField»))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				hom := b.Have(
					"τ(j) is a ring homomorphism into the ambient field",
					"ring_homomorphism( "+
						"    restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», V(j))), "+
						"    field_ring(«separableField»), "+
						"    τ(j))",
					By(bound, lifts.At(j)))
				b.Show(
					"the overlap ring lies in the function field",
					BySets(bound, rings.At(j), ring_homomorphism.MapIn.Read(hom)))
			}))
		unions := a.Have(
			"the images of the chart rings lie among those of "+
				"the overlap rings, which lie in the ambient field",
			"U₀ ⊆ U₂ ∧ U₁ ⊆ U₂ ∧ U₂ ⊆ separable_closure(X.ambient, «geometricField»)",
			BySets(firstImages, secondImages, overlapImages, rings, inField))
		chartUnions := a.Have(
			"so the images of the chart rings lie in the ambient field",
			"U₀ ⊆ separable_closure(X.ambient, «geometricField») ∧ "+
				"U₁ ⊆ separable_closure(X.ambient, «geometricField»)",
			BySets(unions))
		ring0 := a.Conjuncts(
			a.Have(
				"the first ring generated is the least subring over the base's first chart and the images",
				"subring(field_ring(«separableField»), W₀) ∧ "+
					"«geometricChart0» ∪ U₀ ⊆ W₀ ∧ "+
					"(∀B:set(A). subring(field_ring(«separableField»), B) ∧ «geometricChart0» ∪ U₀ ⊆ B ⇒ W₀ ⊆ B)",
				By(
					siteField,
					subrings,
					chartUnions,
					firstRing,
					algebraic_element.GeneratedSubringStructure.At(site, chart0, U0))),
			"the first ring generated is a subring of the ambient field",
			"it holds the base's first chart and the images of the first rings",
			"it lies in every subring that holds them")
		ring1 := a.Conjuncts(
			a.Have(
				"the second ring generated is the least subring over the base's second chart and the images",
				"subring(field_ring(«separableField»), W₁) ∧ "+
					"«geometricChart1» ∪ U₁ ⊆ W₁ ∧ "+
					"(∀B:set(A). subring(field_ring(«separableField»), B) ∧ «geometricChart1» ∪ U₁ ⊆ B ⇒ W₁ ⊆ B)",
				By(
					siteField,
					subrings,
					chartUnions,
					secondRing,
					algebraic_element.GeneratedSubringStructure.At(site, chart1, U1))),
			"the second ring generated is a subring of the ambient field",
			"it holds the base's second chart and the images of the second rings",
			"it lies in every subring that holds them")
		ring2 := a.Conjuncts(
			a.Have(
				"the overlap ring generated is a subring that holds the base's overlap ring and the images",
				"subring(field_ring(«separableField»), W₂) ∧ «geometricOverlap» ∪ U₂ ⊆ W₂",
				By(
					siteField,
					subrings,
					unions,
					overlapRing,
					algebraic_element.GeneratedSubringStructure.At(site, overlap, U2))),
			"the overlap ring generated is a subring of the ambient field",
			"it holds the base's overlap ring and the images of the overlap rings")
		inOverlap0 := a.Have(
			"the first ring generated lies in the overlap ring generated, which holds its generators",
			"W₀ ⊆ W₂",
			BySets(ring0[2].At(W2), ring2[0], ring2[1], unions, first))
		inOverlap1 := a.Have(
			"so does the second ring generated",
			"W₁ ⊆ W₂",
			BySets(ring1[2].At(W2), ring2[0], ring2[1], unions, second))

		// The triple is biaffine at t.
		commutative := a.Have(
			"the overlap ring generated is a commutative ring",
			"comm_ring_on(restrict_ring(field_ring(«separableField»), W₂))",
			By(ring2[0], field.RingOn.Read(siteField), comm_ring.SubringRingOn.At(ringSite, W2)))
		restricted := a.Have(
			"the chart rings generated are subrings of it",
			"subring(restrict_ring(field_ring(«separableField»), W₂), W₀) ∧ "+
				"subring(restrict_ring(field_ring(«separableField»), W₂), W₁)",
			By(
				ring0[0],
				ring1[0],
				inOverlap0,
				inOverlap1,
				comm_ring.SubringRestrict.At(ringSite, W0, W2),
				comm_ring.SubringRestrict.At(ringSite, W1, W2)))
		parameters := a.Have(
			"t lies in the first ring generated and its inverse in the second",
			"X.coordinate ∈ W₀ ∧ X.ambient.inv(X.coordinate) ∈ W₁",
			BySets(first, second, ring0[1], ring1[1]))
		glue0 := a.Have(
			"the overlap ring generated is the first ring generated with t inverted",
			"W₂ = ring_away(restrict_ring(field_ring(«separableField»), W₂), W₀, X.coordinate)",
			BySets(away0, ring_away.RingAwayDef.At(ringW2, W0, t), ring_away.RingAwayDef.At(ringSite, W0, t)))
		glue1 := a.Have(
			"and the second ring generated with the inverse of t inverted",
			"W₂ = ring_away(restrict_ring(field_ring(«separableField»), W₂), W₁, X.ambient.inv(X.coordinate))",
			BySets(
				away1,
				ring_away.RingAwayDef.At(ringW2, W1, inverse),
				ring_away.RingAwayDef.At(ringSite, W1, inverse)))
		biaffine := a.Have(
			"the triple of the rings generated is biaffine at t",
			"biaffine(restrict_ring(field_ring(«separableField»), W₂), "+
				"    W₀, "+
				"    W₁, "+
				"    X.coordinate, "+
				"    X.ambient.inv(X.coordinate))",
			Simp(Fwd(lattice_pair.BiaffineDef)),
			By(commutative, restricted, parameters, unit, glue0, glue1))
		inAmbient := a.Have(
			"the overlap ring generated lies in the ambient field",
			"W₂ ⊆ separable_closure(X.ambient, «geometricField»)",
			By(ring2[0], comm_ring.SubringSubset.At(ringSite, W2)))
		pair := a.Have(
			"so the triple is a chart pair over the base",
			"etale_chart_pair(«separableField», "+
				"    X.coordinate, "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    (W₀, W₁, W₂))",
			Simp(Fwd(curve_etale_objects.EtaleChartPairDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(inAmbient, biaffine, tower0, tower1))
		object := a.Have(
			"the composite is an object",
			"(W₀, W₁, W₂) ∈ «etaleSite».objects",
			Simp(Fwd(curve_etale_objects.CurveEtaleCategoryDef), Fwd(category.CategoryFromHomDef)),
			BySets(pair))

		// Each embedding maps the rings of its object into the rings generated, so it is a morphism.
		images := a.Have(
			"each τ(j) maps the two chart rings of V(j) into the chart rings generated",
			"∀j:num. j ≤ p ⇒ image(τ(j), fst(V(j))) ⊆ W₀ ∧ image(τ(j), fst(snd(V(j)))) ⊆ W₁",
			BySets(firstImages, secondImages, ring0[1], ring1[1]))
		morphisms := a.Have(
			"each τ(j) is a morphism from the composite to V(j)",
			"∀j:num. j ≤ p ⇒ mk_morphism((W₀, W₁, W₂), V(j), τ(j)) ∈ «etaleSite».morphisms",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				member := b.Have(
					"V(j) is an object and τ(j) a lift of the generic point to it",
					"V(j) ∈ «etaleSite».objects ∧ τ(j) ∈ «placeLifts»(«separableField».carrier, V(j))",
					By(bound, members.At(j)))
				into := b.Have(
					"τ(j) maps the chart rings of V(j) into those of the composite",
					"image(τ(j), fst(V(j))) ⊆ fst((W₀, W₁, W₂)) ∧ image(τ(j), fst(snd(V(j)))) ⊆ fst(snd((W₀, W₁, W₂)))",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(bound, images.At(j)))
				b.Show(
					"a lift that maps the chart rings of its object into those of another is a morphism",
					By(
						M,
						object,
						member,
						into,
						GenericLiftMorphism.Read(x).At(
							composite,
							b.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("V(j)"),
							b.TermAs[Fun[A, A]]("τ(j)"))))
			}))
		a.Show(
			"the composite is an object to which each embedding is a morphism",
			By(object, morphisms))
	}),
	Reading: "An embedding is asked as a lift of the generic point, the valuation ring that is the " +
		"whole ambient field: a ring homomorphism of the function field into the ambient field, zero " +
		"off it, that fixes the base's two charts. Nothing relates the embeddings of different " +
		"members, and the triple is an object for every choice; when the embeddings agree on the " +
		"function field of an object the members map to, the morphisms from the composite form a tuple " +
		"of common refinements, and these are the components OverlapComponents names. A subring of the " +
		"ambient field that holds the base's first chart and the images of the first rings holds the " +
		"composite's first ring, which is how a valuation ring is seen to have a centre on it.",
})}
