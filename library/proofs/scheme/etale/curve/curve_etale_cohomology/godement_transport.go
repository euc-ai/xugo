// godement_transport.go — an automorphism of the separable closure that keeps
// the two geometric charts acts on the Godement complex at the geometric curve
// of every sheaf of the étale site it transports to itself.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology_transport"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_automorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartAutomorphismGodementTransport — an automorphism p of the separable
// closure that keeps the two geometric charts acts on the Godement complex at
// the geometric curve of every sheaf G of the étale site that it transports to
// itself: by a cochain map, an automorphism of the cohomology in every degree
// that sends the class of a section to the class of its image and commutes
// with the comparison with Čech cohomology, and compatibly with every map of
// sheaves that p respects. The automorphism of the site p induces fixes the
// curve (ChartAutomorphismActs) and transports the points
// (ChartAutomorphismPointsTransport), so the transport of Godement complexes
// along it (SheafCohomologyTransport, GodementZeroSectionsTransport) is a map
// of the complex at the curve to itself.
var ChartAutomorphismGodementTransport = chartAutomorphismGodementTransportThm{family.Add(registry.ProofEntry{
	Name: "ChartAutomorphismGodementTransport",
	Key:  "prop_cc4bfcb365720afd",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀G:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
			"∀p:permutation(A).",
		Hypotheses: []string{
			"module_site_sheaf(int_ring, «etaleSite», «etaleCovers», G, «pullback»)",
			"«chartAutomorphism»(p)",
			"site_transport(int_ring, " +
				"    «etaleSite», " +
				"    «etaleCovers», " +
				"    G, " +
				"    «pullback», " +
				"    «etaleSite», " +
				"    «etaleCovers», " +
				"    G, " +
				"    «pullback», " +
				"    «transport»(p), " +
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
		},
		Conclusion: "cochain_map(int_ring, " +
			"    «godement»(G, «geometricBase»), " +
			"    «godement»(G, «geometricBase»), " +
			"    «cochainTransport»(p, G)) ∧ " +
			"(∀n:num. " +
			"    module_isomorphism(int_ring, " +
			"        «cohomology»(G, n), " +
			"        «cohomology»(G, n), " +
			"        «transportOnCohomology»(p, G, n))) ∧ " +
			"(∀s:A. " +
			"    s ∈ G(«geometricBase»).carrier ⇒ " +
			"    «transportOnCohomology»(p, G, 0, «sectionClass»(G, s)) = " +
			"    «sectionClass»(G, permutation_map(p, s))) ∧ " +
			"(∀κ:set(num → " +
			"        set(prod(num, num → prod(set(A), A → A)) → " +
			"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). " +
			"    κ ∈ «cohomology»(G, 1).carrier ⇒ " +
			"    «comparison»(G, «transportOnCohomology»(p, G, 1, κ)) = " +
			"    «transportOnFirst»(p, G, «comparison»(G, κ))) ∧ " +
			"(∀K:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
			"∀φ:(prod(set(A), prod(set(A), set(A))) → A → A). " +
			"    module_site_presheaf(int_ring, «etaleSite», K, «pullback») ∧ " +
			"    site_transport(int_ring, " +
			"        «etaleSite», " +
			"        «etaleCovers», " +
			"        K, " +
			"        «pullback», " +
			"        «etaleSite», " +
			"        «etaleCovers», " +
			"        K, " +
			"        «pullback», " +
			"        «transport»(p), " +
			"        λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)) ∧ " +
			"    site_sheaf_map(int_ring, «etaleSite», G, «pullback», K, «pullback», φ) ∧ " +
			"    (∀W:prod(set(A), prod(set(A), set(A))). ∀s:A. " +
			"        W ∈ «etaleSite».objects ∧ s ∈ G(W).carrier ⇒ " +
			"        permutation_map(p, φ(W, s)) = φ(«transport»(p).obj(W), permutation_map(p, s))) ⇒ " +
			"    (∀m:num. " +
			"    ∀γ:(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). " +
			"        γ ∈ «godement»(G, «geometricBase»).terms(m) ⇒ " +
			"        «cochainTransport»(p, K, m, «complexMap»(K, φ, γ)) = " +
			"        «complexMap»(K, φ, «cochainTransport»(p, G, m, γ))))",
		Abbrev: Abbrev{
			// The map of Godement complexes at the curve a map of sheaves ψ into H induces.
			{Name: "complexMap", Text: "λH:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
				"λψ:(prod(set(A), prod(set(A), set(A))) → A → A). " +
				"    godement_complex_map(int_ring, " +
				"        «etaleSite», " +
				"        «places», " +
				"        «placeLifts», " +
				"        «liftImage», " +
				"        H, " +
				"        «pullback», " +
				"        «geometricBase», " +
				"        ψ)"},
		},
	}, func(
		a *Argument,
		x Fact,
		G *Expr[Fun[siteObject, ModuleOps[Int, A]]],
		p *Expr[symmetric_group.Permutation[A]],
		sheaf, chart, transport Fact,
	) {
		site := a.Conjuncts(
			curve_etale_site.CurveEtaleSite.Read(x),
			"the coverage of the site is decomposable",
			"the geometric base is an object",
			"every object maps to the base by its inclusion alone",
			"the function field of the base is the geometric field",
			"the points of the base are the geometric closed points")
		_, acts, _ := curve_etale_sheaves.ReadChartAutomorphismActs(a, x, p, chart)
		fixes := acts[6]
		points := a.Simplified(
			GroupPremises(chart, curve_etale_automorphism.ChartAutomorphismPointsTransport.Read(x).At(p)))
		coverage := curve_etale_site.EtaleSiteCoverage.Read(x)
		conservative := curve_etale_site.EtalePlacesConservative.Read(x)
		pinned := sheaf_cohomology_transport.SheafCohomologyTransport.Inst(
			TypeBinder.BindB[Int](),
			TypeBinder.BindA[siteObject](),
			TypeBinder.BindM[siteArrow](),
			TypeBinder.BindI[Set[A]](),
			TypeBinder.BindZ[Fun[A, A]](),
			TypeBinder.BindD[A](),
			TypeBinder.BindE[A](),
			TypeBinder.BindH[A](),
			TypeBinder.BindN[A](),
			TypeBinder.BindG[A]())
		transported := a.Conjuncts(
			GroupPremises(
				site[0],
				conservative,
				sheaf,
				transport,
				points,
				site[1],
				pinned.At(
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("«places»"),
					a.Term("«placeLifts»"),
					a.Term("«liftImage»"),
					G,
					a.Term("«pullback»"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("«places»"),
					a.Term("«placeLifts»"),
					a.Term("«liftImage»"),
					G,
					a.Term("«pullback»"),
					a.Term("«transport»(p)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"),
					a.Term("λV:set(A). image(permutation_map(p), V)"),
					a.Term("λV:set(A). λW:prod(set(A), prod(set(A), set(A))). λι:(A → A). "+
						"    permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p))"),
					a.Term("«geometricBase»"))),
			"the transport is a cochain map",
			"it carries augmentations to augmentations",
			"it is an isomorphism in every degree",
			"it commutes with the comparison with Čech cohomology",
			"transports compose",
			"it commutes with maps of sheaves",
			"an automorphism isomorphic to the identity acts trivially")
		a.Do(SplitConjAll(
			Case(
				"the transport is a cochain map of the complex at the curve to itself, the curve being fixed",
				By(Normalized, fixes, transported[0])),
			Case(
				"it is an automorphism of the cohomology in every degree",
				By(fixes, transported[2])),
			Case(
				"it sends the class of a section over the curve to the class of its image",
				Derive(func(b *Argument) {
					s := b.FixAs[A]("s")
					section := b.Assume()
					b.Show(
						"degree zero is the sections, compatibly with transport",
						By(
							fixes,
							section,
							coverage,
							site[1],
							conservative,
							sheaf,
							transport,
							points,
							At(
								sheaf_cohomology_transport.GodementZeroSectionsTransport,
								b.Term("int_ring"),
								b.Term("«etaleSite»"),
								b.Term("«etaleCovers»"),
								b.Term("«places»"),
								b.Term("«placeLifts»"),
								b.Term("«liftImage»"),
								G,
								b.Term("«pullback»"),
								b.Term("«etaleSite»"),
								b.Term("«etaleCovers»"),
								b.Term("«places»"),
								b.Term("«placeLifts»"),
								b.Term("«liftImage»"),
								G,
								b.Term("«pullback»"),
								b.Term("«transport»(p)"),
								b.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"),
								b.Term("λV:set(A). image(permutation_map(p), V)"),
								b.Term("λV:set(A). λW:prod(set(A), prod(set(A), set(A))). λι:(A → A). "+
									"    permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p))"),
								b.Term("«geometricBase»"),
								s)))
				})),
			Case(
				"it commutes with the comparison with Čech cohomology",
				By(fixes, transported[3])),
			Case(
				"and with every map of sheaves that p respects",
				Derive(func(b *Argument) {
					K := b.FixAs[Fun[siteObject, ModuleOps[Int, A]]]("K")
					φ := b.FixAs[Fun[siteObject, Fun[A, A]]]("φ")
					respected := b.Assume()
					m := b.FixAs[Nat]("m")
					γ := b.FixAs[godementCochain]("γ")
					cochain := b.Assume()
					b.Show(
						"the transport of complexes is natural in such a map",
						By(
							fixes,
							respected,
							cochain,
							transported[5].At(
								K,
								b.Term("«pullback»"),
								K,
								b.Term("«pullback»"),
								b.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"),
								φ,
								φ,
								m,
								γ)))
				}))))
	}),
})}
