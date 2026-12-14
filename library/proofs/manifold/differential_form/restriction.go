// Restricting a form to an open set gives a form on the open submanifold
// there. Restriction is pullback by an open inclusion, and therefore
// preserves the wedge product and commutes with exterior differentiation;
// restricting twice is restricting to the smaller set, restricting to the
// whole space keeps a form, and the zero family restricts to zero.

package differential_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/registry"
)

// FormRestrict — the restriction of a k-form on M to an open subset U is a
// k-form on the open submanifold on U: the submanifold's compatible charts
// are the compatible charts of M with domain in U, where the restriction
// keeps ω, so its components and overlap equations there are ω's; at every
// other chart the restriction is zero.
var FormRestrict = formRestrictThm{family.Add(registry.ProofEntry{
	Name: "FormRestrict",
	Key:  "prop_81ac94abb775e594",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)", "U ∈ M.topology"},
		Conclusion: "manifold_form_on(open_submanifold(M, U), k, manifold_form_restrict(M, U, ω))",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			U *Expr[Set[A]],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			form, uOpen Fact,
		) {
			type chart = Prod[Set[A], Fun2[A, Nat, Real]]
			manifold := a.Have(
				"M is a smooth manifold",
				"smooth_manifold_on(M)",
				By(form, FormManifold.At(M, k, ω)))
			charts := a.Have(
				"the compatible charts of the submanifold are the compatible charts of M with domain in U",
				"∀c:prod(set(A), A → num → real). "+
					"    compatible_chart(open_submanifold(M, U), c) ⇔ compatible_chart(M, c) ∧ fst(c) ⊆ U",
				By(
					manifold,
					uOpen,
					smooth_manifold.SmoothManifoldAtlas.Read(manifold),
					smooth_manifold.OpenCompatibleChart))
			kept := a.Have(
				"at a compatible chart of the submanifold the restriction is ω",
				Statement{
					Binders:    "∀c:prod(set(A), A → num → real).",
					Hypotheses: []string{"compatible_chart(open_submanifold(M, U), c)"},
					Conclusion: "manifold_form_restrict(M, U, ω, c) = ω(c)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[chart]("c")
					compatible := b.Assume()
					b.Show(
						"the chart lies in the submanifold's atlas, where the normalized family is ω",
						Simp(Fwd(RestrictDef)),
						By(compatible, charts.At(c), functions.NormalizeOnIn))
				}))
			a.Show(
				"the restriction meets the four clauses of a k-form on the submanifold",
				Simp(Fwd(FormOnDef)),
				SplitConjAll(
					Case(
						"the open submanifold is a smooth manifold",
						By(manifold, uOpen, smooth_manifold.OpenSubmanifold.At(M, U))),
					Case(
						"on a compatible chart of the submanifold the restriction is ω(c), a Euclidean k-form",
						Derive(func(b *Argument) {
							c := b.FixAs[chart]("c")
							compatible := b.Assume()
							b.Show(
								"c is a compatible chart of M, where ω is a k-form",
								By(Normalized, form, compatible, charts.At(c), kept.At(c), FormComponent.At(M, k, ω, c)))
						})),
					Case(
						"on any other chart the restriction is zero",
						Derive(func(b *Argument) {
							c := b.FixAs[chart]("c")
							incompatible := b.Assume()
							b.Show(
								"the chart lies outside the submanifold's atlas, where the normalized family is zero",
								Simp(Fwd(RestrictDef)),
								By(incompatible, charts.At(c), functions.NormalizeOnOut))
						})),
					Case(
						"on the overlap of two compatible charts of the submanifold "+
							"the restriction reads ω at both, whose overlap equation holds",
						Derive(func(b *Argument) {
							c := b.FixAs[chart]("c")
							d := b.FixAs[chart]("d")
							compatible := b.Conjuncts(
								b.Assume(),
								"c is compatible with the submanifold",
								"d is compatible with the submanifold")
							b.Show(
								"c and d are compatible charts of M, and the restriction is ω at both",
								By(
									form,
									compatible[0],
									compatible[1],
									charts.At(c),
									charts.At(d),
									kept.At(c),
									kept.At(d),
									FormOverlap.At(M, k, ω, c, d)))
						})),
				))
		}),
})}

// PullbackOpenInclusion — pulling a form on M back along the inclusion of
// the open submanifold on U is restricting it to U. The compatible charts of
// the submanifold are the compatible charts of M with domain in U, which make
// up its atlas. At such a chart c, c is also the target chart: the pullback
// at c, which vanishes off the chart image of c, is the Euclidean
// pullback of ω(c) along the coordinate map of the inclusion from c to c.
// That map is the identity on the chart image, so the pullback is the
// pullback of ω(c) along the identity, which is ω(c), and restriction keeps
// ω(c) at the atlas chart c. At every other chart both sides are zero.
var PullbackOpenInclusion = pullbackOpenInclusionThm{family.Add(registry.ProofEntry{
	Name: "PullbackOpenInclusion",
	Key:  "prop_1553e2944b98680e",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)", "U ∈ M.topology"},
		Conclusion: "manifold_form_pullback(open_submanifold(M, U), M, k, identity_map, ω) = " +
			"manifold_form_restrict(M, U, ω)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		k *Expr[Nat],
		U *Expr[Set[A]],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		form, uOpen Fact,
	) {
		smooth := a.Have(
			"ω is a form on M, so M is a smooth manifold",
			"smooth_manifold_on(M)",
			By(form, FormManifold.At(M, k, ω)))
		inclusion := a.Have(
			"so the inclusion of the open set U is a smooth map",
			"smooth_manifold_map(open_submanifold(M, U), M, identity_map)",
			By(uOpen, smooth_manifold.SmoothOpenInclusion.Read(smooth)))
		dimension := a.Have(
			"the open submanifold has the dimension of M",
			"open_submanifold(M, U).dim = M.dim",
			Simp(Fwd(smooth_manifold.OpenSubmanifoldDef), Fwd(smooth_manifold.ManifoldDimDef)),
			Basic())
		n := a.TermAs[Nat]("M.dim")
		a.Show(
			"the two families agree at every chart, coordinate point and frame",
			Funext(),
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				b.FixAs[Fun[Nat, Real]]("y")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.Cases(b.Term("compatible_chart(open_submanifold(M, U), c)"))
				b.Otherwise(
					"at a chart not compatible with the submanifold both sides are zero",
					func(br *Argument, incompatible Fact) {
						outside := br.Have(
							"c is not a chart of the atlas of the submanifold",
							"c ∉ open_submanifold(M, U).atlas",
							By(
								incompatible,
								uOpen,
								smooth_manifold.SmoothManifoldAtlas.Read(smooth),
								smooth_manifold.OpenCompatibleChart,
								smooth_manifold.OpenSubmanifoldDef,
								smooth_manifold.ManifoldAtlasDef))
						br.Show(
							"the pullback is zero at c by its definition, and restriction puts zero at c",
							Simp(Fwd(RestrictDef), Fwd(PullbackDef), Fwd(functions.NormalizeOnDef)),
							By(incompatible, outside, smooth_manifold.OpenSubmanifoldDef, smooth_manifold.ManifoldAtlasDef))
					})
				b.When(
					"at a chart compatible with the submanifold, c itself serves as the target chart",
					func(br *Argument, compatible Fact) {
						original := br.Have(
							"c is a compatible chart of M with domain in U",
							"compatible_chart(M, c) ∧ fst(c) ⊆ U",
							By(
								compatible,
								uOpen,
								smooth_manifold.SmoothManifoldAtlas.Read(smooth),
								smooth_manifold.OpenCompatibleChart))
						inAtlas := br.Have(
							"so c is a chart of the atlas of the submanifold",
							"c ∈ open_submanifold(M, U).atlas",
							By(original, smooth_manifold.OpenSubmanifoldDef, smooth_manifold.ManifoldAtlasDef))
						imageOpen := br.Have(
							"the chart image of c is open",
							"«chart image»(c) ∈ euclidean_topology(M.dim)",
							By(original, smooth_manifold.CompatibleChartImage))
						component := br.Have(
							"ω reads a k-form on the chart image of c",
							"vec_form_on⟨M.dim⟩(«chart image»(c), k, ω(c))",
							By(form, original, FormComponent.At(M, k, ω, c)))
						identity := br.Have(
							"from c to c the coordinate map of the inclusion is the identity on the chart image",
							"∀z:(num → real). z ∈ «chart image»(c) ⇒ «coordinate map»(c, c, identity_map)(z) = z",
							Derive(func(d *Argument) {
								d.FixAs[Fun[Nat, Real]]("z")
								inImage := d.Assume()
								d.Show(
									"c carries its inverse at z back to z",
									Simp(Fwd(functions.IdentityApply), Fwd(functions.ComposeApply)),
									By(inImage, functions.InverseOnRight))
							}))
						into := br.Have(
							"the inclusion carries the point of c over each coordinate point into the domain of c",
							"∀z:(num → real). z ∈ «chart image»(c) ⇒ identity_map(«chart inverse»(c)(z)) ∈ fst(c)",
							Derive(func(d *Argument) {
								d.FixAs[Fun[Nat, Real]]("z")
								inImage := d.Assume()
								d.Show(
									"the inverse of c lands in the domain of c",
									Simp(Fwd(functions.IdentityApply)),
									By(inImage, functions.InverseOnIn))
							}))
						image := br.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
						toItself := br.VecFunAt[Real](n, n, "«coordinate map»(c, c, identity_map)")
						ωc := br.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("ω(c)")
						atC := br.Have(
							"on the chart image of c the pullback at c is ω(c)",
							"normalize_on(«chart image»(c), "+
								"    λQ:(num → num → real). &0, "+
								"    manifold_form_pullback(open_submanifold(M, U), M, k, identity_map, ω, c)) = "+
								"ω(c)",
							CalcEq(
								Leg(
									br.Term("vec_form_pullback⟨M.dim, M.dim⟩(«chart image»(c), "+
										"    k, "+
										"    «coordinate map»(c, c, identity_map), "+
										"    ω(c))"),
									"PullbackCoordinate with c as source and as target chart",
									By(
										inclusion,
										form,
										compatible,
										original,
										dimension,
										into,
										set_order.SubsetRefl.At(image),
										PullbackCoordinate.At(
											br.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)"),
											M,
											k,
											br.TermAs[Fun[A, A]]("identity_map"),
											ω,
											c,
											c,
											image))),
								Leg(
									br.Term("vec_form_pullback⟨M.dim, M.dim⟩(«chart image»(c), k, λx:(num → real). x, ω(c))"),
									"the pullback reads its map only on the open chart image, where the map is the identity",
									By(
										identity,
										imageOpen,
										set_order.SubsetRefl.At(image),
										vec_form.PullbackRestrict.At(k, image, image, toItself, toItself, ωc),
										vec_form.PullbackRestrict.At(
											k, image, image, toItself, br.VecFunAt[Real](n, n, "λx:(num → real). x"), ωc))),
								FinalLeg(
									"pulling back along the identity fixes the k-form ω(c)",
									By(component, vec_form.PullbackIdentity.At(n, k, image, ωc))),
							))
						br.Show(
							"so the pullback at c is ω(c), which restriction keeps",
							CalcEq(
								Leg(
									br.Term("normalize_on(«chart image»(c), "+
										"    λQ:(num → num → real). &0, "+
										"    manifold_form_pullback(open_submanifold(M, U), M, k, identity_map, ω, c), "+
										"    y, "+
										"    P)"),
									"the pullback at c vanishes off the chart image of c",
									Simp(Fwd(functions.NormalizeOnDef), Fwd(PullbackDef)),
									Basic()),
								Leg(
									br.Term("ω(c, y, P)"),
									"by the value at c just found",
									By(atC)),
								FinalLeg(
									"c is a chart of the atlas of the submanifold, where restriction keeps ω",
									Simp(Fwd(RestrictDef), Fwd(functions.NormalizeOnDef)),
									By(inAtlas)),
							))
					})
			}))
	}),
})}

// RestrictionPullback — restricting a pulled-back form f*ω to an open
// subset U is pulling ω back along f from U itself: restriction to U is
// pullback along the inclusion of U, and pulling back along the inclusion
// and then along f is pulling back along f ∘ identity_map, which is f.
var RestrictionPullback = restrictionPullbackThm{family.Add(registry.ProofEntry{
	Name: "RestrictionPullback",
	Key:  "prop_d0909a209294e540",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀k:num. " +
			"∀U:set(A). " +
			"∀f:(A → B). " +
			"∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"manifold_form_on(N, k, ω)",
			"U ∈ M.topology",
		},
		Conclusion: "manifold_form_restrict(M, U, manifold_form_pullback(M, N, k, f, ω)) = " +
			"manifold_form_pullback(open_submanifold(M, U), N, k, f, ω)",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			N *Expr[smooth_manifold.ManifoldOps[B]],
			k *Expr[Nat],
			U *Expr[Set[A]],
			f *Arrow[A, B],
			ω *Expr[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			smooth, form, uOpen Fact,
		) {
			inclusion := a.Have(
				"the source of f is a smooth manifold, so the inclusion of its open subset U is smooth",
				"smooth_manifold_map(open_submanifold(M, U), M, identity_map)",
				By(smooth, smooth_manifold.SmoothMapDef.At(M, N, f), uOpen, smooth_manifold.SmoothOpenInclusion))
			a.Show(
				"restriction to U is pullback along the inclusion, and the inclusion followed by f is f",
				CalcEq(
					Leg(
						a.Term("manifold_form_pullback(open_submanifold(M, U), "+
							"    M, "+
							"    k, "+
							"    identity_map, "+
							"    manifold_form_pullback(M, N, k, f, ω))"),
						"f*ω is a k-form on the source, and restricting it to U is pulling it back along the inclusion",
						By(smooth, form, PullbackForm, uOpen, PullbackOpenInclusion)),
					Leg(
						a.Term("manifold_form_pullback(open_submanifold(M, U), N, k, f ∘ identity_map, ω)"),
						"pulling back along the inclusion and then along f is pulling back along the composite",
						By(inclusion, smooth, form, PullbackCompose)),
					FinalLeg(
						"the inclusion followed by f is f",
						Simp(Fwd(functions.ComposeIdentity))),
				))
		}),
})}

var RestrictionWedge = restrictionWedgeThm{family.Add(registry.ProofEntry{
	Name: "RestrictionWedge",
	Key:  "prop_6e612e14e8f09491",
	Deps: []registry.EntryLike{
		PullbackOpenInclusion,
		PullbackWedge,
		WedgeForm,
		smooth_manifold.SmoothOpenInclusion,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀U:set(A). " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, p, α)",
			"manifold_form_on(M, q, β)",
			"U ∈ M.topology",
		},
		Conclusion: "manifold_form_restrict(M, U, manifold_form_wedge(M, p, q, α, β)) = " +
			"manifold_form_wedge(open_submanifold(M, U), " +
			"    p, " +
			"    q, " +
			"    manifold_form_restrict(M, U, α), " +
			"    manifold_form_restrict(M, U, β))",
	},
		"Apply PullbackWedge to the smooth open inclusion. PullbackOpenInclusion "+
			"identifies its three pullbacks with the corresponding restrictions, "+
			"giving the wedge law on the open-submanifold atlas."),
})}

// RestrictionExteriorDerivative — restricting a form ω to an open subset U
// commutes with the exterior derivative: d(ω|U) = (dω)|U. Restriction to U
// is pullback along the inclusion of U, which is smooth, so the identity is
// the commutation of pullback with d along that inclusion, read back as
// restriction in degree k on the left and in degree k + 1 on the right.
var RestrictionExteriorDerivative = restrictionExteriorDerivativeThm{family.Add(registry.ProofEntry{
	Name: "RestrictionExteriorDerivative",
	Key:  "prop_1aa5997004eeed59",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)", "U ∈ M.topology"},
		Conclusion: "manifold_exterior_derivative(open_submanifold(M, U), " +
			"    k, " +
			"    manifold_form_restrict(M, U, ω)) = " +
			"manifold_form_restrict(M, U, manifold_exterior_derivative(M, k, ω))",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			U *Expr[Set[A]],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			form, uOpen Fact,
		) {
			inclusion := a.Have(
				"M carries a form, so it is a smooth manifold and the inclusion of its open subset U is smooth",
				"smooth_manifold_map(open_submanifold(M, U), M, identity_map)",
				By(form, FormManifold.At(M, k, ω), uOpen, smooth_manifold.SmoothOpenInclusion))
			a.Show(
				"restriction to U is pullback along the inclusion, and pullback commutes with d",
				CalcEq(
					Leg(
						a.Term("manifold_exterior_derivative(open_submanifold(M, U), "+
							"    k, "+
							"    manifold_form_pullback(open_submanifold(M, U), M, k, identity_map, ω))"),
						"restricting ω to U is pulling it back along the inclusion",
						By(form, uOpen, PullbackOpenInclusion.At(M, k, U, ω))),
					Leg(
						a.Term("manifold_form_pullback(open_submanifold(M, U), "+
							"    M, "+
							"    k + 1, "+
							"    identity_map, "+
							"    manifold_exterior_derivative(M, k, ω))"),
						"pulling back along the smooth inclusion commutes with the exterior derivative",
						By(inclusion, form, PullbackExteriorDerivative)),
					FinalLeg(
						"dω is a (k + 1)-form, and pulling it back along the inclusion is restricting it to U",
						By(form, uOpen, ExteriorDerivativeForm, PullbackOpenInclusion)),
				))
		}),
})}

// RestrictionCompose — restricting a form to an open U and then to a set V
// inside U is restricting it to V: the open submanifold on V of the one on U
// is the open submanifold on V, so both sides normalize on the atlas on V; a
// chart of that atlas has its domain in V, hence in U, where the first
// restriction kept ω, and two families normalized on one atlas are equal when
// they agree on it.
var RestrictionCompose = restrictionComposeThm{family.Add(registry.ProofEntry{
	Name: "RestrictionCompose",
	Key:  "prop_58e04371c097d1b6",
	Reading: "Restriction retains whole components for every originally compatible chart " +
		"with domain in the open subset, including charts outside the original atlas. " +
		"OpenCompatibleChart identifies these with exactly the submanifold's compatible charts.",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀U V:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)", "U ∈ M.topology", "V ⊆ U"},
		Conclusion: "manifold_form_restrict(open_submanifold(M, U), " +
			"    V, " +
			"    manifold_form_restrict(M, U, ω)) = " +
			"manifold_form_restrict(M, V, ω)",
	},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			U, V *Expr[Set[A]],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			form, uOpen, inside Fact,
		) {
			type chart = Prod[Set[A], Fun2[A, Nat, Real]]
			type components = Fun3[chart, Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			manifold := a.Have(
				"M is a smooth manifold",
				"smooth_manifold_on(M)",
				By(form, FormManifold.At(M, k, ω)))
			nested := a.Have(
				"the open submanifold on V of the one on U is the open submanifold on V",
				"open_submanifold(open_submanifold(M, U), V) = open_submanifold(M, V)",
				By(manifold, uOpen, inside, smooth_manifold.NestedOpenSubmanifold.At(M, V, U)))
			agree := a.Have(
				"at a chart of the atlas on V, restricting to U keeps ω",
				Statement{
					Binders:    "∀c:prod(set(A), A → num → real).",
					Hypotheses: []string{"c ∈ open_submanifold(M, V).atlas"},
					Conclusion: "manifold_form_restrict(M, U, ω, c) = ω(c)",
				},
				Derive(func(b *Argument) {
					b.FixAs[chart]("c")
					inV := b.Assume()
					inU := b.Have(
						"the domain of c lies in V, inside U, so c is a chart of the atlas on U",
						"compatible_chart(M, c) ∧ fst(c) ⊆ U",
						inV.Simp(Fwd(smooth_manifold.OpenSubmanifoldDef), Fwd(smooth_manifold.ManifoldAtlasDef)),
						BySets(inV, inside))
					b.Show(
						"on the atlas on U the normalized family is ω",
						Simp(Fwd(RestrictDef)),
						By(inU, functions.NormalizeOnIn))
				}))
			restricted := a.TermAs[components]("manifold_form_restrict(M, U, ω)")
			atlasV := a.TermAs[Set[chart]]("open_submanifold(M, V).atlas")
			zero := a.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("«zero»")
			a.Show(
				"both sides normalize on the atlas on V, and there the restriction to U is ω",
				CalcEq(
					Leg(
						a.Term("normalize_on(open_submanifold(M, V).atlas, «zero», manifold_form_restrict(M, U, ω))"),
						"restricting the submanifold on U to V normalizes on the atlas on V",
						Simp(Fwd(RestrictDef), Fwd(nested)),
						Basic()),
					Leg(
						a.Term("normalize_on(open_submanifold(M, V).atlas, «zero», ω)"),
						"on the atlas on V the restriction to U is ω",
						By(agree, functions.NormalizeOnEqIff.At(atlasV, zero, restricted, ω))),
					FinalLeg(
						"that is the restriction to V",
						By(RestrictDef.At(M, V, ω))),
				))
		}),
})}

// RestrictionWhole — restricting a form to the whole space keeps it: the
// open submanifold on the whole space has every compatible chart in its
// atlas, so restriction keeps the form there, and puts zero at the other
// charts, where the form is zero already.
var RestrictionWhole = restrictionWholeThm{family.Add(registry.ProofEntry{
	Name: "RestrictionWhole",
	Key:  "prop_3436c23e42fa7da1",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"manifold_form_on(M, k, ω)"},
		Conclusion: "manifold_form_restrict(M, ⋃M.topology, ω) = ω",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		k *Expr[Nat],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		onManifold Fact,
	) {
		vanishes := a.Have(
			"ω vanishes at every chart that is not compatible",
			"∀c:prod(set(A), A → num → real). ¬compatible_chart(M, c) ⇒ ω(c) = «zero»",
			By(onManifold, FormVanishesOff))
		a.Show(
			"the atlas on the whole space is every compatible chart, and ω vanishes at the others",
			Simp(
				Fwd(RestrictDef),
				Fwd(smooth_manifold.WholeOpenSubmanifoldAtlas),
				Fwd(functions.NormalizeOnDef)),
			By(Normalized, vanishes))
	}),
})}

// RestrictionZero — restricting the zero family to a set U gives the zero
// family: restriction keeps a family on the charts of U and puts zero
// everywhere else, and the zero family is zero on those charts already.
var RestrictionZero = restrictionZeroThm{family.Add(registry.ProofEntry{
	Name: "RestrictionZero",
	Key:  "prop_2261d54fb876854d",
	Build: family.Theorem("∀M:manifold_ops(A). ∀U:set(A). "+
		"    manifold_form_restrict(M, U, «zero family») = «zero family»",
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			U *Expr[Set[A]],
		) {
			a.Show(
				"on the charts of U and off them alike, the restricted family is zero",
				Simp(Fwd(RestrictDef), Fwd(functions.NormalizeOnDef)),
				Basic())
		}),
})}

// RestrictionAtInnerChart — restricting a family to U keeps its component at
// every compatible chart whose domain lies in U: those are the charts of the
// open submanifold on U, where the restriction normalizes nothing away.
var RestrictionAtInnerChart = restrictionAtInnerChartThm{family.Add(registry.ProofEntry{
	Name: "RestrictionAtInnerChart",
	Key:  "prop_653977bbc7ec736a",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"compatible_chart(M, c)", "fst(c) ⊆ U"},
		Conclusion: "manifold_form_restrict(M, U, ω, c) = ω(c)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		U *Expr[Set[A]],
		ω *Expr[Fun[chart, euclideanForm]],
		c *Expr[chart],
		inner Fact,
	) {
		a.Show(
			"c is a chart of the open submanifold on U, where the restriction is ω",
			Simp(Fwd(RestrictDef), Fwd(smooth_manifold.OpenSubmanifoldDef), Fwd(functions.NormalizeOnDef)),
			By(inner))
	}),
})}

// RestrictionFromOpenSubmanifold — for V inside an open U, restricting a
// family to V from the open submanifold on U is restricting it to V from the
// manifold: the open submanifold V of the open submanifold U is the open
// submanifold V (smooth_manifold.NestedOpenSubmanifold), so the two
// restrictions keep the same charts.
var RestrictionFromOpenSubmanifold = restrictionFromOpenSubmanifoldThm{family.Add(registry.ProofEntry{
	Name: "RestrictionFromOpenSubmanifold",
	Key:  "prop_8aceea2be38dff18",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀U V:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"U ∈ M.topology", "V ⊆ U"},
		Conclusion: "manifold_form_restrict(open_submanifold(M, U), V, ω) = " +
			"manifold_form_restrict(M, V, ω)",
	}, func(
		a *Argument,
		manifold Fact,
		U, V *Expr[Set[A]],
		ω *Expr[Fun[chart, euclideanForm]],
		uOpen, inside Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		a.Show(
			"both restrictions normalize ω on the atlas of one open submanifold",
			By(manifold, uOpen, inside, RestrictDef, smooth_manifold.NestedOpenSubmanifold.At(M, V, U)))
	}),
})}

// OpenSubsetFormRestrict — a q-form on an open set U restricts to a q-form on
// every open V inside U: V is open in the open submanifold on U, where
// FormRestrict applies, and restricting from there is
// restricting from the manifold.
var OpenSubsetFormRestrict = openSubsetFormRestrictThm{family.Add(registry.ProofEntry{
	Name: "OpenSubsetFormRestrict",
	Key:  "prop_5b83bd973b26f419",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀q:num. " +
			"∀U V:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"V ∈ M.topology",
			"V ⊆ U",
			"manifold_form_on(open_submanifold(M, U), q, ω)",
		},
		Conclusion: "manifold_form_on(open_submanifold(M, V), q, manifold_form_restrict(M, V, ω))",
	}, func(
		a *Argument,
		manifold Fact,
		q *Expr[Nat],
		U, V *Expr[Set[A]],
		ω *Expr[Fun[chart, euclideanForm]],
		uOpen, vOpen, inside, form Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		subU := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
		openInU := a.Have(
			"V is open in the open submanifold on U",
			"V ∈ open_submanifold(M, U).topology",
			By(
				uOpen,
				vOpen,
				inside,
				smooth_manifold.OpenSubmanifoldDef.At(M, U),
				smooth_manifold.SmoothManifoldTopology.Read(manifold),
				topological_space.OpenInOpenSubtopology.At(a.TermAs[Set[Set[A]]]("M.topology"), U, V)))
		a.Show(
			"restrict there, then read the open submanifold V of U and the restriction from M",
			By(
				Normalized,
				manifold,
				uOpen,
				inside,
				form,
				openInU,
				FormRestrict.At(subU, q, V, ω),
				smooth_manifold.NestedOpenSubmanifold.At(M, V, U),
				At(RestrictionFromOpenSubmanifold, M, U, V, ω)))
	}),
})}

// FormAtShrunkChart — a form read at a compatible chart cut down to a smaller
// domain is the form read at the chart itself, on the image of the smaller
// domain: the transition between the two charts is the identity there, and the
// pullback of a form along the identity is the form.
var FormAtShrunkChart = formAtShrunkChartThm{family.Add(registry.ProofEntry{
	Name: "FormAtShrunkChart",
	Key:  "prop_cfd56f5a9e59bfb8",
	Build: family.Theorem(Statement{
		Binders: "∀N:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀X:set(A).",
		Hypotheses: []string{
			"manifold_form_on(N, k, ω)",
			"compatible_chart(N, c)",
			"compatible_chart(N, (fst(c) ∩ X, snd(c)))",
		},
		Conclusion: "ω((fst(c) ∩ X, snd(c))) = " +
			"normalize_on(image(snd(c), fst(c) ∩ X), λP:(num → num → real). &0, ω(c))",
	}, func(
		a *Argument,
		N *Expr[smooth_manifold.ManifoldOps[A]],
		k *Expr[Nat],
		ω *Expr[Fun[chart, euclideanForm]],
		c *Expr[chart],
		X *Expr[Set[A]],
		form, compatible, shrunk Fact,
	) {
		domain := a.TermAs[Set[A]]("fst(c)")
		coordinate := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
		cutDomain := a.TermAs[Set[A]]("fst(c) ∩ X")
		cutImage := a.TermAs[Set[point]]("image(snd(c), fst(c) ∩ X)")
		cutForm := a.TermAs[euclideanForm]("ω((fst(c) ∩ X, snd(c)))")
		n := a.TermAs[Nat]("N.dim")
		clauses := a.Conjuncts(
			a.Unfolded(form, FormOnDef),
			"N is a smooth manifold",
			"ω is a k-form at each compatible chart",
			"ω vanishes at the other charts",
			"ω at two compatible charts agrees on their overlap through the transition")
		overlap := a.Have(
			"the overlap of c with its cut is the cut domain",
			"fst(c) ∩ fst((fst(c) ∩ X, snd(c))) = fst(c) ∩ X",
			BySets(pairs.Fst.At(cutDomain, coordinate)))
		transition := a.Have(
			"on the cut image, ω at c is the pullback of ω at the cut through the transition",
			"normalize_on(image(snd(c), fst(c) ∩ X), λP:(num → num → real). &0, ω(c)) = "+
				"vec_form_pullback⟨N.dim, N.dim⟩(image(snd(c), fst(c) ∩ X), "+
				"    k, "+
				"    snd(c) ∘ inverse_on(fst(c), snd(c)), "+
				"    ω((fst(c) ∩ X, snd(c))))",
			By(
				compatible,
				shrunk,
				overlap,
				clauses[3].At(c, a.Term("(fst(c) ∩ X, snd(c))")),
				pairs.Snd.At(cutDomain, coordinate)))
		cutIsForm := a.Have(
			"ω at the cut is a k-form on the cut image",
			"vec_form_on⟨N.dim⟩(image(snd(c), fst(c) ∩ X), k, ω((fst(c) ∩ X, snd(c))))",
			By(
				shrunk,
				clauses[1].At(a.Term("(fst(c) ∩ X, snd(c))")),
				pairs.Fst.At(cutDomain, coordinate),
				pairs.Snd.At(cutDomain, coordinate)))
		identity := a.Have(
			"the transition from c to its cut is the identity on the cut image",
			"∀y:(num → real). y ∈ image(snd(c), fst(c) ∩ X) ⇒ (snd(c) ∘ inverse_on(fst(c), snd(c)))(y) = y",
			Derive(func(b *Argument) {
				y := b.FixAs[point]("y")
				inCut := b.Assume()
				inImage := b.Have(
					"y is the coordinate of a point of the domain of c",
					"y ∈ image(snd(c), fst(c))",
					BySets(inCut))
				b.Show(
					"and snd(c) recovers it from its preimage",
					By(inImage, functions.InverseOnRight.At(domain, coordinate, y), functions.ComposeApply))
			}))
		a.Show(
			"the pullback along the identity is ω at the cut, and normalizing twice is normalizing once",
			By(
				identity,
				transition,
				cutIsForm,
				vec_form.FormOnDef.At(n, k, cutImage, cutForm),
				set_order.SubsetRefl.At(cutImage),
				At(vec_form.PullbackRestrict,
					n,
					n,
					k,
					cutImage,
					cutImage,
					a.Term("snd(c) ∘ inverse_on(fst(c), snd(c))"),
					a.Term("λx:(num → real). x"),
					cutForm),
				vec_form.PullbackIdentity.At(n, k, cutImage, cutForm),
				functions.NormalizeOnIdempotent.At(
					cutImage,
					a.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λP:(num → num → real). &0"),
					a.TermAs[euclideanForm]("ω(c)"))))
	}),
})}
