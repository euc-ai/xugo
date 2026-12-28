package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// LiteralTappedOfExplicit — a literal value determined by an explicit tap
// with a finite alphabet on its witnessing leg is tapped at every lower depth.
// The one leg carrying the number label determines every additive image.
var LiteralTappedOfExplicit = literalTappedOfExplicitThm{family.Add(registry.ProofEntry{
	Name: "LiteralTappedOfExplicit",
	Key:  "prop_f33f9ca9154940f5",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀d:num. " +
			"∀I:prod(real, real). " +
			"∀v:(D → (num → num) → num → int). " +
			"∀a:real. " +
			"∀g:(D → (num → num) → num). " +
			"∀b:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"fst(I) < snd(I)",
			"a ≤ b",
			"{i:D | «explicit»(i)} ∈ U",
		},
		Conclusion: "literal_tapped(U, K, ν, p, C, d, I, v, a)",
		Abbrev: Abbrev{
			{Name: "finite leg", Text: "λL:field_ops(A). " +
				"λB:cone_context(A). " +
				"λq:((num → num) → num). " +
				"λs:real. " +
				"∃j:num. " +
				"    j < B.legs ∧ " +
				"    B.site(j) = depth_site(s) ∧ " +
				"    (∀x:(num → num). ∀y:(num → num → num). " +
				"        x ∈ cone_assignments(B) ∧ B.body(x).coeff(y) ≠ L.zero ⇒ y(j) = number_label(q(x))) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(B) ⇒ finite(B.body(x).labels(j)))"},
			{Name: "explicit", Text: "λi:D. " +
				"    cone_type(C(i), I, g(i)) ∧ " +
				"    «finite leg»(K(i), C(i), g(i), b) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ∧ g(i, x) = g(i, y) ⇒ " +
				"        v(i, x) = v(i, y))"},
			{Name: "value", Text: "λx:(num → num). φ(v(x))"},
			{Name: "label", Text: "λx:(num → num). number_label(g(x))"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(a))"},
			{Name: "common", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), C(i))} ∩ " +
				"{i:D | «explicit»(i)} ∩ " +
				"{i:D | literal_additive(d, X(i), φ(i))}"},
			{Name: "admissible", Text: "λi:D. probe_argument(C(i), X(i), I, literal_image(φ, v, i))"},
			{Name: "supplied", Text: "λi:D. " +
				"    probe_supplied(K(i), ν(i), p(i), C(i), «tap»(i), literal_image(φ, v, i))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		read := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀C:cone_context(A). " +
				"∀d:num. " +
				"∀I:prod(real, real). " +
				"∀v:((num → num) → num → int). " +
				"∀a:real. " +
				"∀g:((num → num) → num). " +
				"∀b:real. " +
				"∀X:group_ops(num). " +
				"∀φ:((num → int) → num).",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"cone_context_on(K, ν, C)",
				"fst(I) < snd(I)",
				"a ≤ b",
				"cone_type(C, I, g)",
				"«finite leg»(K, C, g, b)",
				"∀x y:(num → num). x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ∧ g(x) = g(y) ⇒ v(x) = v(y)",
				"literal_additive(d, X, φ)",
			},
			Conclusion: "probe_argument(C, X, I, «value») ∧ " +
				"probe_supplied(K, ν, p, C, probe_tap(K, X, I, depth_site(a)), «value»)",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			d *Expr[Nat],
			I *Expr[Prod[Real, Real]],
			v *Arrow2[Fun[Nat, Nat], Nat, Int],
			a *Expr[Real],
			g *Arrow[Fun[Nat, Nat], Nat],
			b *Expr[Real],
			X *Expr[GroupOps[Nat]],
			φ *Arrow[Fun[Nat, Int], Nat],
			functional, context, positive, lower, typed, tapped, determines, additive Fact,
		) {
			j, leg := arg.UnpackAs[Nat](tapped, "j")
			parts := arg.Conjuncts(
				leg,
				"The tap is a leg of C",
				"It stands at depth b",
				"Its supported words carry the number label",
				"Its alphabet is finite on assignments")
			difference := arg.Have(
				"The displacement from the leg is vertical",
				"(λk:num. depth_site(a, k) - C.site(j, k)) = depth_site(a - b)",
				parts[1].Rw(),
				Funext(),
				Derive(func(c *Argument) {
					c.FixAs[Nat]("k")
					c.Show(
						"Only the second coordinate varies",
						ByArith(plane_sector.DepthSiteDef))
				}))
			nonpositive := arg.Have(
				"Every slope reads the same nonpositive displacement",
				"∀s:real. dot⟨2⟩(real_add, real_mul, depth_site(a - b), slope_direction(s)) ≤ &0",
				Derive(func(c *Argument) {
					c.FixAs[Real]("s")
					c.Show(
						"Read both coordinates",
						Simp(
							Fwd(finite_polyhedra.PlaneDotCoordinates),
							Fwd(plane_sector.DepthSiteDef),
							Fwd(plane_sector.SlopeDirectionDef)),
						ByArith(lower))
				}))
			rear := arg.Have(
				"The target lies in the rear cone from this leg",
				"(λk:num. depth_site(a, k) - C.site(j, k)) ∈ sector_rear_cone(I)",
				difference.Rw(),
				Unfold(plane_sector.SectorRearConeDef),
				BySets(nonpositive, plane_sector.DepthSiteInPlane))
			local := arg.Unfolded(typed, cone_context.ConeTypeDef)
			group := arg.Conjuncts(
				arg.Unfolded(additive, LiteralAdditiveDef),
				"The group is abelian",
				"Its carrier is finite",
				"Every image lies in the carrier",
				"The map is additive",
				"The first d coordinates suffice")
			rangeIn := arg.Have(
				"Every assignment maps into the group",
				"∀x:(num → num). x ∈ cone_assignments(C) ⇒ «value»(x) ∈ X.carrier",
				By(group[2]))
			argument := arg.Have(
				"The typed tap determines the additive image on the sector",
				"probe_argument(C, X, I, «value»)",
				Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
				SplitConj(
					Case(
						"Sector agreement fixes the literal value",
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Nat]]("x")
							y := c.FixAs[Fun[Nat, Nat]]("y")
							c.Show(
								"Apply the same map to equal values",
								By(c.Assume(), local.At(x, y), determines.At(x, y)))
						})),
					Case(
						"The image lies in the target group",
						By(rangeIn))))
			location := arg.Have(
				"Use the one tap leg as the source",
				"∀r:num. r ∈ {j} ⇒ j < C.legs ∧ (λk:num. depth_site(a, k) - C.site(j, k)) ∈ sector_rear_cone(I)",
				By(parts[0], rear))
			words := arg.Have(
				"Every supported word carries the prescribed label",
				Statement{
					Binders:    "∀r:num. ∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{"r ∈ {j}", "x ∈ cone_assignments(C)", "C.body(x).coeff(y) ≠ K.zero"},
					Conclusion: "y(j) = «label»(x)",
				},
				By(parts[2]))
			alphabet := arg.Have(
				"The source alphabet is finite at every assignment",
				"∀r:num. ∀x:(num → num). r ∈ {j} ∧ x ∈ cone_assignments(C) ⇒ finite(C.body(x).labels(j))",
				By(parts[3]))
			labels := arg.Have(
				"The number label inherits the sector type",
				Statement{
					Binders: "∀r:num. ∀x y:(num → num).",
					Hypotheses: []string{
						"r ∈ {j}",
						"x ∈ cone_assignments(C)",
						"y ∈ cone_assignments(C)",
						"∀i:num. i < C.arity ∧ sector_within(C.sector(i), I) ⇒ x(i) = y(i)",
					},
					Conclusion: "«label»(x) = «label»(y)",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("r")
					x := c.FixAs[Fun[Nat, Nat]]("x")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					c.Show(
						"Agreement on the sector fixes g and hence its number label",
						By(c.Assume(), local.At(x, y)))
				}))
			recover := arg.Have(
				"The singleton label determines every additive image",
				Statement{
					Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(C)",
						"y ∈ cone_assignments(C)",
						"∀r:num. r ∈ {j} ⇒ «label»(x) = «label»(y)",
					},
					Conclusion: "«value»(x) = «value»(y)",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[Fun[Nat, Nat]]("x")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					pair := c.Conjuncts(
						c.Assume(),
						"The first assignment",
						"The second assignment",
						"The readings agree on the singleton")
					same := c.Have(
						"Read and decode the number at j",
						"g(x) = g(y)",
						By(
							pair[2].At(j),
							set_basic.InSing.At(j, j),
							site_tensor.NumberLabelInjective.At(g.Apply(x), g.Apply(y))))
					c.Show(
						"The literal values agree before applying the map",
						By(Normalized, pair[0], pair[1], same, determines.At(x, y)))
				}))
			supply := arg.Have(
				"Read the image for free from the singleton leg",
				"probe_supplied(K, ν, p, C, probe_tap(K, X, I, depth_site(a)), «value»)",
				By(
					functional,
					context,
					group[0],
					group[1],
					positive,
					location,
					words,
					alphabet,
					labels,
					recover,
					rangeIn,
					plane_sector.DepthSiteInPlane.At(a),
					finite_set.FiniteSing.At(j),
					probe_limit.ProbeTapFunctionFree.At(K, ν, p, X, I, C,
						arg.TermAs[Set[Nat]]("{j}"),
						arg.TermAs[Fun[Nat, Nat]]("λr:num. j"),
						arg.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("λr:num. «label»"),
						arg.TermAs[Fun[Fun[Nat, Nat], Nat]]("«value»"),
						arg.TermAs[Fun[Nat, Real]]("depth_site(a)"))))
			arg.Show(
				"The image is both admissible and supplied",
				By(argument, supply))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			d *Expr[Nat],
			I *Expr[Prod[Real, Real]],
			v *Expr[Fun3[D, Fun[Nat, Nat], Nat, Int]],
			a *Expr[Real],
			g *Arrow2[D, Fun[Nat, Nat], Nat],
			b *Expr[Real],
			system, context, positive, lower, explicit Fact,
		) {
			base := arg.Conjuncts(
				arg.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"They admit an unbounded scale",
				"Functionals exist on a large set")
			laws := arg.Unfolded(base[0], ultrafilter.UltraOnDef)
			contexts := arg.Unfolded(context, probe_limit.ProbeLimitContextDef)
			images := arg.Have(
				"Each additive image is admissible and tapped in the limit",
				Statement{
					Binders:    "∀X:(D → group_ops(num)). ∀φ:(D → (num → int) → num).",
					Hypotheses: []string{"{i:D | literal_additive(d, X(i), φ(i))} ∈ U"},
					Conclusion: "probe_limit_argument(U, C, X, λi:D. I, literal_image(φ, v)) ∧ " +
						"probe_limit_supplied(U, K, ν, p, C, «tap», literal_image(φ, v))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Fun[D, GroupOps[Nat]]]("X")
					c.FixAs[Fun2[D, Fun[Nat, Int], Nat]]("φ")
					additive := c.Assume()
					common := c.Have(
						"Intersect the four sets of good indices",
						"«common» ∈ U",
						By(base[2], contexts, explicit, additive, laws))
					pointwise := c.Have(
						"On their intersection the image is admissible and supplied",
						Statement{
							Binders: "∀i:D.",
							Hypotheses: []string{
								"tensor_functional(K(i), ν(i), p(i))",
								"cone_context_on(K(i), ν(i), C(i))",
								"«explicit»(i)",
								"literal_additive(d, X(i), φ(i))",
							},
							Conclusion: "«admissible»(i) ∧ «supplied»(i)",
						},
						Derive(func(e *Argument) {
							i := e.FixAs[D]("i")
							data := e.Assume()
							e.Show(
								"Use the tap of g at this index",
								Simp(Fwd(LiteralImageDef)),
								By(
									data,
									positive,
									lower,
									At(
										read,
										K.Apply(i),
										e.TermAs[Fun[A, Real]]("ν(i)"),
										e.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										C.Apply(i),
										d,
										I,
										e.TermAs[Fun2[Fun[Nat, Nat], Nat, Int]]("v(i)"),
										a,
										e.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(i)"),
										b,
										e.TermAs[GroupOps[Nat]]("X(i)"),
										e.TermAs[Fun[Fun[Nat, Int], Nat]]("φ(i)"))))
						}))
					valid := c.Have(
						"The image is admissible on the common set",
						"«common» ⊆ {i:D | «admissible»(i)}",
						BySets(pointwise))
					tapped := c.Have(
						"The tap is supplied there too",
						"«common» ⊆ {i:D | «supplied»(i)}",
						BySets(pointwise))
					large := c.Have(
						"Supply holds on a large set",
						"{i:D | «supplied»(i)} ∈ U",
						By(laws, common, tapped))
					c.Show(
						"Pass both properties to the limit",
						SplitConj(Case(
							"Admissibility is a large-set condition",
							Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
							By(laws, common, valid)),
							Case(
								"Pointwise supply suffices",
								By(
									base[0],
									large,
									probe_limit.ProbeLimitPointwiseSupplied.At(
										U,
										K,
										ν,
										p,
										C,
										c.TermAs[Fun[D, ConeProbe[A]]]("«tap»"),
										c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("literal_image(φ, v)"))))))
				}))
			arg.Show(
				"The sector and all additive images meet the literal tap conditions",
				By(positive, images, LiteralTappedDef.At(U, K, ν, p, C, d, I, v, a)))
		})
	}),
})}
