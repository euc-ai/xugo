// form_sheaf.go — the differential forms as a sheaf of cochain complexes on
// the site of the open sets of a manifold: a form on an open set is a form of
// the open submanifold there, restriction keeps its components at the charts
// inside the smaller set and commutes with the exterior derivative, so closed
// forms restrict to closed forms, and forms that agree on overlaps glue
// through the charts lying in members of a cover.

package de_rham_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/registry"
)

// DeRhamSheafCochainComplex — over an open set W the de Rham sheaf is a
// cochain complex: it is the de Rham complex of the open submanifold on W,
// which is smooth.
var DeRhamSheafCochainComplex = deRhamSheafCochainComplexThm{family.Add(registry.ProofEntry{
	Name: "DeRhamSheafCochainComplex",
	Key:  "prop_a8bd88da35f1d32d",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀W:set(A).",
		Hypotheses: []string{"W ∈ M.topology"},
		Conclusion: "cochain_complex(real_ring, de_rham_sheaf(M, W))",
	}, func(a *Argument, manifold Fact, W *Expr[Set[A]], open Fact) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		a.Show(
			"the open submanifold on W is smooth, so its de Rham complex is a cochain complex",
			By(
				Normalized,
				manifold,
				open,
				DeRhamSheafDef,
				smooth_manifold.OpenSubmanifold.At(M, W),
				de_rham.Complex.At(a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W)"))))
	}),
})}

// FormSheaf — on the open sets of a smooth manifold the q-forms of the open
// submanifolds, restricted along inclusions, are a sheaf. Restriction maps forms
// to forms, keeps a form on its own set and composes. For a cover 𝒱 of an open U
// the compatible charts lying in members of 𝒱 are an atlas of the open
// submanifold U with its compatible charts (smooth_manifold.AtlasSubcover), so
// a form on U is determined by its components there (differential_form.FormExt)
// and components given there that agree on overlaps extend to one form
// (differential_form.FormAtlasExtension). Pieces on the members agree on a chart
// inside two members, being one form on their intersection, and the overlap
// equation between charts in two members passes through the chart restricted to
// the common domain, which lies in both.
var FormSheaf = formSheafThm{family.Add(registry.ProofEntry{
	Name: "FormSheaf",
	Key:  "prop_37ee65b7c07529b1",
	Build: family.Sections(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀q:num.",
		Conclusion: "sheaf(M.topology, " +
			"    λU:set(A). " +
			"        {ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | " +
			"            manifold_form_on(open_submanifold(M, U), q, ω)}, " +
			"    λU V:set(A). manifold_form_restrict(M, V))",
		Abbrev: Abbrev{
			{Name: "coverCharts", Text: "{c:prod(set(A), A → num → real) | " +
				"    compatible_chart(M, c) ∧ (∃W:set(A). W ∈ 𝒱 ∧ fst(c) ⊆ W)}"},
			{Name: "coverManifold", Text: "mk_manifold(M.dim, subtopology(M.topology, U), «coverCharts»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {

		coverAtlas := ctx.Lemma(Statement{
			Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A). ∀𝒱:set(set(A)).",
			Hypotheses: []string{"U ∈ M.topology", "𝒱 ⊆ M.topology", "⋃𝒱 = U"},
			Conclusion: "smooth_manifold_on(«coverManifold») ∧ " +
				"(∀k:num. ∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
				"    manifold_form_on(«coverManifold», k, ω) ⇔ manifold_form_on(open_submanifold(M, U), k, ω))",
		}, func(
			a *Argument,
			manifold Fact,
			U *Expr[Set[A]],
			𝒱 *Expr[Set[Set[A]]],
			uOpen, coverOpen, covers Fact,
		) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			subU := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
			N := a.TermAs[smooth_manifold.ManifoldOps[A]]("«coverManifold»")
			atlas := smooth_manifold.SmoothManifoldAtlas.Read(manifold)
			local := a.Have(
				"each point of U lies in a compatible chart inside a member of the cover",
				Statement{
					Binders:    "∀x:A.",
					Hypotheses: []string{"x ∈ U"},
					Conclusion: "∃e:prod(set(A), A → num → real). " +
						"    compatible_chart(M, e) ∧ (∃W:set(A). W ∈ 𝒱 ∧ fst(e) ⊆ W) ∧ x ∈ fst(e)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					inU := b.Assume()
					W, inW := b.ObtainAs[Set[A]](
						"x lies in a member W of the cover",
						"∃W:set(A). W ∈ 𝒱 ∧ x ∈ W",
						BySets(covers, inU))
					inSpace := b.Have(
						"so x is a point of the manifold",
						"x ∈ ⋃M.topology",
						BySets(uOpen, inU))
					c, around := b.ObtainAs[chart](
						"a compatible chart c is defined at x",
						"∃c:prod(set(A), A → num → real). compatible_chart(M, c) ∧ x ∈ fst(c)",
						By(atlas, inSpace, smooth_manifold.CompatibleChartAround.At(M, x)))
					cDomain := b.TermAs[Set[A]]("fst(c)")
					wOpen := b.Have(
						"W is open",
						"W ∈ M.topology",
						BySets(coverOpen, inW))
					shrunk := b.TermAs[Set[A]]("fst(c) ∩ W")
					restricted := b.Have(
						"c cut down to W is compatible",
						"compatible_chart(M, (fst(c) ∩ W, snd(c)))",
						By(manifold, around, wOpen, At(smooth_manifold.CompatibleChartCut, M, c, W)))
					inShrunk := b.Have(
						"x lies in that set",
						"x ∈ fst(c) ∩ W",
						BySets(inW, around))
					b.Take(b.TermAs[chart]("(fst(c) ∩ W, snd(c))"))
					b.Show(
						"it lies in W and is defined at x",
						By(
							restricted,
							inW,
							inShrunk,
							pairs.Fst.At(shrunk, b.TermAs[Fun2[A, Nat, Real]]("snd(c)")),
							set_order.InterSubset.At(W, cDomain)))
				}))
			domains := a.Have(
				"the domains of those charts cover U",
				"⋃image(fst, «coverCharts») = U",
				BySets(local, covers))
			subSmooth := a.Have(
				"the open submanifold on U is smooth",
				"smooth_manifold_on(open_submanifold(M, U))",
				By(manifold, uOpen, smooth_manifold.OpenSubmanifold.At(M, U)))
			inAtlas := a.Have(
				"those charts are charts of the open submanifold on U",
				"«coverCharts» ⊆ open_submanifold(M, U).atlas",
				Simp(Fwd(smooth_manifold.OpenSubmanifoldDef)),
				BySets(covers))
			spans := a.Have(
				"and their domains cover it",
				"⋃image(fst, «coverCharts») = ⋃open_submanifold(M, U).topology",
				Simp(Fwd(smooth_manifold.OpenSubmanifoldDef)),
				By(domains, uOpen, topological_space.SubtopologySpaceOfOpen.At(T, U)))
			subcover := a.Have(
				"so they are a smooth atlas of it with its compatible charts",
				"smooth_atlas⟨M.dim⟩(subtopology(M.topology, U), «coverCharts») ∧ "+
					"{c:prod(set(A), A → num → real) | compatible_chart(«coverManifold», c)} = "+
					"{c:prod(set(A), A → num → real) | compatible_chart(open_submanifold(M, U), c)}",
				By(
					subSmooth,
					inAtlas,
					spans,
					smooth_manifold.SmoothManifoldAtlas.At(subU),
					smooth_manifold.AtlasSubcover.At(subU, a.TermAs[Set[chart]]("«coverCharts»"))))
			coverSmooth := a.Have(
				"the cover manifold is the open submanifold on U with a smaller atlas, so it is smooth",
				"smooth_manifold_on(«coverManifold»)",
				By(subSmooth, subcover, smooth_manifold.SmoothManifoldOn, smooth_manifold.OpenSubmanifoldDef))
			sameCharts := a.Have(
				"and it has the compatible charts of the open submanifold on U",
				"∀c:prod(set(A), A → num → real). "+
					"    compatible_chart(«coverManifold», c) ⇔ compatible_chart(open_submanifold(M, U), c)",
				BySets(subcover))
			a.Show(
				"one dimension and the same compatible charts give the same forms",
				By(
					coverSmooth,
					subSmooth,
					sameCharts,
					smooth_manifold.OpenSubmanifoldDef.At(M, U),
					At(de_rham.DeRhamComplexChartInvariant, subU, N)))
		})

		glue := ctx.Lemma(Statement{
			Binders: "∀M:smooth_manifold_on(A). " +
				"∀q:num. " +
				"∀U:set(A). " +
				"∀𝒱:set(set(A)). " +
				"∀g:(set(A) → prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"U ∈ M.topology",
				"𝒱 ⊆ M.topology",
				"⋃𝒱 = U",
				"∀W:set(A). W ∈ 𝒱 ⇒ manifold_form_on(open_submanifold(M, W), q, g(W))",
				"∀W₁ W₂:set(A). " +
					"    W₁ ∈ 𝒱 ∧ W₂ ∈ 𝒱 ⇒ " +
					"    manifold_form_restrict(M, W₁ ∩ W₂, g(W₁)) = manifold_form_restrict(M, W₁ ∩ W₂, g(W₂))",
			},
			Conclusion: "∃s:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
				"    manifold_form_on(open_submanifold(M, U), q, s) ∧ " +
				"    (∀W:set(A). W ∈ 𝒱 ⇒ manifold_form_restrict(M, W, s) = g(W))",
		}, func(
			a *Argument,
			manifold Fact,
			q *Expr[Nat],
			U *Expr[Set[A]],
			𝒱 *Expr[Set[Set[A]]],
			g *Arrow[Set[A], manifoldForm],
			uOpen, coverOpen, covers, pieces, overlaps Fact,
		) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			n := a.TermAs[Nat]("M.dim")
			N := a.TermAs[smooth_manifold.ManifoldOps[A]]("«coverManifold»")
			atlas := smooth_manifold.SmoothManifoldAtlas.Read(manifold)
			zero := a.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λP:(num → num → real). &0")
			consistent := a.Have(
				"at a chart inside two members the two pieces agree",
				Statement{
					Binders: "∀c:prod(set(A), A → num → real). ∀W₁ W₂:set(A).",
					Hypotheses: []string{
						"compatible_chart(M, c)",
						"W₁ ∈ 𝒱",
						"W₂ ∈ 𝒱",
						"fst(c) ⊆ W₁",
						"fst(c) ⊆ W₂",
					},
					Conclusion: "g(W₁, c) = g(W₂, c)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[chart]("c")
					W1 := b.FixAs[Set[A]]("W₁")
					W2 := b.FixAs[Set[A]]("W₂")
					given := b.Assume()
					both := b.TermAs[Set[A]]("W₁ ∩ W₂")
					b.Show(
						"both are their restrictions to W₁ ∩ W₂, read at c",
						By(
							given,
							overlaps.At(W1, W2),
							At(differential_form.RestrictionAtInnerChart, M, both, g.Apply(W1), c),
							At(differential_form.RestrictionAtInnerChart, M, both, g.Apply(W2), c),
							set_order.SubsetInter.At(b.TermAs[Set[A]]("fst(c)"), W1, W2)))
				}))
			h, hDef := a.LetAs[manifoldForm](
				"h",
				"λc:prod(set(A), A → num → real). g(εW:set(A). W ∈ 𝒱 ∧ fst(c) ⊆ W, c)")
			chosen := a.Have(
				"at a compatible chart inside a member W, h reads the piece on W",
				Statement{
					Binders:    "∀c:prod(set(A), A → num → real). ∀W:set(A).",
					Hypotheses: []string{"compatible_chart(M, c)", "W ∈ 𝒱", "fst(c) ⊆ W"},
					Conclusion: "h(c) = g(W, c)",
				},
				By(consistent, hDef))
			cover := a.Conjuncts(
				GroupPremises(manifold, uOpen, coverOpen, covers, At(coverAtlas, M, U, 𝒱)),
				"the cover manifold is smooth",
				"its forms are those of the open submanifold on U")
			components := a.Have(
				"at a compatible chart inside a member, h is a q-form on the chart image",
				Statement{
					Binders:    "∀c:prod(set(A), A → num → real).",
					Hypotheses: []string{"compatible_chart(M, c)", "∃W:set(A). W ∈ 𝒱 ∧ fst(c) ⊆ W"},
					Conclusion: "vec_form_on⟨M.dim⟩(image(snd(c), fst(c)), q, h(c))",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[chart]("c")
					given := b.Assume()
					parts := b.Conjuncts(
						given,
						"c is compatible",
						"c lies inside a member of the cover")
					W, inside := b.UnpackAs[Set[A]](parts[1], "W")
					wOpen := b.Have(
						"W is open",
						"W ∈ M.topology",
						BySets(coverOpen, inside))
					cInW := b.Have(
						"c is a chart of the open submanifold on W",
						"compatible_chart(open_submanifold(M, W), c)",
						By(atlas, parts[0], wOpen, inside, smooth_manifold.OpenCompatibleChart.At(M, W, c)))
					piece := b.Have(
						"the piece on W has a q-form there",
						"vec_form_on⟨M.dim⟩(image(snd(c), fst(c)), q, g(W, c))",
						By(
							pieces.At(W),
							inside,
							cInW,
							differential_form.FormOnDef.At(
								b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W)"), q, g.Apply(W)),
							smooth_manifold.OpenSubmanifoldDef.At(M, W)))
					b.Show(
						"and h(c) is that component",
						By(Normalized, parts[0], inside, piece, chosen.At(c, W)))
				}))
			overlapEq := a.Have(
				"on the overlap of two such charts, h of the one is h of the other pulled back",
				Statement{
					Binders: "∀c d:prod(set(A), A → num → real).",
					Hypotheses: []string{
						"compatible_chart(M, c)",
						"compatible_chart(M, d)",
						"∃W:set(A). W ∈ 𝒱 ∧ fst(c) ⊆ W",
						"∃W:set(A). W ∈ 𝒱 ∧ fst(d) ⊆ W",
					},
					Conclusion: "normalize_on(image(snd(c), fst(c) ∩ fst(d)), λP:(num → num → real). &0, h(c)) = " +
						"vec_form_pullback⟨M.dim, M.dim⟩(image(snd(c), fst(c) ∩ fst(d)), " +
						"    q, " +
						"    snd(d) ∘ inverse_on(fst(c), snd(c)), " +
						"    h(d))",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[chart]("c")
					d := b.FixAs[chart]("d")
					given := b.Assume()
					parts := b.Conjuncts(
						given,
						"c is compatible",
						"d is compatible",
						"c lies inside a member",
						"d lies inside a member")
					W1, cInside := b.UnpackAs[Set[A]](parts[2], "W₁")
					W2, dInside := b.UnpackAs[Set[A]](parts[3], "W₂")
					overlap := b.TermAs[Set[point]]("image(snd(c), fst(c) ∩ fst(d))")
					toD := b.VecFunAt[Real](n, n, "snd(d) ∘ inverse_on(fst(c), snd(c))")
					e, eDef := b.LetAs[chart]("e", "(fst(c) ∩ fst(d), snd(c))")
					eParts := b.Have(
						"e is c on the common domain of c and d",
						"fst(e) = fst(c) ∩ fst(d) ∧ snd(e) = snd(c)",
						By(eDef, pairs.Fst, pairs.Snd))
					commonOpen := b.Have(
						"the common domain is open",
						"fst(c) ∩ fst(d) ∈ M.topology",
						By(
							parts[0],
							parts[1],
							smooth_manifold.CompatibleChartIsChart.At(M, c),
							smooth_manifold.CompatibleChartIsChart.At(M, d),
							smooth_manifold.ChartDomainOpen.At(n, T, c),
							smooth_manifold.ChartDomainOpen.At(n, T, d),
							smooth_manifold.SmoothManifoldTopology.Read(manifold),
							topological_space.InterOpen.At(T, b.TermAs[Set[A]]("fst(c)"), b.TermAs[Set[A]]("fst(d)"))))
					eCompatible := b.Have(
						"so e is a compatible chart",
						"compatible_chart(M, e)",
						By(
							Normalized,
							atlas,
							eDef,
							parts[0],
							commonOpen,
							set_order.InterSubset.At(b.TermAs[Set[A]]("fst(c)"), b.TermAs[Set[A]]("fst(d)")),
							smooth_manifold.CompatibleChartRestrict.At(M, c, b.TermAs[Set[A]]("fst(c) ∩ fst(d)"))))
					placed := b.Have(
						"W₁ and W₂ are open and both contain the domain of e",
						"W₁ ∈ M.topology ∧ W₂ ∈ M.topology ∧ fst(e) ⊆ W₁ ∧ fst(e) ⊆ W₂",
						BySets(coverOpen, eParts, cInside, dInside))
					inPieces := b.Have(
						"c and e are charts of the open submanifold on W₁, e and d of that on W₂",
						"compatible_chart(open_submanifold(M, W₁), c) ∧ "+
							"compatible_chart(open_submanifold(M, W₁), e) ∧ "+
							"compatible_chart(open_submanifold(M, W₂), e) ∧ "+
							"compatible_chart(open_submanifold(M, W₂), d)",
						By(
							atlas,
							parts[0],
							parts[1],
							eCompatible,
							cInside,
							dInside,
							placed,
							smooth_manifold.OpenCompatibleChart.At(M, W1, c),
							smooth_manifold.OpenCompatibleChart.At(M, W1, e),
							smooth_manifold.OpenCompatibleChart.At(M, W2, e),
							smooth_manifold.OpenCompatibleChart.At(M, W2, d)))
					subW1 := b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W₁)")
					subW2 := b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W₂)")
					pieceEquations := b.Have(
						"the overlap equation of the piece on W₁ from c to e, that of "+
							"the piece on W₂ from e to d, and the component of the latter at d",
						"normalize_on(image(snd(c), fst(c) ∩ fst(e)), λP:(num → num → real). &0, g(W₁, c)) = "+
							"vec_form_pullback⟨M.dim, M.dim⟩(image(snd(c), fst(c) ∩ fst(e)), "+
							"    q, "+
							"    snd(e) ∘ inverse_on(fst(c), snd(c)), "+
							"    g(W₁, e)) ∧ "+
							"normalize_on(image(snd(e), fst(e) ∩ fst(d)), λP:(num → num → real). &0, g(W₂, e)) = "+
							"vec_form_pullback⟨M.dim, M.dim⟩(image(snd(e), fst(e) ∩ fst(d)), "+
							"    q, "+
							"    snd(d) ∘ inverse_on(fst(e), snd(e)), "+
							"    g(W₂, d)) ∧ "+
							"vec_form_on⟨M.dim⟩(image(snd(d), fst(d)), q, g(W₂, d))",
						By(
							pieces.At(W1),
							pieces.At(W2),
							cInside,
							dInside,
							inPieces,
							differential_form.FormOnDef.At(subW1, q, g.Apply(W1)),
							differential_form.FormOnDef.At(subW2, q, g.Apply(W2)),
							smooth_manifold.OpenSubmanifoldDef))
					pointwise := b.Have(
						"at a point z of the overlap, h(c) is the pullback of h(d)",
						Statement{
							Binders:    "∀z:(num → real).",
							Hypotheses: []string{"z ∈ image(snd(c), fst(c) ∩ fst(d))"},
							Conclusion: "h(c, z) = " +
								"vec_form_pullback⟨M.dim, M.dim⟩(image(snd(c), fst(c) ∩ fst(d)), " +
								"    q, " +
								"    snd(d) ∘ inverse_on(fst(c), snd(c)), " +
								"    h(d), " +
								"    z)",
						},
						Derive(func(p *Argument) {
							z := p.FixAs[point]("z")
							inOverlap := p.Assume()
							throughE := p.Have(
								"z is a coordinate of the overlap of c and e",
								"z ∈ image(snd(c), fst(c) ∩ fst(e))",
								BySets(inOverlap, eParts))
							p.Show(
								"pull h(c) back to e, where the two pieces agree, then carry it on to d",
								By(
									manifold,
									consistent.At(e, W1, W2),
									chosen.At(c, W1),
									chosen.At(d, W2),
									parts[0],
									parts[1],
									eCompatible,
									cInside,
									dInside,
									placed,
									inOverlap,
									throughE,
									pieceEquations,
									differential_form.TransitionPullbackCompose.At(
										M,
										q,
										c,
										e,
										d,
										p.TermAs[euclideanForm]("g(W₂, e)"),
										p.TermAs[euclideanForm]("g(W₂, d)"),
										z),
									functions.NormalizeOnIn.At(
										p.TermAs[Set[point]]("image(snd(c), fst(c) ∩ fst(e))"),
										zero,
										p.TermAs[euclideanForm]("g(W₁, c)"),
										z)))
						}))
					b.Show(
						"both sides vanish off the open overlap and agree on it",
						By(
							pointwise,
							atlas,
							parts[0],
							parts[1],
							smooth_manifold.CompatibleTransition.At(M, c, d),
							set_order.SubsetRefl.At(overlap),
							vec_form.PullbackRestrict.At(q, overlap, overlap, toD, toD, b.TermAs[euclideanForm]("h(d)")),
							functions.NormalizeOnEqIff.At(
								overlap,
								zero,
								b.TermAs[euclideanForm]("h(c)"),
								b.TermAs[euclideanForm](
									"vec_form_pullback⟨M.dim, M.dim⟩(image(snd(c), fst(c) ∩ fst(d)), "+
										"    q, "+
										"    snd(d) ∘ inverse_on(fst(c), snd(c)), "+
										"    h(d))"))))
				}))
			ω, extension := a.ObtainAs[manifoldForm](
				"the components h on the cover atlas extend to one q-form on U",
				"∃ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). "+
					"    manifold_form_on(open_submanifold(M, U), q, ω) ∧ "+
					"    (∀c:prod(set(A), A → num → real). "+
					"        compatible_chart(M, c) ∧ (∃W:set(A). W ∈ 𝒱 ∧ fst(c) ⊆ W) ⇒ ω(c) = h(c))",
				By(cover[0], cover[1], components, overlapEq, differential_form.FormAtlasExtension.At(N, q, h)))
			parts := a.Conjuncts(
				extension,
				"ω is a q-form on U",
				"ω is h at each chart inside a member")
			a.Take(ω)
			restricts := a.Have(
				"ω restricts to the piece on each member",
				"∀W:set(A). W ∈ 𝒱 ⇒ manifold_form_restrict(M, W, ω) = g(W)",
				Derive(func(b *Argument) {
					W := b.FixAs[Set[A]]("W")
					inCover := b.Assume()
					subW := b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W)")
					restriction := b.TermAs[manifoldForm]("manifold_form_restrict(M, W, ω)")
					placed := b.Have(
						"W is open and lies in U",
						"W ∈ M.topology ∧ W ⊆ U",
						BySets(coverOpen, covers, inCover))
					restricted := b.Have(
						"the restriction of ω to W is a q-form on W",
						"manifold_form_on(open_submanifold(M, W), q, manifold_form_restrict(M, W, ω))",
						By(manifold, uOpen, placed, parts[0], At(differential_form.OpenSubsetFormRestrict, M, q, U, W, ω)))
					agree := b.Have(
						"at each chart of W it is the piece on W",
						Statement{
							Binders:    "∀c:prod(set(A), A → num → real).",
							Hypotheses: []string{"c ∈ open_submanifold(M, W).atlas"},
							Conclusion: "manifold_form_restrict(M, W, ω, c) = g(W, c)",
						},
						Derive(func(d *Argument) {
							c := d.FixAs[chart]("c")
							inAtlas := d.Assume()
							inner := d.Have(
								"c is a compatible chart inside W",
								"compatible_chart(M, c) ∧ fst(c) ⊆ W",
								By(inAtlas, smooth_manifold.OpenSubmanifoldDef.At(M, W)))
							d.Show(
								"the restriction keeps ω(c), which is h(c), the piece on W at c",
								By(
									inCover,
									inner,
									parts[1],
									chosen.At(c, W),
									At(differential_form.RestrictionAtInnerChart, M, W, ω, c)))
						}))
					b.Show(
						"two q-forms on W that agree on its atlas are equal",
						By(
							pieces.At(W),
							inCover,
							restricted,
							agree,
							differential_form.FormExt.At(subW, q, restriction, g.Apply(W))))
				}))
			a.Show(
				"ω glues the pieces",
				By(parts[0], restricts))
		})

		return ctx.Theorem(headline, func(a *Argument, manifold Fact, q *Expr[Nat]) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
			keeps := a.Have(
				"restricting a q-form on U to U keeps it",
				Statement{
					Binders: "∀U:set(A). " +
						"∀s:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
					Hypotheses: []string{"U ∈ M.topology", "manifold_form_on(open_submanifold(M, U), q, s)"},
					Conclusion: "manifold_form_restrict(M, U, s) = s",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[Set[A]]("U")
					s := b.FixAs[manifoldForm]("s")
					given := b.Assume()
					b.Show(
						"U is the whole space of the open submanifold on U, where restriction keeps a form",
						By(
							manifold,
							given,
							differential_form.RestrictionWhole.At(
								b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)"), q, s),
							At(differential_form.RestrictionFromOpenSubmanifold, M, U, U, s),
							smooth_manifold.OpenSubmanifoldDef.At(M, U),
							topological_space.SubtopologySpaceOfOpen.At(T, U),
							set_order.SubsetRefl.At(U)))
				}))
			composes := a.Have(
				"restricting from U to V and then to W is restricting from U to W",
				Statement{
					Binders: "∀U V W:set(A). " +
						"∀s:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
					Hypotheses: []string{
						"U ∈ M.topology",
						"V ∈ M.topology",
						"W ⊆ V",
						"V ⊆ U",
						"manifold_form_on(open_submanifold(M, U), q, s)",
					},
					Conclusion: "manifold_form_restrict(M, W, manifold_form_restrict(M, V, s)) = " +
						"manifold_form_restrict(M, W, s)",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[Set[A]]("U")
					V := b.FixAs[Set[A]]("V")
					W := b.FixAs[Set[A]]("W")
					s := b.FixAs[manifoldForm]("s")
					given := b.Assume()
					parts := b.Conjuncts(
						given,
						"U is open",
						"V is open",
						"W lies in V",
						"V lies in U",
						"s is a q-form on U")
					subU := b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
					vInU := b.Have(
						"V is open in the open submanifold on U",
						"V ∈ open_submanifold(M, U).topology",
						By(
							parts[0],
							parts[1],
							parts[3],
							smooth_manifold.OpenSubmanifoldDef.At(M, U),
							topology,
							topological_space.OpenInOpenSubtopology.At(T, U, V)))
					b.Show(
						"restriction composes on the open submanifold on U, each restriction read from M",
						By(
							Normalized,
							manifold,
							parts[0],
							parts[1],
							parts[2],
							parts[3],
							parts[4],
							vInU,
							differential_form.RestrictionCompose.At(subU, q, V, W, s),
							smooth_manifold.NestedOpenSubmanifold.At(M, V, U),
							set_order.SubsetTrans.At(W, V, U),
							At(differential_form.RestrictionFromOpenSubmanifold, M, U, V, s),
							At(differential_form.RestrictionFromOpenSubmanifold, M, U, W, s),
							At(
								differential_form.RestrictionFromOpenSubmanifold,
								M,
								V,
								W,
								b.TermAs[manifoldForm]("manifold_form_restrict(M, V, s)"))))
				}))
			restriction := a.Have(
				"restriction makes the q-forms a presheaf on the open sets",
				"presheaf(M.topology, "+
					"    λU:set(A). "+
					"        {ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | "+
					"            manifold_form_on(open_submanifold(M, U), q, ω)}, "+
					"    λU V:set(A). manifold_form_restrict(M, V))",
				By(
					presheaf.Presheaf,
					topology,
					manifold,
					At(differential_form.OpenSubsetFormRestrict, M, q),
					keeps,
					composes))
			local := a.Have(
				"two q-forms on U that restrict alike to the members of a cover are equal",
				Statement{
					Binders: "∀U:set(A). " +
						"∀𝒱:set(set(A)). " +
						"∀s t:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
					Hypotheses: []string{
						"U ∈ M.topology",
						"𝒱 ⊆ M.topology",
						"⋃𝒱 = U",
						"manifold_form_on(open_submanifold(M, U), q, s)",
						"manifold_form_on(open_submanifold(M, U), q, t)",
						"∀W:set(A). W ∈ 𝒱 ⇒ manifold_form_restrict(M, W, s) = manifold_form_restrict(M, W, t)",
					},
					Conclusion: "s = t",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[Set[A]]("U")
					𝒱 := b.FixAs[Set[Set[A]]]("𝒱")
					s := b.FixAs[manifoldForm]("s")
					t := b.FixAs[manifoldForm]("t")
					given := b.Assume()
					parts := b.Conjuncts(
						given,
						"U is open",
						"the cover consists of open sets",
						"the cover covers U",
						"s is a q-form on U",
						"t is a q-form on U",
						"s and t restrict alike to each member")
					cover := b.Conjuncts(
						GroupPremises(manifold, parts[0], parts[1], parts[2], At(coverAtlas, M, U, 𝒱)),
						"the cover manifold is smooth",
						"its forms are those of the open submanifold on U")
					agree := b.Have(
						"s and t agree at each compatible chart inside a member",
						Statement{
							Binders:    "∀c:prod(set(A), A → num → real). ∀W:set(A).",
							Hypotheses: []string{"compatible_chart(M, c)", "W ∈ 𝒱", "fst(c) ⊆ W"},
							Conclusion: "s(c) = t(c)",
						},
						Derive(func(d *Argument) {
							c := d.FixAs[chart]("c")
							W := d.FixAs[Set[A]]("W")
							inner := d.Assume()
							d.Show(
								"both are their restrictions to W, read at c",
								By(
									inner,
									parts[5].At(W),
									At(differential_form.RestrictionAtInnerChart, M, W, s, c),
									At(differential_form.RestrictionAtInnerChart, M, W, t, c)))
						}))
					b.Show(
						"two q-forms of the cover manifold that agree on its atlas are equal",
						By(
							cover[1].At(q, s),
							cover[1].At(q, t),
							parts[3],
							parts[4],
							agree,
							differential_form.FormExt.At(b.TermAs[smooth_manifold.ManifoldOps[A]]("«coverManifold»"), q, s, t)))
				}))
			a.Show(
				"a presheaf whose sections are local and glue",
				By(presheaf.Sheaf, manifold, restriction, local, glue))
		})
	}),
})}

// FormSiteSheaf — on the site of the open sets of a smooth manifold, the q-th
// terms of the de Rham complexes of the open submanifolds, restricted by
// «formRestrict», are a sheaf for the open covers: open_site.OpenSiteCoverage
// reads the site's sheaf condition as the topological one, which is FormSheaf,
// the q-th term over W being the q-forms of the open submanifold on W.
var FormSiteSheaf = formSiteSheafThm{family.Add(registry.ProofEntry{
	Name: "FormSiteSheaf",
	Key:  "prop_16b64765916a0b7a",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀q:num.",
		Conclusion: "site_sheaf(open_site(M.topology), " +
			"    open_site_coverage(M.topology), " +
			"    λW:set(A). complex_module(de_rham_sheaf(M, W), q).carrier, " +
			"    «formRestrict»(q))",
	}, func(a *Argument, manifold Fact, q *Expr[Nat]) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		a.Show(
			"the q-th term over W is the q-forms on W, and on the open covers the site's sheaf is FormSheaf",
			Simp(Fwd(DeRhamSheafDef), Fwd(chain_complex.ComplexModuleDef), Fwd(de_rham.ComplexDef)),
			By(
				smooth_manifold.SmoothManifoldTopology.Read(manifold),
				open_site.OpenSiteCoverage.At[A, manifoldForm](a.TermAs[Set[Set[A]]]("M.topology")),
				At(FormSheaf, M, q)))
	}),
})}

// FormRestrictionModules — in each degree q the forms on the open sets are a
// presheaf of real modules on the open site, and the exterior derivative is a
// map of these presheaves into degree q + 1. Over an open W the forms are the
// de Rham complex of the open submanifold, a cochain complex (de_rham.Complex);
// restriction along an inclusion is linear, taken chart by chart; and it
// commutes with d by differential_form.RestrictionExteriorDerivative on the
// larger open submanifold, read from the manifold.
var FormRestrictionModules = formRestrictionModulesThm{family.Add(registry.ProofEntry{
	Name: "FormRestrictionModules",
	Key:  "prop_a21064aac7d21549",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀q:num.",
		Conclusion: "module_site_presheaf(real_ring, " +
			"    open_site(M.topology), " +
			"    λW:set(A). complex_module(de_rham_sheaf(M, W), q), " +
			"    «formRestrict»(q)) ∧ " +
			"site_sheaf_map(real_ring, " +
			"    open_site(M.topology), " +
			"    λW:set(A). complex_module(de_rham_sheaf(M, W), q), " +
			"    «formRestrict»(q), " +
			"    λW:set(A). complex_module(de_rham_sheaf(M, W), q + 1), " +
			"    «formRestrict»(q + 1), " +
			"    λW:set(A). de_rham_sheaf(M, W).d(q))",
	}, func(a *Argument, manifold Fact, q *Expr[Nat]) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		parts := open_site.OpenSiteParts.At(T)
		complexes := a.Have(
			"over each open set the forms are a cochain complex",
			"∀W:set(A). W ∈ M.topology ⇒ cochain_complex(real_ring, de_rham_sheaf(M, W))",
			By(manifold, DeRhamSheafCochainComplex))
		linear := a.Have(
			"restriction of q-forms to an open V inside U is linear",
			Statement{
				Binders:    "∀U V:set(A).",
				Hypotheses: []string{"U ∈ M.topology", "V ∈ M.topology", "V ⊆ U"},
				Conclusion: "module_homomorphism(real_ring, " +
					"    complex_module(de_rham_sheaf(M, U), q), " +
					"    complex_module(de_rham_sheaf(M, V), q), " +
					"    manifold_form_restrict(M, V))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				V := b.FixAs[Set[A]]("V")
				given := b.Assume()
				placed := b.Conjuncts(
					given,
					"U is open",
					"V is open",
					"V lies in U")
				b.Show(
					"restriction keeps or drops each chart, so it preserves sums and multiples",
					Unfold(module_homomorphism.ModuleHomomorphismDef),
					SplitConjAll(
						Case(
							"the q-forms on U are a real module",
							By(placed[0], complexes.At(U), cochain_complex.CochainComplex)),
						Case(
							"so are the q-forms on V",
							By(placed[1], complexes.At(V), cochain_complex.CochainComplex)),
						Case(
							"restriction carries q-forms on U to q-forms on V",
							By(manifold, placed[0], placed[1], placed[2], differential_form.OpenSubsetFormRestrict)),
						Case(
							"restriction adds",
							Simp(Fwd(differential_form.RestrictDef), Fwd(functions.NormalizeOnDef)),
							Derive(func(d *Argument) {
								d.FixAs[manifoldForm]("u")
								d.FixAs[manifoldForm]("v")
								d.Assume()
								d.Do(Funext())
								d.FixAs[chart]("c")
								d.FixAs[point]("y")
								d.FixAs[Fun2[Nat, Nat, Real]]("P")
								d.Cases(d.Term("compatible_chart(M, c) ∧ fst(c) ⊆ V"))
								d.When(
									"c lies in V, where restriction keeps both summands",
									func(e *Argument, inside Fact) {
										e.Show(
											"so it keeps their sum",
											By(inside))
									})
								d.Otherwise(
									"c does not, where restriction drops both",
									func(e *Argument, outside Fact) {
										e.Show(
											"and zero plus zero is zero",
											By(outside, real_ring.AddRightId))
									})
							})),
						Case(
							"restriction scales",
							Simp(Fwd(differential_form.RestrictDef), Fwd(functions.NormalizeOnDef)),
							Derive(func(d *Argument) {
								d.FixAs[Real]("a")
								d.FixAs[manifoldForm]("u")
								d.Assume()
								d.Do(Funext())
								d.FixAs[chart]("c")
								d.FixAs[point]("y")
								d.FixAs[Fun2[Nat, Nat, Real]]("P")
								d.Cases(d.Term("compatible_chart(M, c) ∧ fst(c) ⊆ V"))
								d.When(
									"c lies in V, where restriction keeps u",
									func(e *Argument, inside Fact) {
										e.Show(
											"so it keeps a multiple of u",
											By(inside))
									})
								d.Otherwise(
									"c does not, where restriction drops u",
									func(e *Argument, outside Fact) {
										e.Show(
											"and a multiple of zero is zero",
											By(outside, real_ring.MulRightZero))
									})
							}))))
			}))
		a.Show(
			"restriction is a presheaf of real modules in each degree, and d is a map of them",
			SplitConj(
				Case(
					"the q-forms with restriction are a presheaf of real modules",
					Unfold(site.ModuleSitePresheafDef),
					SplitConjAll(
						Case(
							"the real numbers are a commutative ring",
							By(real_ring.CommRingOn)),
						Case(
							"restriction is a presheaf on the open site",
							By(manifold, site.SiteSheafDef, At(FormSiteSheaf, M, q))),
						Case(
							"over each open set the q-forms are a real module",
							By(parts, complexes, cochain_complex.CochainComplex)),
						Case(
							"restriction along each inclusion is linear",
							By(parts, linear)))),
				Case(
					"d is a map of these presheaves",
					Unfold(site.SiteSheafMapDef),
					SplitConjAll(
						Case(
							"over each open set d is linear",
							Derive(func(b *Argument) {
								W := b.FixAs[Set[A]]("W")
								object := b.Assume()
								b.Show(
									"d is the differential of the cochain complex over W",
									By(
										parts,
										object,
										complexes.At(W),
										cochain_complex.CochainComplex,
										DeRhamSheafDef,
										de_rham.ComplexDef))
							})),
						Case(
							"and commutes with restriction",
							By(parts, manifold, RestrictionDerivative))))))
	}),
})}

// WholeDeRhamSheaf — over the whole space the de Rham sheaf is the de Rham
// complex of the manifold: the open submanifold on the whole space has the
// manifold's dimension and its compatible charts, every compatible chart having
// an open domain, which lies in the space (smooth_manifold.OpenCompatibleChart).
var WholeDeRhamSheaf = wholeDeRhamSheafThm{family.Add(registry.ProofEntry{
	Name: "WholeDeRhamSheaf",
	Key:  "prop_f751083ebc50c822",
	Build: family.Theorem(
		"∀M:smooth_manifold_on(A). de_rham_sheaf(M, ⋃M.topology) = de_rham_complex(M)",
		func(a *Argument, manifold Fact) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			space := a.TermAs[Set[A]]("⋃M.topology")
			whole := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, ⋃M.topology)")
			spaceOpen := a.Have(
				"the space is open",
				"⋃M.topology ∈ M.topology",
				By(topological_space.SpaceOpen.Read(smooth_manifold.SmoothManifoldTopology.Read(manifold))))
			domains := a.Have(
				"a compatible chart has an open domain, which lies in the space",
				"∀c:prod(set(A), A → num → real). compatible_chart(M, c) ⇒ fst(c) ⊆ ⋃M.topology",
				Derive(func(b *Argument) {
					b.FixAs[chart]("c")
					compatible := b.Assume()
					open := b.Have(
						"its domain is open",
						"fst(c) ∈ M.topology",
						By(compatible, smooth_manifold.CompatibleChartDef, smooth_manifold.ChartDef))
					b.Show(
						"so it lies in the union of the open sets",
						BySets(open))
				}))
			sameCharts := a.Have(
				"the open submanifold on the space has the compatible charts of M",
				"∀c:prod(set(A), A → num → real). "+
					"    compatible_chart(open_submanifold(M, ⋃M.topology), c) ⇔ compatible_chart(M, c)",
				a.ForEach(func(c *Expr[chart]) Action {
					return By(
						Normalized,
						smooth_manifold.SmoothManifoldAtlas.Read(manifold),
						spaceOpen,
						domains.At(c),
						smooth_manifold.OpenCompatibleChart.At(M, space, c))
				}))
			a.Show(
				"one dimension and the same compatible charts give one de Rham complex",
				By(
					manifold,
					spaceOpen,
					sameCharts,
					DeRhamSheafDef,
					smooth_manifold.OpenSubmanifold.At(M, space),
					smooth_manifold.OpenSubmanifoldDef.At(M, space),
					At(de_rham.DeRhamComplexChartInvariant, M, whole)))
		}),
})}

// DifferentialFormSheafComplex — on the site of the open sets of a manifold the
// differential forms under restriction are a sheaf of cochain complexes: over
// each open set a cochain complex, in each degree a sheaf of real modules, the
// exterior derivative a map of sheaves; and over the whole space that complex
// is the manifold's de Rham complex.
var DifferentialFormSheafComplex = differentialFormSheafComplexThm{family.Add(registry.ProofEntry{
	Name: "DifferentialFormSheafComplex",
	Key:  "prop_23d4cee4e862c3e",
	Reading: "The first clause is site_resolution's first conjunct, " +
		"at E = de_rham_sheaf(M) and r = «formRestrict». The last clause " +
		"is an equation of complexes, with no transport along the identity.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Conclusion: "site_sheaf_complex(real_ring, " +
			"    open_site(M.topology), " +
			"    open_site_coverage(M.topology), " +
			"    de_rham_sheaf(M), " +
			"    «formRestrict») ∧ " +
			"de_rham_sheaf(M, ⋃M.topology) = de_rham_complex(M)",
	}, func(a *Argument, manifold Fact) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		parts := open_site.OpenSiteParts.At(a.TermAs[Set[Set[A]]]("M.topology"))
		a.Show(
			"the forms are a sheaf of cochain complexes, and over the whole space the manifold's complex",
			SplitConj(
				Case(
					"a sheaf of cochain complexes on the open site",
					Unfold(site.SiteSheafComplexDef),
					SplitConjAll(
						Case(
							"over each open set the forms are the de Rham complex of the open submanifold",
							Derive(func(b *Argument) {
								W := b.FixAs[Set[A]]("W")
								object := b.Assume()
								b.Show(
									"the open submanifold on W is smooth, so its de Rham complex is a cochain complex",
									By(
										Normalized,
										manifold,
										parts,
										object,
										DeRhamSheafDef,
										smooth_manifold.OpenSubmanifold.At(M, W),
										de_rham.Complex.At(
											b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W)"))))
							})),
						Case(
							"in each degree the forms are a sheaf of real modules",
							a.ForEach(func(j *Expr[Nat]) Action {
								return By(
									manifold,
									site.ModuleSiteSheafDef,
									At(FormRestrictionModules, M, j),
									At(FormSiteSheaf, M, j))
							})),
						Case(
							"and the exterior derivative is a map of these sheaves",
							a.ForEach(func(j *Expr[Nat]) Action {
								return By(manifold, At(FormRestrictionModules, M, j))
							})))),
				Case(
					"over the whole space the manifold's de Rham complex",
					By(manifold, At(WholeDeRhamSheaf, M)))))
	}),
})}

// RestrictionDerivative — restricting a form on an open set U to an open
// V ⊆ U commutes with the exterior derivative: on the open submanifold on U
// it is RestrictionExteriorDerivative, V being open there, and each
// restriction and submanifold read from U is the one read from M.
var RestrictionDerivative = restrictionDerivativeThm{family.Add(registry.ProofEntry{
	Name: "RestrictionDerivative",
	Key:  "prop_2ebf74d42fc8a0c2",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀q:num. " +
			"∀U V:set(A). " +
			"∀s:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"V ∈ M.topology",
			"V ⊆ U",
			"manifold_form_on(open_submanifold(M, U), q, s)",
		},
		Conclusion: "manifold_exterior_derivative(open_submanifold(M, V), " +
			"    q, " +
			"    manifold_form_restrict(M, V, s)) = " +
			"manifold_form_restrict(M, V, manifold_exterior_derivative(open_submanifold(M, U), q, s))",
	}, func(
		arg *Argument,
		manifold Fact,
		q *Expr[Nat],
		U, V *Expr[Set[A]],
		s *Expr[manifoldForm],
		openU, openV, inside, form Fact,
	) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := arg.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		sub := arg.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
		vInU := arg.Have(
			"V is open in the open submanifold on U",
			"V ∈ open_submanifold(M, U).topology",
			By(
				openU,
				openV,
				inside,
				smooth_manifold.OpenSubmanifoldDef.At(M, U),
				topology,
				topological_space.OpenInOpenSubtopology.At(T, U, V)))
		arg.Show(
			"d commutes with restriction on the open submanifold on U, each restriction read from M",
			By(
				manifold,
				openU,
				inside,
				form,
				vInU,
				At(differential_form.RestrictionExteriorDerivative, sub, q, V, s),
				smooth_manifold.NestedOpenSubmanifold.At(M, V, U),
				At(differential_form.RestrictionFromOpenSubmanifold, M, U, V, s),
				At(differential_form.RestrictionFromOpenSubmanifold,
					M,
					U,
					V,
					arg.TermAs[manifoldForm]("manifold_exterior_derivative(open_submanifold(M, U), q, s)"))))
	}),
})}

// RestrictedCocycle — the restriction of a closed form on an open set U to an
// open V ⊆ U is closed: it is a form on V (differential_form.OpenSubsetFormRestrict), and d
// commutes with the restriction (RestrictionDerivative), which keeps the zero
// form.
var RestrictedCocycle = restrictedCocycleThm{family.Add(registry.ProofEntry{
	Name: "RestrictedCocycle",
	Key:  "prop_2ba02da26e94c587",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀j:num. " +
			"∀U V:set(A). " +
			"∀s:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"V ∈ M.topology",
			"V ⊆ U",
			"s ∈ cocycles(de_rham_sheaf(M, U), j)",
		},
		Conclusion: "manifold_form_restrict(M, V, s) ∈ cocycles(de_rham_sheaf(M, V), j)",
	}, func(
		arg *Argument,
		manifold Fact,
		j *Expr[Nat],
		U, V *Expr[Set[A]],
		s *Expr[manifoldForm],
		openU, openV, inside, cocycle Fact,
	) {
		M := arg.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		closed := arg.Conjuncts(
			arg.Have(
				"s is a closed j-form on U",
				"manifold_form_on(open_submanifold(M, U), j, s) ∧ "+
					"manifold_exterior_derivative(open_submanifold(M, U), j, s) = «zero family»",
				By(cocycle, DeRhamSheafDef, de_rham.CocycleClosedForm)),
			"s is a j-form on U",
			"whose derivative is zero")
		commutes := arg.Have(
			"d commutes with restriction to V",
			"manifold_exterior_derivative(open_submanifold(M, V), j, manifold_form_restrict(M, V, s)) = "+
				"manifold_form_restrict(M, V, manifold_exterior_derivative(open_submanifold(M, U), j, s))",
			By(manifold, openU, openV, inside, closed[0], At(RestrictionDerivative, M, j, U, V, s)))
		arg.Show(
			"the restriction is a j-form on V whose derivative is the restriction of zero",
			Simp(Fwd(DeRhamSheafDef)),
			By(
				manifold,
				closed[0],
				closed[1],
				commutes,
				At(differential_form.OpenSubsetFormRestrict, M, j, U, V, s),
				openU,
				openV,
				inside,
				At(differential_form.RestrictionZero, M, V),
				de_rham.CocycleClosedForm))
	}),
})}
