// Attainment, local uniqueness and smoothness of chord minima.

package good_cover

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

var ChordMinimizerMap = chordMinimizerMapThm{family.Add(registry.ProofEntry{
	Name: "ChordMinimizerMap",
	Key:  "prop_9c6b01f43703abaa",
	Build: family.Sections(Statement{
		Binders:    "∀M:manifold_ops(A). ∀ρ:(num → A → real). ∀c:(num → prod(set(A), A → num → real)).",
		Hypotheses: []string{"chart_partition(M, ρ, c)"},
		Conclusion: "(∀p q:A. " +
			"    p ∈ ⋃M.topology ∧ q ∈ ⋃M.topology ⇒ " +
			"    chord_minimizer(M, ρ, c, p, q, &0) = p ∧ chord_minimizer(M, ρ, c, p, q, &1) = q) ∧ " +
			"(∀p:A. ∀s:real. p ∈ ⋃M.topology ⇒ chord_minimizer(M, ρ, c, p, p, s) = p) ∧ " +
			"(∀x:A. " +
			"    x ∈ ⋃M.topology ⇒ " +
			"    ∃W:set(A). ∃e:prod(set(A), A → num → real). x ∈ W ∧ «minimizer chart»(M, ρ, c, W, e))",
		Abbrev: Abbrev{
			{Name: "parameter vector", Text: "λn:num. λu v:(num → real). λs:real. λi:num. " +
				"    COND(i = 2 * n, s, COND(i < n, u(i), COND(i < n + n, v(i - n), &0)))"},
			{Name: "chart preimage", Text: "λe:prod(set(A), A → num → real). λU:set(num → real). " +
				"    {p:A | p ∈ fst(e) ∧ snd(e, p) ∈ U}"},
			{Name: "decoded chord minimizer", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λe:prod(set(A), A → num → real). " +
				"λu:(num → real). " +
				"    chord_minimizer(M, " +
				"        ρ, " +
				"        c, " +
				"        inverse_on(fst(e), snd(e), «first block»(M.dim, u)), " +
				"        inverse_on(fst(e), snd(e), «second block»(M.dim, u)), " +
				"        u(2 * M.dim))"},
			{Name: "strictly minimizing coordinates", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λe:prod(set(A), A → num → real). " +
				"λw:(num → real). " +
				"    «decoded chord minimizer»(M, ρ, c, e, w) ∈ fst(e) ∧ " +
				"    (∀z:A. " +
				"        z ∈ ⋃M.topology ∧ z ≠ «decoded chord minimizer»(M, ρ, c, e, w) ⇒ " +
				"        «weighted distance»(M, " +
				"            ρ, " +
				"            c, " +
				"            inverse_on(fst(e), snd(e), «first block»(M.dim, w)), " +
				"            inverse_on(fst(e), snd(e), «second block»(M.dim, w)), " +
				"            w(2 * M.dim), " +
				"            «decoded chord minimizer»(M, ρ, c, e, w)) < " +
				"        «weighted distance»(M, " +
				"            ρ, " +
				"            c, " +
				"            inverse_on(fst(e), snd(e), «first block»(M.dim, w)), " +
				"            inverse_on(fst(e), snd(e), «second block»(M.dim, w)), " +
				"            w(2 * M.dim), " +
				"            z))"},
			{Name: "parameter interval domain", Text: "λd i:num. " +
				"    {u:num → real | vec⟨d⟩(u) ∧ -(&1 / &2) < u(i) ∧ u(i) < &3 / &2}"},
			{Name: "minimizer patch", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λe:prod(set(A), A → num → real). " +
				"λO:set(num → real). " +
				"    O ∈ euclidean_topology(2 * M.dim + 1) ∧ " +
				"    (∀w:(num → real). " +
				"        w ∈ O ∧ -(&1 / &2) < w(2 * M.dim) ∧ w(2 * M.dim) < &3 / &2 ⇒ " +
				"        «strictly minimizing coordinates»(M, ρ, c, e, w)) ∧ " +
				"    vec_smooth_map_on⟨2 * M.dim + 1, M.dim⟩( " +
				"        O ∩ «parameter interval domain»(2 * M.dim + 1, 2 * M.dim), " +
				"        λw:(num → real). snd(e, «decoded chord minimizer»(M, ρ, c, e, w)))"},
			{Name: "minimizer patch family", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λe:prod(set(A), A → num → real). " +
				"    {O:set(num → real) | «minimizer patch»(M, ρ, c, e, O)}"},
			{Name: "packed minimizer domain", Text: "λM:manifold_ops(A). " +
				"λe:prod(set(A), A → num → real). " +
				"λW:set(A). " +
				"    {w:num → real | " +
				"        vec⟨2 * M.dim + 1⟩(w) ∧ " +
				"        «first block»(M.dim, w) ∈ image(snd(e), W) ∧ " +
				"        «second block»(M.dim, w) ∈ image(snd(e), W) ∧ " +
				"        -(&1 / &2) < w(2 * M.dim) ∧ " +
				"        w(2 * M.dim) < &3 / &2}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		choice := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀p q:A. " +
				"∀s:real.",
			Hypotheses: []string{
				"∃z:A. " +
					"    z ∈ ⋃M.topology ∧ " +
					"    (∀w:A. " +
					"        w ∈ ⋃M.topology ⇒ " +
					"        «weighted distance»(M, ρ, c, p, q, s, z) ≤ «weighted distance»(M, ρ, c, p, q, s, w))",
			},
			Conclusion: "chord_minimizer(M, ρ, c, p, q, s) ∈ ⋃M.topology ∧ " +
				"(∀w:A. " +
				"    w ∈ ⋃M.topology ⇒ " +
				"    «weighted distance»(M, ρ, c, p, q, s, chord_minimizer(M, ρ, c, p, q, s)) ≤ " +
				"    «weighted distance»(M, ρ, c, p, q, s, w))",
		}, func(a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], p, q *Expr[A], s *Expr[Real], _ Fact,
		) {
			a.Show(
				"the choice in the definition attains any existing global minimum",
				Unfold(ChordMinimizerDef))
		})
		endpoint := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀p q r:A. " +
				"∀s:real.",
			Hypotheses: []string{
				"chart_partition(M, ρ, c)", "r ∈ ⋃M.topology",
				"∀z:A. " +
					"    z ∈ ⋃M.topology ⇒ " +
					"    «weighted distance»(M, ρ, c, p, q, s, z) = chord_distance⟨M.dim⟩(ρ, c, r, z)",
			},
			Conclusion: "chord_minimizer(M, ρ, c, p, q, s) = r",
		}, func(a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], p, q, r *Expr[A], s *Expr[Real], given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the weights form a chart partition",
				"r belongs to the manifold",
				"the objective is distance from r")
			distance := At(PartitionChordDistance, M, ρ, c)
			self := a.Have(
				"the distance from r to itself is zero",
				"chord_distance⟨M.dim⟩(ρ, c, r, r) = &0",
				By(parts[0], parts[1], distance))
			exists := a.Have(
				"r is a global minimum of the weighted objective",
				"∃z:A. "+
					"    z ∈ ⋃M.topology ∧ "+
					"    (∀w:A. "+
					"        w ∈ ⋃M.topology ⇒ "+
					"        «weighted distance»(M, ρ, c, p, q, s, z) ≤ «weighted distance»(M, ρ, c, p, q, s, w))",
				Witness(r),
				SplitConj(
					Case(
						"r is on the manifold",
						By(parts[1])),
					Case(
						"the distance from r to itself is no larger than any other distance",
						Derive(func(b *Argument) {
							w := b.FixAs[A]("w")
							carrier := b.Assume()
							nonnegative := b.Have(
								"the distance to w is nonnegative",
								"&0 ≤ chord_distance⟨M.dim⟩(ρ, c, r, w)",
								By(parts[0], parts[1], carrier, distance))
							b.Show(
								"compare the two distances",
								ByArith(parts[1], carrier, self, nonnegative, parts[2].At(r), parts[2].At(w)))
						}))))
			minimum := a.Have(
				"the choice belongs to the manifold and minimizes the objective there",
				"chord_minimizer(M, ρ, c, p, q, s) ∈ ⋃M.topology ∧ "+
					"(∀w:A. "+
					"    w ∈ ⋃M.topology ⇒ "+
					"    «weighted distance»(M, ρ, c, p, q, s, chord_minimizer(M, ρ, c, p, q, s)) ≤ "+
					"    «weighted distance»(M, ρ, c, p, q, s, w))",
				By(exists, At(ctx.AtTypeVars(choice, TypeBinder.BindA[A]()), M, ρ, c, p, q, s)))
			attained := a.Conjuncts(
				minimum,
				"the minimizer is on the manifold",
				"the chosen value is minimal")
			z := a.TermAs[A]("chord_minimizer(M, ρ, c, p, q, s)")
			bound := a.Have(
				"the distance to the minimizer is at most zero",
				"chord_distance⟨M.dim⟩(ρ, c, r, chord_minimizer(M, ρ, c, p, q, s)) ≤ &0",
				ByArith(parts[1], attained[0], attained[1].At(r), parts[2].At(r), parts[2].At(z), self))
			separates := a.Have(
				"the chord distance is nonnegative and vanishes only at r",
				"&0 ≤ chord_distance⟨M.dim⟩(ρ, c, r, chord_minimizer(M, ρ, c, p, q, s)) ∧ "+
					"(chord_distance⟨M.dim⟩(ρ, c, r, chord_minimizer(M, ρ, c, p, q, s)) = &0 ⇔ "+
					"    r = chord_minimizer(M, ρ, c, p, q, s))",
				By(parts[0], parts[1], attained[0], distance))
			a.Show(
				"the chosen minimizer is r",
				ByArith(bound, separates))
		})
		chartNeighborhood := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀e:prod(set(A), A → num → real). " +
				"∀x:A.",
			Hypotheses: []string{"chart_partition(M, ρ, c)", "compatible_chart(M, e)", "x ∈ fst(e)"},
			Conclusion: "∃W:set(A). x ∈ W ∧ «minimizer chart»(M, ρ, c, W, e)",
		}, func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
			e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			x *Expr[A],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the weights form a chart partition",
				"the chart is compatible",
				"x lies in the chart domain")
			n := a.TermAs[Nat]("M.dim")
			m := a.TermAs[Nat]("2 * M.dim + 1")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			S := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2 * M.dim + 1)")
			V := a.TermAs[Set[Fun[Nat, Real]]]("image(snd(e), fst(e))")
			f := a.TermAs[Fun2[A, Nat, Real]]("snd(e)")
			domain := a.TermAs[Set[A]]("fst(e)")
			v := a.TermAs[Fun[Nat, Real]]("snd(e, x)")
			family := a.TermAs[Set[Set[Fun[Nat, Real]]]]("«minimizer patch family»(M, ρ, c, e)")
			H := a.TermAs[Set[Fun[Nat, Real]]]("⋃«minimizer patch family»(M, ρ, c, e)")
			openV := a.Have(
				"the chart image is open",
				"image(snd(e), fst(e)) ∈ euclidean_topology(M.dim)",
				By(parts[1], smooth_manifold.CompatibleChartImage.At(M, e)))
			inImage := a.Have(
				"the coordinates of x belong to the chart image",
				"snd(e, x) ∈ image(snd(e), fst(e))",
				By(parts[2], set_image.FunInImage.At(f, domain, x)))
			patchesOpen := a.Have(
				"all minimizer patches are open",
				"«minimizer patch family»(M, ρ, c, e) ⊆ euclidean_topology(2 * M.dim + 1)",
				BySets())
			openH := a.Have(
				"the union of the minimizer patches is open",
				"⋃«minimizer patch family»(M, ρ, c, e) ∈ euclidean_topology(2 * M.dim + 1)",
				By(
					patchesOpen,
					euclidean_topology.EuclideanTopology.At(m),
					At(topological_space.UnionsOpen.Inst[Fun[Nat, Real]](), S, family)))
			intervalCentres := a.Have(
				"the union contains the diagonal over the entire closed interval",
				Statement{
					Binders: "∀s:real.", Hypotheses: []string{"-(&1 / &2) ≤ s", "s ≤ &3 / &2"},
					Conclusion: "«parameter vector»(M.dim, snd(e, x), snd(e, x), s) ∈ " +
						"⋃«minimizer patch family»(M, ρ, c, e)",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[Real]("s")
					b.Assume()
					patch := b.Have(
						"a local minimizer patch contains the diagonal at s",
						"∃O:set(num → real). "+
							"    «parameter vector»(M.dim, snd(e, x), snd(e, x), s) ∈ O ∧ «minimizer patch»(M, ρ, c, e, O)",
						By(given, At(ChordMinimizerLocalPatch, M, ρ, c, e, x, s)))
					b.Show(
						"the diagonal is in the union of the patches",
						BySets(patch))
				}))
			R, tube := a.ObtainAs[Set[Fun[Nat, Real]]](
				"take one open coordinate neighborhood that works over the closed parameter interval",
				"∃R:set(num → real). "+
					"    R ∈ euclidean_topology(M.dim) ∧ "+
					"    snd(e, x) ∈ R ∧ "+
					"    R ⊆ image(snd(e), fst(e)) ∧ "+
					"    (∀u v:(num → real). ∀s:real. "+
					"        u ∈ R ∧ v ∈ R ∧ -(&1 / &2) ≤ s ∧ s ≤ &3 / &2 ⇒ "+
					"        «parameter vector»(M.dim, u, v, s) ∈ ⋃«minimizer patch family»(M, ρ, c, e))",
				Named("R"),
				By(openH, openV, inImage, intervalCentres, At(PackedParameterTube, n, H, V, v)))
			box := a.Conjuncts(
				tube,
				"R is open",
				"R contains the coordinates of x",
				"R lies in the chart image",
				"packing points in R with a scalar in the interval lands in the union")
			chart := a.Have(
				"the compatible map e is a chart",
				"manifold_chart⟨M.dim⟩(M.topology, e)",
				By(parts[1], smooth_manifold.CompatibleChartIsChart.At(M, e)))
			inject := a.Have(
				"the map of the chart is injective",
				"injective_on(fst(e), snd(e))",
				By(parts[1], smooth_manifold.CompatibleChartInjective.At(M, e)))
			W, WDef := a.LetAs[Set[A]]("W", "«chart preimage»(e, R)")
			openW := a.Have(
				"the chart preimage of R is open",
				"W ∈ M.topology",
				WDef.Rw(),
				By(chart, box[0], At(smooth_manifold.ChartPreimageOpen, n, T, e, R)))
			xInW := a.Have(
				"x belongs to the chart preimage of R",
				"x ∈ W",
				WDef.Rw(),
				BySets(parts[2], box[1]))
			WInChart := a.Have(
				"W lies within the chart domain",
				"W ⊆ fst(e)",
				WDef.Rw(),
				BySets())
			imageW := a.Have(
				"the coordinates of W lie in R",
				"image(snd(e), W) ⊆ R",
				WDef.Rw(),
				BySets())
			local := a.Have(
				"throughout the union and the open parameter interval the minimum is strict and locally smooth",
				Statement{
					Binders: "∀u:(num → real).",
					Hypotheses: []string{
						"u ∈ ⋃«minimizer patch family»(M, ρ, c, e)",
						"-(&1 / &2) < u(2 * M.dim)",
						"u(2 * M.dim) < &3 / &2",
					},
					Conclusion: "«strictly minimizing coordinates»(M, ρ, c, e, u) ∧ " +
						"(∃O:set(num → real). " +
						"    u ∈ O ∧ " +
						"    vec_smooth_map_on⟨2 * M.dim + 1, M.dim⟩(O, " +
						"        λw:(num → real). snd(e, «decoded chord minimizer»(M, ρ, c, e, w))))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Real]]("u")
					within := b.Conjuncts(
						b.Assume(),
						"u lies in the patch union",
						"the scalar lies above the lower end",
						"the scalar lies below the upper end")
					O, patch := b.ObtainAs[Set[Fun[Nat, Real]]](
						"choose a minimizer patch containing u",
						"∃O:set(num → real). u ∈ O ∧ «minimizer patch»(M, ρ, c, e, O)",
						Named("O"),
						BySets(within[0]))
					properties := b.Have(
						"the patch is open, strict throughout the interval, and smooth on the restriction",
						"«minimizer patch»(M, ρ, c, e, O)",
						By(patch))
					data := b.Conjuncts(
						properties,
						"O is open",
						"the minimum is strict on the restriction",
						"the minimizer map is smooth there")
					vector := b.Have(
						"u lies in the ambient Euclidean space",
						"vec⟨2 * M.dim + 1⟩(u)",
						BySets(patch, euclidean_topology.OpenSubsetSpace.At(m, O)))
					restricted := b.Have(
						"u lies in the restriction of O to the parameter interval",
						"u ∈ O ∩ «parameter interval domain»(2 * M.dim + 1, 2 * M.dim)",
						BySets(patch, vector, within[1], within[2]))
					b.Show(
						"use that patch at u",
						SplitConj(
							Case(
								"the minimum is strict at u",
								By(patch, within[1], within[2], data[1].At(u))),
							Case(
								"the patch restriction is a smooth neighborhood at u",
								Witness(b.TermAs[Set[Fun[Nat, Real]]]("O ∩ «parameter interval domain»(2 * M.dim + 1, 2 * M.dim)")),
								By(restricted, data[2]))))
				}))
			packing := a.Conjuncts(
				At(ChordParameterPacking, n),
				"packing gives the two coordinate blocks and the scalar",
				"repacking the coordinates recovers the parameter vector")
			strict := a.Have(
				"the weighted minimizer is strict for all endpoints in W and all permitted parameters",
				Statement{
					Binders:    "∀p q:A. ∀s:real.",
					Hypotheses: []string{"p ∈ W", "q ∈ W", "-(&1 / &2) < s", "s < &3 / &2"},
					Conclusion: "chord_minimizer(M, ρ, c, p, q, s) ∈ fst(e) ∧ " +
						"(∀z:A. " +
						"    z ∈ ⋃M.topology ∧ z ≠ chord_minimizer(M, ρ, c, p, q, s) ⇒ " +
						"    «weighted distance»(M, ρ, c, p, q, s, chord_minimizer(M, ρ, c, p, q, s)) < " +
						"    «weighted distance»(M, ρ, c, p, q, s, z))",
				},
				Derive(func(b *Argument) {
					p, q := b.FixAs[A]("p"), b.FixAs[A]("q")
					s := b.FixAs[Real]("s")
					parameters := b.Assume()
					coordinates := b.Have(
						"the endpoints lie in the chart with coordinates in R",
						"snd(e, p) ∈ R ∧ snd(e, q) ∈ R ∧ p ∈ fst(e) ∧ q ∈ fst(e)",
						BySets(parameters, WDef))
					vectors := b.Have(
						"the endpoint coordinates are n-vectors",
						"vec⟨M.dim⟩(snd(e, p)) ∧ vec⟨M.dim⟩(snd(e, q))",
						BySets(coordinates, box[0], euclidean_topology.OpenSubsetSpace.At(n, R)))
					u := b.TermAs[Fun[Nat, Real]]("snd(e, p)")
					v := b.TermAs[Fun[Nat, Real]]("snd(e, q)")
					w := b.TermAs[Fun[Nat, Real]]("«parameter vector»(M.dim, snd(e, p), snd(e, q), s)")
					wBlocks := b.Have(
						"the packed vector has the two endpoint coordinates and scalar s",
						"vec⟨2 * M.dim + 1⟩(«parameter vector»(M.dim, snd(e, p), snd(e, q), s)) ∧ "+
							"«first block»(M.dim, «parameter vector»(M.dim, snd(e, p), snd(e, q), s)) = snd(e, p) ∧ "+
							"«second block»(M.dim, «parameter vector»(M.dim, snd(e, p), snd(e, q), s)) = snd(e, q) ∧ "+
							"«parameter vector»(M.dim, snd(e, p), snd(e, q), s, 2 * M.dim) = s",
						By(vectors, packing[0].At(u, v, s)))
					closed := b.Have(
						"the scalar belongs to the closed parameter interval",
						"-(&1 / &2) ≤ s ∧ s ≤ &3 / &2",
						ByArith(parameters))
					inH := b.Have(
						"the packed vector belongs to the union of minimizer patches",
						"«parameter vector»(M.dim, snd(e, p), snd(e, q), s) ∈ ⋃«minimizer patch family»(M, ρ, c, e)",
						By(closed, coordinates, box[3].At(u, v, s)))
					inside := b.Have(
						"its scalar entry lies in the open parameter interval",
						"-(&1 / &2) < «parameter vector»(M.dim, snd(e, p), snd(e, q), s, 2 * M.dim) ∧ "+
							"«parameter vector»(M.dim, snd(e, p), snd(e, q), s, 2 * M.dim) < &3 / &2",
						ByArith(parameters, wBlocks))
					decoded := b.Have(
						"the decoded problem has a strict minimizer in the chart",
						"«strictly minimizing coordinates»(M, ρ, c, e, «parameter vector»(M.dim, snd(e, p), snd(e, q), s))",
						By(inH, inside, local.At(w)))
					pRead := b.Have(
						"the inverse first-block coordinate recovers p",
						"inverse_on(fst(e), "+
							"    snd(e), "+
							"    «first block»(M.dim, «parameter vector»(M.dim, snd(e, p), snd(e, q), s))) = "+
							"p",
						By(inject, coordinates, wBlocks, functions.InverseOnLeft.At(domain, f, p)))
					qRead := b.Have(
						"the inverse second-block coordinate recovers q",
						"inverse_on(fst(e), "+
							"    snd(e), "+
							"    «second block»(M.dim, «parameter vector»(M.dim, snd(e, p), snd(e, q), s))) = "+
							"q",
						By(inject, coordinates, wBlocks, functions.InverseOnLeft.At(domain, f, q)))
					b.Show(
						"the decoded minimization is the one at p, q and s",
						By(Normalized, decoded, pRead, qRead, wBlocks))
				}))
			minimizer := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]](
				"λw:(num → real). snd(e, «decoded chord minimizer»(M, ρ, c, e, w))")
			localSmooth := a.Have(
				"every point of the packed domain has a neighborhood on which the minimizer map is smooth",
				Statement{
					Binders: "∀w:(num → real).", Hypotheses: []string{"w ∈ «packed minimizer domain»(M, e, W)"},
					Conclusion: "∃O:set(num → real). " +
						"    w ∈ O ∧ " +
						"    vec_smooth_map_on⟨2 * M.dim + 1, M.dim⟩(O, " +
						"        λw:(num → real). snd(e, «decoded chord minimizer»(M, ρ, c, e, w)))",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Fun[Nat, Real]]("w")
					wIn := b.Assume()
					reads := b.Have(
						"the parameter vector has endpoint blocks in R and scalar in the open interval",
						"vec⟨2 * M.dim + 1⟩(w) ∧ "+
							"«first block»(M.dim, w) ∈ R ∧ "+
							"«second block»(M.dim, w) ∈ R ∧ "+
							"-(&1 / &2) < w(2 * M.dim) ∧ "+
							"w(2 * M.dim) < &3 / &2",
						BySets(wIn, imageW))
					closed := b.Have(
						"the scalar belongs to the closed parameter interval",
						"-(&1 / &2) ≤ w(2 * M.dim) ∧ w(2 * M.dim) ≤ &3 / &2",
						ByArith(reads))
					packed := b.Have(
						"packing the two endpoint blocks and the scalar recovers w",
						"«parameter vector»(M.dim, «first block»(M.dim, w), «second block»(M.dim, w), w(2 * M.dim)) = w",
						By(reads, packing[1].At(w)))
					inUnion := b.Have(
						"packing the endpoint blocks with the scalar lands in the union",
						"«parameter vector»(M.dim, «first block»(M.dim, w), «second block»(M.dim, w), w(2 * M.dim)) ∈ "+
							"⋃«minimizer patch family»(M, ρ, c, e)",
						By(
							reads,
							closed,
							box[3].At(b.TermAs[Fun[Nat, Real]]("«first block»(M.dim, w)"),
								b.TermAs[Fun[Nat, Real]]("«second block»(M.dim, w)"), b.TermAs[Real]("w(2 * M.dim)"))))
					inH := b.Have(
						"w belongs to the union",
						"w ∈ ⋃«minimizer patch family»(M, ρ, c, e)",
						By(packed, inUnion))
					b.Show(
						"read the smooth local representation at w",
						By(reads, inH, local.At(w)))
				}))
			a.Show(
				"W is a neighborhood with strict and smoothly varying minima in the fixed chart",
				Witness(W),
				By(
					xInW,
					openW,
					WInChart,
					parts[1],
					strict,
					localSmooth,
					At(
						vec_smooth.VecSmoothMapLocal,
						m,
						n,
						a.TermAs[Set[Fun[Nat, Real]]]("«packed minimizer domain»(M, e, W)"),
						minimizer)))
		})
		return ctx.Theorem(headline, func(
			a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], partition Fact,
		) {
			toEndpoint := ctx.AtTypeVars(endpoint, TypeBinder.BindA[A]())
			a.Show(
				"the endpoints and diagonal are fixed and each point has a minimizer chart",
				SplitConjAll(
					Case(
						"each endpoint minimizes its own distance",
						Derive(func(b *Argument) {
							p, q := b.FixAs[A]("p"), b.FixAs[A]("q")
							carriers := b.Conjuncts(
								b.Assume(),
								"p belongs to the manifold",
								"q belongs to the manifold")
							zero := b.Have(
								"at parameter zero the objective is the distance from p",
								Statement{
									Binders: "∀z:A.",
									Hypotheses: []string{
										"z ∈ ⋃M.topology",
									},
									Conclusion: "«weighted distance»(M, ρ, c, p, q, &0, z) = chord_distance⟨M.dim⟩(ρ, c, p, z)",
								},
								ByArith())
							one := b.Have(
								"at parameter one the objective is the distance from q",
								Statement{
									Binders: "∀z:A.",
									Hypotheses: []string{
										"z ∈ ⋃M.topology",
									},
									Conclusion: "«weighted distance»(M, ρ, c, p, q, &1, z) = chord_distance⟨M.dim⟩(ρ, c, q, z)",
								},
								ByArith())
							b.Show(
								"choose the minimum at each endpoint",
								SplitConj(
									Case(
										"parameter zero gives p",
										By(partition, carriers[0], zero, At(toEndpoint, M, ρ, c, p, q, p, b.TermAs[Real]("&0")))),
									Case(
										"parameter one gives q",
										By(partition, carriers[1], one, At(toEndpoint, M, ρ, c, p, q, q, b.TermAs[Real]("&1"))))))
						})),
					Case(
						"on the diagonal the objective is the same distance for any scalar",
						Derive(func(b *Argument) {
							p := b.FixAs[A]("p")
							s := b.FixAs[Real]("s")
							carrier := b.Assume()
							value := b.Have(
								"the equal terms combine to the distance from p",
								Statement{
									Binders: "∀z:A.",
									Hypotheses: []string{
										"z ∈ ⋃M.topology",
									},
									Conclusion: "«weighted distance»(M, ρ, c, p, p, s, z) = chord_distance⟨M.dim⟩(ρ, c, p, z)",
								},
								ByArith())
							b.Show(
								"the unique minimizer is p",
								By(partition, carrier, value, At(toEndpoint, M, ρ, c, p, p, p, s)))
						})),
					Case(
						"every manifold point has the required chart neighborhood",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							carrier := b.Assume()
							smooth := b.Have(
								"M is a smooth manifold",
								"smooth_manifold_on(M)",
								By(partition, At(ChartPartitionDef, M, ρ, c)))
							atlas := b.Have(
								"the smooth atlas covers the manifold",
								"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
								By(smooth, At(smooth_manifold.SmoothManifoldOn, M)))
							e, chart := b.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
								"take a compatible chart containing x",
								"∃e:prod(set(A), A → num → real). compatible_chart(M, e) ∧ x ∈ fst(e)",
								Named("e"),
								By(atlas, carrier, At(smooth_manifold.CompatibleChartAround, M, x)))
							W, suitable := b.ObtainAs[Set[A]](
								"build a minimizer neighborhood using this chart",
								"∃W:set(A). x ∈ W ∧ «minimizer chart»(M, ρ, c, W, e)",
								Named("W"),
								By(partition, chart, At(ctx.AtTypeVars(chartNeighborhood, TypeBinder.BindA[A]()), M, ρ, c, e, x)))
							b.Show(
								"use W and its chart e",
								Witness(W),
								Witness(e),
								By(suitable))
						}))))
		})
	}),
	Reading: "In each chart the positive-definite last-variable Hessian gives a " +
		"local smooth stationary branch. Compact localization puts every minimizing " +
		"contender in the branch's chart neighborhood. A tube over the closed parameter " +
		"interval gives one neighborhood for all the prescribed parameter values.",
})}

// ChordMinimizerEscapeBound bounds the distance from the first endpoint to
// every point whose weighted distance is at most that of the second endpoint.
var ChordMinimizerEscapeBound = chordMinimizerEscapeBoundThm{family.Add(registry.ProofEntry{
	Name: "ChordMinimizerEscapeBound",
	Key:  "prop_ce705ff2b265ddc4",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p q z:A. " +
			"∀s:real.",
		Hypotheses: []string{
			"chart_partition(M, ρ, c)",
			"p ∈ ⋃M.topology",
			"q ∈ ⋃M.topology",
			"z ∈ ⋃M.topology",
			"-(&1 / &2) < s",
			"s < &3 / &2",
			"«weighted distance»(M, ρ, c, p, q, s, z) ≤ «weighted distance»(M, ρ, c, p, q, s, q)",
		},
		Conclusion: "chord_distance⟨M.dim⟩(ρ, c, p, z) ≤ &5 * chord_distance⟨M.dim⟩(ρ, c, p, q)",
		Abbrev: Abbrev{
			{Name: "escape combination", Text: "λs a b c:real. " +
				"    (&1 - &2 * s) * a + (&2 * s) * b + (&4 * s * s - &2 * s) * c"},
			{Name: "squared difference", Text: "λa b:real. (a - b) * (a - b)"},
			{Name: "chord coordinate", Text: "λk:num. λx:A. λi:num. ρ(k, x) * snd(c(k), x, i)"},
			{Name: "coordinate square", Text: "λk:num. λx y:A. λi:num. " +
				"    «squared difference»(«chord coordinate»(k, x, i), «chord coordinate»(k, y, i))"},
			{Name: "chord term", Text: "λk:num. λx y:A. " +
				"    «squared difference»(ρ(k, x), ρ(k, y)) + Σ_{i<M.dim} «coordinate square»(k, x, y, i)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		scalar := ctx.Lemma(
			"∀s a b c:real. "+
				"    &0 ≤ "+
				"    «escape combination»(s, "+
				"        «squared difference»(a, c), "+
				"        «squared difference»(b, c), "+
				"        «squared difference»(a, b))",
			func(arg *Argument, s, a, b, c *Expr[Real]) {
				arg.Show(
					"the combination is the square of the displaced scalar difference",
					ByArith(real_order_ring.SquareNonneg.At(arg.TermAs[Real]("c - a - &2 * s * (b - a)"))))
			})
		sum := ctx.Lemma(Statement{
			Binders:    "∀N:num. ∀f g h:(num → real). ∀a b c:real.",
			Hypotheses: []string{"∀i:num. i < N ⇒ &0 ≤ a * f(i) + b * g(i) + c * h(i)"},
			Conclusion: "&0 ≤ a * (Σ_{i<N} f(i)) + b * (Σ_{i<N} g(i)) + c * Σ_{i<N} h(i)",
		}, func(
			arg *Argument,
			N *Expr[Nat],
			f, g, h *Arrow[Nat, Real],
			a, b, c *Expr[Real],
			pointwise Fact,
		) {
			arg.Show(
				"the linear combination is the sum of the nonnegative terms",
				Simp(Fwd(num_segment.FiniteBelowStrict), Fwd(real_sum.ScalarLeft), Fwd(real_sum.Add)),
				By(
					pointwise,
					real_sum.Nonneg.At(
						arg.TermAs[Set[Nat]]("{i:num | i < N}"),
						arg.TermAs[Fun[Nat, Real]]("λi:num. a * f(i) + b * g(i) + c * h(i)"))))
		})
		block := ctx.Lemma(
			"∀M:manifold_ops(A). "+
				"∀ρ:(num → A → real). "+
				"∀c:(num → prod(set(A), A → num → real)). "+
				"∀p q z:A. "+
				"∀s:real. "+
				"∀k:num. "+
				"    &0 ≤ "+
				"    «escape combination»(s, «chord term»(k, p, z), «chord term»(k, q, z), «chord term»(k, p, q))",
			func(
				a *Argument,
				M *Expr[ManifoldOps[A]],
				ρ *Arrow2[Nat, A, Real],
				c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
				p, q, z *Expr[A],
				s *Expr[Real],
				k *Expr[Nat],
			) {
				weight := a.Have(
					"the scalar estimate applies to the three weights",
					"&0 ≤ "+
						"«escape combination»(s, "+
						"    «squared difference»(ρ(k, p), ρ(k, z)), "+
						"    «squared difference»(ρ(k, q), ρ(k, z)), "+
						"    «squared difference»(ρ(k, p), ρ(k, q)))",
					By(At(scalar, s, a.TermAs[Real]("ρ(k, p)"), a.TermAs[Real]("ρ(k, q)"), a.TermAs[Real]("ρ(k, z)"))))
				coordinates := a.Have(
					"the scalar estimate applies at each weighted chart coordinate",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < M.dim"},
						Conclusion: "&0 ≤ " +
							"«escape combination»(s, " +
							"    «coordinate square»(k, p, z, i), " +
							"    «coordinate square»(k, q, z, i), " +
							"    «coordinate square»(k, p, q, i))",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						b.Assume()
						b.Show(
							"apply the completed square to the coordinate values",
							By(At(
								scalar, s,
								b.TermAs[Real]("«chord coordinate»(k, p, i)"),
								b.TermAs[Real]("«chord coordinate»(k, q, i)"),
								b.TermAs[Real]("«chord coordinate»(k, z, i)"))))
					}))
				coordinateSum := a.Have(
					"summing over the chart coordinates preserves the estimate",
					"&0 ≤ "+
						"«escape combination»(s, "+
						"    Σ_{i<M.dim} «coordinate square»(k, p, z, i), "+
						"    Σ_{i<M.dim} «coordinate square»(k, q, z, i), "+
						"    Σ_{i<M.dim} «coordinate square»(k, p, q, i))",
					By(
						coordinates,
						At(
							sum, a.TermAs[Nat]("M.dim"),
							a.TermAs[Fun[Nat, Real]]("λi:num. «coordinate square»(k, p, z, i)"),
							a.TermAs[Fun[Nat, Real]]("λi:num. «coordinate square»(k, q, z, i)"),
							a.TermAs[Fun[Nat, Real]]("λi:num. «coordinate square»(k, p, q, i)"),
							a.TermAs[Real]("&1 - &2 * s"),
							a.TermAs[Real]("&2 * s"),
							a.TermAs[Real]("&4 * s * s - &2 * s"))))
				a.Show(
					"add the weight and coordinate estimates",
					ByArith(weight, coordinateSum))
			})
		prefix := ctx.Lemma(
			"∀M:manifold_ops(A). "+
				"∀ρ:(num → A → real). "+
				"∀c:(num → prod(set(A), A → num → real)). "+
				"∀p q z:A. "+
				"∀s:real. "+
				"∀N:num. "+
				"    &0 ≤ "+
				"    «escape combination»(s, "+
				"        Σ_{k<N} «chord term»(k, p, z), "+
				"        Σ_{k<N} «chord term»(k, q, z), "+
				"        Σ_{k<N} «chord term»(k, p, q))",
			func(
				a *Argument,
				M *Expr[ManifoldOps[A]],
				ρ *Arrow2[Nat, A, Real],
				c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
				p, q, z *Expr[A],
				s *Expr[Real],
				N *Expr[Nat],
			) {
				blocks := a.Have(
					"each chart contributes a nonnegative combination of its chord terms",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"k < N"},
						Conclusion: "&0 ≤ " +
							"«escape combination»(s, «chord term»(k, p, z), «chord term»(k, q, z), «chord term»(k, p, q))",
					},
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						b.Assume()
						b.Show(
							"read the estimate for this chart",
							By(At(ctx.AtTypeVars(block, TypeBinder.BindA[A]()), M, ρ, c, p, q, z, s, k)))
					}))
				a.Show(
					"summing the chart estimates gives the estimate for the prefix",
					By(
						blocks,
						At(
							sum, N,
							a.TermAs[Fun[Nat, Real]]("λk:num. «chord term»(k, p, z)"),
							a.TermAs[Fun[Nat, Real]]("λk:num. «chord term»(k, q, z)"),
							a.TermAs[Fun[Nat, Real]]("λk:num. «chord term»(k, p, q)"),
							a.TermAs[Real]("&1 - &2 * s"),
							a.TermAs[Real]("&2 * s"),
							a.TermAs[Real]("&4 * s * s - &2 * s"))))
			})
		tail := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀p:A.",
			Hypotheses: []string{"chart_partition(M, ρ, c)", "p ∈ ⋃M.topology"},
			Conclusion: "∃N:num. ∀k:num. N ≤ k ⇒ ρ(k, p) = &0",
		}, func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
			partition Fact,
			p *Expr[A],
			inManifold Fact,
		) {
			_, N, near := a.Obtain2As[Set[A], Nat](
				"the partition has zero tail on a neighborhood of p",
				"∃O:set(A). ∃N:num. O ∈ M.topology ∧ p ∈ O ∧ (∀y:A. ∀k:num. y ∈ O ∧ N ≤ k ⇒ ρ(k, y) = &0)",
				Named("O", "N"),
				By(inManifold, partition, ChartPartitionDef.At(M, ρ, c)))
			parts := a.Conjuncts(
				near,
				"the neighborhood is open",
				"p lies in the neighborhood",
				"the weights vanish on the tail")
			a.Take(N)
			k := a.FixAs[Nat]("k")
			beyond := a.Assume()
			a.Show(
				"the tail vanishes at p",
				By(parts[2].At(p, k), beyond, parts[1]))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
			p, q, z *Expr[A],
			s *Expr[Real],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the weights form a chart partition",
				"p lies on the manifold",
				"q lies on the manifold",
				"z lies on the manifold",
				"s is above the lower endpoint",
				"s is below the upper endpoint",
				"the weighted distance at z is at most the value at q")
			partition, pIn, qIn, zIn := parts[0], parts[1], parts[2], parts[3]
			lower, upper, competes := parts[4], parts[5], parts[6]
			tailOf := ctx.AtTypeVars(tail, TypeBinder.BindA[A]())
			_, pTail := a.ObtainAs[Nat](
				"choose a cutoff for p",
				"∃N:num. ∀k:num. N ≤ k ⇒ ρ(k, p) = &0",
				Named("N₁"),
				By(partition, pIn, At(tailOf, M, ρ, c, p)))
			_, qTail := a.ObtainAs[Nat](
				"choose a cutoff for q",
				"∃N:num. ∀k:num. N ≤ k ⇒ ρ(k, q) = &0",
				Named("N₂"),
				By(partition, qIn, At(tailOf, M, ρ, c, q)))
			_, zTail := a.ObtainAs[Nat](
				"choose a cutoff for z",
				"∃N:num. ∀k:num. N ≤ k ⇒ ρ(k, z) = &0",
				Named("N₃"),
				By(partition, zIn, At(tailOf, M, ρ, c, z)))
			K, cutoff := a.LetAs[Nat]("K", "N₁ + N₂ + N₃")
			tails := a.Have(
				"the sum of the three cutoffs works for all three points",
				"∀k:num. K ≤ k ⇒ ρ(k, p) = &0 ∧ ρ(k, q) = &0 ∧ ρ(k, z) = &0",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					past := b.Assume()
					limits := b.Have(
						"k is past each cutoff",
						"N₁ ≤ k ∧ N₂ ≤ k ∧ N₃ ≤ k",
						ByArith(past, cutoff))
					b.Show(
						"all three tails vanish",
						By(pTail.At(k), qTail.At(k), zTail.At(k), limits))
				}))
			pz := a.Have(
				"the common prefix computes the distance from p to z",
				"chord_distance⟨M.dim⟩(ρ, c, p, z) = Σ_{k<K} «chord term»(k, p, z)",
				By(tails, At(ChordDistanceFinitePrefix, M, ρ, c, p, z, K)))
			qz := a.Have(
				"the common prefix computes the distance from q to z",
				"chord_distance⟨M.dim⟩(ρ, c, q, z) = Σ_{k<K} «chord term»(k, q, z)",
				By(tails, At(ChordDistanceFinitePrefix, M, ρ, c, q, z, K)))
			pq := a.Have(
				"the common prefix computes the squared distance of the endpoints",
				"chord_distance⟨M.dim⟩(ρ, c, p, q) = Σ_{k<K} «chord term»(k, p, q)",
				By(tails, At(ChordDistanceFinitePrefix, M, ρ, c, p, q, K)))
			combination := a.Have(
				"the completed-square bound holds for the three chord distances",
				"&0 ≤ "+
					"«escape combination»(s, "+
					"    chord_distance⟨M.dim⟩(ρ, c, p, z), "+
					"    chord_distance⟨M.dim⟩(ρ, c, q, z), "+
					"    chord_distance⟨M.dim⟩(ρ, c, p, q))",
				By(pq, pz, qz, At(ctx.AtTypeVars(prefix, TypeBinder.BindA[A]()), M, ρ, c, p, q, z, s, K)))
			distance := PartitionChordDistance.At(M, ρ, c)
			diagonal := a.Have(
				"the second endpoint has zero distance from itself",
				"chord_distance⟨M.dim⟩(ρ, c, q, q) = &0",
				By(partition, qIn, distance))
			nonneg := a.Have(
				"the endpoint distance is nonnegative",
				"&0 ≤ chord_distance⟨M.dim⟩(ρ, c, p, q)",
				By(partition, pIn, qIn, distance))
			factors := a.Have(
				"both factors vanishing at an endpoint of the parameter interval are positive in its interior",
				"&0 < &1 + &2 * s ∧ &0 < &3 - &2 * s",
				ByArith(lower, upper))
			cap := a.Have(
				"their positive product bounds the quadratic coefficient by five",
				"&4 * s * s - &4 * s + &2 ≤ &5",
				Derive(func(b *Argument) {
					product := b.Have(
						"the product of the two factors is positive",
						"&0 < (&1 + &2 * s) * (&3 - &2 * s)",
						By(
							factors,
							real_order_ring.MulPos.At(b.TermAs[Real]("&1 + &2 * s"), b.TermAs[Real]("&3 - &2 * s"))))
					b.Show(
						"expand the product",
						ByArith(product))
				}))
			bound := a.Have(
				"compare the completed square at z with the value at q",
				"chord_distance⟨M.dim⟩(ρ, c, p, z) ≤ "+
					"(&4 * s * s - &4 * s + &2) * chord_distance⟨M.dim⟩(ρ, c, p, q)",
				ByArith(combination, diagonal, competes))
			a.Show(
				"the distance of the competitor is at most five times the endpoint distance",
				ByArith(cap, nonneg, bound))
		})
	}),
})}

// ChordDistanceContinuous makes the chord distance a continuous function
// on the product of the manifold with itself.
var ChordDistanceContinuous = chordDistanceContinuousThm{family.Add(registry.ProofEntry{
	Name: "ChordDistanceContinuous",
	Key:  "prop_983c5f1d8d4242a9",
	Build: family.Sections(Statement{
		Binders:    "∀M:manifold_ops(A). ∀ρ:(num → A → real). ∀c:(num → prod(set(A), A → num → real)).",
		Hypotheses: []string{"chart_partition(M, ρ, c)"},
		Conclusion: "continuous_map(product_topology(M.topology, M.topology), " +
			"    real_topology, " +
			"    «joint chord distance»)",
		Abbrev: Abbrev{
			{Name: "squared difference", Text: "λa b:real. (a - b) * (a - b)"},
			{Name: "chord coordinate", Text: "λk:num. λx:A. λi:num. ρ(k, x) * snd(c(k))(x, i)"},
			{Name: "coordinate square", Text: "λk:num. λx y:A. λi:num. " +
				"    «squared difference»(«chord coordinate»(k, x, i), «chord coordinate»(k, y, i))"},
			{Name: "chord term", Text: "λk:num. λx y:A. " +
				"    «squared difference»(ρ(k, x), ρ(k, y)) + Σ_{i<M.dim} «coordinate square»(k, x, y, i)"},
			{Name: "distance prefix", Text: "λN:num. λw:prod(A, A). Σ_{k<N} «chord term»(k, fst(w), snd(w))"},
			{Name: "joint chord distance", Text: "λw:prod(A, A). chord_distance⟨M.dim⟩(ρ, c, fst(w), snd(w))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		square := ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀f:(A → real).",
			Hypotheses: []string{"is_topology(T)", "continuous_map(T, real_topology, f)"},
			Conclusion: "continuous_map(product_topology(T, T), " +
				"    real_topology, " +
				"    λw:prod(A, A). «squared difference»(f(fst(w)), f(snd(w))))",
		}, func(a *Argument, T *Expr[Set[Set[A]]], f *Arrow[A, Real], given Fact) {
			parts := a.Conjuncts(
				given,
				"T is a topology",
				"f is continuous")
			topology, fContinuous := parts[0], parts[1]
			product := a.TermAs[Set[Set[Prod[A, A]]]]("product_topology(T, T)")
			reals := a.TermAs[Set[Set[Real]]]("real_topology")
			productIsTopology := product_topology.ProductTopology.At(T, T)
			first := a.TermAs[Fun[Prod[A, A], A]]("fst")
			second := a.TermAs[Fun[Prod[A, A], A]]("snd")
			firstValue := a.Have(
				"the value of f at the first component is continuous",
				"continuous_map(product_topology(T, T), real_topology, f ∘ fst)",
				By(
					fContinuous,
					product_topology.FstContinuous.At(T, T),
					continuous.Compose.At(product, T, first, reals, f)))
			secondValue := a.Have(
				"the value of f at the second component is continuous",
				"continuous_map(product_topology(T, T), real_topology, f ∘ snd)",
				By(
					fContinuous,
					product_topology.SndContinuous.At(T, T),
					continuous.Compose.At(product, T, second, reals, f)))
			difference := a.Have(
				"the difference of the two component values is continuous",
				"continuous_map(product_topology(T, T), real_topology, λw:prod(A, A). (f ∘ fst)(w) - (f ∘ snd)(w))",
				By(
					topology,
					firstValue,
					secondValue,
					productIsTopology,
					real_valued.ContinuousRealSub.At(
						product,
						a.TermAs[Fun[Prod[A, A], Real]]("f ∘ fst"),
						a.TermAs[Fun[Prod[A, A], Real]]("f ∘ snd"))))
			difference = a.Simplified(difference, Fwd(functions.ComposeApply))
			d := a.TermAs[Fun[Prod[A, A], Real]]("λw:prod(A, A). f(fst(w)) - f(snd(w))")
			a.Show(
				"multiply the continuous difference by itself",
				By(topology, difference, productIsTopology, real_valued.ContinuousRealMul.At(product, d, d)))
		})
		prefix := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀N:num.",
			Hypotheses: []string{"chart_partition(M, ρ, c)"},
			Conclusion: "continuous_map(product_topology(M.topology, M.topology), " +
				"    real_topology, " +
				"    λw:prod(A, A). «distance prefix»(N, w))",
		}, func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
			N *Expr[Nat],
			partition Fact,
		) {
			topology := a.TermAs[Set[Set[A]]]("M.topology")
			product := a.TermAs[Set[Set[Prod[A, A]]]]("product_topology(M.topology, M.topology)")
			dim := a.TermAs[Nat]("M.dim")
			manifold := a.Have(
				"the manifold carries a topology",
				"is_topology(M.topology)",
				By(partition, ChartPartitionDef.At(M, ρ, c), smooth_manifold.SmoothManifoldOn.At(M)))
			productTopology := a.Have(
				"the product carries a topology",
				"is_topology(product_topology(M.topology, M.topology))",
				By(manifold, product_topology.ProductTopology.At(topology, topology)))
			continuousSquare := ctx.AtTypeVars(square, TypeBinder.BindA[A]())
			terms := a.Have(
				"each chart contributes a continuous function on the product",
				Statement{
					Binders:    "∀k:num.",
					Hypotheses: []string{"k < N"},
					Conclusion: "continuous_map(product_topology(M.topology, M.topology), " +
						"    real_topology, " +
						"    λw:prod(A, A). «chord term»(k, fst(w), snd(w)))",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					b.Assume()
					weight := b.TermAs[Fun[A, Real]]("ρ(k)")
					weightContinuous := b.Have(
						"the weight is continuous because it is smooth",
						"continuous_map(M.topology, real_topology, ρ(k))",
						By(partition, ChartPartitionDef.At(M, ρ, c), smooth_manifold.FunctionContinuous.At(M, weight)))
					weightTerm := b.Have(
						"the squared difference of the weights is continuous",
						"continuous_map(product_topology(M.topology, M.topology), "+
							"    real_topology, "+
							"    λw:prod(A, A). «squared difference»(ρ(k, fst(w)), ρ(k, snd(w))))",
						By(manifold, weightContinuous, At(continuousSquare, topology, weight)))
					coordinates := b.Have(
						"each squared difference of weighted chart coordinates is continuous",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < M.dim"},
							Conclusion: "continuous_map(product_topology(M.topology, M.topology), " +
								"    real_topology, " +
								"    λw:prod(A, A). «coordinate square»(k, fst(w), snd(w), i))",
						},
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							d.Assume()
							feature := d.TermAs[Fun[A, Real]]("λx:A. «chord coordinate»(k, x, i)")
							featureContinuous := d.Have(
								"the weighted coordinate is smooth and hence continuous",
								"continuous_map(M.topology, real_topology, λx:A. «chord coordinate»(k, x, i))",
								By(
									partition,
									At(WeightedChartCoordinateSmooth, M, ρ, c, k, i),
									smooth_manifold.FunctionContinuous.At(M, feature)))
							d.Show(
								"take the squared difference of its two values",
								By(manifold, featureContinuous, At(continuousSquare, topology, feature)))
						}))
					coordinateSum := b.Have(
						"the sum of the coordinate terms is continuous",
						"continuous_map(product_topology(M.topology, M.topology), "+
							"    real_topology, "+
							"    λw:prod(A, A). Σ_{i<M.dim} «coordinate square»(k, fst(w), snd(w), i))",
						By(
							productTopology,
							coordinates,
							real_valued.ContinuousRealSum.At(
								product,
								b.TermAs[Fun2[Nat, Prod[A, A], Real]](
									"λi:num. λw:prod(A, A). «coordinate square»(k, fst(w), snd(w), i)"),
								dim)))
					b.Show(
						"add the weight term and the sum of coordinate terms",
						By(
							productTopology,
							weightTerm,
							coordinateSum,
							real_valued.ContinuousRealAdd.At(
								product,
								b.TermAs[Fun[Prod[A, A], Real]](
									"λw:prod(A, A). «squared difference»(ρ(k, fst(w)), ρ(k, snd(w)))"),
								b.TermAs[Fun[Prod[A, A], Real]](
									"λw:prod(A, A). Σ_{i<M.dim} «coordinate square»(k, fst(w), snd(w), i)"))))
				}))
			a.Show(
				"the finite prefix is the sum of the chart terms",
				By(
					productTopology,
					terms,
					real_valued.ContinuousRealSum.At(
						product,
						a.TermAs[Fun2[Nat, Prod[A, A], Real]]("λk:num. λw:prod(A, A). «chord term»(k, fst(w), snd(w))"),
						N)))
		})
		local := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀S:set(set(B)). ∀f g:(A → B). ∀U:set(A). ∀x:A.",
			Hypotheses: []string{
				"is_topology(T)", "U ∈ T", "x ∈ U", "continuous_map_at(T, S, g, x)",
				"∀y:A. y ∈ U ⇒ f(y) = g(y)",
			},
			Conclusion: "continuous_map_at(T, S, f, x)",
		}, func(a *Argument, T *Expr[Set[Set[A]]], S *Expr[Set[Set[B]]], f, g *Arrow[A, B],
			U *Expr[Set[A]], x *Expr[A], given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"T is a topology",
				"U is open",
				"x lies in U",
				"g is continuous at x",
				"the functions agree on U")
			topology, open, inU, continuousAt, equal := parts[0], parts[1], parts[2], parts[3], parts[4]
			definition := continuous.ContinuousMapAtDef.At(T, S, g, x)
			a.Do(Simp(Fwd(continuous.ContinuousMapAtDef)),
				SplitConjAll(
					Case(
						"x lies in the source space",
						By(continuousAt, definition)),
					Case(
						"f(x) equals g(x) in the target space",
						By(continuousAt, equal.At(x), inU, definition)),
					Case(
						"continuity passes to f on the intersection with U",
						Derive(func(b *Argument) {
							b.FixAs[Set[B]]("V")
							aroundF := b.Assume()
							aroundG := b.Have(
								"V is open and contains g(x)",
								"V ∈ S ∧ g(x) ∈ V",
								By(Normalized, equal.At(x), inU, aroundF))
							W, mapping := b.ObtainAs[Set[A]](
								"g sends a neighborhood of x into V",
								"∃W:set(A). W ∈ T ∧ x ∈ W ∧ (∀y:A. y ∈ W ⇒ g(y) ∈ V)",
								Named("W"),
								By(continuousAt, aroundG, definition))
							neighborhood := b.Conjuncts(
								mapping,
								"W is open",
								"x lies in W",
								"g sends W into V")
							b.Take(b.TermAs[Set[A]]("U ∩ W"))
							b.Do(SplitConjAll(
								Case(
									"the intersection is open",
									By(topology, open, neighborhood[0], topological_space.InterOpen.At(T, U, W))),
								Case(
									"x lies in the intersection",
									BySets(inU, neighborhood[1])),
								Case(
									"f sends the intersection into V",
									Derive(func(d *Argument) {
										y := d.FixAs[A]("y")
										inBoth := d.Assume()
										memberships := d.Have(
											"y lies in both neighborhoods",
											"y ∈ U ∧ y ∈ W",
											BySets(inBoth))
										d.Show(
											"f agrees with g at y",
											By(Normalized, equal.At(y), neighborhood[2].At(y), memberships))
									}))))
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], partition Fact,
		) {
			topology := a.TermAs[Set[Set[A]]]("M.topology")
			product := a.TermAs[Set[Set[Prod[A, A]]]]("product_topology(M.topology, M.topology)")
			carrier := a.TermAs[Set[A]]("⋃M.topology")
			reals := a.TermAs[Set[Set[Real]]]("real_topology")
			distance := a.TermAs[Fun[Prod[A, A], Real]]("«joint chord distance»")
			manifold := a.Have(
				"the manifold carries a topology",
				"is_topology(M.topology)",
				By(partition, ChartPartitionDef.At(M, ρ, c), smooth_manifold.SmoothManifoldOn.At(M)))
			productTopology := a.Have(
				"the product carries a topology",
				"is_topology(product_topology(M.topology, M.topology))",
				By(manifold, product_topology.ProductTopology.At(topology, topology)))
			pointwise := a.Have(
				"the chord distance is continuous at every point of the product",
				Statement{
					Binders:    "∀w:prod(A, A).",
					Hypotheses: []string{"w ∈ ⋃product_topology(M.topology, M.topology)"},
					Conclusion: "continuous_map_at(product_topology(M.topology, M.topology), " +
						"    real_topology, " +
						"    «joint chord distance», " +
						"    w)",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Prod[A, A]]("w")
					inProduct := b.Assume()
					components := b.Have(
						"both components lie on the manifold",
						"fst(w) ∈ ⋃M.topology ∧ snd(w) ∈ ⋃M.topology",
						By(
							Normalized,
							inProduct,
							product_topology.ProductSpace.At(topology, topology),
							set_product.InCrossProjections.At(carrier, carrier, w)))
					O, P, N, near := b.Obtain3As[Set[A], Set[A], Nat](
						"one finite prefix gives the distance throughout a rectangle around w",
						"∃O P:set(A). ∃N:num. "+
							"    O ∈ M.topology ∧ "+
							"    P ∈ M.topology ∧ "+
							"    fst(w) ∈ O ∧ "+
							"    snd(w) ∈ P ∧ "+
							"    (∀x y:A. x ∈ O ∧ y ∈ P ⇒ chord_distance⟨M.dim⟩(ρ, c, x, y) = Σ_{k<N} «chord term»(k, x, y))",
						Named("O", "P", "N"),
						By(partition, components, PartitionChordDistance.At(M, ρ, c)))
					parts := b.Conjuncts(
						near,
						"O is open",
						"P is open",
						"the first point lies in O",
						"the second point lies in P",
						"the finite prefix computes the distance on the rectangle")
					rectangle := b.TermAs[Set[Prod[A, A]]]("set_cross(O, P)")
					prefixTerm := b.TermAs[Fun[Prod[A, A], Real]]("λv:prod(A, A). «distance prefix»(N, v)")
					open := b.Have(
						"the rectangle is open in the product topology",
						"set_cross(O, P) ∈ product_topology(M.topology, M.topology)",
						By(parts[0], parts[1], product_topology.RectangleOpen.At(topology, topology, O, P)))
					contains := b.Have(
						"the rectangle contains w",
						"w ∈ set_cross(O, P)",
						By(parts[2], parts[3], set_product.InCrossProjections.At(O, P, w)))
					agree := b.Have(
						"the chord distance agrees with the finite prefix throughout the rectangle",
						"∀v:prod(A, A). v ∈ set_cross(O, P) ⇒ «joint chord distance»(v) = «distance prefix»(N, v)",
						Derive(func(d *Argument) {
							v := d.FixAs[Prod[A, A]]("v")
							inRectangle := d.Assume()
							d.Show(
								"apply the distance formula at the two components",
								By(
									inRectangle,
									parts[4].At(d.TermAs[A]("fst(v)"), d.TermAs[A]("snd(v)")),
									set_product.InCrossProjections.At(O, P, v)))
						}))
					prefixAt := b.Have(
						"the finite prefix is continuous at w",
						"continuous_map_at(product_topology(M.topology, M.topology), "+
							"    real_topology, "+
							"    λv:prod(A, A). «distance prefix»(N, v), "+
							"    w)",
						By(
							productTopology,
							inProduct,
							partition,
							At(ctx.AtTypeVars(prefix, TypeBinder.BindA[A]()), M, ρ, c, N),
							continuous.ContinuousIffAt.At(product, reals, prefixTerm)))
					b.Show(
						"the local equality transfers continuity to the chord distance",
						By(
							agree,
							productTopology,
							contains,
							open,
							prefixAt,
							At(ctx.AtTypeVars(local, TypeBinder.BindA[Prod[A, A]](), TypeBinder.BindB[Real]()),
								product, reals, distance, prefixTerm, rectangle, w)))
				}))
			a.Show(
				"continuity holds on the product",
				By(productTopology, pointwise, continuous.ContinuousIffAt.At(product, reals, distance)))
		})
	}),
})}

// ChordMinimizerLocalized confines the chosen minimum and every contender
// no worse than the second endpoint to a prescribed neighborhood.
var ChordMinimizerLocalized = chordMinimizerLocalizedThm{family.Add(registry.ProofEntry{
	Name: "ChordMinimizerLocalized",
	Key:  "prop_1ccdc695577861af",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀x:A. " +
			"∀V:set(A).",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "V ∈ M.topology", "x ∈ V"},
		Conclusion: "∃W:set(A). " +
			"    W ∈ M.topology ∧ " +
			"    x ∈ W ∧ " +
			"    W ⊆ V ∧ " +
			"    (∀p q:A. ∀s:real. " +
			"        p ∈ W ∧ q ∈ W ∧ -(&1 / &2) < s ∧ s < &3 / &2 ⇒ " +
			"        «chosen chord minimum»(p, q, s) ∈ V ∧ " +
			"        (∀z:A. " +
			"            z ∈ ⋃M.topology ⇒ " +
			"            «weighted distance»(M, ρ, c, p, q, s, «chosen chord minimum»(p, q, s)) ≤ " +
			"            «weighted distance»(M, ρ, c, p, q, s, z)) ∧ " +
			"        (∀z:A. " +
			"            z ∈ ⋃M.topology ∧ " +
			"            «weighted distance»(M, ρ, c, p, q, s, z) ≤ " +
			"            «weighted distance»(M, ρ, c, p, q, s, q) ⇒ " +
			"            z ∈ V))",
		Abbrev: Abbrev{
			{Name: "joint chord distance", Text: "λw:prod(A, A). chord_distance⟨M.dim⟩(ρ, c, fst(w), snd(w))"},
			{Name: "chosen chord minimum", Text: "λp q:A. λs:real. chord_minimizer(M, ρ, c, p, q, s)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		nearDiagonal := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀x:A. " +
				"∀δ:real.",
			Hypotheses: []string{"chart_partition(M, ρ, c)", "x ∈ ⋃M.topology", "&0 < δ"},
			Conclusion: "∃B:set(A). " +
				"    B ∈ M.topology ∧ x ∈ B ∧ (∀p q:A. p ∈ B ∧ q ∈ B ⇒ chord_distance⟨M.dim⟩(ρ, c, p, q) < δ)",
		}, func(a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], x *Expr[A], δ *Expr[Real], given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the chart partition",
				"x lies on the manifold",
				"δ is positive")
			partition, xIn, positive := parts[0], parts[1], parts[2]
			T := a.TermAs[Set[Set[A]]]("M.topology")
			S := a.TermAs[Set[Set[Prod[A, A]]]]("product_topology(M.topology, M.topology)")
			carrier := a.TermAs[Set[A]]("⋃M.topology")
			reals := a.TermAs[Set[Set[Real]]]("real_topology")
			chord := a.TermAs[Fun[Prod[A, A], Real]]("«joint chord distance»")
			xx := a.TermAs[Prod[A, A]]("(x, x)")
			lower := a.TermAs[Real]("-δ")
			topology := a.Have(
				"the manifold carries a topology",
				"is_topology(M.topology)",
				By(partition, ChartPartitionDef.At(M, ρ, c), smooth_manifold.SmoothManifoldOn.At(M)))
			product := a.Have(
				"the product carries a topology",
				"is_topology(product_topology(M.topology, M.topology))",
				By(topology, product_topology.ProductTopology.At(T, T)))
			pairIn := a.Have(
				"the diagonal point lies in the product",
				"(x, x) ∈ ⋃product_topology(M.topology, M.topology)",
				By(
					Normalized,
					xIn,
					product_topology.ProductSpace.At(T, T),
					set_product.InCross.At(carrier, carrier, x, x)))
			zero := a.Have(
				"the chord distance vanishes on the diagonal",
				"chord_distance⟨M.dim⟩(ρ, c, x, x) = &0",
				By(partition, xIn, PartitionChordDistance.At(M, ρ, c)))
			atPair := a.Have(
				"the chord distance is continuous at the diagonal point",
				"continuous_map_at(product_topology(M.topology, M.topology), "+
					"    real_topology, "+
					"    «joint chord distance», "+
					"    (x, x))",
				By(
					product,
					pairIn,
					partition,
					At(ChordDistanceContinuous, M, ρ, c),
					continuous.ContinuousIffAt.At(S, reals, chord)))
			smallAtCentre := a.Have(
				"the interval of radius δ contains the diagonal value",
				"«joint chord distance»((x, x)) ∈ ⟬-δ, δ⟭",
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(real_topology.OpenIntervalMembership)),
				ByArith(zero, positive))
			U, around := a.ObtainAs[Set[Prod[A, A]]](
				"the distance takes values in the interval throughout an open neighborhood of the diagonal point",
				"∃U:set(prod(A, A)). "+
					"    U ∈ product_topology(M.topology, M.topology) ∧ "+
					"    (x, x) ∈ U ∧ "+
					"    (∀w:prod(A, A). w ∈ U ⇒ «joint chord distance»(w) ∈ ⟬-δ, δ⟭)",
				Named("U"),
				By(
					atPair,
					smallAtCentre,
					continuous.ContinuousMapAtDef.At(S, reals, chord, xx),
					real_topology.OpenIntervalOpen.At(lower, δ)))
			L, P, rectangle := a.Obtain2As[Set[A], Set[A]](
				"the product neighborhood contains an open rectangle about the point",
				"∃L P:set(A). L ∈ M.topology ∧ P ∈ M.topology ∧ (x, x) ∈ set_cross(L, P) ∧ set_cross(L, P) ⊆ U",
				Named("L", "P"),
				By(around, product_topology.ProductOpenIff.At(T, T, U)))
			sides := a.Conjuncts(
				rectangle,
				"the first side is open",
				"the second side is open",
				"the rectangle contains the diagonal point",
				"the rectangle lies in U")
			values := a.Conjuncts(
				around,
				"U is open",
				"U contains the diagonal point",
				"the distance is small on U")
			a.Take(a.TermAs[Set[A]]("L ∩ P"))
			a.Do(SplitConjAll(
				Case(
					"the intersection of the sides is open",
					By(topology, sides[0], sides[1], topological_space.InterOpen.At(T, L, P))),
				Case(
					"x lies on both sides",
					BySets(sides[2], set_product.InCross.At(L, P, x, x))),
				Case(
					"any pair from the intersection has small distance",
					Derive(func(b *Argument) {
						p := b.FixAs[A]("p")
						q := b.FixAs[A]("q")
						inBoth := b.Assume()
						pq := b.TermAs[Prod[A, A]]("(p, q)")
						inU := b.Have(
							"the pair lies in U",
							"(p, q) ∈ U",
							BySets(inBoth, sides[3], set_product.InCross.At(L, P, p, q)))
						distanceIn := b.Have(
							"the distance belongs to the small interval",
							"«joint chord distance»((p, q)) ∈ ⟬-δ, δ⟭",
							By(inU, values[2].At(pq)))
						bound := b.Simplified(
							distanceIn,
							Fwd(pairs.Fst),
							Fwd(pairs.Snd),
							Fwd(real_topology.OpenIntervalMembership))
						b.Show(
							"read the upper endpoint of the interval",
							By(bound))
					}))))
		})
		choice := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀p q:A. " +
				"∀s:real.",
			Hypotheses: []string{
				"∃z:A. " +
					"    z ∈ ⋃M.topology ∧ " +
					"    (∀w:A. " +
					"        w ∈ ⋃M.topology ⇒ " +
					"        «weighted distance»(M, ρ, c, p, q, s, z) ≤ «weighted distance»(M, ρ, c, p, q, s, w))",
			},
			Conclusion: "«chosen chord minimum»(p, q, s) ∈ ⋃M.topology ∧ " +
				"(∀w:A. " +
				"    w ∈ ⋃M.topology ⇒ " +
				"    «weighted distance»(M, ρ, c, p, q, s, «chosen chord minimum»(p, q, s)) ≤ " +
				"    «weighted distance»(M, ρ, c, p, q, s, w))",
		}, func(a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], p, q *Expr[A], s *Expr[Real], _ Fact,
		) {
			a.Show(
				"Hilbert choice selects a point attaining the minimum",
				Unfold(ChordMinimizerDef))
		})
		weightedContinuous := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀p q:A. " +
				"∀s:real.",
			Hypotheses: []string{"chart_partition(M, ρ, c)", "p ∈ ⋃M.topology", "q ∈ ⋃M.topology"},
			Conclusion: "continuous_map(M.topology, " +
				"    real_topology, " +
				"    λz:A. «weighted distance»(M, ρ, c, p, q, s, z))",
		}, func(a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], p, q *Expr[A], s *Expr[Real], given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the chart partition",
				"p lies on the manifold",
				"q lies on the manifold")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			S := a.TermAs[Set[Set[Prod[A, A]]]]("product_topology(M.topology, M.topology)")
			reals := a.TermAs[Set[Set[Real]]]("real_topology")
			chord := a.TermAs[Fun[Prod[A, A], Real]]("«joint chord distance»")
			topology := a.Have(
				"the manifold carries a topology",
				"is_topology(M.topology)",
				By(parts[0], ChartPartitionDef.At(M, ρ, c), smooth_manifold.SmoothManifoldOn.At(M)))
			joint := a.Have(
				"the chord distance is continuous on the product",
				"continuous_map(product_topology(M.topology, M.topology), real_topology, «joint chord distance»)",
				By(parts[0], At(ChordDistanceContinuous, M, ρ, c)))
			slices := a.Have(
				"the distance to a fixed point on the manifold is continuous",
				Statement{
					Binders:    "∀t:A.",
					Hypotheses: []string{"t ∈ ⋃M.topology"},
					Conclusion: "continuous_map(M.topology, real_topology, λz:A. chord_distance⟨M.dim⟩(ρ, c, t, z))",
				},
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					tIn := b.Assume()
					slice := b.TermAs[Fun[A, Prod[A, A]]]("λz:A. (t, z)")
					composite := b.Have(
						"compose the chord distance with the slice through t",
						"continuous_map(M.topology, real_topology, «joint chord distance» ∘ (λz:A. (t, z)))",
						By(
							topology,
							tIn,
							joint,
							product_topology.SliceRightContinuous.At(T, T, t),
							continuous.Compose.At(T, S, slice, reals, chord)))
					distance := b.Simplified(composite, Fwd(functions.ComposeApply), Fwd(pairs.Fst), Fwd(pairs.Snd))
					b.Show(
						"the slice computes the distance to t",
						By(distance))
				}))
			left := a.Have(
				"multiplying distance to p by the first coefficient preserves continuity",
				"continuous_map(M.topology, real_topology, λz:A. (&1 - s) * chord_distance⟨M.dim⟩(ρ, c, p, z))",
				By(
					topology,
					parts[1],
					slices.At(p),
					real_valued.ContinuousRealConstant.At(T, a.TermAs[Real]("&1 - s")),
					real_valued.ContinuousRealMul.At(T, a.TermAs[Fun[A, Real]]("λz:A. &1 - s"),
						a.TermAs[Fun[A, Real]]("λz:A. chord_distance⟨M.dim⟩(ρ, c, p, z)"))))
			right := a.Have(
				"multiplying distance to q by the second coefficient preserves continuity",
				"continuous_map(M.topology, real_topology, λz:A. s * chord_distance⟨M.dim⟩(ρ, c, q, z))",
				By(
					topology,
					parts[2],
					slices.At(q),
					real_valued.ContinuousRealConstant.At(T, s),
					real_valued.ContinuousRealMul.At(T, a.TermAs[Fun[A, Real]]("λz:A. s"),
						a.TermAs[Fun[A, Real]]("λz:A. chord_distance⟨M.dim⟩(ρ, c, q, z)"))))
			a.Show(
				"the sum is continuous",
				By(
					topology,
					left,
					right,
					real_valued.ContinuousRealAdd.At(T,
						a.TermAs[Fun[A, Real]]("λz:A. (&1 - s) * chord_distance⟨M.dim⟩(ρ, c, p, z)"),
						a.TermAs[Fun[A, Real]]("λz:A. s * chord_distance⟨M.dim⟩(ρ, c, q, z)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], x *Expr[A], V *Expr[Set[A]], given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the chart partition",
				"V is open",
				"x lies in V")
			partition, VOpen, xIn := parts[0], parts[1], parts[2]
			T := a.TermAs[Set[Set[A]]]("M.topology")
			manifold := a.Have(
				"M is a smooth manifold",
				"smooth_manifold_on(M)",
				By(partition, ChartPartitionDef.At(M, ρ, c)))
			topology := a.Have(
				"the manifold carries a topology",
				"is_topology(M.topology)",
				By(manifold, smooth_manifold.SmoothManifoldTopology.At(M)))
			R, around := a.ObtainAs[Set[A]](
				"choose an open neighborhood of x with compact closure inside V",
				"∃R:set(A). "+
					"    R ∈ M.topology ∧ "+
					"    x ∈ R ∧ "+
					"    compact_in(M.topology, closure(M.topology, R)) ∧ "+
					"    closure(M.topology, R) ⊆ V",
				Named("R"),
				By(
					manifold,
					topology,
					VOpen,
					xIn,
					smooth_manifold.SmoothManifoldOn.At(M),
					smooth_manifold.SmoothManifoldLocallyCompact.At(M),
					compact.LocallyCompactHausdorffNeighbourhood.At(T, V, x)))
			room := a.Conjuncts(
				around,
				"R is open",
				"x lies in R",
				"the closure of R is compact",
				"the closure lies in V")
			O, _, separation := a.Obtain2As[Set[A], Real](
				"distance from a point near x to a point outside R is bounded below",
				"∃O:set(A). ∃δ:real. "+
					"    O ∈ M.topology ∧ "+
					"    x ∈ O ∧ "+
					"    O ⊆ R ∧ "+
					"    &0 < δ ∧ "+
					"    (∀u z:A. u ∈ O ∧ z ∈ ⋃M.topology ∧ z ∉ R ⇒ δ ≤ chord_distance⟨M.dim⟩(ρ, c, u, z))",
				Named("O", "δ"),
				By(room[1], room[0], partition, PartitionChordDistance.At(M, ρ, c)))
			gap := a.Conjuncts(
				separation,
				"O is open",
				"x lies in O",
				"O lies inside R",
				"the lower bound is positive",
				"distances from O to the complement of R are bounded below")
			xOn := a.Have(
				"x lies on the manifold",
				"x ∈ ⋃M.topology",
				BySets(room[0], room[1]))
			fraction := a.Have(
				"one fifth of the lower bound is positive",
				"&0 < δ / &5",
				ByArith(gap[3]))
			B, near := a.ObtainAs[Set[A]](
				"take a neighborhood on which every pair has distance below one fifth of the lower bound",
				"∃B:set(A). "+
					"    B ∈ M.topology ∧ x ∈ B ∧ (∀p q:A. p ∈ B ∧ q ∈ B ⇒ chord_distance⟨M.dim⟩(ρ, c, p, q) < δ / &5)",
				Named("B"),
				By(
					partition,
					xOn,
					fraction,
					At(
						ctx.AtTypeVars(nearDiagonal, TypeBinder.BindA[A]()), M, ρ, c, x, a.TermAs[Real]("δ / &5"))))
			nearby := a.Conjuncts(
				near,
				"B is open",
				"x is in B",
				"distances between points of B are small")
			closure := a.TermAs[Set[A]]("closure(M.topology, R)")
			RInClosure := a.Have(
				"R lies in its compact closure",
				"R ⊆ closure(M.topology, R)",
				By(topological_space.SubsetClosure.At(T, R)))
			a.Take(a.TermAs[Set[A]]("O ∩ B"))
			a.Do(SplitConjAll(
				Case(
					"the intersection is open",
					By(topology, gap[0], nearby[0], topological_space.InterOpen.At(T, O, B))),
				Case(
					"the intersection contains x",
					BySets(gap[1], nearby[1])),
				Case(
					"the intersection is inside V",
					BySets(gap[2], RInClosure, room[3])),
				Case(
					"nearby endpoints admit a confined global minimum",
					Derive(func(b *Argument) {
						p, q, s := b.FixAs[A]("p"), b.FixAs[A]("q"), b.FixAs[Real]("s")
						parameters := b.Conjuncts(
							b.Assume(),
							"p lies in the intersection",
							"q lies in the intersection",
							"the lower parameter bound",
							"the upper parameter bound")
						pIn, qIn, lower, upper := parameters[0], parameters[1], parameters[2], parameters[3]
						inRoom := b.Have(
							"p lies in O and q lies in R",
							"p ∈ O ∧ q ∈ R",
							BySets(pIn, qIn, gap[2]))
						onManifold := b.Have(
							"both endpoints lie on the manifold",
							"p ∈ ⋃M.topology ∧ q ∈ ⋃M.topology",
							BySets(inRoom, gap[0], room[0]))
						closeEndpoints := b.Have(
							"the endpoint distance is small",
							"chord_distance⟨M.dim⟩(ρ, c, p, q) < δ / &5",
							BySets(pIn, qIn, nearby[2].At(p, q)))
						scale := b.Have(
							"five times the endpoint distance is below the lower bound",
							"&5 * chord_distance⟨M.dim⟩(ρ, c, p, q) < δ",
							ByArith(closeEndpoints))
						confined := b.Have(
							"any contender no worse than q lies in R",
							Statement{
								Binders: "∀z:A.",
								Hypotheses: []string{
									"z ∈ ⋃M.topology",
									"«weighted distance»(M, ρ, c, p, q, s, z) ≤ «weighted distance»(M, ρ, c, p, q, s, q)",
								},
								Conclusion: "z ∈ R",
							},
							Derive(func(d *Argument) {
								z := d.FixAs[A]("z")
								contender := d.Assume()
								escape := d.Have(
									"the escape bound applies to the contender",
									"chord_distance⟨M.dim⟩(ρ, c, p, z) ≤ &5 * chord_distance⟨M.dim⟩(ρ, c, p, q)",
									By(
										partition,
										onManifold,
										contender,
										lower,
										upper,
										At(ChordMinimizerEscapeBound, M, ρ, c, p, q, z, s)))
								outside := d.SupposeNot()
								below := d.Have(
									"outside R the distance is at least δ",
									"δ ≤ chord_distance⟨M.dim⟩(ρ, c, p, z)",
									By(gap[4].At(p, z), inRoom, contender, outside))
								d.Show(
									"the escape bound contradicts the lower bound",
									ByArith(below, escape, scale))
							}))
						qInClosure := b.Have(
							"q lies in the compact closure of R",
							"q ∈ closure(M.topology, R)",
							BySets(inRoom, RInClosure))
						nonempty := b.Have(
							"the closure contains q and is nonempty",
							"closure(M.topology, R) ≠ ∅",
							BySets(qInClosure))
						objective := b.TermAs[Fun[A, Real]]("λz:A. «weighted distance»(M, ρ, c, p, q, s, z)")
						continuous := b.Have(
							"the weighted distance is continuous on the manifold",
							"continuous_map(M.topology, real_topology, λz:A. «weighted distance»(M, ρ, c, p, q, s, z))",
							By(
								partition,
								onManifold,
								At(ctx.AtTypeVars(weightedContinuous, TypeBinder.BindA[A]()), M, ρ, c, p, q, s)))
						u, attained := b.ObtainAs[A](
							"the weighted distance attains a minimum on the compact closure",
							"∃u:A. "+
								"    u ∈ closure(M.topology, R) ∧ "+
								"    (∀z:A. "+
								"        z ∈ closure(M.topology, R) ⇒ "+
								"        «weighted distance»(M, ρ, c, p, q, s, u) ≤ «weighted distance»(M, ρ, c, p, q, s, z))",
							Named("u"),
							By(continuous, room[2], nonempty, real_valued.ContinuousCompactMinimum.At(T, objective, closure)))
						minimum := b.Conjuncts(
							attained,
							"u lies in the closure",
							"u is a minimum on the closure")
						uOn := b.Have(
							"u lies on the manifold",
							"u ∈ ⋃M.topology",
							BySets(minimum[0], room[3], VOpen))
						uBeforeQ := b.Have(
							"the value at u is at most the value at q",
							"«weighted distance»(M, ρ, c, p, q, s, u) ≤ «weighted distance»(M, ρ, c, p, q, s, q)",
							By(qInClosure, minimum[1].At(q)))
						inWorld := b.Have(
							"u minimizes the weighted distance on the manifold",
							Statement{
								Binders: "∀z:A.", Hypotheses: []string{"z ∈ ⋃M.topology"},
								Conclusion: "«weighted distance»(M, ρ, c, p, q, s, u) ≤ «weighted distance»(M, ρ, c, p, q, s, z)",
							},
							Derive(func(d *Argument) {
								z := d.FixAs[A]("z")
								zOn := d.Assume()
								outside := d.Unless(
									d.TermAs[Bool]("z ∈ closure(M.topology, R)"),
									"within the closure use the compact minimum",
									Given(func(f *Argument, inClosure Fact) {
										f.Show(
											"u has the smaller value in the closure",
											By(inClosure, minimum[1].At(z)))
									}))
								worse := d.Have(
									"outside the closure the contender is worse than q",
									"¬(«weighted distance»(M, ρ, c, p, q, s, z) ≤ «weighted distance»(M, ρ, c, p, q, s, q))",
									BySets(outside, zOn, RInClosure, confined.At(z)))
								d.Show(
									"the value at u is below the outside contender",
									ByArith(uBeforeQ, worse))
							}))
						exists := b.Have(
							"a global minimum exists",
							"∃u:A. "+
								"    u ∈ ⋃M.topology ∧ "+
								"    (∀w:A. "+
								"        w ∈ ⋃M.topology ⇒ "+
								"        «weighted distance»(M, ρ, c, p, q, s, u) ≤ «weighted distance»(M, ρ, c, p, q, s, w))",
							Derive(func(d *Argument) {
								d.Take(u)
								d.Show(
									"u is a global minimum",
									By(uOn, inWorld))
							}))
						chosen := b.Have(
							"the point selected by the definition is a global minimum",
							"«chosen chord minimum»(p, q, s) ∈ ⋃M.topology ∧ "+
								"(∀w:A. "+
								"    w ∈ ⋃M.topology ⇒ "+
								"    «weighted distance»(M, ρ, c, p, q, s, «chosen chord minimum»(p, q, s)) ≤ "+
								"    «weighted distance»(M, ρ, c, p, q, s, w))",
							By(exists, At(ctx.AtTypeVars(choice, TypeBinder.BindA[A]()), M, ρ, c, p, q, s)))
						selected := b.Conjuncts(
							chosen,
							"the chosen point lies on the manifold",
							"the chosen point minimizes globally")
						m := b.TermAs[A]("«chosen chord minimum»(p, q, s)")
						selectedBeforeQ := b.Have(
							"the chosen minimum has value at most that at q",
							"«weighted distance»(M, ρ, c, p, q, s, «chosen chord minimum»(p, q, s)) ≤ "+
								"«weighted distance»(M, ρ, c, p, q, s, q)",
							By(onManifold, selected[1].At(q)))
						b.Do(SplitConjAll(
							Case(
								"the chosen minimum lies inside V",
								BySets(selected[0], confined.At(m), selectedBeforeQ, RInClosure, room[3])),
							Case(
								"its value is globally least",
								By(selected[1])),
							Case(
								"all contenders no worse than q lie inside V",
								Derive(func(d *Argument) {
									z := d.FixAs[A]("z")
									contender := d.Assume()
									d.Show(
										"R is contained in V",
										BySets(confined.At(z), contender, RInClosure, room[3]))
								}))))
					}))))
		})
	}),
})}

// ChordMinimumStationaryInChart says that every coordinate derivative of
// the weighted distance vanishes at a minimum in a chart where it is smooth.
var ChordMinimumStationaryInChart = chordMinimumStationaryInChartThm{family.Add(registry.ProofEntry{
	Name: "ChordMinimumStationaryInChart",
	Key:  "prop_fe706ba01b1944a5",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p q u:A. " +
			"∀s:real. " +
			"∀e:prod(set(A), A → num → real). " +
			"∀i:num.",
		Hypotheses: []string{
			"compatible_chart(M, e)",
			"u ∈ fst(e)",
			"vec_smooth_on⟨M.dim⟩(image(snd(e), fst(e)), " +
				"    λy:(num → real). «weighted chart slice»(e, p, q, s, y))",
			"∀z:A. " +
				"    z ∈ ⋃M.topology ⇒ " +
				"    «weighted distance»(M, ρ, c, p, q, s, u) ≤ «weighted distance»(M, ρ, c, p, q, s, z)",
			"i < M.dim",
		},
		Conclusion: "partial_derivative(λy:(num → real). «weighted chart slice»(e, p, q, s, y), " +
			"    i, " +
			"    snd(e, u)) = " +
			"&0",
		Abbrev: Abbrev{
			{Name: "weighted chart slice", Text: "λe:prod(set(A), A → num → real). " +
				"λp q:A. " +
				"λs:real. " +
				"λy:(num → real). " +
				"    «weighted distance»(M, ρ, c, p, q, s, inverse_on(fst(e), snd(e), y))"},
			{Name: "coordinate line", Text: "λt:real. x + t • basis_vector(i)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		stationary := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀U:set(num → real). ∀f:((num → real) → real). ∀x:(num → real). ∀i:num.",
			Hypotheses: []string{
				"U ∈ euclidean_topology(n)", "vec_smooth_on⟨n⟩(U, f)", "x ∈ U", "i < n",
				"∀y:(num → real). y ∈ U ⇒ f(x) ≤ f(y)",
			},
			Conclusion: "partial_derivative(f, i, x) = &0",
		}, func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]],
			f *Arrow[Fun[Nat, Real], Real], x *Arrow[Nat, Real], i *Expr[Nat], given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"U is open",
				"f is smooth on U",
				"x lies in U",
				"i is a coordinate",
				"x minimizes f over U")
			open, smooth, inU, index, minimum := parts[0], parts[1], parts[2], parts[3], parts[4]
			openNorm := euclidean_topology.OpenIffNorm.At(n, U)
			r, ball := a.ObtainAs[Real](
				"take a ball around x inside the domain",
				"∃r:real. &0 < r ∧ (∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < r ⇒ y ∈ U)",
				Named("r"),
				By(inU, open, openNorm))
			neighborhood := a.Conjuncts(
				ball,
				"the radius is positive",
				"the ball is contained in U")
			inSpace := a.Have(
				"x is a vector of dimension n",
				"vec⟨n⟩(x)",
				By(inU, open, openNorm))
			basis := a.TermAs[Fun[Nat, Real]]("basis_vector(i)")
			basisInSpace := a.Have(
				"the coordinate direction is a vector of dimension n",
				"vec⟨n⟩(basis_vector(i))",
				By(index, vec_space.VecBasisVector.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1"), n, i)))
			line := a.Have(
				"the coordinate line passes through x and stays in the Euclidean space",
				"«coordinate line»(&0) = x ∧ "+
					"(∀t:real. "+
					"    vec⟨n⟩(«coordinate line»(t)) ∧ ‖«coordinate line»(t) - x‖_n = |t| * ‖basis_vector(i)‖_n)",
				By(inSpace, basisInSpace, At(euclidean.LineThroughPoint, n, x, basis)))
			properties := a.Conjuncts(
				line,
				"the line at zero is x",
				"the line values and their distances from x")
			lineMinimum := a.Have(
				"the restriction to the coordinate line has a local minimum at zero",
				"∀t:real. |t - &0| < r ⇒ f(«coordinate line»(&0)) ≤ f(«coordinate line»(t))",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					close := b.Assume()
					y := b.TermAs[Fun[Nat, Real]]("«coordinate line»(t)")
					within := b.Have(
						"the line point is within the radius of the ball",
						"‖«coordinate line»(t) - x‖_n < r",
						ByArith(close, index, properties[1].At(t), euclidean.NormBasisVector.At(n, i)))
					yIn := b.Have(
						"the line point lies in U",
						"«coordinate line»(t) ∈ U",
						By(within, properties[1].At(t), neighborhood[1].At(y)))
					b.Show(
						"the value cannot decrease along the line",
						By(properties[0], yIn, minimum.At(y)))
				}))
			slice := a.TermAs[Fun[Real, Real]]("λt:real. f(«coordinate line»(t))")
			d := a.TermAs[Real]("partial_derivative(f, i, x)")
			differentiable := a.Have(
				"the derivative along the line is the partial derivative at x",
				"real_derivative_at(λt:real. f(«coordinate line»(t)), &0, partial_derivative(f, i, x))",
				By(
					index,
					inU,
					smooth,
					vec_smooth.SmoothPartial.At(n, U, f, i),
					vec_derivative.PartialDerivativeAtDef.At(f, i, x, d)))
			a.Show(
				"a differentiable real function has zero derivative at its local minimum",
				By(
					neighborhood[0],
					lineMinimum,
					differentiable,
					real_derivative.LocalMinDerivativeZero.At(slice, a.TermAs[Real]("&0"), r, d)))
		})
		return ctx.Theorem(headline, func(
			a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], p, q, u *Expr[A], s *Expr[Real],
			e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]], i *Expr[Nat], given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"e is a compatible chart",
				"u lies in its domain",
				"the weighted distance is smooth in the chart",
				"u is a global minimum",
				"i is a coordinate")
			compatible, inChart, smooth, minimum, index := parts[0], parts[1], parts[2], parts[3], parts[4]
			chart := a.TermAs[Fun2[A, Nat, Real]]("snd(e)")
			domain := a.TermAs[Set[A]]("fst(e)")
			image := a.TermAs[Set[Fun[Nat, Real]]]("image(snd(e), fst(e))")
			chartPoint := a.TermAs[Fun[Nat, Real]]("snd(e, u)")
			f := a.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). «weighted chart slice»(e, p, q, s, y)")
			chartImage := smooth_manifold.CompatibleChartImage.At(M, e)
			open := a.Have(
				"the chart image is open",
				"image(snd(e), fst(e)) ∈ euclidean_topology(M.dim)",
				By(compatible, chartImage))
			coordinate := a.Have(
				"the coordinate vector of u belongs to the chart image",
				"snd(e, u) ∈ image(snd(e), fst(e))",
				By(inChart, set_image.FunInImage.At(chart, domain, u)))
			roundTrip := a.Have(
				"the inverse chart recovers u from its coordinate vector",
				"inverse_on(fst(e), snd(e), snd(e, u)) = u",
				By(
					compatible,
					inChart,
					smooth_manifold.CompatibleChartInjective.At(M, e),
					functions.InverseOnLeft.At(domain, chart, u)))
			minimumInCoordinates := a.Have(
				"the coordinate vector minimizes the weighted distance over the open chart image",
				Statement{
					Binders:    "∀y:(num → real).",
					Hypotheses: []string{"y ∈ image(snd(e), fst(e))"},
					Conclusion: "«weighted chart slice»(e, p, q, s, snd(e, u)) ≤ «weighted chart slice»(e, p, q, s, y)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("y")
					yIn := b.Assume()
					z := b.TermAs[A]("inverse_on(fst(e), snd(e), y)")
					b.Show(
						"read the global minimum at the inverse chart of y",
						By(roundTrip, yIn, compatible, minimum.At(z), chartImage))
				}))
			a.Show(
				"each coordinate derivative at the minimum is zero",
				By(
					open,
					smooth,
					coordinate,
					index,
					minimumInCoordinates,
					At(stationary, a.TermAs[Nat]("M.dim"), image, f, chartPoint, i)))
		})
	}),
})}

// SmoothStationaryBranch identifies all nearby stationary points of a smooth
// function in its last block of variables with a smooth map of its first block.
var SmoothStationaryBranch = smoothStationaryBranchThm{family.Add(registry.ProofEntry{
	Name: "SmoothStationaryBranch",
	Key:  "prop_9421a4dc72e21d17",
	Build: family.Sections(Statement{
		Binders: "∀m n:num. ∀U:set(num → real). ∀a b:(num → real). ∀F:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(m + n)",
			"vec_smooth_on⟨m + n⟩(U, F)",
			"vec⟨m⟩(a)",
			"vec⟨n⟩(b)",
			"«join vectors»(m, n, a, b) ∈ U",
			"∀i:num. i < n ⇒ partial_derivative(«last-variable slice»(m, n, F, a), i, b) = &0",
			"vec_jacobian_determinant⟨m + n⟩(«gradient chart map»(m, n, F), «join vectors»(m, n, a, b)) ≠ &0",
		},
		Conclusion: "∃P Q:set(num → real). ∃h:((num → real) → num → real). " +
			"    P ∈ euclidean_topology(m) ∧ " +
			"    Q ∈ euclidean_topology(n) ∧ " +
			"    a ∈ P ∧ " +
			"    b ∈ Q ∧ " +
			"    vec_smooth_map_on⟨m, n⟩(P, h) ∧ " +
			"    (∀u v:(num → real). " +
			"        u ∈ P ∧ v ∈ Q ⇒ " +
			"        «join vectors»(m, n, u, v) ∈ U ∧ " +
			"        ((∀i:num. i < n ⇒ partial_derivative(«last-variable slice»(m, n, F, u), i, v) = &0) ⇒ " +
			"            h(u) = v))",
		Abbrev: Abbrev{
			{Name: "join vectors", Text: "λm n:num. λx y:(num → real). λi:num. " +
				"    COND(i < m, x(i), COND(i < m + n, y(i - m), &0))"},
			{Name: "first vector block", Text: "λm:num. λw:(num → real). λi:num. COND(i < m, w(i), &0)"},
			{Name: "last vector block", Text: "λm n:num. λw:(num → real). λi:num. COND(i < n, w(m + i), &0)"},
			{Name: "last-variable slice", Text: "λm n:num. λF:((num → real) → real). λx z:(num → real). " +
				"    F(«join vectors»(m, n, x, z))"},
			{Name: "last partial vector", Text: "λm n:num. " +
				"λF:((num → real) → real). " +
				"λw:(num → real). " +
				"λi:num. " +
				"    COND(i < n, partial_derivative(F, m + i, w), &0)"},
			{Name: "gradient chart map", Text: "λm n:num. λF:((num → real) → real). λw:(num → real). " +
				"    «join vectors»(m, n, «first vector block»(m, w), «last partial vector»(m, n, F, w))"},
			{Name: "join pair", Text: "λm n:num. λv:prod(num → real, num → real). " +
				"    «join vectors»(m, n, fst(v), snd(v))"},
			{Name: "append zero", Text: "λm n:num. λu:(num → real). «join vectors»(m, n, u, λi:num. &0)"},
			{Name: "join preimage", Text: "λm n:num. λV:set(num → real). " +
				"    preimage_on(⋃product_topology(euclidean_topology(m), euclidean_topology(n)), " +
				"        «join pair»(m, n), " +
				"        V)"},
			{Name: "zero-extension preimage", Text: "λm n:num. λW:set(num → real). " +
				"    preimage_on(⋃euclidean_topology(m), «append zero»(m, n), W)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		firstBlock := ctx.Lemma(Statement{
			Binders:    "∀m n:num. ∀u v:(num → real).",
			Hypotheses: []string{"vec⟨m⟩(u)"},
			Conclusion: "«first vector block»(m, «join vectors»(m, n, u, v)) = u",
		}, func(a *Argument, m, n *Expr[Nat], u, v *Arrow[Nat, Real], vector Fact) {
			vanishes := a.Unfolded(vector, vec_space.VecDef)
			a.Show(
				"the first block recovers u coordinate by coordinate",
				Funext(),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Cases(b.Term("i < m"))
					b.When(
						"within the block the join reads u",
						func(c *Argument, within Fact) {
							c.Show(
								"the i-th coordinates agree",
								By(within))
						})
					b.Otherwise(
						"beyond the block both coordinates vanish",
						func(c *Argument, outside Fact) {
							zero := c.Have(
								"u vanishes at i",
								"u(i) = &0",
								ByArith(outside, vanishes.At(i)))
							c.Show(
								"the clipped projection is zero there",
								By(outside, zero))
						})
				}))
		})
		lastBlock := ctx.Lemma(Statement{
			Binders:    "∀m n:num. ∀u v:(num → real).",
			Hypotheses: []string{"vec⟨n⟩(v)"},
			Conclusion: "«last vector block»(m, n, «join vectors»(m, n, u, v)) = v",
		}, func(a *Argument, m, n *Expr[Nat], u, v *Arrow[Nat, Real], vector Fact) {
			vanishes := a.Unfolded(vector, vec_space.VecDef)
			a.Show(
				"the last block recovers v coordinate by coordinate",
				Funext(),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Cases(b.Term("i < n"))
					b.When(
						"within the block the join reads the shifted coordinate",
						func(c *Argument, within Fact) {
							shift := c.Have(
								"the shifted index lies in the last block and unshifts to i",
								"¬(m + i < m) ∧ m + i < m + n ∧ m + i - m = i",
								ByArith(within))
							c.Show(
								"the i-th coordinates agree",
								By(Normalized, within, shift))
						})
					b.Otherwise(
						"beyond the block both coordinates vanish",
						func(c *Argument, outside Fact) {
							zero := c.Have(
								"v vanishes at i",
								"v(i) = &0",
								ByArith(outside, vanishes.At(i)))
							c.Show(
								"the clipped projection is zero there",
								By(outside, zero))
						})
				}))
		})
		joinShift := ctx.Lemma(Statement{
			Binders:    "∀m n j:num. ∀u v:(num → real). ∀t:real.",
			Hypotheses: []string{"j < n"},
			Conclusion: "«join vectors»(m, n, u, v + t • basis_vector(j)) = " +
				"«join vectors»(m, n, u, v) + t • basis_vector(m + j)",
		}, func(a *Argument, m, n, j *Expr[Nat], u, v *Arrow[Nat, Real], t *Expr[Real], index Fact) {
			a.Show(
				"a last-block coordinate displacement survives the join",
				Funext(),
				Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.BasisVectorDef)),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.Term("i < m"))
					b.When(
						"the first block is unaffected by the displacement",
						func(c *Argument, before Fact) {
							unequal := c.Have(
								"i is distinct from the displaced coordinate",
								"i ≠ m + j",
								ByArith(before))
							c.Show(
								"both sides read u at i",
								ByArith(before, unequal))
						})
					b.Otherwise(
						"the index is at or beyond the last block",
						func(c *Argument, afterFirst Fact) {
							c.Cases(c.Term("i < m + n"))
							c.When(
								"the index lies in the last block",
								func(d *Argument, inside Fact) {
									d.Cases(d.Term("i = m + j"))
									d.When(
										"the index is the displaced coordinate",
										func(e *Argument, same Fact) {
											shift := e.Have(
												"i unshifts to j",
												"i - m = j",
												ByArith(afterFirst, same))
											e.Show(
												"both sides add t at this coordinate",
												ByArith(afterFirst, inside, same, shift))
										})
									d.Otherwise(
										"the index is a different last-block coordinate",
										func(e *Argument, distinct Fact) {
											shift := e.Have(
												"i does not unshift to j",
												"i - m ≠ j",
												ByArith(afterFirst, distinct))
											e.Show(
												"both sides leave this coordinate fixed",
												ByArith(afterFirst, inside, distinct, shift))
										})
								})
							c.Otherwise(
								"the index lies beyond both blocks",
								func(d *Argument, past Fact) {
									unequal := d.Have(
										"the displaced coordinate is inside the last block",
										"i ≠ m + j",
										ByArith(index, past))
									d.Show(
										"both sides vanish",
										ByArith(afterFirst, past, unequal))
								})
						})
				}))
		})
		slicePartial := ctx.Lemma(Statement{
			Binders:    "∀m n j:num. ∀u v:(num → real). ∀F:((num → real) → real).",
			Hypotheses: []string{"j < n"},
			Conclusion: "partial_derivative(«last-variable slice»(m, n, F, u), j, v) = " +
				"partial_derivative(F, m + j, «join vectors»(m, n, u, v))",
		}, func(
			a *Argument,
			m, n, j *Expr[Nat],
			u, v *Arrow[Nat, Real],
			F *Arrow[Fun[Nat, Real], Real],
			index Fact,
		) {
			line := a.Have(
				"the two coordinate lines give the same scalar function",
				"(λt:real. F(«join vectors»(m, n, u, v + t • basis_vector(j)))) = "+
					"λt:real. F(«join vectors»(m, n, u, v) + t • basis_vector(m + j))",
				Funext(),
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					b.Show(
						"joining takes a displacement along j to one along m + j",
						By(index, At(joinShift, m, n, j, u, v, t)))
				}))
			a.Show(
				"equal real functions along the lines have the same derivative",
				Simp(Fwd(vec_smooth.PartialDerivativeDef), Fwd(vec_derivative.PartialDerivativeAtDef)),
				line.Rw(),
				Basic())
		})
		gradientSmooth := ctx.Lemma(Statement{
			Binders:    "∀m n:num. ∀U:set(num → real). ∀F:((num → real) → real).",
			Hypotheses: []string{"U ∈ euclidean_topology(m + n)", "vec_smooth_on⟨m + n⟩(U, F)"},
			Conclusion: "vec_smooth_map_on⟨m + n, m + n⟩(U, «gradient chart map»(m, n, F))",
		}, func(
			a *Argument,
			m, n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			F *Arrow[Fun[Nat, Real], Real],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"U is open",
				"F is smooth")
			d := a.TermAs[Nat]("m + n")
			vectors := a.Have(
				"the open set consists of vectors of dimension m + n",
				"U ⊆ {w:num → real | vec⟨m + n⟩(w)}",
				By(parts[0], At(euclidean_topology.OpenSubsetSpace, d, U)))
			base := a.Have(
				"the first coordinate block is smooth",
				"vec_smooth_map_on⟨m + n, m⟩(U, λw:(num → real). λi:num. COND(i < m, w(0 + i), &0))",
				By(vectors, At(vec_smooth.SmoothCoordinateBlock, d, a.TermAs[Nat]("0"), m, U)))
			last := a.Have(
				"the last-coordinate partial derivatives form a smooth vector map",
				"vec_smooth_map_on⟨m + n, n⟩(U, «last partial vector»(m, n, F))",
				Simp(Fwd(vec_smooth.SmoothMapOnDef)),
				SplitConj(
					Case(
						"the clipped partials form an n-vector",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Real]]("w")
							b.Assume()
							b.Show(
								"the vector is zero outside its coordinates",
								Simp(Fwd(vec_space.VecDef)),
								Derive(func(c *Argument) {
									c.FixAs[Nat]("i")
									past := c.Assume()
									c.Show(
										"the clipping sets this coordinate to zero",
										ByArith(past))
								}))
						})),
					Case(
						"each retained partial is smooth",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							within := b.Assume()
							shift := b.Have(
								"m + i lies within the full vector",
								"m + i < m + n",
								ByArith(within))
							coordinate := b.Have(
								"the clipped component is the indicated partial",
								"(λw:(num → real). «last partial vector»(m, n, F, w, i)) = partial_derivative(F, m + i)",
								Funext(),
								Derive(func(c *Argument) {
									c.FixAs[Fun[Nat, Real]]("w")
									c.Show(
										"the component is retained for i < n",
										By(within))
								}))
							b.Show(
								"smoothness of F gives smoothness of its partial",
								coordinate.Rw(),
								By(parts[1], shift, At(vec_smooth.SmoothPartial, d, U, F, b.TermAs[Nat]("m + i"))))
						}))))
			a.Show(
				"join the smooth coordinate projection and the smooth partial vector",
				base.Simp(Fwd(nat_arith.AddLeftZeroClause)),
				By(
					base,
					last,
					At(vec_smooth.SmoothMapConcat, d, m, n, U,
						a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«first vector block»(m)"),
						a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«last partial vector»(m, n, F)"))))
		})
		stationaryImage := ctx.Lemma(Statement{
			Binders: "∀m n:num. ∀F:((num → real) → real). ∀u v:(num → real).",
			Hypotheses: []string{
				"vec⟨m⟩(u)",
				"∀i:num. i < n ⇒ partial_derivative(«last-variable slice»(m, n, F, u), i, v) = &0",
			},
			Conclusion: "«gradient chart map»(m, n, F, «join vectors»(m, n, u, v)) = «append zero»(m, n, u)",
		}, func(
			a *Argument,
			m, n *Expr[Nat],
			F *Arrow[Fun[Nat, Real], Real],
			u, v *Arrow[Nat, Real],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"u is an m-vector",
				"v is stationary in the slice through u")
			base := a.Have(
				"the base coordinate of the joined vector is u",
				"«first vector block»(m, «join vectors»(m, n, u, v)) = u",
				By(parts[0], At(firstBlock, m, n, u, v)))
			zero := a.Have(
				"the last block of the gradient map is zero",
				"«last partial vector»(m, n, F, «join vectors»(m, n, u, v)) = (λi:num. &0)",
				Funext(),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Cases(b.Term("i < n"))
					b.When(
						"the retained components are the partials of the slice",
						func(c *Argument, index Fact) {
							partial := c.Have(
								"stationarity gives a zero partial of F",
								"partial_derivative(F, m + i, «join vectors»(m, n, u, v)) = &0",
								By(index, parts[1].At(i), At(slicePartial, m, n, i, u, v, F)))
							c.Show(
								"the component is zero",
								By(index, partial))
						})
					b.Otherwise(
						"the vector is clipped beyond dimension n",
						func(c *Argument, past Fact) {
							c.Show(
								"the component is zero",
								By(past))
						})
				}))
			a.Show(
				"the stationary point maps to the base with a zero last block",
				By(base, zero))
		})
		zeroExtensionSmooth := ctx.Lemma(Statement{
			Binders:    "∀m n:num. ∀U:set(num → real).",
			Hypotheses: []string{"U ⊆ {u:num → real | vec⟨m⟩(u)}"},
			Conclusion: "vec_smooth_map_on⟨m, m + n⟩(U, «append zero»(m, n))",
		}, func(a *Argument, m, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], vectors Fact) {
			identity := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λu:(num → real). u")
			zero := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λu:(num → real). λi:num. &0")
			identitySmooth := a.Have(
				"the identity on U is smooth",
				"vec_smooth_map_on⟨m, m⟩(U, λu:(num → real). u)",
				Simp(Fwd(vec_smooth.SmoothMapOnDef)),
				SplitConj(
					Case(
						"each input is an m-vector",
						BySets(vectors)),
					Case(
						"every coordinate is smooth",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Assume()
							b.Show(
								"smoothness of the coordinate reading",
								By(vectors, vec_smooth.SmoothCoordinate.At(m, U, i)))
						}))))
			zeroSmooth := a.Have(
				"the constant zero map on U is smooth",
				"vec_smooth_map_on⟨m, n⟩(U, λu:(num → real). λi:num. &0)",
				Simp(Fwd(vec_smooth.SmoothMapOnDef)),
				SplitConj(
					Case(
						"the constant zero vector belongs to the target space",
						By(At(
							vec_space.VecDef.Inst[Real](), a.TermAs[Real]("&0"), n, a.TermAs[Fun[Nat, Real]]("λi:num. &0")))),
					Case(
						"each coordinate is a smooth constant",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Assume()
							b.Show(
								"the zero coordinate is smooth",
								By(vectors, vec_smooth.SmoothConst.At(m, U, b.TermAs[Real]("&0"))))
						}))))
			a.Show(
				"the zero extension joins the two smooth maps",
				By(identitySmooth, zeroSmooth, At(vec_smooth.SmoothMapConcat, m, m, n, U, identity, zero)))
		})
		return ctx.Theorem(headline, func(
			arg *Argument, m, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], a, b *Arrow[Nat, Real],
			F *Arrow[Fun[Nat, Real], Real], given Fact,
		) {
			parts := arg.Conjuncts(
				given,
				"U is open",
				"F is smooth on U",
				"a is a parameter vector",
				"b is a last-variable vector",
				"the joint centre lies in U",
				"b is stationary with parameters a",
				"the Jacobian of the gradient map is nonsingular")
			d := arg.TermAs[Nat]("m + n")
			G := arg.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«gradient chart map»(m, n, F)")
			J := arg.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«append zero»(m, n)")
			w := arg.TermAs[Fun[Nat, Real]]("«join vectors»(m, n, a, b)")
			T := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(m)")
			S := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			Td := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(m + n)")
			TP := arg.TermAs[Set[Set[Prod[Fun[Nat, Real], Fun[Nat, Real]]]]](
				"product_topology(euclidean_topology(m), euclidean_topology(n))")
			join := arg.TermAs[Fun2[Prod[Fun[Nat, Real], Fun[Nat, Real]], Nat, Real]]("«join pair»(m, n)")
			smooth := arg.Have(
				"the map consisting of the parameters and the last partials is smooth",
				"vec_smooth_map_on⟨m + n, m + n⟩(U, «gradient chart map»(m, n, F))",
				By(parts[0], parts[1], At(gradientSmooth, m, n, U, F)))
			_, _, inverseNeighborhoods := arg.Obtain2(
				"the inverse function theorem gives a smooth local coordinate change",
				"∃V W:set(num → real). "+
					"    V ∈ euclidean_topology(m + n) ∧ "+
					"    W ∈ euclidean_topology(m + n) ∧ "+
					"    «join vectors»(m, n, a, b) ∈ V ∧ "+
					"    V ⊆ U ∧ "+
					"    vec_diffeomorphic_map⟨m + n⟩(V, W, «gradient chart map»(m, n, F))",
				By(parts[0], smooth, parts[4], parts[6], At(vec_smooth.SmoothInverseFunction, d, U, G, w)),
				Named("V", "W"))
			V, W := arg.TermAs[Set[Fun[Nat, Real]]]("V"), arg.TermAs[Set[Fun[Nat, Real]]]("W")
			near := arg.Conjuncts(
				inverseNeighborhoods,
				"V is open",
				"W is open",
				"the input centre is in V",
				"V lies in U",
				"G is a diffeomorphism from V to W")
			g, inverse := arg.ObtainAs[Fun2[Fun[Nat, Real], Nat, Real]](
				"choose the smooth inverse of G",
				"∃g:((num → real) → num → real). "+
					"    vec_diffeomorphic_map⟨m + n⟩(W, V, g) ∧ "+
					"    (∀w:(num → real). w ∈ V ⇒ g(«gradient chart map»(m, n, F, w)) = w) ∧ "+
					"    (∀y:(num → real). y ∈ W ⇒ «gradient chart map»(m, n, F, g(y)) = y)",
				Named("g"),
				By(near[4], At(vec_smooth.DiffeomorphismInverse, d, V, W, G)))
			inv := arg.Conjuncts(
				inverse,
				"g is a diffeomorphism",
				"g is a left inverse",
				"g is a right inverse")
			gSmooth := arg.Have(
				"g is smooth on W",
				"vec_smooth_map_on⟨m + n, m + n⟩(W, g)",
				By(inv[0], At(vec_smooth.DiffeomorphicMapDef, d, W, V, g)))
			gInto := arg.Have(
				"g takes values in V",
				"∀y:(num → real). y ∈ W ⇒ g(y) ∈ V",
				By(inv[0], At(vec_smooth.DiffeomorphicMapDef, d, W, V, g)))
			imageCentre := arg.Have(
				"the stationary centre maps to a with a zero last block",
				"«gradient chart map»(m, n, F, «join vectors»(m, n, a, b)) = «append zero»(m, n, a)",
				By(parts[2], parts[5], At(stationaryImage, m, n, F, a, b)))
			centreMaps := arg.Have(
				"G maps the input centre into W",
				"«gradient chart map»(m, n, F, «join vectors»(m, n, a, b)) ∈ W",
				By(near[4], near[2], At(vec_smooth.DiffeomorphicMapDef, d, V, W, G)))
			centreInW := arg.Have(
				"the zero extension of a belongs to W",
				"«append zero»(m, n, a) ∈ W",
				By(centreMaps, imageCentre))
			joinContinuous := arg.Have(
				"the coordinate join is continuous",
				"continuous_map(product_topology(euclidean_topology(m), euclidean_topology(n)), "+
					"    euclidean_topology(m + n), "+
					"    «join pair»(m, n))",
				By(
					At(euclidean_topology.BlockHomeomorphism, m, n),
					At(continuous.HomeomorphismContinuous.Inst(
						TypeBinder.BindA[Prod[Fun[Nat, Real], Fun[Nat, Real]]](), TypeBinder.BindB[Fun[Nat, Real]]()),
						TP, Td, join)))
			joinOpen := arg.Have(
				"the joint input neighborhood pulls back to an open set of pairs",
				"«join preimage»(m, n, V) ∈ product_topology(euclidean_topology(m), euclidean_topology(n))",
				By(
					joinContinuous,
					near[0],
					At(continuous.PreimageOpen.Inst(
						TypeBinder.BindA[Prod[Fun[Nat, Real], Fun[Nat, Real]]](), TypeBinder.BindB[Fun[Nat, Real]]()),
						TP,
						Td,
						join,
						V)))
			factorCentres := arg.Have(
				"the two centres lie in their Euclidean spaces",
				"a ∈ ⋃euclidean_topology(m) ∧ b ∈ ⋃euclidean_topology(n)",
				BySets(
					parts[2],
					parts[3],
					At(euclidean_topology.EuclideanSpace, m),
					At(euclidean_topology.EuclideanSpace, n)))
			pairCentre := arg.Have(
				"their pair lies in the product space",
				"(a, b) ∈ ⋃product_topology(euclidean_topology(m), euclidean_topology(n))",
				Simp(Fwd(product_topology.ProductSpace.Inst(
					TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[Fun[Nat, Real]]()))),
				By(
					factorCentres,
					set_product.InCross.At(
						arg.TermAs[Set[Fun[Nat, Real]]]("⋃euclidean_topology(m)"),
						arg.TermAs[Set[Fun[Nat, Real]]]("⋃euclidean_topology(n)"), a, b)))
			pairIn := arg.Have(
				"the preimage contains the pair of centres",
				"(a, b) ∈ «join preimage»(m, n, V)",
				BySets(pairCentre, near[2], At(pairs.Fst, a, b), At(pairs.Snd, a, b)))
			_, _, rectangle := arg.Obtain2(
				"choose an open rectangle whose joins belong to V",
				"∃R Q:set(num → real). "+
					"    R ∈ euclidean_topology(m) ∧ "+
					"    Q ∈ euclidean_topology(n) ∧ "+
					"    (a, b) ∈ set_cross(R, Q) ∧ "+
					"    set_cross(R, Q) ⊆ «join preimage»(m, n, V)",
				By(
					joinOpen,
					pairIn,
					At(product_topology.ProductOpenIff.Inst(
						TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[Fun[Nat, Real]]()), T, S,
						arg.TermAs[Set[Prod[Fun[Nat, Real], Fun[Nat, Real]]]]("«join preimage»(m, n, V)"))),
				Named("R", "Q"))
			P0, Q := arg.TermAs[Set[Fun[Nat, Real]]]("R"), arg.TermAs[Set[Fun[Nat, Real]]]("Q")
			box := arg.Conjuncts(
				rectangle,
				"R is open",
				"Q is open",
				"the rectangle contains the centre",
				"the rectangle lies in the preimage")
			centres := arg.Have(
				"the factors contain their respective centres",
				"a ∈ R ∧ b ∈ Q",
				By(box[2], set_product.InCross.At(P0, Q, a, b)))
			entire := arg.TermAs[Set[Fun[Nat, Real]]]("⋃euclidean_topology(m)")
			entireVectors := arg.Have(
				"the whole parameter space consists of m-vectors",
				"⋃euclidean_topology(m) ⊆ {u:num → real | vec⟨m⟩(u)}",
				BySets(At(euclidean_topology.EuclideanSpace, m)))
			Jsmooth := arg.Have(
				"appending zeros is smooth on the full parameter space",
				"vec_smooth_map_on⟨m, m + n⟩(⋃euclidean_topology(m), «append zero»(m, n))",
				By(entireVectors, At(zeroExtensionSmooth, m, n, entire)))
			subspace := arg.Have(
				"the subtopology on the full space is the original topology",
				"subtopology(euclidean_topology(m), ⋃euclidean_topology(m)) = euclidean_topology(m)",
				By(At(topological_space.SubtopologySelf.Inst[Fun[Nat, Real]](), T)))
			JsubContinuous := arg.Have(
				"the smooth zero extension is continuous on the parameter space",
				"continuous_map(subtopology(euclidean_topology(m), ⋃euclidean_topology(m)), "+
					"    euclidean_topology(m + n), "+
					"    «append zero»(m, n))",
				By(Jsmooth, At(vec_smooth.VecSmoothMapContinuous, m, d, entire, J)))
			Jcontinuous := arg.Have(
				"the zero extension is continuous for the Euclidean topologies",
				"continuous_map(euclidean_topology(m), euclidean_topology(m + n), «append zero»(m, n))",
				By(JsubContinuous, subspace))
			Jpre := arg.TermAs[Set[Fun[Nat, Real]]]("«zero-extension preimage»(m, n, W)")
			zeroOpen := arg.Have(
				"the zero extensions in W define an open parameter set",
				"«zero-extension preimage»(m, n, W) ∈ euclidean_topology(m)",
				By(
					Jcontinuous,
					near[1],
					At(continuous.PreimageOpen.Inst(
						TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[Fun[Nat, Real]]()), T, Td, J, W)))
			zeroCentre := arg.Have(
				"this open set contains a",
				"a ∈ «zero-extension preimage»(m, n, W)",
				BySets(factorCentres, centreInW))
			P := arg.TermAs[Set[Fun[Nat, Real]]]("R ∩ «zero-extension preimage»(m, n, W)")
			Popen := arg.Have(
				"intersecting with R gives an open parameter neighborhood",
				"R ∩ «zero-extension preimage»(m, n, W) ∈ euclidean_topology(m)",
				By(
					box[0],
					zeroOpen,
					At(euclidean_topology.EuclideanTopology, m),
					At(topological_space.InterOpen.Inst[Fun[Nat, Real]](), T, P0, Jpre)))
			Pcentre := arg.Have(
				"a belongs to the smaller parameter neighborhood",
				"a ∈ R ∩ «zero-extension preimage»(m, n, W)",
				BySets(centres, zeroCentre))
			Psubset := arg.Have(
				"the smaller neighborhood is in parameter space",
				"R ∩ «zero-extension preimage»(m, n, W) ⊆ ⋃euclidean_topology(m)",
				BySets())
			restrictedJ := arg.Have(
				"appending zeros stays smooth on the smaller neighborhood",
				"vec_smooth_map_on⟨m, m + n⟩(R ∩ «zero-extension preimage»(m, n, W), «append zero»(m, n))",
				By(Psubset, Jsmooth, At(vec_smooth.VecSmoothMapSubset, m, d, entire, P, J)))
			Jrange := arg.Have(
				"the zero extension of every parameter in the smaller neighborhood lies in W",
				"∀u:(num → real). u ∈ R ∩ «zero-extension preimage»(m, n, W) ⇒ «append zero»(m, n, u) ∈ W",
				BySets())
			GJ := arg.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("g ∘ «append zero»(m, n)")
			GJsmooth := arg.Have(
				"the inverse applied to the zero extension is smooth",
				"vec_smooth_map_on⟨m, m + n⟩(R ∩ «zero-extension preimage»(m, n, W), g ∘ «append zero»(m, n))",
				By(
					Popen,
					near[1],
					restrictedJ,
					Jrange,
					gSmooth,
					At(vec_smooth.SmoothMapCompose, m, d, d, P, W, J, g)))
			GJrange := arg.Have(
				"the inverse sends the zero extensions into V",
				"∀u:(num → real). u ∈ R ∩ «zero-extension preimage»(m, n, W) ⇒ (g ∘ «append zero»(m, n))(u) ∈ V",
				Derive(func(c *Argument) {
					u := c.FixAs[Fun[Nat, Real]]("u")
					inP := c.Assume()
					zeroInW := c.Have(
						"the zero extension of u lies in W",
						"«append zero»(m, n, u) ∈ W",
						By(inP, Jrange.At(u)))
					c.Show(
						"apply the inverse on W",
						Simp(Fwd(functions.ComposeApply)),
						By(zeroInW, gInto.At(c.TermAs[Fun[Nat, Real]]("«append zero»(m, n, u)"))))
				}))
			vectors := arg.Have(
				"V consists of vectors of dimension m + n",
				"V ⊆ {w:num → real | vec⟨m + n⟩(w)}",
				By(near[0], At(euclidean_topology.OpenSubsetSpace, d, V)))
			project := arg.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«last vector block»(m, n)")
			projectSmooth := arg.Have(
				"the last coordinate projection is smooth",
				"vec_smooth_map_on⟨m + n, n⟩(V, «last vector block»(m, n))",
				By(vectors, At(vec_smooth.SmoothCoordinateBlock, d, m, n, V)))
			h := arg.TermAs[Fun2[Fun[Nat, Real], Nat, Real]](
				"λu:(num → real). «last vector block»(m, n, g(«append zero»(m, n, u)))")
			hSmooth := arg.Have(
				"the last block of the inverse at the zero extension is smooth",
				"vec_smooth_map_on⟨m, n⟩(R ∩ «zero-extension preimage»(m, n, W), "+
					"    λu:(num → real). «last vector block»(m, n, g(«append zero»(m, n, u))))",
				By(
					Popen,
					near[0],
					GJsmooth,
					GJrange,
					projectSmooth,
					At(vec_smooth.SmoothMapCompose, m, d, n, P, V, GJ, project),
					functions.ComposeApply))
			arg.Show(
				"the smooth branch contains every stationary point in the smaller rectangle",
				Witness(P),
				Witness(Q),
				Witness(h),
				SplitConj(
					Case(
						"the factor neighborhoods and the branch meet the required conditions",
						By(Popen, box[1], Pcentre, centres, hSmooth)),
					Case(
						"the local inverse determines a last-block stationary point",
						Derive(func(c *Argument) {
							u := c.FixAs[Fun[Nat, Real]]("u")
							v := c.FixAs[Fun[Nat, Real]]("v")
							nearby := c.Assume()
							uP0vQ := c.Have(
								"the parameters lie in the original rectangle",
								"u ∈ R ∧ v ∈ Q",
								BySets(nearby))
							pairInBox := c.Have(
								"the pair lies in the rectangular preimage",
								"(u, v) ∈ «join preimage»(m, n, V)",
								BySets(uP0vQ, box[3], set_product.InCross))
							joinedIn := c.Have(
								"the joined vector lies in V",
								"«join vectors»(m, n, u, v) ∈ V",
								BySets(pairInBox, At(pairs.Fst, u, v), At(pairs.Snd, u, v)))
							onDomain := c.Have(
								"the joined vector lies in the domain of F",
								"«join vectors»(m, n, u, v) ∈ U",
								BySets(joinedIn, near[3]))
							coordinates := c.Have(
								"each input belongs to its Euclidean space",
								"vec⟨m⟩(u) ∧ vec⟨n⟩(v)",
								BySets(
									uP0vQ,
									box[0],
									box[1],
									At(euclidean_topology.EuclideanSpace, m),
									At(euclidean_topology.EuclideanSpace, n)))
							c.Show(
								"the joined point is valid and every stationary point agrees with the branch",
								SplitConj(
									Case(
										"the joined vector is in U",
										By(onDomain)),
									Case(
										"stationarity identifies its last block",
										Derive(func(e *Argument) {
											stationary := e.Assume()
											img := e.Have(
												"stationarity sends the joined vector to the zero extension",
												"«gradient chart map»(m, n, F, «join vectors»(m, n, u, v)) = «append zero»(m, n, u)",
												By(coordinates, stationary, At(stationaryImage, m, n, F, u, v)))
											back := e.Have(
												"the inverse at the zero extension is the joined vector",
												"g(«append zero»(m, n, u)) = «join vectors»(m, n, u, v)",
												By(joinedIn, img, inv[1].At(e.TermAs[Fun[Nat, Real]]("«join vectors»(m, n, u, v)"))))
											block := e.Have(
												"the last block of the joined vector is v",
												"«last vector block»(m, n, «join vectors»(m, n, u, v)) = v",
												By(coordinates, At(lastBlock, m, n, u, v)))
											e.Show(
												"the constructed branch therefore has value v",
												By(back, block))
										}))))
						}))))
		})
	}),
})}

// ChordParameterPacking identifies a parameter vector with its two coordinate
// blocks and its last, scalar coordinate.
var ChordParameterPacking = chordParameterPackingThm{family.Add(registry.ProofEntry{
	Name: "ChordParameterPacking",
	Key:  "prop_d8a00d26374f1018",
	Build: family.Theorem(Statement{
		Binders: "∀n:num.",
		Conclusion: "(∀u v:(num → real). ∀s:real. " +
			"    vec⟨n⟩(u) ∧ vec⟨n⟩(v) ⇒ " +
			"    vec⟨2 * n + 1⟩(«parameter vector»(n, u, v, s)) ∧ " +
			"    «first block»(n, «parameter vector»(n, u, v, s)) = u ∧ " +
			"    «second block»(n, «parameter vector»(n, u, v, s)) = v ∧ " +
			"    «parameter vector»(n, u, v, s, 2 * n) = s) ∧ " +
			"(∀w:(num → real). " +
			"    vec⟨2 * n + 1⟩(w) ⇒ " +
			"    «parameter vector»(n, «first block»(n, w), «second block»(n, w), w(2 * n)) = w)",
		Abbrev: Abbrev{
			{Name: "parameter vector", Text: "λn:num. λu v:(num → real). λs:real. λi:num. " +
				"    COND(i = 2 * n, s, COND(i < n, u(i), COND(i < n + n, v(i - n), &0)))"},
		},
	}, func(a *Argument, n *Expr[Nat]) {
		a.Show(
			"packing and reading the coordinates are inverse operations",
			SplitConj(
				Case(
					"packing creates a vector with the indicated blocks and last coordinate",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Real]]("u")
						b.FixAs[Fun[Nat, Real]]("v")
						b.FixAs[Real]("s")
						vectors := b.Conjuncts(
							b.Assume(),
							"u is an n-vector",
							"v is an n-vector")
						uZero := b.Unfolded(vectors[0], vec_space.VecDef)
						vZero := b.Unfolded(vectors[1], vec_space.VecDef)
						b.Show(
							"the three sets of coordinates have their original values",
							SplitConjAll(
								Case(
									"the parameter vector is zero past its last coordinate",
									Simp(Fwd(vec_space.VecDef)),
									Derive(func(c *Argument) {
										c.FixAs[Nat]("i")
										past := c.Assume()
										c.Show(
											"none of the retained indices reaches i",
											ByArith(past))
									})),
								Case(
									"the first block recovers u",
									Funext(),
									Derive(func(c *Argument) {
										i := c.FixAs[Nat]("i")
										c.Cases(c.Term("i < n"))
										c.When(
											"within the first block",
											func(d *Argument, inside Fact) {
												d.Show(
													"packing reads u at i",
													ByArith(inside))
											})
										c.Otherwise(
											"past the first block",
											func(d *Argument, past Fact) {
												d.Show(
													"both coordinates vanish",
													ByArith(past, uZero.At(i)))
											})
									})),
								Case(
									"the second block recovers v",
									Funext(),
									Derive(func(c *Argument) {
										i := c.FixAs[Nat]("i")
										c.Cases(c.Term("i < n"))
										c.When(
											"within the second block",
											func(d *Argument, inside Fact) {
												d.Show(
													"packing reads v at the unshifted index",
													ByArith(inside))
											})
										c.Otherwise(
											"past the second block",
											func(d *Argument, past Fact) {
												d.Show(
													"both coordinates vanish",
													ByArith(past, vZero.At(i)))
											})
									})),
								Case(
									"the coordinate at index 2n is s",
									ByArith())))
					})),
				Case(
					"a parameter vector is recovered from its coordinates",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Real]]("w")
						vanishes := b.Unfolded(b.Assume(), vec_space.VecDef)
						b.Show(
							"the repacking agrees at every index",
							Funext(),
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								c.Cases(c.Term("i = 2 * n"))
								c.When(
									"at the scalar coordinate",
									func(d *Argument, last Fact) {
										d.Show(
											"repacking reads the scalar entry",
											ByArith(last))
									})
								c.Otherwise(
									"at a different coordinate",
									func(d *Argument, other Fact) {
										d.Cases(d.Term("i < n"))
										d.When(
											"in the first block",
											func(e *Argument, first Fact) {
												e.Show(
													"the first block reads w at i",
													ByArith(first, other))
											})
										d.Otherwise(
											"at or past the second block",
											func(e *Argument, afterFirst Fact) {
												e.Cases(e.Term("i < n + n"))
												e.When(
													"in the second block",
													func(f *Argument, second Fact) {
														f.Show(
															"shifting the index out and back gives i",
															ByArith(other, afterFirst, second))
													})
												e.Otherwise(
													"past both blocks and the scalar coordinate",
													func(f *Argument, past Fact) {
														bound := f.Have(
															"the index is outside the parameter vector",
															"2 * n + 1 ≤ i",
															ByArith(other, past))
														f.Show(
															"both coordinates are zero",
															ByArith(other, afterFirst, past, bound, vanishes.At(i)))
													})
											})
									})
							}))
					}))))
	}),
})}

// ChordMinimizerLocalPatch gives an open neighborhood of a diagonal
// parameter vector. On its intersection with the admissible time interval,
// the chord minimum is strict and varies smoothly in the chart.
var ChordMinimizerLocalPatch = chordMinimizerLocalPatchThm{family.Add(registry.ProofEntry{
	Name: "ChordMinimizerLocalPatch",
	Key:  "prop_bcb5f69ba1d13f82",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀e:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀s:real.",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "compatible_chart(M, e)", "x ∈ fst(e)"},
		Conclusion: "∃O:set(num → real). " +
			"    «parameter vector»(M.dim, snd(e, x), snd(e, x), s) ∈ O ∧ «minimizer patch»(M, ρ, c, e, O)",
		Abbrev: Abbrev{
			{Name: "join vectors", Text: "λm n:num. λu v:(num → real). λi:num. " +
				"    COND(i < m, u(i), COND(i < m + n, v(i - m), &0))"},
			{Name: "coordinate block", Text: "λk n:num. λw:(num → real). λi:num. COND(i < n, w(k + i), &0)"},
			{Name: "block preimage", Text: "λd k n:num. λV:set(num → real). " +
				"    {w:num → real | vec⟨d⟩(w) ∧ «coordinate block»(k, n, w) ∈ V}"},
			{Name: "pair domain", Text: "λn:num. λV:set(num → real). " +
				"    {w:num → real | vec⟨n + n⟩(w) ∧ «first block»(n, w) ∈ V ∧ «second block»(n, w) ∈ V}"},
			{Name: "joint chart domain", Text: "λe:prod(set(A), A → num → real). " +
				"    {w:num → real | " +
				"        vec⟨2 * M.dim + 1 + M.dim⟩(w) ∧ " +
				"        «coordinate block»(0, M.dim, w) ∈ image(snd(e), fst(e)) ∧ " +
				"        «coordinate block»(M.dim, M.dim, w) ∈ image(snd(e), fst(e)) ∧ " +
				"        «coordinate block»(2 * M.dim + 1, M.dim, w) ∈ image(snd(e), fst(e))}"},
			{Name: "chart pair distance", Text: "λe:prod(set(A), A → num → real). λw:(num → real). " +
				"    chord_distance⟨M.dim⟩(ρ, " +
				"        c, " +
				"        inverse_on(fst(e), snd(e), «first block»(M.dim, w)), " +
				"        inverse_on(fst(e), snd(e), «second block»(M.dim, w)))"},
			{Name: "first pair distance", Text: "λe:prod(set(A), A → num → real). λw:(num → real). " +
				"    «chart pair distance»(e, " +
				"        «join vectors»(M.dim, " +
				"            M.dim, " +
				"            «coordinate block»(0, M.dim, w), " +
				"            «coordinate block»(2 * M.dim + 1, M.dim, w)))"},
			{Name: "second pair distance", Text: "λe:prod(set(A), A → num → real). λw:(num → real). " +
				"    «chart pair distance»(e, " +
				"        «join vectors»(M.dim, " +
				"            M.dim, " +
				"            «coordinate block»(M.dim, M.dim, w), " +
				"            «coordinate block»(2 * M.dim + 1, M.dim, w)))"},
			{Name: "packed weighted distance", Text: "λe:prod(set(A), A → num → real). λw:(num → real). " +
				"    (&1 - w(2 * M.dim)) * «first pair distance»(e, w) + " +
				"    w(2 * M.dim) * «second pair distance»(e, w)"},
			{Name: "first chart point", Text: "λe:prod(set(A), A → num → real). λu:(num → real). " +
				"    inverse_on(fst(e), snd(e), «first block»(M.dim, u))"},
			{Name: "second chart point", Text: "λe:prod(set(A), A → num → real). λu:(num → real). " +
				"    inverse_on(fst(e), snd(e), «second block»(M.dim, u))"},
			{Name: "weighted chart objective", Text: "λe:prod(set(A), A → num → real). " +
				"λu:(num → real). " +
				"λz:A. " +
				"    «weighted distance»(M, " +
				"        ρ, " +
				"        c, " +
				"        «first chart point»(e, u), " +
				"        «second chart point»(e, u), " +
				"        u(2 * M.dim), " +
				"        z)"},
			{Name: "weighted chart slice", Text: "λe:prod(set(A), A → num → real). λu y:(num → real). " +
				"    «weighted chart objective»(e, u, inverse_on(fst(e), snd(e), y))"},
			{Name: "packed chart slice", Text: "λe:prod(set(A), A → num → real). λu v:(num → real). " +
				"    «packed weighted distance»(e, «join vectors»(2 * M.dim + 1, M.dim, u, v))"},
			{Name: "chart parameters", Text: "λe:prod(set(A), A → num → real). " +
				"    {u:num → real | " +
				"        vec⟨2 * M.dim + 1⟩(u) ∧ " +
				"        «first block»(M.dim, u) ∈ image(snd(e), fst(e)) ∧ " +
				"        «second block»(M.dim, u) ∈ image(snd(e), fst(e))}"},
			{Name: "parameter vector", Text: "λn:num. λu v:(num → real). λs:real. λi:num. " +
				"    COND(i = 2 * n, s, COND(i < n, u(i), COND(i < n + n, v(i - n), &0)))"},
			{Name: "diagonal parameters", Text: "λe:prod(set(A), A → num → real). λx:A. λs:real. " +
				"    «parameter vector»(M.dim, snd(e, x), snd(e, x), s)"},
			{Name: "last partial vector", Text: "λm n:num. " +
				"λF:((num → real) → real). " +
				"λw:(num → real). " +
				"λi:num. " +
				"    COND(i < n, partial_derivative(F, m + i, w), &0)"},
			{Name: "gradient chart map", Text: "λm n:num. λF:((num → real) → real). λw:(num → real). " +
				"    «join vectors»(m, n, «first block»(m, w), «last partial vector»(m, n, F, w))"},
			{Name: "diagonal slice", Text: "λe:prod(set(A), A → num → real). λx:A. λy:(num → real). " +
				"    chord_distance⟨M.dim⟩(ρ, c, x, inverse_on(fst(e), snd(e), y))"},
			{Name: "diagonal Hessian", Text: "λe:prod(set(A), A → num → real). λx:A. λi j:num. " +
				"    partial_derivative(partial_derivative(«diagonal slice»(e, x), i), j, snd(e, x))"},
			{Name: "chart preimage", Text: "λe:prod(set(A), A → num → real). λQ:set(num → real). " +
				"    {z:A | z ∈ fst(e) ∧ snd(e, z) ∈ Q}"},
			{Name: "parameter neighborhood", Text: "λd n:num. λP I:set(num → real). " +
				"    P ∩ «block preimage»(d, 0, n, I) ∩ «block preimage»(d, n, n, I)"},
			{Name: "minimizes weighted objective", Text: "λe:prod(set(A), A → num → real). " +
				"λu:(num → real). " +
				"λz:A. " +
				"∀y:A. " +
				"    y ∈ ⋃M.topology ⇒ «weighted chart objective»(e, u, z) ≤ «weighted chart objective»(e, u, y)"},
			{Name: "parameter interval domain", Text: "λd i:num. " +
				"    {u:num → real | vec⟨d⟩(u) ∧ -(&1 / &2) < u(i) ∧ u(i) < &3 / &2}"},
			{Name: "decoded chord minimizer", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λe:prod(set(A), A → num → real). " +
				"λu:(num → real). " +
				"    chord_minimizer(M, " +
				"        ρ, " +
				"        c, " +
				"        inverse_on(fst(e), snd(e), «first block»(M.dim, u)), " +
				"        inverse_on(fst(e), snd(e), «second block»(M.dim, u)), " +
				"        u(2 * M.dim))"},
			{Name: "strictly minimizing coordinates", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λe:prod(set(A), A → num → real). " +
				"λw:(num → real). " +
				"    «decoded chord minimizer»(M, ρ, c, e, w) ∈ fst(e) ∧ " +
				"    (∀z:A. " +
				"        z ∈ ⋃M.topology ∧ z ≠ «decoded chord minimizer»(M, ρ, c, e, w) ⇒ " +
				"        «weighted distance»(M, " +
				"            ρ, " +
				"            c, " +
				"            inverse_on(fst(e), snd(e), «first block»(M.dim, w)), " +
				"            inverse_on(fst(e), snd(e), «second block»(M.dim, w)), " +
				"            w(2 * M.dim), " +
				"            «decoded chord minimizer»(M, ρ, c, e, w)) < " +
				"        «weighted distance»(M, " +
				"            ρ, " +
				"            c, " +
				"            inverse_on(fst(e), snd(e), «first block»(M.dim, w)), " +
				"            inverse_on(fst(e), snd(e), «second block»(M.dim, w)), " +
				"            w(2 * M.dim), " +
				"            z))"},
			{Name: "minimizer patch", Text: "λM:manifold_ops(A). " +
				"λρ:(num → A → real). " +
				"λc:(num → prod(set(A), A → num → real)). " +
				"λe:prod(set(A), A → num → real). " +
				"λO:set(num → real). " +
				"    O ∈ euclidean_topology(2 * M.dim + 1) ∧ " +
				"    (∀w:(num → real). " +
				"        w ∈ O ∧ -(&1 / &2) < w(2 * M.dim) ∧ w(2 * M.dim) < &3 / &2 ⇒ " +
				"        «strictly minimizing coordinates»(M, ρ, c, e, w)) ∧ " +
				"    vec_smooth_map_on⟨2 * M.dim + 1, M.dim⟩( " +
				"        O ∩ «parameter interval domain»(2 * M.dim + 1, 2 * M.dim), " +
				"        λw:(num → real). snd(e, «decoded chord minimizer»(M, ρ, c, e, w)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		joinBlocks := ctx.Lemma(Statement{
			Binders:    "∀m n:num. ∀u v:(num → real).",
			Hypotheses: []string{"vec⟨m⟩(u)", "vec⟨n⟩(v)"},
			Conclusion: "vec⟨m + n⟩(«join vectors»(m, n, u, v)) ∧ " +
				"«first block»(m, «join vectors»(m, n, u, v)) = u ∧ " +
				"«coordinate block»(m, n, «join vectors»(m, n, u, v)) = v",
		}, func(a *Argument, m, n *Expr[Nat], u, v *Arrow[Nat, Real], given Fact) {
			vectors := a.Conjuncts(
				given,
				"u is an m-vector",
				"v is an n-vector")
			uZero := a.Unfolded(vectors[0], vec_space.VecDef)
			vZero := a.Unfolded(vectors[1], vec_space.VecDef)
			a.Show(
				"joining preserves the two blocks and clips the result to length m + n",
				SplitConjAll(
					Case(
						"the joined vector vanishes outside its coordinates",
						Simp(Fwd(vec_space.VecDef)),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							past := b.Assume()
							b.Show(
								"the index is past both blocks",
								ByArith(past))
						})),
					Case(
						"the initial block recovers u",
						Funext(),
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Cases(b.Term("i < m"))
							b.When(
								"within the block",
								func(c *Argument, inside Fact) {
									c.Show(
										"the join reads the coordinate of u",
										By(inside))
								})
							b.Otherwise(
								"past the block",
								func(c *Argument, past Fact) {
									c.Show(
										"both coordinates vanish",
										ByArith(past, uZero.At(i)))
								})
						})),
					Case(
						"the final block recovers v",
						Funext(),
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Cases(b.Term("i < n"))
							b.When(
								"within the block",
								func(c *Argument, inside Fact) {
									c.Show(
										"shift by m and then read back the coordinate of v",
										ByArith(inside))
								})
							b.Otherwise(
								"past the block",
								func(c *Argument, past Fact) {
									c.Show(
										"both coordinates vanish",
										ByArith(past, vZero.At(i)))
								})
						}))))
		})
		prefixBlock := ctx.Lemma(Statement{
			Binders:    "∀m n k r:num. ∀u v:(num → real).",
			Hypotheses: []string{"k + r ≤ m"},
			Conclusion: "«coordinate block»(k, r, «join vectors»(m, n, u, v)) = «coordinate block»(k, r, u)",
		}, func(a *Argument, m, n, k, r *Expr[Nat], u, v *Arrow[Nat, Real], bound Fact) {
			a.Show(
				"a coordinate block contained in u is unchanged by joining",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.Term("i < r"))
					b.When(
						"within the projected block",
						func(c *Argument, inside Fact) {
							readU := c.Have(
								"the shifted index belongs to u",
								"k + i < m",
								ByArith(bound, inside))
							c.Show(
								"the two projections agree",
								ByArith(readU, inside))
						})
					b.Otherwise(
						"past the projected block",
						func(c *Argument, past Fact) {
							c.Show(
								"both projections are zero",
								ByArith(past))
						})
				}))
		})
		blockOpen := ctx.Lemma(Statement{
			Binders:    "∀d k n:num. ∀V:set(num → real).",
			Hypotheses: []string{"V ∈ euclidean_topology(n)"},
			Conclusion: "«block preimage»(d, k, n, V) ∈ euclidean_topology(d)",
		}, func(a *Argument, d, k, n *Expr[Nat], V *Expr[Set[Fun[Nat, Real]]], openV Fact) {
			T := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(d)")
			S := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			room := a.TermAs[Set[Fun[Nat, Real]]]("⋃euclidean_topology(d)")
			projection := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«coordinate block»(k, n)")
			vectors := a.Have(
				"the Euclidean space consists of d-vectors",
				"⋃euclidean_topology(d) ⊆ {w:num → real | vec⟨d⟩(w)}",
				BySets(euclidean_topology.EuclideanSpace.At(d)))
			smooth := a.Have(
				"reading a block is smooth on the whole space",
				"vec_smooth_map_on⟨d, n⟩(⋃euclidean_topology(d), «coordinate block»(k, n))",
				By(vectors, At(vec_smooth.SmoothCoordinateBlock, d, k, n, room)))
			continuousOn := a.Have(
				"the smooth block reading is continuous on the whole space",
				"continuous_map(subtopology(euclidean_topology(d), ⋃euclidean_topology(d)), "+
					"    euclidean_topology(n), "+
					"    «coordinate block»(k, n))",
				By(smooth, At(vec_smooth.VecSmoothMapContinuous, d, n, room, projection)))
			continuousIn := a.Have(
				"the block reading is continuous in the ambient topology",
				"continuous_map(euclidean_topology(d), euclidean_topology(n), «coordinate block»(k, n))",
				By(continuousOn, At(topological_space.SubtopologySelf.Inst[Fun[Nat, Real]](), T)))
			preimage := a.Have(
				"the inverse image of the target open set is open",
				"preimage_on(⋃euclidean_topology(d), «coordinate block»(k, n), V) ∈ euclidean_topology(d)",
				By(
					continuousIn,
					openV,
					At(
						continuous.PreimageOpen.Inst(
							TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[Fun[Nat, Real]]()),
						T,
						S,
						projection,
						V)))
			exact := a.Have(
				"the inverse image is the stated block condition",
				"preimage_on(⋃euclidean_topology(d), «coordinate block»(k, n), V) = «block preimage»(d, k, n, V)",
				BySets(euclidean_topology.EuclideanSpace.At(d)))
			a.Show(
				"the block condition defines an open set",
				By(preimage, exact))
		})
		pairCompose := ctx.Lemma(Statement{
			Binders: "∀d n:num. " +
				"∀U V:set(num → real). " +
				"∀f g:((num → real) → num → real). " +
				"∀D:((num → real) → real).",
			Hypotheses: []string{
				"U ∈ euclidean_topology(d)", "V ∈ euclidean_topology(n)",
				"vec_smooth_map_on⟨d, n⟩(U, f)", "vec_smooth_map_on⟨d, n⟩(U, g)",
				"∀w:(num → real). w ∈ U ⇒ f(w) ∈ V ∧ g(w) ∈ V",
				"vec_smooth_on⟨n + n⟩(«pair domain»(n, V), D)",
			},
			Conclusion: "vec_smooth_on⟨d⟩(U, λw:(num → real). D(«join vectors»(n, n, f(w), g(w))))",
		}, func(a *Argument, d, n *Expr[Nat], U, V *Expr[Set[Fun[Nat, Real]]],
			f, g *Arrow2[Fun[Nat, Real], Nat, Real], D *Arrow[Fun[Nat, Real], Real], given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"U is open",
				"V is open",
				"f is smooth",
				"g is smooth",
				"the two maps take values in V",
				"D is smooth on the domain of vector pairs")
			nn := a.TermAs[Nat]("n + n")
			T := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n + n)")
			leftSet := a.TermAs[Set[Fun[Nat, Real]]]("«block preimage»(n + n, 0, n, V)")
			rightSet := a.TermAs[Set[Fun[Nat, Real]]]("«block preimage»(n + n, n, n, V)")
			pairSet := a.TermAs[Set[Fun[Nat, Real]]]("«pair domain»(n, V)")
			left := a.Have(
				"the condition on the first block is open",
				"«block preimage»(n + n, 0, n, V) ∈ euclidean_topology(n + n)",
				By(parts[1], At(blockOpen, nn, a.TermAs[Nat]("0"), n, V)))
			right := a.Have(
				"the condition on the second block is open",
				"«block preimage»(n + n, n, n, V) ∈ euclidean_topology(n + n)",
				By(parts[1], At(blockOpen, nn, n, n, V)))
			meet := a.Have(
				"the open block conditions have an open intersection",
				"«block preimage»(n + n, 0, n, V) ∩ «block preimage»(n + n, n, n, V) ∈ euclidean_topology(n + n)",
				By(
					left,
					right,
					euclidean_topology.EuclideanTopology.At(nn),
					At(topological_space.InterOpen.Inst[Fun[Nat, Real]](), T, leftSet, rightSet)))
			meetEq := a.Have(
				"their intersection is the domain of coordinate pairs",
				"«pair domain»(n, V) = «block preimage»(n + n, 0, n, V) ∩ «block preimage»(n + n, n, n, V)",
				Simp(Fwd(nat_arith.AddLeftZeroClause)),
				BySets())
			openPair := a.Have(
				"the domain of coordinate pairs is open",
				"«pair domain»(n, V) ∈ euclidean_topology(n + n)",
				By(meet, meetEq))
			joinMap := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]](
				"λw:(num → real). «join vectors»(n, n, f(w), g(w))")
			smoothJoin := a.Have(
				"joining f and g gives a smooth map",
				"vec_smooth_map_on⟨d, n + n⟩(U, λw:(num → real). «join vectors»(n, n, f(w), g(w)))",
				By(parts[2], parts[3], At(vec_smooth.SmoothMapConcat, d, n, n, U, f, g)))
			rangeJoin := a.Have(
				"the joined vectors lie in the domain of D",
				"∀w:(num → real). w ∈ U ⇒ «join vectors»(n, n, f(w), g(w)) ∈ «pair domain»(n, V)",
				Derive(func(b *Argument) {
					w := b.FixAs[Fun[Nat, Real]]("w")
					inU := b.Assume()
					fw := b.TermAs[Fun[Nat, Real]]("f(w)")
					gw := b.TermAs[Fun[Nat, Real]]("g(w)")
					values := b.Have(
						"the coordinate vectors belong to V",
						"f(w) ∈ V ∧ g(w) ∈ V",
						By(inU, parts[4].At(w)))
					vectors := b.Have(
						"the coordinate vectors are n-vectors",
						"vec⟨n⟩(f(w)) ∧ vec⟨n⟩(g(w))",
						BySets(values, parts[1], euclidean_topology.OpenSubsetSpace.At(n, V)))
					block := b.Have(
						"the join has the original coordinate blocks",
						"vec⟨n + n⟩(«join vectors»(n, n, f(w), g(w))) ∧ "+
							"«first block»(n, «join vectors»(n, n, f(w), g(w))) = f(w) ∧ "+
							"«second block»(n, «join vectors»(n, n, f(w), g(w))) = g(w)",
						By(vectors, At(joinBlocks, n, n, fw, gw)))
					coords := b.Conjuncts(
						block,
						"the join has dimension n + n",
						"the first block is f(w)",
						"the second block is g(w)")
					left := b.Have(
						"the first block lies in V",
						"«first block»(n, «join vectors»(n, n, f(w), g(w))) ∈ V",
						By(coords[1], values))
					right := b.Have(
						"the second block lies in V",
						"«second block»(n, «join vectors»(n, n, f(w), g(w))) ∈ V",
						By(coords[2], values))
					b.Show(
						"both blocks lie in V",
						BySets(coords[0], left, right))
				}))
			a.Show(
				"compose the smooth pair map with D",
				By(
					parts[0],
					openPair,
					smoothJoin,
					rangeJoin,
					parts[5],
					At(vec_smooth.SmoothCompose, d, nn, U, pairSet, joinMap, D)))
		})
		threeBlocks := ctx.Lemma(Statement{
			Binders: "∀d n k l h:num. ∀V:set(num → real).",
			Conclusion: "{w:num → real | " +
				"    vec⟨d⟩(w) ∧ " +
				"    «coordinate block»(k, n, w) ∈ V ∧ " +
				"    «coordinate block»(l, n, w) ∈ V ∧ " +
				"    «coordinate block»(h, n, w) ∈ V} = " +
				"«block preimage»(d, k, n, V) ∩ «block preimage»(d, l, n, V) ∩ «block preimage»(d, h, n, V)",
		}, func(a *Argument, d, n, k, l, h *Expr[Nat], V *Expr[Set[Fun[Nat, Real]]]) {
			a.Show(
				"the three membership tests are those of the intersection",
				BySets())
		})
		packedSmooth := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀e:prod(set(A), A → num → real).",
			Hypotheses: []string{"chart_partition(M, ρ, c)", "compatible_chart(M, e)"},
			Conclusion: "«joint chart domain»(e) ∈ euclidean_topology(2 * M.dim + 1 + M.dim) ∧ " +
				"vec_smooth_on⟨2 * M.dim + 1 + M.dim⟩(«joint chart domain»(e), «packed weighted distance»(e))",
		}, func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
			e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the weights are a chart partition",
				"e is a compatible chart")
			n := a.TermAs[Nat]("M.dim")
			m := a.TermAs[Nat]("2 * M.dim + 1")
			d := a.TermAs[Nat]("2 * M.dim + 1 + M.dim")
			T := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2 * M.dim + 1 + M.dim)")
			V := a.TermAs[Set[Fun[Nat, Real]]]("image(snd(e), fst(e))")
			U := a.TermAs[Set[Fun[Nat, Real]]]("«joint chart domain»(e)")
			b0 := a.TermAs[Set[Fun[Nat, Real]]](
				"«block preimage»(2 * M.dim + 1 + M.dim, 0, M.dim, image(snd(e), fst(e)))")
			b1 := a.TermAs[Set[Fun[Nat, Real]]](
				"«block preimage»(2 * M.dim + 1 + M.dim, M.dim, M.dim, image(snd(e), fst(e)))")
			b2 := a.TermAs[Set[Fun[Nat, Real]]](
				"«block preimage»(2 * M.dim + 1 + M.dim, 2 * M.dim + 1, M.dim, image(snd(e), fst(e)))")
			b01 := a.TermAs[Set[Fun[Nat, Real]]](
				"«block preimage»(2 * M.dim + 1 + M.dim, 0, M.dim, image(snd(e), fst(e))) ∩ " +
					"«block preimage»(2 * M.dim + 1 + M.dim, M.dim, M.dim, image(snd(e), fst(e)))")
			chartOpen := a.Have(
				"the chart image is open",
				"image(snd(e), fst(e)) ∈ euclidean_topology(M.dim)",
				By(parts[1], smooth_manifold.CompatibleChartImage.At(M, e)))
			o0 := a.Have(
				"the first endpoint condition defines an open set",
				"«block preimage»(2 * M.dim + 1 + M.dim, 0, M.dim, image(snd(e), fst(e))) ∈ "+
					"euclidean_topology(2 * M.dim + 1 + M.dim)",
				By(chartOpen, At(blockOpen, d, a.TermAs[Nat]("0"), n, V)))
			o1 := a.Have(
				"the second endpoint condition defines an open set",
				"«block preimage»(2 * M.dim + 1 + M.dim, M.dim, M.dim, image(snd(e), fst(e))) ∈ "+
					"euclidean_topology(2 * M.dim + 1 + M.dim)",
				By(chartOpen, At(blockOpen, d, n, n, V)))
			o2 := a.Have(
				"the minimization variable condition defines an open set",
				"«block preimage»(2 * M.dim + 1 + M.dim, 2 * M.dim + 1, M.dim, image(snd(e), fst(e))) ∈ "+
					"euclidean_topology(2 * M.dim + 1 + M.dim)",
				By(chartOpen, At(blockOpen, d, m, n, V)))
			space := euclidean_topology.EuclideanTopology.At(d)
			inter := topological_space.InterOpen.Inst[Fun[Nat, Real]]()
			ends := a.Have(
				"the two endpoint conditions meet in an open set",
				"«block preimage»(2 * M.dim + 1 + M.dim, 0, M.dim, image(snd(e), fst(e))) ∩ "+
					"«block preimage»(2 * M.dim + 1 + M.dim, M.dim, M.dim, image(snd(e), fst(e))) ∈ "+
					"euclidean_topology(2 * M.dim + 1 + M.dim)",
				By(space, o0, o1, At(inter, T, b0, b1)))
			domain := a.Have(
				"the intersection of the three conditions is the joint chart domain",
				"«joint chart domain»(e) = "+
					"«block preimage»(2 * M.dim + 1 + M.dim, 0, M.dim, image(snd(e), fst(e))) ∩ "+
					"«block preimage»(2 * M.dim + 1 + M.dim, M.dim, M.dim, image(snd(e), fst(e))) ∩ "+
					"«block preimage»(2 * M.dim + 1 + M.dim, 2 * M.dim + 1, M.dim, image(snd(e), fst(e)))",
				By(At(threeBlocks, d, n, a.TermAs[Nat]("0"), n, m, V)))
			open := a.Have(
				"the joint chart domain is open",
				"«joint chart domain»(e) ∈ euclidean_topology(2 * M.dim + 1 + M.dim)",
				domain.Rw(),
				By(space, ends, o2, At(inter, T, b01, b2)))
			vectors := a.Have(
				"the joint domain consists of vectors of the ambient dimension",
				"«joint chart domain»(e) ⊆ {w:num → real | vec⟨2 * M.dim + 1 + M.dim⟩(w)}",
				BySets())
			p0 := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«coordinate block»(0, M.dim)")
			p1 := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«coordinate block»(M.dim, M.dim)")
			p2 := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«coordinate block»(2 * M.dim + 1, M.dim)")
			smooth0 := a.Have(
				"the first endpoint coordinates depend smoothly on the joint vector",
				"vec_smooth_map_on⟨2 * M.dim + 1 + M.dim, M.dim⟩(«joint chart domain»(e), "+
					"    «coordinate block»(0, M.dim))",
				By(vectors, At(vec_smooth.SmoothCoordinateBlock, d, a.TermAs[Nat]("0"), n, U)))
			smooth1 := a.Have(
				"the second endpoint coordinates depend smoothly on the joint vector",
				"vec_smooth_map_on⟨2 * M.dim + 1 + M.dim, M.dim⟩(«joint chart domain»(e), "+
					"    «coordinate block»(M.dim, M.dim))",
				By(vectors, At(vec_smooth.SmoothCoordinateBlock, d, n, n, U)))
			smooth2 := a.Have(
				"the minimization coordinates depend smoothly on the joint vector",
				"vec_smooth_map_on⟨2 * M.dim + 1 + M.dim, M.dim⟩(«joint chart domain»(e), "+
					"    «coordinate block»(2 * M.dim + 1, M.dim))",
				By(vectors, At(vec_smooth.SmoothCoordinateBlock, d, m, n, U)))
			target0 := a.Have(
				"the first endpoint and minimization coordinates lie in the chart image",
				Statement{
					Binders: "∀w:(num → real).",
					Hypotheses: []string{
						"w ∈ «joint chart domain»(e)",
					},
					Conclusion: "«coordinate block»(0, M.dim, w) ∈ image(snd(e), fst(e)) ∧ " +
						"«coordinate block»(2 * M.dim + 1, M.dim, w) ∈ image(snd(e), fst(e))",
				},
				BySets())
			target1 := a.Have(
				"the second endpoint and minimization coordinates lie in the chart image",
				Statement{
					Binders: "∀w:(num → real).",
					Hypotheses: []string{
						"w ∈ «joint chart domain»(e)",
					},
					Conclusion: "«coordinate block»(M.dim, M.dim, w) ∈ image(snd(e), fst(e)) ∧ " +
						"«coordinate block»(2 * M.dim + 1, M.dim, w) ∈ image(snd(e), fst(e))",
				},
				BySets())
			two := a.Have(
				"the pair dimensions agree",
				"M.dim + M.dim = 2 * M.dim",
				ByArith())
			D := a.TermAs[Fun[Fun[Nat, Real], Real]]("«chart pair distance»(e)")
			distanceSmooth := a.Have(
				"the chord distance between two chart points is smooth in the joint coordinates",
				"vec_smooth_on⟨M.dim + M.dim⟩(«pair domain»(M.dim, image(snd(e), fst(e))), "+
					"    «chart pair distance»(e))",
				two.Rw(),
				By(parts[0], parts[1], At(PartitionChordDistance, M, ρ, c)))
			first := a.Have(
				"the first distance to the minimization point is smooth",
				"vec_smooth_on⟨2 * M.dim + 1 + M.dim⟩(«joint chart domain»(e), «first pair distance»(e))",
				By(
					open,
					chartOpen,
					smooth0,
					smooth2,
					target0,
					distanceSmooth,
					At(pairCompose, d, n, U, V, p0, p2, D)))
			second := a.Have(
				"the second distance to the minimization point is smooth",
				"vec_smooth_on⟨2 * M.dim + 1 + M.dim⟩(«joint chart domain»(e), «second pair distance»(e))",
				By(
					open,
					chartOpen,
					smooth1,
					smooth2,
					target1,
					distanceSmooth,
					At(pairCompose, d, n, U, V, p1, p2, D)))
			i := a.TermAs[Nat]("2 * M.dim")
			s := a.TermAs[Fun[Fun[Nat, Real], Real]]("λw:(num → real). w(2 * M.dim)")
			one := a.TermAs[Fun[Fun[Nat, Real], Real]]("λw:(num → real). &1")
			oneMinusS := a.TermAs[Fun[Fun[Nat, Real], Real]]("λw:(num → real). &1 - w(2 * M.dim)")
			scalar := a.Have(
				"the scalar coordinate is smooth",
				"vec_smooth_on⟨2 * M.dim + 1 + M.dim⟩(«joint chart domain»(e), λw:(num → real). w(2 * M.dim))",
				By(vectors, vec_smooth.SmoothCoordinate.At(d, U, i)))
			constant := a.Have(
				"the constant one is smooth",
				"vec_smooth_on⟨2 * M.dim + 1 + M.dim⟩(«joint chart domain»(e), λw:(num → real). &1)",
				By(vectors, vec_smooth.SmoothConst.At(d, U, a.TermAs[Real]("&1"))))
			complement := a.Have(
				"the complementary weight is smooth",
				"vec_smooth_on⟨2 * M.dim + 1 + M.dim⟩(«joint chart domain»(e), λw:(num → real). &1 - w(2 * M.dim))",
				By(open, scalar, constant, At(vec_smooth.SmoothSub, d, U, one, s)))
			f := a.TermAs[Fun[Fun[Nat, Real], Real]]("«first pair distance»(e)")
			g := a.TermAs[Fun[Fun[Nat, Real], Real]]("«second pair distance»(e)")
			left := a.Have(
				"the first weighted distance is smooth",
				"vec_smooth_on⟨2 * M.dim + 1 + M.dim⟩(«joint chart domain»(e), "+
					"    λw:(num → real). (&1 - w(2 * M.dim)) * «first pair distance»(e, w))",
				By(open, complement, first, At(vec_smooth.SmoothMul, d, U, oneMinusS, f)))
			right := a.Have(
				"the second weighted distance is smooth",
				"vec_smooth_on⟨2 * M.dim + 1 + M.dim⟩(«joint chart domain»(e), "+
					"    λw:(num → real). w(2 * M.dim) * «second pair distance»(e, w))",
				By(open, scalar, second, At(vec_smooth.SmoothMul, d, U, s, g)))
			a.Show(
				"the weighted sum is smooth on the open joint domain",
				By(
					open,
					left,
					right,
					At(vec_smooth.SmoothAdd, d, U,
						a.TermAs[Fun[Fun[Nat, Real], Real]](
							"λw:(num → real). (&1 - w(2 * M.dim)) * «first pair distance»(e, w)"),
						a.TermAs[Fun[Fun[Nat, Real], Real]](
							"λw:(num → real). w(2 * M.dim) * «second pair distance»(e, w)"))))
		})
		pairValue := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀e:prod(set(A), A → num → real). " +
				"∀v w:(num → real).",
			Hypotheses: []string{"vec⟨M.dim⟩(v)", "vec⟨M.dim⟩(w)"},
			Conclusion: "«chart pair distance»(e, «join vectors»(M.dim, M.dim, v, w)) = " +
				"chord_distance⟨M.dim⟩(ρ, c, inverse_on(fst(e), snd(e), v), inverse_on(fst(e), snd(e), w))",
		}, func(a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			v, w *Arrow[Nat, Real], given Fact,
		) {
			n := a.TermAs[Nat]("M.dim")
			blocks := a.Have(
				"the join reads back the two coordinate arguments",
				"«first block»(M.dim, «join vectors»(M.dim, M.dim, v, w)) = v ∧ "+
					"«second block»(M.dim, «join vectors»(M.dim, M.dim, v, w)) = w",
				By(given, At(joinBlocks, n, n, v, w)))
			a.Show(
				"the distance is taken between the corresponding chart points",
				By(blocks))
		})
		sliceValue := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀e:prod(set(A), A → num → real). " +
				"∀u v:(num → real).",
			Hypotheses: []string{
				"compatible_chart(M, e)",
				"u ∈ «chart parameters»(e)",
				"v ∈ image(snd(e), fst(e))",
			},
			Conclusion: "«join vectors»(2 * M.dim + 1, M.dim, u, v) ∈ «joint chart domain»(e) ∧ " +
				"«packed chart slice»(e, u, v) = «weighted chart slice»(e, u, v)",
		}, func(a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			u, v *Arrow[Nat, Real], given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"e is compatible",
				"u is a chart parameter vector",
				"v lies in the chart image")
			n := a.TermAs[Nat]("M.dim")
			m := a.TermAs[Nat]("2 * M.dim + 1")
			V := a.TermAs[Set[Fun[Nat, Real]]]("image(snd(e), fst(e))")
			open := a.Have(
				"the chart image is open",
				"image(snd(e), fst(e)) ∈ euclidean_topology(M.dim)",
				By(parts[0], smooth_manifold.CompatibleChartImage.At(M, e)))
			vectors := a.Have(
				"the parameter vector and the three chart vectors have their indicated dimensions",
				"vec⟨2 * M.dim + 1⟩(u) ∧ "+
					"vec⟨M.dim⟩(v) ∧ "+
					"vec⟨M.dim⟩(«first block»(M.dim, u)) ∧ "+
					"vec⟨M.dim⟩(«second block»(M.dim, u))",
				BySets(parts[1], parts[2], open, euclidean_topology.OpenSubsetSpace.At(n, V)))
			joined := a.Have(
				"the joint vector has the full dimension and last block v",
				"vec⟨2 * M.dim + 1 + M.dim⟩(«join vectors»(2 * M.dim + 1, M.dim, u, v)) ∧ "+
					"«coordinate block»(2 * M.dim + 1, M.dim, «join vectors»(2 * M.dim + 1, M.dim, u, v)) = v",
				By(vectors, At(joinBlocks, m, n, u, v)))
			bounds := a.Have(
				"the endpoint blocks are contained in u",
				"0 + M.dim ≤ 2 * M.dim + 1 ∧ M.dim + M.dim ≤ 2 * M.dim + 1",
				ByArith())
			firstBlock := a.Have(
				"the first endpoint block reads back from u",
				"«coordinate block»(0, M.dim, «join vectors»(2 * M.dim + 1, M.dim, u, v)) = "+
					"«first block»(M.dim, u)",
				Simp(Fwd(nat_arith.AddLeftZeroClause)),
				By(bounds, At(prefixBlock, m, n, a.TermAs[Nat]("0"), n, u, v), nat_arith.AddLeftZeroClause))
			secondBlock := a.Have(
				"the second endpoint block reads back from u",
				"«coordinate block»(M.dim, M.dim, «join vectors»(2 * M.dim + 1, M.dim, u, v)) = "+
					"«second block»(M.dim, u)",
				By(bounds, At(prefixBlock, m, n, n, n, u, v)))
			scalar := a.Have(
				"the scalar coordinate reads back from u",
				"«join vectors»(2 * M.dim + 1, M.dim, u, v, 2 * M.dim) = u(2 * M.dim)",
				ByArith())
			endpoints := a.Have(
				"both endpoint blocks of u lie in the chart image",
				"«first block»(M.dim, u) ∈ image(snd(e), fst(e)) ∧ "+
					"«second block»(M.dim, u) ∈ image(snd(e), fst(e))",
				BySets(parts[1]))
			inFirst := a.Have(
				"the first endpoint block of the join is in the chart image",
				"«coordinate block»(0, M.dim, «join vectors»(2 * M.dim + 1, M.dim, u, v)) ∈ image(snd(e), fst(e))",
				By(firstBlock, endpoints))
			inSecond := a.Have(
				"the second endpoint block of the join is in the chart image",
				"«coordinate block»(M.dim, M.dim, «join vectors»(2 * M.dim + 1, M.dim, u, v)) ∈ "+
					"image(snd(e), fst(e))",
				By(secondBlock, endpoints))
			inLast := a.Have(
				"the last block of the join is in the chart image",
				"«coordinate block»(2 * M.dim + 1, M.dim, «join vectors»(2 * M.dim + 1, M.dim, u, v)) ∈ "+
					"image(snd(e), fst(e))",
				By(joined, parts[2]))
			left := a.Have(
				"joining the first endpoint with v reads its distance to the minimization point",
				"«chart pair distance»(e, «join vectors»(M.dim, M.dim, «first block»(M.dim, u), v)) = "+
					"chord_distance⟨M.dim⟩(ρ, c, «first chart point»(e, u), inverse_on(fst(e), snd(e), v))",
				By(
					vectors,
					At(ctx.AtTypeVars(pairValue, TypeBinder.BindA[A]()), M, ρ, c, e,
						a.TermAs[Fun[Nat, Real]]("«first block»(M.dim, u)"), v)))
			right := a.Have(
				"joining the second endpoint with v reads its distance to the minimization point",
				"«chart pair distance»(e, «join vectors»(M.dim, M.dim, «second block»(M.dim, u), v)) = "+
					"chord_distance⟨M.dim⟩(ρ, c, «second chart point»(e, u), inverse_on(fst(e), snd(e), v))",
				By(
					vectors,
					At(ctx.AtTypeVars(pairValue, TypeBinder.BindA[A]()), M, ρ, c, e,
						a.TermAs[Fun[Nat, Real]]("«second block»(M.dim, u)"), v)))
			a.Show(
				"the joined vector belongs to the domain and gives the weighted distance",
				SplitConj(
					Case(
						"each block is in the chart image",
						BySets(joined, inFirst, inSecond, inLast)),
					Case(
						"the weights and the two distances read back from their blocks",
						ByArith(firstBlock, secondBlock, joined, scalar, left, right))))
		})
		fixedJoinSmooth := ctx.Lemma(Statement{
			Binders:    "∀m n:num. ∀U:set(num → real). ∀u:(num → real).",
			Hypotheses: []string{"U ⊆ {w:num → real | vec⟨n⟩(w)}", "vec⟨m⟩(u)"},
			Conclusion: "vec_smooth_map_on⟨n, m + n⟩(U, λw:(num → real). «join vectors»(m, n, u, w))",
		}, func(
			a *Argument,
			m, n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			u *Arrow[Nat, Real],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"U consists of n-vectors",
				"u is an m-vector")
			constant := a.Have(
				"the constant map to u is smooth",
				"vec_smooth_map_on⟨n, m⟩(U, λw:(num → real). u)",
				Simp(Fwd(vec_smooth.SmoothMapOnDef)),
				SplitConj(
					Case(
						"the value is an m-vector",
						By(parts[1])),
					Case(
						"each coordinate is constant",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Assume()
							b.Show(
								"the constant coordinate is smooth",
								By(parts[0], vec_smooth.SmoothConst.At(n, U, b.TermAs[Real]("u(i)"))))
						}))))
			identity := a.Have(
				"the identity on U is smooth",
				"vec_smooth_map_on⟨n, n⟩(U, λw:(num → real). w)",
				Simp(Fwd(vec_smooth.SmoothMapOnDef)),
				SplitConj(
					Case(
						"the input is an n-vector",
						BySets(parts[0])),
					Case(
						"each coordinate reading is smooth",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Assume()
							b.Show(
								"use the smooth coordinate reading",
								By(parts[0], vec_smooth.SmoothCoordinate.At(n, U, i)))
						}))))
			a.Show(
				"the map joins the constant map and the identity",
				By(
					constant,
					identity,
					At(vec_smooth.SmoothMapConcat, n, m, n, U,
						a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λw:(num → real). u"),
						a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λw:(num → real). w"))))
		})
		sliceSmooth := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀e:prod(set(A), A → num → real). " +
				"∀u:(num → real).",
			Hypotheses: []string{
				"chart_partition(M, ρ, c)",
				"compatible_chart(M, e)",
				"u ∈ «chart parameters»(e)",
			},
			Conclusion: "vec_smooth_on⟨M.dim⟩(image(snd(e), fst(e)), «weighted chart slice»(e, u)) ∧ " +
				"(∀v:(num → real). " +
				"    v ∈ image(snd(e), fst(e)) ⇒ «packed chart slice»(e, u, v) = «weighted chart slice»(e, u, v))",
		}, func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
			e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			u *Arrow[Nat, Real],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the weights are a chart partition",
				"the chart is compatible",
				"u is valid in the chart")
			n := a.TermAs[Nat]("M.dim")
			m := a.TermAs[Nat]("2 * M.dim + 1")
			d := a.TermAs[Nat]("2 * M.dim + 1 + M.dim")
			V := a.TermAs[Set[Fun[Nat, Real]]]("image(snd(e), fst(e))")
			U := a.TermAs[Set[Fun[Nat, Real]]]("«joint chart domain»(e)")
			openV := a.Have(
				"the chart image is open",
				"image(snd(e), fst(e)) ∈ euclidean_topology(M.dim)",
				By(parts[1], smooth_manifold.CompatibleChartImage.At(M, e)))
			vectors := a.Have(
				"the chart image consists of n-vectors",
				"image(snd(e), fst(e)) ⊆ {v:num → real | vec⟨M.dim⟩(v)}",
				By(openV, euclidean_topology.OpenSubsetSpace.At(n, V)))
			vectorU := a.Have(
				"u has the dimension of the parameters",
				"vec⟨2 * M.dim + 1⟩(u)",
				BySets(parts[2]))
			input := a.Have(
				"joining the fixed parameter vector with a variable vector is smooth",
				"vec_smooth_map_on⟨M.dim, 2 * M.dim + 1 + M.dim⟩(image(snd(e), fst(e)), "+
					"    λv:(num → real). «join vectors»(2 * M.dim + 1, M.dim, u, v))",
				By(vectorU, vectors, At(fixedJoinSmooth, m, n, V, u)))
			values := a.Have(
				"the joined vector is valid and gives the chart objective",
				Statement{
					Binders: "∀v:(num → real).", Hypotheses: []string{"v ∈ image(snd(e), fst(e))"},
					Conclusion: "«join vectors»(2 * M.dim + 1, M.dim, u, v) ∈ «joint chart domain»(e) ∧ " +
						"«packed chart slice»(e, u, v) = «weighted chart slice»(e, u, v)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Real]]("v")
					inV := b.Assume()
					b.Show(
						"read the objective in the last block",
						By(
							parts[1],
							parts[2],
							inV,
							At(ctx.AtTypeVars(sliceValue, TypeBinder.BindA[A]()), M, ρ, c, e, u, v)))
				}))
			rangeInput := a.Have(
				"the joined vectors lie in the joint chart domain",
				Statement{
					Binders: "∀v:(num → real).",
					Hypotheses: []string{
						"v ∈ image(snd(e), fst(e))",
					},
					Conclusion: "«join vectors»(2 * M.dim + 1, M.dim, u, v) ∈ «joint chart domain»(e)",
				},
				By(values))
			agree := a.Have(
				"the packed slice agrees pointwise with the chart objective",
				Statement{
					Binders: "∀v:(num → real).",
					Hypotheses: []string{
						"v ∈ image(snd(e), fst(e))",
					},
					Conclusion: "«packed chart slice»(e, u, v) = «weighted chart slice»(e, u, v)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Real]]("v")
					inV := b.Assume()
					b.Show(
						"use the value of the joined vector",
						By(inV, values.At(v)))
				}))
			joint := a.Have(
				"the joint objective is smooth on an open domain",
				"«joint chart domain»(e) ∈ euclidean_topology(2 * M.dim + 1 + M.dim) ∧ "+
					"vec_smooth_on⟨2 * M.dim + 1 + M.dim⟩(«joint chart domain»(e), «packed weighted distance»(e))",
				By(parts[0], parts[1], At(ctx.AtTypeVars(packedSmooth, TypeBinder.BindA[A]()), M, ρ, c, e)))
			packed := a.Have(
				"composing the joint objective with the slice gives a smooth function",
				"vec_smooth_on⟨M.dim⟩(image(snd(e), fst(e)), «packed chart slice»(e, u))",
				By(
					openV,
					joint,
					input,
					rangeInput,
					At(vec_smooth.SmoothCompose, n, d, V, U,
						a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]](
							"λv:(num → real). «join vectors»(2 * M.dim + 1, M.dim, u, v)"),
						a.TermAs[Fun[Fun[Nat, Real], Real]]("«packed weighted distance»(e)"))))
			a.Show(
				"the chart objective is smooth by agreement on the open image",
				By(
					openV,
					agree,
					packed,
					At(vec_smooth.SmoothCongruence, n, V,
						a.TermAs[Fun[Fun[Nat, Real], Real]]("«packed chart slice»(e, u)"),
						a.TermAs[Fun[Fun[Nat, Real], Real]]("«weighted chart slice»(e, u)"))))
		})
		stationarity := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀e:prod(set(A), A → num → real). " +
				"∀u:(num → real). " +
				"∀z:A.",
			Hypotheses: []string{
				"chart_partition(M, ρ, c)", "compatible_chart(M, e)", "u ∈ «chart parameters»(e)", "z ∈ fst(e)",
				"∀y:A. y ∈ ⋃M.topology ⇒ «weighted chart objective»(e, u, z) ≤ «weighted chart objective»(e, u, y)",
			},
			Conclusion: "∀i:num. i < M.dim ⇒ partial_derivative(«packed chart slice»(e, u), i, snd(e, z)) = &0",
		}, func(a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			u *Arrow[Nat, Real], z *Expr[A], given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the weights are a chart partition",
				"the chart is compatible",
				"u is valid in the chart",
				"z lies in the chart domain",
				"z minimizes the objective")
			n := a.TermAs[Nat]("M.dim")
			V := a.TermAs[Set[Fun[Nat, Real]]]("image(snd(e), fst(e))")
			open := a.Have(
				"the image of the compatible chart is open",
				"image(snd(e), fst(e)) ∈ euclidean_topology(M.dim)",
				By(parts[1], smooth_manifold.CompatibleChartImage.At(M, e)))
			coordinate := a.TermAs[Fun[Nat, Real]]("snd(e, z)")
			inImage := a.Have(
				"the coordinates of z lie in the chart image",
				"snd(e, z) ∈ image(snd(e), fst(e))",
				By(
					parts[3],
					set_image.FunInImage.At(
						a.TermAs[Fun2[A, Nat, Real]]("snd(e)"), a.TermAs[Set[A]]("fst(e)"), z)))
			slice := a.Have(
				"the chart slice is smooth and agrees with the packed slice",
				"vec_smooth_on⟨M.dim⟩(image(snd(e), fst(e)), «weighted chart slice»(e, u)) ∧ "+
					"(∀v:(num → real). "+
					"    v ∈ image(snd(e), fst(e)) ⇒ «packed chart slice»(e, u, v) = «weighted chart slice»(e, u, v))",
				By(
					parts[0],
					parts[1],
					parts[2],
					At(ctx.AtTypeVars(sliceSmooth, TypeBinder.BindA[A]()), M, ρ, c, e, u)))
			p := a.TermAs[A]("«first chart point»(e, u)")
			q := a.TermAs[A]("«second chart point»(e, u)")
			s := a.TermAs[Real]("u(2 * M.dim)")
			i := a.FixAs[Nat]("i")
			index := a.Assume()
			zero := a.Have(
				"the weighted objective has zero i-th partial at the minimum",
				"partial_derivative(«weighted chart slice»(e, u), i, snd(e, z)) = &0",
				By(
					parts[1],
					parts[3],
					parts[4],
					slice,
					index,
					At(ChordMinimumStationaryInChart, M, ρ, c, p, q, z, s, e, i)))
			a.Show(
				"the packed slice has the same partial as the chart objective",
				By(
					open,
					slice,
					inImage,
					index,
					zero,
					At(vec_smooth.PartialDerivativeOpenLocal, n, V,
						a.TermAs[Fun[Fun[Nat, Real], Real]]("«packed chart slice»(e, u)"),
						a.TermAs[Fun[Fun[Nat, Real], Real]]("«weighted chart slice»(e, u)"), i, coordinate)))
		})
		centre := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀e:prod(set(A), A → num → real). " +
				"∀x:A. " +
				"∀s:real.",
			Hypotheses: []string{"chart_partition(M, ρ, c)", "compatible_chart(M, e)", "x ∈ fst(e)"},
			Conclusion: "vec⟨2 * M.dim + 1⟩(«diagonal parameters»(e, x, s)) ∧ " +
				"vec⟨M.dim⟩(snd(e, x)) ∧ " +
				"«join vectors»(2 * M.dim + 1, M.dim, «diagonal parameters»(e, x, s), snd(e, x)) ∈ " +
				"«joint chart domain»(e) ∧ " +
				"(∀i:num. " +
				"    i < M.dim ⇒ " +
				"    partial_derivative(«packed chart slice»(e, «diagonal parameters»(e, x, s)), i, snd(e, x)) = " +
				"    &0) ∧ " +
				"(∀v:(num → real). " +
				"    vec⟨2 * M.dim + 1 + M.dim⟩(v) ∧ " +
				"    matrix_act⟨2 * M.dim + 1 + M.dim⟩( " +
				"        vec_jacobian_matrix⟨2 * M.dim + 1 + M.dim, 2 * M.dim + 1 + M.dim⟩( " +
				"            «gradient chart map»(2 * M.dim + 1, M.dim, «packed weighted distance»(e)), " +
				"            «join vectors»(2 * M.dim + 1, M.dim, «diagonal parameters»(e, x, s), snd(e, x))), " +
				"        v) = " +
				"    vec_zero ⇒ " +
				"    v = vec_zero)",
		}, func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
			e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			x *Expr[A],
			s *Expr[Real],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the weights are a chart partition",
				"e is a compatible chart",
				"x lies in the chart")
			n := a.TermAs[Nat]("M.dim")
			m := a.TermAs[Nat]("2 * M.dim + 1")
			V := a.TermAs[Set[Fun[Nat, Real]]]("image(snd(e), fst(e))")
			f := a.TermAs[Fun2[A, Nat, Real]]("snd(e)")
			domain := a.TermAs[Set[A]]("fst(e)")
			u := a.TermAs[Fun[Nat, Real]]("«diagonal parameters»(e, x, s)")
			b := a.TermAs[Fun[Nat, Real]]("snd(e, x)")
			open := a.Have(
				"the chart image is open",
				"image(snd(e), fst(e)) ∈ euclidean_topology(M.dim)",
				By(parts[1], smooth_manifold.CompatibleChartImage.At(M, e)))
			inImage := a.Have(
				"the coordinates of x lie in the chart image",
				"snd(e, x) ∈ image(snd(e), fst(e))",
				By(parts[2], set_image.FunInImage.At(f, domain, x)))
			vector := a.Have(
				"the coordinates of x form an n-vector",
				"vec⟨M.dim⟩(snd(e, x))",
				BySets(open, inImage, euclidean_topology.OpenSubsetSpace.At(n, V)))
			packing := a.Conjuncts(
				At(ChordParameterPacking, n),
				"packing gives the two coordinate blocks and the scalar",
				"repacking the coordinates recovers the parameter vector")
			blocks := a.Have(
				"the diagonal parameters encode x twice and the scalar s",
				"vec⟨2 * M.dim + 1⟩(«diagonal parameters»(e, x, s)) ∧ "+
					"«first block»(M.dim, «diagonal parameters»(e, x, s)) = snd(e, x) ∧ "+
					"«second block»(M.dim, «diagonal parameters»(e, x, s)) = snd(e, x) ∧ "+
					"«diagonal parameters»(e, x, s, 2 * M.dim) = s",
				By(vector, packing[0].At(b, b, s)))
			centreEnds := a.Have(
				"the endpoint blocks of the diagonal parameters lie in the chart image",
				"«first block»(M.dim, «diagonal parameters»(e, x, s)) ∈ image(snd(e), fst(e)) ∧ "+
					"«second block»(M.dim, «diagonal parameters»(e, x, s)) ∈ image(snd(e), fst(e))",
				By(blocks, inImage))
			params := a.Have(
				"the diagonal parameters are valid in the chart",
				"«diagonal parameters»(e, x, s) ∈ «chart parameters»(e)",
				BySets(blocks, centreEnds))
			joint := a.Have(
				"the full vector at the diagonal lies in the joint domain",
				"«join vectors»(2 * M.dim + 1, M.dim, «diagonal parameters»(e, x, s), snd(e, x)) ∈ "+
					"«joint chart domain»(e)",
				By(
					parts[1],
					params,
					inImage,
					At(ctx.AtTypeVars(sliceValue, TypeBinder.BindA[A]()), M, ρ, c, e, u, b)))
			inverse := a.Have(
				"the inverse chart recovers x",
				"inverse_on(fst(e), snd(e), snd(e, x)) = x",
				By(
					parts[1],
					parts[2],
					smooth_manifold.CompatibleChartInjective.At(M, e),
					functions.InverseOnLeft.At(domain, f, x)))
			diagonal := a.Have(
				"at the diagonal parameters the weighted objective is the distance from x",
				"∀y:A. "+
					"    «weighted chart objective»(e, «diagonal parameters»(e, x, s), y) = "+
					"    chord_distance⟨M.dim⟩(ρ, c, x, y)",
				ByArith(blocks, inverse))
			chartOpen := a.Have(
				"the chart domain is open in the manifold",
				"fst(e) ∈ M.topology",
				By(parts[1], smooth_manifold.CompatibleChartDomainOpen.At(M, e)))
			inCarrier := a.Have(
				"x belongs to the manifold",
				"x ∈ ⋃M.topology",
				BySets(chartOpen, parts[2]))
			distanceLaw := At(PartitionChordDistance, M, ρ, c)
			zero := a.Have(
				"the distance from x to itself is zero",
				"chord_distance⟨M.dim⟩(ρ, c, x, x) = &0",
				By(parts[0], inCarrier, distanceLaw))
			minimum := a.Have(
				"x minimizes this weighted objective",
				Statement{
					Binders: "∀y:A.", Hypotheses: []string{"y ∈ ⋃M.topology"},
					Conclusion: "«weighted chart objective»(e, «diagonal parameters»(e, x, s), x) ≤ " +
						"«weighted chart objective»(e, «diagonal parameters»(e, x, s), y)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					carrier := b.Assume()
					positive := b.Have(
						"the distance to y is nonnegative",
						"&0 ≤ chord_distance⟨M.dim⟩(ρ, c, x, y)",
						By(parts[0], inCarrier, carrier, distanceLaw))
					b.Show(
						"the distance from x to itself is minimal",
						ByArith(zero, positive, diagonal.At(x), diagonal.At(y)))
				}))
			stationary := a.Have(
				"all last-variable partials vanish at the diagonal",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < M.dim",
					},
					Conclusion: "partial_derivative(«packed chart slice»(e, «diagonal parameters»(e, x, s)), " +
						"    i, " +
						"    snd(e, x)) = " +
						"&0",
				},
				By(
					parts[0],
					parts[1],
					parts[2],
					params,
					minimum,
					At(ctx.AtTypeVars(stationarity, TypeBinder.BindA[A]()), M, ρ, c, e, u, x)))
			slice := a.Have(
				"the packed slice agrees with the weighted chart objective",
				Statement{
					Binders: "∀y:(num → real).",
					Hypotheses: []string{
						"y ∈ image(snd(e), fst(e))",
					},
					Conclusion: "«packed chart slice»(e, «diagonal parameters»(e, x, s), y) = " +
						"«weighted chart slice»(e, «diagonal parameters»(e, x, s), y)",
				},
				By(
					parts[0],
					parts[1],
					params,
					At(ctx.AtTypeVars(sliceSmooth, TypeBinder.BindA[A]()), M, ρ, c, e, u)))
			local := a.Have(
				"on the chart image the packed slice is the coordinate distance from x",
				Statement{
					Binders: "∀y:(num → real).", Hypotheses: []string{"y ∈ image(snd(e), fst(e))"},
					Conclusion: "«packed chart slice»(e, «diagonal parameters»(e, x, s), y) = " +
						"«diagonal slice»(e, x, y)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Real]]("y")
					inV := b.Assume()
					b.Show(
						"evaluate the diagonal objective at the inverse chart of y",
						By(inV, slice.At(y), diagonal.At(b.TermAs[A]("inverse_on(fst(e), snd(e), y)"))))
				}))
			diagonalFunction := a.TermAs[Fun[Fun[Nat, Real], Real]]("«diagonal slice»(e, x)")
			packedFunction := a.TermAs[Fun[Fun[Nat, Real], Real]](
				"«packed chart slice»(e, «diagonal parameters»(e, x, s))")
			hessian := a.Have(
				"the packed last-block Hessian is the Hessian of the chart distance",
				Statement{
					Binders: "∀i j:num.", Hypotheses: []string{"i < M.dim", "j < M.dim"},
					Conclusion: "partial_derivative( " +
						"    partial_derivative(«packed chart slice»(e, «diagonal parameters»(e, x, s)), i), " +
						"    j, " +
						"    snd(e, x)) = " +
						"«diagonal Hessian»(e, x, i, j)",
				},
				Derive(func(c *Argument) {
					i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
					indices := c.Conjuncts(
						c.Assume(),
						"i is a coordinate",
						"j is a coordinate")
					partials := c.Have(
						"the first partials agree throughout the open chart image",
						Statement{
							Binders: "∀y:(num → real).", Hypotheses: []string{"y ∈ image(snd(e), fst(e))"},
							Conclusion: "partial_derivative(«packed chart slice»(e, «diagonal parameters»(e, x, s)), i, y) = " +
								"partial_derivative(«diagonal slice»(e, x), i, y)",
						},
						Derive(func(d *Argument) {
							y := d.FixAs[Fun[Nat, Real]]("y")
							inV := d.Assume()
							d.Show(
								"equal functions on this open set have equal partials",
								By(
									open,
									local,
									inV,
									indices[0],
									At(vec_smooth.PartialDerivativeOpenLocal, n, V,
										packedFunction, diagonalFunction, i, y)))
						}))
					c.Show(
						"differentiate the agreeing first partials at the centre",
						By(
							open,
							partials,
							indices[1],
							inImage,
							At(vec_smooth.PartialDerivativeOpenLocal, n, V,
								c.TermAs[Fun[Fun[Nat, Real], Real]](
									"partial_derivative(«packed chart slice»(e, «diagonal parameters»(e, x, s)), i)"),
								c.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(«diagonal slice»(e, x), i)"), j, b)))
				}))
			H := a.TermAs[Fun2[Nat, Nat, Real]]("«diagonal Hessian»(e, x)")
			positive := a.Have(
				"the diagonal chart Hessian is positive definite",
				Statement{
					Binders: "∀v:(num → real).", Hypotheses: []string{"vec⟨M.dim⟩(v)", "v ≠ vec_zero"},
					Conclusion: "&0 < ⟪v, matrix_act⟨M.dim⟩(«diagonal Hessian»(e, x), v)⟫_(M.dim)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("v")
					nonzero := b.Assume()
					b.Do(nonzero.Simp(Fwd(vec_space.VecZeroDef)))
					b.Show(
						"apply the positivity of the diagonal distance Hessian",
						By(parts[0], parts[1], parts[2], nonzero, distanceLaw))
				}))
			F := a.TermAs[Fun[Fun[Nat, Real], Real]]("«packed weighted distance»(e)")
			a.Show(
				"at the central parameters the gradient map has a stationary centre and a trivial kernel",
				SplitConj(
					Case(
						"the stationary centre is valid in the joint domain",
						By(blocks, vector, joint, stationary)),
					Case(
						"the triangular Jacobian has positive-definite last block",
						Derive(func(c *Argument) {
							v := c.FixAs[Fun[Nat, Real]]("v")
							kernel := c.Assume()
							c.Show(
								"a vector in the kernel must vanish",
								By(hessian, positive, kernel, At(PackedGradientJacobianKernel, m, n, u, b, v, F, H)))
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			x *Expr[A], s *Expr[Real], given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the weights form a chart partition",
				"e is a compatible chart",
				"x lies in the chart")
			n := a.TermAs[Nat]("M.dim")
			m := a.TermAs[Nat]("2 * M.dim + 1")
			d := a.TermAs[Nat]("2 * M.dim + 1 + M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			S := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2 * M.dim + 1)")
			U := a.TermAs[Set[Fun[Nat, Real]]]("«joint chart domain»(e)")
			domain := a.TermAs[Set[A]]("fst(e)")
			f := a.TermAs[Fun2[A, Nat, Real]]("snd(e)")
			u0 := a.TermAs[Fun[Nat, Real]]("«diagonal parameters»(e, x, s)")
			v0 := a.TermAs[Fun[Nat, Real]]("snd(e, x)")
			w0 := a.TermAs[Fun[Nat, Real]](
				"«join vectors»(2 * M.dim + 1, M.dim, «diagonal parameters»(e, x, s), snd(e, x))")
			F := a.TermAs[Fun[Fun[Nat, Real], Real]]("«packed weighted distance»(e)")
			G := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]](
				"«gradient chart map»(2 * M.dim + 1, M.dim, «packed weighted distance»(e))")
			_, jacDef := a.LetAs[Fun2[Nat, Nat, Real]]("J",
				"vec_jacobian_matrix⟨2 * M.dim + 1 + M.dim, 2 * M.dim + 1 + M.dim⟩( "+
					"    «gradient chart map»(2 * M.dim + 1, M.dim, «packed weighted distance»(e)), "+
					"    «join vectors»(2 * M.dim + 1, M.dim, «diagonal parameters»(e, x, s), snd(e, x)))")
			data := a.Have(
				"the diagonal is stationary and the Jacobian has trivial kernel",
				"vec⟨2 * M.dim + 1⟩(«diagonal parameters»(e, x, s)) ∧ "+
					"vec⟨M.dim⟩(snd(e, x)) ∧ "+
					"«join vectors»(2 * M.dim + 1, M.dim, «diagonal parameters»(e, x, s), snd(e, x)) ∈ "+
					"«joint chart domain»(e) ∧ "+
					"(∀i:num. "+
					"    i < M.dim ⇒ "+
					"    partial_derivative(«packed chart slice»(e, «diagonal parameters»(e, x, s)), i, snd(e, x)) = "+
					"    &0) ∧ "+
					"(∀v:(num → real). "+
					"    vec⟨2 * M.dim + 1 + M.dim⟩(v) ∧ matrix_act⟨2 * M.dim + 1 + M.dim⟩(J, v) = vec_zero ⇒ "+
					"    v = vec_zero)",
				jacDef.Rw(),
				By(given, At(ctx.AtTypeVars(centre, TypeBinder.BindA[A]()), M, ρ, c, e, x, s)))
			central := a.Conjuncts(
				data,
				"the central parameters are a vector",
				"the coordinates of x form a vector",
				"the joined centre belongs to the domain",
				"the centre is stationary",
				"the Jacobian has trivial kernel")
			sized := a.Have(
				"the Jacobian is a square matrix",
				"matrix⟨2 * M.dim + 1 + M.dim, 2 * M.dim + 1 + M.dim⟩(J)",
				jacDef.Rw(),
				By(At(vec_smooth.JacobianIsMatrix, d, d, G, w0)))
			kernel := a.Simplified(central[4], Fwd(vec_space.VecZeroDef))
			determinant := a.Have(
				"the real square Jacobian has nonzero determinant",
				"determinant(real_ring, 2 * M.dim + 1 + M.dim, J) ≠ &0",
				By(
					sized,
					kernel,
					At(determinant.MatrixKernelDeterminantNonzero, d, a.TermAs[Fun2[Nat, Nat, Real]]("J"))))
			nonsingular := a.Have(
				"the gradient map has nonzero Jacobian determinant at the centre",
				"vec_jacobian_determinant⟨2 * M.dim + 1 + M.dim⟩( "+
					"    «gradient chart map»(2 * M.dim + 1, M.dim, «packed weighted distance»(e)), "+
					"    «join vectors»(2 * M.dim + 1, M.dim, «diagonal parameters»(e, x, s), snd(e, x))) ≠ "+
					"&0",
				Simp(Fwd(vec_smooth.JacobianDeterminantDef)),
				By(Normalized, jacDef, determinant))
			smooth := a.Have(
				"the packed objective is smooth on the open joint chart domain",
				"«joint chart domain»(e) ∈ euclidean_topology(2 * M.dim + 1 + M.dim) ∧ "+
					"vec_smooth_on⟨2 * M.dim + 1 + M.dim⟩(«joint chart domain»(e), «packed weighted distance»(e))",
				By(parts[0], parts[1], At(ctx.AtTypeVars(packedSmooth, TypeBinder.BindA[A]()), M, ρ, c, e)))
			_, _, _, branch := a.Obtain3(
				"take a smooth stationary branch on a product neighborhood of the centre",
				"∃P Q:set(num → real). ∃h:((num → real) → num → real). "+
					"    P ∈ euclidean_topology(2 * M.dim + 1) ∧ "+
					"    Q ∈ euclidean_topology(M.dim) ∧ "+
					"    «diagonal parameters»(e, x, s) ∈ P ∧ "+
					"    snd(e, x) ∈ Q ∧ "+
					"    vec_smooth_map_on⟨2 * M.dim + 1, M.dim⟩(P, h) ∧ "+
					"    (∀u v:(num → real). "+
					"        u ∈ P ∧ v ∈ Q ⇒ "+
					"        «join vectors»(2 * M.dim + 1, M.dim, u, v) ∈ «joint chart domain»(e) ∧ "+
					"        ((∀i:num. i < M.dim ⇒ partial_derivative(«packed chart slice»(e, u), i, v) = &0) ⇒ "+
					"            h(u) = v))",
				By(smooth, data, nonsingular, At(SmoothStationaryBranch, m, n, U, u0, v0, F)),
				Named("P", "Q", "h"))
			P := a.TermAs[Set[Fun[Nat, Real]]]("P")
			Q := a.TermAs[Set[Fun[Nat, Real]]]("Q")
			h := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("h")
			local := a.Conjuncts(
				branch,
				"P is open",
				"Q is open",
				"P contains the central parameters",
				"Q contains the coordinates of x",
				"the branch is smooth on P",
				"stationary points in the rectangle agree with the branch")
			chart := a.Have(
				"e is a chart",
				"manifold_chart⟨M.dim⟩(M.topology, e)",
				By(parts[1], smooth_manifold.CompatibleChartIsChart.At(M, e)))
			room := a.TermAs[Set[A]]("«chart preimage»(e, Q)")
			roomOpen := a.Have(
				"the chart preimage of Q is open in the manifold",
				"«chart preimage»(e, Q) ∈ M.topology",
				By(chart, local[1], At(smooth_manifold.ChartPreimageOpen, n, T, e, Q)))
			xInRoom := a.Have(
				"x lies in this open preimage",
				"x ∈ «chart preimage»(e, Q)",
				BySets(parts[2], local[3]))
			B, localized := a.ObtainAs[Set[A]](
				"shrink the endpoint neighborhood so that all contenders stay in this preimage",
				"∃B:set(A). "+
					"    B ∈ M.topology ∧ "+
					"    x ∈ B ∧ "+
					"    B ⊆ «chart preimage»(e, Q) ∧ "+
					"    (∀p q:A. ∀t:real. "+
					"        p ∈ B ∧ q ∈ B ∧ -(&1 / &2) < t ∧ t < &3 / &2 ⇒ "+
					"        chord_minimizer(M, ρ, c, p, q, t) ∈ «chart preimage»(e, Q) ∧ "+
					"        (∀z:A. "+
					"            z ∈ ⋃M.topology ⇒ "+
					"            «weighted distance»(M, ρ, c, p, q, t, chord_minimizer(M, ρ, c, p, q, t)) ≤ "+
					"            «weighted distance»(M, ρ, c, p, q, t, z)) ∧ "+
					"        (∀z:A. "+
					"            z ∈ ⋃M.topology ∧ "+
					"            «weighted distance»(M, ρ, c, p, q, t, z) ≤ "+
					"            «weighted distance»(M, ρ, c, p, q, t, q) ⇒ "+
					"            z ∈ «chart preimage»(e, Q)))",
				Named("B"),
				By(parts[0], roomOpen, xInRoom, At(ChordMinimizerLocalized, M, ρ, c, x, room)))
			confines := a.Conjuncts(
				localized,
				"B is open",
				"B contains x",
				"B lies in the preimage of Q",
				"the weighted minimum is attained and confined")
			BChart := a.Have(
				"B lies in the chart domain",
				"B ⊆ fst(e)",
				BySets(confines[2]))
			I := a.TermAs[Set[Fun[Nat, Real]]]("image(snd(e), B)")
			imageOpen := a.Have(
				"the coordinate image of B is open",
				"image(snd(e), B) ∈ euclidean_topology(M.dim)",
				By(chart, confines[0], BChart, At(smooth_manifold.ChartOpenImage, n, T, e, B)))
			imageCentre := a.Have(
				"the coordinates of x belong to the image of B",
				"snd(e, x) ∈ image(snd(e), B)",
				By(confines[1], set_image.FunInImage.At(f, B, x)))
			inject := a.Have(
				"the chart map is injective",
				"injective_on(fst(e), snd(e))",
				By(parts[1], smooth_manifold.CompatibleChartInjective.At(M, e)))
			imageContained := a.Have(
				"the image of B lies inside the chart image",
				"image(snd(e), B) ⊆ image(snd(e), fst(e))",
				BySets(BChart))
			inB := a.Have(
				"the inverse chart of a coordinate in the image of B lies in B",
				"∀v:(num → real). v ∈ image(snd(e), B) ⇒ inverse_on(fst(e), snd(e), v) ∈ B",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("v")
					inImage := b.Assume()
					z, preimage := b.ObtainAs[A](
						"choose the point in B whose coordinates are v",
						"∃z:A. z ∈ B ∧ snd(e, z) = v",
						Named("z"),
						BySets(inImage))
					inChart := b.Have(
						"that point lies in the chart domain",
						"z ∈ fst(e)",
						BySets(preimage, BChart))
					b.Show(
						"the chart inverse recovers this point",
						By(Normalized, inject, preimage, inChart, functions.InverseOnLeft.At(domain, f, z)))
				}))
			B0 := a.TermAs[Set[Fun[Nat, Real]]]("«block preimage»(2 * M.dim + 1, 0, M.dim, image(snd(e), B))")
			B1 := a.TermAs[Set[Fun[Nat, Real]]](
				"«block preimage»(2 * M.dim + 1, M.dim, M.dim, image(snd(e), B))")
			PB0 := a.TermAs[Set[Fun[Nat, Real]]](
				"P ∩ «block preimage»(2 * M.dim + 1, 0, M.dim, image(snd(e), B))")
			space := euclidean_topology.EuclideanTopology.At(m)
			inter := topological_space.InterOpen.Inst[Fun[Nat, Real]]()
			b0 := a.Have(
				"the first endpoint condition defines an open set",
				"«block preimage»(2 * M.dim + 1, 0, M.dim, image(snd(e), B)) ∈ euclidean_topology(2 * M.dim + 1)",
				By(imageOpen, At(blockOpen, m, a.TermAs[Nat]("0"), n, I)))
			b1 := a.Have(
				"the second endpoint condition defines an open set",
				"«block preimage»(2 * M.dim + 1, M.dim, M.dim, image(snd(e), B)) ∈ "+
					"euclidean_topology(2 * M.dim + 1)",
				By(imageOpen, At(blockOpen, m, n, n, I)))
			pb0 := a.Have(
				"the first endpoint condition meets P in an open set",
				"P ∩ «block preimage»(2 * M.dim + 1, 0, M.dim, image(snd(e), B)) ∈ "+
					"euclidean_topology(2 * M.dim + 1)",
				By(space, local[0], b0, At(inter, S, P, B0)))
			O, ODef := a.LetAs[Set[Fun[Nat, Real]]](
				"O", "«parameter neighborhood»(2 * M.dim + 1, M.dim, P, image(snd(e), B))")
			openO := a.Have(
				"the parameter neighborhood O is open",
				"O ∈ euclidean_topology(2 * M.dim + 1)",
				ODef.Rw(),
				By(space, pb0, b1, At(inter, S, PB0, B1)))
			blocks := a.Have(
				"the diagonal parameter vector has the coordinates of x in both blocks",
				"vec⟨2 * M.dim + 1⟩(«diagonal parameters»(e, x, s)) ∧ "+
					"«first block»(M.dim, «diagonal parameters»(e, x, s)) = snd(e, x) ∧ "+
					"«second block»(M.dim, «diagonal parameters»(e, x, s)) = snd(e, x)",
				By(
					central[1],
					a.Conjuncts(
						At(ChordParameterPacking, n),
						"packing reads each coordinate",
						"repacking recovers the vector")[0].At(v0, v0, s)))
			centreIn := a.Have(
				"the two diagonal endpoints lie in the required block preimages",
				"«coordinate block»(0, M.dim, «diagonal parameters»(e, x, s)) ∈ image(snd(e), B) ∧ "+
					"«coordinate block»(M.dim, M.dim, «diagonal parameters»(e, x, s)) ∈ image(snd(e), B)",
				Simp(Fwd(nat_arith.AddLeftZeroClause)),
				By(blocks, imageCentre))
			inO := a.Have(
				"O contains the centre",
				"«diagonal parameters»(e, x, s) ∈ O",
				ODef.Rw(),
				BySets(central[0], local[2], centreIn))
			valid := a.Have(
				"an input in O has parameters in P and endpoint coordinates in the image of B",
				Statement{
					Binders: "∀u:(num → real).", Hypotheses: []string{"u ∈ O"},
					Conclusion: "u ∈ P ∧ " +
						"vec⟨2 * M.dim + 1⟩(u) ∧ " +
						"«first block»(M.dim, u) ∈ image(snd(e), B) ∧ " +
						"«second block»(M.dim, u) ∈ image(snd(e), B)",
				},
				ODef.Rw(),
				Simp(Fwd(nat_arith.AddLeftZeroClause)),
				BySets())
			pointwise := a.Have(
				"within O and the parameter interval the minimum is strict and follows the branch",
				Statement{
					Binders:    "∀u:(num → real).",
					Hypotheses: []string{"u ∈ O", "-(&1 / &2) < u(2 * M.dim)", "u(2 * M.dim) < &3 / &2"},
					Conclusion: "«strictly minimizing coordinates»(M, ρ, c, e, u) ∧ " +
						"h(u) = snd(e, «decoded chord minimizer»(M, ρ, c, e, u))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Real]]("u")
					within := b.Conjuncts(
						b.Assume(),
						"u lies in O",
						"the scalar is above the lower end",
						"the scalar is below the upper end")
					p := b.TermAs[A]("«first chart point»(e, u)")
					q := b.TermAs[A]("«second chart point»(e, u)")
					t := b.TermAs[Real]("u(2 * M.dim)")
					z0 := b.TermAs[A]("«decoded chord minimizer»(M, ρ, c, e, u)")
					b0 := b.TermAs[Fun[Nat, Real]]("snd(e, «decoded chord minimizer»(M, ρ, c, e, u))")
					data := b.Have(
						"the parameter vector and its endpoint blocks belong to the required sets",
						"u ∈ P ∧ "+
							"vec⟨2 * M.dim + 1⟩(u) ∧ "+
							"«first block»(M.dim, u) ∈ image(snd(e), B) ∧ "+
							"«second block»(M.dim, u) ∈ image(snd(e), B)",
						By(within[0], valid.At(u)))
					params := b.Have(
						"u is a valid chart parameter vector",
						"u ∈ «chart parameters»(e)",
						BySets(data, imageContained))
					endpoints := b.Have(
						"both inverse chart endpoints lie in B",
						"«first chart point»(e, u) ∈ B ∧ «second chart point»(e, u) ∈ B",
						By(
							data,
							inB.At(b.TermAs[Fun[Nat, Real]]("«first block»(M.dim, u)")),
							inB.At(b.TermAs[Fun[Nat, Real]]("«second block»(M.dim, u)"))))
					qInCarrier := b.Have(
						"the second endpoint belongs to the manifold",
						"«second chart point»(e, u) ∈ ⋃M.topology",
						BySets(endpoints, confines[0]))
					minimum := b.Have(
						"the chosen minimum is attained and all contenders are confined",
						"«decoded chord minimizer»(M, ρ, c, e, u) ∈ «chart preimage»(e, Q) ∧ "+
							"«minimizes weighted objective»(e, u, «decoded chord minimizer»(M, ρ, c, e, u)) ∧ "+
							"(∀z:A. "+
							"    z ∈ ⋃M.topology ∧ "+
							"    «weighted chart objective»(e, u, z) ≤ "+
							"    «weighted chart objective»(e, u, «second chart point»(e, u)) ⇒ "+
							"    z ∈ «chart preimage»(e, Q))",
						By(endpoints, within[1], within[2], confines[3].At(p, q, t)))
					attained := b.Conjuncts(
						minimum,
						"the minimum lies in the chart preimage of Q",
						"the chosen point minimizes the objective on the manifold",
						"points no worse than q lie in the preimage of Q")
					chartMin := b.Have(
						"the minimum lies in the chart with coordinates in Q",
						"«decoded chord minimizer»(M, ρ, c, e, u) ∈ fst(e) ∧ "+
							"snd(e, «decoded chord minimizer»(M, ρ, c, e, u)) ∈ Q",
						BySets(attained[0]))
					stationary := b.Have(
						"the chosen minimum is stationary in the packed slice",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < M.dim",
							},
							Conclusion: "partial_derivative(«packed chart slice»(e, u), " +
								"    i, " +
								"    snd(e, «decoded chord minimizer»(M, ρ, c, e, u))) = " +
								"&0",
						},
						By(
							parts[0],
							parts[1],
							params,
							chartMin,
							attained[1],
							At(ctx.AtTypeVars(stationarity, TypeBinder.BindA[A]()), M, ρ, c, e, u, z0)))
					branchValue := b.Have(
						"the coordinates of the minimum equal the branch value",
						"h(u) = snd(e, «decoded chord minimizer»(M, ρ, c, e, u))",
						By(data, chartMin, stationary, local[5].At(u, b0)))
					unique := b.Have(
						"a point no worse than the chosen minimum is that minimum",
						Statement{
							Binders: "∀z:A.",
							Hypotheses: []string{"z ∈ ⋃M.topology", "«weighted chart objective»(e, u, z) ≤ " +
								"«weighted chart objective»(e, u, «decoded chord minimizer»(M, ρ, c, e, u))"},
							Conclusion: "z = «decoded chord minimizer»(M, ρ, c, e, u)",
						},
						Derive(func(cg *Argument) {
							z := cg.FixAs[A]("z")
							noWorse := cg.Conjuncts(
								cg.Assume(),
								"z is on the manifold",
								"z is no worse than the chosen minimum")
							bound := cg.Have(
								"z is no worse than the second endpoint",
								"«weighted chart objective»(e, u, z) ≤ "+
									"«weighted chart objective»(e, u, «second chart point»(e, u))",
								ByArith(noWorse[1], qInCarrier, attained[1].At(q)))
							inRoom := cg.Have(
								"the contender is confined to the same chart preimage",
								"z ∈ «chart preimage»(e, Q)",
								By(noWorse[0], bound, attained[2].At(z)))
							zChart := cg.Have(
								"z belongs to the chart and its coordinates lie in Q",
								"z ∈ fst(e) ∧ snd(e, z) ∈ Q",
								BySets(inRoom))
							minimizes := cg.Have(
								"z also minimizes the weighted objective",
								"«minimizes weighted objective»(e, u, z)",
								Derive(func(dg *Argument) {
									y := dg.FixAs[A]("y")
									carrier := dg.Assume()
									dg.Show(
										"compare to y through the chosen minimum",
										ByArith(carrier, noWorse[1], attained[1].At(y)))
								}))
							zero := cg.Have(
								"all last-variable partials vanish at this contender",
								"∀i:num. i < M.dim ⇒ partial_derivative(«packed chart slice»(e, u), i, snd(e, z)) = &0",
								By(
									parts[0],
									parts[1],
									params,
									zChart,
									minimizes,
									At(ctx.AtTypeVars(stationarity, TypeBinder.BindA[A]()), M, ρ, c, e, u, z)))
							zValue := cg.Have(
								"the contender has the same branch value",
								"h(u) = snd(e, z)",
								By(data, zChart, zero, local[5].At(u, cg.TermAs[Fun[Nat, Real]]("snd(e, z)"))))
							equal := cg.Have(
								"the two competitors have equal chart coordinates",
								"snd(e, z) = snd(e, «decoded chord minimizer»(M, ρ, c, e, u))",
								By(zValue, branchValue))
							cg.Show(
								"injectivity of the chart makes the two competitors equal",
								By(zChart, chartMin, equal, inject, functions.InjectiveOnDef))
						}))
					b.Show(
						"the unique minimum is strict and represented by h",
						SplitConj(
							Case(
								"every distinct point has larger weighted objective",
								SplitConj(
									Case(
										"the chosen minimum lies in the chart",
										By(chartMin)),
									Case(
										"a distinct point cannot be no worse",
										Derive(func(cg *Argument) {
											z := cg.FixAs[A]("z")
											distinct := cg.Assume()
											cg.Show(
												"uniqueness forces strict comparison",
												ByArith(distinct, unique.At(z)))
										})))),
							Case(
								"the chosen coordinates equal h",
								By(branchValue))))
				}))
			index := a.TermAs[Nat]("2 * M.dim")
			lo := a.TermAs[Real]("-(&1 / &2)")
			hi := a.TermAs[Real]("&3 / &2")
			line := a.TermAs[Set[Set[Real]]]("real_topology")
			interval := a.TermAs[Set[Real]]("⟬-(&1 / &2), &3 / &2⟭")
			timeReading := a.TermAs[Fun[Fun[Nat, Real], Real]]("λw:(num → real). w(2 * M.dim)")
			time := a.TermAs[Set[Fun[Nat, Real]]]("«parameter interval domain»(2 * M.dim + 1, 2 * M.dim)")
			timeOpen := a.Have(
				"the parameter interval is open in the line",
				"⟬-(&1 / &2), &3 / &2⟭ ∈ real_topology",
				By(real_topology.OpenIntervalOpen.At(lo, hi)))
			timeContinuous := a.Have(
				"the scalar parameter is a continuous coordinate",
				"continuous_map(euclidean_topology(2 * M.dim + 1), real_topology, λw:(num → real). w(2 * M.dim))",
				By(euclidean_topology.CoordinateContinuous.At(m, index)))
			timePreimage := a.Have(
				"the inverse image of the parameter interval is open",
				"preimage_on(⋃euclidean_topology(2 * M.dim + 1), "+
					"    λw:(num → real). w(2 * M.dim), "+
					"    ⟬-(&1 / &2), &3 / &2⟭) ∈ "+
					"euclidean_topology(2 * M.dim + 1)",
				By(
					timeOpen,
					timeContinuous,
					At(continuous.PreimageOpen.Inst(
						TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[Real]()), S, line, timeReading, interval)))
			timeSet := a.Have(
				"the interval domain is this inverse image",
				"«parameter interval domain»(2 * M.dim + 1, 2 * M.dim) = "+
					"preimage_on(⋃euclidean_topology(2 * M.dim + 1), "+
					"    λw:(num → real). w(2 * M.dim), "+
					"    ⟬-(&1 / &2), &3 / &2⟭)",
				BySets(euclidean_topology.EuclideanSpace.At(m)))
			timeDomainOpen := a.Have(
				"the interval domain is open",
				"«parameter interval domain»(2 * M.dim + 1, 2 * M.dim) ∈ euclidean_topology(2 * M.dim + 1)",
				timeSet.Rw(),
				By(timePreimage))
			OT := a.TermAs[Set[Fun[Nat, Real]]]("O ∩ «parameter interval domain»(2 * M.dim + 1, 2 * M.dim)")
			OTOpen := a.Have(
				"O restricted to the parameter interval is open",
				"O ∩ «parameter interval domain»(2 * M.dim + 1, 2 * M.dim) ∈ euclidean_topology(2 * M.dim + 1)",
				By(space, openO, timeDomainOpen, At(inter, S, O, time)))
			subset := a.Have(
				"the restricted domain lies inside P",
				"O ∩ «parameter interval domain»(2 * M.dim + 1, 2 * M.dim) ⊆ P",
				ODef.Rw(),
				BySets())
			restricted := a.Have(
				"the branch remains smooth on the restricted domain",
				"vec_smooth_map_on⟨2 * M.dim + 1, M.dim⟩( "+
					"    O ∩ «parameter interval domain»(2 * M.dim + 1, 2 * M.dim), h)",
				By(subset, local[4], At(vec_smooth.VecSmoothMapSubset, m, n, P, OT, h)))
			agrees := a.Have(
				"on the restricted domain the chosen minimum has the branch coordinates",
				Statement{
					Binders:    "∀u:(num → real).",
					Hypotheses: []string{"u ∈ O ∩ «parameter interval domain»(2 * M.dim + 1, 2 * M.dim)"},
					Conclusion: "h(u) = snd(e, «decoded chord minimizer»(M, ρ, c, e, u))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Real]]("u")
					inOT := b.Assume()
					indices := b.Have(
						"u lies in O with scalar in the open interval",
						"u ∈ O ∧ -(&1 / &2) < u(2 * M.dim) ∧ u(2 * M.dim) < &3 / &2",
						BySets(inOT))
					b.Show(
						"evaluate the stationary branch at u",
						By(indices, pointwise.At(u)))
				}))
			smoothMinimum := a.Have(
				"the chart representation of the chosen minimum is smooth on the restricted domain",
				"vec_smooth_map_on⟨2 * M.dim + 1, M.dim⟩( "+
					"    O ∩ «parameter interval domain»(2 * M.dim + 1, 2 * M.dim), "+
					"    λw:(num → real). snd(e, «decoded chord minimizer»(M, ρ, c, e, w)))",
				By(
					OTOpen,
					restricted,
					agrees,
					At(vec_smooth.VecSmoothMapCongruence, m, n, OT, h,
						a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]](
							"λw:(num → real). snd(e, «decoded chord minimizer»(M, ρ, c, e, w))"))))
			a.Show(
				"O is a minimizer patch containing the diagonal parameter vector",
				Witness(O),
				By(inO, openO, smoothMinimum, pointwise))
		})
	}),
})}
