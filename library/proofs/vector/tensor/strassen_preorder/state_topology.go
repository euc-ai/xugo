// state_topology.go — the states form a closed set of the product of real
// lines: each condition on a state is cut out by coordinate conditions, an
// inequality or an equation between coordinates or a coordinate and a
// constant, and those sets are closed.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// StatesClosed — the functions vanishing at zero and off M, nonnegative on
// M, additive over the sums of S and monotone for r on S form a closed set
// of the product of real lines: each condition is closed, being an
// intersection of sets cut out by coordinate conditions, and so is their
// intersection.
var StatesClosed = statesClosedThm{family.Add(registry.ProofEntry{
	Name: "StatesClosed",
	Key:  "prop_e6e4df023affc0a0",
	Build: family.Sections(Statement{
		Binders:    "∀g:(A → real). ∀M S:set(A). ∀a:(A → A → A). ∀z:A. ∀r:(A → A → bool).",
		Conclusion: "closed_in(«productSpace»(g), «statesOn»(S, r))",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
			{Name: "statesOn", Text: "λS:set(A). λR:(A → A → bool). " +
				"    {f:(A → real) | f(z) = &0} ∩ " +
				"    {f:(A → real) | ∀x:A. x ∈ (𝕌 ∖ M) ⇒ f(x) = &0} ∩ " +
				"    {f:(A → real) | ∀x:A. x ∈ M ⇒ &0 ≤ f(x)} ∩ " +
				"    {f:(A → real) | " +
				"        ∀p:prod(A, A). " +
				"            p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ a(fst(p), snd(p)) ∈ S} ⇒ " +
				"            f(a(fst(p), snd(p))) = f(fst(p)) + f(snd(p))} ∩ " +
				"    {f:(A → real) | " +
				"        ∀p:prod(A, A). " +
				"            p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ R(fst(p), snd(p))} ⇒ " +
				"            f(fst(p)) ≤ f(snd(p))}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		comparisons := closedComparisonSets(ctx)
		coordinate := closedCoordinateConditions(ctx, comparisons)
		return ctx.Theorem(headline, func(
			arg *Argument,
			g *Arrow[A, Real],
			M, S *Expr[Set[A]],
			a *Arrow2[A, A, A],
			z *Expr[A],
			r *Arrow2[A, A, Bool],
		) {
			zero := arg.TermAs[Real]("&0")
			topology := arg.Have(
				"the product of real lines is a topology",
				"is_topology(«productSpace»(g))",
				By(product_topology.IndexedProductTopology.At(
					arg.TermAs[Set[A]]("𝕌"),
					g,
					arg.TermAs[Fun2[A, Set[Real], Bool]]("λa:A. real_topology"))))
			whole := arg.Have(
				"every function is a point of the product",
				"⋃«productSpace»(g) = 𝕌",
				By(
					real_topology.RealSpace,
					product_topology.IndexedPowerWhole.At(g, arg.TermAs[Set[Set[Real]]]("real_topology"))))
			vanishingAtZero := arg.Have(
				"vanishing at zero is a closed condition",
				"closed_in(«productSpace»(g), {f:(A → real) | f(z) = &0})",
				By(At(coordinate, g, z, z, z, zero)))
			vanishingAtEach := arg.Have(
				"vanishing at each point off M is a closed condition",
				"∀x:A. x ∈ 𝕌 ∖ M ⇒ closed_in(«productSpace»(g), {f:(A → real) | f(x) = &0})",
				arg.ForEach(func(x *Expr[A]) Action {
					return By(At(coordinate, g, x, x, x, zero))
				}))
			vanishingOffM := arg.Have(
				"so is vanishing off M",
				"closed_in(«productSpace»(g), {f:(A → real) | ∀x:A. x ∈ (𝕌 ∖ M) ⇒ f(x) = &0})",
				By(
					vanishingAtEach,
					topology,
					whole,
					topological_space.IndexedIntersClosedWhole.At(
						arg.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(g)"),
						arg.TermAs[Set[A]]("𝕌 ∖ M"),
						arg.TermAs[Fun[A, Set[Fun[A, Real]]]]("λx:A. {f:(A → real) | f(x) = &0}"))))
			nonnegativeAtEach := arg.Have(
				"being nonnegative at each point of M is a closed condition",
				"∀x:A. x ∈ M ⇒ closed_in(«productSpace»(g), {f:(A → real) | &0 ≤ f(x)})",
				arg.ForEach(func(x *Expr[A]) Action {
					return By(At(coordinate, g, x, x, x, zero))
				}))
			nonnegativeOnM := arg.Have(
				"so is being nonnegative on M",
				"closed_in(«productSpace»(g), {f:(A → real) | ∀x:A. x ∈ M ⇒ &0 ≤ f(x)})",
				By(
					nonnegativeAtEach,
					topology,
					whole,
					topological_space.IndexedIntersClosedWhole.At(
						arg.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(g)"),
						M,
						arg.TermAs[Fun[A, Set[Fun[A, Real]]]]("λx:A. {f:(A → real) | &0 ≤ f(x)}"))))
			additiveAtEach := arg.Have(
				"additivity at each pair of S is a closed condition",
				Statement{
					Binders:    "∀p:prod(A, A).",
					Hypotheses: []string{"p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ a(fst(p), snd(p)) ∈ S}"},
					Conclusion: "closed_in(«productSpace»(g), " +
						"    {f:(A → real) | f(a(fst(p), snd(p))) = f(fst(p)) + f(snd(p))})",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[A, A]]("p")
					first := b.TermAs[A]("fst(p)")
					second := b.TermAs[A]("snd(p)")
					b.Show(
						"its two sides are coordinates of f",
						By(At(coordinate, g, a.Apply(first, second), first, second, zero)))
				}))
			additiveOnS := arg.Have(
				"so is additivity on S",
				"closed_in(«productSpace»(g), "+
					"    {f:(A → real) | "+
					"        ∀p:prod(A, A). "+
					"            p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ a(fst(p), snd(p)) ∈ S} ⇒ "+
					"            f(a(fst(p), snd(p))) = f(fst(p)) + f(snd(p))})",
				By(
					additiveAtEach,
					topology,
					whole,
					topological_space.IndexedIntersClosedWhole.At(arg.TermAs[Set[Set[Fun[A, Real]]]](
						"«productSpace»(g)"),
						arg.TermAs[Set[Prod[A, A]]]("{p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ a(fst(p), snd(p)) ∈ S}"),
						arg.TermAs[Fun[Prod[A, A], Set[Fun[A, Real]]]](
							"λp:prod(A, A). {f:(A → real) | f(a(fst(p), snd(p))) = f(fst(p)) + f(snd(p))}"))))
			monotoneAtEach := arg.Have(
				"monotonicity at each pair of S compared by r is a closed condition",
				Statement{
					Binders:    "∀p:prod(A, A).",
					Hypotheses: []string{"p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ r(fst(p), snd(p))}"},
					Conclusion: "closed_in(«productSpace»(g), {f:(A → real) | f(fst(p)) ≤ f(snd(p))})",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[A, A]]("p")
					first := b.TermAs[A]("fst(p)")
					second := b.TermAs[A]("snd(p)")
					b.Show(
						"its two sides are coordinates of f",
						By(At(coordinate, g, first, second, first, zero)))
				}))
			monotoneOnS := arg.Have(
				"so is monotonicity on S",
				"closed_in(«productSpace»(g), "+
					"    {f:(A → real) | "+
					"        ∀p:prod(A, A). "+
					"            p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ r(fst(p), snd(p))} ⇒ "+
					"            f(fst(p)) ≤ f(snd(p))})",
				By(
					monotoneAtEach,
					topology,
					whole,
					topological_space.IndexedIntersClosedWhole.At(arg.TermAs[Set[Set[Fun[A, Real]]]](
						"«productSpace»(g)"),
						arg.TermAs[Set[Prod[A, A]]]("{p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ r(fst(p), snd(p))}"),
						arg.TermAs[Fun[Prod[A, A], Set[Fun[A, Real]]]](
							"λp:prod(A, A). {f:(A → real) | f(fst(p)) ≤ f(snd(p))}"))))
			arg.Show(
				"the intersection of the five closed conditions is closed",
				By(
					vanishingAtZero,
					vanishingOffM,
					nonnegativeOnM,
					additiveOnS,
					monotoneOnS,
					topological_space.InterClosed.Read(topology)))
		})
	}),
})}

// closedComparisonSets — for two continuous real functions F and G on the
// product of real lines, the functions with F ≤ G form a closed set, and so
// do those with F = G, the intersection of F ≤ G with G ≤ F.
func closedComparisonSets(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀d:(A → real). ∀F G:((A → real) → real).",
		Hypotheses: []string{
			"continuous_map(«productSpace»(d), real_topology, F)",
			"continuous_map(«productSpace»(d), real_topology, G)",
		},
		Conclusion: "closed_in(«productSpace»(d), {f:(A → real) | F(f) ≤ G(f)}) ∧ " +
			"closed_in(«productSpace»(d), {f:(A → real) | F(f) = G(f)})",
	}, func(
		a *Argument,
		d *Arrow[A, Real],
		F, G *Arrow[Fun[A, Real], Real],
		continuousF, continuousG Fact,
	) {
		product := a.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(d)")
		topology := a.Have(
			"the product of real lines is a topology",
			"is_topology(«productSpace»(d))",
			By(product_topology.IndexedProductTopology.At(
				a.TermAs[Set[A]]("𝕌"),
				d,
				a.TermAs[Fun2[A, Set[Real], Bool]]("λa:A. real_topology"))))
		whole := a.Have(
			"every function is a point of the product",
			"⋃«productSpace»(d) = 𝕌",
			By(
				real_topology.RealSpace,
				product_topology.IndexedPowerWhole.At(d, a.TermAs[Set[Set[Real]]]("real_topology"))))
		belowAsOrdering := a.Have(
			"every function is a point of the product, so F ≤ G is an ordering set",
			"{f:(A → real) | F(f) ≤ G(f)} = {f:(A → real) | f ∈ ⋃«productSpace»(d) ∧ F(f) ≤ G(f)}",
			BySets(whole))
		aboveAsOrdering := a.Have(
			"and so is G ≤ F",
			"{f:(A → real) | G(f) ≤ F(f)} = {f:(A → real) | f ∈ ⋃«productSpace»(d) ∧ G(f) ≤ F(f)}",
			BySets(whole))
		below := a.Have(
			"F ≤ G is closed",
			"closed_in(«productSpace»(d), {f:(A → real) | F(f) ≤ G(f)})",
			By(
				belowAsOrdering,
				topology,
				continuousF,
				continuousG,
				At(real_valued.ClosedWhereLessEq, product, F, G)))
		above := a.Have(
			"G ≤ F is closed",
			"closed_in(«productSpace»(d), {f:(A → real) | G(f) ≤ F(f)})",
			By(
				aboveAsOrdering,
				topology,
				continuousF,
				continuousG,
				At(real_valued.ClosedWhereLessEq, product, G, F)))
		equalAsBoth := a.Have(
			"F = G is where F ≤ G and G ≤ F",
			"{f:(A → real) | F(f) = G(f)} = {f:(A → real) | F(f) ≤ G(f)} ∩ {f:(A → real) | G(f) ≤ F(f)}",
			BySets(real_construction.LessEqAntisym))
		a.Show(
			"both sets are closed",
			SplitConj(
				Case(
					"F ≤ G is closed",
					By(below)),
				Case(
					"F = G is an intersection of two closed sets",
					By(
						equalAsBoth,
						below,
						above,
						At(
							topological_space.InterClosed.Read(topology),
							a.TermAs[Set[Fun[A, Real]]]("{f:(A → real) | F(f) ≤ G(f)}"),
							a.TermAs[Set[Fun[A, Real]]]("{f:(A → real) | G(f) ≤ F(f)}"))))))
	})
}

// closedCoordinateConditions — the conditions f(x) ≤ f(y), f(x) = f(y) +
// f(v), f(x) = c and c ≤ f(x) on the coordinates of f each cut out a closed
// set of the product of real lines: their two sides are continuous.
func closedCoordinateConditions(ctx *Script, comparisons *GoalStackNode) *GoalStackNode {
	return ctx.Lemma("∀d:(A → real). ∀x y v:A. ∀c:real. "+
		"    closed_in(«productSpace»(d), {f:(A → real) | f(x) ≤ f(y)}) ∧ "+
		"    closed_in(«productSpace»(d), {f:(A → real) | f(x) = f(y) + f(v)}) ∧ "+
		"    closed_in(«productSpace»(d), {f:(A → real) | f(x) = c}) ∧ "+
		"    closed_in(«productSpace»(d), {f:(A → real) | c ≤ f(x)})", func(
		a *Argument,
		d *Arrow[A, Real],
		x, y, v *Expr[A],
		c *Expr[Real],
	) {
		everyIndex := a.TermAs[Set[A]]("𝕌")
		realLines := a.TermAs[Fun2[A, Set[Real], Bool]]("λa:A. real_topology")
		product := a.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(d)")
		atX := a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(x)")
		atY := a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(y)")
		atV := a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(v)")
		sumYV := a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). f(y) + f(v)")
		constant := a.TermAs[Fun[Fun[A, Real], Real]]("λf:(A → real). c")
		topology := a.Have(
			"the product of real lines is a topology",
			"is_topology(«productSpace»(d))",
			By(product_topology.IndexedProductTopology.At(everyIndex, d, realLines)))
		coordinates := a.Have(
			"the coordinates at x, y and v are continuous",
			"continuous_map(«productSpace»(d), real_topology, λf:(A → real). f(x)) ∧ "+
				"continuous_map(«productSpace»(d), real_topology, λf:(A → real). f(y)) ∧ "+
				"continuous_map(«productSpace»(d), real_topology, λf:(A → real). f(v))",
			By(
				product_topology.IndexedProjectionContinuous.At(everyIndex, d, realLines, x),
				product_topology.IndexedProjectionContinuous.At(everyIndex, d, realLines, y),
				product_topology.IndexedProjectionContinuous.At(everyIndex, d, realLines, v),
				set_basic.InUniv.At(x),
				set_basic.InUniv.At(y),
				set_basic.InUniv.At(v)))
		sumContinuous := a.Have(
			"f(y) + f(v) is continuous",
			"continuous_map(«productSpace»(d), real_topology, λf:(A → real). f(y) + f(v))",
			By(topology, coordinates, real_valued.ContinuousRealAdd.At(product, atY, atV)))
		constantContinuous := a.Have(
			"the constant c is continuous",
			"continuous_map(«productSpace»(d), real_topology, λf:(A → real). c)",
			By(topology, real_valued.ContinuousRealConstant.At(product, c)))
		a.Show(
			"each condition compares two continuous functions",
			SplitConjAll(
				Case(
					"f(x) ≤ f(y)",
					By(coordinates, At(comparisons, d, atX, atY))),
				Case(
					"f(x) = f(y) + f(v)",
					By(coordinates, sumContinuous, At(comparisons, d, atX, sumYV))),
				Case(
					"f(x) = c",
					By(coordinates, constantContinuous, At(comparisons, d, atX, constant))),
				Case(
					"c ≤ f(x)",
					By(coordinates, constantContinuous, At(comparisons, d, constant, atX)))))
	})
}
