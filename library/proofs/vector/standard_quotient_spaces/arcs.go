// arcs.go — the arcs of the circle: the image of a parameter interval
// shorter than one turn is a copy of the unit interval, two points of the
// circle cut it into two such arcs, and a proper closed subset of the circle
// lies in one.

package standard_quotient_spaces

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_polynomial"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// CircleIntervalArc — the arc e(⟦s, t⟧) of a parameter interval shorter
// than one turn is homeomorphic to the unit interval. The path
// r ↦ e(s + (t − s)r) is continuous from ⟦0, 1⟧ to the plane and carries it
// onto the arc, and it is one to one, r ↦ s + (t − s)r being one to one and
// e one to one on ⟦s, t⟧ (CircleMapInjectiveShort). A continuous one-to-one
// map of a compact space into a Hausdorff space is a homeomorphism onto its
// image (continuous.CompactHausdorffEmbedding); ⟦0, 1⟧ is compact and the
// plane Hausdorff, so the path identifies ⟦0, 1⟧ with the arc.
var CircleIntervalArc = circleIntervalArcThm{family.Add(registry.ProofEntry{
	Name: "CircleIntervalArc",
	Key:  "prop_9c02976732c4ee47",
	Build: family.Sections(Statement{
		Binders: "∀s t:real.",
		Hypotheses: []string{
			"s < t",
			"t < s + &1",
		},
		Conclusion: "homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), " +
			"    subtopology(euclidean_topology(2), image(«circle», ⟦s, t⟧)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			stretch := ctx.Lemma(Statement{
				Binders: "∀s t:real.",
				Hypotheses: []string{
					"s < t",
				},
				Conclusion: "image(λr:real. s + (t - s) * r, ⟦&0, &1⟧) = ⟦s, t⟧",
			},
				func(a *Argument, s, t *Expr[Real], ordered Fact) {
					affine := a.TermAs[Fun[Real, Real]]("λr:real. s + (t - s) * r")
					unit := a.TermAs[Set[Real]]("⟦&0, &1⟧")
					into := a.Have(
						"for r in ⟦0, 1⟧, s + (t − s)r lies between s and t",
						"image(λr:real. s + (t - s) * r, ⟦&0, &1⟧) ⊆ ⟦s, t⟧",
						Simp(Fwd(set_image.ImageSubsetIff)),
						a.ForEach(func(r *Expr[Real]) Action { return ByArith(ordered) }))
					onto := a.Have(
						"a point x of ⟦s, t⟧ is the value at (x − s)/(t − s)",
						"∀x:real. x ∈ ⟦s, t⟧ ⇒ x ∈ image(λr:real. s + (t - s) * r, ⟦&0, &1⟧)",
						Derive(func(b *Argument) {
							b.FixAs[Real]("x")
							inside := b.Assume()
							r := b.TermAs[Real]("(x - s) / (t - s)")
							inUnit := b.Have(
								"(x − s)/(t − s) lies in ⟦0, 1⟧, as s ≤ x ≤ t",
								"(x - s) / (t - s) ∈ ⟦&0, &1⟧",
								ByArith(ordered, inside))
							value := b.Have(
								"and s + (t − s)·(x − s)/(t − s) is x, t − s being nonzero",
								"s + (t - s) * ((x - s) / (t - s)) = x",
								ByArith(ordered))
							b.Show(
								"so x is a value of r ↦ s + (t − s)r on ⟦0, 1⟧",
								By(inUnit, value, set_image.FunInImage.At(affine, unit, r)))
						}))
					a.Show(
						"the image and ⟦s, t⟧ each contain the other",
						By(into, onto, set_order.SubsetAntisym, set_basic.SubsetDef))
				})
			return ctx.Theorem(headline, func(a *Argument, s, t *Expr[Real], ordered, short Fact) {
				type point = Fun[Nat, Real]
				two := a.TermAs[Nat]("2")
				line := a.TermAs[Set[Set[Real]]]("real_topology")
				plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
				circle := a.TermAs[Fun2[Real, Nat, Real]]("«circle»")
				affine := a.TermAs[Fun[Real, Real]]("λr:real. s + (t - s) * r")
				unit := a.TermAs[Set[Real]]("⟦&0, &1⟧")
				interval := a.TermAs[Set[Real]]("⟦s, t⟧")
				affineContinuous := a.Have(
					"r ↦ s + (t − s)r is continuous, a polynomial",
					"continuous_map(real_topology, real_topology, λr:real. s + (t - s) * r)",
					By(
						real_continuous.PolynomialFunctionContinuous,
						real_polynomial.Add,
						real_polynomial.Const,
						real_polynomial.ScalarLeft,
						real_polynomial.Id))
				pathContinuous := a.Have(
					"so is the path e ∘ (r ↦ s + (t − s)r), into the plane",
					"continuous_map(real_topology, euclidean_topology(2), «circle» ∘ (λr:real. s + (t - s) * r))",
					By(CircleMapContinuousPlane, continuous.Compose.Read(affineContinuous).At(plane, circle)))
				onUnit := a.Have(
					"and so on ⟦0, 1⟧, a subspace of the line",
					"continuous_map(subtopology(real_topology, ⟦&0, &1⟧), "+
						"    euclidean_topology(2), "+
						"    «circle» ∘ (λr:real. s + (t - s) * r))",
					By(continuous.FromSubtopology.Read(pathContinuous).At(unit)))
				unitPoints := a.Have(
					"the points of ⟦0, 1⟧ as a subspace of the line are ⟦0, 1⟧",
					"⋃subtopology(real_topology, ⟦&0, &1⟧) = ⟦&0, &1⟧",
					By(
						topological_space.SubtopologySpaceOfSubset.At(line, unit),
						real_topology.RealSpace,
						set_order.SubsetUniv))
				compactUnit := a.Have(
					"⟦0, 1⟧ is compact, as a subspace of the line as well",
					"compact_in(subtopology(real_topology, ⟦&0, &1⟧), ⟦&0, &1⟧)",
					By(
						compact.CompactInSubtopology.At(line, unit, unit),
						set_order.SubsetRefl.At(unit),
						real_topology.ClosedIntervalCompact.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1"))))
				affineInjective := a.Have(
					"r ↦ s + (t − s)r is one to one, t − s being nonzero",
					"injective_on(⟦&0, &1⟧, λr:real. s + (t - s) * r)",
					Unfold(functions.InjectiveOnDef),
					Derive(func(b *Argument) {
						b.FixAs[Real]("x")
						b.FixAs[Real]("y")
						same := b.Assume()
						b.Show(
							"cancel t − s from s + (t − s)x = s + (t − s)y",
							ByArith(ordered, same))
					}))
				inInterval := a.Have(
					"it carries ⟦0, 1⟧ into ⟦s, t⟧",
					"∀r:real. r ∈ ⟦&0, &1⟧ ⇒ s + (t - s) * r ∈ ⟦s, t⟧",
					a.ForEach(func(r *Expr[Real]) Action { return ByArith(ordered) }))
				injective := a.Have(
					"so the path is one to one on ⟦0, 1⟧, e being one to one on ⟦s, t⟧",
					"injective_on(⟦&0, &1⟧, «circle» ∘ (λr:real. s + (t - s) * r))",
					By(
						affineInjective,
						inInterval,
						short,
						At(CircleMapInjectiveShort, s, t),
						functions.InjectiveOnCompose.At(circle, affine, unit, interval)))
				embedding := a.Have(
					"a one-to-one continuous map of the compact ⟦0, 1⟧ into "+
						"the Hausdorff plane is a homeomorphism onto its image",
					"embedding_map(subtopology(real_topology, ⟦&0, &1⟧), "+
						"    euclidean_topology(2), "+
						"    «circle» ∘ (λr:real. s + (t - s) * r))",
					By(
						continuous.CompactHausdorffEmbedding.Read(onUnit),
						unitPoints,
						compactUnit,
						injective,
						euclidean_topology.EuclideanTopology.At(two),
						euclidean_topology.EuclideanHausdorff.At(two)))
				image := a.Have(
					"its image is the arc, r ↦ s + (t − s)r carrying ⟦0, 1⟧ onto ⟦s, t⟧",
					"image(«circle» ∘ (λr:real. s + (t - s) * r), ⟦&0, &1⟧) = image(«circle», ⟦s, t⟧)",
					By(ordered, At(stretch, s, t), set_image.ImageCompose.At(circle, affine, unit)))
				homeomorphism := a.Unfolded(embedding, continuous.EmbeddingMap)
				a.Show(
					"so the path is a homeomorphism of ⟦0, 1⟧ onto the arc",
					Simp(Fwd(continuous.HomeomorphicDef)),
					Witness(a.TermAs[Fun2[Real, Nat, Real]]("«circle» ∘ (λr:real. s + (t - s) * r)")),
					By(image, unitPoints, homeomorphism))
			})
		}),
})}

// CircleTwoArcs — two distinct points a and b of the circle cut it into two
// closed arcs, each homeomorphic to the unit interval, which meet in a and b
// alone and stay path connected once a and b are deleted. Write a and b as
// e(s) and e(t) with s < t < s + 1; the arcs are e(⟦s, t⟧) and
// e(⟦t, s + 1⟧). Their parameter intervals make up the turn ⟦s, s + 1⟧,
// whose image is the circle (CircleMapTurnOnto). A common point is e(p) =
// e(q) with p in the first interval and q in the second, so q − p is an
// integer in ⟦0, 1⟧: either q − p = 1, and then p = s and q = s + 1, or
// q − p = 0, and then p = q = t. Each arc is shorter than a turn
// (CircleIntervalArc), and an arc less its ends is the image of an open
// interval, path connected, under the continuous e.
var CircleTwoArcs = circleTwoArcsThm{family.Add(registry.ProofEntry{
	Name: "CircleTwoArcs",
	Key:  "prop_d8ff623361e55d4b",
	Build: family.Sections(Statement{
		Binders: "∀a b:(num → real).",
		Hypotheses: []string{
			"a ∈ euclidean_sphere(1)",
			"b ∈ euclidean_sphere(1)",
			"a ≠ b",
		},
		Conclusion: "∃j k:set(num → real). " +
			"    j ∪ k = euclidean_sphere(1) ∧ " +
			"    j ∩ k = {a, b} ∧ " +
			"    homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), subtopology(euclidean_topology(2), j)) ∧ " +
			"    homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), subtopology(euclidean_topology(2), k)) ∧ " +
			"    path_connected_in(euclidean_topology(2), j ∖ {a, b}) ∧ " +
			"    path_connected_in(euclidean_topology(2), k ∖ {a, b})",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			parameters := ctx.Lemma(Statement{
				Binders: "∀a b:(num → real).",
				Hypotheses: []string{
					"a ∈ euclidean_sphere(1)",
					"b ∈ euclidean_sphere(1)",
					"a ≠ b",
				},
				Conclusion: "∃s t:real. s < t ∧ t < s + &1 ∧ {a, b} = {«circle»(s), «circle»(t)}",
			},
				func(arg *Argument, a, b *Arrow[Nat, Real], onA, onB, distinct Fact) {
					circle := arg.TermAs[Fun2[Real, Nat, Real]]("«circle»")
					unit := arg.TermAs[Set[Real]]("⟦&0, &1⟧")
					u, atU := arg.ObtainAs[Real](
						"a is e(u) for some u in ⟦0, 1⟧",
						"∃u:real. a = «circle»(u) ∧ u ∈ ⟦&0, &1⟧",
						By(onA, CircleMapOnto, set_basic.InImage.At(circle, unit, a)))
					v, atV := arg.ObtainAs[Real](
						"and b is e(v) for some v in ⟦0, 1⟧",
						"∃v:real. b = «circle»(v) ∧ v ∈ ⟦&0, &1⟧",
						By(onB, CircleMapOnto, set_basic.InImage.At(circle, unit, b)))
					apart := arg.Have(
						"u and v are neither equal nor a turn apart, a and b being distinct",
						"u ≠ v ∧ u ≠ v + &1 ∧ v ≠ u + &1",
						By(atU, atV, distinct, At(CircleMapPeriodic, u), At(CircleMapPeriodic, v)))
					arg.Cases(arg.Term("u < v"))
					arg.When(
						"where u < v, s = u and t = v",
						func(c *Argument, below Fact) {
							within := c.Have(
								"v lies within a turn after u, both lying in ⟦0, 1⟧ and v ≠ u + 1",
								"u < v ∧ v < u + &1",
								ByArith(below, atU, atV, apart))
							c.Take(u)
							c.Take(v)
							c.Show(
								"a and b are e(u) and e(v)",
								By(within, atU, atV))
						})
					arg.Otherwise(
						"where v ≤ u, s = v and t = u",
						func(c *Argument, above Fact) {
							within := c.Have(
								"u lies within a turn after v, both lying in ⟦0, 1⟧, u ≠ v and u ≠ v + 1",
								"v < u ∧ u < v + &1",
								ByArith(above, atU, atV, apart))
							c.Take(v)
							c.Take(u)
							c.Show(
								"a and b are e(v) and e(u), in the other order",
								By(within, atU, atV, set_algebra.InsertComm.At(c.TermAs[Set[Fun[Nat, Real]]]("∅"), a, b)))
						})
				})
			join := ctx.Lemma(Statement{
				Binders: "∀r s t:real.",
				Hypotheses: []string{
					"r ≤ s",
					"s ≤ t",
				},
				Conclusion: "⟦r, s⟧ ∪ ⟦s, t⟧ = ⟦r, t⟧",
			},
				func(a *Argument, r, s, t *Expr[Real], low, high Fact) {
					a.Show(
						"a real between r and t lies below s or above it",
						Simp(Fwd(set_basic.Extension), Fwd(set_basic.InUnion), Fwd(real_topology.ClosedIntervalMembership)),
						a.ForEach(func(x *Expr[Real]) Action { return ByArith(low, high) }))
				})
			meet := ctx.Lemma(Statement{
				Binders: "∀f:(real → A). ∀s t:real.",
				Hypotheses: []string{
					"∀p q:real. f(p) = f(q) ⇔ integer(p - q)",
					"s ≤ t",
					"t ≤ s + &1",
				},
				Conclusion: "image(f, ⟦s, t⟧) ∩ image(f, ⟦t, s + &1⟧) = {f(s), f(t)}",
			},
				func(a *Argument, f *Arrow[Real, A], s, t *Expr[Real], fibres, ordered, short Fact) {
					first := a.TermAs[Set[Real]]("⟦s, t⟧")
					second := a.TermAs[Set[Real]]("⟦t, s + &1⟧")
					turnEnd := a.TermAs[Real]("s + &1")
					ends := a.Have(
						"each parameter interval holds both of its ends",
						"s ∈ ⟦s, t⟧ ∧ t ∈ ⟦s, t⟧ ∧ t ∈ ⟦t, s + &1⟧ ∧ s + &1 ∈ ⟦t, s + &1⟧",
						ByArith(ordered, short))
					periodic := a.Have(
						"f(s + 1) is f(s), s + 1 and s being an integer apart",
						"f(s + &1) = f(s)",
						ByArith(fibres.At(turnEnd, s), real_int.IntegerOfNum.At(a.TermAs[Nat]("1"))))
					onFirst := a.Have(
						"f(s) and f(t) lie on the first arc",
						"f(s) ∈ image(f, ⟦s, t⟧) ∧ f(t) ∈ image(f, ⟦s, t⟧)",
						By(ends, set_image.FunInImage.At(f, first, s), set_image.FunInImage.At(f, first, t)))
					onSecond := a.Have(
						"and on the second, f(s) being f(s + 1)",
						"f(t) ∈ image(f, ⟦t, s + &1⟧) ∧ f(s) ∈ image(f, ⟦t, s + &1⟧)",
						By(
							ends,
							periodic,
							set_image.FunInImage.At(f, second, t),
							set_image.FunInImage.At(f, second, turnEnd)))
					common := a.Have(
						"a common point of the two arcs is f(s) or f(t)",
						"∀x:A. x ∈ image(f, ⟦s, t⟧) ∧ x ∈ image(f, ⟦t, s + &1⟧) ⇒ x = f(s) ∨ x = f(t)",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							on := b.Conjuncts(
								b.Assume(),
								"x lies on the first arc",
								"x lies on the second arc")
							p, atP := b.ObtainAs[Real](
								"x is f(p) for some p in ⟦s, t⟧",
								"∃p:real. x = f(p) ∧ p ∈ ⟦s, t⟧",
								By(on[0], set_basic.InImage.At(f, first, x)))
							q, atQ := b.ObtainAs[Real](
								"and f(q) for some q in ⟦t, s + 1⟧",
								"∃q:real. x = f(q) ∧ q ∈ ⟦t, s + &1⟧",
								By(on[1], set_basic.InImage.At(f, second, x)))
							turns := b.Have(
								"q − p is an integer, f(q) and f(p) being one point",
								"integer(q - p)",
								By(Normalized, atP, atQ, fibres.At(q, p)))
							b.Cases(b.Term("q - p = &1"))
							b.When(
								"a whole turn apart, p is s and q is s + 1, so x is f(s)",
								func(c *Argument, whole Fact) {
									start := c.Have(
										"p = s, as s ≤ p and q ≤ s + 1",
										"p = s",
										ByArith(whole, atP, atQ))
									c.Show(
										"x is f(p), which is f(s)",
										By(start, atP))
								})
							b.Otherwise(
								"less than a turn apart, q − p is 0, so p and q are both t and x is f(t)",
								func(c *Argument, notWhole Fact) {
									atT := c.Have(
										"p = t: q − p is an integer in ⟦0, 1⟧ other than 1, so 0, and p ≤ t ≤ q",
										"p = t",
										ByArith(notWhole, turns, atP, atQ, real_int.IntegerAbsLessOne.At(c.TermAs[Real]("q - p"))))
									c.Show(
										"x is f(p), which is f(t)",
										By(Normalized, atT, atP))
								})
						}))
					a.Show(
						"so the two arcs meet in f(s) and f(t) alone",
						Simp(
							Fwd(set_basic.Extension),
							Fwd(set_basic.InInter),
							Fwd(set_basic.InInsert),
							Fwd(set_basic.NotInEmpty)),
						a.ForEach(func(x *Expr[A]) Action { return By(onFirst, onSecond, common.At(x)) }))
				})
			openArc := ctx.Lemma(Statement{
				Binders: "∀s t:real.",
				Hypotheses: []string{
					"s < t",
					"t < s + &1",
				},
				Conclusion: "path_connected_in(euclidean_topology(2), " +
					"    image(«circle», ⟦s, t⟧) ∖ {«circle»(s), «circle»(t)})",
			},
				func(a *Argument, s, t *Expr[Real], ordered, short Fact) {
					circle := a.TermAs[Fun2[Real, Nat, Real]]("«circle»")
					interval := a.TermAs[Set[Real]]("⟦s, t⟧")
					ends := a.TermAs[Set[Real]]("{s, t}")
					open := a.TermAs[Set[Real]]("⟬s, t⟭")
					interior := a.Have(
						"⟦s, t⟧ less its ends is ⟬s, t⟭",
						"⟦s, t⟧ ∖ {s, t} = ⟬s, t⟭",
						Simp(
							Fwd(set_basic.Extension),
							Fwd(set_basic.InDiff),
							Fwd(set_basic.InInsert),
							Fwd(set_basic.NotInEmpty),
							Fwd(real_topology.ClosedIntervalMembership),
							Fwd(real_topology.OpenIntervalMembership)),
						a.ForEach(func(x *Expr[Real]) Action { return ByArith() }))
					endsInside := a.Have(
						"the ends lie in ⟦s, t⟧",
						"{s, t} ⊆ ⟦s, t⟧",
						Simp(
							Fwd(set_basic.SubsetDef),
							Fwd(set_basic.InInsert),
							Fwd(set_basic.NotInEmpty),
							Fwd(real_topology.ClosedIntervalMembership)),
						ByArith(ordered))
					deleted := a.Have(
						"so the arc less e(s) and e(t) is the image of ⟬s, t⟭, e being one to one on ⟦s, t⟧",
						"image(«circle», ⟦s, t⟧) ∖ {«circle»(s), «circle»(t)} = image(«circle», ⟬s, t⟭)",
						By(
							interior,
							endsInside,
							short,
							At(CircleMapInjectiveShort, s, t),
							set_order.SubsetRefl.At(interval),
							set_image.ImageClauses.At(circle, s, a.TermAs[Set[Real]]("{t}")),
							set_image.ImageClauses.At(circle, t, a.TermAs[Set[Real]]("∅")),
							set_image.ImageDiffInjOn.At(circle, interval, ends, interval)))
					a.Show(
						"the image of the path-connected interval ⟬s, t⟭ under the continuous e is path connected",
						By(
							deleted,
							real_topology.OpenIntervalIsInterval.At(s, t),
							path_connected.IntervalPathConnected.At(open),
							Read(path_connected.ImagePathConnected, CircleMapContinuousPlane).At(open)))
				})
			return ctx.Theorem(headline, func(arg *Argument, a, b *Arrow[Nat, Real], points Fact) {
				type point = Fun[Nat, Real]
				s, t, chosen := arg.Obtain2As[Real, Real](
					"a and b are e(s) and e(t) for some s < t < s + 1",
					"∃s t:real. s < t ∧ t < s + &1 ∧ {a, b} = {«circle»(s), «circle»(t)}",
					By(points, At(parameters, a, b)))
				parts := arg.Conjuncts(
					chosen,
					"s < t",
					"t < s + 1",
					"a and b are e(s) and e(t)")
				circle := arg.TermAs[Fun2[Real, Nat, Real]]("«circle»")
				first := arg.TermAs[Set[Real]]("⟦s, t⟧")
				second := arg.TermAs[Set[Real]]("⟦t, s + &1⟧")
				turnEnd := arg.TermAs[Real]("s + &1")
				shorter := arg.Have(
					"t < s + 1 < t + 1, so the second interval is shorter than a turn too",
					"t < s + &1 ∧ s + &1 < t + &1",
					ByArith(parts[0], parts[1]))
				cover := arg.Have(
					"the two arcs cover the circle, their parameter intervals making up the turn ⟦s, s + 1⟧",
					"image(«circle», ⟦s, t⟧) ∪ image(«circle», ⟦t, s + &1⟧) = euclidean_sphere(1)",
					By(
						real_order_ring.LessEqOfLessThan.At(s, t),
						real_order_ring.LessEqOfLessThan.At(t, turnEnd),
						parts[0],
						parts[1],
						At(join, s, t, turnEnd),
						set_image.ImageUnion.At(circle, first, second),
						At(CircleMapTurnOnto, s)))
				meetAB := arg.Have(
					"they meet in their common ends, a and b",
					"image(«circle», ⟦s, t⟧) ∩ image(«circle», ⟦t, s + &1⟧) = {a, b}",
					By(
						real_order_ring.LessEqOfLessThan.At(s, t),
						real_order_ring.LessEqOfLessThan.At(t, turnEnd),
						parts[0],
						parts[1],
						parts[2],
						CircleMapFibres,
						At(meet, circle, s, t)))
				firstArc := arg.Have(
					"the first arc is homeomorphic to ⟦0, 1⟧",
					"homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), "+
						"    subtopology(euclidean_topology(2), image(«circle», ⟦s, t⟧)))",
					By(parts[0], parts[1], CircleIntervalArc.At(s, t)))
				secondArc := arg.Have(
					"and so is the second",
					"homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), "+
						"    subtopology(euclidean_topology(2), image(«circle», ⟦t, s + &1⟧)))",
					By(shorter, CircleIntervalArc.At(t, turnEnd)))
				firstOpen := arg.Have(
					"deleting a and b leaves the first arc path connected",
					"path_connected_in(euclidean_topology(2), image(«circle», ⟦s, t⟧) ∖ {a, b})",
					By(parts[0], parts[1], parts[2], At(openArc, s, t)))
				secondOpen := arg.Have(
					"and the second, whose ends e(t) and e(s + 1) = e(s) are a and b as well",
					"path_connected_in(euclidean_topology(2), image(«circle», ⟦t, s + &1⟧) ∖ {a, b})",
					By(
						shorter,
						parts[2],
						At(openArc, t, turnEnd),
						At(CircleMapPeriodic, s),
						set_algebra.InsertComm.At(
							arg.TermAs[Set[point]]("∅"),
							arg.TermAs[point]("«circle»(s)"),
							arg.TermAs[point]("«circle»(t)"))))
				arg.Take(arg.TermAs[Set[point]]("image(«circle», ⟦s, t⟧)"))
				arg.Take(arg.TermAs[Set[point]]("image(«circle», ⟦t, s + &1⟧)"))
				arg.Show(
					"so the two arcs are the pair",
					By(cover, meetAB, firstArc, secondArc, firstOpen, secondOpen))
			})
		}),
})}

// CircleProperClosedSubsetArc — a proper closed subset S of the circle lies
// in a closed arc of the circle. Some point e(p) of the circle lies off S,
// and so, S being closed and e continuous, does e(r) for every r within some
// ε of p. Take d = ε/(4 + 4ε), positive, below ε and with 2d < 1. A point of
// S is e(r) for some r in ⟦p, p + 1⟧ (CircleMapTurnOnto), and e(r) = e(r − 1)
// lying in S puts r at least ε from p and from p + 1, so in
// ⟦p + d, p + 1 − d⟧; the arc e(⟦p + d, p + 1 − d⟧) is shorter than a turn,
// so homeomorphic to the unit interval (CircleIntervalArc).
var CircleProperClosedSubsetArc = circleProperClosedSubsetArcThm{family.Add(registry.ProofEntry{
	Name: "CircleProperClosedSubsetArc",
	Key:  "prop_507c638ee833781f",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real).",
		Hypotheses: []string{
			"closed_in(euclidean_sphere_topology(1), S)",
			"S ≠ euclidean_sphere(1)",
		},
		Conclusion: "∃j:set(num → real). " +
			"    S ⊆ j ∧ " +
			"    j ⊆ euclidean_sphere(1) ∧ " +
			"    homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), subtopology(euclidean_topology(2), j))",
	}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], closed, proper Fact) {
		type point = Fun[Nat, Real]
		circle := a.TermAs[Fun2[Real, Nat, Real]]("«circle»")
		circleSpace := a.TermAs[Set[Set[point]]]("euclidean_sphere_topology(1)")
		circlePoints := euclidean_topology.SphereSpace.At(a.TermAs[Nat]("1"))
		onCircle := a.Have(
			"S lies on the circle, being closed in it",
			"S ⊆ euclidean_sphere(1)",
			By(Normalized, closed, circlePoints, topological_space.ClosedInDef.At(circleSpace, S)))
		z, outside := a.ObtainAs[point](
			"S is not the whole circle, so some point z of the circle lies off S",
			"∃z:(num → real). z ∈ euclidean_sphere(1) ∧ z ∉ S",
			BySets(onCircle, proper))
		p, atP := a.ObtainAs[Real](
			"z is e(p) for some p in ⟦0, 1⟧",
			"∃p:real. z = «circle»(p) ∧ p ∈ ⟦&0, &1⟧",
			By(outside, CircleMapOnto, set_basic.InImage.At(circle, a.TermAs[Set[Real]]("⟦&0, &1⟧"), z)))
		offCircle := a.Have(
			"so e(p) lies on the circle off S",
			"«circle»(p) ∈ euclidean_sphere(1) ∧ «circle»(p) ∉ S",
			By(atP, outside))
		W, WDef := a.LetAs[Set[Real]]("W", "preimage_on(⋃real_topology, «circle», euclidean_sphere(1) ∖ S)")
		open := a.Have(
			"W is open, the preimage under the continuous e of the complement of S, open in the circle",
			"W ∈ real_topology",
			By(
				Normalized,
				WDef,
				closed,
				circlePoints,
				topological_space.ClosedInDef.At(circleSpace, S),
				At(
					continuous.PreimageOpen.Read(CircleMapContinuous),
					a.TermAs[Set[point]]("euclidean_sphere(1) ∖ S"))))
		pInW := a.Have(
			"p lies in W, its point e(p) lying on the circle off S",
			"p ∈ W",
			BySets(WDef, offCircle, real_topology.RealSpace))
		_, ball := a.ObtainAs[Real](
			"so W holds every r within some ε > 0 of p",
			"∃ε:real. &0 < ε ∧ (∀r:real. |r - p| < ε ⇒ r ∈ W)",
			By(open, pInW, real_topology.OpenIff.At(W)))
		radius := a.Conjuncts(
			ball,
			"ε is positive",
			"W holds every r within ε of p")
		offS := a.Have(
			"the point of every r within ε of p lies off S",
			"∀r:real. |r - p| < ε ⇒ «circle»(r) ∉ S",
			BySets(radius[1], WDef))
		_, dDef := a.LetAs[Real]("d", "ε / (&4 + &4 * ε)")
		margin := a.Have(
			"d = ε/(4 + 4ε) is positive and below ε, and 2d < 1",
			"&0 < d ∧ d < ε ∧ d + d < &1",
			ByArith(dDef, radius[0]))
		shortened := a.TermAs[Set[Real]]("⟦p + d, p + &1 - d⟧")
		covers := a.Have(
			"every point of S lies on the arc e(⟦p + d, p + 1 − d⟧)",
			"S ⊆ image(«circle», ⟦p + d, p + &1 - d⟧)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				inS := b.Assume()
				r, atR := b.ObtainAs[Real](
					"x is e(r) for some r in ⟦p, p + 1⟧, a turn on from p",
					"∃r:real. x = «circle»(r) ∧ r ∈ ⟦p, p + &1⟧",
					By(
						inS,
						onCircle,
						At(CircleMapTurnOnto, p),
						set_basic.SubsetDef.At(S, b.TermAs[Set[point]]("euclidean_sphere(1)")),
						set_basic.InImage.At(circle, b.TermAs[Set[Real]]("⟦p, p + &1⟧"), x)))
				earlier := b.Have(
					"x is e(r − 1) as well, e having period 1",
					"x = «circle»(r - &1)",
					ByArith(atR, At(CircleMapPeriodic, b.TermAs[Real]("r - &1"))))
				far := b.Have(
					"neither r nor r − 1 lies within ε of p, their point x lying in S",
					"¬(|r - p| < ε) ∧ ¬(|r - &1 - p| < ε)",
					By(atR, earlier, inS, offS.At(r), offS.At(b.TermAs[Real]("r - &1"))))
				inside := b.Have(
					"so r lies in ⟦p + d, p + 1 − d⟧, d being below ε",
					"r ∈ ⟦p + d, p + &1 - d⟧",
					ByArith(far, atR, margin))
				b.Show(
					"x is e(r), a point of the arc",
					By(atR, inside, set_image.FunInImage.At(circle, shortened, r)))
			}))
		onCircleArc := a.Have(
			"the arc lies on the circle",
			"image(«circle», ⟦p + d, p + &1 - d⟧) ⊆ euclidean_sphere(1)",
			By(CircleMapOnCircle, set_image.ImageSubsetIff))
		homeomorphic := a.Have(
			"and is homeomorphic to ⟦0, 1⟧, as p + d < p + 1 − d < p + d + 1",
			"homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), "+
				"    subtopology(euclidean_topology(2), image(«circle», ⟦p + d, p + &1 - d⟧)))",
			ByArith(margin, CircleIntervalArc.At(a.TermAs[Real]("p + d"), a.TermAs[Real]("p + &1 - d"))))
		a.Take(a.TermAs[Set[point]]("image(«circle», ⟦p + d, p + &1 - d⟧)"))
		a.Show(
			"so the arc e(⟦p + d, p + 1 − d⟧) holds S",
			By(covers, onCircleArc, homeomorphic))
	}),
})}
