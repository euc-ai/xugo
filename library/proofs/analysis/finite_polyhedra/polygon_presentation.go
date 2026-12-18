package finite_polyhedra

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// PlaneCutsCoordinates — a point lies in the cut set of T exactly when it
// is a plane vector and, for every cut a of T, the linear part
// a(0)·x(0) + a(1)·x(1) is at most −a(2): the tap of a at x, its linear
// part plus its intercept, is at most zero.
var PlaneCutsCoordinates = planeCutsCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "PlaneCutsCoordinates",
	Key:  "prop_4dbefc93247e6369",
	Build: family.Theorem(
		"∀T:set(num → real). ∀x:(num → real). "+
			"    x ∈ plane_cuts(T) ⇔ "+
			"    vec⟨2⟩(&0, x) ∧ (∀a:(num → real). a ∈ T ⇒ a(0) * x(0) + a(1) * x(1) ≤ -a(2))",
		func(arg *Argument, T *Expr[Set[Fun[Nat, Real]]], x *Arrow[Nat, Real]) {
			tap := arg.Have(
				"a tap is at most zero exactly when its linear part is at most minus its intercept",
				"∀a y:(num → real). plane_tap(a, y) ≤ &0 ⇔ a(0) * y(0) + a(1) * y(1) ≤ -a(2)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("a")
					b.FixAs[Fun[Nat, Real]]("y")
					b.Show(
						"the tap is the linear part plus the intercept",
						Simp(Fwd(PlaneTapDef), Fwd(PlaneDotCoordinates)),
						ByArith())
				}))
			arg.Show(
				"read the cut set's definition with each tap in coordinates",
				Simp(Fwd(PlaneCutsDef), Fwd(tap), Fwd(set_basic.SetMemberDef)),
				BySets())
		}),
})}

// HullInsideCuts — a cut set holds the hull of each nonempty set of its
// points: every cut bounds the points of S, so it bounds their support in
// the direction of the cut's slope, and a point of the hull lies below
// that support.
var HullInsideCuts = hullInsideCutsThm{family.Add(registry.ProofEntry{
	Name: "HullInsideCuts",
	Key:  "prop_d74cddf0a3266545",
	Build: family.Theorem(
		Statement{
			Binders: "∀S T:set(num → real).",
			Hypotheses: []string{
				"S ≠ ∅",
				"S ⊆ plane_cuts(T)",
			},
			Conclusion: "plane_hull(S) ⊆ plane_cuts(T)",
		},
		func(a *Argument, S, T *Expr[Set[Fun[Nat, Real]]], nonempty, inCuts Fact) {
			a.Show(
				"every point of the hull meets every cut",
				Unfold(set_basic.SubsetDef),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					inHull := b.Assume()
					hull := b.Conjuncts(
						b.Unfolded(inHull, PlaneHullDef),
						"x is a plane vector",
						"x lies below the support of S in every plane direction")
					cuts := b.Have(
						"every cut of T holds at x",
						"∀c:(num → real). c ∈ T ⇒ c(0) * x(0) + c(1) * x(1) ≤ -c(2)",
						Derive(func(d *Argument) {
							d.FixAs[Fun[Nat, Real]]("c")
							cIn := d.Assume()
							w, wDef := d.LetAs[Fun[Nat, Real]]("w", "λi:num. COND(i = 0, c(0), COND(i = 1, c(1), &0))")
							slope := d.Have(
								"the slope w of c is a plane vector",
								"vec⟨2⟩(&0, w)",
								ByArith(wDef, vec_space.VecDef))
							generators := d.Have(
								"each point of S meets the cut c",
								"∀v:(num → real). v ∈ S ⇒ dot⟨2⟩(real_add, real_mul, v, w) ≤ -c(2)",
								Derive(func(e *Argument) {
									v := e.FixAs[Fun[Nat, Real]]("v")
									vIn := e.Assume()
									meets := e.Have(
										"v lies in the cut set, so c holds at v",
										"c(0) * v(0) + c(1) * v(1) ≤ -c(2)",
										By(vIn, inCuts, cIn, PlaneCutsCoordinates.At(T, v)))
									e.Show(
										"v·w is the linear part of c at v",
										ByArith(meets, wDef, PlaneDotCoordinates.At(v, w)))
								}))
							bound := d.Have(
								"so the support of S in the direction w is at most −c(2)",
								"plane_support(S, w) ≤ -c(2)",
								By(nonempty, generators, SupportLeastBound.At(S, w, d.TermAs[Real]("-c(2)"))))
							d.Show(
								"x lies below that support",
								ByArith(bound, wDef, hull[1].At(w), slope, PlaneDotCoordinates.At(x, w)))
						}))
					b.Show(
						"so x lies in the cut set",
						By(hull[0], cuts, PlaneCutsCoordinates.At(T, x)))
				}))
		}),
})}

// CutsClosed — a cut set is closed in the plane: it is the plane met with
// one half-plane for each cut, and a half-plane, where a continuous
// linear functional is at most a constant, is closed.
var CutsClosed = cutsClosedThm{family.Add(registry.ProofEntry{
	Name: "CutsClosed",
	Key:  "prop_af7016eb30440f20",
	Build: family.Theorem(
		Statement{
			Binders:    "∀T:set(num → real).",
			Conclusion: "closed_in(euclidean_topology(2), plane_cuts(T))",
			Abbrev: Abbrev{
				{Name: "half", Text: "λa:(num → real). " +
					"    {x:num → real | x ∈ ⋃euclidean_topology(2) ∧ a(0) * x(0) + a(1) * x(1) ≤ -a(2)}"},
			},
		},
		func(a *Argument, T *Expr[Set[Fun[Nat, Real]]]) {
			two := a.TermAs[Nat]("2")
			plane := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)")
			topology := euclidean_topology.EuclideanTopology.At(two)
			meet := a.Have(
				"the cut set is the plane met with the half-planes of its cuts",
				"plane_cuts(T) = ⋂insert(⋃euclidean_topology(2), image(«half», T))",
				Simp(
					Fwd(set_algebra.IntersInsert),
					Fwd(set_image.IntersImage),
					Fwd(euclidean_topology.EuclideanSpace)),
				BySets(PlaneCutsCoordinates))
			halves := a.Have(
				"each half-plane is closed",
				"∀c:(num → real). closed_in(euclidean_topology(2), «half»(c))",
				Derive(func(b *Argument) {
					c := b.FixAs[Fun[Nat, Real]]("c")
					b.Show(
						"it is where the linear functional of c is at most the constant −c(2)",
						By(
							topology,
							euclidean_topology.LinearFunctionalContinuous.At(c),
							euclidean_topology.ConstantContinuous.At(two, b.TermAs[Real]("-c(2)")),
							real_valued.ClosedWhereLessEq.At(
								plane,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). c(0) * x(0) + c(1) * x(1)"),
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). -c(2)"))))
				}))
			pieces := a.Have(
				"the plane and the half-planes of the cuts are closed",
				Statement{
					Binders:    "∀H:set(num → real).",
					Hypotheses: []string{"H ∈ insert(⋃euclidean_topology(2), image(«half», T))"},
					Conclusion: "closed_in(euclidean_topology(2), H)",
				},
				Simp(Fwd(set_basic.ForallInInsert), Fwd(set_image.ForallInImage)),
				By(topology, topological_space.SpaceClosed.At(plane), halves))
			a.Show(
				"an intersection of a nonempty family of closed sets is closed",
				By(
					meet,
					pieces,
					topology,
					set_algebra.InsertNotEmpty.At(
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("image(«half», T)"),
						a.TermAs[Set[Fun[Nat, Real]]]("⋃euclidean_topology(2)")),
					topological_space.IntersClosed.At(
						plane,
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("insert(⋃euclidean_topology(2), image(«half», T))"))))
		}),
})}

// VertexMaximizes — a linear functional on a bounded nonempty cut set of
// finitely many cuts attains its maximum at a vertex, a point of the cut
// set at which two cuts with independent slopes are tight. Among the
// points where u is largest take one of largest norm: the cut set is
// compact, and so is the face where u is largest, itself a cut set. Were
// the cuts tight there pairwise dependent, a direction perpendicular to
// all of them would keep each tight, the others would survive small steps
// either way, both steps would stay on the face, and one of them would be
// longer.
var VertexMaximizes = vertexMaximizesThm{family.Add(registry.ProofEntry{
	Name: "VertexMaximizes",
	Key:  "prop_ad94fd6294c57853",
	Build: family.Sections(Statement{
		Binders: "∀T:set(num → real). ∀u:(num → real).",
		Hypotheses: []string{
			"finite(T)",
			"plane_cuts(T) ≠ ∅",
			"∃b:real. ∀x:(num → real). x ∈ plane_cuts(T) ⇒ ‖x‖_2 ≤ b",
		},
		Conclusion: "∃v:(num → real). " +
			"    v ∈ plane_cuts(T) ∧ " +
			"    (∀x:(num → real). x ∈ plane_cuts(T) ⇒ «linear»(u, x) ≤ «linear»(u, v)) ∧ " +
			"    (∃a b:(num → real). «tight»(T, a, v) ∧ «tight»(T, b, v) ∧ «det»(a, b) ≠ &0)",
		Abbrev: Abbrev{
			{Name: "linear", Text: "λa x:(num → real). a(0) * x(0) + a(1) * x(1)"},
			{Name: "tight", Text: "λC:set(num → real). λa x:(num → real). a ∈ C ∧ «linear»(a, x) = -a(2)"},
			{Name: "det", Text: "λa b:(num → real). a(0) * b(1) - a(1) * b(0)"},
			{Name: "move", Text: "λx:(num → real). λp q t:real. λi:num. " +
				"    COND(i = 0, x(0) + t * p, COND(i = 1, x(1) + t * q, &0))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			slack := ctx.Lemma(Statement{
				Binders: "∀c d b:real.",
				Hypotheses: []string{
					"c ≤ b",
					"c = b ⇒ d = &0",
				},
				Conclusion: "∃r:real. &0 < r ∧ (∀t:real. |t| < r ⇒ c + t * d ≤ b)",
			},
				func(a *Argument, c, d, b *Expr[Real], below, flat Fact) {
					a.Cases(a.TermAs[Bool]("c = b"))
					a.When(
						"where c reaches b, d is zero and no step moves c",
						func(e *Argument, reaches Fact) {
							e.Take(e.TermAs[Real]("&1"))
							e.Show(
								"any radius serves",
								ByArith(reaches, flat))
						})
					a.Otherwise(
						"where c is below b, the slack b − c over |d| + 1 is a radius",
						func(e *Argument, strict Fact) {
							e.Take(e.TermAs[Real]("(b - c) / (|d| + &1)"))
							positive := e.Have(
								"the radius is positive",
								"&0 < (b - c) / (|d| + &1)",
								ByArith(strict, below, real_sgn_abs.AbsNonneg.At(d)))
							steps := e.Have(
								"a step shorter than the radius moves c by less than the slack",
								"∀t:real. |t| < (b - c) / (|d| + &1) ⇒ c + t * d ≤ b",
								Derive(func(f *Argument) {
									t := f.FixAs[Real]("t")
									short := f.Assume()
									f.Show(
										"t·d is at most |t|·|d|, and |t|·(|d| + 1) is below the slack",
										ByArith(
											strict,
											below,
											short,
											real_sgn_abs.AbsNonneg.At(d),
											real_sgn_abs.AbsNonneg.At(t),
											real_sgn_abs.AbsMul.At(t, d)))
								}))
							e.Show(
								"so the slack over |d| + 1 is a radius",
								By(positive, steps))
						})
				})
			smallSteps := ctx.Lemma(Statement{
				Binders: "∀T:set(num → real). ∀x:(num → real). ∀p q:real.",
				Hypotheses: []string{
					"finite(T)",
					"x ∈ plane_cuts(T)",
					"∀a:(num → real). «tight»(T, a, x) ⇒ a(0) * p + a(1) * q = &0",
				},
				Conclusion: "∃r:real. &0 < r ∧ (∀t:real. |t| < r ⇒ «move»(x, p, q, t) ∈ plane_cuts(T))",
			},
				func(arg *Argument, T *Expr[Set[Fun[Nat, Real]]], x *Arrow[Nat, Real], p, q *Expr[Real],
					finiteT, feasible, perpendicular Fact) {
					_, listing := arg.UnpackAs[Fun2[Nat, Nat, Real]](
						GroupPremises(finiteT, num_segment.FiniteEnumeration.At(T)),
						"e")
					lists := arg.Conjuncts(
						listing,
						"e lists cuts of T below card(T)",
						"every cut of T is listed below card(T)",
						"e lists no cut twice")
					holds := arg.Conjuncts(
						arg.Simplified(feasible, Fwd(PlaneCutsCoordinates)),
						"x is a plane vector",
						"every cut of T holds at x")
					radii := arg.Have(
						"each listed cut survives every step shorter than some radius",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < card(T)"},
							Conclusion: "∃r:real. " +
								"    &0 < r ∧ (∀t:real. |t| < r ⇒ «linear»(e(i), x) + t * (e(i, 0) * p + e(i, 1) * q) ≤ -e(i, 2))",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							listed := b.Assume()
							b.Show(
								"e(i) holds at x, and (p, q) is perpendicular to it where it is tight",
								By(
									listed,
									lists[0],
									holds[1],
									perpendicular,
									At(
										slack,
										b.TermAs[Real]("«linear»(e(i), x)"),
										b.TermAs[Real]("e(i, 0) * p + e(i, 1) * q"),
										b.TermAs[Real]("-e(i, 2)"))))
						}))
					r, common := arg.ObtainAs[Real](
						"a common radius r serves every listed cut",
						"∃r:real. "+
							"    &0 < r ∧ "+
							"    (∀t:real. "+
							"        |t| < r ⇒ "+
							"        ∀i:num. i < card(T) ⇒ «linear»(e(i), x) + t * (e(i, 0) * p + e(i, 1) * q) ≤ -e(i, 2))",
						By(
							radii,
							real_order_ring.CommonRadius.At(
								arg.TermAs[Nat]("card(T)"),
								arg.TermAs[Fun[Real, Real]]("λt:real. |t|"),
								arg.TermAs[Fun2[Nat, Real, Bool]](
									"λi:num. λt:real. «linear»(e(i), x) + t * (e(i, 0) * p + e(i, 1) * q) ≤ -e(i, 2)"))),
						Named("r"))
					within := arg.Conjuncts(
						common,
						"r is positive",
						"every listed cut survives a step shorter than r")
					steps := arg.Have(
						"every step shorter than r stays in the cut set",
						"∀t:real. |t| < r ⇒ «move»(x, p, q, t) ∈ plane_cuts(T)",
						Derive(func(b *Argument) {
							t := b.FixAs[Real]("t")
							short := b.Assume()
							each := b.Have(
								"each cut of T holds after the step",
								"∀c:(num → real). c ∈ T ⇒ «linear»(c, «move»(x, p, q, t)) ≤ -c(2)",
								Derive(func(d *Argument) {
									c := d.FixAs[Fun[Nat, Real]]("c")
									cIn := d.Assume()
									i, index := d.ObtainAs[Nat](
										"c is listed at some index i",
										"∃i:num. i < card(T) ∧ e(i) = c",
										By(cIn, lists[1].At(c)),
										Named("i"))
									d.Show(
										"the listed bound at i is the inequality of c",
										ByArith(within[1].At(t, i), short, index))
								}))
							planar := b.Have(
								"the moved point is a plane vector",
								"vec⟨2⟩(&0, «move»(x, p, q, t))",
								ByArith(vec_space.VecDef))
							b.Show(
								"a plane vector at which each cut holds lies in the cut set",
								By(each, planar, PlaneCutsCoordinates.At(T, b.TermAs[Fun[Nat, Real]]("«move»(x, p, q, t)"))))
						}))
					arg.Take(r)
					arg.Show(
						"so r is a radius for the cut set",
						By(within[0], steps))
				})
			maximizer := ctx.Lemma(Statement{
				Binders: "∀T:set(num → real). ∀u:(num → real).",
				Hypotheses: []string{
					"plane_cuts(T) ≠ ∅",
					"∃b:real. ∀y:(num → real). y ∈ plane_cuts(T) ⇒ ‖y‖_2 ≤ b",
				},
				Conclusion: "∃x:(num → real). " +
					"    x ∈ plane_cuts(T) ∧ " +
					"    (∀y:(num → real). y ∈ plane_cuts(T) ⇒ «linear»(u, y) ≤ «linear»(u, x)) ∧ " +
					"    (∀y:(num → real). y ∈ plane_cuts(T) ∧ «linear»(u, y) = «linear»(u, x) ⇒ ‖y‖_2 ≤ ‖x‖_2)",
			},
				func(a *Argument, T *Expr[Set[Fun[Nat, Real]]], u *Arrow[Nat, Real], nonempty, bounded Fact) {
					two := a.TermAs[Nat]("2")
					plane := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)")
					cuts := a.TermAs[Set[Fun[Nat, Real]]]("plane_cuts(T)")
					compact := a.Have(
						"the cut set, closed and bounded, is compact",
						"compact_in(euclidean_topology(2), plane_cuts(T))",
						By(bounded, CutsClosed.At(T), euclidean_topology.CompactIffClosedBounded.At(two, cuts)))
					m, maximum := a.ObtainAs[Fun[Nat, Real]](
						"the continuous functional of u attains its maximum on it at a point m",
						"∃m:(num → real). "+
							"    m ∈ plane_cuts(T) ∧ (∀y:(num → real). y ∈ plane_cuts(T) ⇒ «linear»(u, y) ≤ «linear»(u, m))",
						By(
							compact,
							nonempty,
							euclidean_topology.LinearFunctionalContinuous.At(u),
							real_valued.ContinuousCompactMaximum.At(
								plane,
								a.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). «linear»(u, y)"),
								cuts)),
						Named("m"))
					top := a.Conjuncts(
						maximum,
						"m lies in the cut set",
						"m maximizes u there")
					_, wDef := a.LetAs[Fun[Nat, Real]](
						"w", "λi:num. COND(i = 0, -u(0), COND(i = 1, -u(1), «linear»(u, m)))")
					inserted := a.Have(
						"adding the cut w meets the cut set with the half-plane of w",
						"∀y:(num → real). "+
							"    y ∈ plane_cuts(insert(w, T)) ⇔ y ∈ plane_cuts(T) ∧ w(0) * y(0) + w(1) * y(1) ≤ -w(2)",
						Simp(Fwd(PlaneCutsCoordinates), Fwd(set_basic.ForallInInsert)),
						BySets())
					face := a.Have(
						"which keeps exactly the points of the cut set where u takes its maximum",
						"∀y:(num → real). "+
							"    y ∈ plane_cuts(insert(w, T)) ⇔ y ∈ plane_cuts(T) ∧ «linear»(u, y) = «linear»(u, m)",
						Derive(func(b *Argument) {
							y := b.FixAs[Fun[Nat, Real]]("y")
							reverse := b.Have(
								"w holds at y exactly when u is at least its maximum there",
								"w(0) * y(0) + w(1) * y(1) ≤ -w(2) ⇔ «linear»(u, m) ≤ «linear»(u, y)",
								ByArith(wDef))
							b.Show(
								"a value at most the maximum and at least it is the maximum",
								By(
									inserted.At(y),
									reverse,
									top[1].At(y),
									real_construction.LessEqAntisym,
									real_order_ring.LessEqRefl))
						}))
					faceSet := a.TermAs[Set[Fun[Nat, Real]]]("plane_cuts(insert(w, T))")
					onFace := a.Have(
						"m lies on the face",
						"m ∈ plane_cuts(insert(w, T))",
						By(face.At(m), top[0]))
					compactFace := a.Have(
						"the face, a bounded cut set holding m, is compact and not empty",
						"compact_in(euclidean_topology(2), plane_cuts(insert(w, T))) ∧ plane_cuts(insert(w, T)) ≠ ∅",
						By(
							bounded,
							face,
							onFace,
							CutsClosed.At(a.TermAs[Set[Fun[Nat, Real]]]("insert(w, T)")),
							euclidean_topology.CompactIffClosedBounded.At(two, faceSet),
							set_basic.MemberNotEmpty.At(faceSet)))
					x, longest := a.ObtainAs[Fun[Nat, Real]](
						"the norm, continuous, attains its maximum on the face at a point x",
						"∃x:(num → real). "+
							"    x ∈ plane_cuts(insert(w, T)) ∧ "+
							"    (∀y:(num → real). y ∈ plane_cuts(insert(w, T)) ⇒ ‖y‖_2 ≤ ‖x‖_2)",
						By(
							compactFace,
							euclidean_topology.NormContinuous.At(two),
							real_valued.ContinuousCompactMaximum.At(
								plane,
								a.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). ‖y‖_2"),
								faceSet)),
						Named("x"))
					a.Take(x)
					a.Show(
						"x lies on the face, so it maximizes u, and no point where u is largest is longer",
						By(face.At(x), face, top[1], longest))
				})
			independent := ctx.Lemma(Statement{
				Binders: "∀T:set(num → real). ∀u x:(num → real).",
				Hypotheses: []string{
					"finite(T)",
					"x ∈ plane_cuts(T)",
					"∀y:(num → real). y ∈ plane_cuts(T) ⇒ «linear»(u, y) ≤ «linear»(u, x)",
					"∀y:(num → real). y ∈ plane_cuts(T) ∧ «linear»(u, y) = «linear»(u, x) ⇒ ‖y‖_2 ≤ ‖x‖_2",
				},
				Conclusion: "∃a b:(num → real). «tight»(T, a, x) ∧ «tight»(T, b, x) ∧ «det»(a, b) ≠ &0",
			},
				func(arg *Argument, T *Expr[Set[Fun[Nat, Real]]], u, x *Arrow[Nat, Real],
					finiteT, feasible, maximal, longest Fact) {
					two := arg.TermAs[Nat]("2")
					noPair := arg.SupposeNot()
					p, q, perpendicular := arg.Obtain2As[Real, Real](
						"the tight cuts, pairwise dependent, share a nonzero perpendicular direction (p, q)",
						"∃p q:real. (p ≠ &0 ∨ q ≠ &0) ∧ (∀a:(num → real). «tight»(T, a, x) ⇒ a(0) * p + a(1) * q = &0)",
						By(
							noPair,
							determinant.CommonPerpendicular.At(
								arg.TermAs[Set[Fun[Nat, Real]]]("{a:num → real | «tight»(T, a, x)}"))),
						Named("p", "q"))
					direction := arg.Conjuncts(
						perpendicular,
						"(p, q) is not zero",
						"(p, q) is perpendicular to every tight cut")
					_, radius := arg.ObtainAs[Real](
						"steps along (p, q) shorter than some radius r stay in the cut set",
						"∃r:real. &0 < r ∧ (∀t:real. |t| < r ⇒ «move»(x, p, q, t) ∈ plane_cuts(T))",
						By(finiteT, feasible, direction[1], At(smallSteps, T, x, p, q)),
						Named("r"))
					within := arg.Conjuncts(
						radius,
						"r is positive",
						"every step shorter than r stays in the cut set")
					t, tDef := arg.LetAs[Real]("t", "r / &2")
					short := arg.Have(
						"half the radius is a positive step shorter than r either way",
						"&0 < t ∧ |t| < r ∧ |-t| < r",
						ByArith(within[0], tDef))
					forward := arg.TermAs[Fun[Nat, Real]]("«move»(x, p, q, t)")
					backward := arg.TermAs[Fun[Nat, Real]]("«move»(x, p, q, -t)")
					both := arg.Have(
						"the steps x ± t·(p, q) stay in the cut set",
						"«move»(x, p, q, t) ∈ plane_cuts(T) ∧ «move»(x, p, q, -t) ∈ plane_cuts(T)",
						By(short, within[1].At(t), within[1].At(arg.TermAs[Real]("-t"))))
					onFace := arg.Have(
						"neither step raises u above its maximum, so neither lowers it",
						"«linear»(u, «move»(x, p, q, t)) = «linear»(u, x) ∧ "+
							"«linear»(u, «move»(x, p, q, -t)) = «linear»(u, x)",
						ByArith(both, maximal.At(forward), maximal.At(backward)))
					square := arg.Have(
						"a point no longer than x has squared length at most that of x",
						"∀y:(num → real). ‖y‖_2 ≤ ‖x‖_2 ⇒ «linear»(y, y) ≤ «linear»(x, x)",
						Derive(func(b *Argument) {
							y := b.FixAs[Fun[Nat, Real]]("y")
							shorter := b.Assume()
							yv := b.VecAt[Real](two, "y")
							xv := b.VecAt[Real](two, "x")
							b.Show(
								"square both nonnegative norms",
								ByArith(
									shorter,
									euclidean.NormNonneg.At(yv),
									euclidean.NormPow2.At(yv),
									euclidean.NormPow2.At(xv),
									PlaneDotCoordinates.At(y, y),
									PlaneDotCoordinates.At(x, x),
									real_order_ring.LessEqMul2.At(
										b.TermAs[Real]("‖y‖_2"),
										b.TermAs[Real]("‖x‖_2"),
										b.TermAs[Real]("‖y‖_2"),
										b.TermAs[Real]("‖x‖_2"))))
						}))
					lengths := arg.Have(
						"so neither step is longer than x",
						"«linear»(«move»(x, p, q, t), «move»(x, p, q, t)) ≤ «linear»(x, x) ∧ "+
							"«linear»(«move»(x, p, q, -t), «move»(x, p, q, -t)) ≤ «linear»(x, x)",
						By(
							both,
							onFace,
							longest.At(forward),
							longest.At(backward),
							square.At(forward),
							square.At(backward)))
					arg.Show(
						"yet their squared lengths add up to twice that of x plus twice that of the nonzero step",
						ByArith(lengths, short, direction[0]))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					T *Expr[Set[Fun[Nat, Real]]],
					u *Arrow[Nat, Real],
					finiteT, nonempty, bounded Fact,
				) {
					v, best := a.ObtainAs[Fun[Nat, Real]](
						"a point v of the cut set maximizes u, and no point where u is largest is longer",
						"∃v:(num → real). "+
							"    v ∈ plane_cuts(T) ∧ "+
							"    (∀y:(num → real). y ∈ plane_cuts(T) ⇒ «linear»(u, y) ≤ «linear»(u, v)) ∧ "+
							"    (∀y:(num → real). y ∈ plane_cuts(T) ∧ «linear»(u, y) = «linear»(u, v) ⇒ ‖y‖_2 ≤ ‖v‖_2)",
						By(nonempty, bounded, At(maximizer, T, u)),
						Named("v"))
					a.Take(v)
					a.Show(
						"two cuts with independent slopes are tight at v",
						By(finiteT, best, At(independent, T, u, v)))
				})
		}),
})}

// PlaneProjectionCuts — the shadow on the plane of a finite system of
// linear inequalities is a cut set: the plane vectors whose first two
// coordinates extend to a solution of the system are those meeting
// finitely many cuts. Eliminating the other coordinates leaves finitely
// many weightings of the rows, a point extends to a solution exactly when
// it meets every weighted inequality, and in the first two coordinates
// each weighted inequality is a cut.
var PlaneProjectionCuts = planeProjectionCutsThm{family.Add(registry.ProofEntry{
	Name: "PlaneProjectionCuts",
	Key:  "prop_488cf727ede9c6ed",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. ∀A:(num → num → real). ∀b:(num → real).",
		Hypotheses: []string{
			"2 ≤ n",
		},
		Conclusion: "∃C:set(num → real). " +
			"    finite(C) ∧ " +
			"    (∀x:(num → real). " +
			"        x ∈ plane_cuts(C) ⇔ " +
			"        vec⟨2⟩(&0, x) ∧ " +
			"        (∃y:(num → real). " +
			"            (∀j:num. j < 2 ⇒ y(j) = x(j)) ∧ (∀i:num. i < m ⇒ Σ_{j<n} A(i, j) * y(j) ≤ b(i))))",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λw:(num → real). λi:num. " +
				"    COND(i = 0, " +
				"        Σ_{k<m} w(k) * A(k, 0), " +
				"        COND(i = 1, Σ_{k<m} w(k) * A(k, 1), -(Σ_{k<m} w(k) * b(k))))"},
		},
	},
		func(a *Argument, m, n *Expr[Nat], A *Arrow2[Nat, Nat, Real], b *Arrow[Nat, Real], wide Fact) {
			W, projection := a.UnpackAs[Set[Fun[Nat, Real]]](
				GroupPremises(wide, FiniteProjection.At(m, n, a.TermAs[Nat]("2"), A, b)),
				"W")
			weights := a.Conjuncts(
				projection,
				"W is finite",
				"each weighting in W is nonnegative and cancels the coordinates beyond the plane",
				"a point meets every weighted inequality exactly when it extends to a solution")
			below := a.TermAs[Set[Nat]]("{k:num | k < m}")
			cuts := a.Have(
				"in the first two coordinates the weighted inequality of w is the cut «cut»(w)",
				"∀x w:(num → real). "+
					"    Σ_{k<m} w(k) * (Σ_{j<2} A(k, j) * x(j) - b(k)) ≤ &0 ⇔ "+
					"    «cut»(w, 0) * x(0) + «cut»(w, 1) * x(1) ≤ -«cut»(w, 2)",
				Derive(func(d *Argument) {
					d.FixAs[Fun[Nat, Real]]("x")
					d.FixAs[Fun[Nat, Real]]("w")
					termwise := d.Have(
						"each weighted row has two terms and an offset",
						"∀k:num. "+
							"    w(k) * (Σ_{j<2} A(k, j) * x(j) - b(k)) = "+
							"    w(k) * A(k, 0) * x(0) + w(k) * A(k, 1) * x(1) - w(k) * b(k)",
						Derive(func(e *Argument) {
							e.FixAs[Nat]("k")
							twoTerms := e.Have(
								"a sum over two indices has two terms",
								"Σ_{j<2} A(k, j) * x(j) = A(k, 0) * x(0) + A(k, 1) * x(1)",
								ByArith(real_sum.BelowClauses.At(e.TermAs[Fun[Nat, Real]]("λj:num. A(k, j) * x(j)"))))
							e.Show(
								"weight them and the offset",
								ByArith(twoTerms))
						}))
					expanded := d.Have(
						"so the weighted sum is the sum of the expanded rows",
						"Σ_{k<m} w(k) * (Σ_{j<2} A(k, j) * x(j) - b(k)) = "+
							"Σ_{k<m} (w(k) * A(k, 0) * x(0) + w(k) * A(k, 1) * x(1) - w(k) * b(k))",
						By(
							termwise,
							real_sum.CongruenceEverywhere.At(
								below,
								d.TermAs[Fun[Nat, Real]]("λk:num. w(k) * (Σ_{j<2} A(k, j) * x(j) - b(k))"),
								d.TermAs[Fun[Nat, Real]]("λk:num. w(k) * A(k, 0) * x(0) + w(k) * A(k, 1) * x(1) - w(k) * b(k)"))))
					collected := d.Have(
						"which collects into the two coefficients of the cut and its offset",
						"Σ_{k<m} w(k) * (Σ_{j<2} A(k, j) * x(j) - b(k)) = "+
							"(Σ_{k<m} w(k) * A(k, 0)) * x(0) + (Σ_{k<m} w(k) * A(k, 1)) * x(1) - Σ_{k<m} w(k) * b(k)",
						ByArith(
							expanded,
							num_segment.FiniteBelowStrict.At(m),
							real_sum.Add.At(
								d.TermAs[Fun[Nat, Real]]("λk:num. w(k) * A(k, 0) * x(0)"),
								d.TermAs[Fun[Nat, Real]]("λk:num. w(k) * A(k, 1) * x(1)"),
								below),
							real_sum.Sub.At(
								below,
								d.TermAs[Fun[Nat, Real]]("λk:num. w(k) * A(k, 0) * x(0) + w(k) * A(k, 1) * x(1)"),
								d.TermAs[Fun[Nat, Real]]("λk:num. w(k) * b(k)")),
							real_sum.ScalarRight.At(
								d.TermAs[Real]("x(0)"), d.TermAs[Fun[Nat, Real]]("λk:num. w(k) * A(k, 0)"), below),
							real_sum.ScalarRight.At(
								d.TermAs[Real]("x(1)"), d.TermAs[Fun[Nat, Real]]("λk:num. w(k) * A(k, 1)"), below)))
					d.Show(
						"move the weighted offset to the right",
						ByArith(collected))
				}))
			a.Take(a.TermAs[Set[Fun[Nat, Real]]]("image(«cut», W)"))
			finite := a.Have(
				"the cuts of the finitely many weightings are finitely many",
				"finite(image(«cut», W))",
				By(weights[0], finite_set.FiniteImage.At(a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«cut»"), W)))
			criterion := a.Have(
				"a plane vector meets these cuts exactly when it meets every weighted inequality",
				"∀x:(num → real). "+
					"    x ∈ plane_cuts(image(«cut», W)) ⇔ "+
					"    vec⟨2⟩(&0, x) ∧ "+
					"    (∃y:(num → real). "+
					"        (∀j:num. j < 2 ⇒ y(j) = x(j)) ∧ (∀i:num. i < m ⇒ Σ_{j<n} A(i, j) * y(j) ≤ b(i)))",
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Real]]("x")
					d.Show(
						"read the cut set in coordinates, one cut for each weighting",
						Simp(Fwd(PlaneCutsCoordinates), Fwd(set_image.ForallInImage)),
						By(weights[2].At(x), cuts.At(x)))
				}))
			a.Show(
				"so they cut out the shadow",
				By(finite, criterion))
		}),
})}

// PolygonPresentation — a polygon, the hull of finitely many points of the
// plane, is cut out by finitely many cuts; and a bounded nonempty set cut
// out by finitely many cuts is a polygon. For the first, list the points
// and ask for the plane points that are weighted averages of them: as a
// system of inequalities in the point and the weights, its shadow on the
// plane is a cut set (PlaneProjectionCuts), which holds the points and
// lies in their hull. For the second, every direction is maximized at a
// vertex (VertexMaximizes), where two independent cut lines cross, so the
// finitely many feasible crossings carry every support value of the cut
// set.
var PolygonPresentation = polygonPresentationThm{family.Add(registry.ProofEntry{
	Name: "PolygonPresentation",
	Key:  "prop_c8c31e7b473b1dc9",
	Reading: "Finite nonempty planar hulls have finite closed half-space descriptions. Every bounded " +
		"nonempty intersection of finitely many closed half-spaces has a finite vertex description.",
	Build: family.Sections(Statement{
		Binders: "∀S T:set(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ vec_plane",
			"finite(T)",
		},
		Conclusion: "(∃A:set(num → real). finite(A) ∧ plane_hull(S) = plane_cuts(A)) ∧ " +
			"(plane_cuts(T) ≠ ∅ ∧ (∃b:real. ∀x:(num → real). x ∈ plane_cuts(T) ⇒ ‖x‖_2 ≤ b) ⇒ " +
			"    ∃B:set(num → real). finite(B) ∧ B ≠ ∅ ∧ B ⊆ vec_plane ∧ plane_cuts(T) = plane_hull(B))",
		Abbrev: Abbrev{
			{Name: "linear", Text: "λa x:(num → real). a(0) * x(0) + a(1) * x(1)"},
			{Name: "tight", Text: "λC:set(num → real). λa x:(num → real). a ∈ C ∧ «linear»(a, x) = -a(2)"},
			{Name: "det", Text: "λa b:(num → real). a(0) * b(1) - a(1) * b(0)"},
			{Name: "crossing", Text: "λa b:(num → real). λi:num. " +
				"    COND(i = 0, " +
				"        ((-a(2)) * b(1) - a(1) * (-b(2))) / «det»(a, b), " +
				"        COND(i = 1, (a(0) * (-b(2)) - (-a(2)) * b(0)) / «det»(a, b), &0))"},
			{Name: "baseRow", Text: "λv:(num → num → real). λi j:num. " +
				"    COND(j < 2, COND(i = j, &1, &0), COND(i < 2, -v(j - 2, i), &1))"},
			{Name: "baseValue", Text: "λn:num. λv:(num → num → real). λy:(num → real). λi:num. " +
				"    COND(i < 2, y(i) - (Σ_{j<n} v(j, i) * y(j + 2)), Σ_{j<n} y(j + 2))"},
			{Name: "matrix", Text: "λv:(num → num → real). λi j:num. " +
				"    COND(i < 3, " +
				"        «baseRow»(v, i, j), " +
				"        COND(i < 6, -«baseRow»(v, i - 3, j), COND(j = i - 4, -&1, &0)))"},
			{Name: "bound", Text: "λi:num. COND(i = 2, &1, COND(i = 5, -&1, &0))"},
			{Name: "system", Text: "λn:num. λv:(num → num → real). λy:(num → real). ∀i:num. " +
				"    i < n + 6 ⇒ (Σ_{j<n + 2} «matrix»(v, i, j) * y(j)) ≤ «bound»(i)"},
			{Name: "simplex", Text: "λn:num. λv:(num → num → real). λy:(num → real). " +
				"    (∀i:num. i < n ⇒ &0 ≤ y(i + 2)) ∧ " +
				"    (Σ_{i<n} y(i + 2)) = &1 ∧ " +
				"    (∀k:num. k < 2 ⇒ (Σ_{i<n} v(i, k) * y(i + 2)) = y(k))"},
			{Name: "lift", Text: "λv:(num → num → real). λk j:num. " +
				"    COND(j < 2, v(k, j), COND(j = k + 2, &1, &0))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The system lists the points v(0), …, v(n − 1) and asks for y, its
			// first two coordinates a plane point and y(k + 2) the weight of
			// v(k). Rows 0 and 1, the coordinate rows, ask each plane
			// coordinate to be the weighted coordinate of the points, and row
			// 2, the mass row, asks the weights to total one: each is stated
			// as two inequalities, the row and its negative copy, rows 3 to
			// 5. Row k + 6 asks the weight of v(k) to be nonnegative.
			// «simplex» says the same as equations.
			baseRows := ctx.Lemma(Statement{
				Binders: "∀n i:num. ∀v:(num → num → real). ∀y:(num → real).",
				Hypotheses: []string{
					"i < 3",
				},
				Conclusion: "Σ_{j<n + 2} «baseRow»(v, i, j) * y(j) = «baseValue»(n, v, y, i)",
			},
				func(a *Argument, n, i *Expr[Nat], v *Arrow2[Nat, Nat, Real], y *Arrow[Nat, Real], base Fact) {
					below := a.TermAs[Set[Nat]]("{j:num | j < n}")
					peel := a.Have(
						"the sum splits into the two plane columns and the weight columns",
						"Σ_{j<n + 2} «baseRow»(v, i, j) * y(j) = "+
							"«baseRow»(v, i, 0) * y(0) + «baseRow»(v, i, 1) * y(1) + Σ_{j<n} «baseRow»(v, i, j + 2) * y(j + 2)",
						ByArith(
							real_sum.SumBelowPeelFirst.At(
								a.TermAs[Nat]("n + 1"),
								a.TermAs[Fun[Nat, Real]]("λj:num. «baseRow»(v, i, j) * y(j)")),
							real_sum.SumBelowPeelFirst.At(
								n,
								a.TermAs[Fun[Nat, Real]]("λj:num. «baseRow»(v, i, j + 1) * y(j + 1)"))))
					a.Cases(a.TermAs[Bool]("i < 2"))
					a.When(
						"a coordinate row takes the weighted coordinate from the plane coordinate",
						func(b *Argument, coordinate Fact) {
							coefficients := b.Have(
								"its weight columns carry the generators' coordinates, negated",
								"∀j:num. «baseRow»(v, i, j + 2) * y(j + 2) = -(v(j, i) * y(j + 2))",
								ByArith(coordinate))
							tail := b.Have(
								"so its weight columns sum to minus the weighted coordinate",
								"Σ_{j<n} «baseRow»(v, i, j + 2) * y(j + 2) = -Σ_{j<n} v(j, i) * y(j + 2)",
								By(
									coefficients,
									real_sum.CongruenceEverywhere.At(
										below,
										b.TermAs[Fun[Nat, Real]]("λj:num. «baseRow»(v, i, j + 2) * y(j + 2)"),
										b.TermAs[Fun[Nat, Real]]("λj:num. -(v(j, i) * y(j + 2))")),
									real_sum.Neg.At(b.TermAs[Fun[Nat, Real]]("λj:num. v(j, i) * y(j + 2)"), below)))
							b.Show(
								"and its plane columns pick out the coordinate y(i)",
								ByArith(coordinate, tail, peel))
						})
					a.Otherwise(
						"the mass row adds the weights",
						func(b *Argument, mass Fact) {
							coefficients := b.Have(
								"its weight columns all carry one",
								"∀j:num. «baseRow»(v, i, j + 2) * y(j + 2) = y(j + 2)",
								ByArith(mass))
							tail := b.Have(
								"so its weight columns sum to the total weight",
								"Σ_{j<n} «baseRow»(v, i, j + 2) * y(j + 2) = Σ_{j<n} y(j + 2)",
								By(
									coefficients,
									real_sum.CongruenceEverywhere.At(
										below,
										b.TermAs[Fun[Nat, Real]]("λj:num. «baseRow»(v, i, j + 2) * y(j + 2)"),
										b.TermAs[Fun[Nat, Real]]("λj:num. y(j + 2)"))))
							b.Show(
								"and its plane columns carry zero",
								ByArith(mass, base, tail, peel))
						})
				})
			signedRows := ctx.Lemma(Statement{
				Binders: "∀n i:num. ∀v:(num → num → real). ∀y:(num → real).",
				Hypotheses: []string{
					"i < 3",
				},
				Conclusion: "Σ_{j<n + 2} «matrix»(v, i, j) * y(j) = «baseValue»(n, v, y, i) ∧ " +
					"Σ_{j<n + 2} «matrix»(v, i + 3, j) * y(j) = -«baseValue»(n, v, y, i)",
			},
				func(a *Argument, n, i *Expr[Nat], v *Arrow2[Nat, Nat, Real], y *Arrow[Nat, Real], base Fact) {
					columns := a.TermAs[Set[Nat]]("{j:num | j < n + 2}")
					signed := a.Have(
						"row i of the system is the base row, and row i + 3 its negative",
						"∀j:num. "+
							"    «matrix»(v, i, j) * y(j) = «baseRow»(v, i, j) * y(j) ∧ "+
							"    «matrix»(v, i + 3, j) * y(j) = -(«baseRow»(v, i, j) * y(j))",
						ByArith(base))
					a.Show(
						"so their sums are the base value and its negative",
						By(
							signed,
							base,
							real_sum.CongruenceEverywhere.At(
								columns,
								a.TermAs[Fun[Nat, Real]]("λj:num. «matrix»(v, i, j) * y(j)"),
								a.TermAs[Fun[Nat, Real]]("λj:num. «baseRow»(v, i, j) * y(j)")),
							real_sum.CongruenceEverywhere.At(
								columns,
								a.TermAs[Fun[Nat, Real]]("λj:num. «matrix»(v, i + 3, j) * y(j)"),
								a.TermAs[Fun[Nat, Real]]("λj:num. -(«baseRow»(v, i, j) * y(j))")),
							real_sum.Neg.At(a.TermAs[Fun[Nat, Real]]("λj:num. «baseRow»(v, i, j) * y(j)"), columns),
							At(baseRows, n, i, v, y)))
				})
			weightRows := ctx.Lemma(Statement{
				Binders: "∀n i:num. ∀v:(num → num → real). ∀y:(num → real).",
				Hypotheses: []string{
					"i < n",
				},
				Conclusion: "Σ_{j<n + 2} «matrix»(v, i + 6, j) * y(j) = -y(i + 2)",
			},
				func(a *Argument, n, i *Expr[Nat], v *Arrow2[Nat, Nat, Real], y *Arrow[Nat, Real], weight Fact) {
					columns := a.TermAs[Set[Nat]]("{j:num | j < n + 2}")
					column := a.TermAs[Nat]("i + 2")
					single := a.Have(
						"row i + 6 reads the weight y(i + 2) alone, negated",
						"∀j:num. «matrix»(v, i + 6, j) * y(j) = COND(j = i + 2, -y(i + 2), &0)",
						ByArith())
					shifted := a.Have(
						"the weight's column i + 2 is below n + 2",
						"i + 2 < n + 2",
						ByArith(weight))
					inRange := a.Have(
						"so it is one of the system's columns",
						"i + 2 ∈ {j:num | j < n + 2}",
						BySets(shifted))
					a.Show(
						"so the row sums to the negated weight",
						By(
							single,
							inRange,
							real_sum.CongruenceEverywhere.At(
								columns,
								a.TermAs[Fun[Nat, Real]]("λj:num. «matrix»(v, i + 6, j) * y(j)"),
								a.TermAs[Fun[Nat, Real]]("λj:num. COND(j = i + 2, -y(i + 2), &0)")),
							real_sum.Delta.At(a.TermAs[Real]("-y(i + 2)"), columns, column)))
				})
			barycentric := ctx.Lemma(
				"∀n:num. ∀v:(num → num → real). ∀y:(num → real). «system»(n, v, y) ⇔ «simplex»(n, v, y)",
				func(a *Argument, n *Expr[Nat], v *Arrow2[Nat, Nat, Real], y *Arrow[Nat, Real]) {
					a.Iff()
					a.Forward(
						"the paired rows fix the base values, and the weight rows make the weights nonnegative",
						func(b *Argument, rows Fact) {
							base := b.Have(
								"each base value is its bound, the row and its negative copy bounding it both ways",
								"∀i:num. i < 3 ⇒ «baseValue»(n, v, y, i) = «bound»(i)",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									baseRow := d.Assume()
									paired := d.Have(
										"rows i and i + 3 are rows of the system, with opposite bounds",
										"i < n + 6 ∧ i + 3 < n + 6 ∧ «bound»(i + 3) = -«bound»(i)",
										ByArith(baseRow))
									d.Show(
										"so they squeeze the base value",
										ByArith(rows.At(i), rows.At(d.TermAs[Nat]("i + 3")), baseRow, paired, At(signedRows, n, i, v, y)))
								}))
							weights := b.Have(
								"each weight is nonnegative, row i + 6 bounding its negative by zero",
								"∀i:num. i < n ⇒ &0 ≤ y(i + 2)",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									weight := d.Assume()
									d.Show(
										"row i + 6 is minus the weight",
										ByArith(rows.At(d.TermAs[Nat]("i + 6")), weight, At(weightRows, n, i, v, y)))
								}))
							averages := b.Have(
								"the two coordinate rows make each plane coordinate the weighted coordinate",
								"∀k:num. k < 2 ⇒ Σ_{i<n} v(i, k) * y(i + 2) = y(k)",
								Derive(func(d *Argument) {
									k := d.FixAs[Nat]("k")
									coordinate := d.Assume()
									d.Show(
										"the base value of row k is zero",
										ByArith(base.At(k), coordinate))
								}))
							total := b.Have(
								"and the mass row makes the weights total one",
								"Σ_{i<n} y(i + 2) = &1",
								ByArith(base.At(b.TermAs[Nat]("2"))))
							b.Show(
								"so y is a weighting of the generators averaging to its plane point",
								By(weights, total, averages))
						})
					a.Backward(
						"a weighting of the generators averaging to the plane point meets every row",
						func(b *Argument, simplex Fact) {
							parts := b.Conjuncts(
								simplex,
								"the weights are nonnegative",
								"they total one",
								"they average the generators' coordinates to the plane coordinates")
							base := b.Have(
								"each base value is its bound",
								"∀i:num. i < 3 ⇒ «baseValue»(n, v, y, i) = «bound»(i)",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									baseRow := d.Assume()
									d.Cases(d.TermAs[Bool]("i < 2"))
									d.When(
										"a coordinate row's value is zero, the weighted coordinate being the plane coordinate",
										func(e *Argument, coordinate Fact) {
											e.Show(
												"the coordinate equation at i",
												ByArith(parts[2].At(i), coordinate, baseRow))
										})
									d.Otherwise(
										"the mass row's value is the total weight, one",
										func(e *Argument, mass Fact) {
											e.Show(
												"the total weight",
												ByArith(mass, baseRow, parts[1]))
										})
								}))
							b.Show(
								"every row of the system holds",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									row := d.Assume()
									d.Cases(d.TermAs[Bool]("i < 3"))
									d.When(
										"a base row holds with equality",
										func(e *Argument, positive Fact) {
											e.Show(
												"its sum is the base value, which is its bound",
												By(base.At(i), positive, At(signedRows, n, i, v, y), real_order_ring.LessEqRefl))
										})
									d.Otherwise(
										"the later rows are the negative copies and the weight rows",
										func(e *Argument, later Fact) {
											e.Cases(e.TermAs[Bool]("i < 6"))
											e.When(
												"a negative copy holds with equality",
												func(f *Argument, negative Fact) {
													copied := f.TermAs[Nat]("i - 3")
													index := f.Have(
														"it copies base row i − 3",
														"i - 3 + 3 = i ∧ i - 3 < 3",
														ByArith(later, negative))
													f.Show(
														"its sum is minus the base value, which is the bound of row i",
														ByArith(base.At(copied), index, later, negative, At(signedRows, n, copied, v, y)))
												})
											e.Otherwise(
												"a weight row holds since the weight is nonnegative",
												func(f *Argument, weightRow Fact) {
													weight := f.TermAs[Nat]("i - 6")
													index := f.Have(
														"it reads weight i − 6, with bound zero",
														"i - 6 + 6 = i ∧ i - 6 < n ∧ «bound»(i) = &0",
														ByArith(weightRow, row))
													value := f.Have(
														"its sum is minus that weight",
														"Σ_{j<n + 2} «matrix»(v, i, j) * y(j) = -y(i - 6 + 2)",
														By(index, At(weightRows, n, weight, v, y)))
													f.Show(
														"which is at most zero",
														ByArith(parts[0].At(weight), value, index))
												})
										})
								}))
						})
				})
			generatorLift := ctx.Lemma(Statement{
				Binders: "∀n k:num. ∀v:(num → num → real).",
				Hypotheses: []string{
					"k < n",
				},
				Conclusion: "«simplex»(n, v, λj:num. «lift»(v, k, j)) ∧ " +
					"(∀j:num. j < 2 ⇒ «lift»(v, k, j) = v(k, j))",
			},
				func(a *Argument, n, k *Expr[Nat], v *Arrow2[Nat, Nat, Real], listed Fact) {
					below := a.TermAs[Set[Nat]]("{i:num | i < n}")
					inRange := a.Have(
						"k is a weight index",
						"k ∈ {i:num | i < n}",
						BySets(listed))
					indicator := a.Have(
						"the weights of the lift are the indicator weights of k",
						"∀i:num. «lift»(v, k, i + 2) = COND(i = k, &1, &0)",
						ByArith())
					total := a.Have(
						"so they total one",
						"Σ_{i<n} «lift»(v, k, i + 2) = &1",
						By(
							indicator,
							inRange,
							real_sum.CongruenceEverywhere.At(
								below,
								a.TermAs[Fun[Nat, Real]]("λi:num. «lift»(v, k, i + 2)"),
								a.TermAs[Fun[Nat, Real]]("λi:num. COND(i = k, &1, &0)")),
							real_sum.Delta.At(a.TermAs[Real]("&1"), below, k)))
					averages := a.Have(
						"and average the generators to v(k)",
						"∀l:num. l < 2 ⇒ Σ_{i<n} v(i, l) * «lift»(v, k, i + 2) = «lift»(v, k, l)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("l")
							coordinate := b.Assume()
							single := b.Have(
								"only the term at k survives",
								"∀i:num. v(i, l) * «lift»(v, k, i + 2) = COND(i = k, v(k, l), &0)",
								ByArith())
							b.Show(
								"and it is coordinate l of v(k), which the lift starts with",
								By(
									single,
									coordinate,
									inRange,
									real_sum.CongruenceEverywhere.At(
										below,
										b.TermAs[Fun[Nat, Real]]("λi:num. v(i, l) * «lift»(v, k, i + 2)"),
										b.TermAs[Fun[Nat, Real]]("λi:num. COND(i = k, v(k, l), &0)")),
									real_sum.Delta.At(b.TermAs[Real]("v(k, l)"), below, k)))
						}))
					nonnegative := a.Have(
						"the indicator weights are nonnegative",
						"∀i:num. i < n ⇒ &0 ≤ «lift»(v, k, i + 2)",
						ByArith())
					starts := a.Have(
						"and the lift starts with the two coordinates of v(k)",
						"∀j:num. j < 2 ⇒ «lift»(v, k, j) = v(k, j)",
						ByArith())
					a.Show(
						"so the lift is a weighting averaging to v(k), and starts with v(k)",
						By(nonnegative, total, averages, starts))
				})
			polygonCuts := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real).",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
					"S ⊆ vec_plane",
				},
				Conclusion: "∃C:set(num → real). finite(C) ∧ plane_hull(S) = plane_cuts(C)",
			},
				func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], finiteS, nonemptyS, planarS Fact) {
					v, listing := a.UnpackAs[Fun2[Nat, Nat, Real]](
						GroupPremises(finiteS, num_segment.FiniteEnumeration.At(S)),
						"v")
					lists := a.Conjuncts(
						listing,
						"v lists points of S below card(S)",
						"every point of S is listed below card(S)",
						"v lists no point twice")
					count := a.TermAs[Nat]("card(S)")
					columns := a.Have(
						"the system keeps the two plane coordinates",
						"2 ≤ card(S) + 2",
						ByArith())
					C, shadow := a.UnpackAs[Set[Fun[Nat, Real]]](
						GroupPremises(
							columns,
							PlaneProjectionCuts.At(
								a.TermAs[Nat]("card(S) + 6"),
								a.TermAs[Nat]("card(S) + 2"),
								a.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. «matrix»(v, i, j)"),
								a.TermAs[Fun[Nat, Real]]("«bound»"))),
						"C")
					projection := a.Conjuncts(
						shadow,
						"C is finite",
						"a point lies in the cut set of C exactly when it is a plane vector extending to a solution")
					generators := a.Have(
						"the cut set of C holds every point of S",
						"S ⊆ plane_cuts(C)",
						Unfold(set_basic.SubsetDef),
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							xIn := b.Assume()
							k, index := b.ObtainAs[Nat](
								"x is listed at some index k",
								"∃k:num. k < card(S) ∧ v(k) = x",
								By(xIn, lists[1].At(x)),
								Named("k"))
							planar := b.Have(
								"x is a plane vector",
								"vec⟨2⟩(&0, x)",
								BySets(xIn, planarS))
							lift := b.Have(
								"its indicator weighting extends it to a solution",
								"∃y:(num → real). (∀j:num. j < 2 ⇒ y(j) = x(j)) ∧ «system»(card(S), v, y)",
								Derive(func(d *Argument) {
									weighting := d.TermAs[Fun[Nat, Real]]("λj:num. «lift»(v, k, j)")
									d.Take(weighting)
									d.Show(
										"the indicator weighting of k is a weighting averaging to v(k)",
										By(index, At(generatorLift, count, k, v), At(barycentric, count, v, weighting)))
								}))
							b.Show(
								"so x lies in the cut set",
								By(lift, planar, projection[1].At(x)))
						}))
					averages := a.Have(
						"the cut set of C lies in the hull of S",
						"plane_cuts(C) ⊆ plane_hull(S)",
						Unfold(set_basic.SubsetDef),
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							xIn := b.Assume()
							extends := b.Conjuncts(
								b.Have(
									"x is a plane vector extending to a solution",
									"vec⟨2⟩(&0, x) ∧ (∃y:(num → real). (∀j:num. j < 2 ⇒ y(j) = x(j)) ∧ «system»(card(S), v, y))",
									By(xIn, projection[1].At(x))),
								"x is a plane vector",
								"x extends to a solution")
							y, solution := b.UnpackAs[Fun[Nat, Real]](extends[1], "y")
							parts := b.Conjuncts(
								solution,
								"y extends x",
								"y solves the system")
							weighting := b.Conjuncts(
								b.Have(
									"so y weights the listed points to average them to its plane point",
									"«simplex»(card(S), v, y)",
									By(parts[1], At(barycentric, count, v, y))),
								"its weights are nonnegative",
								"they total one",
								"they average the generators to the first two coordinates of y")
							points := b.Have(
								"each listed point lies in S and carries a nonnegative weight",
								"∀k:num. k < card(S) ⇒ v(k) ∈ S ∧ &0 ≤ y(k + 2)",
								By(lists[0], weighting[0]))
							balance := b.Have(
								"the weights are positive in total and average the listed points to x",
								"&0 < Σ_{k<card(S)} y(k + 2) ∧ "+
									"(Σ_{k<card(S)} y(k + 2)) * x(0) = Σ_{k<card(S)} y(k + 2) * v(k, 0) ∧ "+
									"(Σ_{k<card(S)} y(k + 2)) * x(1) = Σ_{k<card(S)} y(k + 2) * v(k, 1)",
								ByArith(
									weighting[1],
									weighting[2].At(b.TermAs[Nat]("0")),
									weighting[2].At(b.TermAs[Nat]("1")),
									parts[0].At(b.TermAs[Nat]("0")),
									parts[0].At(b.TermAs[Nat]("1"))))
							b.Show(
								"a weighted average of points of S lies in its hull",
								By(
									finiteS,
									points,
									balance,
									extends[0],
									HullHoldsAverage.At(S, count, b.TermAs[Fun[Nat, Real]]("λk:num. y(k + 2)"), v, x)))
						}))
					a.Take(C)
					a.Show(
						"the hull of S and the cut set of C hold each other",
						By(
							projection[0],
							generators,
							averages,
							GroupPremises(nonemptyS, generators, HullInsideCuts.At(S, C)),
							set_order.SubsetAntisym.At(
								a.TermAs[Set[Fun[Nat, Real]]]("plane_hull(S)"),
								a.TermAs[Set[Fun[Nat, Real]]]("plane_cuts(C)"))))
				})
			cutsPolygon := ctx.Lemma(Statement{
				Binders: "∀T:set(num → real).",
				Hypotheses: []string{
					"finite(T)",
					"plane_cuts(T) ≠ ∅",
					"∃b:real. ∀x:(num → real). x ∈ plane_cuts(T) ⇒ ‖x‖_2 ≤ b",
				},
				Conclusion: "∃B:set(num → real). finite(B) ∧ B ≠ ∅ ∧ B ⊆ vec_plane ∧ plane_cuts(T) = plane_hull(B)",
			},
				func(arg *Argument, T *Expr[Set[Fun[Nat, Real]]], finiteT, nonempty, bounded Fact) {
					two := arg.TermAs[Nat]("2")
					products := arg.TermAs[Set[Prod[Fun[Nat, Real], Fun[Nat, Real]]]]("set_cross(T, T)")
					crossing := arg.TermAs[Fun2[Prod[Fun[Nat, Real], Fun[Nat, Real]], Nat, Real]](
						"λp:prod(num → real, num → real). «crossing»(fst(p), snd(p))")
					crossings := arg.TermAs[Set[Fun[Nat, Real]]](
						"image(λp:prod(num → real, num → real). «crossing»(fst(p), snd(p)), set_cross(T, T))")
					B, BDef := arg.LetAs[Set[Fun[Nat, Real]]](
						"B",
						"plane_cuts(T) ∩ "+
							"image(λp:prod(num → real, num → real). «crossing»(fst(p), snd(p)), set_cross(T, T))")
					vertices := arg.Have(
						"a point of the cut set at which two independent cuts are tight lies in B",
						Statement{
							Binders: "∀x a b:(num → real).",
							Hypotheses: []string{
								"x ∈ plane_cuts(T)",
								"«tight»(T, a, x) ∧ «tight»(T, b, x) ∧ «det»(a, b) ≠ &0",
							},
							Conclusion: "x ∈ B",
						},
						Derive(func(d *Argument) {
							x := d.FixAs[Fun[Nat, Real]]("x")
							a := d.FixAs[Fun[Nat, Real]]("a")
							b := d.FixAs[Fun[Nat, Real]]("b")
							vertex := d.Assume()
							given := d.Conjuncts(
								vertex,
								"x lies in the cut set",
								"a is a cut of T",
								"a is tight at x",
								"b is a cut of T",
								"b is tight at x",
								"a and b have independent slopes")
							planarX := d.Have(
								"x is a plane vector",
								"vec⟨2⟩(&0, x)",
								By(given[0], PlaneCutsCoordinates.At(T, x)))
							cramer := d.Have(
								"by Cramer's rule x has the coordinates of the crossing of the two cut lines",
								"∀i:num. i < 2 ⇒ x(i) = «crossing»(a, b, i)",
								ByArith(
									GroupPremises(
										given[2],
										given[4],
										given[5],
										determinant.PlaneCramer.At(a, b, x, d.TermAs[Real]("-a(2)"), d.TermAs[Real]("-b(2)")))))
							planar := d.Have(
								"the crossing is a plane vector",
								"vec⟨2⟩(&0, «crossing»(a, b))",
								ByArith(vec_space.VecDef))
							equal := d.Have(
								"so x is the crossing",
								"x = «crossing»(a, b)",
								By(
									cramer,
									vec_space.Extensionality.At(
										d.TermAs[Real]("&0"),
										proof.Inhabit(d.VecAt[Real](two, "x"), planarX),
										proof.Inhabit(d.VecAt[Real](two, "«crossing»(a, b)"), planar))))
							pair := d.Have(
								"the crossing of a and b is the crossing of the pair (a, b) of cuts of T",
								"«crossing»(a, b) ∈ "+
									"image(λp:prod(num → real, num → real). «crossing»(fst(p), snd(p)), set_cross(T, T))",
								Simp(Fwd(set_basic.InImage)),
								Derive(func(e *Argument) {
									e.Take(e.TermAs[Prod[Fun[Nat, Real], Fun[Nat, Real]]]("(a, b)"))
									e.Show(
										"a and b are cuts of T",
										Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(set_product.InCross)),
										By(given[1], given[3]))
								}))
							d.Show(
								"so x lies in B",
								By(BDef, given[0], equal, pair, set_basic.InInter))
						}))
					attained := arg.Have(
						"every direction attains its maximum over the cut set at a point of B",
						"∀u:(num → real). ∃w:(num → real). "+
							"    w ∈ B ∧ (∀x:(num → real). x ∈ plane_cuts(T) ⇒ «linear»(u, x) ≤ «linear»(u, w))",
						Derive(func(d *Argument) {
							u := d.FixAs[Fun[Nat, Real]]("u")
							d.Show(
								"at a vertex, which lies in B",
								By(finiteT, nonempty, bounded, VertexMaximizes.At(T, u), vertices))
						}))
					inside := arg.Have(
						"B lies in the cut set and among the crossings",
						"B ⊆ plane_cuts(T) ∧ "+
							"B ⊆ image(λp:prod(num → real, num → real). «crossing»(fst(p), snd(p)), set_cross(T, T))",
						BySets(BDef))
					planarB := arg.Have(
						"so B lies in the plane",
						"B ⊆ vec_plane",
						BySets(inside, PlaneCutsCoordinates, euclidean.VecPlaneDef))
					finiteB := arg.Have(
						"B is finite, its points being crossings of pairs of the finitely many cuts",
						"finite(B)",
						By(
							inside,
							finiteT,
							finite_set.FiniteProduct.At(T, T),
							finite_set.FiniteImage.At(crossing, products),
							finite_set.FiniteSubset.At(B, crossings)))
					nonemptyB := arg.Have(
						"B is not empty, holding a maximizer of the zero direction",
						"B ≠ ∅",
						By(attained.At(arg.TermAs[Fun[Nat, Real]]("λi:num. &0")), set_basic.MemberNotEmpty.At(B)))
					hull := arg.Have(
						"the cut set lies in the hull of B",
						"plane_cuts(T) ⊆ plane_hull(B)",
						Unfold(set_basic.SubsetDef),
						Derive(func(d *Argument) {
							x := d.FixAs[Fun[Nat, Real]]("x")
							xIn := d.Assume()
							below := d.Have(
								"in every plane direction x is below the support of B",
								"∀u:(num → real). vec⟨2⟩(&0, u) ⇒ dot⟨2⟩(real_add, real_mul, x, u) ≤ plane_support(B, u)",
								Derive(func(e *Argument) {
									u := e.FixAs[Fun[Nat, Real]]("u")
									e.Assume()
									w, best := e.UnpackAs[Fun[Nat, Real]](attained.At(u), "w")
									parts := e.Conjuncts(
										best,
										"w lies in B",
										"w maximizes u over the cut set")
									e.Show(
										"x is below the maximizer w of u, and w below the support of B",
										ByArith(
											parts[1].At(x),
											xIn,
											PlaneDotCoordinates.At(x, u),
											PlaneDotCoordinates.At(w, u),
											GroupPremises(finiteB, parts[0], PointBelowSupport.At(B, w, u))))
								}))
							planarX := d.Have(
								"x is a plane vector",
								"vec⟨2⟩(&0, x)",
								By(xIn, PlaneCutsCoordinates.At(T, x)))
							d.Show(
								"so x lies in the hull of B",
								Unfold(PlaneHullDef),
								BySets(planarX, below))
						}))
					arg.Take(B)
					arg.Show(
						"B is a finite nonempty plane set whose hull is the cut set",
						By(
							finiteB,
							nonemptyB,
							planarB,
							hull,
							GroupPremises(nonemptyB, inside, HullInsideCuts.At(B, T)),
							set_order.SubsetAntisym.At(
								arg.TermAs[Set[Fun[Nat, Real]]]("plane_cuts(T)"),
								arg.TermAs[Set[Fun[Nat, Real]]]("plane_hull(B)"))))
				})
			return ctx.Theorem(headline,
				func(a *Argument, S, T *Expr[Set[Fun[Nat, Real]]], finiteS, nonemptyS, planarS, finiteT Fact) {
					a.Show(
						"a polygon is a finite cut set, and a bounded nonempty finite cut set is a polygon",
						By(finiteS, nonemptyS, planarS, finiteT, At(polygonCuts, S), At(cutsPolygon, T)))
				})
		}),
})}
