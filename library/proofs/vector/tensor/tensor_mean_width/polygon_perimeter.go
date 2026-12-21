package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/polar_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_ordered_instance"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvexPolygonPerimeter — a finite nonempty set of the plane has a cyclic normal fan, and when
// it is symmetric through the origin its support function is a sum of absolute values of linear
// forms: the angles at which two vertices tie cut the turn into arcs, each supported throughout
// by the vertex that wins at its midpoint; for a symmetric set the projected jumps at the seams
// fall exactly between two opposite arcs, so their absolute values telescope to four times the
// support, which the quarter-edges of the fan express.
var ConvexPolygonPerimeter = convexPolygonPerimeterThm{family.Add(registry.ProofEntry{
	Name: "ConvexPolygonPerimeter",
	Key:  "prop_a08c292809bbc5cb",
	Reading: "Only the first two coordinates of the points enter the support, so the " +
		"set need not lie in the plane. A finite nonempty set admits a cyclic normal " +
		"fan; when it is symmetric through the origin, its support function is the sum " +
		"of the absolute values of the linear forms given by the quarter-edges of the fan.",
	Build: family.Sections(Statement{
		Binders: "∀S:set(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "(∃n:num. ∃a:(num → real). ∃v:(num → num → real). polygon_fan(S, n, a, v)) ∧ " +
			"((∀x:(num → real). x ∈ S ⇒ (λi:num. -x(i)) ∈ S) ⇒ " +
			"    ∃m:num. ∃w:(num → num → real). " +
			"        (∀i:num. i < m ⇒ vec⟨2⟩(real_of_num(0), w(i))) ∧ " +
			"        (∀u:(num → real). " +
			"            vec⟨2⟩(real_of_num(0), u) ⇒ " +
			"            plane_support(S, u) = Σ_{i<m} |dot⟨2⟩(real_add, real_mul, w(i), u)|))",
		Abbrev: Abbrev{
			{Name: "projection", Text: "λu:(num → real). λt:real. u(0) * cos(t) + u(1) * sin(t)"},
			{Name: "angularSupport", Text: "λS:set(num → real). λt:real. plane_support(S, polar_direction(t))"},
			{Name: "tieFiber", Text: "λz:prod(real, real). " +
				"    {t:real | " +
				"        &0 < t ∧ " +
				"        t < &2 * π ∧ " +
				"        (fst(z) ≠ &0 ∨ snd(z) ≠ &0) ∧ " +
				"        fst(z) * cos(t) + snd(z) * sin(t) = &0}"},
			{Name: "vertexDifference", Text: "λp:prod(num → real, num → real). " +
				"    (fst(p)(0) - snd(p)(0), fst(p)(1) - snd(p)(1))"},
			{Name: "fanData", Text: "λS:set(num → real). λn:num. λa:(num → real). λv:(num → num → real). " +
				"    0 < n ∧ " +
				"    a(0) = &0 ∧ " +
				"    a(n) = &2 * π ∧ " +
				"    v(n) = v(0) ∧ " +
				"    (∀i j:num. i < j ∧ j ≤ n ⇒ a(i) < a(j)) ∧ " +
				"    (∀i:num. " +
				"        i < n ⇒ " +
				"        v(i) ∈ S ∧ " +
				"        (∀t:real. a(i) ≤ t ∧ t ≤ a(i + 1) ⇒ «angularSupport»(S, t) = «projection»(v(i), t)))"},
			{Name: "variationPrimitive", Text: "λf:(num → real). λj k i:num. " +
				"    f(i) - &2 * f(COND(i ≤ j, j, COND(k ≤ i, k, i)))"},
			{Name: "originSymmetric", Text: "λS:set(num → real). ∀x:(num → real). x ∈ S ⇒ (λi:num. -x(i)) ∈ S"},
			{Name: "planeCoordinates", Text: "λp q:real. λi:num. COND(i = 0, p, COND(i = 1, q, &0))"},
			{Name: "seamWeight", Text: "λv:(num → num → real). λi:num. " +
				"    «planeCoordinates»((v(i + 1, 0) - v(i, 0)) / &4, (v(i + 1, 1) - v(i, 1)) / &4)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The cuts: the angles at which two vertices in different planar positions project
			// equally are finitely many, and together with both ends of the turn they cut it into arcs.
			finiteFiber := ctx.Lemma(
				"∀z:prod(real, real). finite(«tieFiber»(z))",
				func(a *Argument, z *Expr[Prod[Real, Real]]) {
					zeros := a.TermAs[Set[Real]](
						"{t:real | &0 < t ∧ t < &2 * π ∧ fst(z) * cos(t) + snd(z) * sin(t) = &0}")
					a.Cases(a.TermAs[Bool]("fst(z) ≠ &0 ∨ snd(z) ≠ &0"))
					a.When(
						"a nonzero pair has finitely many zeros, and its fiber is among them",
						func(b *Argument, nonzero Fact) {
							within := b.Have(
								"the fiber lies among the zeros of the form",
								"«tieFiber»(z) ⊆ {t:real | &0 < t ∧ t < &2 * π ∧ fst(z) * cos(t) + snd(z) * sin(t) = &0}",
								BySets())
							b.Show(
								"a subset of a finite set is finite",
								By(
									within,
									nonzero,
									real_trigonometry.TrigFormZerosFinite.At(b.TermAs[Real]("fst(z)"), b.TermAs[Real]("snd(z)")),
									finite_set.FiniteSubset.At(b.TermAs[Set[Real]]("«tieFiber»(z)"), zeros)))
						})
					a.Otherwise(
						"the zero pair has an empty fiber",
						func(b *Argument, zero Fact) {
							empty := b.Have(
								"no angle is a proper zero of the zero pair",
								"«tieFiber»(z) = ∅",
								BySets(zero))
							b.Show(
								"the empty set is finite",
								By(empty, finite_set.FiniteRules.Inst[Real]()))
						})
				})
			tieUnion := ctx.Lemma(Statement{
				Binders:    "∀P:set(prod(real, real)).",
				Hypotheses: []string{"finite(P)"},
				Conclusion: "∃T:set(real). " +
					"    finite(T) ∧ (∀t:real. t ∈ T ⇔ ∃z:prod(real, real). z ∈ P ∧ t ∈ «tieFiber»(z))",
			}, func(a *Argument, P *Expr[Set[Prod[Real, Real]]], finite Fact) {
				fiber := a.TermAs[Fun[Prod[Real, Real], Set[Real]]]("«tieFiber»")
				fibers, fibersDef := a.LetAs[Set[Set[Real]]]("F", "image(«tieFiber», P)")
				finiteFamily := a.Have(
					"finitely many coefficient pairs give finitely many fibers",
					"finite(F)",
					fibersDef.Rw(),
					By(finite, finite_set.FiniteImage.At(fiber, P)))
				eachFinite := a.Have(
					"each fiber of the family is finite",
					"∀U:set(real). U ∈ F ⇒ finite(U)",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[Real]]("U")
						inFamily := b.Assume()
						z, fiberOfZ := b.ObtainAs[Prod[Real, Real]](
							"read the fiber's coefficient pair off the image",
							"∃z:prod(real, real). U = «tieFiber»(z) ∧ z ∈ P",
							By(inFamily, fibersDef, set_basic.InImage.At(fiber, P, U)))
						b.Show(
							"the fiber at that pair is finite",
							By(fiberOfZ, At(finiteFiber, z)))
					}))
				a.Take(a.TermAs[Set[Real]]("⋃F"))
				a.Show(
					"the union of the fibers collects exactly the tie angles",
					SplitConj(
						Case(
							"a finite family of finite fibers has a finite union",
							By(finiteFamily, eachFinite, finite_set.FiniteUnions.At(fibers))),
						Case(
							"an angle lies in the union exactly when some pair's fiber holds it",
							fibersDef.Rw(),
							BySets())))
			})
			angularCuts := ctx.Lemma(Statement{
				Binders:    "∀S:set(num → real).",
				Hypotheses: []string{"finite(S)"},
				Conclusion: "∃C:set(real). " +
					"    finite(C) ∧ " +
					"    &0 ∈ C ∧ " +
					"    &2 * π ∈ C ∧ " +
					"    (∀t:real. t ∈ C ⇒ &0 ≤ t ∧ t ≤ &2 * π) ∧ " +
					"    (∀x y:(num → real). ∀t:real. " +
					"        x ∈ S ∧ " +
					"        y ∈ S ∧ " +
					"        &0 < t ∧ " +
					"        t < &2 * π ∧ " +
					"        (x(0) ≠ y(0) ∨ x(1) ≠ y(1)) ∧ " +
					"        «projection»(x, t) = «projection»(y, t) ⇒ " +
					"        t ∈ C)",
			}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], finite Fact) {
				cross := a.TermAs[Set[Prod[Fun[Nat, Real], Fun[Nat, Real]]]]("set_cross(S, S)")
				difference := a.TermAs[Fun[Prod[Fun[Nat, Real], Fun[Nat, Real]], Prod[Real, Real]]](
					"«vertexDifference»")
				vertexPairs := a.Have(
					"there are finitely many ordered pairs of vertices",
					"finite(set_cross(S, S))",
					By(finite, finite_set.FiniteProduct.At(S, S)))
				P, PDef := a.LetAs[Set[Prod[Real, Real]]]("P", "image(«vertexDifference», set_cross(S, S))")
				finiteDifferences := a.Have(
					"so are their coordinate differences",
					"finite(P)",
					PDef.Rw(),
					By(vertexPairs, finite_set.FiniteImage.At(difference, cross)))
				T, ties := a.ObtainAs[Set[Real]](
					"collect the proper ties of all the differences",
					"∃T:set(real). finite(T) ∧ (∀t:real. t ∈ T ⇔ ∃z:prod(real, real). z ∈ P ∧ t ∈ «tieFiber»(z))",
					By(finiteDifferences, At(tieUnion, P)))
				tieData := a.Conjuncts(
					ties,
					"the ties are finitely many",
					"an angle is a tie exactly when some difference has it in its fiber")
				C, CDef := a.LetAs[Set[Real]]("C", "insert(&0, insert(&2 * π, T))")
				a.Take(C)
				a.Show(
					"the ties together with the two ends of the turn are the cuts",
					SplitConj(
						Case(
							"the cuts are finitely many, contain both ends and lie in the turn",
							Derive(func(b *Argument) {
								finiteEnd := b.Have(
									"adjoining the end of the turn keeps the ties finite",
									"finite(insert(&2 * π, T))",
									By(tieData[0], finite_set.FiniteInsert.At(b.TermAs[Real]("&2 * π"), T)))
								finiteCuts := b.Have(
									"and so does adjoining its start",
									"finite(C)",
									CDef.Rw(),
									By(
										finiteEnd,
										finite_set.FiniteInsert.At(b.TermAs[Real]("&0"), b.TermAs[Set[Real]]("insert(&2 * π, T)"))))
								ends := b.Have(
									"both ends of the turn are cuts",
									"&0 ∈ C ∧ &2 * π ∈ C",
									BySets(CDef))
								inTurn := b.Have(
									"every cut lies in the closed turn",
									"∀t:real. t ∈ C ⇒ &0 ≤ t ∧ t ≤ &2 * π",
									Derive(func(c *Argument) {
										t := c.FixAs[Real]("t")
										isCut := c.Assume()
										c.Cases(c.TermAs[Bool]("t ∈ T"))
										c.When(
											"a tie lies strictly inside the turn",
											func(d *Argument, tie Fact) {
												_, fiber := d.ObtainAs[Prod[Real, Real]](
													"find the difference whose fiber holds the tie",
													"∃z:prod(real, real). z ∈ P ∧ t ∈ «tieFiber»(z)",
													By(tie, tieData[1].At(t)))
												inside := d.Have(
													"a fiber lies strictly inside the turn",
													"&0 < t ∧ t < &2 * π",
													BySets(fiber))
												d.Show(
													"so the tie lies in the closed turn",
													ByArith(inside))
											})
										c.Otherwise(
											"a cut that is no tie is an end of the turn",
											func(d *Argument, notTie Fact) {
												end := d.Have(
													"the cut is the start or the end of the turn",
													"t = &0 ∨ t = &2 * π",
													BySets(isCut, notTie, CDef))
												d.Show(
													"both ends lie in the closed turn",
													ByArith(end, real_trigonometry.PiBounds))
											})
									}))
								b.Show(
									"gather the finiteness, the ends and the range of the cuts",
									By(finiteCuts, ends, inTurn))
							})),
						Case(
							"a tie between vertices in different planar positions is a cut",
							Derive(func(b *Argument) {
								x := b.FixAs[Fun[Nat, Real]]("x")
								y := b.FixAs[Fun[Nat, Real]]("y")
								t := b.FixAs[Real]("t")
								tie := b.Assume()
								vertexPair := b.Have(
									"the two vertices form an ordered pair of vertices",
									"(x, y) ∈ set_cross(S, S)",
									By(tie, set_product.InCross.At(S, S, x, y)))
								first := b.TermAs[Real]("x(0) - y(0)")
								second := b.TermAs[Real]("x(1) - y(1)")
								_, zDef := b.LetAs[Prod[Real, Real]]("z", "(x(0) - y(0), x(1) - y(1))")
								inDifferences := b.Have(
									"their coordinate difference is one of the differences",
									"z ∈ P",
									PDef.Rw(),
									zDef.Rw(),
									By(
										vertexPair,
										set_image.FunInImage.At(
											difference, cross, b.TermAs[Prod[Fun[Nat, Real], Fun[Nat, Real]]]("(x, y)")),
										pairs.Fst.At(x, y),
										pairs.Snd.At(x, y)))
								firstComponent := b.Have(
									"the first component of the difference",
									"fst(z) = x(0) - y(0)",
									zDef.Rw(),
									By(pairs.Fst.At(first, second)))
								secondComponent := b.Have(
									"the second component of the difference",
									"snd(z) = x(1) - y(1)",
									zDef.Rw(),
									By(pairs.Snd.At(first, second)))
								properTie := b.Have(
									"the difference is nonzero and its form vanishes at the tie",
									"&0 < t ∧ t < &2 * π ∧ (fst(z) ≠ &0 ∨ snd(z) ≠ &0) ∧ fst(z) * cos(t) + snd(z) * sin(t) = &0",
									firstComponent.Rw(),
									secondComponent.Rw(),
									ByArith(tie))
								inFiber := b.Have(
									"so the tie angle lies in the fiber of the difference",
									"t ∈ «tieFiber»(z)",
									BySets(properTie))
								isTie := b.Have(
									"and is one of the collected ties",
									"t ∈ T",
									By(tieData[1].At(t), inDifferences, inFiber))
								b.Show(
									"every tie is a cut",
									BySets(isTie, CDef))
							}))))
			})
			noInteriorCut := ctx.Lemma(Statement{
				Binders: "∀C:set(real). ∀n i:num. ∀a:(num → real). ∀t:real.",
				Hypotheses: []string{
					"∀j k:num. j < k ∧ k ≤ n ⇒ a(j) < a(k)",
					"∀s:real. s ∈ C ⇒ ∃k:num. k ≤ n ∧ s = a(k)",
					"i < n",
					"a(i) < t",
					"t < a(i + 1)",
				},
				Conclusion: "t ∉ C",
			}, func(
				arg *Argument,
				C *Expr[Set[Real]],
				n, i *Expr[Nat],
				a *Arrow[Nat, Real],
				t *Expr[Real],
				increasing, covering, index, above, below Fact,
			) {
				isCut := arg.SupposeNot()
				k, listed := arg.ObtainAs[Nat](
					"a cut is listed at some place",
					"∃k:num. k ≤ n ∧ t = a(k)",
					By(isCut, covering.At(t)))
				arg.Cases(arg.TermAs[Bool]("k ≤ i"))
				arg.When(
					"a place at or before i lists an angle at or below a(i)",
					func(b *Argument, early Fact) {
						b.Cases(b.TermAs[Bool]("k = i"))
						b.When(
							"the angle listed at i is a(i) itself",
							func(c *Argument, same Fact) {
								c.Show(
									"t would equal a(i), which lies below it",
									ByArith(same, listed, above))
							})
						b.Otherwise(
							"an earlier place lists an angle below a(i)",
							func(c *Argument, earlier Fact) {
								c.Show(
									"t would lie below a(i)",
									ByArith(early, earlier, index, listed, above, increasing.At(k, i)))
							})
					})
				arg.Otherwise(
					"a place after i lists an angle at or above a(i + 1)",
					func(b *Argument, late Fact) {
						b.Cases(b.TermAs[Bool]("k = i + 1"))
						b.When(
							"the angle listed at i + 1 is a(i + 1) itself",
							func(c *Argument, same Fact) {
								c.Show(
									"t would equal a(i + 1), which lies above it",
									ByArith(same, listed, below))
							})
						b.Otherwise(
							"a later place lists an angle above a(i + 1)",
							func(c *Argument, later Fact) {
								c.Show(
									"t would lie above a(i + 1)",
									ByArith(late, later, listed, below, increasing.At(c.TermAs[Nat]("i + 1"), k)))
							})
					})
			})
			// The arcs: on an arc with no tie inside, the vertex that attains the support at the
			// midpoint attains it on the whole closed arc, so the arcs carry a cyclic fan.
			polarProjection := ctx.Lemma(
				"∀u:(num → real). ∀t:real. dot⟨2⟩(real_add, real_mul, u, polar_direction(t)) = «projection»(u, t)",
				func(a *Argument, u *Arrow[Nat, Real], t *Expr[Real]) {
					a.Show(
						"read the two coordinates of the polar direction",
						Simp(
							Fwd(finite_polyhedra.PlaneDotCoordinates),
							Fwd(polar_coordinates.PolarDirectionDef),
							Fwd(nat_arith.OneNotZero)),
						ByArith())
				})
			angularExtrema := ctx.Lemma(Statement{
				Binders:    "∀S:set(num → real). ∀t:real.",
				Hypotheses: []string{"finite(S)", "S ≠ ∅"},
				Conclusion: "(∃x:(num → real). x ∈ S ∧ «angularSupport»(S, t) = «projection»(x, t)) ∧ " +
					"(∀x:(num → real). x ∈ S ⇒ «projection»(x, t) ≤ «angularSupport»(S, t))",
			}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], t *Expr[Real], finite, nonempty Fact) {
				direction := a.TermAs[Fun[Nat, Real]]("polar_direction(t)")
				attained := a.Have(
					"some vertex attains the support in the direction of t",
					"∃x:(num → real). "+
						"    x ∈ S ∧ «angularSupport»(S, t) = dot⟨2⟩(real_add, real_mul, x, polar_direction(t))",
					By(finite, nonempty, finite_polyhedra.SupportAttained.At(S, direction)))
				attainedInCoordinates := a.Simplified(attained, Fwd(polarProjection))
				a.Show(
					"the support is attained at a vertex and bounds every vertex, read in polar coordinates",
					SplitConj(
						Case(
							"the attaining vertex",
							By(attainedInCoordinates)),
						Case(
							"every vertex lies below the support",
							Derive(func(b *Argument) {
								x := b.FixAs[Fun[Nat, Real]]("x")
								inS := b.Assume()
								b.Show(
									"a vertex of a finite set lies below its support",
									By(finite, inS, finite_polyhedra.PointBelowSupport.At(S, x, direction), At(polarProjection, x, t)))
							}))))
			})
			continuousForm := ctx.Lemma(
				"∀p q:real. ∀U:set(real). real_continuous_on(U, λt:real. p * cos(t) + q * sin(t))",
				func(a *Argument, p, q *Expr[Real], U *Expr[Set[Real]]) {
					cosine := a.Have(
						"the scaled cosine is continuous",
						"real_continuous_on(U, λt:real. p * cos(t))",
						By(
							real_continuous.ContinuousOnConst.At(p, U),
							real_trigonometry.CosContinuousOn.At(U),
							real_continuous.ContinuousOnMul.At(
								a.TermAs[Fun[Real, Real]]("λt:real. p"),
								a.TermAs[Fun[Real, Real]]("real_cos"),
								U)))
					sine := a.Have(
						"the scaled sine is continuous",
						"real_continuous_on(U, λt:real. q * sin(t))",
						By(
							real_continuous.ContinuousOnConst.At(q, U),
							real_trigonometry.SinContinuousOn.At(U),
							real_continuous.ContinuousOnMul.At(
								a.TermAs[Fun[Real, Real]]("λt:real. q"),
								a.TermAs[Fun[Real, Real]]("real_sin"),
								U)))
					a.Show(
						"so is their sum",
						By(
							cosine,
							sine,
							real_continuous.ContinuousOnAdd.At(
								a.TermAs[Fun[Real, Real]]("λt:real. p * cos(t)"),
								a.TermAs[Fun[Real, Real]]("λt:real. q * sin(t)"),
								U)))
				})
			midpointWinner := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real). ∀l r:real.",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
					"l < r",
					"∀x y:(num → real). ∀t:real. " +
						"    x ∈ S ∧ y ∈ S ∧ l < t ∧ t < r ∧ (x(0) ≠ y(0) ∨ x(1) ≠ y(1)) ⇒ " +
						"    «projection»(x, t) ≠ «projection»(y, t)",
				},
				Conclusion: "∃v:(num → real). " +
					"    v ∈ S ∧ (∀t:real. l ≤ t ∧ t ≤ r ⇒ «angularSupport»(S, t) = «projection»(v, t))",
			}, func(
				a *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				l, r *Expr[Real],
				finite, nonempty, ordered, noTie Fact,
			) {
				m, mDef := a.LetAs[Real]("m", "(l + r) / &2")
				interior := a.Have(
					"the midpoint lies strictly inside the arc",
					"l < m ∧ m < r",
					ByArith(mDef, ordered))
				v, winner := a.ObtainAs[Fun[Nat, Real]](
					"take a vertex attaining the support at the midpoint",
					"∃v:(num → real). v ∈ S ∧ «angularSupport»(S, m) = «projection»(v, m)",
					By(finite, nonempty, At(angularExtrema, S, m)))
				winnerData := a.Conjuncts(
					winner,
					"the midpoint winner is a vertex",
					"it attains the support at the midpoint")
				supports := a.Have(
					"the midpoint winner attains the support throughout the closed arc",
					"∀t:real. l ≤ t ∧ t ≤ r ⇒ «angularSupport»(S, t) = «projection»(v, t)",
					Derive(func(b *Argument) {
						t := b.FixAs[Real]("t")
						inArc := b.Assume()
						w, tested := b.ObtainAs[Fun[Nat, Real]](
							"take a vertex attaining the support at t",
							"∃w:(num → real). w ∈ S ∧ «angularSupport»(S, t) = «projection»(w, t)",
							By(finite, nonempty, At(angularExtrema, S, t)))
						testedData := b.Conjuncts(
							tested,
							"the vertex attaining at t is a vertex",
							"it attains the support at t")
						b.Cases(b.TermAs[Bool]("v(0) ≠ w(0) ∨ v(1) ≠ w(1)"))
						b.When(
							"in different planar positions the difference of the two projections keeps its sign on the arc",
							func(c *Argument, distinct Fact) {
								belowAtT := c.Have(
									"the support at t bounds the midpoint winner",
									"«projection»(v, t) ≤ «angularSupport»(S, t)",
									By(finite, nonempty, winnerData[0], At(angularExtrema, S, t)))
								belowAtMidpoint := c.Have(
									"the support at the midpoint bounds the vertex attaining at t",
									"«projection»(w, m) ≤ «angularSupport»(S, m)",
									By(finite, nonempty, testedData[0], At(angularExtrema, S, m)))
								F, FDef := c.LetAs[Fun[Real, Real]]("F", "λz:real. (v(0) - w(0)) * cos(z) + (v(1) - w(1)) * sin(z)")
								difference := c.Have(
									"F is the difference of the two projections",
									"∀z:real. F(z) = «projection»(v, z) - «projection»(w, z)",
									Derive(func(d *Argument) {
										d.FixAs[Real]("z")
										d.Show(
											"expand both projections",
											FDef.Rw(),
											ByArith())
									}))
								noZero := c.Have(
									"F has no zero inside the arc, where the two vertices never tie",
									"∀z:real. l < z ∧ z < r ⇒ F(z) ≠ &0",
									Derive(func(d *Argument) {
										z := d.FixAs[Real]("z")
										inside := d.Assume()
										d.Show(
											"a zero of F would be a tie",
											ByArith(inside, distinct, winnerData[0], testedData[0], difference.At(z), noTie.At(v, w, z)))
									}))
								positive := c.Have(
									"F is positive at the midpoint, where the winner attains the support strictly",
									"&0 < F(m)",
									ByArith(
										interior,
										distinct,
										winnerData[0],
										testedData[0],
										difference.At(m),
										noTie.At(v, w, m),
										winnerData[1],
										belowAtMidpoint))
								continuous := c.Have(
									"F is continuous on the closed arc",
									"real_continuous_on(⟦l, r⟧, F)",
									FDef.Rw(),
									By(At(
										continuousForm,
										c.TermAs[Real]("v(0) - w(0)"),
										c.TermAs[Real]("v(1) - w(1)"),
										c.TermAs[Set[Real]]("⟦l, r⟧"))))
								nonnegative := c.Have(
									"so F stays nonnegative up to both ends of the arc",
									"∀z:real. l ≤ z ∧ z ≤ r ⇒ &0 ≤ F(z)",
									By(interior, positive, continuous, noZero, At(real_continuous.ContinuousSignPersists, F, l, r, m)))
								c.Show(
									"the midpoint winner projects at least as far as the vertex attaining at t",
									ByArith(inArc, nonnegative.At(t), difference.At(t), testedData[1], belowAtT))
							})
						b.Otherwise(
							"in the same planar position the two vertices have the same projection",
							func(c *Argument, same Fact) {
								coordinates := c.Have(
									"the two vertices agree in both planar coordinates",
									"v(0) = w(0) ∧ v(1) = w(1)",
									By(same))
								agree := c.Conjuncts(
									coordinates,
									"the first coordinates agree",
									"the second coordinates agree")
								c.Show(
									"so the winner attains the support at t too",
									agree[0].Rw(),
									agree[1].Rw(),
									By(testedData[1]))
							})
					}))
				a.Take(v)
				a.Show(
					"the midpoint winner is a vertex supporting the whole closed arc",
					By(winnerData[0], supports))
			})
			supportingFan := ctx.Lemma(Statement{
				Binders:    "∀S:set(num → real).",
				Hypotheses: []string{"finite(S)", "S ≠ ∅"},
				Conclusion: "∃n:num. ∃a:(num → real). ∃v:(num → num → real). «fanData»(S, n, a, v)",
			}, func(arg *Argument, S *Expr[Set[Fun[Nat, Real]]], finite, nonempty Fact) {
				C, cuts := arg.ObtainAs[Set[Real]](
					"collect the ties of the vertices together with both ends of the turn",
					"∃C:set(real). "+
						"    finite(C) ∧ "+
						"    &0 ∈ C ∧ "+
						"    &2 * π ∈ C ∧ "+
						"    (∀t:real. t ∈ C ⇒ &0 ≤ t ∧ t ≤ &2 * π) ∧ "+
						"    (∀x y:(num → real). ∀t:real. "+
						"        x ∈ S ∧ "+
						"        y ∈ S ∧ "+
						"        &0 < t ∧ "+
						"        t < &2 * π ∧ "+
						"        (x(0) ≠ y(0) ∨ x(1) ≠ y(1)) ∧ "+
						"        «projection»(x, t) = «projection»(y, t) ⇒ "+
						"        t ∈ C)",
					By(finite, At(angularCuts, S)))
				cutData := arg.Conjuncts(
					cuts,
					"the cuts are finitely many",
					"the start of the turn is a cut",
					"the end of the turn is a cut",
					"every cut lies in the closed turn",
					"every tie between different planar positions is a cut")
				n, a, listing := arg.Obtain2As[Nat, Fun[Nat, Real]](
					"list the cuts in increasing order from the start to the end of the turn",
					"∃n:num. ∃a:(num → real). "+
						"    0 < n ∧ "+
						"    a(0) = &0 ∧ "+
						"    a(n) = &2 * π ∧ "+
						"    (∀i:num. i ≤ n ⇒ a(i) ∈ C) ∧ "+
						"    (∀i j:num. i < j ∧ j ≤ n ⇒ a(i) < a(j)) ∧ "+
						"    (∀t:real. t ∈ C ⇒ ∃i:num. i ≤ n ∧ t = a(i))",
					ByArith(
						cutData[0],
						cutData[1],
						cutData[2],
						cutData[3],
						real_ordered_instance.FiniteIncreasingListing.At(
							C, arg.TermAs[Real]("&0"), arg.TermAs[Real]("&2 * π")),
						real_trigonometry.PiBounds))
				listed := arg.Conjuncts(
					listing,
					"there is at least one arc",
					"the listing starts at the start of the turn",
					"it ends at the end of the turn",
					"every listed angle is a cut",
					"the listed angles increase strictly",
					"every cut is listed")
				P, PDef := arg.LetAs[Fun2[Nat, Fun[Nat, Real], Bool]](
					"P",
					"λi:num. λx:(num → real). "+
						"    x ∈ S ∧ (∀t:real. a(i) ≤ t ∧ t ≤ a(i + 1) ⇒ «angularSupport»(S, t) = «projection»(x, t))")
				winners := arg.Have(
					"each arc between consecutive cuts has a vertex supporting all of it",
					"∀i:num. i < n ⇒ ∃x:(num → real). P(i, x)",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						arc := b.Assume()
						next := b.TermAs[Nat]("i + 1")
						nextListed := b.Have(
							"the next cut is still listed",
							"i + 1 ≤ n",
							ByArith(arc))
						positive := b.Have(
							"consecutive cuts are strictly ordered",
							"a(i) < a(i + 1)",
							ByArith(nextListed, listed[4].At(i, next)))
						inTurn := b.Have(
							"the arc lies in the closed turn",
							"&0 ≤ a(i) ∧ a(i + 1) ≤ &2 * π",
							ByArith(
								arc,
								nextListed,
								listed[3].At(i),
								listed[3].At(next),
								cutData[3].At(b.TermAs[Real]("a(i)")),
								cutData[3].At(b.TermAs[Real]("a(i + 1)"))))
						noTie := b.Have(
							"no two vertices in different planar positions tie inside the arc",
							Statement{
								Binders: "∀x y:(num → real). ∀t:real.",
								Hypotheses: []string{
									"x ∈ S",
									"y ∈ S",
									"a(i) < t",
									"t < a(i + 1)",
									"x(0) ≠ y(0) ∨ x(1) ≠ y(1)",
								},
								Conclusion: "«projection»(x, t) ≠ «projection»(y, t)",
							},
							Derive(func(c *Argument) {
								x := c.FixAs[Fun[Nat, Real]]("x")
								y := c.FixAs[Fun[Nat, Real]]("y")
								t := c.FixAs[Real]("t")
								inside := c.Assume()
								tie := c.SupposeNot()
								isCut := c.Have(
									"a tie would be a cut",
									"t ∈ C",
									ByArith(tie, inTurn, inside, cutData[4].At(x, y, t)))
								c.Show(
									"but no cut lies strictly between consecutive listed cuts",
									By(isCut, arc, inside, listed[4], listed[5], At(noInteriorCut, C, n, i, a, t)))
							}))
						b.Show(
							"the midpoint winner of the arc supports all of it",
							PDef.Rw(),
							By(
								finite,
								nonempty,
								positive,
								noTie,
								At(midpointWinner, S, b.TermAs[Real]("a(i)"), b.TermAs[Real]("a(i + 1)"))))
					}))
				arcs, arcsDef := arg.LetAs[Set[Nat]]("I", "{i:num | i < n}")
				eachArc := arg.Have(
					"each index of an arc admits a supporting vertex",
					"∀i:num. i ∈ I ⇒ ∃x:(num → real). P(i, x)",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						inI := b.Assume()
						index := b.Have(
							"the index is that of an arc",
							"i < n",
							BySets(inI, arcsDef))
						b.Show(
							"so its arc has a supporting vertex",
							By(index, winners.At(i)))
					}))
				_, chosen := arg.ObtainAs[Fun2[Nat, Nat, Real]](
					"choose a supporting vertex for every arc",
					"∃w:(num → num → real). ∀i:num. i ∈ I ⇒ P(i, w(i))",
					By(eachArc, functions.ChooseOn.At(P, arcs)))
				V, VDef := arg.LetAs[Fun2[Nat, Nat, Real]]("V", "λi:num. COND(i = n, w(0), w(i))")
				closing := arg.Have(
					"the closing vertex repeats the first",
					"V(n) = V(0)",
					VDef.Rw(),
					Basic())
				supported := arg.Have(
					"every arc keeps its chosen supporting vertex",
					"∀i:num. i < n ⇒ P(i, V(i))",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						index := b.Assume()
						inI := b.Have(
							"the index is in the domain of the choice",
							"i ∈ I",
							BySets(index, arcsDef))
						unchanged := b.Have(
							"before the closing index the vertex is the chosen one",
							"V(i) = w(i)",
							VDef.Rw(),
							ByArith(index))
						b.Show(
							"so the chosen vertex supports the arc",
							By(Normalized, unchanged, inI, chosen.At(i)))
					}))
				arg.Take(n)
				arg.Take(a)
				arg.Take(V)
				arg.Show(
					"the ordered cuts and the periodic vertex list form the fan",
					PDef.Rw(),
					By(listed[0], listed[2], listed[1], closing, listed[4], arg.Simplified(supported, Fwd(PDef))))
			})
			readPolygonFan := ctx.Lemma(Statement{
				Binders:    "∀S:set(num → real). ∀n:num. ∀a:(num → real). ∀v:(num → num → real).",
				Hypotheses: []string{"«fanData»(S, n, a, v)"},
				Conclusion: "polygon_fan(S, n, a, v)",
			}, func(
				arg *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				n *Expr[Nat],
				a *Arrow[Nat, Real],
				v *Arrow2[Nat, Nat, Real],
				fan Fact,
			) {
				data := arg.Conjuncts(
					fan,
					"there is at least one arc",
					"the angles start at the start of the turn",
					"they end at the end of the turn",
					"the last vertex is the first",
					"the angles increase strictly",
					"each arc has its supporting vertex")
				fullTurn := arg.Have(
					"the angles span one full turn",
					"a(n) = a(0) + &2 * π",
					ByArith(data[1], data[2]))
				consecutive := arg.Have(
					"consecutive angles increase",
					"∀i:num. i < n ⇒ a(i) < a(i + 1)",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						index := b.Assume()
						b.Show(
							"they are among the increasing angles",
							ByArith(index, data[4].At(i, b.TermAs[Nat]("i + 1"))))
					}))
				arg.Show(
					"read the support of each arc as a dot product with the polar direction",
					Simp(Fwd(PolygonFanDef), Fwd(polarProjection)),
					By(data[0], fullTurn, data[3], data[5], consecutive))
			})
			// The seams: where two arcs meet, the edge between their vertices points along the
			// forward tangent, so the projected jump at the seam is minus a nonnegative multiple of a sine.
			containingArc := ctx.Lemma(Statement{
				Binders:    "∀a:(num → real). ∀n:num. ∀t:real.",
				Hypotheses: []string{"0 < n", "a(0) ≤ t", "t < a(n)"},
				Conclusion: "∃i:num. i < n ∧ a(i) ≤ t ∧ t < a(i + 1)",
			}, func(
				arg *Argument,
				a *Arrow[Nat, Real],
				n *Expr[Nat],
				t *Expr[Real],
				positive, fromStart, beforeEnd Fact,
			) {
				last := arg.Have(
					"the place before n is the last arc",
					"n - 1 + 1 = n",
					ByArith(positive))
				someAbove := arg.Have(
					"the last arc ends above t",
					"∃i:num. i < n ∧ t < a(i + 1)",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Nat]("n - 1"))
						b.Show(
							"it ends at a(n)",
							last.Rw(),
							ByArith(positive, beforeEnd))
					}))
				i, firstAbove := arg.ObtainAs[Nat](
					"take the first arc ending above t",
					"∃i:num. i < n ∧ t < a(i + 1) ∧ (∀j:num. j < i ⇒ ¬(j < n ∧ t < a(j + 1)))",
					By(
						someAbove,
						nat_order.WellOrdering.At(arg.TermAs[Fun[Nat, Bool]]("λi:num. i < n ∧ t < a(i + 1)"))))
				first := arg.Conjuncts(
					firstAbove,
					"it is an arc",
					"it ends above t",
					"no earlier arc ends above t")
				arg.Take(i)
				arg.Cases(arg.TermAs[Bool]("i = 0"))
				arg.When(
					"the first arc starts at a(0), at or below t",
					func(b *Argument, start Fact) {
						b.Show(
							"so it contains t",
							ByArith(start, fromStart, first[0], first[1]))
					})
				arg.Otherwise(
					"a later arc starts where the arc before it ends, at or below t",
					func(b *Argument, later Fact) {
						previous := b.Have(
							"the place before i is the arc before it",
							"i - 1 + 1 = i",
							ByArith(later))
						notAbove := b.Have(
							"by minimality the arc before ends at or below t",
							"¬(t < a(i - 1 + 1))",
							ByArith(later, first[0], first[2].At(b.TermAs[Nat]("i - 1"))))
						b.Show(
							"so the arc starts at or below t",
							ByArith(notAbove, previous, first[0], first[1]))
					})
			})
			outgoingArc := ctx.Lemma(Statement{
				Binders:    "∀S:set(num → real). ∀n i:num. ∀a:(num → real). ∀v:(num → num → real).",
				Hypotheses: []string{"i < n", "«fanData»(S, n, a, v)"},
				Conclusion: "∃r:real. " +
					"    a(i + 1) < r ∧ " +
					"    (∀t:real. a(i + 1) ≤ t ∧ t ≤ r ⇒ «angularSupport»(S, t) = «projection»(v(i + 1), t))",
			}, func(
				arg *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				n, i *Expr[Nat],
				a *Arrow[Nat, Real],
				v *Arrow2[Nat, Nat, Real],
				index, fan Fact,
			) {
				data := arg.Conjuncts(
					fan,
					"there is at least one arc",
					"the angles start at the start of the turn",
					"they end at the end of the turn",
					"the last vertex is the first",
					"the angles increase strictly",
					"each arc has its supporting vertex")
				next := arg.TermAs[Nat]("i + 1")
				arg.Cases(arg.TermAs[Bool]("i + 1 < n"))
				arg.When(
					"at an interior seam the next arc goes on",
					func(b *Argument, interior Fact) {
						support := b.Have(
							"the next vertex supports its own arc",
							"∀t:real. a(i + 1) ≤ t ∧ t ≤ a(i + 1 + 1) ⇒ «angularSupport»(S, t) = «projection»(v(i + 1), t)",
							Derive(func(c *Argument) {
								c.FixAs[Real]("t")
								onArc := c.Assume()
								c.Show(
									"read the support on the next arc",
									ByArith(interior, onArc, data[5].At(next)))
							}))
						b.Take(b.TermAs[Real]("a(i + 1 + 1)"))
						b.Show(
							"and that arc has positive length",
							ByArith(interior, data[4].At(next, b.TermAs[Nat]("i + 1 + 1")), support))
					})
				arg.Otherwise(
					"at the closing seam the first arc goes on, one turn later",
					func(b *Argument, closingSeam Fact) {
						closing := b.Have(
							"the next place is the closing one",
							"i + 1 = n",
							ByArith(index, closingSeam))
						positive := b.Have(
							"one turn later the first arc still has positive length",
							"a(i + 1) < a(1) + &2 * π",
							closing.Rw(),
							ByArith(data[0], data[2], data[1], data[4].At(b.TermAs[Nat]("0"), b.TermAs[Nat]("1"))))
						support := b.Have(
							"one turn later the first vertex supports the first arc",
							"∀t:real. a(i + 1) ≤ t ∧ t ≤ a(1) + &2 * π ⇒ «angularSupport»(S, t) = «projection»(v(i + 1), t)",
							Derive(func(c *Argument) {
								c.FixAs[Real]("t")
								onArc := c.Assume()
								back := c.TermAs[Real]("t - &2 * π")
								inFirstArc := c.Have(
									"turned back by a full turn, the angle lies in the first arc",
									"a(0) ≤ t - &2 * π ∧ t - &2 * π ≤ a(1)",
									ByArith(data[2], data[1], closing, onArc))
								restored := c.Have(
									"adding the turn back restores the angle",
									"t - &2 * π + &2 * π = t",
									ByArith())
								direction := c.Have(
									"the polar direction repeats after a full turn",
									"polar_direction(t) = polar_direction(t - &2 * π)",
									By(restored, PolarDirectionPeriodic.At(back)))
								cosine := c.Have(
									"so does the cosine",
									"cos(t) = cos(t - &2 * π)",
									By(restored, real_trigonometry.CosPeriodic.At(back)))
								sine := c.Have(
									"and the sine",
									"sin(t) = sin(t - &2 * π)",
									By(restored, real_trigonometry.SinPeriodic.At(back)))
								c.Show(
									"read the support on the first arc, the closing vertex being the first",
									closing.Rw(),
									data[3].Rw(),
									direction.Rw(),
									cosine.Rw(),
									sine.Rw(),
									ByArith(data[0], inFirstArc, data[5].At(c.TermAs[Nat]("0"))))
							}))
						b.Take(b.TermAs[Real]("a(1) + &2 * π"))
						b.Show(
							"the first arc, one turn later, goes on past the seam",
							By(positive, support))
					})
			})
			forwardTangent := ctx.Lemma(Statement{
				Binders: "∀x y b r:real.",
				Hypotheses: []string{
					"b < r",
					"x * cos(b) + y * sin(b) = &0",
					"∀t:real. b ≤ t ∧ t ≤ r ⇒ &0 ≤ x * cos(t) + y * sin(t)",
				},
				Conclusion: "&0 ≤ y * cos(b) - x * sin(b)",
			}, func(a *Argument, x, y, b, r *Expr[Real], ordered, normal, dominates Fact) {
				h, hDef := a.LetAs[Real]("h", "min(r - b, π / &2)")
				step := a.Have(
					"the step is positive, within the arc and at most a quarter-turn",
					"&0 < h ∧ h ≤ r - b ∧ h ≤ π / &2",
					ByArith(hDef, ordered, real_trigonometry.PiBounds))
				inArc := a.Have(
					"the rotated direction stays on the arc, turned by less than π",
					"b ≤ b + h ∧ b + h ≤ r ∧ &0 < h ∧ h < π",
					ByArith(step, real_trigonometry.PiBounds))
				sine := a.Have(
					"the sine of the step is positive",
					"&0 < sin(h)",
					By(inArc, real_trigonometry.SinPositivePi.At(h)))
				rotated := a.Have(
					"resolve the rotated projection into its normal and tangent components",
					"x * cos(b + h) + y * sin(b + h) = "+
						"(x * cos(b) + y * sin(b)) * cos(h) + (y * cos(b) - x * sin(b)) * sin(h)",
					Simp(Fwd(real_trigonometry.CosAdd), Fwd(real_trigonometry.SinAdd)),
					ByArith())
				tangent := a.Have(
					"the normal component vanishes",
					"x * cos(b + h) + y * sin(b + h) = (y * cos(b) - x * sin(b)) * sin(h)",
					ByArith(rotated, normal))
				a.Show(
					"the rotated projection is nonnegative, and the positive sine cancels",
					ByArith(sine, tangent, inArc, dominates.At(a.TermAs[Real]("b + h"))))
			})
			directedSeam := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real). ∀n i:num. ∀a:(num → real). ∀v:(num → num → real).",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
					"«fanData»(S, n, a, v)",
					"i < n",
				},
				Conclusion: "∃L:real. " +
					"    &0 ≤ L ∧ " +
					"    v(i + 1, 0) - v(i, 0) = -(L * sin(a(i + 1))) ∧ " +
					"    v(i + 1, 1) - v(i, 1) = L * cos(a(i + 1))",
			}, func(
				arg *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				n, i *Expr[Nat],
				a *Arrow[Nat, Real],
				v *Arrow2[Nat, Nat, Real],
				finite, nonempty, fan, index Fact,
			) {
				data := arg.Conjuncts(
					fan,
					"there is at least one arc",
					"the angles start at the start of the turn",
					"they end at the end of the turn",
					"the last vertex is the first",
					"the angles increase strictly",
					"each arc has its supporting vertex")
				next := arg.TermAs[Nat]("i + 1")
				b, bDef := arg.LetAs[Real]("b", "a(i + 1)")
				x, xDef := arg.LetAs[Real]("x", "v(i + 1, 0) - v(i, 0)")
				y, yDef := arg.LetAs[Real]("y", "v(i + 1, 1) - v(i, 1)")
				r, outgoing := arg.ObtainAs[Real](
					"the outgoing vertex supports an arc beyond the seam",
					"∃r:real. b < r ∧ (∀t:real. b ≤ t ∧ t ≤ r ⇒ «angularSupport»(S, t) = «projection»(v(i + 1), t))",
					bDef.Rw(),
					By(index, fan, At(outgoingArc, S, n, i, a, v)))
				outgoingData := arg.Conjuncts(
					outgoing,
					"the outgoing arc has positive length",
					"the outgoing vertex attains the support on it")
				incomingFrom := arg.Have(
					"the seam is at or after the start of the incoming arc",
					"a(i) ≤ b",
					ByArith(index, bDef, data[4].At(i, next)))
				incoming := arg.Have(
					"the incoming vertex attains the support at the seam",
					"«angularSupport»(S, b) = «projection»(v(i), b)",
					ByArith(index, incomingFrom, bDef, data[5].At(i)))
				outgoingAtSeam := arg.Have(
					"so does the outgoing vertex",
					"«angularSupport»(S, b) = «projection»(v(i + 1), b)",
					ByArith(outgoingData[0], outgoingData[1].At(b)))
				edge := arg.Have(
					"the edge projects as the difference of the projections of its two vertices",
					"∀t:real. x * cos(t) + y * sin(t) = «projection»(v(i + 1), t) - «projection»(v(i), t)",
					Derive(func(c *Argument) {
						c.FixAs[Real]("t")
						c.Show(
							"expand the edge and the two projections",
							xDef.Rw(),
							yDef.Rw(),
							ByArith())
					}))
				incomingVertex := arg.Have(
					"the incoming vertex is a vertex",
					"v(i) ∈ S",
					By(index, data[5].At(i)))
				normal := arg.Have(
					"equal support values make the edge perpendicular to the seam direction",
					"x * cos(b) + y * sin(b) = &0",
					ByArith(edge.At(b), incoming, outgoingAtSeam))
				dominates := arg.Have(
					"along the outgoing arc the outgoing vertex projects at least as far as the incoming one",
					"∀t:real. b ≤ t ∧ t ≤ r ⇒ &0 ≤ x * cos(t) + y * sin(t)",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						onArc := c.Assume()
						bound := c.Have(
							"the support bounds the incoming vertex",
							"«projection»(v(i), t) ≤ «angularSupport»(S, t)",
							By(finite, nonempty, incomingVertex, At(angularExtrema, S, t)))
						c.Show(
							"and the outgoing vertex attains it",
							ByArith(onArc, bound, edge.At(t), outgoingData[1].At(t)))
					}))
				forward := arg.Have(
					"so the edge points along the forward tangent",
					"&0 ≤ y * cos(b) - x * sin(b)",
					By(outgoingData[0], normal, dominates, At(forwardTangent, x, y, b, r)))
				unit := arg.Have(
					"the cosine and sine of the seam form a unit vector",
					"cos(b) * cos(b) + sin(b) * sin(b) = &1",
					ByArith(real_trigonometry.SinSquareAddCosSquare.At(b)))
				arg.Take(arg.TermAs[Real]("y * cos(b) - x * sin(b)"))
				arg.Show(
					"the edge is its tangent component, of nonnegative length",
					ByArith(
						forward,
						Scaled(arg.TermAs[Real]("cos(b)"), normal),
						Scaled(arg.TermAs[Real]("sin(b)"), normal),
						Scaled(x, unit),
						Scaled(y, unit)))
			})
			monotoneCuts := ctx.Lemma(Statement{
				Binders:    "∀a:(num → real). ∀n i j:num.",
				Hypotheses: []string{"∀p q:num. p < q ∧ q ≤ n ⇒ a(p) < a(q)", "i ≤ j", "j ≤ n"},
				Conclusion: "a(i) ≤ a(j)",
			}, func(arg *Argument, a *Arrow[Nat, Real], n, i, j *Expr[Nat], increasing, ordered, bounded Fact) {
				arg.Cases(arg.TermAs[Bool]("i = j"))
				arg.When(
					"equal places list the same angle",
					func(b *Argument, same Fact) {
						b.Show(
							"the angles are equal",
							ByArith(same))
					})
				arg.Otherwise(
					"an earlier place lists a smaller angle",
					func(b *Argument, earlier Fact) {
						b.Show(
							"the listed angles increase",
							ByArith(earlier, ordered, bounded, increasing.At(i, j)))
					})
			})
			tangentProjection := ctx.Lemma(Statement{
				Binders:    "∀x y L b t:real.",
				Hypotheses: []string{"x = -(L * sin(b))", "y = L * cos(b)"},
				Conclusion: "x * cos(t) + y * sin(t) = -(L * sin(b - t))",
			}, func(a *Argument, x, y, L, b, t *Expr[Real], first, second Fact) {
				a.Show(
					"a tangent vector projects as the sine of the angle between",
					first.Rw(),
					second.Rw(),
					Simp(Fwd(real_trigonometry.SinSub)),
					ByArith())
			})
			projectionJump := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real). ∀n i:num. ∀a:(num → real). ∀v:(num → num → real). ∀t:real.",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
					"«fanData»(S, n, a, v)",
					"i < n",
				},
				Conclusion: "∃L:real. " +
					"    &0 ≤ L ∧ «projection»(v(i + 1), t) - «projection»(v(i), t) = -(L * sin(a(i + 1) - t))",
			}, func(
				arg *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				n, i *Expr[Nat],
				a *Arrow[Nat, Real],
				v *Arrow2[Nat, Nat, Real],
				t *Expr[Real],
				finite, nonempty, fan, index Fact,
			) {
				L, edge := arg.ObtainAs[Real](
					"the edge is a nonnegative multiple of the forward tangent at the seam",
					"∃L:real. "+
						"    &0 ≤ L ∧ "+
						"    v(i + 1, 0) - v(i, 0) = -(L * sin(a(i + 1))) ∧ "+
						"    v(i + 1, 1) - v(i, 1) = L * cos(a(i + 1))",
					By(finite, nonempty, fan, index, At(directedSeam, S, n, i, a, v)))
				projected := arg.Have(
					"project the edge onto the direction of t",
					"(v(i + 1, 0) - v(i, 0)) * cos(t) + (v(i + 1, 1) - v(i, 1)) * sin(t) = -(L * sin(a(i + 1) - t))",
					By(
						edge,
						At(
							tangentProjection,
							arg.TermAs[Real]("v(i + 1, 0) - v(i, 0)"),
							arg.TermAs[Real]("v(i + 1, 1) - v(i, 1)"),
							L,
							arg.TermAs[Real]("a(i + 1)"),
							t)))
				arg.Take(L)
				arg.Show(
					"the projections of the two vertices differ by the projected edge",
					ByArith(edge, projected))
			})
			// The variation: in the direction of t the jumps rise outside the arcs of t and t + π and
			// fall between them, so their absolute values add up to twice the two opposite supports.
			seamAngleRanges := ctx.Lemma(Statement{
				Binders: "∀a:(num → real). ∀n i j k:num. ∀t:real.",
				Hypotheses: []string{
					"∀p q:num. p < q ∧ q ≤ n ⇒ a(p) < a(q)",
					"a(0) = &0",
					"a(n) = &2 * π",
					"&0 ≤ t",
					"t < π",
					"i < n",
					"j < n",
					"k < n",
					"a(j) ≤ t",
					"t < a(j + 1)",
					"a(k) ≤ t + π",
					"t + π < a(k + 1)",
				},
				Conclusion: "j ≤ k ∧ " +
					"(i < j ⇒ -π ≤ a(i + 1) - t ∧ a(i + 1) - t ≤ &0) ∧ " +
					"(j ≤ i ∧ i < k ⇒ &0 ≤ a(i + 1) - t ∧ a(i + 1) - t ≤ π) ∧ " +
					"(k ≤ i ⇒ π ≤ a(i + 1) - t ∧ a(i + 1) - t ≤ &2 * π)",
			}, func(
				arg *Argument,
				a *Arrow[Nat, Real],
				n, i, j, k *Expr[Nat],
				t *Expr[Real],
				increasing, start, end, fromZero, beforeHalfTurn, seam, tested, opposite Fact,
				testedFrom, testedTo, oppositeFrom, oppositeTo Fact,
			) {
				next := arg.TermAs[Nat]("i + 1")
				ordered := arg.Have(
					"the arc of t comes no later than the arc of t + π",
					"j ≤ k",
					Derive(func(b *Argument) {
						reversed := b.SupposeNot()
						places := b.Have(
							"a later arc of t would start after the arc of t + π ends",
							"k + 1 ≤ j ∧ j ≤ n",
							ByArith(reversed, tested))
						angles := b.Have(
							"so would its angles",
							"a(k + 1) ≤ a(j)",
							By(increasing, places, At(monotoneCuts, a, n, b.TermAs[Nat]("k + 1"), j)))
						b.Show(
							"but t + π lies beyond t",
							ByArith(angles, testedFrom, oppositeTo, real_trigonometry.PiBounds))
					}))
				early := arg.Have(
					"a seam before the arc of t lies at most a half-turn before t",
					"i < j ⇒ -π ≤ a(i + 1) - t ∧ a(i + 1) - t ≤ &0",
					Derive(func(b *Argument) {
						before := b.Assume()
						inRange := b.Have(
							"the seam is a place of the listing",
							"0 ≤ i + 1 ∧ i + 1 ≤ n",
							ByArith(seam))
						afterStart := b.Have(
							"the seam angle is at least the start of the turn",
							"a(0) ≤ a(i + 1)",
							By(increasing, inRange, At(monotoneCuts, a, n, b.TermAs[Nat]("0"), next)))
						precedes := b.Have(
							"the seam comes no later than the start of the arc of t",
							"i + 1 ≤ j ∧ j ≤ n",
							ByArith(before, tested))
						beforeArc := b.Have(
							"so its angle is at most a(j)",
							"a(i + 1) ≤ a(j)",
							By(increasing, precedes, At(monotoneCuts, a, n, next, j)))
						b.Show(
							"these seams lie in the half-turn before t",
							ByArith(afterStart, beforeArc, start, beforeHalfTurn, testedFrom))
					}))
				middle := arg.Have(
					"a seam between the two arcs lies at most a half-turn after t",
					"j ≤ i ∧ i < k ⇒ &0 ≤ a(i + 1) - t ∧ a(i + 1) - t ≤ π",
					Derive(func(b *Argument) {
						between := b.Assume()
						follows := b.Have(
							"the seam comes no earlier than the end of the arc of t",
							"j + 1 ≤ i + 1 ∧ i + 1 ≤ n",
							ByArith(seam, between))
						afterArc := b.Have(
							"so its angle is at least a(j + 1)",
							"a(j + 1) ≤ a(i + 1)",
							By(increasing, follows, At(monotoneCuts, a, n, b.TermAs[Nat]("j + 1"), next)))
						precedes := b.Have(
							"the seam comes no later than the start of the arc of t + π",
							"i + 1 ≤ k ∧ k ≤ n",
							ByArith(opposite, between))
						beforeOpposite := b.Have(
							"so its angle is at most a(k)",
							"a(i + 1) ≤ a(k)",
							By(increasing, precedes, At(monotoneCuts, a, n, next, k)))
						b.Show(
							"these seams lie in the half-turn after t",
							ByArith(afterArc, beforeOpposite, testedTo, oppositeFrom))
					}))
				late := arg.Have(
					"a seam at or after the arc of t + π lies in the second half-turn after t",
					"k ≤ i ⇒ π ≤ a(i + 1) - t ∧ a(i + 1) - t ≤ &2 * π",
					Derive(func(b *Argument) {
						after := b.Assume()
						follows := b.Have(
							"the seam comes no earlier than the end of the arc of t + π",
							"k + 1 ≤ i + 1 ∧ i + 1 ≤ n",
							ByArith(seam, after))
						afterOpposite := b.Have(
							"so its angle is at least a(k + 1)",
							"a(k + 1) ≤ a(i + 1)",
							By(increasing, follows, At(monotoneCuts, a, n, b.TermAs[Nat]("k + 1"), next)))
						inRange := b.Have(
							"the seam is a place of the listing",
							"i + 1 ≤ n ∧ n ≤ n",
							ByArith(seam))
						beforeEnd := b.Have(
							"so its angle is at most the end of the turn",
							"a(i + 1) ≤ a(n)",
							By(increasing, inRange, At(monotoneCuts, a, n, next, n)))
						b.Show(
							"these seams lie in the second half-turn after t",
							ByArith(afterOpposite, beforeEnd, oppositeTo, end, fromZero))
					}))
				arg.Show(
					"gather the order of the arcs and the three ranges",
					By(ordered, early, middle, late))
			})
			variationDifference := ctx.Lemma(Statement{
				Binders: "∀f:(num → real). ∀i j k:num.",
				Hypotheses: []string{
					"j ≤ k",
					"i < j ∨ k ≤ i ⇒ &0 ≤ f(i + 1) - f(i)",
					"j ≤ i ∧ i < k ⇒ f(i + 1) - f(i) ≤ &0",
				},
				Conclusion: "|f(i + 1) - f(i)| = " +
					"«variationPrimitive»(f, j, k, i + 1) - «variationPrimitive»(f, j, k, i)",
			}, func(arg *Argument, f *Arrow[Nat, Real], i, j, k *Expr[Nat], ordered, rising, falling Fact) {
				arg.Cases(arg.TermAs[Bool]("i < j"))
				arg.When(
					"before j both values are corrected by f(j), and the jump rises",
					func(b *Argument, before Fact) {
						b.Show(
							"the jump is its own absolute value",
							ByArith(before, rising))
					})
				arg.Otherwise(
					"from j on the correction follows f between j and k",
					func(b *Argument, fromJ Fact) {
						b.Cases(b.TermAs[Bool]("k ≤ i"))
						b.When(
							"from k on both values are corrected by f(k), and the jump rises",
							func(c *Argument, fromK Fact) {
								c.Show(
									"the jump is its own absolute value",
									ByArith(fromJ, fromK, ordered, rising))
							})
						b.Otherwise(
							"between j and k the correction doubles back the falling jump",
							func(c *Argument, beforeK Fact) {
								c.Show(
									"the jump is minus its absolute value",
									ByArith(fromJ, beforeK, ordered, falling))
							})
					})
			})
			cyclicVariation := ctx.Lemma(Statement{
				Binders: "∀f:(num → real). ∀n j k:num.",
				Hypotheses: []string{
					"j ≤ k",
					"k ≤ n",
					"f(n) = f(0)",
					"∀i:num. i < n ⇒ (i < j ∨ k ≤ i ⇒ &0 ≤ f(i + 1) - f(i)) ∧ (j ≤ i ∧ i < k ⇒ f(i + 1) - f(i) ≤ &0)",
				},
				Conclusion: "Σ_{i<n} |f(i + 1) - f(i)| = &2 * (f(j) - f(k))",
			}, func(
				a *Argument,
				f *Arrow[Nat, Real],
				n, j, k *Expr[Nat],
				ordered, bounded, closed, signs Fact,
			) {
				g, gDef := a.LetAs[Fun[Nat, Real]]("g", "«variationPrimitive»(f, j, k)")
				indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
				pieces := a.Have(
					"each absolute jump is a difference of the clamped primitive",
					"∀i:num. i ∈ {p:num | p < n} ⇒ |f(i + 1) - f(i)| = g(i + 1) - g(i)",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						inRange := b.Assume()
						index := b.Have(
							"an index of the sum lies below n",
							"i < n",
							BySets(inRange))
						b.Show(
							"compare the jump with the primitive",
							gDef.Rw(),
							By(index, ordered, signs.At(i), At(variationDifference, f, i, j, k)))
					}))
				summed := a.Have(
					"so the absolute jumps sum to the differences of the primitive",
					"Σ_{i<n} |f(i + 1) - f(i)| = Σ_{i<n} (g(i + 1) - g(i))",
					By(
						pieces,
						real_sum.Congruence.At(
							indices,
							a.TermAs[Fun[Nat, Real]]("λi:num. |f(i + 1) - f(i)|"),
							a.TermAs[Fun[Nat, Real]]("λi:num. g(i + 1) - g(i)"))))
				ends := a.Have(
					"at the two ends the primitive is clamped to j and to k",
					"g(0) = f(0) - &2 * f(j) ∧ g(n) = f(n) - &2 * f(k)",
					gDef.Rw(),
					ByArith(ordered, bounded))
				a.Show(
					"the differences telescope, and the closed cycle leaves twice the drop from f(j) to f(k)",
					ByArith(ends, closed, summed, real_sum.TelescopeBelow.At(g, n)))
			})
			angularVariation := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real). ∀n:num. ∀a:(num → real). ∀v:(num → num → real). ∀t:real.",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
					"«fanData»(S, n, a, v)",
					"&0 ≤ t",
					"t < π",
				},
				Conclusion: "Σ_{i<n} |«projection»(v(i + 1), t) - «projection»(v(i), t)| = " +
					"&2 * («angularSupport»(S, t) + «angularSupport»(S, t + π))",
			}, func(
				arg *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				n *Expr[Nat],
				a *Arrow[Nat, Real],
				v *Arrow2[Nat, Nat, Real],
				t *Expr[Real],
				finite, nonempty, fan, fromZero, beforeHalfTurn Fact,
			) {
				data := arg.Conjuncts(
					fan,
					"there is at least one arc",
					"the angles start at the start of the turn",
					"they end at the end of the turn",
					"the last vertex is the first",
					"the angles increase strictly",
					"each arc has its supporting vertex")
				j, testedArc := arg.ObtainAs[Nat](
					"locate the arc of the direction t",
					"∃j:num. j < n ∧ a(j) ≤ t ∧ t < a(j + 1)",
					ByArith(
						data[0],
						data[1],
						data[2],
						fromZero,
						beforeHalfTurn,
						At(containingArc, a, n, t),
						real_trigonometry.PiBounds))
				k, oppositeArc := arg.ObtainAs[Nat](
					"locate the arc of the opposite direction t + π",
					"∃k:num. k < n ∧ a(k) ≤ t + π ∧ t + π < a(k + 1)",
					ByArith(
						data[0],
						data[1],
						data[2],
						fromZero,
						beforeHalfTurn,
						At(containingArc, a, n, arg.TermAs[Real]("t + π")),
						real_trigonometry.PiBounds))
				f, fDef := arg.LetAs[Fun[Nat, Real]]("f", "λi:num. «projection»(v(i), t)")
				ordered := arg.Have(
					"the arc of t comes no later than the arc of t + π",
					"j ≤ k",
					By(
						data[0],
						data[1],
						data[2],
						fromZero,
						beforeHalfTurn,
						testedArc,
						oppositeArc,
						data[4],
						At(seamAngleRanges, a, n, arg.TermAs[Nat]("0"), j, k, t)))
				closing := arg.Have(
					"the closing vertex projects as the first",
					"f(n) = f(0)",
					fDef.Rw(),
					data[3].Rw(),
					Basic())
				maximum := arg.Have(
					"the vertex of the arc of t attains the support at t",
					"f(j) = «angularSupport»(S, t)",
					fDef.Rw(),
					ByArith(testedArc, data[5].At(j)))
				oppositeSupport := arg.Have(
					"the vertex of the arc of t + π attains the support at t + π",
					"«angularSupport»(S, t + π) = «projection»(v(k), t + π)",
					ByArith(oppositeArc, data[5].At(k)))
				minimum := arg.Have(
					"in the direction of t it projects to minus that support",
					"f(k) = -«angularSupport»(S, t + π)",
					fDef.Rw(),
					oppositeSupport.Simp(Fwd(real_trigonometry.CosAddPi), Fwd(real_trigonometry.SinAddPi)),
					ByArith(oppositeSupport))
				signs := arg.Have(
					"the projected seam jumps rise outside the two arcs and fall between them",
					"∀i:num. i < n ⇒ (i < j ∨ k ≤ i ⇒ &0 ≤ f(i + 1) - f(i)) ∧ (j ≤ i ∧ i < k ⇒ f(i + 1) - f(i) ≤ &0)",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						seam := b.Assume()
						relative := b.TermAs[Real]("a(i + 1) - t")
						_, jump := b.ObtainAs[Real](
							"the seam after i jumps by a nonnegative multiple of minus a sine",
							"∃L:real. &0 ≤ L ∧ f(i + 1) - f(i) = -(L * sin(a(i + 1) - t))",
							fDef.Rw(),
							By(finite, nonempty, fan, seam, At(projectionJump, S, n, i, a, v, t)))
						ranges := b.Have(
							"the angle of the seam relative to t in each range",
							"(i < j ⇒ -π ≤ a(i + 1) - t ∧ a(i + 1) - t ≤ &0) ∧ "+
								"(j ≤ i ∧ i < k ⇒ &0 ≤ a(i + 1) - t ∧ a(i + 1) - t ≤ π) ∧ "+
								"(k ≤ i ⇒ π ≤ a(i + 1) - t ∧ a(i + 1) - t ≤ &2 * π)",
							By(
								seam,
								data[1],
								data[2],
								fromZero,
								beforeHalfTurn,
								testedArc,
								oppositeArc,
								data[4],
								At(seamAngleRanges, a, n, i, j, k, t)))
						ranged := b.Conjuncts(
							ranges,
							"a seam before the arc of t",
							"a seam between the two arcs",
							"a seam at or after the arc of t + π")
						b.Show(
							"the sign of the sine of the relative angle fixes the sign of the jump",
							SplitConj(
								Case(
									"outside the two arcs the jump rises",
									Derive(func(c *Argument) {
										outside := c.Assume()
										c.Cases(c.TermAs[Bool]("i < j"))
										c.When(
											"before the arc of t the sine is nonpositive",
											func(d *Argument, before Fact) {
												sine := d.Have(
													"the relative angle lies in the half-turn before zero",
													"sin(a(i + 1) - t) ≤ &0",
													By(ranged[0], before, real_trigonometry.SinNonposNegativeHalfTurn.At(relative)))
												d.Show(
													"so the jump rises",
													ByArith(sine, jump))
											})
										c.Otherwise(
											"at or after the arc of t + π the sine is nonpositive",
											func(d *Argument, notBefore Fact) {
												sine := d.Have(
													"the relative angle lies in the second half-turn",
													"sin(a(i + 1) - t) ≤ &0",
													By(ranged[2], notBefore, outside, real_trigonometry.SinNonposSecondHalfTurn.At(relative)))
												d.Show(
													"so the jump rises",
													ByArith(sine, jump))
											})
									})),
								Case(
									"between the two arcs the jump falls",
									Derive(func(c *Argument) {
										between := c.Assume()
										sine := c.Have(
											"the relative angle lies in the first half-turn",
											"&0 ≤ sin(a(i + 1) - t)",
											By(ranged[1], between, real_trigonometry.SinNonnegHalfTurn.At(relative)))
										c.Show(
											"so the jump falls",
											ByArith(sine, jump))
									}))))
					}))
				telescoped := arg.Have(
					"the absolute jumps add up to twice the drop from f(j) to f(k)",
					"Σ_{i<n} |f(i + 1) - f(i)| = &2 * (f(j) - f(k))",
					ByArith(ordered, oppositeArc, closing, signs, At(cyclicVariation, f, n, j, k)))
				arg.Show(
					"the two ends of the drop are the supports at t and at t + π",
					fDef.Rw(),
					ByArith(
						arg.Simplified(telescoped, Fwd(fDef)),
						arg.Simplified(maximum, Fwd(fDef)),
						arg.Simplified(minimum, Fwd(fDef))))
			})
			// The symmetric case: a symmetric set has the same support in opposite directions, so the
			// variation at t is four times the support there, and in a direction of signed radius r the
			// absolute dot products with the quarter-edges add up to |r| times it, the support.
			symmetricExtrema := ctx.Lemma(Statement{
				Binders:    "∀S:set(num → real). ∀t:real.",
				Hypotheses: []string{"finite(S)", "S ≠ ∅", "«originSymmetric»(S)"},
				Conclusion: "(∃p q:(num → real). " +
					"    p ∈ S ∧ " +
					"    q ∈ S ∧ " +
					"    «projection»(p, t) = «angularSupport»(S, t) ∧ " +
					"    «projection»(q, t) = -«angularSupport»(S, t)) ∧ " +
					"(∀x:(num → real). " +
					"    x ∈ S ⇒ " +
					"    -«angularSupport»(S, t) ≤ «projection»(x, t) ∧ «projection»(x, t) ≤ «angularSupport»(S, t))",
			}, func(
				a *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				t *Expr[Real],
				finite, nonempty, symmetric Fact,
			) {
				extrema := a.Conjuncts(
					GroupPremises(finite, nonempty, At(angularExtrema, S, t)),
					"some vertex attains the support at t",
					"the support bounds every vertex at t")
				x, attains := a.UnpackAs[Fun[Nat, Real]](extrema[0], "x")
				reflected := a.Have(
					"the reflection of the attaining vertex through the origin is a vertex",
					"(λi:num. -x(i)) ∈ S",
					By(attains, symmetric.At(x)))
				a.Show(
					"reflection through the origin turns the support into its negative",
					SplitConj(
						Case(
							"the attaining vertex and its reflection attain the support and its negative",
							Witness(x),
							Witness(a.TermAs[Fun[Nat, Real]]("λi:num. -x(i)")),
							ByArith(attains, reflected)),
						Case(
							"the support bounds every vertex and its reflection",
							Derive(func(b *Argument) {
								y := b.FixAs[Fun[Nat, Real]]("y")
								inS := b.Assume()
								mirror := b.Have(
									"the reflection of the vertex is a vertex",
									"(λi:num. -y(i)) ∈ S",
									By(inS, symmetric.At(y)))
								b.Show(
									"so the vertex projects between minus the support and the support",
									ByArith(inS, mirror, extrema[1].At(y), extrema[1].At(b.TermAs[Fun[Nat, Real]]("λi:num. -y(i)"))))
							}))))
			})
			scaledProjection := ctx.Lemma(Statement{
				Binders:    "∀x u:(num → real). ∀r t:real.",
				Hypotheses: []string{"u(0) = r * cos(t)", "u(1) = r * sin(t)"},
				Conclusion: "dot⟨2⟩(real_add, real_mul, x, u) = r * «projection»(x, t)",
			}, func(a *Argument, x, u *Arrow[Nat, Real], r, t *Expr[Real], first, second Fact) {
				a.Show(
					"a direction of signed radius r scales the projection by r",
					Simp(Fwd(finite_polyhedra.PlaneDotCoordinates)),
					first.Rw(),
					second.Rw(),
					ByArith())
			})
			scaledSupport := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real). ∀u:(num → real). ∀r t:real.",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
					"«originSymmetric»(S)",
					"u(0) = r * cos(t)",
					"u(1) = r * sin(t)",
				},
				Conclusion: "plane_support(S, u) = |r| * «angularSupport»(S, t)",
			}, func(
				a *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				u *Arrow[Nat, Real],
				r, t *Expr[Real],
				finite, nonempty, symmetric, first, second Fact,
			) {
				extrema := a.Conjuncts(
					GroupPremises(finite, nonempty, symmetric, At(symmetricExtrema, S, t)),
					"the support at t and its negative are attained",
					"every vertex projects between them")
				p, q, attaining := a.Unpack2As[Fun[Nat, Real], Fun[Nat, Real]](extrema[0], "p", "q")
				ends := a.Conjuncts(
					attaining,
					"p is a vertex",
					"q is a vertex",
					"p attains the support at t",
					"q attains its negative")
				x, attains := a.UnpackAs[Fun[Nat, Real]](
					GroupPremises(finite, nonempty, finite_polyhedra.SupportAttained.At(S, u)), "x")
				attained := a.Conjuncts(
					attains,
					"x is a vertex",
					"x attains the support in the direction u")
				scales := a.Have(
					"every projection onto u is r times the projection at t",
					"∀x:(num → real). dot⟨2⟩(real_add, real_mul, x, u) = r * «projection»(x, t)",
					Derive(func(b *Argument) {
						y := b.FixAs[Fun[Nat, Real]]("y")
						b.Show(
							"u has signed radius r at angle t",
							By(first, second, At(scaledProjection, y, u, r, t)))
					}))
				a.Cases(a.TermAs[Bool]("&0 ≤ r"))
				a.When(
					"a nonnegative radius keeps the order of the projections",
					func(b *Argument, nonnegative Fact) {
						below := b.Have(
							"p attains the support at t, so |r| times it is at most the support at u",
							"|r| * «angularSupport»(S, t) ≤ plane_support(S, u)",
							ByArith(
								nonnegative,
								ends[0],
								ends[2],
								scales.At(p),
								finite,
								finite_polyhedra.PointBelowSupport.At(S, p, u)))
						b.Show(
							"x attains the support at u and projects at t no further than the support",
							ByArith(below, nonnegative, attained[0], attained[1], scales.At(x), extrema[1].At(x)))
					})
				a.Otherwise(
					"a negative radius reverses the order of the projections",
					func(b *Argument, negative Fact) {
						below := b.Have(
							"q attains minus the support at t, so |r| times the support is at most the support at u",
							"|r| * «angularSupport»(S, t) ≤ plane_support(S, u)",
							ByArith(
								negative,
								ends[1],
								ends[3],
								scales.At(q),
								finite,
								finite_polyhedra.PointBelowSupport.At(S, q, u)))
						b.Show(
							"x attains the support at u and projects at t no lower than minus the support",
							ByArith(below, negative, attained[0], attained[1], scales.At(x), extrema[1].At(x)))
					})
			})
			directionCoordinates := ctx.Lemma(
				"∀t:real. polar_direction(t, 0) = cos(t) ∧ polar_direction(t, 1) = sin(t)",
				func(a *Argument, t *Expr[Real]) {
					a.Show(
						"read the two coordinates of the polar direction",
						Simp(Fwd(polar_coordinates.PolarDirectionDef), Fwd(nat_arith.OneNotZero)),
						ByArith())
				})
			oppositeSupport := ctx.Lemma(Statement{
				Binders:    "∀S:set(num → real). ∀t:real.",
				Hypotheses: []string{"finite(S)", "S ≠ ∅", "«originSymmetric»(S)"},
				Conclusion: "«angularSupport»(S, t + π) = «angularSupport»(S, t)",
			}, func(
				a *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				t *Expr[Real],
				finite, nonempty, symmetric Fact,
			) {
				opposite := a.Have(
					"the opposite direction is the direction of t with signed radius minus one",
					"polar_direction(t + π, 0) = -&1 * cos(t) ∧ polar_direction(t + π, 1) = -&1 * sin(t)",
					ByArith(
						At(directionCoordinates, a.TermAs[Real]("t + π")),
						real_trigonometry.CosAddPi.At(t),
						real_trigonometry.SinAddPi.At(t)))
				a.Show(
					"a symmetric set has the same support in opposite directions",
					ByArith(
						finite,
						nonempty,
						symmetric,
						opposite,
						At(scaledSupport, S, a.TermAs[Fun[Nat, Real]]("polar_direction(t + π)"), a.TermAs[Real]("-&1"), t)))
			})
			paddedCoordinates := ctx.Lemma(
				"∀p q:real. "+
					"    vec⟨2⟩(&0, λi:num. «planeCoordinates»(p, q, i)) ∧ "+
					"    «planeCoordinates»(p, q, 0) = p ∧ "+
					"    «planeCoordinates»(p, q, 1) = q",
				func(a *Argument, p, q *Expr[Real]) {
					padding := a.Have(
						"the coordinates past the plane vanish",
						"∀i:num. 2 ≤ i ⇒ «planeCoordinates»(p, q, i) = &0",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							beyond := b.Assume()
							b.Show(
								"an index of at least two is neither zero nor one",
								ByArith(beyond))
						}))
					a.Show(
						"the padded pair is a plane vector with the given coordinates",
						Simp(Fwd(nat_arith.OneNotZero), Fwd(vec_space.VecDef)),
						ByArith(padding))
				})
			absoluteSeamDot := ctx.Lemma(Statement{
				Binders:    "∀v:(num → num → real). ∀i:num. ∀u:(num → real). ∀r t:real.",
				Hypotheses: []string{"u(0) = r * cos(t)", "u(1) = r * sin(t)"},
				Conclusion: "|dot⟨2⟩(real_add, real_mul, λj:num. «seamWeight»(v, i, j), u)| = " +
					"|r| / &4 * |«projection»(v(i + 1), t) - «projection»(v(i), t)|",
			}, func(
				a *Argument,
				v *Arrow2[Nat, Nat, Real],
				i *Expr[Nat],
				u *Arrow[Nat, Real],
				r, t *Expr[Real],
				first, second Fact,
			) {
				coordinates := a.Have(
					"the quarter-edge has a quarter of the coordinates of the edge",
					"«seamWeight»(v, i, 0) = (v(i + 1, 0) - v(i, 0)) / &4 ∧ "+
						"«seamWeight»(v, i, 1) = (v(i + 1, 1) - v(i, 1)) / &4",
					By(At(
						paddedCoordinates,
						a.TermAs[Real]("(v(i + 1, 0) - v(i, 0)) / &4"),
						a.TermAs[Real]("(v(i + 1, 1) - v(i, 1)) / &4"))))
				quarter := a.Conjuncts(
					coordinates,
					"the first coordinate of the quarter-edge",
					"the second coordinate of the quarter-edge")
				exact := a.Have(
					"the quarter-edge projects onto u as r times a quarter of the projected edge",
					"dot⟨2⟩(real_add, real_mul, λj:num. «seamWeight»(v, i, j), u) = "+
						"r / &4 * («projection»(v(i + 1), t) - «projection»(v(i), t))",
					Simp(Fwd(finite_polyhedra.PlaneDotCoordinates)),
					first.Rw(),
					second.Rw(),
					quarter[0].Rw(),
					ByArith(nat_arith.OneNotZero))
				a.Show(
					"the absolute value of a product is the product of the absolute values",
					exact.Rw(),
					Simp(Fwd(real_sgn_abs.AbsMul), Fwd(real_sgn_abs.AbsDiv)),
					ByArith())
			})
			seamSum := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real). ∀n:num. ∀a:(num → real). ∀v:(num → num → real). ∀u:(num → real).",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
					"«originSymmetric»(S)",
					"«fanData»(S, n, a, v)",
				},
				Conclusion: "plane_support(S, u) = " +
					"Σ_{i<n} |dot⟨2⟩(real_add, real_mul, λj:num. «seamWeight»(v, i, j), u)|",
			}, func(
				arg *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				n *Expr[Nat],
				a *Arrow[Nat, Real],
				v *Arrow2[Nat, Nat, Real],
				u *Arrow[Nat, Real],
				finite, nonempty, symmetric, fan Fact,
			) {
				r, t, polar := arg.Obtain2As[Real, Real](
					"write u with a signed radius at an angle of the first half-turn",
					"∃r t:real. &0 ≤ t ∧ t < π ∧ u(0) = r * cos(t) ∧ u(1) = r * sin(t)",
					By(real_trigonometry.SignedPolarCoordinates.At(arg.TermAs[Real]("u(0)"), arg.TermAs[Real]("u(1)"))))
				angle := arg.Conjuncts(
					polar,
					"the angle is at least zero",
					"it is less than a half-turn",
					"the first coordinate of u",
					"the second coordinate of u")
				indices := arg.TermAs[Set[Nat]]("{i:num | i < n}")
				scaled := arg.Have(
					"the support at u is |r| times the support at t",
					"plane_support(S, u) = |r| * «angularSupport»(S, t)",
					By(finite, nonempty, symmetric, angle[2], angle[3], At(scaledSupport, S, u, r, t)))
				opposite := arg.Have(
					"a symmetric set has the same support at t and at t + π",
					"«angularSupport»(S, t + π) = «angularSupport»(S, t)",
					By(finite, nonempty, symmetric, At(oppositeSupport, S, t)))
				variation := arg.Have(
					"the absolute seam jumps at t add up to twice the supports at t and at t + π",
					"Σ_{i<n} |«projection»(v(i + 1), t) - «projection»(v(i), t)| = "+
						"&2 * («angularSupport»(S, t) + «angularSupport»(S, t + π))",
					By(finite, nonempty, fan, angle[0], angle[1], At(angularVariation, S, n, a, v, t)))
				pointwise := arg.Have(
					"each absolute dot product is |r| / 4 times the absolute seam jump",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ {j:num | j < n}"},
						Conclusion: "|dot⟨2⟩(real_add, real_mul, λj:num. «seamWeight»(v, i, j), u)| = " +
							"|r| / &4 * |«projection»(v(i + 1), t) - «projection»(v(i), t)|",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						b.Assume()
						b.Show(
							"u has signed radius r at angle t",
							By(angle[2], angle[3], At(absoluteSeamDot, v, i, u, r, t)))
					}))
				summed := arg.Have(
					"sum the pointwise identities over the fan",
					"Σ_{i<n} |dot⟨2⟩(real_add, real_mul, λj:num. «seamWeight»(v, i, j), u)| = "+
						"Σ_{i<n} |r| / &4 * |«projection»(v(i + 1), t) - «projection»(v(i), t)|",
					By(
						pointwise,
						real_sum.Congruence.At(
							indices,
							arg.TermAs[Fun[Nat, Real]](
								"λi:num. |dot⟨2⟩(real_add, real_mul, λj:num. «seamWeight»(v, i, j), u)|"),
							arg.TermAs[Fun[Nat, Real]](
								"λi:num. |r| / &4 * |«projection»(v(i + 1), t) - «projection»(v(i), t)|"))))
				factored := arg.Have(
					"factor the common multiplier out of the sum",
					"Σ_{i<n} |r| / &4 * |«projection»(v(i + 1), t) - «projection»(v(i), t)| = "+
						"|r| / &4 * Σ_{i<n} |«projection»(v(i + 1), t) - «projection»(v(i), t)|",
					By(real_sum.ScalarLeft.At(
						arg.TermAs[Real]("|r| / &4"),
						arg.TermAs[Fun[Nat, Real]]("λi:num. |«projection»(v(i + 1), t) - «projection»(v(i), t)|"),
						indices)))
				arg.Show(
					"the absolute dot products add up to |r| times the support at t, the support at u",
					scaled.Rw(),
					summed.Rw(),
					factored.Rw(),
					variation.Rw(),
					opposite.Rw(),
					ByArith())
			})
			return ctx.Theorem(headline, func(
				arg *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				finite, nonempty Fact,
			) {
				n, a, v, fan := arg.Obtain3As[Nat, Fun[Nat, Real], Fun2[Nat, Nat, Real]](
					"cut the turn at the ties of the vertices and give each arc its supporting vertex",
					"∃n:num. ∃a:(num → real). ∃v:(num → num → real). «fanData»(S, n, a, v)",
					By(finite, nonempty, At(supportingFan, S)))
				arg.Show(
					"the fan is a polygon fan, and in the symmetric case its quarter-edges give the support",
					SplitConj(
						Case(
							"the fan of arcs is a polygon fan",
							Witness(n),
							Witness(a),
							Witness(v),
							By(fan, At(readPolygonFan, S, n, a, v))),
						Case(
							"for a symmetric set the quarter-edges of the fan give the support",
							Derive(func(b *Argument) {
								symmetric := b.Assume()
								b.Take(n)
								b.Take(b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. «seamWeight»(v, i, j)"))
								b.Show(
									"the quarter-edges are plane vectors whose absolute dot products sum to the support",
									SplitConj(
										Case(
											"each quarter-edge is a plane vector",
											Derive(func(c *Argument) {
												c.FixAs[Nat]("i")
												c.Assume()
												c.Show(
													"a padded pair is a plane vector",
													By(At(
														paddedCoordinates,
														c.TermAs[Real]("(v(i + 1, 0) - v(i, 0)) / &4"),
														c.TermAs[Real]("(v(i + 1, 1) - v(i, 1)) / &4"))))
											})),
										Case(
											"the support in each direction is the sum of the absolute dot products",
											Derive(func(c *Argument) {
												u := c.FixAs[Fun[Nat, Real]]("u")
												c.Assume()
												c.Show(
													"sum the quarter-edges over the fan",
													By(finite, nonempty, symmetric, fan, At(seamSum, S, n, a, v, u)))
											}))))
							}))))
			})
		}),
})}
