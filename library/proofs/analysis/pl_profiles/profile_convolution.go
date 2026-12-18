package pl_profiles

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

type profilePoint = Fun[Nat, Real]
type profileTable = Set[profilePoint]
type profileTables = Set[profileTable]
type profileTablePair = Prod[profileTable, profileTable]

// ProfileConvolution expresses the attained convolution as a finite minimum
// of tap maxima and bounds its change under uniform perturbations.
var ProfileConvolution = profileConvolutionThm{family.Add(registry.ProofEntry{
	Name: "ProfileConvolution",
	Key:  "prop_67a695fb19778ba3",
	Reading: "A convolution of piecewise-linear profiles bounded below at one point is everywhere " +
		"finite, attained and piecewise linear. Uniform perturbations add their error bounds.",
	Build: family.Sections(Statement{
		Binders: "∀f g:((num → real) → real).",
		Hypotheses: []string{
			"pl_profile(f)",
			"pl_profile(g)",
			"∃x:(num → real). ∃b:real. " +
				"    vec⟨2⟩(real_of_num(0), x) ∧ " +
				"    (∀y:(num → real). vec⟨2⟩(real_of_num(0), y) ⇒ b ≤ f(y) + g(vec_add(real_sub, x, y)))",
		},
		Conclusion: "pl_profile(plane_convolution(f, g)) ∧ " +
			"(∀x:(num → real). " +
			"    vec⟨2⟩(real_of_num(0), x) ⇒ " +
			"    ∃y:(num → real). " +
			"        vec⟨2⟩(real_of_num(0), y) ∧ " +
			"        plane_convolution(f, g, x) = f(y) + g(vec_add(real_sub, x, y))) ∧ " +
			"(∀u v:((num → real) → real). ∀a b:real. " +
			"    (∀x:(num → real). vec⟨2⟩(real_of_num(0), x) ⇒ |u(x) - f(x)| ≤ a ∧ |v(x) - g(x)| ≤ b) ⇒ " +
			"    ∀x:(num → real). " +
			"        vec⟨2⟩(real_of_num(0), x) ⇒ " +
			"        |plane_convolution(f, g, x) - plane_convolution(u, v, x)| ≤ a + b)",
		Abbrev: Abbrev{
			{Name: "cost", Text: "λf g:((num → real) → real). λx y:(num → real). " +
				"    f(y) + g(vec_add(real_sub, x, y))"},
			{Name: "splitCosts", Text: "λf g:((num → real) → real). λx:(num → real). " +
				"    {«cost»(f, g, x, y):real | y:num → real | vec⟨2⟩(&0, y)}"},
			{Name: "pairCost", Text: "λS T:set(num → real). λx y:(num → real). " +
				"    «cost»(tap_maximum(S), tap_maximum(T), x, y)"},
			{Name: "tableMinimum", Text: "λC:set(set(num → real)). λx:(num → real). " +
				"    inf({tap_maximum(S, x):real | S:set(num → real) | S ∈ C})"},
			{Name: "attainedTable", Text: "λS T E:set(num → real). ∀x:(num → real). " +
				"    vec⟨2⟩(&0, x) ⇒ " +
				"    (∃y:(num → real). vec⟨2⟩(&0, y) ∧ tap_maximum(E, x) = «pairCost»(S, T, x, y)) ∧ " +
				"    (∀y:(num → real). vec⟨2⟩(&0, y) ⇒ tap_maximum(E, x) ≤ «pairCost»(S, T, x, y))"},
			{Name: "values", Text: "λS:set(A). λF:(A → real). {F(a):real | a:A | a ∈ S}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			planeDifference := ctx.Lemma(Statement{
				Binders:    "∀x y:(num → real).",
				Hypotheses: []string{"vec⟨2⟩(&0, x)", "vec⟨2⟩(&0, y)"},
				Conclusion: "vec⟨2⟩(&0, vec_add(real_sub, x, y))",
			}, func(a *Argument, x, y *Expr[profilePoint], xPlane, yPlane Fact) {
				xCoordinates := a.Unfolded(xPlane, vec_space.VecDef)
				yCoordinates := a.Unfolded(yPlane, vec_space.VecDef)
				a.Show(
					"The difference vanishes beyond the plane coordinates",
					Unfold(vec_space.VecDef),
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						beyondPlane := b.Assume()
						b.Show(
							"Subtract the two zero coordinates",
							ByArith(
								beyondPlane,
								xCoordinates.At(i),
								yCoordinates.At(i),
								vec_space.VecAddDef.At(b.TermAs[Op[Real]]("real_sub"), x, y, i)))
					}))
			})
			differenceDistance := ctx.Lemma("∀x w y:(num → real). "+
				"    dist⟨2⟩(vec_add(real_sub, x, y), vec_add(real_sub, w, y)) = dist⟨2⟩(x, w)",
				func(a *Argument, x, w, y *Expr[profilePoint]) {
					sameDifference := a.Have(
						"Subtracting the same split leaves the displacement unchanged",
						"vec_sub(real_sub, vec_add(real_sub, x, y), vec_add(real_sub, w, y)) = vec_sub(real_sub, x, w)",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Show(
								"at each coordinate the shared y(i) cancels",
								Simp(Fwd(vec_space.VecSubDef), Fwd(vec_space.VecAddDef)),
								ByArith())
						}))
					dim := a.TermAs[Nat]("2")
					a.Show(
						"Distance is the norm of the displacement",
						By(
							sameDifference,
							euclidean.VecDistDef.At(
								a.VecAt[Real](dim, "vec_add(real_sub, x, y)"), a.VecAt[Real](dim, "vec_add(real_sub, w, y)")),
							euclidean.VecDistDef.At(a.VecAt[Real](dim, "x"), a.VecAt[Real](dim, "w"))))
				})
			finiteMinimum := ctx.Lemma(Statement{
				Binders:    "∀S:set(A). ∀F:(A → real).",
				Hypotheses: []string{"finite(S)", "S ≠ ∅"},
				Conclusion: "(∃a:A. a ∈ S ∧ F(a) = inf(«values»(S, F))) ∧ " +
					"(∀a:A. a ∈ S ⇒ inf(«values»(S, F)) ≤ F(a))",
			}, func(a *Argument, S *Expr[Set[A]], F *Arrow[A, Real], finiteS, nonemptyS Fact) {
				values := a.TermAs[Set[Real]]("«values»(S, F)")
				comprehension := a.Have(
					"The set of values is the image of the finite domain",
					"«values»(S, F) = image(F, S)",
					BySets())
				finiteValues := a.Have(
					"There are finitely many values",
					"finite(«values»(S, F))",
					By(finiteS, comprehension, finite_set.FiniteImage.At(F, S)))
				nonemptyValues := a.Have(
					"The nonempty domain supplies a value",
					"«values»(S, F) ≠ ∅",
					BySets(nonemptyS))
				minimum := a.Conjuncts(
					GroupPremises(finiteValues, nonemptyValues, real_sup_inf.InfFiniteAttained.At(values)),
					"The smallest value belongs to the image",
					"Each image value bounds the minimum")
				a.Show(
					"Read the attained minimum on the source set",
					SplitConj(
						Case(
							"The smallest value comes from a source point",
							BySets(minimum[0])),
						Case(
							"The smallest value bounds every source value",
							Derive(func(b *Argument) {
								b.FixAs[A]("p")
								inSource := b.Assume()
								inValues := b.Have(
									"The source point supplies this value",
									"F(p) ∈ «values»(S, F)",
									BySets(inSource))
								b.Show(
									"Apply the lower bound to this value",
									By(inValues, minimum[1].At(b.TermAs[Real]("F(p)"))))
							}))))
			})
			transportBound := ctx.Lemma(Statement{
				Binders: "∀f g:((num → real) → real). ∀w:(num → real). ∀b:real.",
				Hypotheses: []string{
					"pl_profile(g)",
					"vec⟨2⟩(&0, w)",
					"∀y:(num → real). vec⟨2⟩(&0, y) ⇒ b ≤ «cost»(f, g, w, y)",
				},
				Conclusion: "∀x:(num → real). " +
					"    vec⟨2⟩(&0, x) ⇒ ∃m:real. ∀y:(num → real). vec⟨2⟩(&0, y) ⇒ m ≤ «cost»(f, g, x, y)",
			}, func(
				a *Argument,
				f, g *Arrow[profilePoint, Real],
				w *Expr[profilePoint],
				b *Expr[Real],
				profile, wPlane, oldBound Fact,
			) {
				_, lipschitz := a.ObtainAs[Real](
					"The second profile has a global Lipschitz constant",
					"∃L:real. ∀v z:(num → real). vec⟨2⟩(&0, v) ∧ vec⟨2⟩(&0, z) ⇒ |g(v) - g(z)| ≤ L * dist⟨2⟩(v, z)",
					Named("L"),
					By(profile, ProfileLipschitz.At(g)))
				x := a.FixAs[profilePoint]("x")
				xPlane := a.Assume()
				a.Take(a.TermAs[Real]("b - L * dist⟨2⟩(x, w)"))
				y := a.FixAs[profilePoint]("y")
				yPlane := a.Assume()
				dx := a.TermAs[profilePoint]("vec_add(real_sub, x, y)")
				dw := a.TermAs[profilePoint]("vec_add(real_sub, w, y)")
				dxPlane := a.Have(
					"The new second argument lies in the plane",
					"vec⟨2⟩(&0, vec_add(real_sub, x, y))",
					By(xPlane, yPlane, At(planeDifference, x, y)))
				dwPlane := a.Have(
					"The old second argument lies in the plane",
					"vec⟨2⟩(&0, vec_add(real_sub, w, y))",
					By(wPlane, yPlane, At(planeDifference, w, y)))
				change := a.Have(
					"The second summand changes by at most the Lipschitz displacement",
					"|g(vec_add(real_sub, x, y)) - g(vec_add(real_sub, w, y))| ≤ L * dist⟨2⟩(x, w)",
					By(dxPlane, dwPlane, lipschitz.At(dx, dw), At(differenceDistance, x, w, y)))
				a.Show(
					"Subtract the permitted change from the original lower bound",
					ByArith(
						yPlane,
						oldBound.At(y),
						change,
						real_sgn_abs.AbsBounds.At(a.TermAs[Real]("g(vec_add(real_sub, x, y)) - g(vec_add(real_sub, w, y))"),
							a.TermAs[Real]("L * dist⟨2⟩(x, w)"))))
			})
			splitInfimum := ctx.Lemma(Statement{
				Binders: "∀f g:((num → real) → real). ∀x:(num → real). ∀m:real.",
				Hypotheses: []string{
					"∀y:(num → real). vec⟨2⟩(&0, y) ⇒ m ≤ «cost»(f, g, x, y)",
					"vec⟨2⟩(&0, x)",
				},
				Conclusion: "(∀y:(num → real). " +
					"    vec⟨2⟩(&0, y) ⇒ plane_convolution(f, g, x) ≤ «cost»(f, g, x, y)) ∧ " +
					"m ≤ plane_convolution(f, g, x)",
			}, func(
				a *Argument,
				f, g *Arrow[profilePoint, Real],
				x *Expr[profilePoint],
				m *Expr[Real],
				lower, xPlane Fact,
			) {
				values := a.TermAs[Set[Real]]("«splitCosts»(f, g, x)")
				example := a.Have(
					"Splitting at the endpoint supplies a cost",
					"«cost»(f, g, x, x) ∈ «splitCosts»(f, g, x)",
					BySets(xPlane))
				nonempty := a.Have(
					"The set of split costs is inhabited",
					"«splitCosts»(f, g, x) ≠ ∅",
					BySets(example))
				costLower := a.Have(
					"The supplied bound applies to the cost set",
					"∀r:real. r ∈ «splitCosts»(f, g, x) ⇒ m ≤ r",
					Derive(func(b *Argument) {
						b.FixAs[Real]("r")
						z, split := b.UnpackAs[profilePoint](b.Assume(), "z")
						b.Show(
							"Read this cost at its split",
							By(Normalized, split, lower.At(z)))
					}))
				bounded := a.Have(
					"The cost set is bounded below",
					"∃b:real. ∀r:real. r ∈ «splitCosts»(f, g, x) ⇒ b ≤ r",
					By(costLower))
				infimum := a.Conjuncts(
					GroupPremises(nonempty, bounded, real_sup_inf.InfGreatestLowerBound.At(values)),
					"The infimum is at most every cost",
					"Every lower bound lies below the infimum")
				convolution := finite_polyhedra.PlaneConvolutionDef.At(f, g, x)
				a.Show(
					"Read both infimum bounds in terms of the convolution",
					SplitConj(
						Case(
							"Each split bounds the convolution from above",
							Derive(func(b *Argument) {
								b.FixAs[profilePoint]("y")
								yPlane := b.Assume()
								member := b.Have(
									"This split supplies a member of the cost set",
									"«cost»(f, g, x, y) ∈ «splitCosts»(f, g, x)",
									BySets(yPlane))
								b.Show(
									"Apply the infimum bound to this cost",
									By(member, infimum[0], convolution))
							})),
						Case(
							"The lower bound lies below the convolution",
							By(costLower, infimum[1].At(m), convolution))))
			})
			pairCosts := ctx.Lemma(Statement{
				Binders: "∀C D:set(set(num → real)). ∀f g:((num → real) → real).",
				Hypotheses: []string{
					"finite(C)",
					"C ≠ ∅",
					"finite(D)",
					"D ≠ ∅",
					"∀x:(num → real). vec⟨2⟩(&0, x) ⇒ f(x) = «tableMinimum»(C, x) ∧ g(x) = «tableMinimum»(D, x)",
				},
				Conclusion: "∀x y:(num → real). " +
					"    vec⟨2⟩(&0, x) ∧ vec⟨2⟩(&0, y) ⇒ " +
					"    (∀S T:set(num → real). S ∈ C ∧ T ∈ D ⇒ «cost»(f, g, x, y) ≤ «pairCost»(S, T, x, y)) ∧ " +
					"    (∃S T:set(num → real). S ∈ C ∧ T ∈ D ∧ «cost»(f, g, x, y) = «pairCost»(S, T, x, y))",
			}, func(
				a *Argument,
				C, D *Expr[profileTables],
				f, g *Arrow[profilePoint, Real],
				finiteC, nonemptyC, finiteD, nonemptyD, represented Fact,
			) {
				x := a.FixAs[profilePoint]("x")
				y := a.FixAs[profilePoint]("y")
				plane := a.Conjuncts(
					a.Assume(),
					"The total point lies in the plane",
					"The first split lies in the plane")
				difference := a.TermAs[profilePoint]("vec_add(real_sub, x, y)")
				differencePlane := a.Have(
					"The second split lies in the plane",
					"vec⟨2⟩(&0, vec_add(real_sub, x, y))",
					By(plane[0], plane[1], At(planeDifference, x, y)))
				firstMin := a.Have(
					"The first profile attains its smallest tap maximum",
					"(∃S:set(num → real). S ∈ C ∧ tap_maximum(S, y) = f(y)) ∧ "+
						"(∀S:set(num → real). S ∈ C ⇒ f(y) ≤ tap_maximum(S, y))",
					By(
						finiteC,
						nonemptyC,
						plane[1],
						represented.At(y),
						At(finiteMinimum, C, a.TermAs[Fun[profileTable, Real]]("λS:set(num → real). tap_maximum(S, y)"))))
				secondMin := a.Have(
					"The second profile attains its smallest tap maximum",
					"(∃T:set(num → real). "+
						"    T ∈ D ∧ tap_maximum(T, vec_add(real_sub, x, y)) = g(vec_add(real_sub, x, y))) ∧ "+
						"(∀T:set(num → real). "+
						"    T ∈ D ⇒ g(vec_add(real_sub, x, y)) ≤ tap_maximum(T, vec_add(real_sub, x, y)))",
					By(
						finiteD,
						nonemptyD,
						differencePlane,
						represented.At(difference),
						At(
							finiteMinimum,
							D,
							a.TermAs[Fun[profileTable, Real]]("λT:set(num → real). tap_maximum(T, vec_add(real_sub, x, y))"))))
				first := a.Conjuncts(
					firstMin,
					"A first minimizing table exists",
					"Every first tap maximum bounds the first profile")
				second := a.Conjuncts(
					secondMin,
					"A second minimizing table exists",
					"Every second tap maximum bounds the second profile")
				a.Show(
					"The split cost is the smallest cost over pairs of tables",
					SplitConj(
						Case(
							"Every pair bounds the split cost",
							Derive(func(b *Argument) {
								S := b.FixAs[profileTable]("S")
								T := b.FixAs[profileTable]("T")
								members := b.Conjuncts(
									b.Assume(),
									"The first table comes from the first profile",
									"The second table comes from the second profile")
								b.Show(
									"Add the two bounds",
									ByArith(members[0], members[1], first[1].At(S), second[1].At(T)))
							})),
						Case(
							"The two minimizing tables give the exact split cost",
							Derive(func(b *Argument) {
								S, firstChoice := b.UnpackAs[profileTable](first[0], "S")
								T, secondChoice := b.UnpackAs[profileTable](second[0], "T")
								b.Take(S)
								b.Take(T)
								b.Show(
									"Use the two attained profile values",
									By(Normalized, firstChoice, secondChoice))
							}))))
			})
			projectPair := ctx.Lemma(Statement{
				Binders: "∀S T:set(num → real). ∀w:(num → real).",
				Hypotheses: []string{
					"finite(S)", "S ≠ ∅", "finite(T)", "T ≠ ∅", "vec⟨2⟩(&0, w)",
					"∀x:(num → real). " +
						"    vec⟨2⟩(&0, x) ⇒ ∃b:real. ∀y:(num → real). vec⟨2⟩(&0, y) ⇒ b ≤ «pairCost»(S, T, x, y)",
				},
				Conclusion: "∃E:set(num → real). finite(E) ∧ E ≠ ∅ ∧ «attainedTable»(S, T, E)",
			}, func(
				a *Argument,
				S, T *Expr[profileTable],
				w *Expr[profilePoint],
				finiteS, nonemptyS, finiteT, nonemptyT, wPlane, bounded Fact,
			) {
				f := a.TermAs[Fun[profilePoint, Real]]("tap_maximum(S)")
				g := a.TermAs[Fun[profilePoint, Real]]("tap_maximum(T)")
				startBound := a.Have(
					"Use the bound at the given plane point",
					"∃x:(num → real). ∃b:real. "+
						"    vec⟨2⟩(&0, x) ∧ (∀y:(num → real). vec⟨2⟩(&0, y) ⇒ b ≤ «pairCost»(S, T, x, y))",
					Witness(w),
					By(wPlane, bounded.At(w)))
				matching := a.Have(
					"Matching taps give an attained convolution and a finite representing table",
					"(∀x:(num → real). "+
						"    vec⟨2⟩(&0, x) ⇒ "+
						"    ∃y:(num → real). "+
						"        vec⟨2⟩(&0, y) ∧ "+
						"        plane_convolution(tap_maximum(S), tap_maximum(T), x) = «pairCost»(S, T, x, y)) ∧ "+
						"(∃E:set(num → real). "+
						"    finite(E) ∧ "+
						"    E ≠ ∅ ∧ "+
						"    (∀x:(num → real). "+
						"        vec⟨2⟩(&0, x) ⇒ "+
						"        plane_convolution(tap_maximum(S), tap_maximum(T), x) = tap_maximum(E, x)))",
					By(finiteS, nonemptyS, finiteT, nonemptyT, startBound, MatchingTaps.At(S, T, f, g)))
				projection := a.Conjuncts(
					matching,
					"Each convolution value is attained",
					"A finite table represents the values")
				E, represented := a.UnpackAs[profileTable](projection[1], "E")
				table := a.Conjuncts(
					represented,
					"The projected table is finite",
					"The projected table is nonempty",
					"The tap maximum is the convolution value")
				a.Take(E)
				a.Show(
					"The projected table represents the least split costs",
					SplitConjAll(
						Case(
							"The table is finite",
							By(table[0])),
						Case(
							"The table is nonempty",
							By(table[1])),
						Case(
							"The maximum value is attained and bounds all splits",
							Derive(func(b *Argument) {
								x := b.FixAs[profilePoint]("x")
								xPlane := b.Assume()
								b.Show(
									"Identify the least split cost at this point",
									SplitConj(
										Case(
											"A split attains the tap maximum",
											By(xPlane, projection[0].At(x), table[2].At(x))),
										Case(
											"The maximum is a lower bound for every split",
											Derive(func(c *Argument) {
												m, lower := c.UnpackAs[Real](GroupPremises(xPlane, bounded.At(x)), "m")
												c.Show(
													"The bounded split infimum lies below every split cost",
													By(xPlane, table[2].At(x), lower, At(splitInfimum, f, g, x, m)))
											}))))
							}))))
			})
			perturbation := ctx.Lemma(Statement{
				Binders: "∀f g u v:((num → real) → real). ∀x y:(num → real). ∀e₁ e₂:real.",
				Hypotheses: []string{
					"vec⟨2⟩(&0, x)", "vec⟨2⟩(&0, y)", "plane_convolution(f, g, x) = «cost»(f, g, x, y)",
					"∀z:(num → real). vec⟨2⟩(&0, z) ⇒ plane_convolution(f, g, x) ≤ «cost»(f, g, x, z)",
					"∀z:(num → real). vec⟨2⟩(&0, z) ⇒ |u(z) - f(z)| ≤ e₁ ∧ |v(z) - g(z)| ≤ e₂",
				},
				Conclusion: "|plane_convolution(f, g, x) - plane_convolution(u, v, x)| ≤ e₁ + e₂",
			}, func(
				a *Argument,
				f, g, u, v *Arrow[profilePoint, Real],
				x, y *Expr[profilePoint],
				e1, e2 *Expr[Real],
				xPlane, yPlane, attained, originalLower, errors Fact,
			) {
				// Keep the split fixed when comparing its original and perturbed costs.
				costErrors := a.Have(
					"The two pointwise errors add on each split",
					Statement{
						Binders:    "∀z:(num → real).",
						Hypotheses: []string{"vec⟨2⟩(&0, z)"},
						Conclusion: "-(e₁ + e₂) ≤ «cost»(u, v, x, z) - «cost»(f, g, x, z) ∧ " +
							"«cost»(u, v, x, z) - «cost»(f, g, x, z) ≤ e₁ + e₂",
					},
					Derive(func(b *Argument) {
						z := b.FixAs[profilePoint]("z")
						zPlane := b.Assume()
						diff := b.TermAs[profilePoint]("vec_add(real_sub, x, z)")
						diffPlane := b.Have(
							"The second argument is a plane point",
							"vec⟨2⟩(&0, vec_add(real_sub, x, z))",
							By(xPlane, zPlane, At(planeDifference, x, z)))
						left := b.Have(
							"The first perturbation lies between its signed bounds",
							"-e₁ ≤ u(z) - f(z) ∧ u(z) - f(z) ≤ e₁",
							By(zPlane, errors.At(z), real_sgn_abs.AbsBounds.At(b.TermAs[Real]("u(z) - f(z)"), e1)))
						right := b.Have(
							"The second perturbation lies between its signed bounds",
							"-e₂ ≤ v(vec_add(real_sub, x, z)) - g(vec_add(real_sub, x, z)) ∧ "+
								"v(vec_add(real_sub, x, z)) - g(vec_add(real_sub, x, z)) ≤ e₂",
							By(
								diffPlane,
								errors.At(diff),
								real_sgn_abs.AbsBounds.At(
									b.TermAs[Real]("v(vec_add(real_sub, x, z)) - g(vec_add(real_sub, x, z))"), e2)))
						b.Show(
							"Add both error bounds",
							ByArith(left, right))
					}))
				lower := a.TermAs[Real]("plane_convolution(f, g, x) - (e₁ + e₂)")
				lowerAtSplit := a.Have(
					"The original minimum minus the error bounds every perturbed split",
					"∀z:(num → real). vec⟨2⟩(&0, z) ⇒ plane_convolution(f, g, x) - (e₁ + e₂) ≤ «cost»(u, v, x, z)",
					Derive(func(b *Argument) {
						z := b.FixAs[profilePoint]("z")
						zPlane := b.Assume()
						b.Show(
							"Use the minimum and the lower error bound",
							ByArith(zPlane, costErrors.At(z), originalLower.At(z)))
					}))
				perturbedConvolution := a.Conjuncts(
					GroupPremises(lowerAtSplit, xPlane, At(splitInfimum, u, v, x, lower)),
					"The perturbed infimum is at most every perturbed split cost",
					"The original convolution minus the error lies below the perturbed infimum")
				upperConvolution := a.Have(
					"The perturbed cost at the original minimizer bounds the perturbed convolution",
					"plane_convolution(u, v, x) ≤ plane_convolution(f, g, x) + (e₁ + e₂)",
					ByArith(perturbedConvolution[0].At(y), attained, yPlane, costErrors.At(y)))
				a.Show(
					"The two one-sided bounds give the absolute error",
					ByArith(
						perturbedConvolution[1],
						upperConvolution,
						real_sgn_abs.AbsBounds.At(
							a.TermAs[Real]("plane_convolution(f, g, x) - plane_convolution(u, v, x)"),
							a.TermAs[Real]("e₁ + e₂"))))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				f, g *Arrow[profilePoint, Real],
				profileF, profileG, boundedAtOne Fact,
			) {
				w, m, bounded := a.Unpack2As[profilePoint, Real](boundedAtOne, "w", "m")
				givenBound := a.Conjuncts(
					bounded,
					"The given point lies in the plane",
					"Every split at the given point respects the bound")
				C, firstRepresentation := a.UnpackAs[profileTables](a.Unfolded(profileF, PlProfileDef), "C")
				D, secondRepresentation := a.UnpackAs[profileTables](a.Unfolded(profileG, PlProfileDef), "D")
				first := a.Conjuncts(
					firstRepresentation,
					"The first family is finite",
					"The first family is nonempty",
					"Each first table is finite and nonempty",
					"The first profile is the minimum of its tap maxima")
				second := a.Conjuncts(
					secondRepresentation,
					"The second family is finite",
					"The second family is nonempty",
					"Each second table is finite and nonempty",
					"The second profile is the minimum of its tap maxima")
				everywhere := a.Have(
					"The convolution has a finite lower bound at each point",
					"∀x:(num → real). vec⟨2⟩(&0, x) ⇒ ∃r:real. ∀y:(num → real). vec⟨2⟩(&0, y) ⇒ r ≤ «cost»(f, g, x, y)",
					By(profileG, givenBound[0], givenBound[1], At(transportBound, f, g, w, m)))
				represented := a.Have(
					"At a plane point both profiles are read as minima of finite tables",
					"∀x:(num → real). vec⟨2⟩(&0, x) ⇒ f(x) = «tableMinimum»(C, x) ∧ g(x) = «tableMinimum»(D, x)",
					Derive(func(b *Argument) {
						x := b.FixAs[profilePoint]("x")
						xPlane := b.Assume()
						b.Show(
							"Read both representations at the point",
							By(xPlane, first[3].At(x), second[3].At(x)))
					}))
				available := a.Have(
					"Each input pair has a projected table of least split costs",
					Statement{
						Binders:    "∀p:prod(set(num → real), set(num → real)).",
						Hypotheses: []string{"p ∈ set_cross(C, D)"},
						Conclusion: "∃E:set(num → real). finite(E) ∧ E ≠ ∅ ∧ «attainedTable»(fst(p), snd(p), E)",
					},
					Derive(func(b *Argument) {
						p := b.FixAs[profileTablePair]("p")
						inPairs := b.Assume()
						S := b.TermAs[profileTable]("fst(p)")
						T := b.TermAs[profileTable]("snd(p)")
						fromInputs := b.Have(
							"The two projections are actual input tables",
							"fst(p) ∈ C ∧ snd(p) ∈ D",
							By(inPairs, set_product.InCrossProjections.At(C, D, p)))
						pairFinite := b.Have(
							"Both tables are finite and nonempty",
							"finite(fst(p)) ∧ fst(p) ≠ ∅ ∧ finite(snd(p)) ∧ snd(p) ≠ ∅",
							By(fromInputs, first[2].At(S), second[2].At(T)))
						pairBound := b.Have(
							"At each point the original bound also bounds the pair",
							Statement{
								Binders:    "∀x:(num → real).",
								Hypotheses: []string{"vec⟨2⟩(&0, x)"},
								Conclusion: "∃r:real. ∀y:(num → real). vec⟨2⟩(&0, y) ⇒ r ≤ «pairCost»(fst(p), snd(p), x, y)",
							},
							Derive(func(c *Argument) {
								x := c.FixAs[profilePoint]("x")
								xPlane := c.Assume()
								r, lower := c.UnpackAs[Real](GroupPremises(xPlane, everywhere.At(x)), "r")
								c.Take(r)
								y := c.FixAs[profilePoint]("y")
								yPlane := c.Assume()
								costOrder := c.Have(
									"The pair cost lies above the original cost at the split",
									"«cost»(f, g, x, y) ≤ «pairCost»(fst(p), snd(p), x, y)",
									By(
										first[0],
										first[1],
										second[0],
										second[1],
										represented,
										xPlane,
										yPlane,
										fromInputs,
										At(pairCosts, C, D, f, g, x, y)))
								c.Show(
									"The lower bound carries over to this split",
									ByArith(yPlane, lower.At(y), costOrder))
							}))
						b.Show(
							"Project the epigraph of this pair",
							By(pairFinite, givenBound[0], pairBound, At(projectPair, S, T, w)))
					}))
				H, chosen := a.ObtainAs[Fun[profileTablePair, profileTable]](
					"Choose a projected table for every actual pair",
					"∃H:(prod(set(num → real), set(num → real)) → set(num → real)). "+
						"∀p:prod(set(num → real), set(num → real)). "+
						"    p ∈ set_cross(C, D) ⇒ finite(H(p)) ∧ H(p) ≠ ∅ ∧ «attainedTable»(fst(p), snd(p), H(p))",
					Named("H"),
					By(available))
				pairFamily := a.TermAs[Set[profileTablePair]]("set_cross(C, D)")
				G, imageDef := a.LetAs[profileTables]("G", "image(H, set_cross(C, D))")
				finitePairs := a.Have(
					"The set of input pairs is finite",
					"finite(set_cross(C, D))",
					By(first[0], second[0], finite_set.FiniteProduct.At(C, D)))
				nonemptyPairs := a.Have(
					"The set of input pairs is nonempty",
					"set_cross(C, D) ≠ ∅",
					By(first[1], second[1], set_product.CrossEmptyIff.At(C, D)))
				finiteG := a.Have(
					"The image of the finite pair set is finite",
					"finite(G)",
					By(Normalized, imageDef, finitePairs, finite_set.FiniteImage.At(H, pairFamily)))
				nonemptyG := a.Have(
					"An actual pair supplies a projected table",
					"G ≠ ∅",
					BySets(imageDef, nonemptyPairs))
				sources := a.Have(
					"Every output table comes from an actual input pair",
					Statement{
						Binders:    "∀E:set(num → real).",
						Hypotheses: []string{"E ∈ G"},
						Conclusion: "∃p:prod(set(num → real), set(num → real)). p ∈ set_cross(C, D) ∧ E = H(p)",
					},
					Derive(func(b *Argument) {
						E := b.FixAs[profileTable]("E")
						inOutput := b.Assume()
						b.Show(
							"Read membership in the image of the pair set",
							By(imageDef, inOutput, set_basic.InImage.At(H, pairFamily, E)))
					}))
				included := a.Have(
					"Every actual pair contributes its chosen table to the image",
					"∀p:prod(set(num → real), set(num → real)). p ∈ set_cross(C, D) ⇒ H(p) ∈ G",
					Derive(func(b *Argument) {
						b.FixAs[profileTablePair]("p")
						inPairs := b.Assume()
						b.Show(
							"Use the image of the given pair",
							BySets(imageDef, inPairs))
					}))
				tableGuards := a.Have(
					"All tables in the image are finite and nonempty",
					"∀E:set(num → real). E ∈ G ⇒ finite(E) ∧ E ≠ ∅",
					Derive(func(b *Argument) {
						E := b.FixAs[profileTable]("E")
						inOutput := b.Assume()
						p, source := b.UnpackAs[profileTablePair](GroupPremises(inOutput, sources.At(E)), "p")
						b.Show(
							"Use the finite nonempty table of the originating pair",
							By(source, chosen.At(p)))
					}))
				identity := a.Have(
					"The minimum over projected tables is the attained convolution",
					Statement{
						Binders:    "∀x:(num → real).",
						Hypotheses: []string{"vec⟨2⟩(&0, x)"},
						Conclusion: "plane_convolution(f, g, x) = «tableMinimum»(G, x) ∧ " +
							"(∃y:(num → real). vec⟨2⟩(&0, y) ∧ plane_convolution(f, g, x) = «cost»(f, g, x, y)) ∧ " +
							"(∀y:(num → real). vec⟨2⟩(&0, y) ⇒ plane_convolution(f, g, x) ≤ «cost»(f, g, x, y))",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[profilePoint]("x")
						xPlane := b.Assume()
						minimum := b.TermAs[Real]("«tableMinimum»(G, x)")
						costs := b.TermAs[Set[Real]]("«splitCosts»(f, g, x)")
						extrema := b.Conjuncts(
							GroupPremises(finiteG, nonemptyG,
								At(finiteMinimum, G, b.TermAs[Fun[profileTable, Real]]("λE:set(num → real). tap_maximum(E, x)"))),
							"A projected table attains the finite minimum",
							"Every projected tap maximum lies above the finite minimum")
						lower := b.Have(
							"Every split of the original profiles costs at least the finite minimum",
							"∀z:(num → real). vec⟨2⟩(&0, z) ⇒ «tableMinimum»(G, x) ≤ «cost»(f, g, x, z)",
							Derive(func(c *Argument) {
								z := c.FixAs[profilePoint]("z")
								zPlane := c.Assume()
								S, T, exactCost := c.Obtain2As[profileTable, profileTable](
									"Choose the pair attaining the two input profile values at this split",
									"∃S T:set(num → real). S ∈ C ∧ T ∈ D ∧ «cost»(f, g, x, z) = «pairCost»(S, T, x, z)",
									Named("S", "T"),
									By(
										first[0],
										first[1],
										second[0],
										second[1],
										represented,
										xPlane,
										zPlane,
										At(pairCosts, C, D, f, g, x, z)))
								p := c.TermAs[profileTablePair]("(S, T)")
								E := c.TermAs[profileTable]("H((S, T))")
								inPairs := c.Have(
									"The minimizing tables form an actual input pair",
									"(S, T) ∈ set_cross(C, D)",
									By(exactCost, set_product.InCross.At(C, D, S, T)))
								inOutput := c.Have(
									"The pair's table is among the projected tables",
									"H((S, T)) ∈ G",
									By(inPairs, included.At(p)))
								projectedLower := c.Have(
									"This pair's least split cost lies below the original split cost",
									"tap_maximum(H((S, T)), x) ≤ «cost»(f, g, x, z)",
									By(inPairs, xPlane, zPlane, chosen.At(p), exactCost, pairs.Fst.At(S, T), pairs.Snd.At(S, T)))
								c.Show(
									"The finite minimum is at most this pair's projected value",
									ByArith(inOutput, extrema[1].At(E), projectedLower))
							}))
						_, attained := b.ObtainAs[profilePoint](
							"A minimizing projected table supplies a minimizing original split",
							"∃y:(num → real). vec⟨2⟩(&0, y) ∧ «tableMinimum»(G, x) = «cost»(f, g, x, y)",
							Named("y"),
							Derive(func(c *Argument) {
								E, leastTable := c.UnpackAs[profileTable](extrema[0], "E")
								source := c.Have(
									"The least projected table comes from some actual pair",
									"∃p:prod(set(num → real), set(num → real)). p ∈ set_cross(C, D) ∧ E = H(p)",
									By(leastTable, sources.At(E)))
								p, input := c.UnpackAs[profileTablePair](source, "p")
								z, lifted := c.ObtainAs[profilePoint](
									"The originating pair attains its minimum at a split",
									"∃z:(num → real). vec⟨2⟩(&0, z) ∧ «tableMinimum»(G, x) = «pairCost»(fst(p), snd(p), x, z)",
									Named("z"),
									By(input, xPlane, chosen.At(p), leastTable))
								split := c.Conjuncts(
									lifted,
									"The lifted split lies in the plane",
									"Its pair cost is the finite minimum")
								fromInputs := c.Have(
									"The originating pair consists of two input tables",
									"fst(p) ∈ C ∧ snd(p) ∈ D",
									By(input, set_product.InCrossProjections.At(C, D, p)))
								originalUpper := c.Have(
									"The original profile cost is at most the pair cost at the lifted split",
									"«cost»(f, g, x, z) ≤ «pairCost»(fst(p), snd(p), x, z)",
									By(
										first[0],
										first[1],
										second[0],
										second[1],
										represented,
										xPlane,
										split[0],
										fromInputs,
										At(pairCosts, C, D, f, g, x, z)))
								c.Take(z)
								c.Show(
									"The original split cost equals the finite minimum",
									ByArith(split[0], lower.At(z), split[1], originalUpper))
							}))
						member := b.Have(
							"The attained value belongs to the original cost set",
							"«tableMinimum»(G, x) ∈ «splitCosts»(f, g, x)",
							BySets(attained))
						least := b.Have(
							"The attained value bounds the original cost set below",
							"∀r:real. r ∈ «splitCosts»(f, g, x) ⇒ «tableMinimum»(G, x) ≤ r",
							Derive(func(c *Argument) {
								c.FixAs[Real]("r")
								z, split := c.UnpackAs[profilePoint](c.Assume(), "z")
								c.Show(
									"Use the lower bound at the split producing this cost",
									By(split, lower.At(z)))
							}))
						convolution := b.Have(
							"The infimum of the split costs equals their least element",
							"plane_convolution(f, g, x) = «tableMinimum»(G, x)",
							By(
								member,
								least,
								real_sup_inf.InfUniqueAttained.At(costs, minimum),
								finite_polyhedra.PlaneConvolutionDef.At(f, g, x)))
						b.Show(
							"The projected-family minimum is the least split cost and is attained",
							By(convolution, attained, lower))
					}))
				a.Show(
					"The convolution is a profile, is attained, and obeys the uniform error bound",
					SplitConjAll(
						Case(
							"The chosen projected family represents the convolution",
							Simp(Fwd(PlProfileDef)),
							Derive(func(b *Argument) {
								b.Take(G)
								b.Show(
									"Read the convolution as the pointwise finite minimum",
									By(finiteG, nonemptyG, tableGuards, identity))
							})),
						Case(
							"Each plane point has an attaining split",
							Derive(func(b *Argument) {
								x := b.FixAs[profilePoint]("x")
								plane := b.Assume()
								b.Show(
									"Use the attained finite minimum at this point",
									By(plane, identity.At(x)))
							})),
						Case(
							"The perturbation estimate uses an original minimizing split",
							Derive(func(b *Argument) {
								u := b.FixAs[Fun[profilePoint, Real]]("u")
								v := b.FixAs[Fun[profilePoint, Real]]("v")
								ea := b.FixAs[Real]("a")
								eb := b.FixAs[Real]("b")
								errorBounds := b.Assume()
								x := b.FixAs[profilePoint]("x")
								plane := b.Assume()
								y, attained := b.ObtainAs[profilePoint](
									"Choose a split attaining the original convolution",
									"∃y:(num → real). vec⟨2⟩(&0, y) ∧ plane_convolution(f, g, x) = «cost»(f, g, x, y)",
									Named("y"),
									By(plane, identity.At(x)))
								b.Show(
									"Apply the perturbation estimate at the original minimizer",
									By(plane, identity.At(x), errorBounds, attained, At(perturbation, f, g, u, v, x, y, ea, eb)))
							}))))
			})
		}),
})}
