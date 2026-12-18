package pl_profiles

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// The types the chapter's terms live at: a point of the plane (a tap is
// one too, its slope in the first two coordinates and its intercept in
// the third), a table of taps, a family of tables, and a choice of one
// tap from each table of a family.
type (
	planeVector = Fun[Nat, Real]
	tapTable    = Set[planeVector]
	tableFamily = Set[tapTable]
	tapChoice   = Fun[tapTable, planeVector]
)

// ProfileLipschitz — a piecewise-linear profile is Lipschitz on the plane.
// Read through a finite family of tables, each tap moves by at most its
// slope norm times the distance, so each table maximum, and the least of
// them, moves by at most the largest slope norm of any table times the
// distance; the bound read both ways bounds the difference of two values.
var ProfileLipschitz = profileLipschitzThm{family.Add(registry.ProofEntry{
	Name: "ProfileLipschitz",
	Key:  "prop_dd706f020473abb",
	Build: family.Sections(Statement{
		Binders: "∀f:((num → real) → real).",
		Hypotheses: []string{
			"pl_profile(f)",
		},
		Conclusion: "∃L:real. ∀x y:(num → real). " +
			"    vec⟨2⟩(&0, x) ∧ vec⟨2⟩(&0, y) ⇒ |f(x) - f(y)| ≤ L * dist⟨2⟩(x, y)",
		Abbrev: Abbrev{
			{Name: "slopeBound", Text: "λC:set(set(num → real)). " +
				"    sup(image(λS:set(num → real). sup(image(λu:(num → real). ‖u‖_2, S)), C))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			vectorExtrema := real_sup_inf.FiniteImageExtrema.Inst[planeVector]()
			tableExtrema := real_sup_inf.FiniteImageExtrema.Inst[tapTable]()

			tableLipschitz := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real). ∀x y:(num → real). ∀L:real.",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
					"∀u:(num → real). u ∈ S ⇒ ‖u‖_2 ≤ L",
				},
				Conclusion: "tap_maximum(S, x) ≤ tap_maximum(S, y) + L * dist⟨2⟩(x, y)",
			}, func(
				a *Argument,
				S *Expr[tapTable],
				x, y *Arrow[Nat, Real],
				L *Expr[Real],
				finiteS, inhabited, slopes Fact,
			) {
				two := a.TermAs[Nat]("2")
				distance := a.Have(
					"the distance is nonnegative",
					"&0 ≤ dist⟨2⟩(x, y)",
					By(
						euclidean.VecDistDef.At(a.VecAt[Real](two, "x"), a.VecAt[Real](two, "y")),
						euclidean.NormNonneg.At(a.VecAt[Real](two, "vec_sub(real_sub, x, y)"))))
				taps := a.Have(
					"each tap of S moves by at most L times the distance",
					"∀u:(num → real). u ∈ S ⇒ plane_tap(u, x) ≤ plane_tap(u, y) + L * dist⟨2⟩(x, y)",
					Derive(func(b *Argument) {
						u := b.FixAs[planeVector]("u")
						inS := b.Assume()
						scaled := b.Have(
							"its slope norm is at most L, and the distance is nonnegative",
							"dist⟨2⟩(x, y) * ‖u‖_2 ≤ dist⟨2⟩(x, y) * L",
							By(
								distance,
								GroupPremises(inS, slopes.At(u)),
								real_order_ring.LessEqMulLeft.At(b.TermAs[Real]("dist⟨2⟩(x, y)"), b.TermAs[Real]("‖u‖_2"), L)))
						b.Show(
							"so the tap's own bound gives it",
							ByArith(scaled, TapLipschitz.At(u, x, y)))
					}))
				maxima := a.Have(
					"taking the largest value over S keeps the bound",
					"sup(image(λu:(num → real). plane_tap(u, x), S)) ≤ "+
						"sup(image(λu:(num → real). plane_tap(u, y), S)) + L * dist⟨2⟩(x, y)",
					By(
						finiteS,
						inhabited,
						taps,
						At(
							real_sup_inf.FiniteImageExtremaBound.Inst[planeVector](),
							S,
							a.TermAs[Fun[planeVector, Real]]("λu:(num → real). plane_tap(u, x)"),
							a.TermAs[Fun[planeVector, Real]]("λu:(num → real). plane_tap(u, y)"),
							a.TermAs[Real]("L * dist⟨2⟩(x, y)"))))
				a.Show(
					"the table maxima are those largest values",
					ByArith(maxima, TapMaximumImage.At(S, x), TapMaximumImage.At(S, y)))
			})
			familySlope := ctx.Lemma(Statement{
				Binders: "∀C:set(set(num → real)). ∀S:set(num → real). ∀u:(num → real).",
				Hypotheses: []string{
					"finite(C)",
					"C ≠ ∅",
					"∀S:set(num → real). S ∈ C ⇒ finite(S) ∧ S ≠ ∅",
					"S ∈ C",
					"u ∈ S",
				},
				Conclusion: "‖u‖_2 ≤ «slopeBound»(C)",
			}, func(
				a *Argument,
				C *Expr[tableFamily],
				family Fact,
				S *Expr[tapTable],
				inC Fact,
				u *Arrow[Nat, Real],
				inS Fact,
			) {
				table := a.Have(
					"S is finite and inhabited",
					"finite(S) ∧ S ≠ ∅",
					By(family, inC))
				withinTable := a.Have(
					"the largest slope norm of S bounds that of u",
					"‖u‖_2 ≤ sup(image(λu:(num → real). ‖u‖_2, S))",
					By(table, inS, At(vectorExtrema, S, a.TermAs[Fun[planeVector, Real]]("λu:(num → real). ‖u‖_2"))))
				withinFamily := a.Have(
					"the largest of those over C bounds that of S",
					"sup(image(λu:(num → real). ‖u‖_2, S)) ≤ «slopeBound»(C)",
					By(
						family,
						inC,
						At(
							tableExtrema,
							C,
							a.TermAs[Fun[tapTable, Real]]("λS:set(num → real). sup(image(λu:(num → real). ‖u‖_2, S))"))))
				a.Show(
					"the two bounds compose",
					ByArith(withinTable, withinFamily))
			})
			minimumLipschitz := ctx.Lemma(Statement{
				Binders: "∀C:set(set(num → real)). ∀f:((num → real) → real). ∀x y:(num → real).",
				Hypotheses: []string{
					"finite(C)",
					"C ≠ ∅",
					"∀S:set(num → real). S ∈ C ⇒ finite(S) ∧ S ≠ ∅",
					"∀x:(num → real). vec⟨2⟩(&0, x) ⇒ f(x) = inf(image(λS:set(num → real). tap_maximum(S, x), C))",
					"vec⟨2⟩(&0, x)",
					"vec⟨2⟩(&0, y)",
				},
				Conclusion: "f(x) ≤ f(y) + «slopeBound»(C) * dist⟨2⟩(x, y)",
			}, func(
				a *Argument,
				C *Expr[tableFamily],
				family Fact,
				f *Arrow[planeVector, Real],
				values Fact,
				x, y *Arrow[Nat, Real],
				onX, onY Fact,
			) {
				bound := a.TermAs[Real]("«slopeBound»(C)")
				tables := a.Have(
					"each table maximum moves by at most the slope bound times the distance",
					Statement{
						Binders: "∀S:set(num → real).",
						Hypotheses: []string{
							"S ∈ C",
						},
						Conclusion: "tap_maximum(S, x) ≤ tap_maximum(S, y) + «slopeBound»(C) * dist⟨2⟩(x, y)",
					},
					Derive(func(b *Argument) {
						S := b.FixAs[tapTable]("S")
						inC := b.Assume()
						slopes := b.Have(
							"every slope of S is at most the slope bound",
							"∀u:(num → real). u ∈ S ⇒ ‖u‖_2 ≤ «slopeBound»(C)",
							Derive(func(c *Argument) {
								u := c.FixAs[planeVector]("u")
								inS := c.Assume()
								c.Show(
									"u is a tap of a table of C",
									By(family, inC, inS, At(familySlope, C, S, u)))
							}))
						b.Show(
							"so the table's own bound applies",
							By(family, inC, slopes, At(tableLipschitz, S, x, y, bound)))
					}))
				minima := a.Have(
					"taking the least over C keeps the bound",
					"inf(image(λS:set(num → real). tap_maximum(S, x), C)) ≤ "+
						"inf(image(λS:set(num → real). tap_maximum(S, y), C)) + «slopeBound»(C) * dist⟨2⟩(x, y)",
					By(
						family,
						tables,
						At(
							real_sup_inf.FiniteImageExtremaBound.Inst[tapTable](),
							C,
							a.TermAs[Fun[tapTable, Real]]("λS:set(num → real). tap_maximum(S, x)"),
							a.TermAs[Fun[tapTable, Real]]("λS:set(num → real). tap_maximum(S, y)"),
							a.TermAs[Real]("«slopeBound»(C) * dist⟨2⟩(x, y)"))))
				a.Show(
					"f is the least table maximum at x and at y",
					ByArith(minima, GroupPremises(onX, values.At(x)), GroupPremises(onY, values.At(y))))
			})

			return ctx.Theorem(headline, func(a *Argument, f *Arrow[planeVector, Real], profile Fact) {
				two := a.TermAs[Nat]("2")
				C, tables := a.UnpackAs[tableFamily](GroupPremises(profile, ProfileTables.At(f)), "C")
				a.Take(a.TermAs[Real]("«slopeBound»(C)"))
				x := a.FixAs[planeVector]("x")
				y := a.FixAs[planeVector]("y")
				onPlane := a.Assume()
				forward := a.Have(
					"f(x) exceeds f(y) by at most the slope bound times the distance",
					"f(x) ≤ f(y) + «slopeBound»(C) * dist⟨2⟩(x, y)",
					By(tables, onPlane, At(minimumLipschitz, C, f, x, y)))
				backward := a.Have(
					"and f(y) exceeds f(x) by at most as much",
					"f(y) ≤ f(x) + «slopeBound»(C) * dist⟨2⟩(y, x)",
					By(tables, onPlane, At(minimumLipschitz, C, f, y, x)))
				a.Show(
					"the distance is symmetric, so the two bounds bound |f(x) − f(y)|",
					ByArith(
						forward,
						backward,
						euclidean.DistSym.At(a.VecAt[Real](two, "y"), a.VecAt[Real](two, "x")),
						real_sgn_abs.AbsBounds.At(
							a.TermAs[Real]("f(x) - f(y)"), a.TermAs[Real]("«slopeBound»(C) * dist⟨2⟩(x, y)"))))
			})
		}),
})}

// LatticeProfile — a piecewise-linear profile is Lipschitz on the plane,
// and negating it, adding two of them, and changing its argument by
// x ↦ a + r x for a point a of the plane give profiles again. Each is
// read through a finite family of tables: the negation takes, for every
// choice of one tap from each table, the table of the negated choices;
// the sum takes the sums of a table of each; the change of argument
// moves each tap to the tap with slope r times its own and its old value
// at a as intercept. The Lipschitz bound is ProfileLipschitz above.
var LatticeProfile = latticeProfileThm{family.Add(registry.ProofEntry{
	Name: "LatticeProfile",
	Reading: "Finite piecewise-linear profiles are globally Lipschitz and closed " +
		"under addition, negation, translation, reflection and scalar changes of argument.",
	Key: "prop_14cfd459701c05aa",
	Build: family.Sections(Statement{
		Binders: "∀f g:((num → real) → real). ∀a:(num → real). ∀r:real.",
		Hypotheses: []string{
			"pl_profile(f)",
			"pl_profile(g)",
			"vec⟨2⟩(real_of_num(0), a)",
		},
		Conclusion: "pl_profile(λx:(num → real). -f(x)) ∧ " +
			"pl_profile(λx:(num → real). f(x) + g(x)) ∧ " +
			"pl_profile(λx:(num → real). f(λi:num. a(i) + r * x(i))) ∧ " +
			"(∃L:real. ∀x y:(num → real). " +
			"    vec⟨2⟩(real_of_num(0), x) ∧ vec⟨2⟩(real_of_num(0), y) ⇒ |f(x) - f(y)| ≤ L * dist⟨2⟩(x, y))",
		Abbrev: Abbrev{
			{Name: "choices", Text: "λC:set(set(num → real)). " +
				"    indexed_functions(C, λS:set(num → real). λi:num. &0, λS:set(num → real). S)"},
			{Name: "negativeTable", Text: "λC:set(set(num → real)). λh:(set(num → real) → num → real). " +
				"    image(λS:set(num → real). vec_neg(real_neg, h(S)), C)"},
			{Name: "negativeFamily", Text: "λC:set(set(num → real)). " +
				"    image(λh:(set(num → real) → num → real). «negativeTable»(C, h), «choices»(C))"},
			{Name: "tableSum", Text: "λS T:set(num → real). " +
				"    {vec_add(real_add, i, j) | i:(num → real), j:(num → real) | i ∈ S ∧ j ∈ T}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			vectorExtrema := real_sup_inf.FiniteImageExtrema.Inst[planeVector]()
			tableExtrema := real_sup_inf.FiniteImageExtrema.Inst[tapTable]()

			// Tables and their maxima.
			tableMaximum := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real). ∀x:(num → real).",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
				},
				Conclusion: "(∃u:(num → real). u ∈ S ∧ plane_tap(u, x) = tap_maximum(S, x)) ∧ " +
					"(∀u:(num → real). u ∈ S ⇒ plane_tap(u, x) ≤ tap_maximum(S, x))",
			}, func(a *Argument, S *Expr[tapTable], x *Arrow[Nat, Real], table Fact) {
				a.Show(
					"the maximum of a finite inhabited table is the greatest of its taps' values",
					By(
						Normalized,
						table,
						TapMaximumImage.At(S, x),
						At(vectorExtrema, S, a.TermAs[Fun[planeVector, Real]]("λu:(num → real). plane_tap(u, x)"))))
			})
			pairTableMaximum := ctx.Lemma(Statement{
				Binders: "∀S T:set(num → real). ∀x:(num → real).",
				Hypotheses: []string{
					"finite(S)",
					"S ≠ ∅",
					"finite(T)",
					"T ≠ ∅",
				},
				Conclusion: "tap_maximum(«tableSum»(S, T), x) = tap_maximum(S, x) + tap_maximum(T, x)",
			}, func(a *Argument, S, T *Expr[tapTable], x *Arrow[Nat, Real], tables Fact) {
				two := a.TermAs[Nat]("2")
				addsTaps := a.Have(
					"the sum of two taps takes the sum of their values",
					"∀i j:(num → real). plane_tap(vec_add(real_add, i, j), x) = plane_tap(i, x) + plane_tap(j, x)",
					Derive(func(b *Argument) {
						i := b.FixAs[planeVector]("i")
						j := b.FixAs[planeVector]("j")
						b.Show(
							"the dot product and the intercept are both additive",
							Simp(Fwd(finite_polyhedra.PlaneTapDef)),
							ByArith(
								dot.AddLeft.Read(real_ring.CommRing).At(
									b.VecAt[Real](two, "i"),
									b.VecAt[Real](two, "j"),
									b.VecAt[Real](two, "x")),
								vec_space.VecAddDef.At(b.TermAs[Op[Real]]("real_add"), i, j, two)))
					}))
				tap := a.TermAs[Fun[planeVector, Real]]("λu:(num → real). plane_tap(u, x)")
				maxima := a.Have(
					"so the largest value on the sum table is the sum of the largest values",
					"sup(image(λu:(num → real). plane_tap(u, x), «tableSum»(S, T))) = "+
						"sup(image(λu:(num → real). plane_tap(u, x), S)) + sup(image(λu:(num → real). plane_tap(u, x), T))",
					By(
						tables,
						addsTaps,
						At(
							real_sup_inf.FinitePairImageExtrema.Inst(
								TypeBinder.BindA[planeVector](), TypeBinder.BindB[planeVector](), TypeBinder.BindD[planeVector]()),
							S,
							T,
							a.TermAs[tapTable]("«tableSum»(S, T)"),
							a.TermAs[Fun2[planeVector, planeVector, planeVector]](
								"λi:(num → real). λj:(num → real). vec_add(real_add, i, j)"),
							tap,
							tap,
							tap)))
				a.Show(
					"each table maximum is the supremum of its taps' values",
					ByArith(
						maxima,
						TapMaximumImage.At(S, x),
						TapMaximumImage.At(T, x),
						TapMaximumImage.At(a.TermAs[tapTable]("«tableSum»(S, T)"), x)))
			})
			reindexTable := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real). ∀M:((num → real) → num → real). ∀x y:(num → real).",
				Hypotheses: []string{
					"∀u:(num → real). u ∈ S ⇒ plane_tap(M(u), x) = plane_tap(u, y)",
				},
				Conclusion: "tap_maximum(image(M, S), x) = tap_maximum(S, y)",
			}, func(
				a *Argument,
				S *Expr[tapTable],
				M *Arrow[planeVector, planeVector],
				x, y *Arrow[Nat, Real],
				moved Fact,
			) {
				values := a.Have(
					"the values of the moved taps at x are the values of the taps at y",
					"image(λu:(num → real). plane_tap(u, x), image(M, S)) = image(λu:(num → real). plane_tap(u, y), S)",
					By(
						moved,
						At(
							set_basic.ImageTransport.Inst(
								TypeBinder.BindA[planeVector](), TypeBinder.BindB[planeVector](), TypeBinder.BindC[Real]()),
							S,
							a.TermAs[tapTable]("image(M, S)"),
							M,
							a.TermAs[Fun[planeVector, Real]]("λu:(num → real). plane_tap(u, y)"),
							a.TermAs[Fun[planeVector, Real]]("λu:(num → real). plane_tap(u, x)"))))
				a.Show(
					"so the two maxima are one supremum",
					By(values, TapMaximumImage.At(a.TermAs[tapTable]("image(M, S)"), x), TapMaximumImage.At(S, y)))
			})
			reindexFamily := ctx.Lemma(Statement{
				Binders: "∀C:set(set(num → real)). ∀M:((num → real) → num → real).",
				Hypotheses: []string{
					"finite(C)",
					"C ≠ ∅",
					"∀S:set(num → real). S ∈ C ⇒ finite(S) ∧ S ≠ ∅",
				},
				Conclusion: "finite(image(λS:set(num → real). image(M, S), C)) ∧ " +
					"image(λS:set(num → real). image(M, S), C) ≠ ∅ ∧ " +
					"(∀S:set(num → real). S ∈ image(λS:set(num → real). image(M, S), C) ⇒ finite(S) ∧ S ≠ ∅)",
			}, func(a *Argument, C *Expr[tableFamily], M *Arrow[planeVector, planeVector], family Fact) {
				moveTable := a.TermAs[Fun[tapTable, tapTable]]("λS:set(num → real). image(M, S)")
				a.Show(
					"the moved tables are images, of C and of finite inhabited tables",
					SplitConj(
						Case(
							"the moved family is an image of C",
							By(
								family,
								At(
									finite_set.FiniteImageNonempty.Inst(TypeBinder.BindA[tapTable](), TypeBinder.BindB[tapTable]()),
									C,
									moveTable))),
						Case(
							"each moved table is an image of a table of C",
							Derive(func(b *Argument) {
								T := b.FixAs[tapTable]("T")
								moved := b.Assume()
								S, source := b.ObtainAs[tapTable](
									"T is the image of a table S of C",
									"∃S:set(num → real). S ∈ C ∧ T = image(M, S)",
									By(moved, set_basic.InImage.At(moveTable, C, T)))
								b.Show(
									"an image of a finite inhabited table is finite and inhabited",
									By(
										Normalized,
										family,
										source,
										At(
											finite_set.FiniteImageNonempty.Inst(
												TypeBinder.BindA[planeVector](), TypeBinder.BindB[planeVector]()),
											S,
											M)))
							}))))
			})

			// The negated profile.
			negativeChoiceMaximum := ctx.Lemma(
				"∀C:set(set(num → real)). ∀h:(set(num → real) → num → real). ∀x:(num → real). "+
					"    tap_maximum(«negativeTable»(C, h), x) = "+
					"    sup(image(λS:set(num → real). -(plane_tap(h(S), x)), C))",
				func(a *Argument, C *Expr[tableFamily], h *Arrow2[tapTable, Nat, Real], x *Arrow[Nat, Real]) {
					two := a.TermAs[Nat]("2")
					negates := a.Have(
						"negating a chosen tap negates its value",
						"∀S:set(num → real). plane_tap(vec_neg(real_neg, h(S)), x) = -(plane_tap(h(S), x))",
						Derive(func(b *Argument) {
							b.FixAs[tapTable]("S")
							chosen := b.VecAt[Real](two, "h(S)")
							b.Show(
								"the dot product and the intercept both change sign",
								Simp(Fwd(finite_polyhedra.PlaneTapDef)),
								ByArith(
									dot.NegLeft.Read(real_ring.CommRing).At(chosen, b.VecAt[Real](two, "x")),
									vec_space.VecNegDef.At(b.TermAs[Fun[Real, Real]]("real_neg"), b.TermAs[planeVector]("h(S)"), two)))
						}))
					values := a.Have(
						"so the negated choice table takes exactly the negated chosen values",
						"image(λu:(num → real). plane_tap(u, x), «negativeTable»(C, h)) = "+
							"image(λS:set(num → real). -(plane_tap(h(S), x)), C)",
						By(
							negates,
							At(
								set_basic.ImageTransport.Inst(
									TypeBinder.BindA[tapTable](), TypeBinder.BindB[planeVector](), TypeBinder.BindC[Real]()),
								C,
								a.TermAs[tapTable]("«negativeTable»(C, h)"),
								a.TermAs[tapChoice]("λS:set(num → real). vec_neg(real_neg, h(S))"),
								a.TermAs[Fun[tapTable, Real]]("λS:set(num → real). -(plane_tap(h(S), x))"),
								a.TermAs[Fun[planeVector, Real]]("λu:(num → real). plane_tap(u, x)"))))
					a.Show(
						"and its maximum is their supremum",
						By(values, TapMaximumImage.At(a.TermAs[tapTable]("«negativeTable»(C, h)"), x)))
				})
			chooseTaps := indexed_functions.IndexedChoice.Inst(
				TypeBinder.BindA[tapTable](), TypeBinder.BindB[planeVector]())
			negativeFamily := ctx.Lemma(Statement{
				Binders: "∀C:set(set(num → real)).",
				Hypotheses: []string{
					"finite(C)",
					"C ≠ ∅",
					"∀S:set(num → real). S ∈ C ⇒ finite(S) ∧ S ≠ ∅",
				},
				Conclusion: "finite(«negativeFamily»(C)) ∧ " +
					"«negativeFamily»(C) ≠ ∅ ∧ " +
					"(∀S:set(num → real). S ∈ «negativeFamily»(C) ⇒ finite(S) ∧ S ≠ ∅)",
			}, func(a *Argument, C *Expr[tableFamily], family Fact) {
				zero := a.TermAs[tapChoice]("λS:set(num → real). λi:num. &0")
				itself := a.TermAs[Fun[tapTable, tapTable]]("λS:set(num → real). S")
				choices := a.TermAs[Set[tapChoice]]("«choices»(C)")
				negativeTable := a.TermAs[Fun[tapChoice, tapTable]](
					"λh:(set(num → real) → num → real). «negativeTable»(C, h)")
				inhabited := a.Have(
					"each table of C has a tap",
					"∀S:set(num → real). S ∈ C ⇒ ∃u:(num → real). u ∈ S",
					Derive(func(b *Argument) {
						S := b.FixAs[tapTable]("S")
						inC := b.Assume()
						b.Show(
							"a nonempty table has a member",
							By(family, inC, set_basic.MemberNotEmpty.At(S)))
					}))
				choice := a.Have(
					"so one tap can be chosen from each",
					"∃h:(set(num → real) → num → real). h ∈ «choices»(C)",
					By(
						inhabited,
						At(
							chooseTaps,
							C,
							zero,
							itself,
							a.TermAs[Fun2[tapTable, planeVector, Bool]]("λS:set(num → real). λu:(num → real). ⊤"))))
				finiteChoices := a.Have(
					"the choices are finitely many and at least one",
					"finite(«choices»(C)) ∧ «choices»(C) ≠ ∅",
					By(
						family,
						choice,
						indexed_functions.IndexedFunctionsFinite.At(C, zero, itself),
						set_basic.MemberNotEmpty.At(choices)))
				a.Show(
					"their negated tables form a finite inhabited family of finite inhabited tables",
					SplitConj(
						Case(
							"the family, an image of the choices, is finite and inhabited",
							By(
								finiteChoices,
								At(
									finite_set.FiniteImageNonempty.Inst(TypeBinder.BindA[tapChoice](), TypeBinder.BindB[tapTable]()),
									choices,
									negativeTable))),
						Case(
							"each negated table, an image of C, is finite and inhabited",
							Derive(func(b *Argument) {
								T := b.FixAs[tapTable]("T")
								member := b.Assume()
								_, source := b.ObtainAs[tapChoice](
									"T is the negated table of a choice h",
									"∃h:(set(num → real) → num → real). h ∈ «choices»(C) ∧ T = «negativeTable»(C, h)",
									By(member, set_basic.InImage.At(negativeTable, choices, T)))
								b.Show(
									"the image of C under the negated choice is finite and inhabited",
									By(
										family,
										source,
										At(
											finite_set.FiniteImageNonempty.Inst(TypeBinder.BindA[tapTable](), TypeBinder.BindB[planeVector]()),
											C,
											b.TermAs[tapChoice]("λS:set(num → real). vec_neg(real_neg, h(S))"))))
							}))))
			})
			negativeFamilyValue := ctx.Lemma(Statement{
				Binders: "∀C:set(set(num → real)). ∀x:(num → real).",
				Hypotheses: []string{
					"finite(C)",
					"C ≠ ∅",
					"∀S:set(num → real). S ∈ C ⇒ finite(S) ∧ S ≠ ∅",
				},
				Conclusion: "inf(image(λS:set(num → real). tap_maximum(S, x), «negativeFamily»(C))) = " +
					"-inf(image(λS:set(num → real). tap_maximum(S, x), C))",
			}, func(a *Argument, C *Expr[tableFamily], x *Arrow[Nat, Real], family Fact) {
				zero := a.TermAs[tapChoice]("λS:set(num → real). λi:num. &0")
				itself := a.TermAs[Fun[tapTable, tapTable]]("λS:set(num → real). S")
				choices := a.TermAs[Set[tapChoice]]("«choices»(C)")
				maximumAt := a.TermAs[Fun[tapTable, Real]]("λS:set(num → real). tap_maximum(S, x)")
				T, least := a.ObtainAs[tapTable](
					"let T be a table of C with the least maximum",
					"∃T:set(num → real). "+
						"    T ∈ C ∧ tap_maximum(T, x) = inf(image(λS:set(num → real). tap_maximum(S, x), C))",
					By(family, At(tableExtrema, C, maximumAt)))
				lower := a.Have(
					"every negated choice table has maximum at least minus that least maximum",
					Statement{
						Binders: "∀h:(set(num → real) → num → real).",
						Hypotheses: []string{
							"h ∈ «choices»(C)",
						},
						Conclusion: "-inf(image(λS:set(num → real). tap_maximum(S, x), C)) ≤ " +
							"tap_maximum(«negativeTable»(C, h), x)",
					},
					Derive(func(b *Argument) {
						h := b.FixAs[tapChoice]("h")
						choice := b.Assume()
						chosen := b.Have(
							"h chooses a tap of T",
							"h(T) ∈ T",
							By(least, choice, indexed_functions.IndexedFunctionsCoordinate.At(C, zero, itself, T, h)))
						below := b.Have(
							"its value is at most the maximum of T",
							"plane_tap(h(T), x) ≤ tap_maximum(T, x)",
							By(family, least, chosen, At(tableMaximum, T, x)))
						among := b.Have(
							"its negated value is at most the largest negated chosen value",
							"-(plane_tap(h(T), x)) ≤ sup(image(λS:set(num → real). -(plane_tap(h(S), x)), C))",
							By(
								family,
								least,
								At(tableExtrema, C, b.TermAs[Fun[tapTable, Real]]("λS:set(num → real). -(plane_tap(h(S), x))"))))
						b.Show(
							"which is the maximum of the negated choice table",
							ByArith(least, below, among, At(negativeChoiceMaximum, C, h, x)))
					}))
				attained := a.Have(
					"a choice of maximizing taps attains that bound",
					"∃h:(set(num → real) → num → real). "+
						"    h ∈ «choices»(C) ∧ "+
						"    tap_maximum(«negativeTable»(C, h), x) = -inf(image(λS:set(num → real). tap_maximum(S, x), C))",
					Derive(func(b *Argument) {
						maximizers := b.Have(
							"each table of C has a tap attaining its maximum",
							"∀S:set(num → real). S ∈ C ⇒ ∃u:(num → real). u ∈ S ∧ plane_tap(u, x) = tap_maximum(S, x)",
							Derive(func(c *Argument) {
								S := c.FixAs[tapTable]("S")
								inC := c.Assume()
								c.Show(
									"a finite inhabited table attains its maximum",
									By(family, inC, At(tableMaximum, S, x)))
							}))
						h, maximizing := b.ObtainAs[tapChoice](
							"choose a maximizing tap h(S) in each table S of C",
							"∃h:(set(num → real) → num → real). "+
								"    h ∈ «choices»(C) ∧ (∀S:set(num → real). S ∈ C ⇒ plane_tap(h(S), x) = tap_maximum(S, x))",
							By(
								maximizers,
								At(
									chooseTaps,
									C,
									zero,
									itself,
									b.TermAs[Fun2[tapTable, planeVector, Bool]](
										"λS:set(num → real). λu:(num → real). plane_tap(u, x) = tap_maximum(S, x)"))))
						b.Take(h)
						b.Show(
							"its negated table attains the bound",
							SplitConj(
								Case(
									"h is a choice",
									By(maximizing)),
								Case(
									"the maximum of its negated table is minus the least maximum",
									Derive(func(c *Argument) {
										_, largest := c.ObtainAs[tapTable](
											"let U be a table of C where the negated chosen value is largest",
											"∃U:set(num → real). "+
												"    U ∈ C ∧ -(plane_tap(h(U), x)) = sup(image(λS:set(num → real). -(plane_tap(h(S), x)), C))",
											By(
												family,
												At(tableExtrema, C, c.TermAs[Fun[tapTable, Real]]("λS:set(num → real). -(plane_tap(h(S), x))"))))
										attains := c.Have(
											"h(U) attains the maximum of U",
											"plane_tap(h(U), x) = tap_maximum(U, x)",
											By(maximizing, largest))
										aboveLeast := c.Have(
											"which is at least the least maximum",
											"inf(image(λS:set(num → real). tap_maximum(S, x), C)) ≤ tap_maximum(U, x)",
											By(family, largest, At(tableExtrema, C, maximumAt)))
										bound := c.Have(
											"and the maximum is at least minus the least maximum",
											"-inf(image(λS:set(num → real). tap_maximum(S, x), C)) ≤ tap_maximum(«negativeTable»(C, h), x)",
											By(maximizing, lower.At(h)))
										c.Show(
											"so the two are equal",
											ByArith(attains, aboveLeast, largest, bound, At(negativeChoiceMaximum, C, h, x)))
									}))))
					}))
				values := a.Have(
					"the values of the negated family are the maxima of the negated choice tables",
					"image(λS:set(num → real). tap_maximum(S, x), «negativeFamily»(C)) = "+
						"image(λh:(set(num → real) → num → real). tap_maximum(«negativeTable»(C, h), x), «choices»(C))",
					By(
						At(
							set_basic.ImageTransport.Inst(
								TypeBinder.BindA[tapChoice](), TypeBinder.BindB[tapTable](), TypeBinder.BindC[Real]()),
							choices,
							a.TermAs[tableFamily]("«negativeFamily»(C)"),
							a.TermAs[Fun[tapChoice, tapTable]]("λh:(set(num → real) → num → real). «negativeTable»(C, h)"),
							a.TermAs[Fun[tapChoice, Real]](
								"λh:(set(num → real) → num → real). tap_maximum(«negativeTable»(C, h), x)"),
							maximumAt)))
				leastValue := a.Have(
					"and the least of those is minus the least maximum of C",
					"inf(image(λh:(set(num → real) → num → real). tap_maximum(«negativeTable»(C, h), x), "+
						"        «choices»(C))) = "+
						"-inf(image(λS:set(num → real). tap_maximum(S, x), C))",
					By(
						attained,
						lower,
						At(
							real_sup_inf.InfImageAttained.Inst[tapChoice](),
							choices,
							a.TermAs[Fun[tapChoice, Real]](
								"λh:(set(num → real) → num → real). tap_maximum(«negativeTable»(C, h), x)"),
							a.TermAs[Real]("-inf(image(λS:set(num → real). tap_maximum(S, x), C))"))))
				a.Show(
					"so the negated family represents minus the least maximum",
					By(values, leastValue))
			})
			negated := ctx.Lemma(Statement{
				Binders: "∀f:((num → real) → real).",
				Hypotheses: []string{
					"pl_profile(f)",
				},
				Conclusion: "pl_profile(λx:(num → real). -f(x))",
			}, func(a *Argument, f *Arrow[planeVector, Real], profile Fact) {
				C, tables := a.UnpackAs[tableFamily](GroupPremises(profile, ProfileTables.At(f)), "C")
				family := a.Have(
					"the negated choice tables of C form a finite inhabited family of finite inhabited tables",
					"finite(«negativeFamily»(C)) ∧ "+
						"«negativeFamily»(C) ≠ ∅ ∧ "+
						"(∀S:set(num → real). S ∈ «negativeFamily»(C) ⇒ finite(S) ∧ S ≠ ∅)",
					By(tables, At(negativeFamily, C)))
				values := a.Have(
					"at each point of the plane −f is their least maximum",
					Statement{
						Binders:    "∀x:(num → real).",
						Hypotheses: []string{"vec⟨2⟩(&0, x)"},
						Conclusion: "-f(x) = inf(image(λS:set(num → real). tap_maximum(S, x), «negativeFamily»(C)))",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[planeVector]("x")
						onX := b.Assume()
						b.Show(
							"f is the least maximum of C there",
							ByArith(tables, onX, At(negativeFamilyValue, C, x)))
					}))
				a.Show(
					"so −f is a profile",
					By(
						family,
						values,
						ProfileFromTables.At(
							a.TermAs[Fun[planeVector, Real]]("λx:(num → real). -f(x)"),
							a.TermAs[tableFamily]("«negativeFamily»(C)"))))
			})

			// The sum of two profiles.
			summed := ctx.Lemma(Statement{
				Binders: "∀f g:((num → real) → real).",
				Hypotheses: []string{
					"pl_profile(f)",
					"pl_profile(g)",
				},
				Conclusion: "pl_profile(λx:(num → real). f(x) + g(x))",
			}, func(a *Argument, f, g *Arrow[planeVector, Real], fProfile, gProfile Fact) {
				C, fTables := a.UnpackAs[tableFamily](GroupPremises(fProfile, ProfileTables.At(f)), "C")
				D, gTables := a.UnpackAs[tableFamily](GroupPremises(gProfile, ProfileTables.At(g)), "D")
				R, sums := a.LetAs[tableFamily](
					"R",
					"{«tableSum»(S, T) | S:set(num → real), T:set(num → real) | S ∈ C ∧ T ∈ D}")
				sumTable := a.TermAs[Fun2[tapTable, tapTable, tapTable]]("λS T:set(num → real). «tableSum»(S, T)")
				family := a.Have(
					"the sums of a table of C and a table of D are finitely many and at least one",
					"finite(R) ∧ R ≠ ∅",
					By(
						fTables,
						gTables,
						sums,
						At(
							finite_set.FinitePairImageNonempty.Inst(
								TypeBinder.BindA[tapTable](), TypeBinder.BindB[tapTable](), TypeBinder.BindC[tapTable]()),
							C,
							D,
							sumTable)))
				tables := a.Have(
					"each is a finite inhabited table",
					"∀V:set(num → real). V ∈ R ⇒ finite(V) ∧ V ≠ ∅",
					Derive(func(b *Argument) {
						b.FixAs[tapTable]("V")
						inR := b.Assume()
						S, T, source := b.Unpack2As[tapTable, tapTable](b.Simplified(inR, Fwd(sums)), "S", "T")
						b.Show(
							"the sums of two finite inhabited tables are finite and inhabited",
							By(
								fTables,
								gTables,
								source,
								At(
									finite_set.FinitePairImageNonempty.Inst(
										TypeBinder.BindA[planeVector](), TypeBinder.BindB[planeVector](), TypeBinder.BindC[planeVector]()),
									S,
									T,
									b.TermAs[Fun2[planeVector, planeVector, planeVector]](
										"λi:(num → real). λj:(num → real). vec_add(real_add, i, j)"))))
					}))
				values := a.Have(
					"at each point of the plane f + g is their least maximum",
					Statement{
						Binders:    "∀x:(num → real).",
						Hypotheses: []string{"vec⟨2⟩(&0, x)"},
						Conclusion: "f(x) + g(x) = inf(image(λS:set(num → real). tap_maximum(S, x), R))",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[planeVector]("x")
						onX := b.Assume()
						maximumAt := b.TermAs[Fun[tapTable, Real]]("λS:set(num → real). tap_maximum(S, x)")
						adds := b.Have(
							"the maximum of a sum table is the sum of the maxima",
							Statement{
								Binders: "∀S T:set(num → real).",
								Hypotheses: []string{
									"S ∈ C",
									"T ∈ D",
								},
								Conclusion: "tap_maximum(«tableSum»(S, T), x) = tap_maximum(S, x) + tap_maximum(T, x)",
							},
							Derive(func(c *Argument) {
								S := c.FixAs[tapTable]("S")
								T := c.FixAs[tapTable]("T")
								sources := c.Assume()
								c.Show(
									"both tables are finite and inhabited",
									By(fTables, gTables, sources, At(pairTableMaximum, S, T, x)))
							}))
						least := b.Have(
							"so the least maximum over R is the sum of the least maxima over C and D",
							"inf(image(λS:set(num → real). tap_maximum(S, x), R)) = "+
								"inf(image(λS:set(num → real). tap_maximum(S, x), C)) + "+
								"inf(image(λS:set(num → real). tap_maximum(S, x), D))",
							By(
								fTables,
								gTables,
								sums,
								adds,
								At(
									real_sup_inf.FinitePairImageExtrema.Inst(
										TypeBinder.BindA[tapTable](), TypeBinder.BindB[tapTable](), TypeBinder.BindD[tapTable]()),
									C,
									D,
									R,
									sumTable,
									maximumAt,
									maximumAt,
									maximumAt)))
						b.Show(
							"f and g are the least maxima over C and over D",
							ByArith(fTables, gTables, least, onX))
					}))
				a.Show(
					"so f + g is a profile",
					By(
						family,
						tables,
						values,
						ProfileFromTables.At(a.TermAs[Fun[planeVector, Real]]("λx:(num → real). f(x) + g(x)"), R)))
			})

			// The change of argument x ↦ a + r x.
			vectorSum := ctx.Lemma(
				"∀a x:(num → real). ∀r:real. "+
					"    (λi:num. a(i) + r * x(i)) = vec_add(real_add, a, vec_scalar_mul(real_mul, r, x))",
				func(arg *Argument, a, x *Arrow[Nat, Real], r *Expr[Real]) {
					scaled := arg.TermAs[planeVector]("vec_scalar_mul(real_mul, r, x)")
					arg.Show(
						"the two agree at every index",
						Funext(),
						arg.ForEach(func(i *Expr[Nat]) Action {
							return By(
								vec_space.VecAddDef.At(arg.TermAs[Op[Real]]("real_add"), a, scaled, i),
								vec_space.VecScalarMulDef.At(arg.TermAs[Op[Real]]("real_mul"), r, x, i))
						}))
				})
			movedTap := ctx.Lemma(
				"∀a u x:(num → real). ∀r:real. "+
					"    plane_tap(λi:num. COND(i = 2, plane_tap(u, a), r * u(i)), x) = "+
					"    plane_tap(u, λi:num. a(i) + r * x(i))",
				func(arg *Argument, a, u, x *Arrow[Nat, Real], r *Expr[Real]) {
					arg.Show(
						"read every dot product in the two coordinates of the plane",
						Simp(Fwd(finite_polyhedra.PlaneTapDef), Fwd(finite_polyhedra.PlaneDotCoordinates)),
						ByArith())
				})
			pulledBack := ctx.Lemma(Statement{
				Binders: "∀f:((num → real) → real). ∀a:(num → real). ∀r:real.",
				Hypotheses: []string{
					"pl_profile(f)",
					"vec⟨2⟩(&0, a)",
				},
				Conclusion: "pl_profile(λx:(num → real). f(λi:num. a(i) + r * x(i)))",
			}, func(
				arg *Argument,
				f *Arrow[planeVector, Real],
				profile Fact,
				a *Arrow[Nat, Real],
				r *Expr[Real],
				aPlane Fact,
			) {
				two := arg.TermAs[Nat]("2")
				C, tables := arg.UnpackAs[tableFamily](GroupPremises(profile, ProfileTables.At(f)), "C")
				M, moveDef := arg.LetAs[Fun[planeVector, planeVector]](
					"M",
					"λu:(num → real). λi:num. COND(i = 2, plane_tap(u, a), r * u(i))")
				moved := arg.TermAs[tableFamily]("image(λS:set(num → real). image(M, S), C)")
				family := arg.Have(
					"the tables of C moved by M form a finite inhabited family of finite inhabited tables",
					"finite(image(λS:set(num → real). image(M, S), C)) ∧ "+
						"image(λS:set(num → real). image(M, S), C) ≠ ∅ ∧ "+
						"(∀S:set(num → real). S ∈ image(λS:set(num → real). image(M, S), C) ⇒ finite(S) ∧ S ≠ ∅)",
					By(tables, At(reindexFamily, C, M)))
				values := arg.Have(
					"at each point x of the plane, f at a + r x is their least maximum",
					Statement{
						Binders: "∀x:(num → real).",
						Hypotheses: []string{
							"vec⟨2⟩(&0, x)",
						},
						Conclusion: "f(λi:num. a(i) + r * x(i)) = " +
							"inf(image(λS:set(num → real). tap_maximum(S, x), image(λS:set(num → real). image(M, S), C)))",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[planeVector]("x")
						onX := b.Assume()
						shifted := b.TermAs[planeVector]("λi:num. a(i) + r * x(i)")
						scaled := b.Have(
							"r x lies in the plane",
							"vec⟨2⟩(&0, vec_scalar_mul(real_mul, r, x))",
							By(onX, At(vec_space.VecSmul.Read(real_ring.CommRing), two, r, x)))
						onShifted := b.Have(
							"and so does a + r x",
							"vec⟨2⟩(&0, λi:num. a(i) + r * x(i))",
							By(
								aPlane,
								scaled,
								At(vectorSum, a, x, r),
								At(
									vec_space.VecAdd.Read(real_ring.CommRing),
									two,
									a,
									b.TermAs[planeVector]("vec_scalar_mul(real_mul, r, x)"))))
						taps := b.Have(
							"M moves each tap to one whose value at x is the old value at a + r x",
							"∀u:(num → real). plane_tap(M(u), x) = plane_tap(u, λi:num. a(i) + r * x(i))",
							b.ForEach(func(u *Expr[planeVector]) Action { return By(moveDef, At(movedTap, a, u, x, r)) }))
						maxima := b.Have(
							"so each moved table has, at x, the old table's maximum at a + r x",
							"∀S:set(num → real). tap_maximum(image(M, S), x) = tap_maximum(S, λi:num. a(i) + r * x(i))",
							b.ForEach(func(S *Expr[tapTable]) Action { return By(taps, At(reindexTable, S, M, x, shifted)) }))
						same := b.Have(
							"the moved family at x takes the values of C at a + r x",
							"image(λS:set(num → real). tap_maximum(S, x), image(λS:set(num → real). image(M, S), C)) = "+
								"image(λS:set(num → real). tap_maximum(S, λi:num. a(i) + r * x(i)), C)",
							By(
								maxima,
								At(
									set_basic.ImageTransport.Inst(
										TypeBinder.BindA[tapTable](), TypeBinder.BindB[tapTable](), TypeBinder.BindC[Real]()),
									C,
									moved,
									b.TermAs[Fun[tapTable, tapTable]]("λS:set(num → real). image(M, S)"),
									b.TermAs[Fun[tapTable, Real]]("λS:set(num → real). tap_maximum(S, λi:num. a(i) + r * x(i))"),
									b.TermAs[Fun[tapTable, Real]]("λS:set(num → real). tap_maximum(S, x)"))))
						b.Show(
							"and f at a + r x is the least maximum of C there",
							By(tables, same, onShifted))
					}))
				arg.Show(
					"so the pullback is a profile",
					By(
						family,
						values,
						ProfileFromTables.At(
							arg.TermAs[Fun[planeVector, Real]]("λx:(num → real). f(λi:num. a(i) + r * x(i))"), moved)))
			})

			return ctx.Theorem(headline, func(
				arg *Argument,
				f, g *Arrow[planeVector, Real],
				a *Arrow[Nat, Real],
				r *Expr[Real],
				fProfile, gProfile, aPlane Fact,
			) {
				arg.Show(
					"−f, f + g and f at a + r x are profiles, and f is Lipschitz on the plane",
					By(
						fProfile,
						gProfile,
						aPlane,
						At(negated, f),
						At(summed, f, g),
						At(pulledBack, f, a, r),
						ProfileLipschitz.At(f)))
			})
		}),
})}
