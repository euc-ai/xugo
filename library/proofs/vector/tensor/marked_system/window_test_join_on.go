package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestJoinAssignments — the join and the product have the same variables and alphabets,
// so they admit the same assignments.
var WindowTestJoinAssignments = windowTestJoinAssignmentsThm{family.Add(registry.ProofEntry{
	Name: "WindowTestJoinAssignments",
	Key:  "prop_7289f53379e031a3",
	Build: family.Theorem("∀K:field_ops(A). ∀T U:window_test. "+
		"    cone_assignments(window_test_body(K, window_test_join(T, U))) = "+
		"    cone_assignments(cone_product(K, window_test_body(K, T), window_test_body(K, U)))",
		func(a *Argument, K *Expr[FieldOps[A]], T, U *Expr[WindowTest]) {
			a.Show(
				"the two lists of alphabets coincide",
				Simp(
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(cone_product.ConeProductDef),
					Fwd(window_product_formula.WindowTestBodyDef),
					Fwd(WindowTestJoinDef)),
				Refl(),
			)
		}),
})}

// WindowTestJoinAssignmentParts — restricting a joined assignment to each block, with
// zero padding on the first block, gives assignments of the original tests.
var WindowTestJoinAssignmentParts = windowTestJoinAssignmentPartsThm{family.Add(registry.ProofEntry{
	Name: "WindowTestJoinAssignmentParts",
	Key:  "prop_6320e04ac16a7522",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀T U:window_test. ∀x:(num → num).",
		Hypotheses: []string{"x ∈ cone_assignments(«joined»)"},
		Conclusion: "«left»(x) ∈ cone_assignments(window_test_body(K, T)) ∧ " +
			"«right»(x) ∈ cone_assignments(window_test_body(K, U))",
		Abbrev: Abbrev{
			{Name: "left", Text: "λx:(num → num). λi:num. COND(i < T.arity, x(i), 0)"},
			{Name: "right", Text: "λx:(num → num). λi:num. x(T.arity + i)"},
			{Name: "joined", Text: "window_test_body(K, window_test_join(T, U))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		T, U *Expr[WindowTest],
		x *Arrow[Nat, Nat],
		assignment Fact,
	) {
		product := a.Simplified(assignment, Fwd(WindowTestJoinAssignments))
		cut := a.Have(
			"the first block ends at the arity of T",
			"window_test_body(K, T).arity = T.arity",
			Simp(Fwd(window_product_formula.WindowTestBodyDef)),
			Refl())
		a.Show(
			"split the product assignment at this cut",
			cut.RwRev(),
			By(product, cone_product.ConeProductAssignmentParts))
	}),
})}

// WindowTestJoinLeftType — zero padding the first block preserves agreement
// on every variable whose sector lies within I.
var WindowTestJoinLeftType = windowTestJoinLeftTypeThm{family.Add(registry.ProofEntry{
	Name: "WindowTestJoinLeftType",
	Key:  "prop_75bb0c828918cffa",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀T U:window_test. ∀I:prod(real, real). ∀f:((num → num) → num).",
		Hypotheses: []string{"cone_type(window_test_body(K, T), I, f)"},
		Conclusion: "cone_type(«joined», I, λx:(num → num). f(«left»(x)))",
		Abbrev: Abbrev{
			{Name: "left", Text: "λx:(num → num). λi:num. COND(i < T.arity, x(i), 0)"},
			{Name: "joined", Text: "window_test_body(K, window_test_join(T, U))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		T, U *Expr[WindowTest],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		typed Fact,
	) {
		depends := a.Unfolded(typed, cone_context.ConeTypeDef)
		a.Do(Unfold(cone_context.ConeTypeDef))
		x, y := a.FixAs[Fun[Nat, Nat]](), a.FixAs[Fun[Nat, Nat]]()
		pair := a.Conjuncts(
			a.Assume(),
			"x is a joined assignment",
			"y is a joined assignment",
			"they agree on the variables within I")
		shared := a.Simplified(pair[2], Fwd(WindowTestJoinDef))
		agree := a.Have(
			"the first parts agree on the variables of T within I",
			"∀i:num. i < T.arity ∧ sector_within(T.sector(i), I) ⇒ «left»(x, i) = «left»(y, i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]()
				within := b.Assume()
				b.Show(
					"read the corresponding variable in the join",
					ByArith(within, shared.At(i)))
			}))
		a.Show(
			"apply the type condition to the projected pair",
			By(
				pair[0],
				pair[1],
				agree,
				At(WindowTestJoinAssignmentParts, K, T, U, x),
				At(WindowTestJoinAssignmentParts, K, T, U, y),
				depends.At(a.TermAs[Fun[Nat, Nat]]("«left»(x)"), a.TermAs[Fun[Nat, Nat]]("«left»(y)"))))
	}),
})}

// WindowTestJoinRightType — shifting past the first arity recovers the second
// block with each variable on its original sector.
var WindowTestJoinRightType = windowTestJoinRightTypeThm{family.Add(registry.ProofEntry{
	Name: "WindowTestJoinRightType",
	Key:  "prop_4d6b92cba38ee529",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀T U:window_test. ∀I:prod(real, real). ∀f:((num → num) → num).",
		Hypotheses: []string{"cone_type(window_test_body(K, U), I, f)"},
		Conclusion: "cone_type(«joined», I, λx:(num → num). f(«right»(x)))",
		Abbrev: Abbrev{
			{Name: "right", Text: "λx:(num → num). λi:num. x(T.arity + i)"},
			{Name: "joined", Text: "window_test_body(K, window_test_join(T, U))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		T, U *Expr[WindowTest],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		typed Fact,
	) {
		depends := a.Unfolded(typed, cone_context.ConeTypeDef)
		a.Do(Unfold(cone_context.ConeTypeDef))
		x, y := a.FixAs[Fun[Nat, Nat]](), a.FixAs[Fun[Nat, Nat]]()
		pair := a.Conjuncts(
			a.Assume(),
			"x is a joined assignment",
			"y is a joined assignment",
			"they agree on the variables within I")
		shared := a.Simplified(pair[2], Fwd(WindowTestJoinDef))
		agree := a.Have(
			"the second parts agree on the variables of U within I",
			"∀i:num. i < U.arity ∧ sector_within(U.sector(i), I) ⇒ «right»(x, i) = «right»(y, i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				within := b.Assume()
				b.Show(
					"read the corresponding variable in the join",
					ByArith(within, shared.At(b.TermAs[Nat]("T.arity + i"))))
			}))
		a.Show(
			"apply the type condition to the projected pair",
			By(
				pair[0],
				pair[1],
				agree,
				At(WindowTestJoinAssignmentParts, K, T, U, x),
				At(WindowTestJoinAssignmentParts, K, T, U, y),
				depends.At(a.TermAs[Fun[Nat, Nat]]("«right»(x)"), a.TermAs[Fun[Nat, Nat]]("«right»(y)"))))
	}),
})}

// WindowTestJoinOn — two admissible tests remain admissible side by side.
// Each tap reads its own block of variables, so the two families of taps
// separate the joined assignments and each reading keeps its original type.
var WindowTestJoinOn = windowTestJoinOnThm{family.Add(registry.ProofEntry{
	Name: "WindowTestJoinOn",
	Key:  "prop_c17eaa3f3d652180",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀Θ:set(real). ∀T U:window_test.",
		Hypotheses: []string{
			"window_test_on(K, Θ, T)",
			"window_test_on(K, Θ, U)",
		},
		Conclusion: "window_test_on(K, Θ, window_test_join(T, U))",
		Abbrev: Abbrev{
			{Name: "mask", Text: "U.mask_leg(j - T.masks)"},
			{Name: "window", Text: "U.window_leg(j - T.windows)"},
			{Name: "left", Text: "λx:(num → num). λi:num. COND(i < T.arity, x(i), 0)"},
			{Name: "right", Text: "λx:(num → num). λi:num. x(T.arity + i)"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			T, U *Expr[WindowTest],
			first, second Fact,
		) {

			left := testConditions(a, first)
			right := testConditions(a, second)
			parts := At(WindowTestJoinAssignmentParts.Inst[Complex](), K, T, U)
			a.Show(
				"verify the five conditions for the join",
				Unfold(window_product_formula.WindowTestOnDef),
				SplitConjAll(
					Case(
						"alphabets and sectors come from their own block",
						Simp(Fwd(WindowTestJoinDef)),
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]()
							variable := b.Assume()
							b.Cases(b.TermAs[Bool]("i < T.arity"))
							b.When(
								"a variable of T",
								func(c *Argument, inT Fact) {
									c.Show(
										"use its original alphabet and sector",
										By(Normalized, inT, left[0].At(i)))
								})
							b.Otherwise(
								"a variable of U",
								func(c *Argument, past Fact) {
									c.Show(
										"subtract the arity of T",
										ByArith(past, variable, right[0].At(c.TermAs[Nat]("i - T.arity"))))
								})
						})),
					Case(
						"all legs stand in the plane",
						Simp(Fwd(WindowTestJoinDef)),
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]()
							leg := b.Assume()
							b.Cases(b.TermAs[Bool]("j < T.legs"))
							b.When(
								"a leg of T",
								func(c *Argument, inT Fact) {
									c.Show(
										"its site is unchanged",
										By(inT, left[1].At(j)))
								})
							b.Otherwise(
								"a leg of U",
								func(c *Argument, past Fact) {
									c.Show(
										"read the site after subtracting the offset",
										ByArith(past, leg, right[1].At(c.TermAs[Nat]("j - T.legs"))))
								})
						})),
					Case(
						"the taps distinguish assignments",
						Derive(func(b *Argument) {
							x, y := b.FixAs[Fun[Nat, Nat]](), b.FixAs[Fun[Nat, Nat]]()
							pair := b.Conjuncts(
								b.Assume(),
								"x is an assignment",
								"y is an assignment",
								"all their taps agree")
							taps := b.Simplified(pair[2], Fwd(WindowTestJoinDef))
							leftTaps := b.Have(
								"the first legs compare the first parts",
								"∀j:num. j < T.legs ⇒ T.tapped(j, «left»(x)) = T.tapped(j, «left»(y))",
								Derive(func(c *Argument) {
									j := c.FixAs[Nat]()
									leg := c.Assume()
									c.Show(
										"read leg j",
										ByArith(leg, taps.At(j)))
								}))
							rightTaps := b.Have(
								"the remaining legs compare the second parts",
								"∀j:num. j < U.legs ⇒ U.tapped(j, «right»(x)) = U.tapped(j, «right»(y))",
								Derive(func(c *Argument) {
									c.FixAs[Nat]()
									leg := c.Assume()
									c.Show(
										"read the shifted leg",
										ByArith(leg, taps.At(c.TermAs[Nat]("T.legs + j"))))
								}))
							xParts := WindowTestJoinAssignmentParts.At(K, T, U, x)
							yParts := WindowTestJoinAssignmentParts.At(K, T, U, y)
							sameLeft := b.Have(
								"separation in T identifies the first parts",
								"«left»(x) = «left»(y)",
								By(
									leftTaps,
									pair[0],
									pair[1],
									left[2].At(b.TermAs[Fun[Nat, Nat]]("«left»(x)"), b.TermAs[Fun[Nat, Nat]]("«left»(y)")),
									xParts,
									yParts))
							sameRight := b.Have(
								"separation in U identifies the second parts",
								"«right»(x) = «right»(y)",
								By(
									rightTaps,
									pair[0],
									pair[1],
									right[2].At(b.TermAs[Fun[Nat, Nat]]("«right»(x)"), b.TermAs[Fun[Nat, Nat]]("«right»(y)")),
									xParts,
									yParts))
							b.Do(Funext())
							b.FixAs[Nat]("i")
							b.Cases(b.TermAs[Bool]("i < T.arity"))
							b.When(
								"the first part gives the letter",
								func(c *Argument, inT Fact) {
									c.Show(
										"the letters agree",
										By(inT, sameLeft))
								})
							b.Otherwise(
								"the second part gives the letter",
								func(c *Argument, past Fact) {
									letter := c.Have(
										"read the second part at the shifted index",
										"«right»(x, i - T.arity) = «right»(y, i - T.arity)",
										By(Normalized, sameRight))
									c.Show(
										"the shift recovers the original index",
										ByArith(past, letter))
								})
						})),

					Case(
						"the masks take values in their groups and keep their types",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]()
							index := b.Assume()
							b.Cases(b.TermAs[Bool]("j < T.masks"))
							b.When(
								"a mask of T",
								func(c *Argument, inT Fact) {
									c.Have(
										"the tapped leg lies in the first block",
										"T.mask_leg(j) < T.legs",
										By(inT, left[3].At(j)))
									c.Do(Simp(Fwd(WindowTestJoinDef)), Simp(Rev(WindowTestJoinDef)))
									arguments := c.Unfolded(left[3], cone_probe.ProbeArgumentDef)
									typed := WindowTestJoinLeftType.At(
										K,
										T,
										U,
										c.TermAs[Prod[Real, Real]]("T.mask_type(j)"),
										c.TermAs[Fun[Fun[Nat, Nat], Nat]]("T.tapped(T.mask_leg(j))"))
									c.Show(
										"project to T for the type and group membership",
										Unfold(cone_probe.ProbeArgumentDef),
										ByArith(inT, arguments.At(j), typed, parts))
								})
							b.Otherwise(
								"a mask of U",
								func(c *Argument, past Fact) {

									total := c.Simplified(index, Fwd(WindowTestJoinDef))
									inU := c.Have(
										"subtract the number of masks of T",
										"j - T.masks < U.masks",
										ByArith(past, total))
									offset := c.Have(
										"the tapped leg of U is shifted by the number of legs of T",
										"¬(T.legs + «mask» < T.legs) ∧ T.legs + «mask» - T.legs = «mask»",
										ByArith())
									leg := c.Conjuncts(
										offset,
										"the shifted leg is past the first block",
										"subtracting the offset recovers the leg")
									c.Do(Simp(Fwd(WindowTestJoinDef)), Simp(Rev(WindowTestJoinDef)), leg[1].Rw())
									arguments := c.Unfolded(right[3], cone_probe.ProbeArgumentDef)
									typed := WindowTestJoinRightType.At(
										K,
										T,
										U,
										c.TermAs[Prod[Real, Real]]("U.mask_type(j - T.masks)"),
										c.TermAs[Fun[Fun[Nat, Nat], Nat]]("U.tapped(«mask»)"))
									c.Show(
										"project to U for the type and group membership",
										Unfold(cone_probe.ProbeArgumentDef),
										ByArith(inU, arguments.At(c.TermAs[Nat]("j - T.masks")), typed, parts))
								})
						})),

					Case(
						"each window keeps its type, integral data and bounded measurable top",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]()
							index := b.Assume()
							b.Cases(b.TermAs[Bool]("j < T.windows"))
							b.When(
								"a window of T",
								func(c *Argument, inT Fact) {
									c.Have(
										"the tapped leg lies in the first block",
										"T.window_leg(j) < T.legs",
										By(inT, left[4].At(j)))
									rectangle := c.Have(
										"the sector and band give the same rectangle",
										"window_test_rectangle(window_test_join(T, U), j) = window_test_rectangle(T, j)",
										Simp(Fwd(window_product_formula.WindowTestRectangleDef), Fwd(WindowTestJoinDef)),
										Refl())
									c.Do(rectangle.Rw())
									c.Do(Simp(Fwd(WindowTestJoinDef)), Simp(Rev(WindowTestJoinDef)))
									typed := WindowTestJoinLeftType.At(
										K,
										T,
										U,
										c.TermAs[Prod[Real, Real]]("T.window_type(j)"),
										c.TermAs[Fun[Fun[Nat, Nat], Nat]]("T.tapped(T.window_leg(j))"))
									c.Show(
										"project to T for the type and integrality of the numerator",
										ByArith(inT, left[4].At(j), typed, parts))
								})
							b.Otherwise(
								"a window of U",
								func(c *Argument, past Fact) {
									rectangle := c.Have(
										"the sector and band give the same rectangle",
										"window_test_rectangle(window_test_join(T, U), j) = window_test_rectangle(U, j - T.windows)",
										Simp(Fwd(window_product_formula.WindowTestRectangleDef), Fwd(WindowTestJoinDef)),
										Refl())
									c.Do(rectangle.Rw())

									total := c.Simplified(index, Fwd(WindowTestJoinDef))
									inU := c.Have(
										"subtract the number of windows of T",
										"j - T.windows < U.windows",
										ByArith(past, total))
									offset := c.Have(
										"the tapped leg of U is shifted by the number of legs of T",
										"¬(T.legs + «window» < T.legs) ∧ T.legs + «window» - T.legs = «window»",
										ByArith())
									leg := c.Conjuncts(
										offset,
										"the shifted leg is past the first block",
										"subtracting the offset recovers the leg")
									c.Do(Simp(Fwd(WindowTestJoinDef)), Simp(Rev(WindowTestJoinDef)), leg[1].Rw())
									typed := WindowTestJoinRightType.At(
										K,
										T,
										U,
										c.TermAs[Prod[Real, Real]]("U.window_type(j - T.windows)"),
										c.TermAs[Fun[Fun[Nat, Nat], Nat]]("U.tapped(«window»)"))
									c.Show(
										"project to U for the type and integrality of the numerator",
										ByArith(inU, right[4].At(c.TermAs[Nat]("j - T.windows")), typed, parts))
								})
						})),
				))
		}),
})}

func testConditions(a *Argument, test Fact) []Fact {
	return a.Conjuncts(
		a.Unfolded(test, window_product_formula.WindowTestOnDef),
		"finite nonempty alphabets and sectors with allowed ends",
		"legs in the plane",
		"taps distinguish assignments",
		"admissible masks",
		"admissible windows")
}
