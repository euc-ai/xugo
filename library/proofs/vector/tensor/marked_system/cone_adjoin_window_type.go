package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeAdjoinWindowType recovers an assignment of T and preserves the sector
// of a reading on it. The first m coordinates use the matching variables
// of C and the others use their own copies after the variables of C.
var ConeAdjoinWindowType = coneAdjoinWindowTypeThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinWindowType",
	Key:  "prop_31ccbcfa953b5cd1",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀H:field_ops(B). " +
			"∀C:cone_context(A). " +
			"∀T:window_test. " +
			"∀m:num. " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"m ≤ T.arity",
			"m ≤ C.arity",
			"∀j:num. j < m ⇒ C.alphabet(j) = T.alphabet(j) ∧ C.sector(j) = T.sector(j)",
			"cone_type(window_test_body(H, T), I, f)",
		},
		Conclusion: "(∀x:(num → num). " +
			"    x ∈ cone_assignments(«adjoined») ⇒ " +
			"    «window»(x) ∈ cone_assignments(window_test_body(H, T))) ∧ " +
			"cone_type(«adjoined», I, λx:(num → num). f(«window»(x)))",
		Abbrev: Abbrev{
			{Name: "ports", Text: "λl:num. λy:(num → num). y(l)"},
			{Name: "adjoined", Text: "cone_adjoin(K, C, T, m, «ports»)"},
			{Name: "old", Text: "λx:(num → num). cone_assignment_pull(C.arity, λj:num. j, x)"},
			{Name: "copy", Text: "λj:num. C.arity + j - m"},
			{Name: "window", Text: "λx:(num → num). λj:num. COND(j < m, x(j), x(«copy»(j)))"},
			{Name: "pulled", Text: "λx:(num → num). λj:num. COND(j < m, «old»(x, j), x(«copy»(j)))"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			H *Expr[FieldOps[B]],
			C *Expr[ConeContext[A]],
			T *Expr[WindowTest],
			m *Expr[Nat],
			I *Expr[Prod[Real, Real]],
			f *Arrow[Fun[Nat, Nat], Nat],
			fits, inside, match, typed Fact,
		) {
			valid := a.Have(
				"The first m letters of an assignment of C fit the window alphabets",
				"∀i:num. ∀x:(num → num). i < m ∧ x ∈ cone_assignments(C) ⇒ x(i) ∈ T.alphabet(i)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.FixAs[Fun[Nat, Nat]]("x")
					letters := b.Simplified(
						b.Assume(),
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(indexed_functions.IndexedFunctionsDef))
					b.Show(
						"The alphabet at i agrees with that of C",
						ByArith(inside, letters, match.At(i)))
				}))
			frame := a.Have(
				"Restriction to C leaves all the prefix coordinates unchanged",
				"«window» = «pulled»",
				Funext(),
				Simp(Fwd(cone_context.ConeAssignmentPullDef)),
				ByArith(inside))
			same := a.Have(
				"The assignments of T are independent of the field",
				"cone_assignments(window_test_body(H, T)) = cone_assignments(window_test_body(K, T))",
				Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(window_product_formula.WindowTestBodyDef)),
				Refl())
			ports := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«ports»")
			admissible := a.Have(
				"The prefix and the appended coordinates give an assignment of T",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«adjoined»)"},
					Conclusion: "«window»(x) ∈ cone_assignments(window_test_body(H, T))",
				},
				same.Rw(),
				frame.Rw(),
				By(fits, valid, ConeAdjoinAssignments.At(K, C, T, m, ports)))
			preserves := Derive(func(b *Argument) {
				x, y := b.FixAs[Fun[Nat, Nat]]("x"), b.FixAs[Fun[Nat, Nat]]("y")
				pair := b.Conjuncts(
					b.Assume(),
					"x is an assignment of the adjoined context",
					"y is an assignment of the adjoined context",
					"x and y agree on every variable with sector inside I")
				agree := b.Have(
					"The recovered assignments agree on the window variables with sector inside I",
					"∀j:num. j < T.arity ∧ sector_within(T.sector(j), I) ⇒ «window»(x, j) = «window»(y, j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						visible := c.Assume()
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"The prefix uses variable j of C",
							func(d *Argument, prefix Fact) {
								d.Show(
									"The sectors at j agree",
									ByArith(prefix, inside, visible, match.At(j), pair[2].At(j)))
							})
						c.Otherwise(
							"The suffix uses the copy of variable j",
							func(d *Argument, suffix Fact) {
								position := d.Have(
									"The copy lies in the appended block and has window index j",
									"«copy»(j) < C.arity + (T.arity - m) ∧ ¬(«copy»(j) < C.arity) ∧ «copy»(j) - C.arity + m = j",
									ByArith(suffix, visible))
								d.Show(
									"The copy carries the sector of j",
									By(suffix, visible, position, pair[2].At(d.TermAs[Nat]("«copy»(j)"))))
							})
					}))
				depends := b.Simplified(typed, Fwd(cone_context.ConeTypeDef))
				b.Show(
					"The reading depends only on these window variables",
					By(
						pair[0],
						pair[1],
						admissible.At(x),
						admissible.At(y),
						agree,
						depends.At(b.TermAs[Fun[Nat, Nat]]("«window»(x)"), b.TermAs[Fun[Nat, Nat]]("«window»(y)"))))
			})
			a.Show(
				"Read the window on the adjoined context",
				SplitConj(
					Case(
						"The recovered input is admissible",
						By(admissible)),
					Case(
						"The reading retains its sector",
						Simp(Fwd(cone_context.ConeTypeDef)),
						preserves)))
		}),
})}
