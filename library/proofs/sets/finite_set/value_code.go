// value_code.go — a function on a finite set has a numeric code: a number read off its value
// alone, which tells apart on the set the points the function tells apart.

package finite_set

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteValueCode — a function H on a finite set S factors through a number: there is a code c,
// equal at points where H is, that tells apart on S the points H tells apart. By induction on S: on
// the empty set the code 0 serves; adding a point u, the code 0 marks the value of H at u and the
// old code moved up by one marks every other value, so a point of the enlarged set with the old
// code moved up is not u and lies in the old set.
var FiniteValueCode = finiteValueCodeThm{family.Add(registry.ProofEntry{
	Name: "FiniteValueCode",
	Key:  "prop_e0c2aeb8d482d2f8",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(A). ∀H:(A → B).",
		Hypotheses: []string{"finite(S)"},
		Conclusion: "∃c:(A → num). " +
			"    (∀x y:A. H(x) = H(y) ⇒ c(x) = c(y)) ∧ (∀x y:A. x ∈ S ∧ y ∈ S ∧ c(x) = c(y) ⇒ H(x) = H(y))",
	}, func(a *Argument, S *Expr[Set[A]], H *Arrow[A, B], finiteS Fact) {
		a.Show(
			"by induction on the finite set, one point added at a time",
			ByInduction(FiniteInduct, finiteS,
				Case(
					"on the empty set the code 0 serves: there are no two points to tell apart",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Fun[A, Nat]]("λx:A. 0"))
						b.Show(
							"the constant code is a function of H, and no point lies in ∅",
							By(set_basic.NotInEmpty))
					})),
				Case(
					"adding a point u, the code 0 marks H's value at u and the old code moved up by one the others",
					Derive(func(b *Argument) {
						b.FixAs[A]("u")
						b.FixAs[Set[A]]("t")
						_, coded := b.UnpackAs[Fun[A, Nat]](b.Assume(), "c")
						old := b.Conjuncts(
							coded,
							"the old code c is a function of H",
							"and tells apart on t what H tells apart")
						function, apart := old[0], old[1]
						b.Take(b.TermAs[Fun[A, Nat]]("λx:A. COND(H(x) = H(u), 0, c(x) + 1)"))
						b.Show(
							"the new code is a function of H, and tells apart on the enlarged set what H tells apart",
							SplitConj(
								Case(
									"points with one value of H have one new code",
									Derive(func(c *Argument) {
										x := c.FixAs[A]("x")
										y := c.FixAs[A]("y")
										same := c.Assume()
										c.Show(
											"both codes are 0, or both the old code moved up",
											ByArith(same, function.At(x, y)))
									})),
								Case(
									"points of the enlarged set with one new code have one value of H",
									Derive(func(c *Argument) {
										x := c.FixAs[A]("x")
										y := c.FixAs[A]("y")
										given := c.Conjuncts(
											c.Assume(),
											"x lies in the enlarged set",
											"so does y",
											"and the two have one new code")
										inX, inY, sameCode := given[0], given[1], given[2]
										c.Cases(c.TermAs[Bool]("H(x) = H(u)"))
										c.When(
											"x has H's value at u, so its code is 0",
											func(d *Argument, atU Fact) {
												yAtU := d.Have(
													"so y has code 0 too, and H's value at u",
													"H(y) = H(u)",
													ByArith(atU, sameCode))
												d.Show(
													"the two values are H's value at u",
													By(Normalized, atU, yAtU))
											})
										c.Otherwise(
											"x has another value, so its code is the old code moved up",
											func(d *Argument, elsewhere Fact) {
												codes := d.Conjuncts(
													d.Have(
														"y's code is not 0 either, and the old codes agree",
														"¬(H(y) = H(u)) ∧ c(x) = c(y)",
														ByArith(elsewhere, sameCode)),
													"y has another value than u's",
													"and the old codes of x and y agree")
												yElsewhere, oldCode := codes[0], codes[1]
												inT := d.Have(
													"neither is u, so both lie in t",
													"x ∈ t ∧ y ∈ t",
													By(Normalized, inX, inY, elsewhere, yElsewhere, set_basic.InInsert))
												d.Show(
													"the old code tells them apart on t",
													By(inT, oldCode, apart.At(x, y)))
											})
									}))))
					}))))
	}),
})}
