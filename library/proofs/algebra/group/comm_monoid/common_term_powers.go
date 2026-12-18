// common_term_powers.go — a preorder compatible with the operation of a
// commutative monoid keeps a common term under powers.

package comm_monoid

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// PreorderCommonTermPow — in a preorder compatible with the operation f of a
// commutative monoid, f(x, t) ≤ f(y, t) gives f(xⁿ, t) ≤ f(yⁿ, t), by
// induction on n, the induction hypothesis taken beside x and the given
// comparison beside yⁿ.
var PreorderCommonTermPow = preorderCommonTermPowThm{family.Add(registry.ProofEntry{
	Name: "PreorderCommonTermPow",
	Key:  "prop_4a0065e3869b262f",
	Build: family.Theorem(Statement{
		Binders: "∀M:set(A). ∀f:(A → A → A). ∀e:A. ∀r:(A → A → bool). ∀x y t:A. ∀n:num.",
		Hypotheses: []string{
			"comm_monoid_on(M, f, e)",
			"∀a:A. a ∈ M ⇒ r(a, a)",
			"∀a b c:A. a ∈ M ∧ b ∈ M ∧ c ∈ M ⇒ (r(a, b) ∧ r(b, c) ⇒ r(a, c))",
			"∀a b c:A. a ∈ M ∧ b ∈ M ∧ c ∈ M ⇒ (r(a, b) ⇒ r(f(a, c), f(b, c)))",
			"x ∈ M",
			"y ∈ M",
			"t ∈ M",
			"r(f(x, t), f(y, t))",
		},
		Conclusion: "r(f(monoid_pow(f, e, x, n), t), f(monoid_pow(f, e, y, n), t))",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		f *Arrow2[A, A, A],
		e *Expr[A],
		r *Arrow2[A, A, Bool],
		x, y, t *Expr[A],
		n *Expr[Nat],
		monoid CommMonoidFact[on.M],
		reflexive, transitive, compatible, xIn, yIn, tIn, compared Fact,
	) {
		closed := OpIn.Read(monoid)
		arg.Induct(n)
		arg.Base(
			"at exponent zero both sides are f(e, t)",
			Simp(Fwd(MonoidPowDef)),
			By(IdentityIn.Read(monoid), tIn, At(reflexive, arg.TermAs[A]("f(e, t)")), At(closed, e, t)))
		arg.Step(
			"replace xⁿ by yⁿ beside x, then x by y beside yⁿ",
			func(step *Argument, previous Fact) {
				step.StepArgs("n")
				step.Do(Simp(Fwd(MonoidPowDef)))
				xPower := step.TermAs[A]("monoid_pow(f, e, x, n)")
				yPower := step.TermAs[A]("monoid_pow(f, e, y, n)")
				xPowerT := step.TermAs[A]("f(monoid_pow(f, e, x, n), t)")
				yPowerT := step.TermAs[A]("f(monoid_pow(f, e, y, n), t)")
				xT := step.TermAs[A]("f(x, t)")
				yT := step.TermAs[A]("f(y, t)")
				powersIn := step.Have(
					"the n-th powers lie in the carrier",
					"monoid_pow(f, e, x, n) ∈ M ∧ monoid_pow(f, e, y, n) ∈ M",
					By(xIn, yIn, At(PowIn.Read(monoid), x, n), At(PowIn.Read(monoid), y, n)))
				productsIn := step.Have(
					"the products with t lie in the carrier",
					"f(monoid_pow(f, e, x, n), t) ∈ M ∧ f(monoid_pow(f, e, y, n), t) ∈ M ∧ f(x, t) ∈ M ∧ f(y, t) ∈ M",
					By(
						powersIn,
						xIn,
						yIn,
						tIn,
						At(closed, xPower, t),
						At(closed, yPower, t),
						At(closed, x, t),
						At(closed, y, t)))
				successorsIn := step.Have(
					"the successor powers lie in the carrier",
					"f(x, monoid_pow(f, e, x, n)) ∈ M ∧ f(y, monoid_pow(f, e, y, n)) ∈ M",
					By(powersIn, xIn, yIn, At(closed, x, xPower), At(closed, y, yPower)))
				hypothesisBesideX := step.Have(
					"the induction hypothesis beside x",
					"r(f(f(monoid_pow(f, e, x, n), t), x), f(f(monoid_pow(f, e, y, n), t), x))",
					By(productsIn, xIn, previous, At(compatible, xPowerT, yPowerT, x)))
				givenBesidePower := step.Have(
					"the given comparison beside yⁿ",
					"r(f(f(x, t), monoid_pow(f, e, y, n)), f(f(y, t), monoid_pow(f, e, y, n)))",
					By(productsIn, powersIn, compared, At(compatible, xT, yT, yPower)))
				regroupSource := step.Have(
					"regroup the source with x last",
					"f(f(x, monoid_pow(f, e, x, n)), t) = f(f(monoid_pow(f, e, x, n), t), x)",
					By(
						xIn,
						powersIn,
						tIn,
						productsIn,
						At(CommOn.Read(monoid), x, xPowerT),
						At(AssocOn.Read(monoid), x, xPower, t)))
				regroupMiddle := step.Have(
					"regroup the middle term with yⁿ last",
					"f(f(monoid_pow(f, e, y, n), t), x) = f(f(x, t), monoid_pow(f, e, y, n))",
					By(
						xIn,
						powersIn,
						tIn,
						productsIn,
						At(CommOn.Read(monoid), yPowerT, x),
						At(AssocOn.Read(monoid), x, yPower, t),
						At(LeftCommOn.Read(monoid), x, yPower, t),
						At(CommOn.Read(monoid), xT, yPower),
						At(AssocOn.Read(monoid), yPower, x, t)))
				regroupTarget := step.Have(
					"regroup the target with t last",
					"f(f(y, t), monoid_pow(f, e, y, n)) = f(f(y, monoid_pow(f, e, y, n)), t)",
					By(
						yIn,
						tIn,
						powersIn,
						At(AssocOn.Read(monoid), y, yPower, t),
						At(AssocOn.Read(monoid), y, t, yPower),
						At(CommOn.Read(monoid), yPower, t)))
				firstLeg := step.Have(
					"the source is below the middle term",
					"r(f(f(x, monoid_pow(f, e, x, n)), t), f(f(x, t), monoid_pow(f, e, y, n)))",
					By(hypothesisBesideX, regroupSource, regroupMiddle))
				secondLeg := step.Have(
					"the middle term is below the target",
					"r(f(f(x, t), monoid_pow(f, e, y, n)), f(f(y, monoid_pow(f, e, y, n)), t))",
					By(givenBesidePower, regroupTarget))
				source := step.TermAs[A]("f(f(x, monoid_pow(f, e, x, n)), t)")
				middle := step.TermAs[A]("f(f(x, t), monoid_pow(f, e, y, n))")
				target := step.TermAs[A]("f(f(y, monoid_pow(f, e, y, n)), t)")
				threeIn := step.Have(
					"the three terms of the chain lie in the carrier",
					"f(f(x, monoid_pow(f, e, x, n)), t) ∈ M ∧ "+
						"f(f(x, t), monoid_pow(f, e, y, n)) ∈ M ∧ "+
						"f(f(y, monoid_pow(f, e, y, n)), t) ∈ M",
					By(
						successorsIn,
						productsIn,
						powersIn,
						tIn,
						At(closed, step.TermAs[A]("f(x, monoid_pow(f, e, x, n))"), t),
						At(closed, xT, yPower),
						At(closed, step.TermAs[A]("f(y, monoid_pow(f, e, y, n))"), t)))
				step.Show(
					"chain the two comparisons",
					By(firstLeg, secondLeg, threeIn, At(transitive, source, middle, target)))
			})
	}),
})}
