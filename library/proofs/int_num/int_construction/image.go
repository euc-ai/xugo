// image.go — what the classes are: every integer is a natural or the
// negative of one.

package int_construction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// Image — every integer is a natural or the negation of one.
//
// Its content is exactly what ℤ has and ℝ lacks: ℤ = &ℕ ∪ -&ℕ. The
// headline splits the existential across the disjunction —
// (∃n. x = &n) ∨ (∃n. x = -&n) — rather than the prenex
// ∃n. (x = -&n ∨ x = &n). Same proposition; this is the form that says
// "every integer is a natural or minus one".
//
// x is the class of a pair (a, b) of naturals, and whichever of a, b is
// the larger, the gap between them is the natural x is, or the negative
// of.
var Image = imageThm{family.Add(registry.ProofEntry{
	Name: "Image",
	Key:  "prop_a05e38db1893a235",
	Build: family.Theorem("∀x:int. (∃n:num. x = &n) ∨ (∃n:num. x = int_neg(&n))",
		func(a *Argument, x *Expr[Int]) {
			_, isClass := a.Obtain(
				"x is the class of a pair p of naturals",
				"∃p:prod(num, num). x = ⁅p⁆",
				By(IntDef.Surjectivity))
			comparable := a.Have(
				"one of p's components is at most the other",
				"snd(p) ≤ fst(p) ∨ fst(p) ≤ snd(p)",
				Cite(nat_order.LessEqTotal))
			a.Do(comparable.SplitDisj(
				LeftHolds(
					"snd(p) ≤ fst(p) — x is the natural fst(p) − snd(p)",
					Given(func(a *Argument, below Fact) {
						a.Do(Left())
						a.Take(a.Term("fst(p) - snd(p)"))
						a.Show(
							"(fst(p) − snd(p), 0) agrees with p in cross-sums",
							Simp(Fwd(isClass), AtClasses),
							ByArith(below))
					})),
				RightHolds(
					"fst(p) ≤ snd(p) — x is the negative of snd(p) − fst(p)",
					Given(func(a *Argument, above Fact) {
						a.Do(Right())
						a.Take(a.Term("snd(p) - fst(p)"))
						a.Show(
							"(0, snd(p) − fst(p)) agrees with p in cross-sums",
							Simp(Fwd(isClass), AtClasses),
							ByArith(above))
					})),
			))
		}),
})}
