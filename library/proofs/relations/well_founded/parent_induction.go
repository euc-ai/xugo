package well_founded

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ParentInduction — induction along parent pointers: on a set C where every vertex
// that is not a root has its parent f(w) in C one level up in the depth D, a property
// that holds at the roots and passes from a parent to its child holds on all of C. By
// induction on a bound for the depth: a vertex of depth 0 is a root, since any other
// vertex lies a level below its parent, and a vertex within depth n + 1 is a root or
// the child of a vertex within depth n.
var ParentInduction = parentInductionThm{family.Add(registry.ProofEntry{
	Name: "ParentInduction",
	Key:  "prop_bccbc71573beb213",
	Build: family.Theorem(Statement{
		Binders: "∀C:set(A). ∀T:(A → bool). ∀f:(A → A). ∀D:(A → num). ∀P:(A → bool). ∀u:A.",
		Hypotheses: []string{
			"∀w:A. w ∈ C ∧ ¬T(w) ⇒ f(w) ∈ C ∧ D(f(w)) + 1 = D(w)",
			"∀w:A. w ∈ C ∧ T(w) ⇒ P(w)",
			"∀w:A. w ∈ C ∧ ¬T(w) ∧ P(f(w)) ⇒ P(w)",
			"u ∈ C",
		},
		Conclusion: "P(u)",
	}, func(
		a *Argument,
		C, T *Expr[Set[A]],
		f *Arrow[A, A],
		D *Arrow[A, Nat],
		P *Expr[Set[A]],
		u *Expr[A],
		parent, roots, step, uIn Fact,
	) {
		byDepth := a.Have(
			"by induction on a bound for the depth",
			"∀n:num. ∀w:A. w ∈ C ∧ D(w) ≤ n ⇒ P(w)",
			Derive(func(b *Argument) {
				b.Induct("n")
				b.Base(
					"a vertex of depth 0 is a root, for any other vertex lies a level below its parent",
					func(c *Argument) {
						w := c.FixAs[A]("w")
						level := c.Assume()
						c.Cases(c.Term("T(w)"))
						c.When(
							"w is a root",
							func(d *Argument, root Fact) {
								d.Show(
									"the property holds at the roots",
									By(level, root, roots.At(w)))
							})
						c.Otherwise(
							"w is no root, so its depth is at least 1",
							func(d *Argument, nonRoot Fact) {
								d.Show(
									"which depth 0 is not",
									ByArith(level, nonRoot, parent.At(w)))
							})
					})
				b.Step(
					"a vertex within depth n + 1 is a root or the child of a vertex within depth n",
					func(c *Argument, ih Fact) {
						w := c.FixAs[A]("w")
						level := c.Assume()
						c.Cases(c.Term("T(w)"))
						c.When(
							"w is a root",
							func(d *Argument, root Fact) {
								d.Show(
									"the property holds at the roots",
									By(level, root, roots.At(w)))
							})
						c.Otherwise(
							"w is the child of its parent",
							func(d *Argument, nonRoot Fact) {
								up := d.Have(
									"the parent of w lies in C within depth n",
									"f(w) ∈ C ∧ D(f(w)) ≤ n",
									ByArith(level, nonRoot, parent.At(w)))
								d.Show(
									"the property passes from the parent to w",
									By(level, nonRoot, up, ih.At(f.Apply(w)), step.At(w)))
							})
					})
			}))
		a.Show(
			"u lies within its own depth",
			By(uIn, byDepth.At(a.TermAs[Nat]("D(u)"), u), nat_order.LessEqRefl))
	}),
})}
