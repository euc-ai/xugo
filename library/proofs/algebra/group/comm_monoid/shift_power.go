// shift_power.go — a sequence that multiplies by a fixed value at every shift
// of its index is a power at the multiples of the shift.

package comm_monoid

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// MonoidPowOfShift — a sequence w that starts at the identity and whose value
// at s + j is w(s) times its value at j takes at s·h the h-th power of w(s): by
// induction on h, one more shift by s multiplies by w(s).
var MonoidPowOfShift = monoidPowOfShiftThm{family.Add(registry.ProofEntry{
	Name: "MonoidPowOfShift",
	Key:  "prop_bcf3c5b16abe4dcb",
	Build: family.Theorem(Statement{
		Binders: "∀op:(A → A → A). ∀e:A. ∀w:(num → A). ∀s h:num.",
		Hypotheses: []string{
			"w(0) = e",
			"∀j:num. w(s + j) = op(w(s), w(j))",
		},
		Conclusion: "w(s * h) = monoid_pow(op, e, w(s), h)",
	}, func(
		a *Argument,
		op *Arrow2[A, A, A],
		e *Expr[A],
		w *Arrow[Nat, A],
		s *Expr[Nat],
		start, shift Fact,
	) {
		a.Induct("h")
		a.Base(
			"at h = 0 both sides are the identity",
			By(start, nat_arith.MulZero, MonoidPowDef))
		a.Step(
			"one more shift by s multiplies by w(s)",
			func(b *Argument, ih Fact) {
				b.Show(
					"s·suc(h) is s + s·h",
					By(ih, nat_arith.MulSuc, shift.At(b.TermAs[Nat]("s * h")), MonoidPowDef))
			})
	}),
})}
