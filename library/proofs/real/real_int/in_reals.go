// in_reals.go — reading a statement about integers in ℝ.
//
// The ring's bridges and the four comparisons, as one rule set: a
// chapter that borrows a theorem of ℝ for ℤ writes
// `Simp(real_int.InReals, …)` and then cites the real theorem.

package real_int

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

// InReals — read a statement about integers in ℝ: every integer
// equation becomes one between images, every comparison the comparison
// of the images, and every ring operation and numeral crosses by its
// bridge. The absolute value, sign, max and min are not ring
// operations and keep their own bridges.
var InReals = RuleSet(
	Fwd(RepresentativeInjective),
	Fwd(LessEqBridge),
	Fwd(LessThanBridge),
	Fwd(GreaterEqBridge),
	Fwd(GreaterBridge),
	Fwd(OfNumBridge),
	Fwd(NegBridge),
	Fwd(AddBridge),
	Fwd(SubBridge),
	Fwd(MulBridge),
)
