// at_classes.go — the computation a law of ℤ is checked by.

package int_construction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
)

// AtClasses — compute at representatives: each operation defined at
// classes, the numerals, subtraction and the strict and flipped orders
// rewritten to what they do to pairs, equality of classes read as
// agreement of cross-sums, and the components of the pairs read off.
// A law of ℤ stated in its ring and order vocabulary is then, at
// representatives ⁅p⁆, ⁅q⁆, …, a fact about the naturals fst(p),
// snd(p), …: one induction per integer, this rule set, and the
// arithmetic of ℕ.
var AtClasses = RuleSet(
	Fwd(IntSubDef),
	Fwd(IntLtDef),
	Fwd(IntGeDef),
	Fwd(IntGtDef),
	Fwd(IntOfNumDef),
	Fwd(IntNegDef),
	Fwd(IntAddDef),
	Fwd(IntMulDef),
	Fwd(IntLeDef),
	Fwd(IntDef.Eq),
	Fwd(NatDiffEqDef),
	Fwd(pairs.Fst),
	Fwd(pairs.Snd),
)
