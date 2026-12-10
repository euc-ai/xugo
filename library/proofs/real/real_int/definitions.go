// definitions.go — the chapter's definitional layer: the reals that are
// integers, and the two maps between ℤ and them.
//
// `integer` is a predicate on ℝ and needs nothing of ℤ: a real is an
// integer when its magnitude is a natural. `real_of_int` is defined at
// ℤ's classes — the integer a − b is sent to the real &a − &b — and its
// Respects is that agreeing cross-sums give one real difference.
// `int_of_real` goes back by choice: the integer, if any, whose real is
// the given one.

package real_int

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegerDef — a real is an integer when its magnitude is a natural.
var IntegerDef = integerDefThm{family.Define(registry.DefEntry{
	Name:      "IntegerDef",
	Key:       "prop_39de4566eb9f7e18",
	Const:     "integer",
	Type:      "real → bool",
	Equations: []string{"∀x:real. integer(x) ⇔ ∃n:num. |x| = &n"},
})}

// RealOfIntDef — the integer a − b is the real &a − &b. Two pairs with
// agreeing cross-sums give one real difference, which is a fact about ℝ
// that its arithmetic reads off the naturals directly.
var RealOfIntDef = realOfIntDefThm{family.Define(registry.DefEntry{
	Name:  "RealOfIntDef",
	Key:   "prop_f35cd36de431c754",
	Const: "real_of_int",
	Type:  "int → real",
	Equations: []string{
		"∀p:prod(num, num). real_of_int(⁅p⁆) = &(fst(p)) - &(snd(p))",
	},
	Respects: []Action{Unfold(int_construction.NatDiffEqDef), ByArith()},
	Deps:     []registry.EntryLike{int_construction.NatDiffEqDef},
})}

// IntOfRealDef — and back: the integer whose real is r, chosen. It
// says nothing about a real that is not an integer, which is why
// IntOfRealMembership reads `integer` off the round trip.
var IntOfRealDef = intOfRealDefThm{family.Define(registry.DefEntry{
	Name:      "IntOfRealDef",
	Key:       "prop_872c4b6dbe41276d",
	Const:     "int_of_real",
	Type:      "real → int",
	Equations: []string{"∀r:real. int_of_real(r) = εx:int. real_of_int(x) = r"},
	Deps:      []registry.EntryLike{RealOfIntDef},
})}
