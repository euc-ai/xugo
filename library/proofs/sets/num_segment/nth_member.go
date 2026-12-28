// nth_member.go — the members of a set of natural numbers in increasing
// order: the member with a given number of members below it.

package num_segment

import (
	"github.com/euc-ai/xugo/library/registry"
)

// NumSetNthDef — the member number i, counted from zero in increasing
// order, of a set F of natural numbers: the member with exactly i members
// of F below it.
var NumSetNthDef = numSetNthDefThm{family.Define(registry.DefEntry{
	Name:  "NumSetNthDef",
	Key:   "prop_4b9cacb7c32f0b0d",
	Const: "num_set_nth",
	Type:  "set(num) → num → num",
	Equations: []string{
		"∀F:set(num). ∀i:num. num_set_nth(F, i) = εp:num. p ∈ F ∧ card({q:num | q ∈ F ∧ q < p}) = i",
	},
	Reading: "For a finite set it runs once through the members, in increasing order, " +
		"as i runs below their number: at such an i it is a member of F, and different i " +
		"give different members. At an i from the number of members on, and at every i when " +
		"F is empty, no member has i members below it and the value is a number nothing is " +
		"said of; it need not lie in F. An infinite set has a member at every i.",
})}
