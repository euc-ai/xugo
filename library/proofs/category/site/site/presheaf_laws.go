// presheaf_laws.go — a presheaf of sets opened to the four laws of its
// definition, for the proofs here and in the chapters of points and
// stalks above this one.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

// PresheafLaws is a presheaf of sets read by its definition: the category,
// restriction keeps sections, restriction along an identity changes
// nothing, and a composite restricts in two steps.
type PresheafLaws struct {
	Category, Carry, Fix, TwoSteps Fact
}

// ReadPresheaf opens a presheaf of sets to its laws.
func ReadPresheaf(a *Argument, presheaf Fact) PresheafLaws {
	laws := a.Conjuncts(
		a.Unfolded(presheaf, SitePresheafDef),
		"C is a category",
		"restriction carries sections to sections",
		"restriction along an identity changes nothing",
		"restriction along a composite is restriction in two steps")
	return PresheafLaws{Category: laws[0], Carry: laws[1], Fix: laws[2], TwoSteps: laws[3]}
}
