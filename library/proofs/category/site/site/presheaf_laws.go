// presheaf_laws.go — a presheaf of sets read at the four axioms of its
// structure, for the proofs here and in the chapters of points and
// stalks above this one.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

// PresheafLaws is a presheaf of sets read at its axioms: the category,
// restriction keeps sections, restriction along an identity changes
// nothing, and a composite restricts in two steps.
type PresheafLaws struct {
	Category, Carry, Fix, TwoSteps Fact
}

// ReadPresheaf reads a presheaf of sets at its four axioms.
func ReadPresheaf(_ *Argument, presheaf Fact) PresheafLaws {
	return PresheafLaws{
		Category: PresheafCategory.Read(presheaf).AsFact(),
		Carry:    PresheafRestricts.Read(presheaf).AsFact(),
		Fix:      PresheafIdentity.Read(presheaf).AsFact(),
		TwoSteps: PresheafCompose.Read(presheaf).AsFact(),
	}
}
