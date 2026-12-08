// types.go — the Go types of the field site's arrows, overlap tuples
// and tuples of automorphisms, as this family's proof files name them:
// aliases of the types field_etale_site names.

package field_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

type (
	fieldEtaleArrow   = MorphismTriple[Set[A], Fun[A, A]]
	fieldEtaleLegs    = Prod[fieldEtaleArrow, fieldEtaleArrow]
	fieldEtaleOverlap = Prod[Nat, Fun[Nat, fieldEtaleLegs]]
	galoisTuple       = Fun[Nat, Permutation[A]]
)
