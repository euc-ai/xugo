// types.go — the Go types of the étale site's objects and morphisms and
// of the field site's morphisms, as this family's proof files name them:
// aliases of the types curve_etale_sheaves names.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

type (
	siteObject = Prod[Set[A], Prod[Set[A], Set[A]]]
	siteArrow  = MorphismTriple[siteObject, Fun[A, A]]
	fieldArrow = MorphismTriple[Set[A], Fun[A, A]]
)
