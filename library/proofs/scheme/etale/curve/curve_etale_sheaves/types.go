// types.go — the Go types of a closed point of the geometric curve and of
// a divisor on it, as this family's proof files name them: aliases of the
// types curve_etale_first_cohomology names.

package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

type (
	etaleChart       = Prod[Set[A], Prod[Set[A], Set[A]]]
	etaleArrow       = MorphismTriple[etaleChart, Fun[A, A]]
	pairClassPoint   = Prod[Set[A], Set[A]]
	pairClassDivisor = Fun[pairClassPoint, Int]
)
