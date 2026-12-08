// types.go — the Go types of the étale site's objects, arrows and closed
// points, as this family's proof files name them: aliases of the types
// curve_etale_objects names.

package curve_etale_places

import . "github.com/euc-ai/xugo/library/authoring"

type etaleChart = Prod[Set[A], Prod[Set[A], Set[A]]]
type etaleArrow = MorphismTriple[etaleChart, Fun[A, A]]
type etalePoint = Prod[Set[A], Set[A]]
