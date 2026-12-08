// types.go — the Go type of a tuple of common refinements of the étale
// site, as this family's proof files name it: an alias of the type
// curve_etale_site names.

package curve_etale_objects

import . "github.com/euc-ai/xugo/library/authoring"

type etaleOverlap = Prod[Nat, Fun[Nat, Prod[etaleArrow, etaleArrow]]]
