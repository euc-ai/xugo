// types.go — the Go type of a class of pairs of the geometric curve, a set
// of pairs of subsets of the field, as this family's proof files name it.

package curve_tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

type picardClass = Set[Prod[Set[A], Set[A]]]
