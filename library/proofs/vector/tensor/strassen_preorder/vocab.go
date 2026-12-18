// vocab.go — the Strassen record type on the typed term surface.

package strassen_preorder

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// StrassenOps holds a preordered semiring's carrier, its two operations,
// their identities and its preorder.
type StrassenOps[Element ext.TypePhantom] struct{}

func (StrassenOps[Element]) Reify() ext.HolType {
	return MakeType(
		"strassen_ops", ext.HolTypeOf[Element]())
}
