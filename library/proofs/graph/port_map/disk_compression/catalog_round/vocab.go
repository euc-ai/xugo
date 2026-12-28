// vocab.go — the chapter's record type as a phantom of the typed term surface, declared beside its
// mint (ext/holtype_phantom.go).

package catalog_round

import (
	"github.com/euc-ai/xugo/ext"
)

// DiskAlternatives is `disk_alternatives(B)`: the alternatives of one descriptor, each a window with
// its port map, stubs, exponent and records, the records' sockets keyed in B.
type DiskAlternatives[Key ext.TypePhantom] struct{}

func (DiskAlternatives[Key]) Reify() ext.HolType {
	return ext.MakeType("disk_alternatives", ext.HolTypeOf[Key]())
}
