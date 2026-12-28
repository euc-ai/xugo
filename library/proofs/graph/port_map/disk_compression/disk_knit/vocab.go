// vocab.go — the chapter's record types as phantoms of the typed term surface, declared beside
// their mint (ext/holtype_phantom.go).

package disk_knit

import (
	"github.com/euc-ai/xugo/ext"
)

// DiskGate is `disk_gate`: a number of coordinates with a slope and a limit at each.
type DiskGate struct{}

func (DiskGate) Reify() ext.HolType { return ext.MakeType("disk_gate") }

// DiskSlabKit is `disk_slab_kit`: the records kept for one slab, with their sockets, terminal
// labels, bits, heats, exponents, weights and charges.
type DiskSlabKit struct{}

func (DiskSlabKit) Reify() ext.HolType { return ext.MakeType("disk_slab_kit") }
