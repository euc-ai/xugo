// vocab.go — the chapter's record types as phantoms of the typed term surface, declared beside
// their mint (ext/holtype_phantom.go).

package knit_reset

import (
	"github.com/euc-ai/xugo/ext"
)

// TileLabel is `tile_label(C)`: a profile of type C with a panel label and a separator label.
type TileLabel[Profile ext.TypePhantom] struct{}

func (TileLabel[Profile]) Reify() ext.HolType {
	return ext.MakeType("tile_label", ext.HolTypeOf[Profile]())
}

// PortEnvironment is `port_environment(A)`: a label of type A of its own, and at each port a
// reported label and the port behind it.
type PortEnvironment[Label ext.TypePhantom] struct{}

func (PortEnvironment[Label]) Reify() ext.HolType {
	return ext.MakeType("port_environment", ext.HolTypeOf[Label]())
}
