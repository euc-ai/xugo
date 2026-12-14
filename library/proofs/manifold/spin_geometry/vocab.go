// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package spin_geometry

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// SpinStructureOps is `spin_structure_ops(A)`: an embedded Spin atlas, spinor
// projection bundle, local unitary spinor frames and lifted spinor connection
// packed as one record value.
type SpinStructureOps[Point ext.TypePhantom] struct{}

func (SpinStructureOps[Point]) Reify() ext.HolType {
	return MakeType("spin_structure_ops", ext.HolTypeOf[Point]())
}
