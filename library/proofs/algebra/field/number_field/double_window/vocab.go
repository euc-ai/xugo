// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package double_window

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// DoubleWindow is `double_window`: a base field inside a host field, a
// width, a Frobenius class of the base field and an offset, the height of
// the far band.
type DoubleWindow struct{}

func (DoubleWindow) Reify() ext.HolType {
	return MakeType("double_window")
}
