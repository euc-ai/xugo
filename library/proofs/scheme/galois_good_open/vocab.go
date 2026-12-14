// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package galois_good_open

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// GoodOpen is `good_open(A)`: a good open's ambient field, constants,
// function field, parameter, chart and denominator, as one value.
type GoodOpen[Elem ext.TypePhantom] struct{}

func (GoodOpen[Elem]) Reify() ext.HolType {
	return MakeType("good_open", ext.HolTypeOf[Elem]())
}
