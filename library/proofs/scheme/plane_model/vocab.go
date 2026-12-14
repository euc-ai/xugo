// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package plane_model

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// PlaneModel is `plane_model(A)`: an integral plane model's ambient field,
// function field, constants, parameter, generator, equation and weight, as
// one value.
type PlaneModel[Elem ext.TypePhantom] struct{}

func (PlaneModel[Elem]) Reify() ext.HolType {
	return MakeType("plane_model", ext.HolTypeOf[Elem]())
}
