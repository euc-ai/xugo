// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package smooth_curve

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// CurveModel is `curve_model(A)`: a curve's ambient field, the carrier of its
// function field, its constants, its two charts and their overlap, and its
// coordinate, as one value.
type CurveModel[Elem ext.TypePhantom] struct{}

func (CurveModel[Elem]) Reify() ext.HolType {
	return MakeType("curve_model", ext.HolTypeOf[Elem]())
}
