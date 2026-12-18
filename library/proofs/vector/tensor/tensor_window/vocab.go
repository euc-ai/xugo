// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package tensor_window

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// WindowSystem is `window_system(D)`: an ultrafilter on the index type D
// and, at each index, a number field with a point of a price system, formal
// variables with real weights, and a finite ring of residues on letters with
// its lifts and the scalar of its precision.
type WindowSystem[Index ext.TypePhantom] struct{}

func (WindowSystem[Index]) Reify() ext.HolType {
	return MakeType("window_system", ext.HolTypeOf[Index]())
}
