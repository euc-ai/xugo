// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package arithmetic_jet

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// JetFrame is `jet_frame(D)`: a sequence of window systems on the index type
// D rescaled along an ultrafilter at a scale, a prime with a reference place
// above it, a number field, and at each index of the rescaled system a
// conjugation of the reference place onto the place of the index.
type JetFrame[Index ext.TypePhantom] struct{}

func (JetFrame[Index]) Reify() ext.HolType {
	return MakeType("jet_frame", ext.HolTypeOf[Index]())
}
