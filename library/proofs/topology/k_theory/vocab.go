// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package k_theory

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// VirtualBundle is `virtual_bundle(A)`: a formal difference of two complex
// projection bundles as one record value.
type VirtualBundle[Point ext.TypePhantom] struct{}

func (VirtualBundle[Point]) Reify() ext.HolType {
	return MakeType("virtual_bundle", ext.HolTypeOf[Point]())
}
