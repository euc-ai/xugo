// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package k_compact_support

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// RelativeTriple is `relative_triple(A)`: a relative K-theory triple of two
// projection bundles and a connecting matrix map as one record value.
type RelativeTriple[Point ext.TypePhantom] struct{}

func (RelativeTriple[Point]) Reify() ext.HolType {
	return MakeType("relative_triple", ext.HolTypeOf[Point]())
}
