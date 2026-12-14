// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package smooth_manifold

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// ManifoldOps is `manifold_ops(A)`: a manifold's dimension, topology and
// smooth atlas as one record value.
type ManifoldOps[Point ext.TypePhantom] struct{}

func (ManifoldOps[Point]) Reify() ext.HolType {
	return MakeType("manifold_ops", ext.HolTypeOf[Point]())
}
