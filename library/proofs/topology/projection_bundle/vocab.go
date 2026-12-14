// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package projection_bundle

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// ProjectionBundleOps is `projection_bundle_ops(A)`: a bundle's ambient
// dimension bound and matrix-valued Hermitian projection as one record value.
type ProjectionBundleOps[Point ext.TypePhantom] struct{}

func (ProjectionBundleOps[Point]) Reify() ext.HolType {
	return MakeType("projection_bundle_ops", ext.HolTypeOf[Point]())
}
