// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package site_tensor

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// SiteTensor is `site_tensor(A, B)`: a tensor with scalars of type A
// whose local spaces stand at sites of type B.
type SiteTensor[Scalar, Site ext.TypePhantom] struct{}

func (SiteTensor[Scalar, Site]) Reify() ext.HolType {
	return MakeType("site_tensor", ext.HolTypeOf[Scalar](), ext.HolTypeOf[Site]())
}
