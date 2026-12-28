// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package cone_context

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// ConeContext is `cone_context(A)`: finitely many variables with their
// alphabets and sectors, and a body of tensors with scalars of type A, one
// for each assignment of the variables, on legs placed in the plane.
type ConeContext[Scalar ext.TypePhantom] struct{}

func (ConeContext[Scalar]) Reify() ext.HolType {
	return MakeType("cone_context", ext.HolTypeOf[Scalar]())
}
