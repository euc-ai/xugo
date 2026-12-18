// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package probe_lattice

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// ConeProbe is `cone_probe(A)`: a context with scalars of type A whose
// variable 0 is the port, and a group on the alphabet of each variable.
type ConeProbe[Scalar ext.TypePhantom] struct{}

func (ConeProbe[Scalar]) Reify() ext.HolType {
	return MakeType("cone_probe", ext.HolTypeOf[Scalar]())
}
