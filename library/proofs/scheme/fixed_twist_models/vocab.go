// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package fixed_twist_models

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// TwistMaps is `twist_maps(A)`: the generator, equation and weight of a plane
// model for each element of the group, as one value.
type TwistMaps[Elem ext.TypePhantom] struct{}

func (TwistMaps[Elem]) Reify() ext.HolType {
	return MakeType("twist_maps", ext.HolTypeOf[Elem]())
}
