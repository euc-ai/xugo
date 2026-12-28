// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package marked_system

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// TreePacket is `tree_packet`: the letters of the leaves of a packet with
// the vectors of integers they carry, and the list of its markers.
type TreePacket struct{}

func (TreePacket) Reify() ext.HolType {
	return MakeType("tree_packet")
}
