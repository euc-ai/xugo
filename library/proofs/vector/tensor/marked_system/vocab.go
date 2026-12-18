// vocab.go — the chapter's record types as phantoms of the typed term
// surface, declared beside their mints (ext/holtype_phantom.go).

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

// PacketSystem is `packet_system`: the packets of a system at its indices,
// the matrix that mixes the indices, the basal depths, the current scale and
// the residual widths.
type PacketSystem struct{}

func (PacketSystem) Reify() ext.HolType {
	return MakeType("packet_system")
}
