package registry

import (
	"fmt"

	"github.com/euc-ai/xugo/prover/proof"
	"google.golang.org/protobuf/encoding/protowire"
)

// PreloadVerifiedRecords loads just the three edge tables in a replay
// child. The caller must first match the complete blob against an
// inventory built with full decoding. CNFStore still reads the original
// bytes, and AdoptCNF clears the preload along with the store.
func (f *Family) PreloadVerifiedRecords() {
	f.loadRecords(decodeRecords)
}

// Copy fields in wire order so the generated decoder handles repeated
// map keys and empty rows exactly as in a full decode. Other payloads
// (including nested certificate messages) are opaque here.
func decodeRecords(blob []byte) *proof.CNFCache {
	var rows []byte
	for len(blob) > 0 {
		num, _, n := protowire.ConsumeField(blob)
		if n < 0 {
			panic(fmt.Sprintf("CNFCache field: %v", protowire.ParseError(n)))
		}
		switch num {
		case 4, 5, 7: // member_capabilities, member_deps, member_unfolds
			rows = append(rows, blob[:n]...)
		}
		blob = blob[n:]
	}
	return proof.DecodeCNFCache(rows)
}
