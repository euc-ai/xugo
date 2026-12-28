package initial_kit

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed initial_kit.cnf.pb
var familyCNF []byte

// The dart knit of a disk patch (U, τ): a record a over the vertex ρ(a) with a state φ(a, p) at each
// port p is socketed there by the dart (ρ(a), p), its mate under τ and the state.
var family = registry.NewFamily(
	"graph/port_map/disk_compression/initial_kit", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "dart sockets", Text: "λa:A. λp:num. (((ρ(a), p), φ(a, p)), (τ((ρ(a), p)), φ(a, p)))"},
})
