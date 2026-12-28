// family.go — the ultrametric_log_abs family manifest: the registry handle
// every member registers into and the family's recorded CNF cache.

package ultrametric_log_abs

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed ultrametric_log_abs.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// ultrametric_log_abs/ultrametric_log_abs.cnf.pb from the name's basename,
// and the registered entry prefix is `ultrametric_log_abs.<Member>`. The
// table names the terms its statements share.
var family = registry.NewFamily("algebra/field/ultrametric_log_abs", familyCNF).WithAbbrev(Abbrev{
	// The integral elements of K under ν: zero, and the elements where ν is at most zero.
	{Name: "integral", Text: "{ξ:A | ξ ∈ K.carrier ∧ (ξ = K.zero ∨ ν(ξ) ≤ &0)}"},
})
