// family.go — the cone_restriction family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package cone_restriction

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cone_restriction.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of
// the natural numbers into the real line, and its table names the body of a
// context C at an assignment x truncated at the level n; the terms of the
// contexts D and C truncated at the level n, grouped at their sites; the sites
// of two restrictions on S₁ and S₂ with the sites of the legs of C and D.
var family = registry.NewFamily(
	"vector/tensor/cone_value/cone_restriction", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "truncated", Text: "λn:num. λx:(num → num). site_truncate(field_ring(K), n, C.body(x))"},
	// The terms of D and of C truncated at the level n, grouped at their sites.
	{Name: "termD", Text: "λn:num. λx:(num → num). " +
		"    site_group(field_ring(K), site_truncate(field_ring(K), n, D.body(x)), D.site)"},
	{Name: "termC", Text: "λn:num. λx:(num → num). " +
		"    site_group(field_ring(K), «truncated»(n, x), C.site)"},
	// The sites of two restrictions on S₁ and S₂ with the sites of the legs of C and of D.
	{Name: "within", Text: "S₁ ∪ " +
		"S₂ ∪ " +
		"image(C.site, {j:num | j < C.legs}) ∪ " +
		"image(D.site, {j:num | j < D.legs})"},
})
