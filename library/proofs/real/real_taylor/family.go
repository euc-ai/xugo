// family.go — the real_taylor family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF
// cache. Proof files carry entry vars; they never call InstallCNFCache
// — the replay harness installs familyCNF env-side before every
// member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=real_taylor.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=real/real_taylor go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// Note the two spellings: XUGO_RECORD_FAMILY takes the registered member name,
// which carries the family's BASE name; XUGO_FAMILY_GC takes the family's FULL
// domain path.

package real_taylor

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed real_taylor.cnf.pb
var familyCNF []byte

// family is the family handle. Its name is the full domain path: the
// recorder locates real/real_taylor/real_taylor.cnf.pb from it, and the registered
// entry prefix is the name's last segment (`real_taylor.<Member>`). Its
// numbers are reals: an `&` no operand anchors is ℝ's embedding, by
// the declaration on the handle.
var family = registry.NewFamily("real/real_taylor", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "taylorSum", Text: "Σ_{k∈0 .. n} D(k)(c) * real_pow(x - c, k) / &factorial(k)"},
	{Name: "T", Text: "λt:real. Σ_{k∈0 .. n} D(k)(t) * real_pow(x - t, k) / &factorial(k)"},
	{Name: "T'", Text: "λt:real. D(n + 1)(t) * real_pow(x - t, n) / &factorial(n)"},
	{Name: "Q", Text: "λt:real. real_pow(x - t, n + 1) / &factorial(n + 1)"},
	{Name: "Q'", Text: "λt:real. -(real_pow(x - t, n) / &factorial(n))"},
})
