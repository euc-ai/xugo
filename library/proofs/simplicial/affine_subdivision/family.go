// family.go — the affine_subdivision family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache. Proof files carry entry vars; they never call
// InstallCNFCache — the replay harness installs familyCNF env-side
// before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=affine_subdivision.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=simplicial/affine_subdivision go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// The two envs take DIFFERENT forms: XUGO_RECORD_FAMILY takes the registered
// member name, which carries the family's BASE name; XUGO_FAMILY_GC takes the
// family's FULL domain path.

package affine_subdivision

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed affine_subdivision.cnf.pb
var familyCNF []byte

// family is the family handle; the registered entry prefix is
// `affine_subdivision.<Member>`.
//
// The real ring is the instance a vertex's operations read: vec_linear(L)
// and vec_zero are ℝ's. A statement that binds the coefficient ring
// R:comm_ring_on(A) shadows it, and spells those operations with ℝ's
// components, vec_linear(real_add, real_mul, L) and vec_zero(&0).
//
// The chapter's table names the terms its statements share, written over
// their binders R (the coefficient ring) and L (a map of sequences). The
// faces, λn. tuple_delete, take their entries' type from where the
// boundary stands: it is applied to chains of vertex lists or read between
// their modules, which makes the deleted entries sequences of reals.
var family = registry.NewFamily("simplicial/affine_subdivision", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "lift", Text: "free_lift(R.zero, fun_add(R.add), fun_zero(R.zero), fun_smul(R.mul))"},
		{Name: "boundary", Text: "simplicial_boundary(R.add, " +
			"    R.zero, " +
			"    R.one, " +
			"    R.neg, " +
			"    R.mul, " +
			"    λn:num. tuple_delete)"},
		{Name: "faceSum", Text: "face_sum(R.add, R.zero, R.one, R.neg, R.mul, λn:num. tuple_delete)"},
		{Name: "chains", Text: "λS:set(num → real). λn:num. free_module_record(R, affine_simplices(S, n))"},
		{Name: "subdivision", Text: "λn:num. λv:(num → num → real). affine_subdivision(R, n, v)"},
		{Name: "homotopy", Text: "λn:num. λv:(num → num → real). affine_subdivision_homotopy(R, n, v)"},
		{Name: "cone", Text: "λb:(num → real). free_pushforward(R, family_cons(b))"},
		{Name: "map", Text: "λv:(num → num → real). λj:num. L(v(j))"},
	})

// The phantoms of a vertex list, a chain on vertex lists and a map of
// chains.
type (
	vertexList = Fun[Nat, Fun[Nat, Real]]
	chain      = Fun[vertexList, A]
	chainMap   = Fun[chain, chain]
)
