// family.go — the singular_homology family manifest: the registry handle
// every member registers into, the real ring's instance, and the family's
// ONE shared recorded CNF cache. Proof files carry entry vars; they never
// call InstallCNFCache — the replay harness installs familyCNF env-side
// before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=singular_homology.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=simplicial/singular_homology go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// The two envs take DIFFERENT forms: XUGO_RECORD_FAMILY takes the registered
// member name, which carries the family's BASE name; XUGO_FAMILY_GC takes the
// family's FULL domain path.

package singular_homology

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed singular_homology.cnf.pb
var familyCNF []byte

// family is the family handle; the registered entry prefix is
// `singular_homology.<Member>`. The chapter declares no vocabulary rows:
// it mints its constants through its definition entries and reads the
// rest elsewhere, the chains of a family K of simplices as simplicial_chain's
// `simplicial_chain_complex(R, K)`, the free complex on its simplices, their
// boundary as simplicial_chain's, and homology as chain_complex's. The chains are over the ring R a statement binds; the
// standard simplices are real, so the family reads the real ring's
// instance, which binds the components a vector or linear map of ℝⁿ
// leaves unspelled, and a bare `&n` reads as a real (the coerce domain).
//
// The table names the maps the subdivision argument composes, over the
// binders its statements share — the ring R, the space T, the cover 𝒰, the
// family K of simplices and a simplex σ: the linear extension of a map on simplices to
// chains, the subdivision S and its homotopy H in degree n, the iterates
// Sʳ, the small-chain homotopy D (H Sʳ summed over r below the depth of each
// simplex), the sums of H Sʳ over r < p, the boundary of the singular set and
// of K; σ read
// through the affine simplices of its standard simplex, the boundary of the
// affine chains, and a map of ℝⁿ applied to each vertex of a vertex list; and
// the condition the small-chains theorem puts on K: closed under reading
// through affine simplices, and made of singular simplices of T.
var family = registry.NewFamily("simplicial/singular_homology", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "lift", Text: "free_lift(R.zero, fun_add(R.add), fun_zero(R.zero), fun_smul(R.mul))"},
		{Name: "subdivision", Text: "λn:num. λτ:((num → real) → D). singular_subdivision(R, n, τ)"},
		{Name: "homotopy", Text: "λn:num. λτ:((num → real) → D). singular_subdivision_homotopy(R, n, τ)"},
		{Name: "iterate", Text: "λn:num. function_iterate(«lift»(«subdivision»(n)))"},
		{Name: "small homotopy", Text: "λn:num. " +
			"    «lift»(λσ:((num → real) → D). small_chain_homotopy(R, 𝒰, n, σ))"},
		{Name: "homotopy sum", Text: "λn p:num. λw:(((num → real) → D) → A). " +
			"    module_sum(fun_add(R.add), " +
			"        fun_zero(R.zero), " +
			"        {r:num | r < p}, " +
			"        λr:num. «lift»(«homotopy»(n), «iterate»(n, r, w)))"},
		{Name: "boundary", Text: "simplicial_boundary(R.add, " +
			"    R.zero, " +
			"    R.one, " +
			"    R.neg, " +
			"    R.mul, " +
			"    singular_set(T).d)"},
		{Name: "boundary of K", Text: "simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, K.d)"},
		{Name: "through σ", Text: "λn:num. λw:(num → num → real). singular_affine_simplex(σ, n, w)"},
		{Name: "affine boundary", Text: "simplicial_boundary(R.add, " +
			"    R.zero, " +
			"    R.one, " +
			"    R.neg, " +
			"    R.mul, " +
			"    λn:num. tuple_delete⟨A:num → real⟩)"},
		{Name: "vertexwise", Text: "λL₁:((num → real) → num → real). λv₁:(num → num → real). λj₁:num. " +
			"    L₁(v₁(j₁))"},
		{Name: "affine-closed", Text: "λK:simplicial_ops((num → real) → D). " +
			"∀n₁ n₂:num. " +
			"∀σ₁:((num → real) → D). " +
			"∀w₁:(num → num → real). " +
			"    σ₁ ∈ K.simplices(n₁) ∧ w₁ ∈ affine_simplices(euclidean_simplex(n₁), n₂) ⇒ " +
			"    singular_affine_simplex(σ₁, n₂, w₁) ∈ K.simplices(n₂)"},
		{Name: "singular and affine-closed", Text: "λT:set(set(D)). λK:simplicial_ops((num → real) → D). " +
			"    (∀n₁:num. K.simplices(n₁) ⊆ singular_simplices(T, n₁)) ∧ «affine-closed»(K)"},
	})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
