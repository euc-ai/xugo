// family.go — the singular_cohomology family manifest: the registry handle
// every member registers into, the real ring's instance, the chapter's
// abbreviations, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=singular_cohomology.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=simplicial/singular_cohomology go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package singular_cohomology

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"

	// The chapters whose vocabulary the family's definitions and
	// statements spell, linked so that it parses.
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/simplicial/singular_homology"
)

//go:embed singular_cohomology.cnf.pb
var familyCNF []byte

// A singular simplex of K, and a real function on them: a cochain, or a
// chain when its support is finite. The two are one Go type, named for
// the role the value plays.
type (
	singularSimplex = Fun[Fun[Nat, Real], A]
	realCochain     = Fun[singularSimplex, Real]
	realChain       = Fun[singularSimplex, Real]
)

// family is the family handle; the registered entry prefix is
// `singular_cohomology.<Member>`. Its cochains are real: the real ring's
// instance binds the ring components a statement leaves unspelled, and a
// bare `&n` reads as a real (the coerce domain). The real chains of K are
// `simplicial_chain_complex(real_ring, K)`. The chapter's table names K's
// boundary, the face sum of a simplex, and the pairing ⟨c, z⟩ of a cochain
// with a chain — the free lift of c along the generators, Σ_σ z(σ) c(σ)
// over the finite support of a chain z — and, as singular_homology's table
// does, the condition the small-chains theorem puts on a family K of
// simplices: singular, and closed under reading through affine simplices.
// The pairing is spelled in the reals' own operations, the form the ring's
// components reduce to and the instance-bound short forms (delta_at(σ),
// alternating_sign(i)) take, so a rewrite by a pairing law meets the goals it
// is used on; the boundary keeps the ring's components, which the statements
// of the chain complex read.
var family = registry.NewFamily("simplicial/singular_cohomology", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "boundary", Text: "simplicial_boundary(real_ring.add, " +
			"    real_ring.zero, " +
			"    real_ring.one, " +
			"    real_ring.neg, " +
			"    real_ring.mul, " +
			"    K.d)"},
		{Name: "face sum", Text: "face_sum(real_ring.add, " +
			"    real_ring.zero, " +
			"    real_ring.one, " +
			"    real_ring.neg, " +
			"    real_ring.mul, " +
			"    K.d)"},
		{Name: "pairing", Text: "free_lift(&0, real_add, &0, real_mul)"},
		{Name: "affine-closed", Text: "λK:simplicial_ops((num → real) → A). " +
			"∀n₁ n₂:num. " +
			"∀σ₁:((num → real) → A). " +
			"∀w₁:(num → num → real). " +
			"    σ₁ ∈ K.simplices(n₁) ∧ w₁ ∈ affine_simplices(euclidean_simplex(n₁), n₂) ⇒ " +
			"    singular_affine_simplex(σ₁, n₂, w₁) ∈ K.simplices(n₂)"},
		{Name: "singular and affine-closed", Text: "λT:set(set(A)). λK:simplicial_ops((num → real) → A). " +
			"    (∀n₁:num. K.simplices(n₁) ⊆ singular_simplices(T, n₁)) ∧ «affine-closed»(K)"},
	})
