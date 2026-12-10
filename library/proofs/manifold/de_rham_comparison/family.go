package de_rham_comparison

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_sheaf"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/manifold_embedding"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/smooth_singular"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/thom_form"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed de_rham_comparison.cnf.pb
var familyCNF []byte

// family is the family handle. The chapter reads de_rham_sheaf's table: the
// points of the open site, the locally constant real functions with their
// restriction and their sheaf cohomology, and the restriction of forms with
// the augmentation that reads a function as a 0-form. Its own table names,
// for the smooth singular simplices of an open W, the cochains inside W, the
// restriction of a cochain to them, their quotient by the locally zero
// cochains with its restriction along an inclusion, the class map, and the
// vertex class of a function; integration on the open submanifold W into the
// smooth quotient; and the cohomologies of an open set with the maps between
// them.
var family = registry.NewFamily("manifold/de_rham_comparison", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(de_rham_sheaf.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "smoothCochains", Text: "λW:set(A). " +
			"    singular_cochain_complex_of(singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), W))"},
		{Name: "smoothQuotient", Text: "λW:set(A). " +
			"    quotient_complex(«smoothCochains»(W), " +
			"        singular_local_zero(T, smooth_singular_set⟨n⟩(T, 𝒜), W))"},
		{Name: "smoothClass", Text: "λW:set(A). λm:num. " +
			"    quotient_complex_class(«smoothCochains»(W), " +
			"        singular_local_zero(T, smooth_singular_set⟨n⟩(T, 𝒜), W), " +
			"        m)"},
		{Name: "cochainsToSmooth", Text: "λW:set(A). λm:num. " +
			"    singular_cochain_restriction(singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), W), m)"},
		{Name: "smoothQuotientRestrict", Text: "λq:num. λf:morphism_triple(set(A), bool). " +
			"    quotient_complex_map(«smoothCochains»(f.source), " +
			"        singular_local_zero(T, smooth_singular_set⟨n⟩(T, 𝒜), f.source), " +
			"        «cochainsToSmooth»(f.source), " +
			"        q)"},
		{Name: "smoothVertex", Text: "λW:set(A). λs:(A → real). " +
			"    «smoothClass»(W, " +
			"        0, " +
			"        λσ:((num → real) → A). " +
			"            COND(σ ∈ singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), W).simplices(0), " +
			"                s(σ(basis_vector(0))), " +
			"                &0))"},
		{Name: "integrate", Text: "λj:num. " +
			"λW:set(A). " +
			"λω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    «smoothClass»(W, " +
			"        j, " +
			"        de_rham_integration_cochain⟨n⟩(subtopology(T, W), " +
			"            open_submanifold_atlas⟨n⟩(T, 𝒜, W), " +
			"            j, " +
			"            ω))"},
		// The cohomologies of an open set U in degree k and the maps between them: α, β
		// and b_∞ take de Rham, continuous and smooth singular classes into the sheaf
		// cohomology «sheafCohomology»(U, k); I is integration and r restriction to smooth
		// simplices on the open submanifold U, and «classical» is its de Rham comparison.
		{Name: "deRham", Text: "λU:set(A). λk:num. " +
			"    de_rham_cohomology_module⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U), k)"},
		{Name: "singularCohomology", Text: "λU:set(A). λk:num. " +
			"    cohomology_module(singular_cochain_complex(subtopology(T, U)), k)"},
		{Name: "α", Text: "λU:set(A). λk:num. de_rham_sheaf_comparison⟨n⟩(T, 𝒜, U, k)"},
		{Name: "β", Text: "λU:set(A). λk:num. singular_sheaf_comparison(T, singular_set(T), U, k)"},
		{Name: "b_∞", Text: "λU:set(A). λk:num. " +
			"    singular_sheaf_comparison(T, smooth_singular_set⟨n⟩(T, 𝒜), U, k)"},
		{Name: "I", Text: "λU:set(A). λk:num. " +
			"    de_rham_integration_class⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U), k)"},
		{Name: "r", Text: "λU:set(A). λk:num. " +
			"    singular_cohomology_restriction( " +
			"        smooth_singular_set⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U)), k)"},
		{Name: "classical", Text: "λU:set(A). λk:num. " +
			"    de_rham_comparison⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U), k)"},
	})
