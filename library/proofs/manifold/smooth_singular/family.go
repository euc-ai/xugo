package smooth_singular

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_homology"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed smooth_singular.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("manifold/smooth_singular", familyCNF).
	WithOuterAbbrev(singular_homology.ChapterAbbrev, de_rham.ChapterAbbrev).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "small", Text: "singular_small_set(smooth_singular_set(M), 𝒰)"},
		{Name: "small chains", Text: "simplicial_chain_complex(real_ring, «small»)"},
		{Name: "prism", Text: "λH:(prod(A, num → real) → B). λn:num. λj:num. λσ:((num → real) → A). " +
			"    normalize_on(euclidean_simplex(n + 1), " +
			"        junk, " +
			"        λu:(num → real). H((σ(euclidean_codegeneracy(j, u)), «time point»(Σ_{k<j + 1} u(k)))))"},
		{Name: "pulled back", Text: "λe:prod(set(num → real), (num → real) → A). " +
			"λψ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"λx:(num → real). " +
			"    manifold_form_pullback(euclidean_open_manifold(k + 1, fst(e)), " +
			"        M, " +
			"        k, " +
			"        snd(e), " +
			"        ψ, " +
			"        (fst(e), identity_map), " +
			"        x, " +
			"        «edge frame»(k))"},
		{Name: "frame", Text: "λi:num. λj:num. COND(i < k + 1 ∧ j < k, «edge frame»(k, i, j), &0)"},
		{Name: "domain", Text: "λd:prod(set(A), A → num → real). " +
			"λe:prod(set(num → real), (num → real) → A). " +
			"    image(identity_map, {x:(num → real) | x ∈ fst(e) ∧ snd(e)(x) ∈ fst(d)})"},
		{Name: "coordinates", Text: "λd:prod(set(A), A → num → real). " +
			"λe:prod(set(num → real), (num → real) → A). " +
			"    snd(d) ∘ snd(e) ∘ inverse_on(fst(e), identity_map)"},
		{Name: "Jacobian", Text: "λd:prod(set(A), A → num → real). " +
			"λe:prod(set(num → real), (num → real) → A). " +
			"λx:(num → real). " +
			"    vec_jacobian_matrix⟨k + 1, M.dim⟩(«coordinates»(d, e), x)"},
		{Name: "head", Text: "λj:num. COND(j < k, j + 1, 0)"},
		{Name: "column", Text: "λj:num. basis_vector(«head»(j)) - basis_vector(0)"},
		{Name: "simplex integral", Text: "λh:((num → real) → real). " +
			"    vec_integral⟨k⟩(λx:(num → real). " +
			"            COND(vec⟨k⟩(x) ∧ simplex_affine_coordinates(k, x) ∈ euclidean_simplex(k), h(x), &0))"},
		{Name: "reduced simplex", Text: "{x:num → real | " +
			"    vec⟨k⟩(x) ∧ simplex_affine_coordinates(k, x) ∈ euclidean_simplex(k)}"},
		{Name: "coordinate integral", Text: "λU:set(num → real). " +
			"λψ:(prod(set(num → real), (num → real) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"    «simplex integral»(λx:(num → real). " +
			"            ψ((U, identity_map), simplex_affine_coordinates(k, x), «edge frame»(k)))"},
		{Name: "chosen", Text: "εe:prod(set(num → real), (num → real) → A). " +
			"    smooth_simplex_extension(M, k, σ, e)"},
		{Name: "α+β", Text: "λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"    α(c, y, P) + β(c, y, P)"},
		{Name: "r·ω", Text: "λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"    r * ω(c, y, P)"},
	})
