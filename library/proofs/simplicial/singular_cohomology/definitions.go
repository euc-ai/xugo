// definitions.go — the real singular cochains of K, a record of singular
// simplices with faces and degeneracies: in degree k the real functions
// vanishing off the k-simplices, with the alternating sum over the faces
// for coboundary; the cochains of a space and their pullback along a map;
// the restriction of cochains to a simplicial subset; the evaluation of
// cohomology classes on homology classes; and the real Betti numbers and
// Euler characteristic of a space.

package singular_cohomology

import (
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexOfDef — `singular_cochain_complex_of(K)`: the real cochains of K,
// the functions vanishing off the simplices of each degree, with the
// alternating sum over the faces of a simplex for coboundary.
var ComplexOfDef = complexOfDefThm{family.Define(registry.DefEntry{
	Name:  "ComplexOfDef",
	Key:   "prop_cd5027febe8ac1f7",
	Const: "singular_cochain_complex_of",
	Type:  "simplicial_ops((num → real) → A) → complex_ops(real, ((num → real) → A) → real)",
	Reading: "A cochain is a function on the basis of a free chain module, extended by zero off " +
		"that basis. The differential reads the faces of a (k + 1)-simplex; no predecessor at zero occurs.",
	Equations: []string{
		"∀K:simplicial_ops((num → real) → A). " +
			"    singular_cochain_complex_of(K) = " +
			"    pack_complex((λc:(((num → real) → A) → real). " +
			"        λe:(((num → real) → A) → real). " +
			"        λσ:((num → real) → A). " +
			"            c(σ) + e(σ)), " +
			"        (λσ:((num → real) → A). &0), " +
			"        (λc:(((num → real) → A) → real). λσ:((num → real) → A). -c(σ)), " +
			"        (λr:real. λc:(((num → real) → A) → real). λσ:((num → real) → A). r * c(σ)), " +
			"        (λk:num. " +
			"            {c:(((num → real) → A) → real) | " +
			"                ∀σ:((num → real) → A). σ ∉ K.simplices(k) ⇒ c(σ) = &0}), " +
			"        (λk:num. λc:(((num → real) → A) → real). λσ:((num → real) → A). " +
			"            COND(σ ∈ K.simplices(k + 1), " +
			"                real_sum({i:num | i ≤ k + 1}, λi:num. (-&1)^i * c(K.d(k + 1, i, σ))), " +
			"                &0)))",
	},
})}

// ComplexDef — `singular_cochain_complex(T)`: the real singular cochains of
// the space, those of its singular simplicial set.
var ComplexDef = complexDefThm{family.Define(registry.DefEntry{
	Name:  "ComplexDef",
	Key:   "prop_1942b3df6fa444e2",
	Const: "singular_cochain_complex",
	Type:  "set(set(A)) → complex_ops(real, ((num → real) → A) → real)",
	Deps:  []registry.EntryLike{ComplexOfDef},
	Equations: []string{
		"∀T:set(set(A)). singular_cochain_complex(T) = singular_cochain_complex_of(singular_set(T))",
	},
})}

// PullbackOfDef — `singular_cochain_pullback_of(K, f)`: the pullback of
// cochains along f, which reads a cochain at the image under f of each
// k-simplex of K and is zero off the k-simplices.
var PullbackOfDef = pullbackOfDefThm{family.Define(registry.DefEntry{
	Name:  "PullbackOfDef",
	Key:   "prop_cdfa9523bd7a409c",
	Const: "singular_cochain_pullback_of",
	Type: "simplicial_ops((num → real) → A) → " +
		"(A → B) → " +
		"num → " +
		"(((num → real) → B) → real) → " +
		"((num → real) → A) → " +
		"real",
	Equations: []string{
		"∀K:simplicial_ops((num → real) → A). " +
			"∀f:(A → B). " +
			"∀k:num. " +
			"∀c:(((num → real) → B) → real). " +
			"∀σ:((num → real) → A). " +
			"    singular_cochain_pullback_of(K, f, k, c, σ) = " +
			"    COND(σ ∈ K.simplices(k), c(singular_map(f, k, σ)), &0)",
	},
})}

// PullbackDef — `singular_cohomology_pullback(T, f)`: the map in
// cohomology that pulling cochains back along f to T's singular simplices
// induces.
var PullbackDef = pullbackDefThm{family.Define(registry.DefEntry{
	Name:  "PullbackDef",
	Key:   "prop_8851257fd726a0d6",
	Const: "singular_cohomology_pullback",
	Type: "set(set(A)) → " +
		"(A → B) → " +
		"num → " +
		"set(((num → real) → B) → real) → " +
		"set(((num → real) → A) → real)",
	Deps: []registry.EntryLike{ComplexDef, PullbackOfDef},
	Equations: []string{
		"∀T:set(set(A)). ∀f:(A → B). " +
			"    singular_cohomology_pullback(T, f) = " +
			"    cohomology_map(singular_cochain_complex(T), singular_cochain_pullback_of(singular_set(T), f))",
	},
})}

// RestrictionDef — `singular_cochain_restriction(K, k, c)`: the cochain c
// restricted to the k-simplices of K, zero off them.
var RestrictionDef = restrictionDefThm{family.Define(registry.DefEntry{
	Name:  "RestrictionDef",
	Key:   "prop_b21623ea4408bdec",
	Const: "singular_cochain_restriction",
	Type: "simplicial_ops((num → real) → A) → " +
		"num → " +
		"(((num → real) → A) → real) → " +
		"((num → real) → A) → " +
		"real",
	Equations: []string{
		"∀K:simplicial_ops((num → real) → A). ∀k:num. ∀c:(((num → real) → A) → real). " +
			"    singular_cochain_restriction(K, k, c) = normalize_on(K.simplices(k), &0, c)",
	},
})}

// CohomologyRestrictionDef — `singular_cohomology_restriction(K)`: the map
// into the cohomology of K's cochains that restricting cochains to the
// simplices of K induces.
var CohomologyRestrictionDef = cohomologyRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "CohomologyRestrictionDef",
	Key:   "prop_7841147ff6645712",
	Const: "singular_cohomology_restriction",
	Type: "simplicial_ops((num → real) → A) → " +
		"num → " +
		"set(((num → real) → A) → real) → " +
		"set(((num → real) → A) → real)",
	Deps: []registry.EntryLike{ComplexOfDef, RestrictionDef},
	Equations: []string{
		"∀K:simplicial_ops((num → real) → A). " +
			"    singular_cohomology_restriction(K) = " +
			"    cohomology_map(singular_cochain_complex_of(K), singular_cochain_restriction(K))",
	},
})}

// EvaluationDef — `singular_cohomology_evaluation(K, k)`: cohomology
// classes of the real cochains of K evaluated on homology classes of its
// real chains in degree k, the evaluation of the dual of the chains based
// by the identity on the simplices: a class s goes to the functional that
// pairing with a cocycle chosen in s induces on homology.
var EvaluationDef = evaluationDefThm{family.Define(registry.DefEntry{
	Name:  "EvaluationDef",
	Key:   "prop_f2d633683694ac83",
	Const: "singular_cohomology_evaluation",
	Type: "simplicial_ops((num → real) → A) → " +
		"num → " +
		"set(((num → real) → A) → real) → " +
		"set(((num → real) → A) → real) → " +
		"real",
	Reading: "The pairing is a finite sum, Σ_σ z(σ) c(σ) over the " +
		"support of a cycle z. Off the homology classes the value is zero.",
	Equations: []string{
		"∀K:simplicial_ops((num → real) → A). ∀k:num. " +
			"    singular_cohomology_evaluation(K, k) = " +
			"    free_dual_evaluation(real_ring, " +
			"        regular_module(real_ring), " +
			"        simplicial_chain_complex(real_ring, K), " +
			"        λn:num. λa:(((num → real) → A) → real). a, " +
			"        k)",
	},
})}

// BettiDef — `singular_betti(T, k)`: the k-th real Betti number of the
// space, the dimension of its real singular homology in degree k.
var BettiDef = bettiDefThm{family.Define(registry.DefEntry{
	Name:  "BettiDef",
	Key:   "prop_2e1d7299e473153a",
	Const: "singular_betti",
	Type:  "set(set(A)) → num → num",
	Equations: []string{
		"∀T:set(set(A)). ∀k:num. " +
			"    singular_betti(T, k) = " +
			"    module_dim(real_ring, homology_module(singular_complex(real_ring, T), k))",
	},
})}

// EulerDef — `singular_euler(T, n)`: the alternating sum of the real Betti
// numbers of the space in the degrees up to n.
var EulerDef = eulerDefThm{family.Define(registry.DefEntry{
	Name:  "EulerDef",
	Key:   "prop_5a17e41550f2d7cf",
	Const: "singular_euler",
	Type:  "set(set(A)) → num → real",
	Deps:  []registry.EntryLike{BettiDef},
	Reading: "The dimension bound is explicit. This is the topological " +
		"Euler characteristic when homology is finite dimensional and vanishes " +
		"above n; comparison supplies those hypotheses for compact n-manifolds.",
	Equations: []string{
		"∀T:set(set(A)). ∀n:num. " +
			"    singular_euler(T, n) = real_sum({k:num | k ≤ n}, λk:num. (-&1)^k * &singular_betti(T, k))",
	},
})}
