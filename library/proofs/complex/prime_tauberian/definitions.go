package prime_tauberian

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TauberianSumDef = tauberianSumDefThm{family.Define(registry.DefEntry{
	Name:  "TauberianSumDef",
	Key:   "prop_bece36904ddffb37",
	Deps:  []registry.EntryLike{},
	Const: "tauberian_sum",
	Type:  "(num → real) → real → real",
	Equations: []string{
		"∀a:(num → real). ∀x:real. " +
			"    tauberian_sum(a, x) = " +
			"    real_sum({p:num | nat_prime(p) ∧ real_of_num(p) ≤ x}, λp:num. a(p) * log(&p))",
	},
})}

var PrimeBandDensityDef = primeBandDensityDefThm{family.Define(registry.DefEntry{
	Name:  "PrimeBandDensityDef",
	Key:   "prop_79d1a896a83196ef",
	Deps:  []registry.EntryLike{},
	Const: "prime_band_density",
	Type:  "(num → real) → real → bool",
	Equations: []string{
		"∀w:(num → real). ∀r:real. " +
			"    prime_band_density(w, r) ⇔ " +
			"    ∀δ:real. " +
			"        &0 < δ ⇒ " +
			"        ∃M:real. " +
			"            &0 < M ∧ " +
			"            (∀A B:real. " +
			"                M ≤ A ∧ A < B ⇒ " +
			"                |(Σ_{p∈{p:num | nat_prime(p) ∧ A < &p ∧ &p ≤ B}} w(p) * log(&p) / &p) - " +
			"                    r * log(B / A)| ≤ " +
			"                δ * (&2 + log(B / A)))",
	},
	Reading: "The prime weight w has the density r on bands: for every δ > 0, past " +
		"some point the sum over the primes p of a band (A, B] of w(p) times log(p)/p " +
		"differs from r times log(B/A) by at most δ·(2 + log(B/A)), uniformly in the length " +
		"of the band. It reads w at the primes alone and asks nothing of its sign or size.",
})}

var TauberianCenterDef = tauberianCenterDefThm{family.Define(registry.DefEntry{
	Name: "TauberianCenterDef",
	Key:  "prop_eeb7e63795c9149c",
	Deps: []registry.EntryLike{
		TauberianSumDef,
	},
	Const: "tauberian_center",
	Type:  "(num → real) → real → num → real",
	Equations: []string{
		"∀a:(num → real). ∀r:real. ∀n:num. " +
			"    tauberian_center(a, r, n) = COND(n = 0, real_of_num(0), tauberian_sum(a, &n) / &n - r)",
	},
})}

var TauberianExtensionDef = tauberianExtensionDefThm{family.Define(registry.DefEntry{
	Name:  "TauberianExtensionDef",
	Key:   "prop_e3f5e1ecc81f5b8c",
	Deps:  []registry.EntryLike{},
	Const: "tauberian_extension",
	Type:  "(num → real) → real → bool",
	Equations: []string{
		"∀b:(num → real). ∀r:real. " +
			"    tauberian_extension(b, r) ⇔ " +
			"    ∃U:set(complex). ∃f:(complex → complex). " +
			"        U ∈ complex_topology ∧ " +
			"        {s:complex | &1 ≤ re(s)} ⊆ U ∧ " +
			"        holomorphic_on(U, f) ∧ " +
			"        (∀s:complex. " +
			"            &1 < re(s) ⇒ " +
			"            dirichlet_sums(λn:num. complex_of_real(b(n)), " +
			"                s, " +
			"                f(s) + complex_of_real(r) / (s - &1)))",
	},
})}
