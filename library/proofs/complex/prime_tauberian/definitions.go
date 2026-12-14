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
