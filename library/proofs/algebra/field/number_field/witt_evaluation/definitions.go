package witt_evaluation

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TiltWittRingDef = tiltWittRingDefThm{family.Define(registry.DefEntry{
	Name:  "TiltWittRingDef",
	Key:   "prop_373ae76317f6124f",
	Deps:  []registry.EntryLike{},
	Const: "tilt_witt_ring",
	Type:  "num → set(complex) → ring_ops(num → num → set(complex))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). tilt_witt_ring(p, O) = witt_ring(tilt_ring(p, O), p)",
	},
})}

var TiltWittLevelDef = tiltWittLevelDefThm{family.Define(registry.DefEntry{
	Name:  "TiltWittLevelDef",
	Key:   "prop_29b0fdb58d900308",
	Deps:  []registry.EntryLike{},
	Const: "tilt_witt_level",
	Type:  "num → set(complex) → num → ring_ops(num → num → set(complex))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀L:num. " +
			"    tilt_witt_level(p, O, L) = witt_truncated_ring(tilt_ring(p, O), p, L)",
	},
})}

var WittEvaluationDef = wittEvaluationDefThm{family.Define(registry.DefEntry{
	Name:  "WittEvaluationDef",
	Key:   "prop_cb95b0ab1792801b",
	Deps:  []registry.EntryLike{},
	Const: "witt_evaluation",
	Type:  "num → set(complex) → num → num → (num → num → set(complex)) → set(complex)",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀s L:num. ∀a:(num → num → set(complex)). " +
			"    witt_evaluation(p, O, s, L, a) = " +
			"    place_residue(p, " +
			"        O, " +
			"        L, " +
			"        witt_ghost(restrict_ring(complex_ring, O), " +
			"            p, " +
			"            L - 1, " +
			"            λi:num. εu:complex. " +
			"                u ∈ O ∧ " +
			"                place_residue(p, O, 1, u) = " +
			"                monoid_pow(place_quotient(p, O, 1).mul, " +
			"                    place_quotient(p, O, 1).one, " +
			"                    a(i, L - 1), " +
			"                    p ^ s)))",
	},
})}

var PlaceCompletionDef = placeCompletionDefThm{family.Define(registry.DefEntry{
	Name:  "PlaceCompletionDef",
	Key:   "prop_55fd47d0f17cd55",
	Deps:  []registry.EntryLike{},
	Const: "place_completion",
	Type:  "num → set(complex) → ring_ops(num → set(complex))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). " +
			"    place_completion(p, O) = " +
			"    mk_ring(λc:(num → set(complex)). λd:(num → set(complex)). λL:num. " +
			"            place_quotient(p, O, L).add(c(L), d(L)), " +
			"        λL:num. place_quotient(p, O, L).zero, " +
			"        λc:(num → set(complex)). λL:num. place_quotient(p, O, L).neg(c(L)), " +
			"        λc:(num → set(complex)). λd:(num → set(complex)). λL:num. " +
			"            place_quotient(p, O, L).mul(c(L), d(L)), " +
			"        λL:num. place_quotient(p, O, L).one, " +
			"        λc:(num → set(complex)). λd:(num → set(complex)). λL:num. " +
			"            place_quotient(p, O, L).sub(c(L), d(L)), " +
			"        {c:num → set(complex) | " +
			"            (∀L:num. c(L) ∈ place_quotient(p, O, L).carrier) ∧ (∀L:num. c(L + 1) ⊆ c(L))})",
	},
})}

var WittThetaDef = wittThetaDefThm{family.Define(registry.DefEntry{
	Name: "WittThetaDef",
	Key:  "prop_eade066162cf0cf3",
	Deps: []registry.EntryLike{
		WittEvaluationDef,
	},
	Const: "witt_theta",
	Type:  "num → set(complex) → num → (num → num → set(complex)) → (num → set(complex))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀s:num. ∀a:(num → num → set(complex)). " +
			"    witt_theta(p, O, s, a) = (λL:num. witt_evaluation(p, O, s, L, a))",
	},
})}

var CompletionValueDef = completionValueDefThm{family.Define(registry.DefEntry{
	Name:  "CompletionValueDef",
	Key:   "prop_9655ceff1af2fec2",
	Deps:  []registry.EntryLike{},
	Const: "completion_value",
	Type:  "num → set(complex) → (num → set(complex)) → real",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀c:(num → set(complex)). " +
			"    completion_value(p, O, c) = " +
			"    εr:real. ∃L:num. ∃u:complex. " +
			"        u ∈ O ∧ " +
			"        c(L) = place_residue(p, O, L, u) ∧ " +
			"        c(L) ≠ place_quotient(p, O, L).zero ∧ " +
			"        r = place_value(p, O, u)",
	},
})}

var TiltPrimeRootDef = tiltPrimeRootDefThm{family.Define(registry.DefEntry{
	Name:  "TiltPrimeRootDef",
	Key:   "prop_21e5eabb792fbd71",
	Deps:  []registry.EntryLike{},
	Const: "tilt_prime_root",
	Type:  "num → set(complex) → (num → set(complex))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). " +
			"    tilt_prime_root(p, O) = " +
			"    εϖ:(num → set(complex)). ∃r:(num → complex). " +
			"        r(0) = complex_of_real(&p) ∧ " +
			"        (∀k:num. r(k) ∈ O ∧ monoid_pow(complex_mul, &1, r(k + 1), p) = r(k)) ∧ " +
			"        ϖ = (λn:num. place_residue(p, O, 1, r(n)))",
	},
})}

var WittXiDef = wittXiDefThm{family.Define(registry.DefEntry{
	Name: "WittXiDef",
	Key:  "prop_73c6e03d7b4a9efb",
	Deps: []registry.EntryLike{
		TiltWittRingDef,
		TiltPrimeRootDef,
	},
	Const: "witt_xi",
	Type:  "num → set(complex) → num → (num → num → set(complex))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀s:num. " +
			"    witt_xi(p, O, s) = " +
			"    tilt_witt_ring(p, O).sub( " +
			"        witt_teichmuller(tilt_ring(p, O), λn:num. tilt_prime_root(p, O, n + s)), " +
			"        integer_map(tilt_witt_ring(p, O), int_of_num(p)))",
	},
})}

var SlotValueDef = slotValueDefThm{family.Define(registry.DefEntry{
	Name: "SlotValueDef",
	Key:  "prop_6decd8f19a5698f2",
	Deps: []registry.EntryLike{
		WittThetaDef,
		CompletionValueDef,
	},
	Const: "slot_value",
	Type:  "num → set(complex) → num → (num → num → set(complex)) → real",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀s:num. ∀a:(num → num → set(complex)). " +
			"    slot_value(p, O, s, a) = completion_value(p, O, witt_theta(p, O, s, a)) / &p ^ s",
	},
})}

var WittCoefficientDef = wittCoefficientDefThm{family.Define(registry.DefEntry{
	Name: "WittCoefficientDef",
	Key:  "prop_87f588e01f7b0570",
	Deps: []registry.EntryLike{
		TiltWittRingDef,
		WittEvaluationDef,
	},
	Const: "witt_coefficient",
	Type: "num → " +
		"set(complex) → " +
		"field_ops(complex) → " +
		"permutation(complex) → " +
		"complex → " +
		"(num → num → set(complex))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀E:field_ops(complex). ∀g:permutation(complex). " +
			"    witt_coefficient(p, O, E, g) = " +
			"    εf:(complex → num → num → set(complex)). " +
			"        ring_homomorphism(nf_integers(E), tilt_witt_ring(p, O), f) ∧ " +
			"        (∀t:complex. ∀L:num. " +
			"            t ∈ nf_integers(E).carrier ⇒ " +
			"            witt_evaluation(p, O, 0, L, f(t)) = place_residue(p, O, L, permutation_map(g, t)))",
	},
})}

var ModuleFinitelyPresentedDef = moduleFinitelyPresentedDefThm{family.Define(registry.DefEntry{
	Name:  "ModuleFinitelyPresentedDef",
	Key:   "prop_b3df5a70ce3bb789",
	Deps:  []registry.EntryLike{},
	Const: "module_finitely_presented",
	Type:  "ring_ops(A) → module_ops(A, B) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀M:module_ops(A, B). " +
			"    module_finitely_presented(R, M) ⇔ " +
			"    module_on(R, M) ∧ " +
			"    (∃n k:num. ∃e:(num → B). ∃r:(num → num → A). " +
			"        (∀i:num. i < n ⇒ e(i) ∈ M.carrier) ∧ " +
			"        (∀j i:num. r(j, i) ∈ R.carrier) ∧ " +
			"        (∀x:B. " +
			"            x ∈ M.carrier ⇒ " +
			"            ∃a:(num → A). " +
			"                (∀i:num. a(i) ∈ R.carrier) ∧ " +
			"                x = module_sum(M.add, M.zero, {i:num | i < n}, λi:num. a(i) • e(i))) ∧ " +
			"        (∀a:(num → A). " +
			"            (∀i:num. a(i) ∈ R.carrier) ⇒ " +
			"            (module_sum(M.add, M.zero, {i:num | i < n}, λi:num. a(i) • e(i)) = M.zero ⇔ " +
			"                ∃c:(num → A). " +
			"                    (∀j:num. c(j) ∈ R.carrier) ∧ " +
			"                    (∀i:num. " +
			"                        i < n ⇒ " +
			"                        a(i) = " +
			"                        module_sum(R.add, R.zero, {j:num | j < k}, λj:num. c(j) * r(j, i))))))",
	},
})}

var TiltChainDef = tiltChainDefThm{family.Define(registry.DefEntry{
	Name: "TiltChainDef",
	Key:  "prop_c60f9fb3497abbe3",
	Deps: []registry.EntryLike{
		TiltWittRingDef,
	},
	Const: "tilt_chain",
	Type: "num → " +
		"set(complex) → " +
		"module_ops(num → num → set(complex), B) → " +
		"num → " +
		"(num → B) → " +
		"(num → num → set(complex)) → " +
		"bool",
	Equations: []string{
		"∀p:num. " +
			"∀O:set(complex). " +
			"∀M:module_ops(num → num → set(complex), B). " +
			"∀n:num. " +
			"∀m:(num → B). " +
			"∀w:(num → num → set(complex)). " +
			"    tilt_chain(p, O, M, n, m, w) ⇔ " +
			"    (∀i:num. " +
			"        i < n ⇒ " +
			"        m(i) ∈ M.carrier ∧ w(i) ∈ tilt_ring(p, O).carrier ∧ w(i) ≠ tilt_ring(p, O).zero) ∧ " +
			"    module_span(tilt_witt_ring(p, O), M, {m(i) | i:num | i < n}) = M.carrier ∧ " +
			"    (∀i:num. ∀a:(num → num → set(complex)). " +
			"        i < n ∧ a ∈ tilt_witt_ring(p, O).carrier ⇒ " +
			"        (M.smul(a, m(i)) ∈ module_span(tilt_witt_ring(p, O), M, {m(j) | j:num | j < i}) ⇔ " +
			"            ∃c:(num → set(complex)). " +
			"                c ∈ tilt_ring(p, O).carrier ∧ a(0) = tilt_ring(p, O).mul(w(i), c)))",
	},
})}

var TiltFiniteLengthDef = tiltFiniteLengthDefThm{family.Define(registry.DefEntry{
	Name: "TiltFiniteLengthDef",
	Key:  "prop_24f218da6383273c",
	Deps: []registry.EntryLike{
		TiltWittRingDef,
		TiltChainDef,
	},
	Const: "tilt_finite_length",
	Type:  "num → set(complex) → module_ops(num → num → set(complex), B) → bool",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀M:module_ops(num → num → set(complex), B). " +
			"    tilt_finite_length(p, O, M) ⇔ " +
			"    module_on(tilt_witt_ring(p, O), M) ∧ " +
			"    (∃n:num. ∃m:(num → B). ∃w:(num → num → set(complex)). tilt_chain(p, O, M, n, m, w))",
	},
})}

var TiltLengthDef = tiltLengthDefThm{family.Define(registry.DefEntry{
	Name: "TiltLengthDef",
	Key:  "prop_c1533b1325dca2b7",
	Deps: []registry.EntryLike{
		TiltChainDef,
	},
	Const: "tilt_length",
	Type:  "num → set(complex) → module_ops(num → num → set(complex), B) → real",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀M:module_ops(num → num → set(complex), B). " +
			"    tilt_length(p, O, M) = " +
			"    εl:real. ∃n:num. ∃m:(num → B). ∃w:(num → num → set(complex)). " +
			"        tilt_chain(p, O, M, n, m, w) ∧ l = sum({i:num | i < n}, λi:num. tilt_value(p, O, w(i)))",
	},
})}

var TiltEnergyLengthDef = tiltEnergyLengthDefThm{family.Define(registry.DefEntry{
	Name: "TiltEnergyLengthDef",
	Key:  "prop_5337e8e91569a45d",
	Deps: []registry.EntryLike{
		TiltLengthDef,
	},
	Const: "tilt_energy_length",
	Type:  "num → set(complex) → module_ops(num → num → set(complex), B) → real → real",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀M:module_ops(num → num → set(complex), B). ∀x:real. " +
			"    tilt_energy_length(p, O, M, x) = " +
			"    sup({tilt_length(p, " +
			"                O, " +
			"                quotient_module(M, " +
			"                    {M.smul(witt_teichmuller(tilt_ring(p, O), z), v) | v:B | v ∈ M.carrier})) | " +
			"            z:(num → set(complex)) | " +
			"            z ∈ tilt_ring(p, O).carrier ∧ z ≠ tilt_ring(p, O).zero ∧ tilt_value(p, O, z) ≤ x})",
	},
})}
