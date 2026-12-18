package witt_vectors

import (
	"github.com/euc-ai/xugo/library/registry"
)

var WittGhostDef = wittGhostDefThm{family.Define(registry.DefEntry{
	Name:  "WittGhostDef",
	Key:   "prop_ae971ed2d2efa3e",
	Deps:  []registry.EntryLike{},
	Const: "witt_ghost",
	Type:  "ring_ops(A) → num → num → (num → A) → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀p n:num. ∀x:(num → A). " +
			"    witt_ghost(R, p, n, x) = " +
			"    module_sum(R.add, " +
			"        R.zero, " +
			"        {i:num | i ≤ n}, " +
			"        λi:num. integer_map(R, int_of_num(p ^ i)) * monoid_pow(R.mul, R.one, x(i), p ^ (n - i)))",
	},
})}

var WittPolynomialsDef = wittPolynomialsDefThm{family.Define(registry.DefEntry{
	Name:  "WittPolynomialsDef",
	Key:   "prop_cc8e6f4036153451",
	Deps:  []registry.EntryLike{},
	Const: "witt_polynomials",
	Type:  "ring_ops((prod(num, num) → num) → int)",
	Equations: []string{
		"witt_polynomials = polynomial_algebra_ring(int_ring, 𝕌⟨A:prod(num, num)⟩)",
	},
})}

var WittGenericDef = wittGenericDefThm{family.Define(registry.DefEntry{
	Name: "WittGenericDef",
	Key:  "prop_4710105b802f17e0",
	Deps: []registry.EntryLike{
		WittGhostDef,
		WittPolynomialsDef,
	},
	Const: "witt_generic",
	Type:  "num → num → num → (prod(num, num) → num) → int",
	Equations: []string{
		"∀p j n:num. " +
			"    witt_generic(p, j, n) = " +
			"    witt_ghost(witt_polynomials, p, n, λi:num. polynomial_algebra_var(int_ring, (j, i)))",
	},
})}

var WittLiftDef = wittLiftDefThm{family.Define(registry.DefEntry{
	Name: "WittLiftDef",
	Key:  "prop_9e93c6c2e53d898a",
	Deps: []registry.EntryLike{
		WittGhostDef,
		WittPolynomialsDef,
	},
	Const: "witt_lift",
	Type:  "num → (num → (prod(num, num) → num) → int) → (num → (prod(num, num) → num) → int)",
	Equations: []string{
		"∀p:num. ∀a:(num → (prod(num, num) → num) → int). " +
			"    witt_lift(p, a) = " +
			"    εs:(num → (prod(num, num) → num) → int). " +
			"        (∀n:num. s(n) ∈ witt_polynomials.carrier) ∧ " +
			"        (∀n:num. witt_ghost(witt_polynomials, p, n, s) = a(n))",
	},
})}

var WittOperationDef = wittOperationDefThm{family.Define(registry.DefEntry{
	Name: "WittOperationDef",
	Key:  "prop_a0a843ed7f9fbbf3",
	Deps: []registry.EntryLike{
		WittLiftDef,
	},
	Const: "witt_operation",
	Type: "ring_ops(A) → " +
		"num → " +
		"(num → (prod(num, num) → num) → int) → " +
		"(num → A) → " +
		"(num → A) → " +
		"(num → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀p:num. ∀a:(num → (prod(num, num) → num) → int). ∀x y:(num → A). ∀n:num. " +
			"    witt_operation(R, p, a, x, y, n) = " +
			"    polynomial_algebra_eval(int_ring, " +
			"        R, " +
			"        integer_map(R), " +
			"        λv:prod(num, num). COND(fst(v) = 0, x(snd(v)), y(snd(v))), " +
			"        witt_lift(p, a, n))",
	},
})}

var WittRingDef = wittRingDefThm{family.Define(registry.DefEntry{
	Name: "WittRingDef",
	Key:  "prop_a5b571dd60d8b7e8",
	Deps: []registry.EntryLike{
		WittPolynomialsDef,
		WittGenericDef,
		WittOperationDef,
	},
	Const: "witt_ring",
	Type:  "ring_ops(A) → num → ring_ops(num → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀p:num. " +
			"    witt_ring(R, p) = " +
			"    mk_ring(witt_operation(R, " +
			"            p, " +
			"            λn:num. witt_polynomials.add(witt_generic(p, 0, n), witt_generic(p, 1, n))), " +
			"        λn:num. R.zero, " +
			"        λx:(num → A). " +
			"            witt_operation(R, p, λn:num. witt_polynomials.neg(witt_generic(p, 0, n)), x, x), " +
			"        witt_operation(R, " +
			"            p, " +
			"            λn:num. witt_polynomials.mul(witt_generic(p, 0, n), witt_generic(p, 1, n))), " +
			"        λn:num. COND(n = 0, R.one, R.zero), " +
			"        witt_operation(R, " +
			"            p, " +
			"            λn:num. witt_polynomials.sub(witt_generic(p, 0, n), witt_generic(p, 1, n))), " +
			"        {x:num → A | ∀i:num. x(i) ∈ R.carrier})",
	},
})}

var WittTruncateDef = wittTruncateDefThm{family.Define(registry.DefEntry{
	Name:  "WittTruncateDef",
	Key:   "prop_1648be5a4c095f2",
	Deps:  []registry.EntryLike{},
	Const: "witt_truncate",
	Type:  "ring_ops(A) → num → (num → A) → (num → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀L:num. ∀x:(num → A). " +
			"    witt_truncate(R, L, x) = (λi:num. COND(i < L, x(i), R.zero))",
	},
})}

var WittTruncatedRingDef = wittTruncatedRingDefThm{family.Define(registry.DefEntry{
	Name: "WittTruncatedRingDef",
	Key:  "prop_4fdda123399f4957",
	Deps: []registry.EntryLike{
		WittRingDef,
		WittTruncateDef,
	},
	Const: "witt_truncated_ring",
	Type:  "ring_ops(A) → num → num → ring_ops(num → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀p L:num. " +
			"    witt_truncated_ring(R, p, L) = " +
			"    mk_ring(λx:(num → A). λy:(num → A). witt_truncate(R, L, witt_ring(R, p).add(x, y)), " +
			"        witt_ring(R, p).zero, " +
			"        λx:(num → A). witt_truncate(R, L, witt_ring(R, p).neg(x)), " +
			"        λx:(num → A). λy:(num → A). witt_truncate(R, L, witt_ring(R, p).mul(x, y)), " +
			"        witt_truncate(R, L, witt_ring(R, p).one), " +
			"        λx:(num → A). λy:(num → A). witt_truncate(R, L, witt_ring(R, p).sub(x, y)), " +
			"        {x:num → A | x ∈ witt_ring(R, p).carrier ∧ (∀i:num. L ≤ i ⇒ x(i) = R.zero)})",
	},
})}

var WittShiftDef = wittShiftDefThm{family.Define(registry.DefEntry{
	Name:  "WittShiftDef",
	Key:   "prop_bf949fb306eaf493",
	Deps:  []registry.EntryLike{},
	Const: "witt_shift",
	Type:  "ring_ops(A) → (num → A) → (num → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀x:(num → A). witt_shift(R, x) = (λn:num. COND(n = 0, R.zero, x(n - 1)))",
	},
})}

var WittFrobeniusDef = wittFrobeniusDefThm{family.Define(registry.DefEntry{
	Name: "WittFrobeniusDef",
	Key:  "prop_1ced597d45b82d56",
	Deps: []registry.EntryLike{
		WittGenericDef,
		WittOperationDef,
	},
	Const: "witt_frobenius",
	Type:  "ring_ops(A) → num → (num → A) → (num → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀p:num. ∀x:(num → A). " +
			"    witt_frobenius(R, p, x) = witt_operation(R, p, λn:num. witt_generic(p, 0, n + 1), x, x)",
	},
})}

var WittTeichmullerDef = wittTeichmullerDefThm{family.Define(registry.DefEntry{
	Name:  "WittTeichmullerDef",
	Key:   "prop_3e85c9d564b87cfd",
	Deps:  []registry.EntryLike{},
	Const: "witt_teichmuller",
	Type:  "ring_ops(A) → A → (num → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀a:A. witt_teichmuller(R, a) = (λn:num. COND(n = 0, a, R.zero))",
	},
})}

var RingPerfectDef = ringPerfectDefThm{family.Define(registry.DefEntry{
	Name:  "RingPerfectDef",
	Key:   "prop_f4a96c857c38f522",
	Deps:  []registry.EntryLike{},
	Const: "ring_perfect",
	Type:  "ring_ops(A) → num → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀p:num. " +
			"    ring_perfect(R, p) ⇔ " +
			"    comm_ring_on(R) ∧ " +
			"    ring_prime_characteristic(R, p) ∧ " +
			"    (∀a:A. a ∈ R.carrier ⇒ ∃b:A. b ∈ R.carrier ∧ monoid_pow(R.mul, R.one, b, p) = a) ∧ " +
			"    (∀a:A. a ∈ R.carrier ∧ monoid_pow(R.mul, R.one, a, p) = R.zero ⇒ a = R.zero)",
	},
})}
