package formal_composition

import (
	"github.com/euc-ai/xugo/library/registry"
)

var FormalLagrangeTermDef = formalLagrangeTermDefThm{family.Define(registry.DefEntry{
	Name:  "FormalLagrangeTermDef",
	Key:   "prop_befda7db40683c52",
	Deps:  []registry.EntryLike{},
	Const: "formal_lagrange_term",
	Type:  "(num → real) → (num → real) → num → real",
	Equations: []string{
		"∀f:(num → real). ∀g:(num → real). ∀n:num. " +
			"    formal_lagrange_term(f, g, n) = " +
			"    real_sum({j:num | j ≤ n}, " +
			"        λj:num. " +
			"            f(j) * " +
			"            real_sum({a:num → num | " +
			"                    (∀k:num. (k < j ⇒ 0 < a(k)) ∧ (j ≤ k ⇒ a(k) = 0)) ∧ " +
			"                    nat_sum({k:num | k < j}, a) = n}, " +
			"                λa:(num → num). real_product({k:num | k < j}, λk:num. g(a(k)))))",
	},
})}

var SeriesExpTailDef = seriesExpTailDefThm{family.Define(registry.DefEntry{
	Name:  "SeriesExpTailDef",
	Key:   "prop_f701811ade79546f",
	Deps:  []registry.EntryLike{},
	Const: "series_exp_tail",
	Type:  "num → real",
	Equations: []string{
		"∀n:num. series_exp_tail(n) = COND(n = 0, real_of_num(0), real_of_num(1) / &factorial(n))",
	},
})}

var SeriesLogTailDef = seriesLogTailDefThm{family.Define(registry.DefEntry{
	Name:  "SeriesLogTailDef",
	Key:   "prop_9a530432da8c01b5",
	Deps:  []registry.EntryLike{},
	Const: "series_log_tail",
	Type:  "num → real",
	Equations: []string{
		"∀n:num. series_log_tail(n) = COND(n = 0, real_of_num(0), (-real_of_num(1)) ^ suc(n) / &n)",
	},
})}

var RationalSeriesLiftDef = rationalSeriesLiftDefThm{family.Define(registry.DefEntry{
	Name: "RationalSeriesLiftDef",
	Key:  "prop_92155b2ca7a6f3cf",
	Reading: "Lifts any real sequence a, rational or not, to a series in the one variable 0: its " +
		"coefficient at the monomial m is a(m(0)) when m is a monomial in the variable 0, and 0 otherwise.",
	Deps:  []registry.EntryLike{},
	Const: "rational_series_lift",
	Type:  "(num → real) → (num → num) → real",
	Equations: []string{
		"∀a:(num → real). ∀m:(num → num). " +
			"    rational_series_lift(a, m) = COND(m ∈ monomials({0}), a(m(0)), &0)",
	},
})}

var FormalSeriesRingDef = formalSeriesRingDefThm{family.Define(registry.DefEntry{
	Name:  "FormalSeriesRingDef",
	Key:   "prop_1842aa6cc89609b0",
	Deps:  []registry.EntryLike{},
	Const: "formal_series_ring",
	Type:  "ring_ops(A) → set(num) → ring_ops((num → num) → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀I:set(num). " +
			"    formal_series_ring(R, I) = " +
			"    mk_ring(fun_add(R.add), " +
			"        fun_zero(R.zero), " +
			"        fun_neg(R.neg), " +
			"        polynomial_algebra_mul(R), " +
			"        polynomial_algebra_one(R), " +
			"        fun_add(R.sub), " +
			"        {p:((num → num) → A) | " +
			"            (∀m:(num → num). p(m) ∈ R.carrier) ∧ " +
			"            (∀m:(num → num). m ∉ monomials(I) ⇒ p(m) = R.zero)})",
	},
})}

var FormalTruncationDef = formalTruncationDefThm{family.Define(registry.DefEntry{
	Name:  "FormalTruncationDef",
	Key:   "prop_f0b2cbd6e78a1bea",
	Deps:  []registry.EntryLike{},
	Const: "formal_truncation",
	Type:  "ring_ops(A) → set(num) → num → ((num → num) → A) → (num → num) → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀I:set(num). ∀d:num. ∀p:((num → num) → A). ∀m:(num → num). " +
			"    formal_truncation(R, I, d, p, m) = COND(m ∈ monomials(I) ∧ (Σ_{i∈I} m(i)) ≤ d, p(m), R.zero)",
	},
})}

var FormalComposeDef = formalComposeDefThm{family.Define(registry.DefEntry{
	Name: "FormalComposeDef",
	Key:  "prop_4e607f2f75bbc270",
	Deps: []registry.EntryLike{
		FormalSeriesRingDef,
		FormalTruncationDef,
	},
	Const: "formal_compose",
	Type: "ring_ops(A) → " +
		"set(num) → " +
		"set(num) → " +
		"((num → num) → A) → " +
		"(num → (num → num) → A) → " +
		"(num → num) → " +
		"A",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀I:set(num). " +
			"∀J:set(num). " +
			"∀p:((num → num) → A). " +
			"∀x:(num → (num → num) → A). " +
			"∀m:(num → num). " +
			"    formal_compose(R, I, J, p, x, m) = " +
			"    polynomial_algebra_eval(R, " +
			"        formal_series_ring(R, J), " +
			"        polynomial_algebra_const(R), " +
			"        x, " +
			"        formal_truncation(R, I, (Σ_{j∈J} m(j)), p), " +
			"        m)",
	},
})}
