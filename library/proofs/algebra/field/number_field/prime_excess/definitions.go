package prime_excess

import (
	"github.com/euc-ai/xugo/library/registry"
)

var FrobGaussianDef = frobGaussianDefThm{family.Define(registry.DefEntry{
	Name:  "FrobGaussianDef",
	Key:   "prop_df2832abf21b777d",
	Deps:  []registry.EntryLike{},
	Const: "frob_gaussian",
	Type:  "real → real → real",
	Equations: []string{
		"∀v:real. ∀x:real. frob_gaussian(v, x) = exp(-(x ^ 2) / (&2 * v)) / real_sqrt(&2 * π * v)",
	},
})}

var FrobKernelDef = frobKernelDefThm{family.Define(registry.DefEntry{
	Name:  "FrobKernelDef",
	Key:   "prop_d8516ce5ee7aa423",
	Deps:  []registry.EntryLike{},
	Const: "frob_kernel",
	Type:  "real → real → complex → complex",
	Equations: []string{
		"∀v:real. ∀t:real. ∀z:complex. " +
			"    frob_kernel(v, t, z) = " +
			"    exp((z - &1) * complex_of_real(t) + complex_of_real(v / &2) * (z - &1) * (z - &1))",
	},
})}

var FrobSmoothedDef = frobSmoothedDefThm{family.Define(registry.DefEntry{
	Name: "FrobSmoothedDef",
	Key:  "prop_59fe74a6fc246508",
	Deps: []registry.EntryLike{
		FrobGaussianDef,
	},
	Const: "frob_smoothed",
	Type:  "field_ops(complex) → permutation(complex) → real → real → complex",
	Equations: []string{
		"∀K:field_ops(complex). ∀g:permutation(complex). ∀v:real. ∀t:real. " +
			"    frob_smoothed(K, g, v, t) = " +
			"    unordered_complex_sum({p:num | nat_prime(p)}, " +
			"        λp:num. complex_of_real(frob_mass(K, g, p) * frob_gaussian(v, t - log(&p))))",
	},
})}

var FrobIntegrandDef = frobIntegrandDefThm{family.Define(registry.DefEntry{
	Name: "FrobIntegrandDef",
	Key:  "prop_362c45bb8b7ef79b",
	Deps: []registry.EntryLike{
		FrobKernelDef,
	},
	Const: "frob_integrand",
	Type:  "field_ops(complex) → permutation(complex) → real → real → real → complex",
	Equations: []string{
		"∀K:field_ops(complex). ∀g:permutation(complex). ∀v:real. ∀t:real. ∀y:real. " +
			"    frob_integrand(K, g, v, t, y) = " +
			"    frob_series(K, g, complex(&2, y)) * " +
			"    frob_kernel(v, t, complex(&2, y)) / " +
			"    complex_of_real(&2 * π)",
	},
})}

var FrobPoleDef = frobPoleDefThm{family.Define(registry.DefEntry{
	Name:  "FrobPoleDef",
	Key:   "prop_b2fb0b15af620088",
	Deps:  []registry.EntryLike{},
	Const: "frob_pole",
	Type:  "field_ops(complex) → complex → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀z:complex. " +
			"    frob_pole(K, z) ⇔ " +
			"    real_of_num(1) / &2 < re(z) ∧ " +
			"    re(z) < &1 ∧ " +
			"    (∃g:permutation(complex). g ∈ nf_group(K).carrier ∧ frob_residue(K, g, z) ≠ &0)",
	},
})}

var FrobRectangleDef = frobRectangleDefThm{family.Define(registry.DefEntry{
	Name: "FrobRectangleDef",
	Key:  "prop_a922eafb846b9bdd",
	Deps: []registry.EntryLike{
		FrobPoleDef,
	},
	Const: "frob_rectangle",
	Type:  "field_ops(complex) → real → real → complex → set(complex) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀d:real. ∀c:real. ∀z:complex. ∀S:set(complex). " +
			"    frob_rectangle(K, d, c, z, S) ⇔ " +
			"    finite(S) ∧ " +
			"    z ∈ S ∧ " +
			"    (∃a H:real. " +
			"        real_of_num(1) / &2 + d / &2 < a ∧ " +
			"        a < &1 / &2 + d ∧ " +
			"        |im(z)| < H ∧ " +
			"        &32 ≤ c * H ^ 2 ∧ " +
			"        S = {w:complex | frob_pole(K, w) ∧ a ≤ re(w) ∧ |im(w)| ≤ H} ∧ " +
			"        (∀w:complex. w ∈ S ⇒ a < re(w) ∧ |im(w)| < H))",
	},
})}

var FrobWindowDef = frobWindowDefThm{family.Define(registry.DefEntry{
	Name: "FrobWindowDef",
	Key:  "prop_63d8b1a918636ed6",
	Deps: []registry.EntryLike{
		FrobGaussianDef,
	},
	Const: "frob_window",
	Type:  "real → real → real → real",
	Equations: []string{
		"∀b:real. ∀v:real. ∀x:real. " +
			"    frob_window(b, v, x) = real_integral(λu:real. frob_gaussian(v, u - x), &0, b)",
	},
})}

var FrobWindowSumDef = frobWindowSumDefThm{family.Define(registry.DefEntry{
	Name:  "FrobWindowSumDef",
	Key:   "prop_207852fe53b87696",
	Deps:  []registry.EntryLike{},
	Const: "frob_window_sum",
	Type:  "field_ops(complex) → permutation(complex) → real → real → real → (real → real) → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀g:permutation(complex). ∀T:real. ∀u:real. ∀R:real. ∀f:(real → real). " +
			"    frob_window_sum(K, g, T, u, R, f) = " +
			"    real_sum({p:num | nat_prime(p) ∧ |log(&p) + u - T| ≤ R}, " +
			"        λp:num. frob_mass(K, g, p) * f(log(&p) + u - T))",
	},
})}

var FrobPeriodicDef = frobPeriodicDefThm{family.Define(registry.DefEntry{
	Name:  "FrobPeriodicDef",
	Key:   "prop_d0f948ec650bd595",
	Deps:  []registry.EntryLike{},
	Const: "frob_periodic",
	Type:  "real → (real → real) → bool",
	Equations: []string{
		"∀b:real. ∀f:(real → real). " +
			"    frob_periodic(b, f) ⇔ " +
			"    (∀x:real. &0 ≤ f(x)) ∧ " +
			"    (∀x y:real. |f(x) - f(y)| ≤ |x - y|) ∧ " +
			"    (∀x:real. " +
			"        (λn:num. real_sum({i:int | |i| ≤ int_of_num(n)}, λi:int. f(x + real_of_int(i) * b))) ⟶ " +
			"        real_of_num(1))",
	},
})}

var FrobDilationsDef = frobDilationsDefThm{family.Define(registry.DefEntry{
	Name:  "FrobDilationsDef",
	Key:   "prop_76dc6da725f2200f",
	Deps:  []registry.EntryLike{},
	Const: "frob_dilations",
	Type:  "real → num → num → set(prod(real, real)) → bool",
	Equations: []string{
		"∀c:real. ∀b:num. ∀m:num. ∀W:set(prod(real, real)). " +
			"    frob_dilations(c, b, m, W) ⇔ " +
			"    prime_band(W) ∧ " +
			"    (∀t:real. t ∈ band_points(W) ⇒ &1 ≤ t ∧ t ≤ &b) ∧ " +
			"    c * log(&m) ≤ &card(W) ∧ " +
			"    &card(W) ≤ log(&m) / c ∧ " +
			"    (∀i:prod(real, real). i ∈ W ⇒ c ≤ log(snd(i)) - log(fst(i)))",
	},
})}

var FrobSignalDef = frobSignalDefThm{family.Define(registry.DefEntry{
	Name: "FrobSignalDef",
	Key:  "prop_d2a9e5df15ab2ca4",
	Deps: []registry.EntryLike{
		FrobDilationsDef,
		FrobPeriodicDef,
		FrobWindowSumDef,
	},
	Const: "frob_signal",
	Type: "field_ops(complex) → " +
		"permutation(complex) → " +
		"num → " +
		"real → " +
		"num → " +
		"num → " +
		"set(prod(real, real)) → " +
		"(real → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀g:permutation(complex). " +
			"∀q:num. " +
			"∀c:real. " +
			"∀b:num. " +
			"∀m:num. " +
			"∀W:set(prod(real, real)). " +
			"∀f:(real → real). " +
			"    frob_signal(K, g, q, c, b, m, W, f) ⇔ " +
			"    frob_dilations(c, b, m, W) ∧ " +
			"    frob_periodic(log(&q), f) ∧ " +
			"    (∀t:real. " +
			"        t ∈ band_points(W) ⇒ " +
			"        digit_cost(K, q) + &2 * &b / &m ≤ " +
			"        frob_window_sum(K, " +
			"            nf_group(K).inv(g), " +
			"            log(real_of_num(m) ^ 2 * &b ^ 100), " +
			"            log(t), " +
			"            log(&b) / &2, " +
			"            f))",
	},
})}
