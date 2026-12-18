package erh_comparison_defs

import (
	"github.com/euc-ai/xugo/library/registry"
)

var PrimeBandDef = primeBandDefThm{family.Define(registry.DefEntry{
	Name:  "PrimeBandDef",
	Key:   "prop_880a334ec17b22b7",
	Deps:  []registry.EntryLike{},
	Const: "prime_band",
	Type:  "set(prod(real, real)) → bool",
	Equations: []string{
		"∀B:set(prod(real, real)). " +
			"    prime_band(B) ⇔ " +
			"    finite(B) ∧ " +
			"    (∀i:prod(real, real). i ∈ B ⇒ &0 < fst(i) ∧ fst(i) < snd(i)) ∧ " +
			"    (∀i j:prod(real, real). i ∈ B ∧ j ∈ B ∧ i ≠ j ⇒ snd(i) ≤ fst(j) ∨ snd(j) ≤ fst(i))",
	},
})}

var BandPointsDef = bandPointsDefThm{family.Define(registry.DefEntry{
	Name:  "BandPointsDef",
	Key:   "prop_28cc80666479da01",
	Deps:  []registry.EntryLike{},
	Const: "band_points",
	Type:  "set(prod(real, real)) → set(real)",
	Equations: []string{
		"∀B:set(prod(real, real)). " +
			"    band_points(B) = {x:real | ∃i:prod(real, real). i ∈ B ∧ fst(i) ≤ x ∧ x ≤ snd(i)}",
	},
})}

var BandLengthDef = bandLengthDefThm{family.Define(registry.DefEntry{
	Name:  "BandLengthDef",
	Key:   "prop_c9991f8f1fc7c446",
	Deps:  []registry.EntryLike{},
	Const: "band_length",
	Type:  "set(prod(real, real)) → real",
	Equations: []string{
		"∀B:set(prod(real, real)). " +
			"    band_length(B) = real_sum(B, λi:prod(real, real). log(snd(i)) - log(fst(i)))",
	},
})}

var DigitRingDef = digitRingDefThm{family.Define(registry.DefEntry{
	Name:  "DigitRingDef",
	Key:   "prop_3d927c55e1da1e14",
	Deps:  []registry.EntryLike{},
	Const: "digit_ring",
	Type:  "num → ring_ops(num)",
	Equations: []string{
		"∀q:num. " +
			"    digit_ring(q) = " +
			"    mk_ring(λx:num. λy:num. rem(x + y, q), " +
			"        0, " +
			"        λx:num. rem(q - x, q), " +
			"        λx:num. λy:num. rem(x * y, q), " +
			"        rem(1, q), " +
			"        λx:num. λy:num. rem(x + (q - y), q), " +
			"        {x:num | x < q})",
	},
})}

var BandMassDef = bandMassDefThm{family.Define(registry.DefEntry{
	Name: "BandMassDef",
	Key:  "prop_13c202a24f04e8a3",
	Deps: []registry.EntryLike{
		BandPointsDef,
	},
	Const: "band_mass",
	Type:  "field_ops(complex) → permutation(complex) → set(prod(real, real)) → real → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀g:permutation(complex). ∀B:set(prod(real, real)). ∀t:real. " +
			"    band_mass(K, g, B, t) = " +
			"    real_sum({p:num | nat_prime(p) ∧ t * &p ∈ band_points(B)}, " +
			"        λp:num. nf_frob_weight(K, g, p) * (&p - &1) * log(&p) / &p ^ 2)",
	},
})}

var PrimeDensityDef = primeDensityDefThm{family.Define(registry.DefEntry{
	Name: "PrimeDensityDef",
	Key:  "prop_5a9141516252816a",
	Deps: []registry.EntryLike{
		BandLengthDef,
		BandMassDef,
		DigitRingDef,
		PrimeBandDef,
	},
	Const: "prime_density",
	Type:  "field_ops(complex) → bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"    prime_density(K) ⇔ " +
			"    (∀g:permutation(complex). ∀B:set(prod(real, real)). ∀a:real. " +
			"        g ∈ nf_group(K).carrier ∧ prime_band(B) ∧ a < band_length(B) / &nf_degree(K) ⇒ " +
			"        ∃δ:real. &0 < δ ∧ (∀t:real. &0 < t ∧ t < δ ⇒ a ≤ band_mass(K, g, B, t))) ∧ " +
			"    (∃M:num. ∀m:num. " +
			"        M ≤ m ⇒ " +
			"        ∃p:num. ∃P:set(complex). ∃u:(complex → num). " +
			"            nf_split(K, p) ∧ " +
			"            &m ^ 2 ≤ log(&p) ∧ " +
			"            log(&p) ≤ &2 * &m ^ 2 ∧ " +
			"            P ∈ nf_above(K, p) ∧ " +
			"            nf_e(K, P) = 1 ∧ " +
			"            nf_f(K, P) = 1 ∧ " +
			"            ring_homomorphism(nf_integers(K), digit_ring(p), u) ∧ " +
			"            {x:complex | x ∈ nf_integers(K).carrier ∧ u(x) = 0} = P)",
	},
})}

var MomentumBoundDef = momentumBoundDefThm{family.Define(registry.DefEntry{
	Name:  "MomentumBoundDef",
	Key:   "prop_443b3bf58786e9c3",
	Deps:  []registry.EntryLike{},
	Const: "momentum_bound",
	Type:  "real → real",
	Equations: []string{
		"∀x:real. momentum_bound(x) = x / (&1 + |x|)",
	},
})}

var MomentumNearDef = momentumNearDefThm{family.Define(registry.DefEntry{
	Name: "MomentumNearDef",
	Key:  "prop_cae35d53da3c8ae8",
	Deps: []registry.EntryLike{
		MomentumBoundDef,
	},
	Const: "momentum_near",
	Type:  "((num → real) → real) → set(num → real) → real → real → real → bool",
	Equations: []string{
		"∀P:((num → real) → real). ∀U:set(num → real). ∀d:real. ∀x:real. ∀y:real. " +
			"    momentum_near(P, U, d, x, y) ⇔ " +
			"    ∀u:(num → real). u ∈ U ⇒ |P(u) - momentum_bound(x * u(0) + y * u(1))| < d",
	},
})}

var MomentumDef = momentumDefThm{family.Define(registry.DefEntry{
	Name: "MomentumDef",
	Key:  "prop_b31497f0ac41e25e",
	Deps: []registry.EntryLike{
		MomentumNearDef,
	},
	Const: "momentum",
	Type:  "((num → real) → real) → bool",
	Equations: []string{
		"∀P:((num → real) → real). " +
			"    momentum(P) ⇔ " +
			"    ∀U:set(num → real). ∀d:real. finite(U) ∧ &0 < d ⇒ ∃x y:real. momentum_near(P, U, d, x, y)",
	},
})}

var MomentumSumDef = momentumSumDefThm{family.Define(registry.DefEntry{
	Name: "MomentumSumDef",
	Key:  "prop_23e3d59d29472aac",
	Deps: []registry.EntryLike{
		MomentumNearDef,
	},
	Const: "momentum_sum",
	Type:  "((num → real) → real) → ((num → real) → real) → ((num → real) → real) → bool",
	Equations: []string{
		"∀P:((num → real) → real). ∀Q:((num → real) → real). ∀R:((num → real) → real). " +
			"    momentum_sum(P, Q, R) ⇔ " +
			"    ∀U:set(num → real). ∀d:real. " +
			"        finite(U) ∧ &0 < d ⇒ " +
			"        ∃x y z w:real. " +
			"            momentum_near(P, U, d, x, y) ∧ " +
			"            momentum_near(Q, U, d, z, w) ∧ " +
			"            momentum_near(R, U, d, x + z, y + w)",
	},
})}
