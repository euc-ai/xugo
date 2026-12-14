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

var FundamentalBandDef = fundamentalBandDefThm{family.Define(registry.DefEntry{
	Name: "FundamentalBandDef",
	Key:  "prop_3412c7f2e205a855",
	Deps: []registry.EntryLike{
		BandLengthDef,
		BandPointsDef,
		PrimeBandDef,
	},
	Const: "fundamental_band",
	Type:  "num → set(prod(real, real)) → bool",
	Equations: []string{
		"∀q:num. ∀B:set(prod(real, real)). " +
			"    fundamental_band(q, B) ⇔ " +
			"    prime_band(B) ∧ " +
			"    band_length(B) = log(&q) ∧ " +
			"    (∀x:real. &0 < x ⇒ ∃j:int. x * real_zpow(&q, j) ∈ band_points(B))",
	},
})}

var RegularScaleDef = regularScaleDefThm{family.Define(registry.DefEntry{
	Name: "RegularScaleDef",
	Key:  "prop_13310dc1db490dca",
	Deps: []registry.EntryLike{
		BandLengthDef,
		BandPointsDef,
		FundamentalBandDef,
		PrimeBandDef,
	},
	Const: "regular_scale",
	Type: "num → " +
		"num → " +
		"real → " +
		"num → " +
		"num → " +
		"set(prod(real, real)) → " +
		"set(prod(real, real)) → " +
		"set(prod(real, real)) → " +
		"bool",
	Equations: []string{
		"∀q:num. " +
			"∀j:num. " +
			"∀c:real. " +
			"∀b:num. " +
			"∀m:num. " +
			"∀L:set(prod(real, real)). " +
			"∀I:set(prod(real, real)). " +
			"∀W:set(prod(real, real)). " +
			"    regular_scale(q, j, c, b, m, L, I, W) ⇔ " +
			"    100000 ≤ j ∧ " +
			"    &0 < c ∧ " +
			"    2 ≤ b ∧ " +
			"    m = b ^ j ∧ " +
			"    (∃u:num. m = q ^ u) ∧ " +
			"    fundamental_band(q, L) ∧ " +
			"    prime_band(I) ∧ " +
			"    prime_band(W) ∧ " +
			"    card(L) ≤ m ^ 100 ∧ " +
			"    (∀x:real. x ∈ band_points(L) ∪ band_points(W) ⇒ &1 / &b ≤ x ∧ x ≤ &b) ∧ " +
			"    band_points(I) ⊆ band_points(L) ∧ " +
			"    (∀x y:real. " +
			"        x ∈ band_points(I) ∧ |y - x| ≤ &1 / &m ^ 100 ⇒ " +
			"        ∃d:real. &0 < d ∧ (∀z:real. |z - y| < d ⇒ z ∈ band_points(L))) ∧ " +
			"    log(&q) - &1 / &m ^ 3 ≤ band_length(I) ∧ " +
			"    c * log(&m) ≤ &card(W) ∧ " +
			"    &card(W) ≤ log(&m) / c ∧ " +
			"    (∀i:prod(real, real). i ∈ W ⇒ c ≤ log(snd(i)) - log(fst(i)))",
	},
})}

var EventuallyScaleDef = eventuallyScaleDefThm{family.Define(registry.DefEntry{
	Name: "EventuallyScaleDef",
	Key:  "prop_6b7e95d253b22b7e",
	Deps: []registry.EntryLike{
		RegularScaleDef,
	},
	Const: "eventually_scale",
	Type: "num → " +
		"num → " +
		"real → " +
		"(num → num → set(prod(real, real)) → set(prod(real, real)) → set(prod(real, real)) → bool) → " +
		"bool",
	Equations: []string{
		"∀q:num. " +
			"∀j:num. " +
			"∀c:real. " +
			"∀P:(num → num → set(prod(real, real)) → set(prod(real, real)) → set(prod(real, real)) → bool). " +
			"    eventually_scale(q, j, c, P) ⇔ " +
			"    ∃d:num. " +
			"    ∀b:num. " +
			"    ∀m:num. " +
			"    ∀L:set(prod(real, real)). " +
			"    ∀I:set(prod(real, real)). " +
			"    ∀W:set(prod(real, real)). " +
			"        regular_scale(q, j, c, b, m, L, I, W) ∧ d ≤ b ⇒ P(b, m, L, I, W)",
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

var DigitCostDef = digitCostDefThm{family.Define(registry.DefEntry{
	Name:  "DigitCostDef",
	Key:   "prop_bd88e3db5323c2f7",
	Deps:  []registry.EntryLike{},
	Const: "digit_cost",
	Type:  "field_ops(complex) → num → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀q:num. digit_cost(K, q) = log(&q) / &nf_degree(K)",
	},
})}

var IntegralWidthDef = integralWidthDefThm{family.Define(registry.DefEntry{
	Name:  "IntegralWidthDef",
	Key:   "prop_72bd8ec46c833e85",
	Deps:  []registry.EntryLike{},
	Const: "integral_width",
	Type:  "field_ops(complex) → complex → real → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀x:complex. ∀h:real. " +
			"    integral_width(K, x, h) ⇔ " +
			"    x ∈ nf_integers(K).carrier ∧ (∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ |u(x)| ≤ exp(h))",
	},
})}

var DigitDataDef = digitDataDefThm{family.Define(registry.DefEntry{
	Name: "DigitDataDef",
	Key:  "prop_1e0f7c4a298d5387",
	Deps: []registry.EntryLike{
		DigitCostDef,
		DigitRingDef,
		IntegralWidthDef,
	},
	Const: "digit_data",
	Type: "field_ops(complex) → " +
		"num → " +
		"set(complex) → " +
		"(num → complex) → " +
		"(num → complex → num) → " +
		"(num → num → complex) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"    digit_data(K, q, P, β, red, rep, w) ⇔ " +
			"    nf_host(K) ∧ " +
			"    nat_prime(q) ∧ " +
			"    P ∈ nf_above(K, q) ∧ " +
			"    nf_e(K, P) = 1 ∧ " +
			"    nf_f(K, P) = 1 ∧ " +
			"    β(0) = complex_of_real(&1) ∧ " +
			"    &0 < w ∧ " +
			"    (∀i:num. " +
			"        ideal_span(nf_integers(K), {β(i)}) = ideal_pow(nf_integers(K), P, i) ∧ " +
			"        ring_homomorphism(nf_integers(K), digit_ring(q ^ i), red(i)) ∧ " +
			"        {x:complex | x ∈ nf_integers(K).carrier ∧ red(i, x) = 0} = " +
			"        ideal_pow(nf_integers(K), P, i) ∧ " +
			"        integral_width(K, β(i), &i * digit_cost(K, q) + w) ∧ " +
			"        (∀u:(complex → complex). " +
			"            u ∈ nf_embeddings(K) ⇒ exp(&i * digit_cost(K, q) - w) ≤ |u(β(i))|) ∧ " +
			"        (∀x:num. " +
			"            x < q ^ i ⇒ " +
			"            red(i, rep(i, x)) = x ∧ integral_width(K, rep(i, x), &i * digit_cost(K, q) + w)))",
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

var PrimeExcessAtDef = primeExcessAtDefThm{family.Define(registry.DefEntry{
	Name: "PrimeExcessAtDef",
	Key:  "prop_e3920868cfc55b3d",
	Deps: []registry.EntryLike{
		BandMassDef,
		BandPointsDef,
		DigitCostDef,
	},
	Const: "prime_excess_at",
	Type: "field_ops(complex) → " +
		"num → " +
		"num → " +
		"num → " +
		"set(prod(real, real)) → " +
		"set(prod(real, real)) → " +
		"permutation(complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀b:num. " +
			"∀m:num. " +
			"∀I:set(prod(real, real)). " +
			"∀W:set(prod(real, real)). " +
			"∀g:permutation(complex). " +
			"    prime_excess_at(K, q, b, m, I, W, g) ⇔ " +
			"    g ∈ nf_group(K).carrier ∧ " +
			"    (∀t:real. " +
			"        t ∈ band_points(W) ⇒ " +
			"        digit_cost(K, q) + &b / &m ≤ " +
			"        band_mass(K, nf_group(K).inv(g), I, t / (&m ^ 2 * &b ^ 100)))",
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

var MomentumOriginDef = momentumOriginDefThm{family.Define(registry.DefEntry{
	Name:  "MomentumOriginDef",
	Key:   "prop_c1d4bcefe05e8b",
	Deps:  []registry.EntryLike{},
	Const: "momentum_origin",
	Type:  "((num → real) → real)",
	Equations: []string{
		"momentum_origin = λu:(num → real). real_of_num(0)",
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

var MomentumClosedDef = momentumClosedDefThm{family.Define(registry.DefEntry{
	Name: "MomentumClosedDef",
	Key:  "prop_cf74c3de5d982775",
	Deps: []registry.EntryLike{
		MomentumDef,
	},
	Const: "momentum_closed",
	Type:  "set((num → real) → real) → bool",
	Equations: []string{
		"∀S:set((num → real) → real). " +
			"    momentum_closed(S) ⇔ " +
			"    (∀P:((num → real) → real). P ∈ S ⇒ momentum(P)) ∧ " +
			"    (∀P:((num → real) → real). " +
			"        momentum(P) ∧ " +
			"        (∀U:set(num → real). ∀d:real. " +
			"            finite(U) ∧ &0 < d ⇒ " +
			"            ∃Q:((num → real) → real). Q ∈ S ∧ (∀u:(num → real). u ∈ U ⇒ |P(u) - Q(u)| < d)) ⇒ " +
			"        P ∈ S)",
	},
})}

var TagLinearDef = tagLinearDefThm{family.Define(registry.DefEntry{
	Name:  "TagLinearDef",
	Key:   "prop_14858abd6d9d63f1",
	Deps:  []registry.EntryLike{},
	Const: "tag_linear",
	Type: "field_ops(num → real) → " +
		"ring_ops(num → real) → " +
		"((num → real) → num → real) → " +
		"((num → real) → num → real) → " +
		"bool",
	Equations: []string{
		"∀k:field_ops(num → real). " +
			"∀A:ring_ops(num → real). " +
			"∀ι:((num → real) → num → real). " +
			"∀L:((num → real) → num → real). " +
			"    tag_linear(k, A, ι, L) ⇔ " +
			"    (∀x:(num → real). x ∈ A.carrier ⇒ L(x) ∈ A.carrier) ∧ " +
			"    (∀x y:(num → real). x ∈ A.carrier ∧ y ∈ A.carrier ⇒ L(A.add(x, y)) = A.add(L(x), L(y))) ∧ " +
			"    (∀a x:(num → real). a ∈ k.carrier ∧ x ∈ A.carrier ⇒ L(A.mul(ι(a), x)) = A.mul(ι(a), L(x)))",
	},
})}

var TagSplitDef = tagSplitDefThm{family.Define(registry.DefEntry{
	Name: "TagSplitDef",
	Key:  "prop_51c78cbffb13844e",
	Deps: []registry.EntryLike{
		MomentumBoundDef,
		TagLinearDef,
	},
	Const: "tag_split",
	Type: "field_ops(num → real) → " +
		"ring_ops(num → real) → " +
		"((num → real) → num → real) → " +
		"(num → (num → real) → set((num → real) → real)) → " +
		"(num → real) → " +
		"real → " +
		"((num → real) → num → real) → " +
		"((num → real) → num → real) → " +
		"bool",
	Equations: []string{
		"∀k:field_ops(num → real). " +
			"∀A:ring_ops(num → real). " +
			"∀ι:((num → real) → num → real). " +
			"∀S:(num → (num → real) → set((num → real) → real)). " +
			"∀u:(num → real). " +
			"∀b:real. " +
			"∀L:((num → real) → num → real). " +
			"∀R:((num → real) → num → real). " +
			"    tag_split(k, A, ι, S, u, b, L, R) ⇔ " +
			"    tag_linear(k, A, ι, L) ∧ " +
			"    tag_linear(k, A, ι, R) ∧ " +
			"    (∀x:(num → real). " +
			"        x ∈ A.carrier ⇒ " +
			"        A.add(L(x), R(x)) = x ∧ " +
			"        (∀i:num. ∀P:((num → real) → real). " +
			"            (P ∈ S(i, L(x)) ⇒ P ∈ S(i, x) ∧ P(u) ≤ momentum_bound(b)) ∧ " +
			"            (P ∈ S(i, R(x)) ⇒ P ∈ S(i, x) ∧ momentum_bound(b) ≤ P(u))))",
	},
})}

var TagFactorDef = tagFactorDefThm{family.Define(registry.DefEntry{
	Name: "TagFactorDef",
	Key:  "prop_b5ec5af34ae00a51",
	Deps: []registry.EntryLike{
		MomentumOriginDef,
		MomentumSumDef,
	},
	Const: "tag_factor",
	Type: "(num → (num → real) → set((num → real) → real)) → " +
		"(num → real) → " +
		"(num → real) → " +
		"num → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀S:(num → (num → real) → set((num → real) → real)). " +
			"∀x:(num → real). " +
			"∀y:(num → real). " +
			"∀i:num. " +
			"∀P:((num → real) → real). " +
			"    tag_factor(S, x, y, i, P) ⇔ " +
			"    ∃X Y:((num → real) → real). ∃a b:num. " +
			"        momentum_sum(X, Y, P) ∧ " +
			"        X ∈ S(a + 1, x) ∧ " +
			"        Y ∈ S(b + 1, y) ∧ " +
			"        a < i ∧ " +
			"        b < i ∧ " +
			"        (X ≠ momentum_origin ∨ Y ≠ momentum_origin ⇒ a + b < i)",
	},
})}

var VirtualSpectralAlgebraDef = virtualSpectralAlgebraDefThm{family.Define(registry.DefEntry{
	Name: "VirtualSpectralAlgebraDef",
	Key:  "prop_b498f9cf7dd64e7a",
	Deps: []registry.EntryLike{
		MomentumClosedDef,
		MomentumOriginDef,
		TagFactorDef,
		TagSplitDef,
	},
	Const: "virtual_spectral_algebra",
	Type: "num → " +
		"field_ops(num → real) → " +
		"ring_ops(num → real) → " +
		"((num → real) → num → real) → " +
		"(num → (num → real) → set((num → real) → real)) → " +
		"bool",
	Equations: []string{
		"∀m:num. " +
			"∀k:field_ops(num → real). " +
			"∀A:ring_ops(num → real). " +
			"∀ι:((num → real) → num → real). " +
			"∀S:(num → (num → real) → set((num → real) → real)). " +
			"    virtual_spectral_algebra(m, k, A, ι, S) ⇔ " +
			"    field_on(k) ∧ " +
			"    ring_homomorphism(field_ring(k), A, ι) ∧ " +
			"    S(m, A.one) ⊆ {momentum_origin} ∧ " +
			"    (∀x:(num → real). " +
			"        x ∈ A.carrier ⇒ " +
			"        S(0, x) = ∅ ∧ " +
			"        (S(m, x) = ∅ ⇔ x = A.zero) ∧ " +
			"        (∀i:num. " +
			"            momentum_closed(S(i, x)) ∧ " +
			"            S(i, x) ⊆ S(m, x) ∧ " +
			"            S(i, x) ⊆ S(i + 1, x) ∧ " +
			"            (∀a:(num → real). a ∈ k.carrier ⇒ S(i, A.mul(ι(a), x)) ⊆ S(i, x)) ∧ " +
			"            (∀y:(num → real). " +
			"                y ∈ A.carrier ⇒ " +
			"                S(i, A.add(x, y)) ⊆ S(i, x) ∪ S(i, y) ∧ " +
			"                (∀P:((num → real) → real). " +
			"                    P ∈ S(i, A.mul(x, y)) ⇒ tag_factor(S, x, y, i, P))))) ∧ " +
			"    (∀u:(num → real). ∀b:real. ∃L R:((num → real) → num → real). " +
			"        tag_split(k, A, ι, S, u, b, L, R))",
	},
})}

var TestMapDef = testMapDefThm{family.Define(registry.DefEntry{
	Name:  "TestMapDef",
	Key:   "prop_b1e044341293fcb7",
	Deps:  []registry.EntryLike{},
	Const: "test_map",
	Type: "set(num) → " +
		"field_ops(num → real) → " +
		"ring_ops(num → real) → " +
		"((num → real) → num → real) → " +
		"((num → num → real) → num → real) → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀k:field_ops(num → real). " +
			"∀A:ring_ops(num → real). " +
			"∀ι:((num → real) → num → real). " +
			"∀φ:((num → num → real) → num → real). " +
			"    test_map(E, k, A, ι, φ) ⇔ " +
			"    (∀x:(num → real). x ∈ k.carrier ⇒ φ(λe:num. x) = ι(x)) ∧ " +
			"    (∀x y:(num → num → real). " +
			"        (∀e:num. e ∈ E ⇒ x(e) ∈ k.carrier ∧ y(e) ∈ k.carrier) ⇒ " +
			"        φ(x) ∈ A.carrier ∧ " +
			"        ((∀e:num. e ∈ E ⇒ x(e) = y(e)) ⇒ φ(x) = φ(y)) ∧ " +
			"        φ(λe:num. k.add(x(e), y(e))) = A.add(φ(x), φ(y)) ∧ " +
			"        φ(λe:num. k.mul(x(e), y(e))) = A.mul(φ(x), φ(y)))",
	},
})}

var TagTestDef = tagTestDefThm{family.Define(registry.DefEntry{
	Name: "TagTestDef",
	Key:  "prop_938247356ef38d46",
	Deps: []registry.EntryLike{
		BandPointsDef,
		MomentumBoundDef,
		TestMapDef,
		VirtualSpectralAlgebraDef,
	},
	Const: "tag_test",
	Type: "field_ops(complex) → " +
		"num → " +
		"num → " +
		"set(prod(real, real)) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"(num → set(prod(real, real))) → " +
		"field_ops(num → real) → " +
		"ring_ops(num → real) → " +
		"((num → real) → num → real) → " +
		"(num → (num → real) → set((num → real) → real)) → " +
		"(complex → num → real) → " +
		"((num → num → real) → num → real) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀m:num. " +
			"∀I:set(prod(real, real)). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → num → complex). " +
			"∀v:(num → real). " +
			"∀B:(num → set(prod(real, real))). " +
			"∀k:field_ops(num → real). " +
			"∀A:ring_ops(num → real). " +
			"∀ι:((num → real) → num → real). " +
			"∀S:(num → (num → real) → set((num → real) → real)). " +
			"∀ρ:(complex → num → real). " +
			"∀φ:((num → num → real) → num → real). " +
			"∀l:real. " +
			"    tag_test(K, q, m, I, E, V, D, x, v, B, k, A, ι, S, ρ, φ, l) ⇔ " +
			"    virtual_spectral_algebra(m, k, A, ι, S) ∧ " +
			"    ring_homomorphism(nf_integers(K), field_ring(k), ρ) ∧ " +
			"    ρ(complex_of_real(&q)) ≠ k.zero ∧ " +
			"    test_map(E, k, A, ι, φ) ∧ " +
			"    l ∈ band_points(I) ∧ " +
			"    (∀u:(num → real). ∀z:(num → num → real). ∀P:((num → real) → real). " +
			"        (∀e:num. e ∈ E ⇒ z(e) ∈ k.carrier) ∧ " +
			"        label_holds(E, V, u, z) ∧ " +
			"        momentum_bound(&3 / &4) < P(u) ⇒ " +
			"        P ∉ S(m, φ(z))) ∧ " +
			"    (∀i:num. ∀P:((num → real) → real). ∀a:real. " +
			"        i ∈ D ∧ " +
			"        P(digit_axis(&1)) = momentum_bound(a) ∧ " +
			"        l * a ∈ band_points(B(i)) ∧ " +
			"        momentum_bound(&3 / &4) < P(digit_axis(v(i))) ⇒ " +
			"        P ∉ S(1, φ(λe:num. ρ(x(i, e)))))",
	},
})}

var LowChargeDef = lowChargeDefThm{family.Define(registry.DefEntry{
	Name:  "LowChargeDef",
	Key:   "prop_b091e23849cd14aa",
	Deps:  []registry.EntryLike{},
	Const: "low_charge",
	Type:  "num → set(num) → (num → real) → (num → set(num → real)) → real",
	Equations: []string{
		"∀q:num. ∀D:set(num). ∀v:(num → real). ∀U:(num → set(num → real)). " +
			"    low_charge(q, D, v, U) = " +
			"    log(&q) * real_sum(D, λi:num. plane_width(U(i) ∪ {digit_axis(v(i))}) - plane_width(U(i)))",
	},
})}

var LowOkDef = lowOkDefThm{family.Define(registry.DefEntry{
	Name: "LowOkDef",
	Key:  "prop_153ba285e2bfe9ff",
	Deps: []registry.EntryLike{
		BandPointsDef,
		FundamentalBandDef,
		IntegralWidthDef,
	},
	Const: "low_ok",
	Type: "field_ops(complex) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → set(num → real)) → " +
		"(num → set(prod(real, real))) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀b:num. " +
			"∀m:num. " +
			"∀C:num. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → num → complex). " +
			"∀h:(num → real). " +
			"∀t:(num → real). " +
			"∀v:(num → real). " +
			"∀U:(num → set(num → real)). " +
			"∀B:(num → set(prod(real, real))). " +
			"    low_ok(K, q, b, m, C, n, E, V, D, x, h, t, v, U, B) ⇔ " +
			"    finite(D) ∧ " +
			"    card(D) ≤ n * m ^ C ∧ " +
			"    (∀i:num. " +
			"        i ∈ D ⇒ " +
			"        &0 ≤ h(i) ∧ " +
			"        &0 < t(i) ∧ " +
			"        &0 < v(i) ∧ " +
			"        v(i) ≤ &m ^ C ∧ " +
			"        &1 / t(i) ≤ &m ^ C ∧ " +
			"        fundamental_band(q, B(i)) ∧ " +
			"        card(B(i)) ≤ m ^ C ∧ " +
			"        (∀a:real. a ∈ band_points(B(i)) ⇒ t(i) ≤ a) ∧ " +
			"        finite(U(i)) ∧ " +
			"        U(i) ≠ ∅ ∧ " +
			"        (∀u:(num → real). u ∈ U(i) ⇒ digit_plane(u) ∧ label_holds(E, V, u, x(i))) ∧ " +
			"        (∀e:num. e ∈ E ⇒ integral_width(K, x(i, e), h(i)))) ∧ " +
			"    real_sum(D, " +
			"        λi:num. " +
			"            (&1 + h(i)) / " +
			"            t(i) * " +
			"            ((plane_width(U(i) ∪ {digit_axis(&2 * v(i))}) - plane_width(U(i))) / v(i))) ≤ " +
			"    &n * &m ^ 2 * &b ^ 50",
	},
})}

var AdmissibleDef = admissibleDefThm{family.Define(registry.DefEntry{
	Name: "AdmissibleDef",
	Key:  "prop_464960ddaeb3bb15",
	Deps: []registry.EntryLike{
		DigitCostDef,
		IntegralWidthDef,
		LowOkDef,
		MomentumBoundDef,
		TagTestDef,
	},
	Const: "admissible",
	Type: "field_ops(complex) → " +
		"num → " +
		"num → " +
		"num → " +
		"set(prod(real, real)) → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → set(num → real)) → " +
		"(num → set(prod(real, real))) → " +
		"(num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀b:num. " +
			"∀m:num. " +
			"∀I:set(prod(real, real)). " +
			"∀C:num. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → num → complex). " +
			"∀h:(num → real). " +
			"∀t:(num → real). " +
			"∀v:(num → real). " +
			"∀U:(num → set(num → real)). " +
			"∀B:(num → set(prod(real, real))). " +
			"∀y:(num → num → complex). " +
			"    admissible(K, q, b, m, I, C, n, E, V, D, x, h, t, v, U, B, y) ⇔ " +
			"    0 < n ∧ " +
			"    centered_labels(E, V) ∧ " +
			"    low_ok(K, q, b, m, C, n, E, V, D, x, h, t, v, U, B) ∧ " +
			"    (∀a e:num. " +
			"        a < n ∧ e ∈ E ⇒ " +
			"        integral_width(K, y(a, e), &m * digit_cost(K, q) + &C * real_sqrt(log(&m)))) ∧ " +
			"    (∀k:field_ops(num → real). " +
			"    ∀A:ring_ops(num → real). " +
			"    ∀ι:((num → real) → num → real). " +
			"    ∀S:(num → (num → real) → set((num → real) → real)). " +
			"    ∀ρ:(complex → num → real). " +
			"    ∀φ:((num → num → real) → num → real). " +
			"    ∀l:real. " +
			"    ∀a:num. " +
			"    ∀P:((num → real) → real). " +
			"        tag_test(K, q, m, I, E, V, D, x, v, B, k, A, ι, S, ρ, φ, l) ∧ " +
			"        a < n ∧ " +
			"        P(digit_axis(&1)) = momentum_bound(&1) ⇒ " +
			"        P ∉ S(m, φ(λe:num. ρ(y(a, e)))))",
	},
})}

var GeomPricePairDef = geomPricePairDefThm{family.Define(registry.DefEntry{
	Name: "GeomPricePairDef",
	Key:  "prop_39d30417cdaa71ae",
	Deps: []registry.EntryLike{
		DigitRingDef,
	},
	Const: "geom_price_pair",
	Type: "field_ops(complex) → " +
		"num → " +
		"(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(num, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"    geom_price_pair(K, q, H, J) ⇔ geom_price(field_ring(K), H) ∧ geom_price(digit_ring(q), J)",
	},
})}

var OutputLabelsDef = outputLabelsDefThm{family.Define(registry.DefEntry{
	Name:  "OutputLabelsDef",
	Key:   "prop_2f3930c3c5d85419",
	Deps:  []registry.EntryLike{},
	Const: "output_labels",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"num → " +
		"(num → num → complex) → " +
		"(complex → num) → " +
		"((num → real) → num → num → num) → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → num → complex). " +
			"∀v:(num → real). " +
			"∀n:num. " +
			"∀y:(num → num → complex). " +
			"∀πq:(complex → num). " +
			"∀Z:((num → real) → num → num → num). " +
			"    output_labels(E, V, D, x, v, n, y, πq, Z) ⇔ " +
			"    centered_labels(E, Z) ∧ " +
			"    (∀u:(num → real). ∀e f:num. " +
			"        e ∈ E ∧ f ∈ E ⇒ " +
			"        (Z(u, e) = Z(u, f) ⇔ " +
			"            V(u, e) = V(u, f) ∧ " +
			"            (∀i:num. i ∈ D ∧ u = digit_axis(v(i)) ⇒ πq(x(i, e)) = πq(x(i, f))) ∧ " +
			"            (u = digit_axis(real_of_num(1) / &100) ⇒ ∀i:num. i < n ⇒ y(i, e) = y(i, f))))",
	},
})}

var ExcessPerLaneDef = excessPerLaneDefThm{family.Define(registry.DefEntry{
	Name: "ExcessPerLaneDef",
	Key:  "prop_c269f52444cab126",
	Deps: []registry.EntryLike{
		DigitRingDef,
		LowChargeDef,
	},
	Const: "excess_per_lane",
	Type: "field_ops(complex) → " +
		"num → " +
		"num → " +
		"(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(num, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → real) → " +
		"(num → set(num → real)) → " +
		"real",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀n:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀v:(num → real). " +
			"∀U:(num → set(num → real)). " +
			"    excess_per_lane(K, q, n, H, J, E, V, Z, D, v, U) = " +
			"    (J(label_tensor(digit_ring(q), E, Z)) - " +
			"        H(label_tensor(field_ring(K), E, V)) - " +
			"        low_charge(q, D, v, U)) / " +
			"    &n",
	},
})}

var AdmissibleGainDef = admissibleGainDefThm{family.Define(registry.DefEntry{
	Name: "AdmissibleGainDef",
	Key:  "prop_9ed09a0dd3fa83de",
	Deps: []registry.EntryLike{
		AdmissibleDef,
		ExcessPerLaneDef,
		OutputLabelsDef,
	},
	Const: "admissible_gain",
	Type: "field_ops(complex) → " +
		"num → " +
		"(num → complex → num) → " +
		"num → " +
		"num → " +
		"set(prod(real, real)) → " +
		"num → " +
		"(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(num, num → real) → real) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀red:(num → complex → num). " +
			"∀b:num. " +
			"∀m:num. " +
			"∀I:set(prod(real, real)). " +
			"∀C:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀a:real. " +
			"    admissible_gain(K, q, red, b, m, I, C, H, J, a) ⇔ " +
			"    ∃n:num. " +
			"    ∃E:set(num). " +
			"    ∃V:((num → real) → num → num → num). " +
			"    ∃D:set(num). " +
			"    ∃x:(num → num → complex). " +
			"    ∃h:(num → real). " +
			"    ∃t:(num → real). " +
			"    ∃v:(num → real). " +
			"    ∃U:(num → set(num → real)). " +
			"    ∃B:(num → set(prod(real, real))). " +
			"    ∃y:(num → num → complex). " +
			"    ∃Z:((num → real) → num → num → num). " +
			"        admissible(K, q, b, m, I, C, n, E, V, D, x, h, t, v, U, B, y) ∧ " +
			"        output_labels(E, V, D, x, v, n, y, red(1), Z) ∧ " +
			"        a = excess_per_lane(K, q, n, H, J, E, V, Z, D, v, U)",
	},
})}
