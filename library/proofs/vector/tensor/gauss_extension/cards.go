package gauss_extension

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/multivariate_rational_function"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_localization"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/price_average"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

var GaussValuationFraction = gaussValuationFractionThm{family.Add(registry.ProofEntry{
	Name: "GaussValuationFraction",
	Key:  "prop_1ab8fdd795ed2f8f",
	Reading: "For a tensor functional of a field, the Gauss value with real weights adds on " +
		"products of nonzero polynomials, so the value of a fraction is that of a numerator less " +
		"that of a denominator whatever fraction is taken. A nonzero constant keeps its value and " +
		"the variable j has value −w(j): a variable of positive weight is a scalar of that valuation.",
	Deps: []registry.EntryLike{
		multivariate_rational_function.RationalField,
		polynomial_algebra.PolynomialAlgebraDomain,
		ring_localization.ToFractionInjective,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀d:num. " +
			"∀w:(num → real). " +
			"∀f g:((num → num) → A).",
		Hypotheses: []string{
			"tensor_functional(F, ν, p)",
			"f ∈ «polys».carrier",
			"g ∈ «polys».carrier",
			"f ≠ «polys».zero",
			"g ≠ «polys».zero",
		},
		Conclusion: "gauss_polynomial_value(F, d, p, w, «polys».mul(f, g)) = " +
			"gauss_polynomial_value(F, d, p, w, f) + gauss_polynomial_value(F, d, p, w, g) ∧ " +
			"gauss_valuation(F, " +
			"    d, " +
			"    p, " +
			"    w, " +
			"    multivariate_rational_field(F, d).div(polynomial_fraction(F, d, f), " +
			"        polynomial_fraction(F, d, g))) = " +
			"gauss_polynomial_value(F, d, p, w, f) - gauss_polynomial_value(F, d, p, w, g) ∧ " +
			"(∀a:A. " +
			"    a ∈ F.carrier ∧ a ≠ F.zero ⇒ " +
			"    gauss_valuation(F, " +
			"        d, " +
			"        p, " +
			"        w, " +
			"        polynomial_fraction(F, d, polynomial_algebra_const(field_ring(F), a))) = " +
			"    ν(a)) ∧ " +
			"(∀j:num. " +
			"    j < d ⇒ " +
			"    gauss_valuation(F, " +
			"        d, " +
			"        p, " +
			"        w, " +
			"        polynomial_fraction(F, d, polynomial_algebra_var(field_ring(F), j))) = " +
			"    -w(j))",
		Abbrev: Abbrev{
			{Name: "polys", Text: "polynomial_algebra_ring(field_ring(F), {i:num | i < d})"},
		},
	},
		"The value of a nonzero scalar a is ν(a), and ν adds on products and is ultrametric, so it "+
			"vanishes at one and at minus one. In each factor take, among the monomials attaining the "+
			"maximum, the first in the lexicographic order: at the sum of the two the product has one "+
			"term of the greatest value and all others of strictly smaller value, so its coefficient "+
			"has that value, and no monomial of the product exceeds it. Two fractions of one rational "+
			"function have equal cross products, the fraction field of the polynomial domain embedding "+
			"it, so the difference of the values is the same; a polynomial is its fraction over one."),
})}

var GaussExtensionBound = gaussExtensionBoundThm{family.Add(registry.ProofEntry{
	Name: "GaussExtensionBound",
	Key:  "prop_e2df059a102319a",
	Reading: "The geometric price of an adelic comparison, and the functional of each of its " +
		"price systems at a positive slope, has a Gauss extension to the rational functions in d " +
		"variables over every number field, for any real weights. The extension chosen has, at a " +
		"nonzero polynomial tensor of total degree at most D on a finite nonempty set S of sites, " +
		"a value within the width of S times log binomial(nD + d, d) / n of the normalized maximum " +
		"over the nonzero coefficients of the n-th tensor power, for every n ≥ 1. The bound does " +
		"not depend on the functional, so the convergence is uniform over the price systems.",
	Deps: []registry.EntryLike{
		GaussValuationFraction,
		tensor_functional.LocalPriceFunctional,
		tensor_functional.GeomPriceFunctional,
		price_average.TensorPriceLaw,
		price_average.PriceSystemDomination,
	},
	Build: family.Card(Statement{
		Binders: "∀H p:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀d:num. " +
			"∀w:(num → real).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"price_system_functional(H, p)",
			"nf_host(K)",
		},
		Conclusion: "gauss_extension_on(K, d, p, w, gauss_extension(K, d, p, w)) ∧ " +
			"(∀S:set(num → real). ∀T:site_tensor((num → num) → complex, num → real). ∀D n:num. " +
			"    S ⊆ vec_plane ∧ " +
			"    S ≠ ∅ ∧ " +
			"    site_tensor_on(«polys», S, T) ∧ " +
			"    site_nonzero(«polys», T) ∧ " +
			"    gauss_degree_bound(K, d, D, T) ∧ " +
			"    0 < n ⇒ " +
			"    |gauss_extension(K, d, p, w, site_entry_map(polynomial_fraction(K, d), T)) - " +
			"        gauss_power_mean(K, d, p, w, n, T)| ≤ " +
			"    plane_width(S) * log(&binomial(n * D + d, d)) / &n)",
		Abbrev: Abbrev{
			{Name: "polys", Text: "polynomial_algebra_ring(field_ring(K), {i:num | i < d})"},
		},
	},
		"At a price system, with weights in the value group of its place, rescale the variables to "+
			"weight zero and evaluate them at tuples of integral algebraic numbers whose residues avoid, "+
			"along an ultrafilter, every proper closed subset of the affine space over the residue field, "+
			"which is infinite over the algebraic numbers; the ultralimit of the values is an extension. "+
			"A tensor power has at most binomial(nD + d, d) coefficients, which bounds the value from "+
			"above; evaluations at tuples forming a basis of the dual of the polynomials of that degree, "+
			"with a unit determinant, write each coefficient as an integral combination of evaluated "+
			"powers, which bounds every coefficient. The value groups are dense in the line, and by "+
			"TensorPriceLaw with PriceSystemDomination some price systems of slopes tending to zero "+
			"converge to the geometric price at every tensor, the wire bound being uniform. The values "+
			"along such approximations are a Cauchy sequence by the bound, whose limit satisfies it, and "+
			"every law of a tensor functional passes to the limit. Restrict to the given number field."),
})}

var GaussExtensionAdjoin = gaussExtensionAdjoinThm{family.Add(registry.ProofEntry{
	Name: "GaussExtensionAdjoin",
	Key:  "prop_aad82083c021abc",
	Reading: "Adjoining further variables, with any weights, does not change the Gauss extension " +
		"at a nonzero polynomial tensor in the first d variables. So one field of rational functions " +
		"serves formal variables of every weight an argument needs, each tensor using finitely many.",
	Deps: []registry.EntryLike{
		GaussExtensionBound,
	},
	Build: family.Card(Statement{
		Binders: "∀H p:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀d k:num. " +
			"∀w v:(num → real). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor((num → num) → complex, num → real).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"price_system_functional(H, p)",
			"nf_host(K)",
			"d ≤ k",
			"∀i:num. i < d ⇒ v(i) = w(i)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), S, T)",
			"site_nonzero(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), T)",
		},
		Conclusion: "gauss_extension(K, k, p, v, site_entry_map(polynomial_fraction(K, k), T)) = " +
			"gauss_extension(K, d, p, w, site_entry_map(polynomial_fraction(K, d), T))",
	},
		"A polynomial in the first d variables is one in the first k, with the same "+
			"product, so the tensor powers and their coefficients are the same, and a "+
			"monomial with a nonzero coefficient has exponent zero at the new variables, so "+
			"the weights of the monomials agree. The two normalized maxima are therefore "+
			"equal for every n, and both values lie within bounds of them that tend to zero."),
})}

var GaussExtensionConvex = gaussExtensionConvexThm{family.Add(registry.ProofEntry{
	Name: "GaussExtensionConvex",
	Key:  "prop_2a0ca47f54c54080",
	Reading: "At a fixed nonzero polynomial tensor the Gauss extension is " +
		"jointly convex in the sites of the legs and the weights of the variables.",
	Deps: []registry.EntryLike{
		GaussExtensionBound,
		tensor_functional.TensorFunctionalMotion,
		tensor_functional.LocalPriceFunctional,
		tensor_functional.GeomPriceFunctional,
	},
	Build: family.Card(Statement{
		Binders: "∀H p:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀d:num. " +
			"∀w v:(num → real). " +
			"∀J:set(num). " +
			"∀T:site_tensor((num → num) → complex, num). " +
			"∀x y:(num → num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"price_system_functional(H, p)",
			"nf_host(K)",
			"site_tensor_on(«polys», J, T)",
			"site_nonzero(«polys», T)",
			"∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane ∧ y(i) ∈ vec_plane",
			"&0 ≤ a",
			"a ≤ &1",
		},
		Conclusion: "gauss_extension(K, " +
			"    d, " +
			"    p, " +
			"    λi:num. (&1 - a) * w(i) + a * v(i), " +
			"    site_entry_map(polynomial_fraction(K, d), " +
			"        site_group(«polys», T, λi:num. λj:num. (&1 - a) * x(i, j) + a * y(i, j)))) ≤ " +
			"(&1 - a) * " +
			"gauss_extension(K, " +
			"    d, " +
			"    p, " +
			"    w, " +
			"    site_entry_map(polynomial_fraction(K, d), site_group(«polys», T, x))) + " +
			"a * " +
			"gauss_extension(K, d, p, v, site_entry_map(polynomial_fraction(K, d), site_group(«polys», T, y)))",
		Abbrev: Abbrev{
			{Name: "polys", Text: "polynomial_algebra_ring(field_ring(K), {i:num | i < d})"},
		},
	},
		"Placing the legs commutes with tensor powers and with taking a coefficient, up to a "+
			"renaming of labels, and which coefficients of a power vanish does not depend on the "+
			"sites. The value of the functional at a fixed nonzero coefficient is convex in the sites "+
			"by TensorFunctionalMotion, and the weight of its monomial is linear in the weights. So "+
			"each normalized maximum is jointly convex, and the extension is their pointwise limit."),
})}

var GaussExtensionDomination = gaussExtensionDominationThm{family.Add(registry.ProofEntry{
	Name: "GaussExtensionDomination",
	Key:  "prop_50858896376c3c75",
	Reading: "At every price system and for the same weights, a nonzero polynomial tensor " +
		"whose coefficients are integral at the place the system induces has local extended value " +
		"at most its geometric one. Algebraic integer coefficients are integral at every place.",
	Deps: []registry.EntryLike{
		GaussExtensionBound,
		price_average.PriceSystemDomination,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀t:real. " +
			"∀p:num. " +
			"∀z:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀d:num. " +
			"∀w:(num → real). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor((num → num) → complex, num → real).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"&0 < t",
			"nat_prime(p)",
			"z ∈ price_system(H, t, p)",
			"nf_host(K)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on( " +
				"    polynomial_algebra_ring(tensor_valuation_ring(K, fst(z) ∩ K.carrier), {i:num | i < d}), S, T)",
			"site_nonzero(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), T)",
		},
		Conclusion: "gauss_extension(K, d, snd(z), w, site_entry_map(polynomial_fraction(K, d), T)) ≤ " +
			"gauss_extension(K, d, H, w, site_entry_map(polynomial_fraction(K, d), T))",
	},
		"The coefficients of every tensor power are sums of products of the coefficients of the "+
			"tensor, hence integral at the place, so at each nonzero one the system's value is at most "+
			"the geometric price by PriceSystemDomination. The two normalized maxima run over the same "+
			"monomials with the same weights, so they are ordered for every n, and so are their limits."),
})}

var GaussExtensionContinuous = gaussExtensionContinuousThm{family.Add(registry.ProofEntry{
	Name: "GaussExtensionContinuous",
	Key:  "prop_dd324a84a9cd5e4a",
	Reading: "For a fixed nonzero polynomial tensor over a number field and fixed " +
		"weights, the extended value at the functional of a price system is a continuous " +
		"function of the system, and is integrable under every finite Borel measure on " +
		"the price systems above the prime, the laws of the comparison among them.",
	Deps: []registry.EntryLike{
		GaussExtensionBound,
		price_average.PriceSystemCompact,
		price_average.PriceEvaluationIntegrable,
		real_valued.UniformLimitContinuous,
		borel_space.ContinuousMapBorel,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀t:real. " +
			"∀p:num. " +
			"∀K:field_ops(complex). " +
			"∀d:num. " +
			"∀w:(num → real). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor((num → num) → complex, num → real).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"&0 < t",
			"nat_prime(p)",
			"nf_host(K)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), S, T)",
			"site_nonzero(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), T)",
		},
		Conclusion: "continuous_map(price_system_topology(H, t, p), real_topology, «value») ∧ " +
			"(∀m:(set(prod(set(complex), site_tensor(complex, num → real) → real)) → extended_nonneg_real). " +
			"    finite_measure_on(price_system(H, t, p), borel_sets(price_system_topology(H, t, p)), m) ⇒ " +
			"    real_integrable(price_system(H, t, p), " +
			"        borel_sets(price_system_topology(H, t, p)), " +
			"        m, " +
			"        «value»))",
		Abbrev: Abbrev{
			{Name: "value", Text: "λz:prod(set(complex), site_tensor(complex, num → real) → real). " +
				"    gauss_extension(K, d, snd(z), w, site_entry_map(polynomial_fraction(K, d), T))"},
		},
	},
		"A coefficient of a tensor power is a nonzero tensor over the number field, so the value "+
			"of the system at it is a coordinate of the product and is continuous, and the normalized "+
			"maximum over the finitely many nonzero coefficients is continuous. By GaussExtensionBound "+
			"these functions converge to the extended value uniformly on the price systems, so it is "+
			"continuous, hence Borel, and bounded on the compact space of PriceSystemCompact."),
})}

var GaussHeightInequality = gaussHeightInequalityThm{family.Add(registry.ProofEntry{
	Name: "GaussHeightInequality",
	Key:  "prop_539d06c96301581a",
	Reading: "The height inequality with weight shifts. For a nonzero polynomial tensor with " +
		"algebraic integer coefficients, weights w and a law of slope t, the expected losses of " +
		"the extended value at finitely many primes sum to at most the average over the " +
		"embeddings σ of t·M(σ) plus the sum over a list of shifts s(σ, i) with masses c(σ, i) ≥ " +
		"0 of the mass times the change of the geometric extended value from w to w + s(σ, i). " +
		"Here exp(M(σ)) bounds the Frobenius norm of the tensor, read through σ, on the torus of " +
		"log radii Σ c(σ, i)·s(σ, i) / t. With empty lists the torus is the unit one and the " +
		"bound is the average of t·M(σ). Both values of a loss are read at one price system.",
	Deps: []registry.EntryLike{
		GaussExtensionBound,
		GaussExtensionDomination,
		GaussExtensionContinuous,
		price_average.PriceEvaluationIntegrable,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀t:real. " +
			"∀μ:(num → " +
			"        set(prod(set(complex), site_tensor(complex, num → real) → real)) → " +
			"        extended_nonneg_real). " +
			"∀K:field_ops(complex). " +
			"∀d:num. " +
			"∀w:(num → real). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor((num → num) → complex, num → real). " +
			"∀F:set(num). " +
			"∀k:((complex → complex) → num). " +
			"∀c:((complex → complex) → num → real). " +
			"∀s:((complex → complex) → num → num → real). " +
			"∀M:((complex → complex) → real).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"&0 < t",
			"tensor_price_law(H, t, μ)",
			"nf_host(K)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(polynomial_algebra_ring(nf_integers(K), {i:num | i < d}), S, T)",
			"site_nonzero(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), T)",
			"finite(F) ∧ (∀p:num. p ∈ F ⇒ nat_prime(p))",
			"∀σ:(complex → complex). ∀i:num. σ ∈ nf_embeddings(K) ∧ i < k(σ) ⇒ &0 ≤ c(σ, i)",
			"∀σ:(complex → complex). ∀x:(num → complex). " +
				"    σ ∈ nf_embeddings(K) ∧ " +
				"    (∀j:num. " +
				"        j < d ⇒ |x(j)| = exp(real_sum({i:num | i < k(σ)}, λi:num. c(σ, i) * s(σ, i, j)) / t)) ⇒ " +
				"    tensor_arch_norm(S, " +
				"        site_entry_map(polynomial_algebra_eval(field_ring(K), complex_ring, σ, x), T), " +
				"        λy:complex. y) ≤ " +
				"    exp(M(σ))",
		},
		Conclusion: "real_sum(F, " +
			"    λp:num. " +
			"        price_system_mean(H, " +
			"            t, " +
			"            p, " +
			"            μ(p), " +
			"            λz:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"                gauss_extension(K, d, H, w, «lift») - " +
			"                gauss_extension(K, d, snd(z), w, «lift»))) ≤ " +
			"real_sum(nf_embeddings(K), " +
			"    λσ:(complex → complex). " +
			"        t * M(σ) + " +
			"        real_sum({i:num | i < k(σ)}, " +
			"            λi:num. " +
			"                c(σ, i) * " +
			"                (gauss_extension(K, d, H, λj:num. w(j) + s(σ, i, j), «lift») - " +
			"                    gauss_extension(K, d, H, w, «lift»)))) / " +
			"&nf_degree(K)",
		Abbrev: Abbrev{
			{Name: "lift", Text: "site_entry_map(polynomial_fraction(K, d), T)"},
		},
	},
		"For each n fix one monomial attaining the maximum for the geometric price in the n-th tensor "+
			"power, and use its coefficient A, a nonzero tensor with algebraic integer entries, at every "+
			"finite place: the geometric normalized maximum is the value at A, and the local one is at "+
			"least the value at A. By GaussExtensionBound the loss of the extended values is then at most "+
			"the loss at A divided by n, up to an error uniform over the price systems, and the law bounds "+
			"the expected losses at A by t times its archimedean cost. In an embedding the coefficient is "+
			"a Fourier coefficient of the power on the torus, so the logarithm of its norm is at most n·M "+
			"less the log radii paired with the monomial; the masses being nonnegative, the bound at the "+
			"shifted weights turns each pairing into the change of the geometric value. Let n grow."),
})}

var GaussConeDomination = gaussConeDominationThm{family.Add(registry.ProofEntry{
	Name: "GaussConeDomination",
	Key:  "prop_7f2229088bf40062",
	Reading: "The domination passes to cone values: at every price system a context " +
		"whose terms have polynomial entries integral at the induced place has local cone " +
		"value, for the extended functional, at most its geometric one at the same weights.",
	Deps: []registry.EntryLike{
		GaussExtensionBound,
		GaussExtensionDomination,
		cone_value.ConeValueLimit,
		cone_value.ConeFiniteLegsValue,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀t:real. " +
			"∀p:num. " +
			"∀z:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀d:num. " +
			"∀w:(num → real). " +
			"∀C:cone_context((num → num) → complex).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"&0 < t",
			"nat_prime(p)",
			"z ∈ price_system(H, t, p)",
			"nf_host(K)",
			"cone_context_on(multivariate_rational_field(K, d), " +
				"    gauss_valuation(K, d, H, w), " +
				"    gauss_context(K, d, C))",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    site_tensor_on( " +
				"        polynomial_algebra_ring(tensor_valuation_ring(K, fst(z) ∩ K.carrier), {i:num | i < d}), " +
				"        {j:num | j < C.legs}, " +
				"        C.body(x))",
		},
		Conclusion: "cone_value(multivariate_rational_field(K, d), " +
			"    gauss_extension(K, d, snd(z), w), " +
			"    gauss_context(K, d, C)) ≤ " +
			"cone_value(multivariate_rational_field(K, d), " +
			"    gauss_extension(K, d, H, w), " +
			"    gauss_context(K, d, C))",
	},
		"At each radius the tensor with rear taps is a nonzero polynomial tensor whose coefficients "+
			"are those of the terms and zero, so GaussExtensionDomination orders its two extended values. "+
			"The subtracted reference is the same for both, and both sides converge by ConeValueLimit."),
})}

var GaussConeIntegrable = gaussConeIntegrableThm{family.Add(registry.ProofEntry{
	Name: "GaussConeIntegrable",
	Key:  "prop_9471a7eab04e6a69",
	Reading: "For a context whose terms have polynomial entries with algebraic integer " +
		"coefficients and for fixed weights, the cone value at the extended functional of " +
		"a price system is integrable under a law of the comparison at each prime.",
	Deps: []registry.EntryLike{
		GaussExtensionContinuous,
		GaussConeDomination,
		GaussHeightInequality,
		cone_value.ConeValueLimit,
		cone_value.ConeFiniteLegsValue,
		integral_convergence.Fatou,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀t:real. " +
			"∀μ:(num → " +
			"        set(prod(set(complex), site_tensor(complex, num → real) → real)) → " +
			"        extended_nonneg_real). " +
			"∀p:num. " +
			"∀K:field_ops(complex). " +
			"∀d:num. " +
			"∀w:(num → real). " +
			"∀C:cone_context((num → num) → complex).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"&0 < t",
			"tensor_price_law(H, t, μ)",
			"nat_prime(p)",
			"nf_host(K)",
			"cone_context_on(multivariate_rational_field(K, d), " +
				"    gauss_valuation(K, d, H, w), " +
				"    gauss_context(K, d, C))",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    site_tensor_on(polynomial_algebra_ring(nf_integers(K), {i:num | i < d}), " +
				"        {j:num | j < C.legs}, " +
				"        C.body(x))",
		},
		Conclusion: "real_integrable(price_system(H, t, p), " +
			"    borel_sets(price_system_topology(H, t, p)), " +
			"    μ(p), " +
			"    λz:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"        cone_value(multivariate_rational_field(K, d), " +
			"            gauss_extension(K, d, snd(z), w), " +
			"            gauss_context(K, d, C)))",
	},
		"At each radius the value is a continuous function of the system less a constant, and "+
			"the cone value is the pointwise limit along the integer radii, so it is measurable. The "+
			"loss against the geometric cone value is nonnegative at each radius and in the limit. "+
			"The norm of the sum of the terms on the unit torus is bounded in each of the finitely "+
			"many embeddings, so GaussHeightInequality with empty lists bounds the expected loss at "+
			"every radius by one number, and Fatou's lemma bounds the expected limit loss by it."),
})}

var GaussConeHeightInequality = gaussConeHeightInequalityThm{family.Add(registry.ProofEntry{
	Name: "GaussConeHeightInequality",
	Key:  "prop_e1fdbc8873134e43",
	Reading: "The height inequality with weight shifts holds with cone values in place of " +
		"ordinary values, for a context whose terms have polynomial entries with algebraic integer " +
		"coefficients. The norm bounds are asked of the ordinary sum of the terms placed at their " +
		"sites. The variables of the context, its sectors and its format are the same on both sides.",
	Deps: []registry.EntryLike{
		GaussHeightInequality,
		GaussConeDomination,
		GaussConeIntegrable,
		GaussExtensionContinuous,
		cone_value.ConeValueLimit,
		cone_value.ConeFiniteLegsValue,
		integral_convergence.Fatou,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀t:real. " +
			"∀μ:(num → " +
			"        set(prod(set(complex), site_tensor(complex, num → real) → real)) → " +
			"        extended_nonneg_real). " +
			"∀K:field_ops(complex). " +
			"∀d:num. " +
			"∀w:(num → real). " +
			"∀C:cone_context((num → num) → complex). " +
			"∀F:set(num). " +
			"∀k:((complex → complex) → num). " +
			"∀c:((complex → complex) → num → real). " +
			"∀s:((complex → complex) → num → num → real). " +
			"∀M:((complex → complex) → real).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"&0 < t",
			"tensor_price_law(H, t, μ)",
			"nf_host(K)",
			"cone_context_on(multivariate_rational_field(K, d), " +
				"    gauss_valuation(K, d, H, w), " +
				"    gauss_context(K, d, C))",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    site_tensor_on(polynomial_algebra_ring(nf_integers(K), {i:num | i < d}), " +
				"        {j:num | j < C.legs}, " +
				"        C.body(x))",
			"finite(F) ∧ (∀p:num. p ∈ F ⇒ nat_prime(p))",
			"∀σ:(complex → complex). ∀i:num. σ ∈ nf_embeddings(K) ∧ i < k(σ) ⇒ &0 ≤ c(σ, i)",
			"∀σ:(complex → complex). ∀x:(num → complex). " +
				"    σ ∈ nf_embeddings(K) ∧ " +
				"    (∀j:num. " +
				"        j < d ⇒ |x(j)| = exp(real_sum({i:num | i < k(σ)}, λi:num. c(σ, i) * s(σ, i, j)) / t)) ⇒ " +
				"    tensor_arch_norm({C.site(j) | j | j < C.legs}, " +
				"        site_entry_map(polynomial_algebra_eval(field_ring(K), complex_ring, σ, x), " +
				"            site_family_sum(«polys», " +
				"                cone_assignments(C), " +
				"                λy:(num → num). site_group(«polys», C.body(y), C.site))), " +
				"        λy:complex. y) ≤ " +
				"    exp(M(σ))",
		},
		Conclusion: "real_sum(F, " +
			"    λp:num. " +
			"        price_system_mean(H, " +
			"            t, " +
			"            p, " +
			"            μ(p), " +
			"            λz:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"                cone_value(multivariate_rational_field(K, d), " +
			"                    gauss_extension(K, d, H, w), " +
			"                    gauss_context(K, d, C)) - " +
			"                cone_value(multivariate_rational_field(K, d), " +
			"                    gauss_extension(K, d, snd(z), w), " +
			"                    gauss_context(K, d, C)))) ≤ " +
			"real_sum(nf_embeddings(K), " +
			"    λσ:(complex → complex). " +
			"        t * M(σ) + " +
			"        real_sum({i:num | i < k(σ)}, " +
			"            λi:num. " +
			"                c(σ, i) * " +
			"                (cone_value(multivariate_rational_field(K, d), " +
			"                        gauss_extension(K, d, H, λj:num. w(j) + s(σ, i, j)), " +
			"                        gauss_context(K, d, C)) - " +
			"                    cone_value(multivariate_rational_field(K, d), " +
			"                        gauss_extension(K, d, H, w), " +
			"                        gauss_context(K, d, C))))) / " +
			"&nf_degree(K)",
		Abbrev: Abbrev{
			{Name: "polys", Text: "polynomial_algebra_ring(field_ring(K), {i:num | i < d})"},
		},
	},
		"Fix a radius. The separating taps give the terms of different assignments disjoint "+
			"coordinates, so the tensor with rear taps has the entries of the terms in distinct places "+
			"and zero elsewhere, and its norm on each torus is that of the sum of the terms. Apply "+
			"GaussHeightInequality to it, and subtract from every value the rear reference, which "+
			"depends only on the radius, the sectors and the alphabets and cancels in each difference. "+
			"Let the radius grow along the integers: the right side is a finite sum of convergent "+
			"terms, and on the left the losses are measurable and nonnegative at every radius, so "+
			"Fatou's lemma at each of the finitely many primes gives the inequality for the limits."),
})}
