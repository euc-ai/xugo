package window_penalty

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/bose_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/gauss_extension"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

var EmpiricalProjectionNear = empiricalProjectionNearThm{family.Add(registry.ProofEntry{
	Name: "EmpiricalProjectionNear",
	Key:  "prop_790bd83462ae750b",
	Reading: "In the n-th tensor power of a context with polynomial entries and its rear taps at a " +
		"radius, the words of some one empirical law keep n times the geometric value up to the width " +
		"of the sites times the number of assignments times log(n + 1). The law is chosen by the " +
		"geometric functional at the given weights alone. For every functional of the comparison and " +
		"all weights the block of any law has at most n times the value of the tensor with rear taps.",
	Deps: []registry.EntryLike{
		gauss_extension.GaussExtensionBound,
		cone_value.TensorFunctionalMotion,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀d:num. " +
			"∀w:(num → real). " +
			"∀C:cone_context((num → num) → complex). " +
			"∀r:real. " +
			"∀n:num.",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"nf_host(K)",
			"cone_context_on(multivariate_rational_field(K, d), " +
				"    gauss_valuation(K, d, H, w), " +
				"    gauss_context(K, d, C))",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    site_tensor_on(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), " +
				"        {j:num | j < C.legs}, " +
				"        C.body(x))",
			"0 < C.legs",
			"&0 < r",
			"0 < n",
		},
		Conclusion: "(∃q:((num → num) → num). " +
			"    (∀y:(num → num). y ∉ cone_assignments(C) ⇒ q(y) = 0) ∧ " +
			"    nat_sum(cone_assignments(C), q) = n ∧ " +
			"    &n * gauss_extension(K, d, H, w, «backed») - " +
			"    plane_width({C.site(j) | j | j < C.legs} ∪ " +
			"        {v:num → real | ∃i:num. i < C.arity ∧ v ∈ sector_rear_points(C.sector(i), r)}) * " +
			"    &card(cone_assignments(C)) * " +
			"    log(&n + &1) ≤ " +
			"    gauss_extension(K, d, H, w, «block»(q))) ∧ " +
			"(∀p:(site_tensor(complex, num → real) → real). ∀v:(num → real). ∀q:((num → num) → num). " +
			"    price_system_functional(H, p) ∧ " +
			"    (∀y:(num → num). y ∉ cone_assignments(C) ⇒ q(y) = 0) ∧ " +
			"    nat_sum(cone_assignments(C), q) = n ⇒ " +
			"    gauss_extension(K, d, p, v, «block»(q)) ≤ &n * gauss_extension(K, d, p, v, «backed»))",
		Abbrev: Abbrev{
			{Name: "backed", Text: "cone_backed(multivariate_rational_field(K, d), gauss_context(K, d, C), r)"},
			{Name: "block", Text: "λq:((num → num) → num). " +
				"    site_entry_map(polynomial_fraction(K, d), " +
				"        empirical_block(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), C, r, n, q))"},
		},
	},
		"The foot of the vertical on the square lies in the convex hull of the rear points of every "+
			"variable, so a tap of every variable there costs nothing, for the power and for each block. "+
			"With these taps the label at the foot records the word of assignments, and the power is the "+
			"direct sum, over the at most (n + 1)^A empirical laws of words of n among A assignments, of "+
			"the blocks: the law of the soft maximum on the sites gives a block within the width times A "+
			"· log(n + 1) of the power, whose value is n times that of the tensor. Keeping the words of "+
			"one law is a coordinate projection at the foot, integral for every valuation, and removing "+
			"the taps is a sum over labels, so no functional gives a block more than the power."),
})}

var EmpiricalEntropyDeficit = empiricalEntropyDeficitThm{family.Add(registry.ProofEntry{
	Name: "EmpiricalEntropyDeficit",
	Key:  "prop_282e43a68b85d4c4",
	Reading: "For a context with polynomial entries there is a constant such that, at every " +
		"radius and in every tensor power, the block of an empirical law loses, for each copy " +
		"and in geometric value, at least the radius times the deficit of the entropy of the " +
		"law below the logarithm of the number of assignments, less the constant. So the laws " +
		"whose blocks keep nearly the full value tend to the uniform law as the radius grows.",
	Deps: []registry.EntryLike{
		gauss_extension.GaussExtensionBound,
		cone_value.ConeTapBound,
		cone_value.TensorFunctionalMotion,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀d:num. " +
			"∀w:(num → real). " +
			"∀C:cone_context((num → num) → complex).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"nf_host(K)",
			"cone_context_on(multivariate_rational_field(K, d), " +
				"    gauss_valuation(K, d, H, w), " +
				"    gauss_context(K, d, C))",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    site_tensor_on(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), " +
				"        {j:num | j < C.legs}, " +
				"        C.body(x))",
			"0 < C.legs",
		},
		Conclusion: "∃B:real. ∀r:real. ∀n:num. ∀q:((num → num) → num). " +
			"    &0 < r ∧ " +
			"    0 < n ∧ " +
			"    (∀y:(num → num). y ∉ cone_assignments(C) ⇒ q(y) = 0) ∧ " +
			"    nat_sum(cone_assignments(C), q) = n ⇒ " +
			"    r * " +
			"    (log(&card(cone_assignments(C))) + " +
			"        real_sum(cone_assignments(C), λy:(num → num). &q(y) / &n * log(&q(y) / &n))) ≤ " +
			"    B + " +
			"    (&n * " +
			"        gauss_extension(K, " +
			"            d, " +
			"            H, " +
			"            w, " +
			"            cone_backed(multivariate_rational_field(K, d), gauss_context(K, d, C), r)) - " +
			"        gauss_extension(K, " +
			"            d, " +
			"            H, " +
			"            w, " +
			"            site_entry_map(polynomial_fraction(K, d), " +
			"                empirical_block(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), " +
			"                    C, " +
			"                    r, " +
			"                    n, " +
			"                    q)))) / " +
			"    &n",
	},
		"Take first the standard body, the taps of the variables at the origin. Keeping only the taps "+
			"at the foot of the vertical, its power is a label shared between the origin and the foot, at "+
			"the distance of the radius, with A^n values, of which the words of a law keep at most the "+
			"exponential of n times its entropy: the value falls by the radius times the deficit for each "+
			"copy, and restoring the rear taps keeps the bound, the full body gaining the whole increase "+
			"of each copied word and the restricted one at most that of an alphabet of the same size. A "+
			"conversion that pairs a nonzero coordinate of each term with its reciprocal carries the "+
			"given body to the standard one and back, on every set of words at once since the taps "+
			"separate the assignments, at a cost for each copy that depends on neither the radius, the "+
			"power nor the law. Small radii are absorbed in the constant, the loss being nonnegative."),
})}

var EmpiricalProjectionHeight = empiricalProjectionHeightThm{family.Add(registry.ProofEntry{
	Name: "EmpiricalProjectionHeight",
	Key:  "prop_eec899b3fa2c2a74",
	Reading: "The height inequality with weight shifts for the block of one empirical law, the " +
		"same block at every finite prime and every embedding. The expected losses of its extended " +
		"value at finitely many primes sum to at most the average over the embeddings of the slope " +
		"times n times M plus the masses times the changes of its geometric value under the shifts, " +
		"when M bounds on the torus half the logarithm of the number of assignments plus the average, " +
		"under the law, of bounds for the logarithms of the norms of the terms of the assignments.",
	Deps: []registry.EntryLike{
		gauss_extension.GaussHeightInequality,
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
			"∀β:((complex → complex) → (num → num) → (num → complex) → real). " +
			"∀M:((complex → complex) → real). " +
			"∀r:real. " +
			"∀n:num. " +
			"∀q:((num → num) → num).",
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
			"0 < C.legs",
			"finite(F) ∧ (∀p:num. p ∈ F ⇒ nat_prime(p))",
			"∀σ:(complex → complex). ∀i:num. σ ∈ nf_embeddings(K) ∧ i < k(σ) ⇒ &0 ≤ c(σ, i)",
			"&0 < r",
			"0 < n",
			"∀y:(num → num). y ∉ cone_assignments(C) ⇒ q(y) = 0",
			"nat_sum(cone_assignments(C), q) = n",
			"∀σ:(complex → complex). ∀y:(num → num). ∀x:(num → complex). " +
				"    σ ∈ nf_embeddings(K) ∧ " +
				"    y ∈ cone_assignments(C) ∧ " +
				"    (∀j:num. " +
				"        j < d ⇒ |x(j)| = exp(real_sum({i:num | i < k(σ)}, λi:num. c(σ, i) * s(σ, i, j)) / t)) ⇒ " +
				"    tensor_arch_norm({C.site(j) | j | j < C.legs}, " +
				"        site_entry_map(polynomial_algebra_eval(field_ring(K), complex_ring, σ, x), " +
				"            site_group(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), " +
				"                C.body(y), " +
				"                C.site)), " +
				"        λa:complex. a) ≤ " +
				"    exp(β(σ, y, x))",
			"∀σ:(complex → complex). ∀x:(num → complex). " +
				"    σ ∈ nf_embeddings(K) ∧ " +
				"    (∀j:num. " +
				"        j < d ⇒ |x(j)| = exp(real_sum({i:num | i < k(σ)}, λi:num. c(σ, i) * s(σ, i, j)) / t)) ⇒ " +
				"    log(&card(cone_assignments(C))) / &2 + " +
				"    real_sum(cone_assignments(C), λy:(num → num). &q(y) * β(σ, y, x)) / &n ≤ " +
				"    M(σ)",
		},
		Conclusion: "real_sum(F, " +
			"    λp:num. " +
			"        price_system_mean(H, " +
			"            t, " +
			"            p, " +
			"            μ(p), " +
			"            λz:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"                gauss_extension(K, d, H, w, «block») - " +
			"                gauss_extension(K, d, snd(z), w, «block»))) ≤ " +
			"real_sum(nf_embeddings(K), " +
			"    λσ:(complex → complex). " +
			"        t * (&n * M(σ)) + " +
			"        real_sum({i:num | i < k(σ)}, " +
			"            λi:num. " +
			"                c(σ, i) * " +
			"                (gauss_extension(K, d, H, λj:num. w(j) + s(σ, i, j), «block») - " +
			"                    gauss_extension(K, d, H, w, «block»)))) / " +
			"&nf_degree(K)",
		Abbrev: Abbrev{
			{Name: "block", Text: "site_entry_map(polynomial_fraction(K, d), " +
				"    empirical_block(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), C, r, n, q))"},
		},
	},
		"The block is a nonzero polynomial tensor with algebraic integer coefficients on the sites of "+
			"the legs and the rear points. Its words have disjoint supports, the rear taps recording the "+
			"word, so the square of its norm in an embedding at a point of the torus is the sum over the "+
			"words of the products of the squares of the norms of their terms: at most A^n words, each "+
			"with a product at most the exponential of twice the sum of q(y) times the bound of y. The "+
			"norm is therefore at most exp(n · M), and GaussHeightInequality applies to this one tensor."),
})}

var EmpiricalHeightBound = empiricalHeightBoundThm{family.Add(registry.ProofEntry{
	Name: "EmpiricalHeightBound",
	Key:  "prop_480abaa328d3e600",
	Reading: "The empirical height bound. For a context with finite legs whose terms have " +
		"polynomial entries with algebraic integer coefficients, the height inequality with weight " +
		"shifts holds for cone values with a norm bound that is averaged over the assignments before " +
		"the supremum over the torus is taken: M bounds half the logarithm of the number of " +
		"assignments plus the supremum over the torus of the mean, over all assignments, of bounded " +
		"bounds for the logarithms of the norms of their terms. No maximum over the assignments enters.",
	Deps: []registry.EntryLike{
		EmpiricalProjectionNear,
		EmpiricalEntropyDeficit,
		EmpiricalProjectionHeight,
		gauss_extension.GaussConeHeightInequality,
		gauss_extension.GaussConeDomination,
		gauss_extension.GaussConeIntegrable,
		cone_value.ConeValueLimit,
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
			"∀β:((complex → complex) → (num → num) → (num → complex) → real). " +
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
			"0 < C.legs",
			"finite(F) ∧ (∀p:num. p ∈ F ⇒ nat_prime(p))",
			"∀σ:(complex → complex). ∀i:num. σ ∈ nf_embeddings(K) ∧ i < k(σ) ⇒ &0 ≤ c(σ, i)",
			"∀σ:(complex → complex). ∀y:(num → num). ∀x:(num → complex). " +
				"    σ ∈ nf_embeddings(K) ∧ " +
				"    y ∈ cone_assignments(C) ∧ " +
				"    (∀j:num. " +
				"        j < d ⇒ |x(j)| = exp(real_sum({i:num | i < k(σ)}, λi:num. c(σ, i) * s(σ, i, j)) / t)) ⇒ " +
				"    tensor_arch_norm({C.site(j) | j | j < C.legs}, " +
				"        site_entry_map(polynomial_algebra_eval(field_ring(K), complex_ring, σ, x), " +
				"            site_group(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), " +
				"                C.body(y), " +
				"                C.site)), " +
				"        λa:complex. a) ≤ " +
				"    exp(β(σ, y, x))",
			"∃B:real. ∀σ:(complex → complex). ∀y:(num → num). ∀x:(num → complex). " +
				"    σ ∈ nf_embeddings(K) ∧ " +
				"    y ∈ cone_assignments(C) ∧ " +
				"    (∀j:num. " +
				"        j < d ⇒ |x(j)| = exp(real_sum({i:num | i < k(σ)}, λi:num. c(σ, i) * s(σ, i, j)) / t)) ⇒ " +
				"    |β(σ, y, x)| ≤ B",
			"∀σ:(complex → complex). ∀x:(num → complex). " +
				"    σ ∈ nf_embeddings(K) ∧ " +
				"    (∀j:num. " +
				"        j < d ⇒ |x(j)| = exp(real_sum({i:num | i < k(σ)}, λi:num. c(σ, i) * s(σ, i, j)) / t)) ⇒ " +
				"    log(&card(cone_assignments(C))) / &2 + " +
				"    real_sum(cone_assignments(C), λy:(num → num). β(σ, y, x)) / &card(cone_assignments(C)) ≤ " +
				"    M(σ)",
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
	},
		"With one assignment this is GaussConeHeightInequality. Otherwise fix a radius R and take n so "+
			"large that, by EmpiricalProjectionNear, the block of some law keeps the geometric value for "+
			"each copy within 1 / R; the law is chosen by the unshifted geometric functional and serves "+
			"every place. By EmpiricalEntropyDeficit its entropy deficit is at most a constant over R, so "+
			"the laws tend to the uniform one and, the bounds being bounded on the tori, the norm bounds "+
			"of EmpiricalProjectionHeight tend to M. Divide that inequality by n. The value of the block "+
			"for each copy is at most the unrestricted value for every functional, which only weakens the "+
			"inequality where the local values and the shifted values enter, and the unshifted geometric "+
			"value of the block may be replaced by the unrestricted one at an error of the total mass over "+
			"R. Let R grow: the rear references cancel in every difference, the right side converges, and "+
			"Fatou's lemma for the nonnegative unrestricted losses gives the limit."),
})}

var PowerPenaltyTransfer = powerPenaltyTransferThm{family.Add(registry.ProofEntry{
	Name: "PowerPenaltyTransfer",
	Key:  "prop_844acf7e9a48e827",
	Reading: "In a rescaled limit system let a value of a finite context, tapped at the depth d " +
		"at no cost, have the first b² powers of its lift sent to a higher depth with a multiplier " +
		"of valuation A / b, and let a nondecreasing penalty that vanishes at zero put the valuation " +
		"f(k / b) on the power k. The loss of cone value from the penalty is, in the limit, at most " +
		"the loss the same penalty causes on the query of a fresh variable between the two depths.",
	Deps: []registry.EntryLike{
		tensor_window.RescaledSystemOn,
		tensor_window.WindowSystemLimit,
		tensor_window.WindowQueryProbe,
		tensor_window.WindowResidueRing,
		power_query.PowerSendExtension,
		power_query.PowerSendTruncation,
		power_query.PowerQueryLinearChange,
		power_query.PowerQueryCorrectionCost,
		cone_value.ConeValueProduct,
		cone_value.ConeValueReindex,
		cone_value.ConeValueRestriction,
		probe_limit.UltraIterateClass,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀τ:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀x:(prod(num, D) → (num → num) → num). " +
			"∀g:(prod(num, D) → (num → num) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀u:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀c:(prod(num, D) → num → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀d t A:real. " +
			"∀f:(real → real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, τ, V, Z)",
			"window_context(rescaled_system(V, Z), C)",
			"{z:prod(num, D) | " +
				"    ∀y:(num → num). ∀j:num. y ∈ cone_assignments(C(z)) ⇒ finite(C(z).body(y).labels(j))} ∈ " +
				"rescaled_system(V, Z).filter",
			"fst(I) < snd(I)",
			"window_value(rescaled_system(V, Z), C, I, x)",
			"window_lifts(rescaled_system(V, Z), C, g, x)",
			"window_supplied(rescaled_system(V, Z), C, window_tap(rescaled_system(V, Z), I, depth_site(d)), x)",
			"d < t",
			"&0 < A",
			"rescaled_multiplier(rescaled_system(V, Z), u, A)",
			"f(&0) = &0",
			"∀y₁ y₂:real. &0 ≤ y₁ ∧ y₁ ≤ y₂ ⇒ f(y₁) ≤ f(y₂)",
			"{z:prod(num, D) | " +
				"    ∀k:num. " +
				"        c(z, k) ∈ window_field(rescaled_system(V, Z), z).carrier ∧ " +
				"        c(z, k) ≠ window_field(rescaled_system(V, Z), z).zero ∧ " +
				"        window_valuation(rescaled_system(V, Z), z, c(z, k)) = -f(&k / &fst(z))} ∈ " +
				"rescaled_system(V, Z).filter",
		},
		Conclusion: "ultra_below(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        penalty_loss(window_field(rescaled_system(V, Z), z), " +
			"            window_price(rescaled_system(V, Z), z), " +
			"            power_send_first(window_field(rescaled_system(V, Z), z), " +
			"                C(z), " +
			"                g(z), " +
			"                u(z), " +
			"                depth_site(t), " +
			"                fst(z) ^ 2), " +
			"            C(z).legs, " +
			"            c(z)), " +
			"    λz:prod(num, D). " +
			"        penalty_loss(window_field(rescaled_system(V, Z), z), " +
			"            window_price(rescaled_system(V, Z), z), " +
			"            window_query(rescaled_system(V, Z), I, u, depth_site(d), depth_site(t), z).context, " +
			"            1, " +
			"            c(z)))",
	},
		"Fix b and an inner index, keep the tap of the value at d in both contexts, and extend the "+
			"penalized leg to all powers by sending the powers of the b²-th power, at a cost that tends "+
			"to zero with 1 / b, the quotients of the penalties being integral by monotonicity. Beside "+
			"the penalized context put the query of a fresh variable y, and for a unit r of the number "+
			"field reindex y as r · y plus the value: an integral substitution at d turns the powers of "+
			"the query into those of r · X′ + Z. The binomial formula writes the penalized power i of X′ "+
			"times a power below b² of r · X′ + Z through the penalized powers of Z of index at most i, "+
			"with integral multipliers. The result is a polynomial in r of degree below b² whose value "+
			"at zero is the unpenalized context beside the penalized query. Interpolate a tensor power "+
			"at units 1 + π · l, π a root of p of high order, whose differences have small valuation, so "+
			"that the denominators cost little for each copy, and let the power, the radius, the "+
			"precision and the order of the root grow. Additivity on the two factors gives the claim."),
})}

var DegreeBlockNearValue = degreeBlockNearValueThm{family.Add(registry.ProofEntry{
	Name: "DegreeBlockNearValue",
	Key:  "prop_253647aa9182ab56",
	Reading: "Take n ports of a power query side by side. The block of each total degree " +
		"on the n power legs is a context whose value at a radius is at most n times that of " +
		"the query, and at a fixed radius, for every large n, the block of some total degree " +
		"keeps n times the value of the query up to an error that is small for each copy.",
	Deps: []registry.EntryLike{
		power_query.PowerQueryProbe,
		cone_value.ConeValueProduct,
		cone_value.ConeValueRestriction,
		cone_value.ConeTruncationLevels,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀τ:(num → A). " +
			"∀u η:A. " +
			"∀a b:(num → real). " +
			"∀r e:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"power_lift_on(K, ν, X, η, τ)",
			"&0 < r",
			"&0 < e",
		},
		Conclusion: "(∀n m:num. " +
			"    0 < n ⇒ " +
			"    cone_context_on(K, ν, «block»(n, m)) ∧ " +
			"    cone_rear_value(K, p, «block»(n, m), r) ≤ &n * cone_rear_value(K, p, «query», r)) ∧ " +
			"(∃n₀:num. ∀n:num. " +
			"    n₀ ≤ n ⇒ " +
			"    ∃m:num. " +
			"        &n * (cone_rear_value(K, p, «query», r) - e) ≤ cone_rear_value(K, p, «block»(n, m), r))",
		Abbrev: Abbrev{
			{Name: "query", Text: "power_query(K, X, I, τ, u, η, a, b).context"},
			{Name: "block", Text: "λn:num. λm:num. " +
				"    degree_block(K, " +
				"        power_query_ports(K, X, I, τ, u, η, a, b, n), " +
				"        {3 * j + 1 | j:num | j < n}, " +
				"        m)"},
		},
	},
		"The entry of the first port at the power index m and the coefficient index m, times the "+
			"entries (0, 0) of the others, is a nonzero entry of the block at every assignment, and the "+
			"taps and the decay are those of the ports. A block is a coordinate projection of the "+
			"ports, whose value at a radius is n times that of the query. For the last claim cut the "+
			"query at a level L that keeps its value at the radius up to a third of e. The n-th power "+
			"of the cut is the sum of its blocks of at most n · L + 1 total degrees, so by the law of "+
			"the soft maximum one of them has the value of the power up to the width of the sites times "+
			"log(n · L + 1), and the full block of that degree dominates it, cutting being a projection."),
})}

var DegreeBlockDensity = degreeBlockDensityThm{family.Add(registry.ProofEntry{
	Name: "DegreeBlockDensity",
	Key:  "prop_78a9b6cd2280d89f",
	Reading: "In a local limit system, for n ports of the query between two depths " +
		"at a positive score, the blocks that keep nearly n times the value of the " +
		"query have a total degree for each copy near the degree density of the query: " +
		"the negative of the derivative of its capacity in the score. The closeness " +
		"holds at all large radii on a large set of indices, for every number of copies.",
	Deps: []registry.EntryLike{
		DegreeBlockNearValue,
		momentum_profile.QueryBoseLaw,
		tensor_window.WindowSystemLimit,
		tensor_window.WindowQueryProbe,
		tensor_window.LocalSystemPlace,
		cone_value.ConeValueLimit,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t₀:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀d t s e:real.",
		Hypotheses: []string{
			"local_limit_system(H, p, t₀, S)",
			"fst(I) < snd(I)",
			"d < t",
			"&0 < s",
			"window_multiplier(S, u, s)",
			"&0 < e",
		},
		Conclusion: "∃δ:real. " +
			"    &0 < δ ∧ " +
			"    {i:D | " +
			"        ∃r₀:real. ∀r:real. ∀n m:num. " +
			"            r₀ ≤ r ∧ 0 < n ⇒ " +
			"            &n * " +
			"            (cone_rear_value(window_field(S, i), " +
			"                    window_price(S, i), " +
			"                    window_query(S, I, u, depth_site(d), depth_site(t), i).context, " +
			"                    r) - " +
			"                δ) ≤ " +
			"            cone_rear_value(window_field(S, i), " +
			"                window_price(S, i), " +
			"                degree_block(window_field(S, i), " +
			"                    power_query_ports(window_field(S, i), " +
			"                        window_group(S, i), " +
			"                        I, " +
			"                        S.lift(i), " +
			"                        u(i), " +
			"                        S.modulus(i), " +
			"                        depth_site(d), " +
			"                        depth_site(t), " +
			"                        n), " +
			"                    {3 * j + 1 | j:num | j < n}, " +
			"                    m), " +
			"                r) ⇒ " +
			"            query_degree_density(I, t - d, s) - e ≤ &m / &n ∧ " +
			"            &m / &n ≤ query_degree_density(I, t - d, s) + e} ∈ " +
			"    S.filter",
	},
		"Change the score by σ, multiplying the multiplier by a scalar of valuation σ, a rational "+
			"power of p. Every entry of the block of total degree m is multiplied by the m-th power of "+
			"that scalar, so its value changes by exactly −σ · m, while it stays at most n times the "+
			"value of the changed query. Hence the value of the changed query less that of the query is "+
			"at least −σ · m / n less the loss δ for each copy. As the radius grows these values become "+
			"cone values, whose difference is the difference of the capacities of the two queries up to "+
			"seed values that vanish along the ultrafilter, the fresh port realizing the capacity. "+
			"Taking σ of both signs bounds m / n between two difference quotients of the capacity, which "+
			"tend to the density by dominated convergence, the Bose measure charging no single radius."),
})}

var QueryDegreeDensityLimit = queryDegreeDensityLimitThm{family.Add(registry.ProofEntry{
	Name: "QueryDegreeDensityLimit",
	Key:  "prop_2f435e5fac7f0935",
	Reading: "The capacity of a query of height h on a sector is differentiable in the " +
		"score, with derivative the negative of the degree density. At the score A / b the " +
		"density divided by b tends, as b grows, to h times the angular mass of the sector over A.",
	Deps: []registry.EntryLike{
		momentum_profile.CapacityMeasureDensity,
		bose_measure.BoseMeasure,
		integral_convergence.DominatedConvergence,
	},
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀h A s:real.",
		Hypotheses: []string{
			"fst(I) < snd(I)",
			"&0 < h",
			"&0 < A",
			"&0 < s",
		},
		Conclusion: "real_derivative_at( " +
			"    λσ:real. capacity_integral(I, λξ:(num → real). max(h - σ / ξ(1), &0)), " +
			"    s, " +
			"    -query_degree_density(I, h, s)) ∧ " +
			"(λb:num. query_degree_density(I, h, A / &b) / &b) ⟶ h * sector_width(I, {depth_site(&1)}) / A",
	},
		"The integrand is Lipschitz in the score with the constant 1 / r where r exceeds half the "+
			"score over h and vanishes below, and 1 / r is integrable there for the capacity measure, so "+
			"the derivative passes under the integral; the set of radii where the integrand has a corner "+
			"is null. In the coordinates of slope and radius the capacity measure has a bounded density "+
			"against the angular mass times dr / r that tends to one at the zero momentum. The density "+
			"at the score A / b is the integral of 1 / r over the radii above A / (b · h): rescaling the "+
			"radius by b gives b times the integral of dr / r² over the radii above A / h against a "+
			"density that tends to one boundedly, which is b · h / A times the angular mass in the limit."),
})}

var MonomialActionSpan = monomialActionSpanThm{family.Add(registry.ProofEntry{
	Name: "MonomialActionSpan",
	Key:  "prop_ce621b47da620ec0",
	Reading: "At a price system above p, over a number field that contains a root π of p " +
		"of order e, the integral changes of n variables act on the monomials of each degree " +
		"by isometries, and every matrix unit on the monomials of degree m is a linear " +
		"combination of these actions with coefficients of scalar value at most a constant, " +
		"depending on p alone, times the valuation of p times n · (1 + log(1 + m / n)) + m / e.",
	Deps: []registry.EntryLike{
		gauss_extension.GaussValuationFraction,
		cone_value.LocalPriceFunctional,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num.",
		Hypotheses: []string{
			"nat_prime(p)",
		},
		Conclusion: "∃B:real. " +
			"    &0 < B ∧ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀t:real. " +
			"    ∀z:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"    ∀E:field_ops(complex). " +
			"    ∀d:num. " +
			"    ∀w:(num → real). " +
			"    ∀e:num. " +
			"    ∀π:complex. " +
			"    ∀n m:num. " +
			"        adelic_comparison(H) ∧ " +
			"        &0 < t ∧ " +
			"        z ∈ price_system(H, t, p) ∧ " +
			"        nf_host(E) ∧ " +
			"        0 < e ∧ " +
			"        π ∈ E.carrier ∧ " +
			"        monoid_pow(complex_mul, complex_of_real(&1), π, e) = complex_of_real(&p) ∧ " +
			"        0 < n ⇒ " +
			"        (∀g:(num → num → set(prod((num → num) → complex, (num → num) → complex))). " +
			"            g ∈ " +
			"            integral_changes(E, tensor_valuation_ring(E, fst(z) ∩ E.carrier).carrier, d, n) ⇒ " +
			"            valued_isometry(multivariate_rational_field(E, d), " +
			"                gauss_valuation(E, d, snd(z), w), " +
			"                weak_compositions(n, m), " +
			"                monomial_action(multivariate_rational_field(E, d), n, g))) ∧ " +
			"        matrix_unit_span(multivariate_rational_field(E, d), " +
			"            gauss_valuation(E, d, snd(z), w), " +
			"            weak_compositions(n, m), " +
			"            {monomial_action(multivariate_rational_field(E, d), n, g) | " +
			"                g | " +
			"                g ∈ " +
			"                integral_changes(E, " +
			"                    tensor_valuation_ring(E, fst(z) ∩ E.carrier).carrier, " +
			"                    d, " +
			"                    n)}, " +
			"            B * (t * log(&p)) * (&n * (&1 + log(&1 + &m / &n)) + &m / &e)))",
	},
		"The entries of the action of g are polynomials with integer coefficients in the entries of g, "+
			"and the actions of g and of its inverse are inverse to each other, which is the isometry. For "+
			"exponent vectors α and γ of degree m choose a table of nonnegative integers with row sums α "+
			"and column sums γ and at most 2n nonzero entries, from two partitions of an interval of "+
			"length m. In the action of one plus a matrix of indeterminates the monomial of the table has "+
			"for coefficient the wanted matrix unit times a quotient of factorials, whose valuation is the "+
			"valuation of p times a difference of digit sums in base p over p − 1: at most a multiple of n "+
			"· (1 + log(1 + m / n)) by concavity. Extract the coefficient by divided differences in each "+
			"entry, of orders the entries of the table, at the nodes π times the number whose digits in "+
			"base π are the digits in base p of the index: two nodes differ by a scalar whose valuation is "+
			"that of π times one plus the order at p of the difference of the indices, so the multipliers "+
			"of order h cost at most p / (p − 1) times h times the valuation of π. Every matrix evaluated "+
			"is one plus π times an integral matrix, hence an integral change."),
})}

var DegreeBlockActionCompensated = degreeBlockActionCompensatedThm{family.Add(registry.ProofEntry{
	Name: "DegreeBlockActionCompensated",
	Key:  "prop_80d41a0158885efc",
	Reading: "In a window system take the block of a total degree of n ports of the query between " +
		"two depths, cut above that degree, with its rear taps at a radius. Its labels at the upper " +
		"depth that carry a nonzero coefficient are in bijection with the weak compositions of the " +
		"degree, and the action on them of every integral change of the n copies is compensated, in " +
		"both directions, by integral maps at the lower depth and at the rear points.",
	Deps: []registry.EntryLike{
		tensor_window.WindowSystemLimit,
		tensor_window.WindowResidueRing,
		power_query.PowerQueryProbe,
		power_query.PowerQueryLinearChange,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀d t s:real.",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"d < t",
			"&0 < s",
			"window_multiplier(S, u, s)",
		},
		Conclusion: "{i:D | " +
			"    ∀n m l:num. ∀r:real. " +
			"        0 < n ∧ m < l ∧ -r < d ∧ d < r ∧ -r < t ∧ t < r ⇒ " +
			"        ∃Q:set(num → num). ∃ψ:((num → num) → num → num). " +
			"            finite(Q) ∧ " +
			"            Q ⊆ «cut»(i, n, m, l, r).labels(depth_site(t)) ∧ " +
			"            injective_on(Q, ψ) ∧ " +
			"            image(ψ, Q) = weak_compositions(n, m) ∧ " +
			"            (∀y:((num → real) → num → num). " +
			"                «cut»(i, n, m, l, r).coeff(y) ≠ window_field(S, i).zero ⇒ " +
			"                y(depth_site(t)) ∈ Q) ∧ " +
			"            (∀g:(num → num → set(prod((num → num) → complex, (num → num) → complex))). " +
			"                g ∈ " +
			"                integral_changes(S.base(i), " +
			"                    tensor_valuation_ring(S.base(i), " +
			"                        fst(S.point(i)) ∩ S.base(i).carrier).carrier, " +
			"                    S.variables(i), " +
			"                    n) ⇒ " +
			"                site_compensated(window_field(S, i), " +
			"                    window_valuation(S, i), " +
			"                    {depth_site(d)} ∪ sector_rear_points(I, r), " +
			"                    site_act(field_ring(window_field(S, i)), " +
			"                        {depth_site(t)}, " +
			"                        λv:(num → real). Q, " +
			"                        λv:(num → real). λα:(num → num). λγ:(num → num). " +
			"                            monomial_action(window_field(S, i), n, g, ψ(α), ψ(γ)), " +
			"                        «cut»(i, n, m, l, r)), " +
			"                    «cut»(i, n, m, l, r)) ∧ " +
			"                site_compensated(window_field(S, i), " +
			"                    window_valuation(S, i), " +
			"                    {depth_site(d)} ∪ sector_rear_points(I, r), " +
			"                    «cut»(i, n, m, l, r), " +
			"                    site_act(field_ring(window_field(S, i)), " +
			"                        {depth_site(t)}, " +
			"                        λv:(num → real). Q, " +
			"                        λv:(num → real). λα:(num → num). λγ:(num → num). " +
			"                            monomial_action(window_field(S, i), n, g, ψ(α), ψ(γ)), " +
			"                        «cut»(i, n, m, l, r))))} ∈ " +
			"S.filter",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λi:D. λn:num. λm:num. λl:num. λr:real. " +
				"    cone_backed(window_field(S, i), " +
				"        cone_truncate(window_field(S, i), " +
				"            l, " +
				"            degree_block(window_field(S, i), " +
				"                power_query_ports(window_field(S, i), " +
				"                    window_group(S, i), " +
				"                    I, " +
				"                    S.lift(i), " +
				"                    u(i), " +
				"                    S.modulus(i), " +
				"                    depth_site(d), " +
				"                    depth_site(t), " +
				"                    n), " +
				"                {3 * j + 1 | j:num | j < n}, " +
				"                m)), " +
				"        r)"},
		},
	},
		"The power legs of the n ports sit together at the upper depth, apart from the lower depth "+
			"and from the rear points on the square, and a label there with a nonzero coefficient packs "+
			"n power indices of sum m below the level of the cut. An integral change g reduces to an "+
			"invertible matrix over the ring of the index, so x ↦ g · x permutes the assignments of the "+
			"n ports. Acting by g on the monomials changes the arguments of the powers to the "+
			"multiplier times g applied to the lifts plus the modulus times the error variables. At the "+
			"lower depth substitute for the error variables g⁻¹ applied to them plus the lifts of g · x "+
			"less g applied to the lifts of x, over the modulus, an integral substitution that keeps "+
			"the total error degree at most m and so stays below the cut, and rename the taps there and "+
			"at the rear points, each of which records all n ports. The result is the block again, "+
			"reindexed. The change g⁻¹ gives the other direction, the maps commuting with the action."),
})}

var SiteDeterminantBound = siteDeterminantBoundThm{family.Add(registry.ProofEntry{
	Name: "SiteDeterminantBound",
	Key:  "prop_4c8e606de831cec8",
	Reading: "The determinant lower bound, for a nonzero tensor over the rational functions under " +
		"the Gauss extension of a functional of the comparison. Suppose that at distinguished sites a " +
		"set of tuples of isometries acts with compensation at the other sites, and that at each " +
		"distinguished site the matrix units are combinations of its isometries with coefficients of " +
		"scalar value at most a bound. Then a diagonal rescaling at those sites raises the value by " +
		"at least the sum over them of the mean scalar value of its entries less the bound.",
	Deps: []registry.EntryLike{
		gauss_extension.GaussExtensionBound,
		gauss_extension.GaussExtensionAdjoin,
		gauss_extension.GaussExtensionConvex,
		gauss_extension.GaussValuationFraction,
	},
	Build: family.Card(Statement{
		Binders: "∀H p:(site_tensor(complex, num → real) → real). " +
			"∀E:field_ops(complex). " +
			"∀d:num. " +
			"∀w:(num → real). " +
			"∀S J:set(num → real). " +
			"∀Q:((num → real) → set(num → num)). " +
			"∀T:site_tensor(set(prod((num → num) → complex, (num → num) → complex)), num → real). " +
			"∀W:set((num → real) → " +
			"        (num → num) → " +
			"        (num → num) → " +
			"        set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀e:((num → real) → real). " +
			"∀c:((num → real) → (num → num) → set(prod((num → num) → complex, (num → num) → complex))).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"price_system_functional(H, p)",
			"nf_host(E)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(multivariate_rational_field(E, d)), S, T)",
			"site_nonzero(field_ring(multivariate_rational_field(E, d)), T)",
			"J ⊆ S",
			"∀s:(num → real). s ∈ J ⇒ Q(s) ⊆ T.labels(s)",
			"∀y:((num → real) → num → num). ∀s:(num → real). " +
				"    T.coeff(y) ≠ multivariate_rational_field(E, d).zero ∧ s ∈ J ⇒ y(s) ∈ Q(s)",
			"∀U:((num → real) → " +
				"        (num → num) → " +
				"        (num → num) → " +
				"        set(prod((num → num) → complex, (num → num) → complex))). " +
				"    U ∈ W ⇒ " +
				"    (∀s:(num → real). " +
				"        s ∈ J ⇒ valued_isometry(multivariate_rational_field(E, d), «ν», Q(s), U(s))) ∧ " +
				"    site_compensated(multivariate_rational_field(E, d), " +
				"        «ν», " +
				"        S ∖ J, " +
				"        site_act(field_ring(multivariate_rational_field(E, d)), J, Q, U, T), " +
				"        T) ∧ " +
				"    site_compensated(multivariate_rational_field(E, d), " +
				"        «ν», " +
				"        S ∖ J, " +
				"        T, " +
				"        site_act(field_ring(multivariate_rational_field(E, d)), J, Q, U, T))",
			"∀s:(num → real). " +
				"    s ∈ J ⇒ " +
				"    matrix_unit_span(multivariate_rational_field(E, d), «ν», Q(s), {U(s) | U | U ∈ W}, e(s))",
			"∀s:(num → real). ∀a:(num → num). " +
				"    s ∈ J ∧ a ∈ Q(s) ⇒ " +
				"    c(s, a) ∈ multivariate_rational_field(E, d).carrier ∧ " +
				"    c(s, a) ≠ multivariate_rational_field(E, d).zero",
		},
		Conclusion: "real_sum(J, " +
			"    λs:(num → real). real_sum(Q(s), λa:(num → num). «ν»(c(s, a))) / &card(Q(s)) - e(s)) ≤ " +
			"gauss_extension(E, " +
			"    d, " +
			"    p, " +
			"    w, " +
			"    site_act(field_ring(multivariate_rational_field(E, d)), " +
			"        J, " +
			"        Q, " +
			"        λs:(num → real). λa:(num → num). λb:(num → num). " +
			"            COND(a = b, c(s, a), multivariate_rational_field(E, d).zero), " +
			"        T)) - " +
			"gauss_extension(E, d, p, w, T)",
		Abbrev: Abbrev{
			{Name: "ν", Text: "gauss_valuation(E, d, p, w)"},
		},
	},
		"Adjoin formal variables of all the real weights the argument needs: the values of the tensors "+
			"at hand do not change, and compensation at the other sites makes the value of any tuple of "+
			"matrices applied at the distinguished sites invariant under each tuple of the set, over the "+
			"larger field too. Diagonalize a matrix by isometries on both sides; the values of the "+
			"diagonal are its log singular values, and let f be the sum of their squares. For two tuples a "+
			"midpoint, formed by row scalings of half the values, has the mean determinant values, a "+
			"tensor value at most the mean, by convexity of the Gauss extension in the weights of fresh "+
			"row variables, and f at most the mean less a quarter of f of the quotient. Among the tuples "+
			"with the determinant values of the rescaling and no larger tensor value take one nearly "+
			"minimizing f: its conjugates of the isometries of the set are then nearly integral, so by the "+
			"span its conjugates of all matrix units have entries of value at most the bound, which bounds "+
			"the spread of its log singular values about their mean, the value of the determinant over the "+
			"dimension. The inverse of that tuple carries its tensor back to the given one."),
})}

var PenaltyMonomialAverage = penaltyMonomialAverageThm{family.Add(registry.ProofEntry{
	Name: "PenaltyMonomialAverage",
	Key:  "prop_993ad35b7a24a319",
	Reading: "In a local limit system, with a root of p of order e in the number field of the " +
		"index, n times the value at a radius of the query with an integral penalty on its power leg is " +
		"at least the value of the block of total degree m of the n ports, less n times the mean of the " +
		"valuation of the penalty at the first part of a weak composition of m into n parts, less a " +
		"constant, depending on p alone, times the valuation of p times n · (1 + log(1 + m / n)) + m / e.",
	Deps: []registry.EntryLike{
		MonomialActionSpan,
		DegreeBlockActionCompensated,
		SiteDeterminantBound,
		DegreeBlockNearValue,
		tensor_window.LocalSystemPlace,
		cone_value.ConeValueProduct,
		cone_value.ConeValueRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num.",
		Hypotheses: []string{
			"nat_prime(p)",
		},
		Conclusion: "∃B:real. " +
			"    &0 < B ∧ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀t₀:real. " +
			"    ∀S:window_system(D). " +
			"    ∀I:prod(real, real). " +
			"    ∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"    ∀c:(D → num → set(prod((num → num) → complex, (num → num) → complex))). " +
			"    ∀d t s:real. " +
			"        local_limit_system(H, p, t₀, S) ∧ " +
			"        fst(I) < snd(I) ∧ " +
			"        d < t ∧ " +
			"        &0 < s ∧ " +
			"        window_multiplier(S, u, s) ∧ " +
			"        {i:D | " +
			"            ∀k:num. " +
			"                c(i, k) ∈ window_field(S, i).carrier ∧ " +
			"                c(i, k) ≠ window_field(S, i).zero ∧ " +
			"                window_valuation(S, i, c(i, k)) ≤ &0} ∈ " +
			"        S.filter ⇒ " +
			"        {i:D | " +
			"            ∀e n m:num. ∀π:complex. ∀r:real. " +
			"                0 < e ∧ " +
			"                π ∈ S.base(i).carrier ∧ " +
			"                monoid_pow(complex_mul, complex_of_real(&1), π, e) = complex_of_real(&p) ∧ " +
			"                0 < n ∧ " +
			"                -r < d ∧ " +
			"                d < r ∧ " +
			"                -r < t ∧ " +
			"                t < r ⇒ " +
			"                cone_rear_value(window_field(S, i), " +
			"                    window_price(S, i), " +
			"                    degree_block(window_field(S, i), " +
			"                        power_query_ports(window_field(S, i), " +
			"                            window_group(S, i), " +
			"                            I, " +
			"                            S.lift(i), " +
			"                            u(i), " +
			"                            S.modulus(i), " +
			"                            depth_site(d), " +
			"                            depth_site(t), " +
			"                            n), " +
			"                        {3 * j + 1 | j:num | j < n}, " +
			"                        m), " +
			"                    r) - " +
			"                &n * composition_mean(n, m, λk:num. -window_valuation(S, i, c(i, k))) - " +
			"                B * (t₀ * log(&p)) * (&n * (&1 + log(&1 + &m / &n)) + &m / &e) ≤ " +
			"                &n * " +
			"                cone_rear_value(window_field(S, i), " +
			"                    window_price(S, i), " +
			"                    penalty_scale(window_field(S, i), " +
			"                        window_query(S, I, u, depth_site(d), depth_site(t), i).context, " +
			"                        1, " +
			"                        c(i)), " +
			"                    r)} ∈ " +
			"        S.filter)",
	},
		"The n ports of the penalized query have n times its value at the radius and dominate their "+
			"block of total degree m, which is the block of the unpenalized ports with the power legs "+
			"rescaled, at the composition (k₁, …, k_n), by the product of the penalties of its parts. "+
			"Cut above m and read with the rear taps, this is a diagonal rescaling at the upper depth "+
			"of a tensor whose labels there are the weak compositions. DegreeBlockActionCompensated and "+
			"MonomialActionSpan give the two hypotheses of SiteDeterminantBound for the actions of the "+
			"integral changes, the valuation of p being the scale times log p. The sum of the scalar "+
			"values of the diagonal over the compositions, divided by their number, is by the symmetry "+
			"of the parts minus n times the mean of the valuation of the penalty at the first part."),
})}

var CompositionFirstPartTail = compositionFirstPartTailThm{family.Add(registry.ProofEntry{
	Name: "CompositionFirstPartTail",
	Key:  "prop_bd6d266bd541040c",
	Reading: "The weak compositions of m into n ≥ 1 parts number binomial(m + n − 1, n − 1), " +
		"and those whose first part is at least h ≤ m number binomial(m − h + n − 1, n − 1). So " +
		"the first part of a composition chosen uniformly is at least h with probability at most " +
		"(m / (m + n − 1))^h: a geometric tail, uniform in the number of parts and the total.",
	Build: family.Card(Statement{
		Binders: "∀n m h:num.",
		Hypotheses: []string{
			"0 < n",
			"h ≤ m",
		},
		Conclusion: "card(weak_compositions(n, m)) = binomial(m + n - 1, n - 1) ∧ " +
			"card({k:num → num | k ∈ weak_compositions(n, m) ∧ h ≤ k(0)}) = binomial(m - h + n - 1, n - 1) ∧ " +
			"binomial(m - h + n - 1, n - 1) * (m + n - 1) ^ h ≤ binomial(m + n - 1, n - 1) * m ^ h",
	},
		"A weak composition of m into n parts is a row of m stars and n − 1 bars. Subtracting h from "+
			"the first part is a bijection from the compositions of m with first part at least h onto "+
			"the compositions of m − h. The quotient of the two binomial coefficients is the product, "+
			"over j < h, of (m − j) / (m + n − 1 − j), and each factor is at most m / (m + n − 1)."),
})}

var CompositionMeanGeometric = compositionMeanGeometricThm{family.Add(registry.ProofEntry{
	Name: "CompositionMeanGeometric",
	Key:  "prop_97a9c340e607e899",
	Reading: "As the number n of parts grows and the total over n tends to a > 0, the mean " +
		"of a function of at most polynomial growth at the first part of a uniform weak " +
		"composition tends to its mean under the geometric law of mean a, whose series converges.",
	Deps: []registry.EntryLike{
		CompositionFirstPartTail,
	},
	Build: family.Card(Statement{
		Binders: "∀a:real. ∀h:(num → real). ∀e:real.",
		Hypotheses: []string{
			"&0 < a",
			"∃B:real. ∃j:num. ∀k:num. |h(k)| ≤ B * (&1 + &k) ^ j",
			"&0 < e",
		},
		Conclusion: "real_sums(λk:num. h(k) * (a / (&1 + a)) ^ k / (&1 + a), geometric_law_mean(a, h)) ∧ " +
			"(∃δ:real. ∃l:num. " +
			"    &0 < δ ∧ " +
			"    (∀n m:num. " +
			"        l ≤ n ∧ |&m / &n - a| ≤ δ ⇒ |composition_mean(n, m, h) - geometric_law_mean(a, h)| ≤ e))",
	},
		"By CompositionFirstPartTail the first part is at least k with probability binomial(m − k + "+
			"n − 1, n − 1) / binomial(m + n − 1, n − 1), a product of k factors each tending to a / (1 "+
			"+ a) when n grows and m / n tends to a; so the law of the first part tends to the "+
			"geometric law at every k. The same tail is at most (m / (m + n − 1))^k, and m / (m + n − "+
			"1) stays below a number less than one when m / n stays near a and n is large, so the terms "+
			"of the means are dominated by a summable sequence, the function growing polynomially."),
})}

var GeometricMeanExponential = geometricMeanExponentialThm{family.Add(registry.ProofEntry{
	Name: "GeometricMeanExponential",
	Key:  "prop_fb9728705f741dd1",
	Reading: "Let geometric laws have means a(b) with a(b) / b tending to m > 0. For a function " +
		"on the half line that is continuous and of at most polynomial growth, the means of its " +
		"values at the variable divided by b tend to its mean at m times an exponential variable of " +
		"mean one. The tails of the geometric laws are bounded by exponentials, uniformly in b.",
	Build: family.Card(Statement{
		Binders: "∀f:(real → real). ∀a:(num → real). ∀m:real.",
		Hypotheses: []string{
			"real_continuous_on({y:real | &0 ≤ y}, f)",
			"∃B:real. ∃j:num. ∀y:real. &0 ≤ y ⇒ |f(y)| ≤ B * (&1 + y) ^ j",
			"&0 < m",
			"∀b:num. &0 < a(b)",
			"(λb:num. a(b) / &b) ⟶ m",
		},
		Conclusion: "(λb:num. geometric_law_mean(a(b), λk:num. f(&k / &b))) ⟶ " +
			"exponential_law_mean(λy:real. f(m * y)) ∧ " +
			"(∀b k:num. (a(b) / (&1 + a(b))) ^ k ≤ exp(-(&k / (&1 + a(b)))))",
	},
		"The geometric variable G of mean a is at least k with probability (a / (1 + a))^k, which is "+
			"exp(−k · log(1 + 1 / a)) and at most exp(−k / (1 + a)), since log(1 + x) ≥ x / (1 + x). So "+
			"G / b exceeds y with probability (1 + 1 / a(b)) to the power −⌊b · y⌋ − 1, which tends to "+
			"exp(−y / m), and at most exp(−b · y / (1 + a(b))), where (1 + a(b)) / b is bounded. The "+
			"laws of G / b therefore converge to that of m times the exponential variable with a uniform "+
			"exponential tail, and the means of a continuous function of polynomial growth converge."),
})}

var PenaltyMeanSecondMoment = penaltyMeanSecondMomentThm{family.Add(registry.ProofEntry{
	Name: "PenaltyMeanSecondMoment",
	Key:  "prop_8624192e6bee4e08",
	Reading: "The penalty function of a marker with the mean degree m₀ and a constant c₀ ≥ 0 " +
		"vanishes at zero, is continuous and nondecreasing on the half line, and is at most τ² / (2 · " +
		"m₀) + c₀ · τ. Hence its mean at m times an exponential variable of mean one is at most m² / m₀ " +
		"+ c₀ · m, the second moment of the variable being two; and with the small weight v the loss " +
		"bound v times that mean, amplified by the mass κ / v, stays at most κ · (m² / m₀ + c₀ · m).",
	Build: family.Card(Statement{
		Binders: "∀m₀ c₀ m v κ:real.",
		Hypotheses: []string{
			"&0 < m₀",
			"&0 ≤ c₀",
			"&0 < m",
			"&0 < v",
			"&0 ≤ κ",
		},
		Conclusion: "penalty_profile(m₀, c₀, &0) = &0 ∧ " +
			"real_continuous_on({y:real | &0 ≤ y}, penalty_profile(m₀, c₀)) ∧ " +
			"(∀y₁ y₂:real. &0 ≤ y₁ ∧ y₁ ≤ y₂ ⇒ penalty_profile(m₀, c₀, y₁) ≤ penalty_profile(m₀, c₀, y₂)) ∧ " +
			"(∀y:real. &0 ≤ y ⇒ penalty_profile(m₀, c₀, y) ≤ y ^ 2 / (&2 * m₀) + c₀ * y) ∧ " +
			"exponential_law_mean(λy:real. penalty_profile(m₀, c₀, m * y)) ≤ m ^ 2 / m₀ + c₀ * m ∧ " +
			"κ / v * exponential_law_mean(λy:real. v * penalty_profile(m₀, c₀, m * y)) ≤ " +
			"κ * (m ^ 2 / m₀ + c₀ * m)",
	},
		"The function τ · (log(τ / m₀) / 2 + c₀) tends to zero at zero, is negative below m₀ · "+
			"exp(−2 · c₀) and has derivative at least one half above it, so its positive part is "+
			"continuous and nondecreasing. Since log x ≤ x the function is at most τ² / (2 · m₀) + c₀ · "+
			"τ, which is nonnegative. Integrate against exp(−y): the exponential variable has mean one "+
			"and second moment two. The weight v leaves the integral as a factor that κ / v cancels."),
})}

var PowerPenaltyLoss = powerPenaltyLossThm{family.Add(registry.ProofEntry{
	Name: "PowerPenaltyLoss",
	Key:  "prop_ff78a09b6324714d",
	Reading: "The loss from a power penalty. In a rescaled limit system let a value of sector " +
		"type I of a finite context, tapped at the depth d at no cost, have the first b² powers " +
		"of its lift sent to the depth t > d with a multiplier of valuation A / b, and let the " +
		"power k carry a penalty of valuation f(k / b), f continuous, nondecreasing, zero at zero " +
		"and of at most polynomial growth. In the limit the cone value decreases by at most the " +
		"mean of f at m times an exponential variable of mean one, m = (t − d) · ω(I) / A.",
	Deps: []registry.EntryLike{
		PowerPenaltyTransfer,
		DegreeBlockNearValue,
		DegreeBlockDensity,
		QueryDegreeDensityLimit,
		PenaltyMonomialAverage,
		CompositionMeanGeometric,
		GeometricMeanExponential,
		tensor_window.RescaledSystemOn,
		cone_value.ConeValueLimit,
		probe_limit.UltraIterateClass,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀τ:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀x:(prod(num, D) → (num → num) → num). " +
			"∀g:(prod(num, D) → (num → num) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀u:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀c:(prod(num, D) → num → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀d t A:real. " +
			"∀f:(real → real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, τ, V, Z)",
			"window_context(rescaled_system(V, Z), C)",
			"{z:prod(num, D) | " +
				"    ∀y:(num → num). ∀j:num. y ∈ cone_assignments(C(z)) ⇒ finite(C(z).body(y).labels(j))} ∈ " +
				"rescaled_system(V, Z).filter",
			"fst(I) < snd(I)",
			"window_value(rescaled_system(V, Z), C, I, x)",
			"window_lifts(rescaled_system(V, Z), C, g, x)",
			"window_supplied(rescaled_system(V, Z), C, window_tap(rescaled_system(V, Z), I, depth_site(d)), x)",
			"d < t",
			"&0 < A",
			"rescaled_multiplier(rescaled_system(V, Z), u, A)",
			"f(&0) = &0",
			"∀y₁ y₂:real. &0 ≤ y₁ ∧ y₁ ≤ y₂ ⇒ f(y₁) ≤ f(y₂)",
			"real_continuous_on({y:real | &0 ≤ y}, f)",
			"∃B:real. ∃j:num. ∀y:real. &0 ≤ y ⇒ f(y) ≤ B * (&1 + y) ^ j",
			"{z:prod(num, D) | " +
				"    ∀k:num. " +
				"        c(z, k) ∈ window_field(rescaled_system(V, Z), z).carrier ∧ " +
				"        c(z, k) ≠ window_field(rescaled_system(V, Z), z).zero ∧ " +
				"        window_valuation(rescaled_system(V, Z), z, c(z, k)) = -f(&k / &fst(z))} ∈ " +
				"rescaled_system(V, Z).filter",
		},
		Conclusion: "ultra_below(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        penalty_loss(window_field(rescaled_system(V, Z), z), " +
			"            window_price(rescaled_system(V, Z), z), " +
			"            power_send_first(window_field(rescaled_system(V, Z), z), " +
			"                C(z), " +
			"                g(z), " +
			"                u(z), " +
			"                depth_site(t), " +
			"                fst(z) ^ 2), " +
			"            C(z).legs, " +
			"            c(z)), " +
			"    λz:prod(num, D). " +
			"        exponential_law_mean(λy:real. f((t - d) * sector_width(I, {depth_site(&1)}) / A * y)))",
	},
		"By PowerPenaltyTransfer it is enough to bound the loss on the query of a fresh variable. "+
			"Fix b. For n copies choose by DegreeBlockNearValue a block of a total degree that keeps the "+
			"value for each copy up to an error that vanishes as n grows; by DegreeBlockDensity its "+
			"degree for each copy tends, in the limits in n, the radius and the precision, to the degree "+
			"density a(b) of the query at the score A / b. PenaltyMonomialAverage, with a root of p of "+
			"order at least b, bounds the loss for each copy by the mean of f(k / b) at the first part "+
			"of a weak composition plus an error of the order of (1 + log b) / b, the valuation of p "+
			"being of the order of 1 / b. By CompositionMeanGeometric that mean tends to the mean under "+
			"the geometric law of mean a(b), by QueryDegreeDensityLimit a(b) / b tends to m, and by "+
			"GeometricMeanExponential the geometric means tend to the mean of f at m times the "+
			"exponential variable. The limits are taken in this order along the iterated ultrafilter."),
})}
