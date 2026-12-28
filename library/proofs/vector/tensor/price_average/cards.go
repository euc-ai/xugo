package price_average

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/measure/radon_representation"
	"github.com/euc-ai/xugo/library/proofs/real/real_cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

var TensorSampleAverage = tensorSampleAverageThm{family.Add(registry.ProofEntry{
	Name: "TensorSampleAverage",
	Key:  "prop_1589e94bdda84cd4",
	Reading: "For finitely many nonzero integral tensors over one number field, a " +
		"finite set of primes and one scale, finitely many admissible families of local " +
		"functionals have average score at least −δ on each of the tensors. The " +
		"families may repeat, so the average is any one with rational weights. No " +
		"single family is asked to score well on every tensor, and the list is not empty.",
	Deps: []registry.EntryLike{
		tensor_functional.LocalJointMotion,
		tensor_local_price.ModularIndexMembership,
		relative_primes.ProductFormula,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀V:set(set(complex)). " +
			"∀t δ:real. " +
			"∀n:num. " +
			"∀S:(num → set(num → real)). " +
			"∀T:(num → site_tensor(complex, num → real)).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"nf_host(K)",
			"finite(V) ∧ (∀P:set(complex). P ∈ V ⇒ nf_prime(K, P))",
			"&0 < t",
			"&0 < δ",
			"∀i:num. " +
				"    i < n ⇒ " +
				"    S(i) ⊆ vec_plane ∧ " +
				"    S(i) ≠ ∅ ∧ " +
				"    site_tensor_on(field_ring(K), S(i), T(i)) ∧ " +
				"    site_nonzero(field_ring(K), T(i)) ∧ " +
				"    site_tensor_on(nf_integers(K), S(i), T(i))",
		},
		Conclusion: "∃m:num. ∃p:(num → set(complex) → site_tensor(complex, num → real) → real). " +
			"    0 < m ∧ " +
			"    (∀j:num. ∀P:set(complex). " +
			"        j < m ∧ P ∈ V ⇒ " +
			"        local_price(K, P, t, p(j, P)) ∧ tensor_local_bound(K, P, t, H, p(j, P))) ∧ " +
			"    (∀i:num. " +
			"        i < n ⇒ " +
			"        -δ ≤ real_sum({j:num | j < m}, λj:num. tensor_score(K, S(i), T(i), H, V, t, p(j))) / &m)",
	},
		"Each tensor is a tensor on the union of the site sets, its only label off its own sites "+
			"being the zero label, so the tests share one site set. For a nonzero vector k of natural "+
			"numbers the comparison at the product of the k(i)-th powers gives one admissible family "+
			"whose scores, additive on products, have k-weighted sum at least zero. The scores are "+
			"bounded, so if the closed convex hull of the score vectors missed the nonnegative orthant, "+
			"the difference of the nearest points would be a nonnegative direction separating them, and "+
			"a rational approximation of it, cleared of denominators, would contradict that sum."),
})}

var PriceSystemDomination = priceSystemDominationThm{family.Add(registry.ProofEntry{
	Name: "PriceSystemDomination",
	Key:  "prop_3bca9cb5149e4040",
	Reading: "At every price system, a nonzero tensor over a number field whose coefficients are " +
		"integral at the place the system induces has local value at most its geometric price. So the " +
		"loss H(T) − π(T) of such a tensor is nonnegative on the whole space, not only almost surely.",
	Deps: []registry.EntryLike{
		tensor_local_price.TensorLocalBoundDef,
		tensor_local_price.TensorPlaceNormDef,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀t:real. " +
			"∀p:num. " +
			"∀z:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real).",
		Hypotheses: []string{
			"&0 < t",
			"z ∈ price_system(H, t, p)",
			"nf_host(K)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(tensor_valuation_ring(K, fst(z) ∩ K.carrier), S, T)",
			"site_nonzero(complex_ring, T)",
		},
		Conclusion: "snd(z)(T) ≤ H(T)",
	},
		"The system's functional is bounded by H's local cost at the prime it "+
			"induces on K, which is H(T) plus t times the logarithm of the place norm "+
			"of T. Every nonzero coefficient of T has nonnegative order at that prime, "+
			"so the place norm lies in (0, 1] and its logarithm is at most zero."),
})}

var PriceSystemCoordinates = priceSystemCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "PriceSystemCoordinates",
	Key:  "prop_83577d8a18b6ab82",
	Reading: "A countable set of tensors separates the functionals of price " +
		"systems. Two systems under a price of the price box, at one positive slope " +
		"and above one prime, that have the same place and the same values on that " +
		"set are equal. The set depends on neither the price, the slope nor the prime.",
	Deps: []registry.EntryLike{
		PriceSystemDomination,
		placed_networks.MoveAlongWire,
		index_placement.GroupProduct,
		index_placement.GroupDiagonal,
		number_field_places.AlgebraicNumbersCountable,
		cardinal.CountableFiniteModifications,
		cardinal.CountableFiniteSubsets,
		real_cardinality.CountableRational,
	},
	Build: family.Card(
		"∃D:set(site_tensor(complex, num → real)). "+
			"    countable(D) ∧ "+
			"    D ⊆ tensor_price_domain ∧ "+
			"    (∀H:(site_tensor(complex, num → real) → real). "+
			"    ∀t:real. "+
			"    ∀p:num. "+
			"    ∀z w:prod(set(complex), site_tensor(complex, num → real) → real). "+
			"        H ∈ tensor_price_box ∧ "+
			"        &0 < t ∧ "+
			"        nat_prime(p) ∧ "+
			"        z ∈ price_system(H, t, p) ∧ "+
			"        w ∈ price_system(H, t, p) ∧ "+
			"        fst(z) = fst(w) ∧ "+
			"        (∀T:site_tensor(complex, num → real). T ∈ D ⇒ snd(z)(T) = snd(w)(T)) ⇒ "+
			"        z = w)",
		"Take the tensors with finitely many sites at rational points, standard labels and coefficients "+
			"in a number field, a countable set. Relabelling a tensor is an integral restriction both ways, "+
			"so a system has one value on a tensor and on its standard form. After clearing denominators by "+
			"a scalar, moving one index along a wire is a restriction with entries 0 and 1, and the wire "+
			"costs a system at most its price, hence at most its length times the logarithm of the number "+
			"of labels. So a system's value is Lipschitz in the positions of the indices, with one constant "+
			"for all systems, and its values at rational positions determine it."),
})}

var PriceSystemCompact = priceSystemCompactThm{family.Add(registry.ProofEntry{
	Name: "PriceSystemCompact",
	Key:  "prop_c6df6ff68857b119",
	Reading: "The price systems above a prime, at a positive slope under a price " +
		"of the price box, form a compact metrizable space with a countable base.",
	Deps: []registry.EntryLike{
		PriceSystemCoordinates,
		number_field_places.AlgebraicNumbersCountable,
		product_topology.Tychonoff,
		compact.CompactFip,
		continuous.CompactHausdorffEmbedding,
		metric_space.CountableProductMetricTopology,
		metric_space.MetrizableSubtopology,
		metric_space.HomeomorphicMetrizable,
		countability.CompactImpLindelof,
		metric_space.MetricLindelofIffSecondCountable,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). ∀t:real. ∀p:num.",
		Hypotheses: []string{
			"H ∈ tensor_price_box",
			"&0 < t",
			"nat_prime(p)",
		},
		Conclusion: "compact_in(price_system_topology(H, t, p), price_system(H, t, p)) ∧ " +
			"metrizable_space(price_system_topology(H, t, p)) ∧ " +
			"second_countable_space(price_system_topology(H, t, p))",
	},
		"The value of a system at a tensor lies in a compact interval, by the lower bound of a "+
			"local price and the bound by H's local cost at the finitely many primes of the tensor's "+
			"field above p. The places above p are a closed set in a product of finite sets. Each "+
			"condition defining a system is closed and reads finitely many coordinates, so Tychonoff "+
			"gives compactness. The places containing a given algebraic number are a finite union of "+
			"generating open sets, and so are those not containing it. So membership of each algebraic "+
			"number, with the values on the countable separating set of tensors, maps the space "+
			"continuously and injectively into a countable product of metric spaces. A continuous "+
			"injection of a compact space into a Hausdorff space is an embedding, so the space is "+
			"metrizable. Being compact it is Lindelöf, and a Lindelöf metric space has a countable base."),
})}

var PriceEvaluationIntegrable = priceEvaluationIntegrableThm{family.Add(registry.ProofEntry{
	Name: "PriceEvaluationIntegrable",
	Key:  "prop_b7f505deafbd4c8e",
	Reading: "Under any finite Borel measure on the price systems above p, the " +
		"value of the system at a fixed tensor is integrable. Nothing is asked of H, t " +
		"or p: the bounds that make the value bounded are part of what a price system is.",
	Deps: []registry.EntryLike{
		borel_space.ContinuousMapBorel,
		relative_primes.ProductFormula,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀t:real. " +
			"∀p:num. " +
			"∀m:(set(prod(set(complex), site_tensor(complex, num → real) → real)) → extended_nonneg_real). " +
			"∀T:site_tensor(complex, num → real).",
		Hypotheses: []string{
			"finite_measure_on(price_system(H, t, p), borel_sets(price_system_topology(H, t, p)), m)",
		},
		Conclusion: "real_integrable(price_system(H, t, p), " +
			"    borel_sets(price_system_topology(H, t, p)), " +
			"    m, " +
			"    λz:prod(set(complex), site_tensor(complex, num → real) → real). snd(z)(T))",
	},
		"Evaluation at T is a coordinate of the product, so it is continuous on the price systems and "+
			"Borel measurable by ContinuousMapBorel. Off the tensors over number fields it is zero. At a "+
			"tensor over a number field it lies between the lower bound of a local price and H's local cost "+
			"at the induced prime, and the place norm of the tensor is one at all but finitely many primes, "+
			"so it is bounded. A bounded measurable function is integrable against a finite measure."),
})}

var TensorPriceLaw = tensorPriceLawThm{family.Add(registry.ProofEntry{
	Name: "TensorPriceLaw",
	Key:  "prop_33336611994f2cb4",
	Reading: "At every slope t > 0 a geometric price of the adelic comparison has a law: " +
		"at each rational prime a countably additive probability on the price systems above " +
		"it, under which the place induced on every number field is distributed by the local " +
		"weights, and the expected losses of every nonzero integral tensor at finitely many " +
		"primes sum to at most t times its archimedean cost. The weights make the primes of an " +
		"extension above a prime of a subfield carry their relative weights. One law serves " +
		"every tensor and field, so the two terms of a difference are read at the same system.",
	Deps: []registry.EntryLike{
		TensorSampleAverage,
		PriceSystemDomination,
		PriceSystemCompact,
		relative_primes.ProductFormula,
		galois_primes.PrimeWeightSum,
		ultrafilter.FilterExtension,
		ultrafilter.CompactLimit,
		radon_representation.PositiveExtension,
		radon_representation.RadonRepresentation,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). ∀t:real.",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"&0 < t",
		},
		Conclusion: "∃μ:(num → " +
			"        set(prod(set(complex), site_tensor(complex, num → real) → real)) → " +
			"        extended_nonneg_real). " +
			"    tensor_price_law(H, t, μ)",
	},
		"Over the finite sets of a number field, rational primes, integral tests and a precision, "+
			"TensorSampleAverage gives a finite list of samples. Draw one uniformly, draw a prime "+
			"above p with its local weight, restrict to subfields, and fill the remaining coordinates "+
			"inside their compact intervals. Along an ultrafilter containing the tails, the means of "+
			"the continuous functions of finitely many coordinates converge. The limit depends only "+
			"on the restriction to the price systems, since every defining condition holds eventually "+
			"on the supports. The place frequencies and the score inequality pass to the limit, the "+
			"weights of the primes above a prime adding up in towers by ProductFormula. Extend the "+
			"limit to all continuous functions by PositiveExtension, dominated by the infimum of the "+
			"means of the upper bounds of that kind, and represent it by RadonRepresentation on the "+
			"space of PriceSystemCompact. The total mass is the mean of the constant one."),
})}

var PriceLawFibreWeights = priceLawFibreWeightsThm{family.Add(registry.ProofEntry{
	Name: "PriceLawFibreWeights",
	Key:  "prop_8546cea1ca570516",
	Reading: "Under a law, a system that induces a prime W of an extension field induces " +
		"the prime of the subfield below W, and given that prime P the prime W has probability " +
		"the ratio of the local weights of W and P. The weights of the primes above P add up " +
		"to the weight of P, so these are the weights of a probability on the fibre.",
	Deps: []registry.EntryLike{
		relative_primes.PrimeAboveContraction,
		relative_primes.ExtensionSubfield,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀t:real. " +
			"∀μ:(num → " +
			"        set(prod(set(complex), site_tensor(complex, num → real) → real)) → " +
			"        extended_nonneg_real). " +
			"∀p:num. " +
			"∀K E:field_ops(complex). " +
			"∀P W:set(complex).",
		Hypotheses: []string{
			"tensor_price_law(H, t, μ)",
			"nat_prime(p)",
			"nf_extension(K, E)",
			"P ∈ nf_above(K, p)",
			"W ∈ nf_fibre(K, E, P)",
		},
		Conclusion: "price_system(H, t, p) ∩ price_place_event(E, W) ⊆ price_place_event(K, P) ∧ " +
			"extended_to_real(μ(p, price_system(H, t, p) ∩ price_place_event(E, W))) = " +
			"nf_weight(E, W) / " +
			"nf_weight(K, P) * " +
			"extended_to_real(μ(p, price_system(H, t, p) ∩ price_place_event(K, P)))",
	},
		"A prime of the extension above P meets the subfield in P, so a place "+
			"inducing W induces P. W contains p, so the law gives its event the weight "+
			"of W, and it gives the event of P the weight of P, which is positive."),
})}

var UltrafilterSequenceMean = ultrafilterSequenceMeanThm{family.Add(registry.ProofEntry{
	Name: "UltrafilterSequenceMean",
	Key:  "prop_6d2b991f8f23ec75",
	Reading: "For measure spaces of one finite positive total mass c indexed by the natural " +
		"numbers, an ultrafilter on the indices and good events whose masses tend to c along it, the " +
		"sequences choosing a point of each good event carry a positive normalized mean on their " +
		"bounded functions. At a pointwise ultralimit of uniformly bounded measurable functions, one " +
		"on each space, the mean is the ultralimit of the integrals divided by c. Every good event " +
		"is nonempty, so the sequences exist, and only uniformly bounded families are read.",
	Deps: []registry.EntryLike{
		ultrafilter.CompactLimit,
		radon_representation.PositiveExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(num)). " +
			"∀Ω:(num → set(A)). " +
			"∀S:(num → set(set(A))). " +
			"∀μ:(num → set(A) → extended_nonneg_real). " +
			"∀G:(num → set(A)). " +
			"∀c:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"&0 < c",
			"∀b:num. measure_on(Ω(b), S(b), μ(b)) ∧ μ(b, Ω(b)) = extended_of_real(c)",
			"∀b:num. G(b) ∈ S(b) ∧ G(b) ≠ ∅",
			"∀e:real. &0 < e ⇒ {b:num | c - e < extended_to_real(μ(b, G(b)))} ∈ U",
		},
		Conclusion: "∃E:(((num → A) → real) → real). " +
			"    test_linear( " +
			"        {F:(num → A) → real | ∃B:real. ∀x:(num → A). (∀b:num. x(b) ∈ G(b)) ⇒ |F(x)| ≤ B}, E) ∧ " +
			"    E(λx:(num → A). &1) = &1 ∧ " +
			"    (∀F:((num → A) → real). " +
			"        (∃B:real. ∀x:(num → A). (∀b:num. x(b) ∈ G(b)) ⇒ |F(x)| ≤ B) ∧ " +
			"        (∀x:(num → A). (∀b:num. x(b) ∈ G(b)) ⇒ &0 ≤ F(x)) ⇒ " +
			"        &0 ≤ E(F)) ∧ " +
			"    (∀f:(num → A → real). ∀F:((num → A) → real). ∀B l:real. " +
			"        (∀b:num. real_measurable(Ω(b), S(b), f(b))) ∧ " +
			"        (∀b:num. ∀y:A. y ∈ Ω(b) ⇒ |f(b, y)| ≤ B) ∧ " +
			"        (∀x:(num → A). " +
			"            (∀b:num. x(b) ∈ G(b)) ⇒ ultra_limit(U, real_topology, λb:num. f(b, x(b)), F(x))) ∧ " +
			"        ultra_limit(U, " +
			"            real_topology, " +
			"            λb:num. measure_integral(Ω(b), S(b), μ(b), f(b)) / c, " +
			"            l) ⇒ " +
			"        E(F) = l)",
	},
		"On the functions that are such ultralimits, set the mean to the ultralimit of the "+
			"normalized integrals, which exists by CompactLimit. If the limit function is nonnegative on "+
			"the sequences, sequences nearly attaining the infima over the good events show that the "+
			"ultralimit of the infima is nonnegative, and the mass off the good events tends to zero, so "+
			"the value is nonnegative. Hence the value does not depend on the representing family, and "+
			"it is linear, positive and one at the constant one. Extend it to all bounded functions by "+
			"PositiveExtension, dominated by the infimum of the values at the upper bounds of that kind."),
})}
