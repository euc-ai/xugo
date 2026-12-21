package galois_double_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/frobenius_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/short_row"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/dirichlet_series"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/registry"
)

var IntegralGeneratorDiscriminant = integralGeneratorDiscriminantThm{family.Add(registry.ProofEntry{
	Name: "IntegralGeneratorDiscriminant",
	Key:  "prop_7aa51656491d4ea8",
	Reading: "Every number field inside ℂ has a nonzero integral element " +
		"whose conjugates are pairwise distinct, so that it generates the " +
		"field: its discriminant is a positive natural number D.",
	Deps: []registry.EntryLike{
		algebraic_closure.PrimitiveElement,
		number_field_places.ClearDenominator,
		number_field_places.NormalizedEmbeddings,
		number_field_places.EmbeddingCount,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "∃α:complex. ∃D:num. " +
			"    α ∈ nf_integers(K).carrier ∧ α ≠ &0 ∧ 0 < D ∧ nf_element_discriminant(K, α) = &D",
	},
		"A number field is separable over the rationals, so it has a primitive element θ, "+
			"nonzero unless the field is the rationals, where 1 serves. Some nonzero natural "+
			"multiple d·θ is integral, and it is still primitive; the embeddings take pairwise "+
			"distinct values at a primitive element. The product of the differences of its "+
			"conjugates over the ordered pairs is therefore nonzero, and up to sign it is the "+
			"discriminant of the minimal polynomial of d·θ, which is monic with integer coefficients."),
})}

var ShiftedMultipleNormBounds = shiftedMultipleNormBoundsThm{family.Add(registry.ProofEntry{
	Name: "ShiftedMultipleNormBounds",
	Key:  "prop_217e37bad1b548b",
	Reading: "For an element α of a number field E of degree e and a real C with C·∣u(α)∣ ≥ 1 at " +
		"every embedding u, the absolute norm of 1 + n·α lies between ∣N(α)∣·(n − C)^e and ∣N(α)∣·(n " +
		"+ C)^e for every natural number n ≥ C. The norms are written as products over the embeddings.",
	Deps: []registry.EntryLike{
		number_field_places.EmbeddingCount,
		number_field_places.EmbeddingsFixRationals,
		complex_abs.AbsMul,
		complex_abs.AbsTriangle,
		complex_abs.AbsTriangleReverse,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀α:complex. ∀C:real. ∀n:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"α ∈ E.carrier",
			"∀u:(complex → complex). u ∈ nf_embeddings(E) ⇒ &1 ≤ C * |u(α)|",
			"C ≤ &n",
		},
		Conclusion: "«absNorm»(α) * (&n - C) ^ nf_degree(E) ≤ «absNorm»(&1 + &n * α) ∧ " +
			"«absNorm»(&1 + &n * α) ≤ «absNorm»(α) * (&n + C) ^ nf_degree(E)",
		Abbrev: Abbrev{
			{Name: "absNorm", Text: "λz:complex. |Π_{u∈nf_embeddings(E)} u(z)|"},
		},
	},
		"An embedding u is a ring homomorphism that fixes the natural numbers, so u(1 + n·α) "+
			"= u(α)·(n + 1/u(α)), and the absolute value of n + 1/u(α) lies between n − C and n "+
			"+ C because that of 1/u(α) is at most C. Both bounds are nonnegative for n ≥ C, and "+
			"the absolute norm is the product of the absolute values over the e embeddings."),
})}

var ShiftedMultipleNormBelowTarget = shiftedMultipleNormBelowTargetThm{family.Add(registry.ProofEntry{
	Name: "ShiftedMultipleNormBelowTarget",
	Key:  "prop_ff77702a40ef7d9b",
	Reading: "Let r = (exp(t)/∣N(α)∣)^(1/e) be the size at which the leading term of the norm of 1 " +
		"+ n·α reaches exp(t). If r ≥ 2·(2C + A), the multiple n of A in (r − C − A, r − C] has ∣N(1 + " +
		"n·α)∣ at most exp(t), and the logarithm of that norm falls short of t by at most 2·e·(2C + A)/r.",
	Deps: []registry.EntryLike{
		ShiftedMultipleNormBounds,
		real_archimedean.NaturalFloor,
		real_exp_log.ExpLog,
		real_exp_log.LogLessIff,
		real_exp_log.ExpTangent,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀α:complex. ∀C:real. ∀A:num. ∀t:real.",
		Hypotheses: []string{
			"nf_host(E)",
			"α ∈ E.carrier",
			"∀u:(complex → complex). u ∈ nf_embeddings(E) ⇒ &1 ≤ C * |u(α)|",
			"0 < A",
			"&2 * (&2 * C + &A) ≤ «reach»",
		},
		Conclusion: "∃n:num. " +
			"    A ∣ n ∧ " +
			"    «reach» - C - &A < &n ∧ " +
			"    &n ≤ «reach» - C ∧ " +
			"    log(«absNorm»(&1 + &n * α)) ≤ t ∧ " +
			"    t ≤ log(«absNorm»(&1 + &n * α)) + &2 * &nf_degree(E) * (&2 * C + &A) / «reach»",
		Abbrev: Abbrev{
			{Name: "absNorm", Text: "λz:complex. |Π_{u∈nf_embeddings(E)} u(z)|"},
			{Name: "reach", Text: "exp((t - log(«absNorm»(α))) / &nf_degree(E))"},
		},
	},
		"Write a for the absolute norm of α and r for the reach, so that a·r^e = exp(t). The "+
			"interval (r − C − A, r − C] holds one multiple n of A, and n > C. The bounds on the norm "+
			"give a·(r − 2C − A)^e ≤ a·(n − C)^e ≤ ∣N(1 + n·α)∣ ≤ a·(n + C)^e ≤ a·r^e. Hence t − "+
			"log∣N(1 + n·α)∣ ≤ e·log(r/(r − 2C − A)) ≤ e·(2C + A)/(r − 2C − A), and r − 2C − A ≥ r/2."),
})}

var ShiftedMultipleNormPrimesSplit = shiftedMultipleNormPrimesSplitThm{family.Add(registry.ProofEntry{
	Name: "ShiftedMultipleNormPrimesSplit",
	Key:  "prop_348863dfee1f147",
	Reading: "For an integral element α of a Galois number field E with " +
		"discriminant D, a prime p that divides the absolute norm N of 1 + n·α does not " +
		"divide n, and unless it divides D it splits completely in E. No hypothesis " +
		"says that α generates E: if it does not, D is 0 and every p divides it.",
	Deps: []registry.EntryLike{
		galois_window.GaloisSubfieldEmbeddings,
		galois_correspondence.NormalEmbeddingsDifferByAutomorphism,
		galois_primes.GaloisPrimeAction,
		galois_primes.AutomorphismOfIntegers,
		relative_primes.RationalPrimeFibre,
		number_field_places.Places,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀α:complex. ∀n D N p:num.",
		Hypotheses: []string{
			"nf_galois(E)",
			"α ∈ nf_integers(E).carrier",
			"nf_element_discriminant(E, α) = &D",
			"|Π_{u∈nf_embeddings(E)} u(&1 + &n * α)| = &N",
			"nat_prime(p)",
			"p ∣ N",
		},
		Conclusion: "¬(p ∣ n) ∧ (¬(p ∣ D) ⇒ nf_split(E, p))",
	},
		"The norm of 1 + n·α is 1 plus n times an integer, so p does not divide n. Let W be a prime of "+
			"E above p. The norm is the product of the conjugates 1 + n·σ(α) over the group, so W contains "+
			"one of them; for τ in the decomposition group of W it then contains 1 + n·τσ(α) too, hence "+
			"n·(τσ(α) − σ(α)), hence τσ(α) − σ(α), n being a unit modulo W. If τ is not the identity this "+
			"is a factor of the product of the differences of the conjugates of α, an integer of absolute "+
			"value D, and p divides D. Otherwise the decomposition group is trivial; its order is the "+
			"ramification index times the residue degree of W, so both are 1 at every prime above p."),
})}

var PrincipalPrimeGeneratorsProduct = principalPrimeGeneratorsProductThm{family.Add(registry.ProofEntry{
	Name: "PrincipalPrimeGeneratorsProduct",
	Key:  "prop_ae4ad7fffb961cd0",
	Reading: "If a prime q is unramified in a number field E and every prime of E above q is " +
		"principal, generators of those primes can be chosen whose product is the number q itself.",
	Deps: []registry.EntryLike{
		number_field_places.PrimeScalarFactorization,
		number_field_places.IntegralPrincipalIdeal,
		number_field_places.Places,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀q:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_unramified(E, q)",
			"∀P:set(complex). " +
				"    P ∈ nf_above(E, q) ⇒ " +
				"    ∃a:complex. a ∈ nf_integers(E).carrier ∧ P = image(E.mul(a), nf_integers(E).carrier)",
		},
		Conclusion: "∃ρ:(set(complex) → complex). " +
			"    (∀P:set(complex). " +
			"        P ∈ nf_above(E, q) ⇒ " +
			"        ρ(P) ∈ nf_integers(E).carrier ∧ P = image(E.mul(ρ(P)), nf_integers(E).carrier)) ∧ " +
			"    Π_{P∈nf_above(E, q)} ρ(P) = complex_of_real(&q)",
	},
		"Pick a generator of each prime above q. Their product generates the product of "+
			"those primes, which is the ideal generated by q because q is unramified, so it "+
			"is q times a unit of the ring of integers. Dividing one of the generators by "+
			"that unit keeps it a generator of its prime and makes the product q."),
})}

var GaloisFillerPartitionSupply = galoisFillerPartitionSupplyThm{family.Add(registry.ProofEntry{
	Name: "GaloisFillerPartitionSupply",
	Key:  "prop_59980e4d6e69eb6e",
	Reading: "A Galois number field E with two completely split primes p < q, every prime above them " +
		"principal, has a supply of filler partitions at the width [E:ℚ]·log(q/p) for every truncation k " +
		"≥ q, whatever the base field K, the element c and the height x. The bound on k keeps p and q " +
		"out of every forbidden set; the ramified primes need none, being avoided by divisibility.",
	Deps: []registry.EntryLike{
		IntegralGeneratorDiscriminant,
		ShiftedMultipleNormBelowTarget,
		ShiftedMultipleNormPrimesSplit,
		PrincipalPrimeGeneratorsProduct,
		phase_schedule.WindowMarkLengths,
		galois_primes.GaloisPrimeAction,
		galois_primes.AutomorphismOfIntegers,
		galois_primes.RelativeGaloisGroup,
		nat_prime.FactorizationExists,
		real_exp_log.LogProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K E:field_ops(complex). ∀p q k:num. ∀c:permutation(complex). ∀x:real.",
		Hypotheses: []string{
			"nf_galois(E)",
			"p < q",
			"nf_split(E, p)",
			"nf_split(E, q)",
			"∀P:set(complex). " +
				"    P ∈ nf_above(E, p) ∪ nf_above(E, q) ⇒ " +
				"    ∃a:complex. a ∈ nf_integers(E).carrier ∧ P = image(E.mul(a), nf_integers(E).carrier)",
			"q ≤ k",
		},
		Conclusion: "filler_partition_supply(double_window_of(K, E, &nf_degree(E) * log(&q / &p), c, x), " +
			"    k)",
	},
		"Fix a nonzero integral α of discriminant D > 0 and generators of the primes above p and above "+
			"q with products p and q. At a large level and a group i put t = log P(i) − log P(i − 1) − "+
			"e·log(p·q), e the degree, and take the n of the norm step at t with A the product of D and the "+
			"forbidden primes; A ≤ D·exp((log G)⁴) puts the error below the slack. Each prime factor of "+
			"∣N(1 + n·α)∣, with its multiplicity, is a step that gives every pair a filler of the length of "+
			"its logarithm, the last one lengthened by t − log∣N(1 + n·α)∣, with the prime as multiplier on "+
			"every leaf: it does not divide n, hence neither D nor a forbidden prime, so it splits "+
			"completely. A pair then still owes e·((1 + h)·log q + (1 − h)·log p), where h ∈ {−1, 0, 1} is "+
			"the mark length of i − 1 less that of i, over the width. Two rounds per label g supply it, the "+
			"first with p where h = −1 and q elsewhere, the second with q where h = 1 and p elsewhere: for "+
			"each prime of a round and each place v above it, one step touches g alone on the leaves that "+
			"want that prime, with a filler of the length of its logarithm and, as multiplier, the chosen "+
			"generator of the prime that g maps onto v. Over the places these multiply to the prime of the "+
			"round, a group has at most 4e² such steps, and p and q, being at most k, are never forbidden."),
})}

var InverseIdealShortElement = inverseIdealShortElementThm{family.Add(registry.ProofEntry{
	Name: "InverseIdealShortElement",
	Key:  "prop_1425b66c94c0f510",
	Reading: "A number field E of degree e has a constant C such that, whenever finitely many " +
		"primes of E are given exponents, some nonzero element of E has at each prime a pole of " +
		"at most the given exponent and at every embedding a logarithm of at most C − log N(𝔞)/e, " +
		"where 𝔞 is the product of the prime powers. No ideal is asked to be principal.",
	Deps: []registry.EntryLike{
		number_field_lattice.ConvexBody,
		number_field_lattice.MinkowskiLattice,
		number_field_lattice.ArchPlaces,
		ideal_norm.FractionalNormExtension,
		number_field_places.IdealFactorizationNorm,
		number_field_places.IdealMembershipByOrders,
		number_field_places.NonzeroIdealInvertible,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(E)",
		},
		Conclusion: "∃C:real. ∀a:(set(complex) → num). " +
			"    finite({P:set(complex) | nf_prime(E, P) ∧ a(P) ≠ 0}) ⇒ " +
			"    ∃χ:complex. " +
			"        χ ∈ E.carrier ∧ " +
			"        χ ≠ &0 ∧ " +
			"        (∀P:set(complex). nf_prime(E, P) ⇒ -&a(P) ≤ nf_order(E, P, χ)) ∧ " +
			"        (∀u:(complex → complex). " +
			"            u ∈ nf_embeddings(E) ⇒ " +
			"            log(|u(χ)|) ≤ " +
			"            C - " +
			"            (Σ_{P∈{P:set(complex) | nf_prime(E, P) ∧ a(P) ≠ 0}} &a(P) * " +
			"                log(&number_ideal_norm(field_ring(E), P))) / " +
			"            &nf_degree(E))",
	},
		"Let 𝔞 be the product of the powers P^a(P). Its inverse is an invertible fractional "+
			"ideal whose nonzero elements are the χ with order at least −a(P) at every prime, and "+
			"its covolume is the square root of the discriminant of E divided by the norm of 𝔞, "+
			"which is the product of the N(P)^a(P). Give every embedding the same radius r: the "+
			"body of the points of absolute value at most r at each archimedean place is convex "+
			"and symmetric, of volume a constant of E times r^e. It exceeds 2^e times the covolume "+
			"as soon as r^e·N(𝔞) passes a constant of E, and then the convex-body theorem gives a "+
			"nonzero χ of the inverse ideal in the body; an embedding and its conjugate have the "+
			"same absolute value. Take for C the logarithm of the e-th root of a larger constant."),
})}

var GaloisShortRowPoleMass = galoisShortRowPoleMassThm{family.Add(registry.ProofEntry{
	Name: "GaloisShortRowPoleMass",
	Key:  "prop_1f4ed054a1bf380f",
	Reading: "For Galois number fields K inside E of degree e, every tolerance η " +
		"and every sufficiently small band ratio, on every band from some index on " +
		"and at every label the allowed poles sit at finitely many primes, and log " +
		"N(𝔞)/e, 𝔞 the product of the primes of E to their allowed poles, is at most " +
		"the lower end z of the band times the depth drop Δ and at least z·(Δ − η).",
	Deps: []registry.EntryLike{
		short_row.ShortRowPoleValue,
		valuation_tilt.UnramifiedFrobenius,
		galois_window.GaloisTowerRestriction,
		galois_window.GaloisTowerFrobeniusWeights,
		galois_window.FrobeniusWeightAsymptotics,
		double_window.WindowOrderWidthMass,
		number_field_lattice.DiscriminantRamification,
		number_field_places.Places,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀η:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"&0 < η",
		},
		Conclusion: "∃δ₀:real. " +
			"    &0 < δ₀ ∧ " +
			"    (∀δ:real. " +
			"        &0 < δ ∧ δ < δ₀ ⇒ " +
			"        ∃n₀:num. ∀n:num. ∀σ:permutation(complex). " +
			"            n₀ ≤ n ∧ σ ∈ nf_group(𝒲.host).carrier ⇒ " +
			"            finite(«poles»(σ, δ, n)) ∧ " +
			"            exp(&n * δ) * (window_depth_drop(𝒲) - η) ≤ «mass»(σ, δ, n) ∧ " +
			"            «mass»(σ, δ, n) ≤ exp(&n * δ) * window_depth_drop(𝒲))",
		Abbrev: Abbrev{
			{Name: "poles", Text: "λσ:permutation(complex). λδ:real. λn:num. " +
				"    {P:set(complex) | nf_prime(𝒲.host, P) ∧ short_row_pole(𝒲, σ, δ, n, P) ≠ 0}"},
			{Name: "mass", Text: "λσ:permutation(complex). λδ:real. λn:num. " +
				"    (Σ_{P∈«poles»(σ, δ, n)} &short_row_pole(𝒲, σ, δ, n, P) * " +
				"        log(&number_ideal_norm(field_ring(𝒲.host), P))) / " +
				"    &nf_degree(𝒲.host)"},
		},
	},
		"A prime P with a pole lies above a prime p unramified in E, in one of two bounded ranges, so "+
			"there are finitely many. Its norm is p to its residue degree f, and f/e is its weight. Summed "+
			"over the primes above p whose Frobenius element is φ the weights give the Frobenius weight of "+
			"φ in E, and summed over the φ with a given restriction to K these give the Frobenius weight "+
			"of that restriction in K. The label φ⁻¹σ restricts to the identity when φ restricts as σ "+
			"does, and to c when φ restricts to the restriction of σ times the inverse of c. So log N(𝔞)/e "+
			"is the sum of log p times the weight in K of the first element over the first range of p, "+
			"plus M times that of the second over the second range, M the number of far leaves. Each "+
			"weighted sum up to y is y/m + o(y), m the degree of K, which gives z·(1 − exp(δ − b))·(1 + "+
			"M·exp(−x))/m + o(z) at a fixed δ < b, uniformly in the finitely many σ. The depth drop is Δ = "+
			"(1 − exp(−b))·(1 + M·exp(−x))/m, and the ratio of the two is 1 − (exp δ − 1)/(exp b − 1)."),
})}

var GaloisShortRowSupply = galoisShortRowSupplyThm{family.Add(registry.ProofEntry{
	Name: "GaloisShortRowSupply",
	Key:  "prop_3a3f29fc81e9e735",
	Reading: "For Galois number fields K inside E, every positive width b, every element c of " +
		"the group of K and every height x have a supply of short rows: on every large band and at " +
		"every label a short nonzero element of the inverse of the ideal of allowed poles is a row.",
	Deps: []registry.EntryLike{
		InverseIdealShortElement,
		GaloisShortRowPoleMass,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
		},
		Conclusion: "short_row_supply(𝒲)",
	},
		"Given η, take δ₀ from the estimate of the pole mass at η/2 and, for δ below it, an index n₀ "+
			"past the one of that estimate and so large that the constant C of E is at most exp(n₀·δ)·η/2. "+
			"On a band of index n ≥ n₀ and at a label σ the allowed poles are exponents at finitely many "+
			"primes, and the short element χ of the inverse ideal has at most those poles and, at every "+
			"embedding, logarithm at most C − log N(𝔞)/e ≤ z·η/2 − z·(Δ − η/2), z the lower end of the band."),
})}

var WindowCoefficientFrobeniusSeries = windowCoefficientFrobeniusSeriesThm{family.Add(registry.ProofEntry{
	Name: "WindowCoefficientFrobeniusSeries",
	Key:  "prop_e7ce8ac2e711b198",
	Reading: "For an element c of the group of a Galois number field and every " +
		"truncation, the difference between the double-window coefficients of c and the " +
		"coefficients of the Frobenius series of c has a Dirichlet series that is holomorphic " +
		"on Re s > 1/2, and on Re s > 1 the series of the double-window coefficients sums to " +
		"the Frobenius series plus that series. Both sides read the same Frobenius weight, so " +
		"no convention on the direction of the Frobenius element enters.",
	Deps: []registry.EntryLike{
		frobenius_primes.CyclicPrimeSeries,
		double_window.WindowCoeffPrimePower,
		double_window.FrobPowerWeightFirst,
		double_window.FrobPowerWeightTotal,
		dirichlet_series.DirichletSeriesHolomorphic,
		dirichlet_series.LogBoundedCoefficientsConverge,
		dirichlet_series.DirichletSumsAdd,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀k:num. ∀c:permutation(complex).",
		Hypotheses: []string{
			"nf_galois(K)",
			"c ∈ nf_group(K).carrier",
		},
		Conclusion: "holomorphic_on({s:complex | &1 / &2 < re(s)}, " +
			"    λs:complex. dirichlet_series(«excess», s)) ∧ " +
			"(∀s:complex. " +
			"    &1 < re(s) ⇒ " +
			"    dirichlet_sums(λn:num. complex_of_real(window_coeff(K, k, c, n)), " +
			"        s, " +
			"        frob_series(K, c, s) + dirichlet_series(«excess», s)))",
		Abbrev: Abbrev{
			{Name: "excess", Text: "λn:num. " +
				"    complex_of_real(window_coeff(K, k, c, n) - &n * frob_mass(K, c, n))"},
		},
	},
		"The Frobenius series has the coefficient w(p)·(1 − 1/p)·log p at a prime p, w the Frobenius "+
			"weight of c, and 0 elsewhere; the double-window coefficient is w(p)·log p at a prime above "+
			"the truncation, the first power weight being the Frobenius weight, at most log p at a higher "+
			"power p^j of such a prime, and 0 elsewhere. The difference is therefore w(p)·log(p)/p at the "+
			"primes above the truncation, a bounded term at the finitely many primes up to it, and at "+
			"most log p at the proper prime powers. Its series converges absolutely on Re s > 1/2, the "+
			"sum of log(p)·p^(−1−σ) over the primes converging for σ > 0 and the sum of log(p)·p^(−j·σ) "+
			"over the powers j ≥ 2 for σ > 1/2, so it is holomorphic there. On Re s > 1 the Frobenius "+
			"series is the sum of its Dirichlet series, and convergent series add."),
})}
