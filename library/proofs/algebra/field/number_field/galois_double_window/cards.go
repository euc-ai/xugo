package galois_double_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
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
	Key:  "prop_e402b132ef414d29",
	Reading: "Let K ⊆ E be Galois number fields, r a prime that splits completely in E with every " +
		"prime of K above it principal in E, and S a union of fibres of the restriction to K in the " +
		"group of E, such as one fibre, its complement or the whole group. Then for every prime v of E " +
		"above r the ideal of the integers z with g(z) in v for every g of S, the product of the " +
		"primes g⁻¹(v), is principal, and generators can be chosen whose product over the primes v " +
		"above r is the number r to the power ∣S∣. The hypothesis is on the primes of K alone, and for " +
		"the empty S every generator is a unit and the product is 1. That r splits completely in E is " +
		"load-bearing: the group then acts simply transitively on the primes above r, so over one " +
		"fibre the primes g⁻¹(v) are the primes of E above one prime of K, each once, and multiply to " +
		"the ideal that prime generates in E. The predicate nf_principal_in is read at primes of K " +
		"alone, which lie in the integers of E, so the span it reads is the ideal they generate there.",
	Deps: []registry.EntryLike{
		number_field_places.NfPrincipalInDef,
		galois_window.GaloisTowerRestriction,
		galois_primes.GaloisPrimeAction,
		galois_primes.AutomorphismOfIntegers,
		galois_primes.RelativeGaloisGroup,
		relative_primes.RelativePrimeSplitting,
		relative_primes.PrimeAboveContraction,
		relative_primes.ExtendedPrimeExponent,
		number_field_places.PrimeScalarFactorization,
		number_field_places.IntegralPrincipalIdeal,
		number_field_places.IdealMembershipByOrders,
		number_field_places.PrimePowersComaximal,
	},
	Build: family.Card(Statement{
		Binders: "∀K E:field_ops(complex). ∀r:num. ∀S:set(permutation(complex)).",
		Hypotheses: []string{
			"nf_galois_tower(K, E)",
			"nf_split(E, r)",
			"∀P:set(complex). P ∈ nf_above(K, r) ⇒ nf_principal_in(E, P)",
			"S ⊆ nf_group(E).carrier",
			"∀g g':permutation(complex). " +
				"    g ∈ S ∧ " +
				"    g' ∈ nf_group(E).carrier ∧ " +
				"    permutation_restrict(K.carrier, g') = permutation_restrict(K.carrier, g) ⇒ " +
				"    g' ∈ S",
		},
		Conclusion: "∃ρ:(set(complex) → complex). " +
			"    (∀P:set(complex). " +
			"        P ∈ nf_above(E, r) ⇒ " +
			"        ρ(P) ∈ nf_integers(E).carrier ∧ " +
			"        image(E.mul(ρ(P)), nf_integers(E).carrier) = " +
			"        {z:complex | " +
			"            z ∈ nf_integers(E).carrier ∧ " +
			"            (∀g:permutation(complex). g ∈ S ⇒ permutation_map(g, z) ∈ P)}) ∧ " +
			"    Π_{P∈nf_above(E, r)} ρ(P) = complex_of_real(&r ^ card(S))",
	},
		"The prime r splits completely, so the group of E acts simply transitively on the primes "+
			"above r: the primes g⁻¹(v), g in S, are distinct, and the integers z with g(z) in v for "+
			"every g of S are their intersection, which is their product. A fibre of the restriction "+
			"inside S is a coset τ·H of the group H of E over K, and the primes u⁻¹(τ⁻¹(v)), u in H, are "+
			"the primes of E above the prime of K under τ⁻¹(v), each once; their product is the ideal "+
			"that this prime generates in E, which is principal. The ideal of S at v is the product of "+
			"these over the fibres in S, so it is principal too. Over the primes v above r the ideals "+
			"multiply to the ideal of r to the power ∣S∣, each g⁻¹ permuting the primes above r, whose "+
			"product is the ideal of r. Chosen generators therefore multiply to r^∣S∣ times a unit of "+
			"the integers of E, and dividing one of them by that unit makes the product r^∣S∣."),
})}

var GaloisFillerPartitionSupply = galoisFillerPartitionSupplyThm{family.Add(registry.ProofEntry{
	Name: "GaloisFillerPartitionSupply",
	Key:  "prop_9ec9f4e699119682",
	Reading: "Let K ⊆ E be Galois number fields and p < q two primes that split completely in " +
		"E, every prime of K above them principal in E. Then at the width [E:ℚ]·log(q/p) and every " +
		"truncation k ≥ q there is a supply of filler partitions that are blocks, the lengths of a " +
		"step on a leaf depending only on whether the label lies in the marked fibre of the leaf, " +
		"whatever the element c and the height x. The hypothesis on the ideals holds by itself " +
		"over the rational field and asks every prime of E above p and q to be principal at K = E; " +
		"the bound on k keeps p and q out of every forbidden set. The width [E:ℚ]·log(q/p) is what " +
		"makes the lengths close: after the norm steps a pair owes [E:ℚ]·((1 + h)·log q + (1 − " +
		"h)·log p), with h ∈ {−1, 0, 1} constant on the marked fibre of the leaf and on its " +
		"complement, which steps at p and q supply. For c outside the group of K the marked fibre " +
		"of every leaf above 0 is empty, and for x ≤ −1 the cut 1 + x of the first filler group on " +
		"those leaves is not positive, which a filler partition allows; the threshold of the " +
		"supply depends on x, a filler partition asking 1 + x < log P(0).",
	Deps: []registry.EntryLike{
		IntegralGeneratorDiscriminant,
		ShiftedMultipleNormBelowTarget,
		ShiftedMultipleNormPrimesSplit,
		PrincipalPrimeGeneratorsProduct,
		phase_schedule.WindowMarkLengths,
		galois_window.GaloisTowerRestriction,
		galois_primes.GaloisPrimeAction,
		galois_primes.AutomorphismOfIntegers,
		galois_primes.RelativeGaloisGroup,
		nat_prime.FactorizationExists,
		real_exp_log.LogProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K E:field_ops(complex). ∀p q k:num. ∀c:permutation(complex). ∀x:real.",
		Hypotheses: []string{
			"nf_galois_tower(K, E)",
			"p < q",
			"nf_split(E, p)",
			"nf_split(E, q)",
			"∀P:set(complex). P ∈ nf_above(K, p) ∪ nf_above(K, q) ⇒ nf_principal_in(E, P)",
			"q ≤ k",
		},
		Conclusion: "block_filler_partition_supply( " +
			"    double_window_of(K, E, &nf_degree(E) * log(&q / &p), c, x), k)",
	},
		"Fix a nonzero integral α of discriminant D > 0 and, for each of p and q and each set of labels "+
			"a step can touch on a leaf, the marked fibre of the leaf, its complement or the whole group, "+
			"generators of the ideals of that set at the places above the prime whose product is the prime "+
			"to the number of the labels. At a large level and a group i put t = log P(i) − log P(i − 1) − "+
			"e·log(p·q), e the degree of E, and take the n of the norm step at t with A the product of D and "+
			"the forbidden primes; A ≤ D·exp((log G)⁴) puts the error below the slack. Each prime factor of "+
			"∣N(1 + n·α)∣, with its multiplicity, is a step that gives every pair a filler of the length of "+
			"its logarithm, the last one lengthened by t − log∣N(1 + n·α)∣, with the prime as multiplier on "+
			"every leaf: it does not divide n, hence neither D nor a forbidden prime, so it splits "+
			"completely. A pair then still owes e·((1 + h)·log q + (1 − h)·log p), where h ∈ {−1, 0, 1} is "+
			"the mark length of i − 1 less that of i, over the width, a number that is constant on the "+
			"marked fibre of the leaf and on its complement. Two rounds supply it, the first with p where h "+
			"= −1 and q elsewhere, the second with q where h = 1 and p elsewhere: for each prime r of a "+
			"round and each place v above it, one step touches on every leaf the labels that want r there, "+
			"each with a filler of length log r, and takes as multiplier on the leaf the chosen generator of "+
			"the ideal of the touched labels at v, the number 1 where it touches none; a step that touches "+
			"no leaf is left out. On a leaf the multipliers of the places above r multiply to r to the "+
			"number of the touched labels, a group has at most 4·e such steps, the finitely many generators "+
			"are below P(i) at every embedding once G is large, and p and q, being at most k, are never "+
			"forbidden. A step touches on a leaf the whole group, the marked fibre, its complement or "+
			"nothing, so the partition is a block. A filler partition also asks 1 + x < log P(0), which "+
			"holds once G is large, x being fixed before the threshold and log P(0) exceeding (log G)⁸."),
})}
