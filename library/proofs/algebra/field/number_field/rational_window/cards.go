package rational_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/complex/dirichlet_l_function"
	"github.com/euc-ai/xugo/library/proofs/complex/gaussian_integer"
	"github.com/euc-ai/xugo/library/proofs/complex/prime_tauberian"
	"github.com/euc-ai/xugo/library/proofs/complex/riemann_zeta"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	"github.com/euc-ai/xugo/library/proofs/nat_num/sum_of_squares"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/modular_base"
	"github.com/euc-ai/xugo/library/registry"
)

var RationalBaseGalois = rationalBaseGaloisThm{family.Add(registry.ProofEntry{
	Name: "RationalBaseGalois",
	Key:  "prop_f97bd426e87973af",
	Reading: "The rational numbers inside ℂ are a Galois number field of " +
		"degree one whose group is the identity alone. Every rational prime " +
		"is unramified in it, with Frobenius weight one at the identity.",
	Deps: []registry.EntryLike{
		modular_base.ModularBaseField,
		galois_primes.RelativeGaloisGroup,
		number_field_places.Places,
	},
	Build: family.Card(
		"nf_galois(modular_base) ∧ "+
			"nf_degree(modular_base) = 1 ∧ "+
			"nf_group(modular_base).carrier = {permutation_identity} ∧ "+
			"(∀p:num. "+
			"    nat_prime(p) ⇒ "+
			"    nf_unramified(modular_base, p) ∧ nf_frob_weight(modular_base, permutation_identity, p) = &1)",
		"The rational image of ℂ is a subfield of characteristic zero and its own rational image, so "+
			"it is a host of degree one, and an extension of degree one is Galois with the identity as "+
			"its only automorphism. Its integers are the rational integers and its nonzero primes the "+
			"ideals pℤ, of ramification index and residue degree one. Fermat's congruence x^p ≡ x modulo "+
			"p makes the identity the Frobenius element at p, and the one prime above p has weight one."),
})}

var GaussianFieldHost = gaussianFieldHostThm{family.Add(registry.ProofEntry{
	Name: "GaussianFieldHost",
	Key:  "prop_dd6f1ad224a6b8e1",
	Reading: "The Gaussian field is a Galois number field inside ℂ of degree two " +
		"over the rationals. Its elements are the complex numbers with rational real " +
		"and imaginary parts, and its ring of integers is the ring of Gaussian integers.",
	Deps: []registry.EntryLike{
		RationalBaseGalois,
		galois_correspondence.SeparableRootFieldGalois,
		number_field_places.HostRestriction,
		gaussian_integer.MemberIffIntegerParts,
	},
	Build: family.Card(
		"nf_galois(gaussian_field) ∧ "+
			"nf_extension(modular_base, gaussian_field) ∧ "+
			"gaussian_field.carrier = {z:complex | rational(re(z)) ∧ rational(im(z))} ∧ "+
			"nf_degree(gaussian_field) = 2 ∧ "+
			"nf_integers(gaussian_field) = gaussian_ring",
		"The numbers a + bi with rational a and b form a subfield of ℂ, since i² = −1 closes "+
			"them under products and a² + b² ≠ 0 inverts the nonzero ones, and every subfield "+
			"holding the rationals and i holds them. It has basis 1, i over the rationals and is "+
			"the splitting field of x² + 1, so it is Galois of degree two. An element a + bi is "+
			"integral exactly when its trace 2a and its norm a² + b² are integers, which forces a "+
			"and b to be integers; the integers are therefore ℂ's ring on the Gaussian integers."),
})}

var GaussianFieldAutomorphisms = gaussianFieldAutomorphismsThm{family.Add(registry.ProofEntry{
	Name: "GaussianFieldAutomorphisms",
	Key:  "prop_4e10f59a0453345b",
	Reading: "The Galois group of the Gaussian field has two elements, the " +
		"identity and conjugation, and its two embeddings into ℂ are the inclusion " +
		"and conjugation. Conjugation restricts to the identity on the rationals.",
	Deps: []registry.EntryLike{
		GaussianFieldHost,
		galois_primes.RelativeGaloisGroup,
		number_field_places.EmbeddingCount,
		symmetric_group.PermutationRestrictUnique,
	},
	Build: family.Card(
		"nf_group(gaussian_field).carrier = {permutation_identity, gaussian_conjugation} ∧ "+
			"gaussian_conjugation ≠ permutation_identity ∧ "+
			"(∀z:complex. z ∈ gaussian_field.carrier ⇒ permutation_map(gaussian_conjugation, z) = conj(z)) ∧ "+
			"nf_embeddings(gaussian_field) = "+
			"{λz:complex. COND(z ∈ gaussian_field.carrier, z, complex_of_real(&0)), "+
			"λz:complex. COND(z ∈ gaussian_field.carrier, conj(z), complex_of_real(&0))} ∧ "+
			"permutation_restrict(modular_base.carrier, gaussian_conjugation) = permutation_identity",
		"Conjugation maps the field onto itself and is its own inverse, so the map that "+
			"conjugates the field and fixes every other point is a bijection of ℂ, and the "+
			"permutation it defines acts as that map. An automorphism fixes the rationals and sends "+
			"i to a root of x² + 1, so on the field it is the identity or conjugation, and a "+
			"permutation of the group moves no point outside the field. An embedding is determined "+
			"the same way by the image of i. Conjugation fixes every rational number, so the "+
			"permutation that agrees with it on the rationals and moves nothing else is the identity."),
})}

var GaussianPrimeSplitting = gaussianPrimeSplittingThm{family.Add(registry.ProofEntry{
	Name: "GaussianPrimeSplitting",
	Key:  "prop_b171b3041d29905e",
	Reading: "In the Gaussian field 2 is the only ramified prime, the " +
		"primes congruent to 1 modulo 4 are the ones that split completely, " +
		"and a prime congruent to 3 modulo 4 generates the one prime above it.",
	Deps: []registry.EntryLike{
		GaussianFieldHost,
		gaussian_integer.PrincipalIdealDomain,
		gaussian_integer.NormMul,
		sum_of_squares.FermatTwoSquares,
		number_field_places.Places,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num.",
		Hypotheses: []string{
			"nat_prime(p)",
		},
		Conclusion: "(nf_unramified(gaussian_field, p) ⇔ p ≠ 2) ∧ " +
			"(nf_split(gaussian_field, p) ⇔ p ≡ 1 (mod 4)) ∧ " +
			"(p ≡ 3 (mod 4) ⇒ " +
			"    nf_above(gaussian_field, p) = {ideal_span(gaussian_ring, {complex_of_real(&p)})})",
	},
		"The Gaussian integers are a principal ideal domain, so a prime above p is generated "+
			"by a Gaussian prime π dividing p, and the norm of π divides p². If p = a² + b² then "+
			"p = (a + bi)(a − bi) with both factors of norm p: for p ≡ 1 modulo 4 they are not "+
			"associates and p splits completely, and for p = 2 they are, 2 = −i(1 + i)², and 2 "+
			"ramifies. If p ≡ 3 modulo 4 then p is not a sum of two squares, no Gaussian integer "+
			"has norm p, and p is itself a Gaussian prime, of residue degree two."),
})}

var GaussianSplitPrimePlaces = gaussianSplitPrimePlacesThm{family.Add(registry.ProofEntry{
	Name: "GaussianSplitPrimePlaces",
	Key:  "prop_fcc7f1e6352ea766",
	Reading: "Above a prime p = a² + b² congruent to 1 modulo 4 the Gaussian field has exactly two " +
		"primes, generated by a + bi and a − bi. Modulo either of them every Gaussian integer is " +
		"congruent to exactly one of 0, …, p − 1: the local map of the place onto the integers modulo p.",
	Deps: []registry.EntryLike{
		GaussianPrimeSplitting,
		gaussian_integer.PrincipalIdealDomain,
		sum_of_squares.FermatTwoSquares,
		number_field_places.ResidueField,
		number_field_places.Places,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num.",
		Hypotheses: []string{
			"nat_prime(p)",
			"p ≡ 1 (mod 4)",
		},
		Conclusion: "(∃a b:num. " +
			"    p = a * a + b * b ∧ " +
			"    ideal_span(gaussian_ring, {complex(&a, &b)}) ≠ " +
			"    ideal_span(gaussian_ring, {complex(&a, -&b)}) ∧ " +
			"    nf_above(gaussian_field, p) = " +
			"    {ideal_span(gaussian_ring, {complex(&a, &b)}), " +
			"        ideal_span(gaussian_ring, {complex(&a, -&b)})}) ∧ " +
			"(∀P:set(complex). ∀z:complex. " +
			"    P ∈ nf_above(gaussian_field, p) ∧ z ∈ gaussian_integers ⇒ " +
			"    ∃!n:num. n < p ∧ z - complex_of_real(&n) ∈ P)",
	},
		"Write p = a² + b². The elements a + bi and a − bi have norm p, so each generates "+
			"a prime containing p of residue degree one, and they are not associates because p "+
			"is odd; the degree sum Σ e·f = 2 leaves no other prime above p. The residue ring "+
			"at such a prime is a field with p elements in which 0, …, p − 1 stay distinct, "+
			"since no smaller positive integer than p lies in the prime, so they exhaust it."),
})}

var GaussianFrobeniusWeights = gaussianFrobeniusWeightsThm{family.Add(registry.ProofEntry{
	Name: "GaussianFrobeniusWeights",
	Key:  "prop_2b87969f67159a51",
	Reading: "At a prime p the Frobenius weight of the identity of the Gaussian field is one " +
		"when p is congruent to 1 modulo 4 and zero otherwise, and that of conjugation is one " +
		"when p is congruent to 3 modulo 4 and zero otherwise. Both vanish at the ramified prime 2.",
	Deps: []registry.EntryLike{
		GaussianFieldAutomorphisms,
		GaussianPrimeSplitting,
		galois_primes.FrobeniusWeight,
		galois_primes.PrimeWeightSum,
		valuation_tilt.UnramifiedFrobenius,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num.",
		Hypotheses: []string{
			"nat_prime(p)",
		},
		Conclusion: "nf_frob_weight(gaussian_field, permutation_identity, p) = " +
			"COND(p ≡ 1 (mod 4), &1, &0) ∧ " +
			"nf_frob_weight(gaussian_field, gaussian_conjugation, p) = COND(p ≡ 3 (mod 4), &1, &0)",
	},
		"At 2 the field is ramified and both weights are zero by definition. At an odd p the group "+
			"is abelian and the weights of the primes above p sum to one, so the weight of an element "+
			"is one when it is the Frobenius element of p and zero otherwise. Modulo a prime above p "+
			"the power i^p is i when p ≡ 1 modulo 4 and −i when p ≡ 3 modulo 4, and 2i is a unit there, "+
			"so the Frobenius element is the identity in the first case and conjugation in the second."),
})}

var ModFourCharacter = modFourCharacterThm{family.Add(registry.ProofEntry{
	Name: "ModFourCharacter",
	Key:  "prop_9f647241af2402f9",
	Reading: "The function that is 1 at the numbers congruent to 1 modulo " +
		"4, −1 at those congruent to 3 and 0 at the even numbers is a " +
		"Dirichlet character modulo 4. Its value −1 at 3 makes it non-principal.",
	Deps: []registry.EntryLike{},
	Build: family.Card(
		"dirichlet_character(4, "+
			"    λn:num. "+
			"        COND(n ≡ 1 (mod 4), "+
			"            complex_of_real(&1), "+
			"            COND(n ≡ 3 (mod 4), complex_of_real(-&1), complex_of_real(&0))))",
		"Its period and its vanishing exactly at the even numbers, the numbers not "+
			"coprime to 4, are read off the residue modulo 4. Multiplicativity is the table "+
			"of products of the residues 1 and 3, an even factor making both sides zero."),
})}

var ModFourPrimeAsymptotics = modFourPrimeAsymptoticsThm{family.Add(registry.ProofEntry{
	Name: "ModFourPrimeAsymptotics",
	Key:  "prop_56b4517aac1ddd24",
	Reading: "The sum of log p over the primes p ≤ x congruent to 1 modulo 4 " +
		"is x/2 + o(x), and so is the sum over the primes congruent to 3 modulo 4.",
	Deps: []registry.EntryLike{
		ModFourCharacter,
		dirichlet_l_function.LSeriesNonzeroOnLine,
		dirichlet_l_function.LSeriesHolomorphic,
		dirichlet_l_function.LSeriesMangoldt,
		riemann_zeta.MangoldtSeriesContinuation,
		prime_distribution.MangoldtPrimePowersConverge,
		prime_tauberian.PrimeTauberian,
	},
	Build: family.Card(
		"(λx:real. tauberian_sum(λp:num. COND(p ≡ 1 (mod 4), &1, &0), x) / x) ⟶ &1 / &2 (at +∞) ∧ "+
			"(λx:real. tauberian_sum(λp:num. COND(p ≡ 3 (mod 4), &1, &0), x) / x) ⟶ &1 / &2 (at +∞)",
		"At an odd prime p the indicator of p ≡ 1 modulo 4 is (1 + χ(p))/2 and that of p ≡ 3 modulo 4 "+
			"is (1 − χ(p))/2, χ the character modulo 4. The series Σ Λ(n)·n^(−s) is 1/(s − 1) plus a "+
			"function holomorphic near Re s ≥ 1, and Σ Λ(n)·χ(n)·n^(−s) = −L′/L(s, χ) is holomorphic near "+
			"Re s ≥ 1 because L(·, χ) is holomorphic on Re s > 0 with no zero on the line Re s = 1. The "+
			"higher prime powers and the prime 2 contribute series holomorphic on Re s > 1/2. Each "+
			"indicator series is therefore (1/2)/(s − 1) plus a function holomorphic near Re s ≥ 1, and the "+
			"prime Tauberian theorem with weights between 0 and 1 gives the sum over p ≤ x as x/2 + o(x)."),
})}

var ModFourPrimeBands = modFourPrimeBandsThm{family.Add(registry.ProofEntry{
	Name: "ModFourPrimeBands",
	Key:  "prop_2b5b425347321c62",
	Reading: "For each of the classes 1 and 3 modulo 4 and every δ > 0, past some point " +
		"the sum of log(p)/p over the primes of the class in a band (A, B] differs from " +
		"log(B/A)/2 by at most δ·(2 + log(B/A)). The bound is uniform in the band's length.",
	Deps: []registry.EntryLike{
		ModFourPrimeAsymptotics,
	},
	Build: family.Card(Statement{
		Binders: "∀δ:real.",
		Hypotheses: []string{
			"&0 < δ",
		},
		Conclusion: "∃M:real. " +
			"    &0 < M ∧ " +
			"    (∀a:num. ∀A B:real. " +
			"        (a = 1 ∨ a = 3) ∧ M ≤ A ∧ A < B ⇒ " +
			"        |(Σ_{p∈{p:num | nat_prime(p) ∧ p ≡ a (mod 4) ∧ A < &p ∧ &p ≤ B}} log(&p) / &p) - " +
			"            log(B / A) / &2| ≤ " +
			"        δ * (&2 + log(B / A)))",
	},
		"Let Θ(y) be the sum of log p over the primes p ≤ y of the class and E(y) = Θ(y) "+
			"− y/2, and take M positive and past the point where ∣E(y)∣ ≤ δ·y. Summation by "+
			"parts writes the sum of log(p)/p over A < p ≤ B as Θ(B)/B − Θ(A)/A plus the "+
			"integral of Θ(y)/y² over [A, B], which is log(B/A)/2 + E(B)/B − E(A)/A plus the "+
			"integral of E(y)/y². The three error terms are at most δ, δ and δ·log(B/A)."),
})}

var ModFourSplitPrimeSupply = modFourSplitPrimeSupplyThm{family.Add(registry.ProofEntry{
	Name: "ModFourSplitPrimeSupply",
	Key:  "prop_8fb5312e2fafbe6",
	Reading: "For all large X the number of primes congruent " +
		"to 1 modulo 4 in (X, 2X] is at least X/(4·log(2X)).",
	Deps: []registry.EntryLike{
		ModFourPrimeAsymptotics,
	},
	Build: family.Card(
		"∃M:real. ∀X:real. "+
			"    M ≤ X ⇒ "+
			"    X ≤ &4 * log(&2 * X) * &card({p:num | nat_prime(p) ∧ p ≡ 1 (mod 4) ∧ X < &p ∧ &p ≤ &2 * X})",
		"The sum of log p over the primes p ≡ 1 modulo 4 in (X, 2X] is the "+
			"difference of the sums up to 2X and up to X, which is X/2 + o(X) "+
			"and so at least X/4 for large X. Each term is at most log(2X)."),
})}
