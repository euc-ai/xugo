package witt_vectors

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

var WittGhostCongruent = wittGhostCongruentThm{family.Add(registry.ProofEntry{
	Name: "WittGhostCongruent",
	Key:  "prop_79237152ad36d342",
	Reading: "Two sequences of a commutative ring whose first n+1 " +
		"coordinates agree modulo p have n-th ghost components that agree " +
		"modulo p^(n+1). Only the coordinates of index at most n are read.",
	Deps: []registry.EntryLike{
		comm_ring.BinomialTheoremRing,
		nat_prime.PrimeDividesBinomial,
		characteristic_zero.IntegerMapHom,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p n:num. ∀x y:(num → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"nat_prime(p)",
			"∀i:num. " +
				"    i ≤ n ⇒ " +
				"    x(i) ∈ R.carrier ∧ " +
				"    y(i) ∈ R.carrier ∧ " +
				"    (∃c:A. c ∈ R.carrier ∧ x(i) = y(i) + integer_map(R, int_of_num(p)) * c)",
		},
		Conclusion: "∃c:A. " +
			"    c ∈ R.carrier ∧ " +
			"    witt_ghost(R, p, n, x) = witt_ghost(R, p, n, y) + integer_map(R, int_of_num(p ^ (n + 1))) * c",
	},
		"By the binomial theorem a congruence modulo p^k, k ≥ 1, becomes a congruence "+
			"modulo p^(k+1) after raising both sides to the p-th power. Iterate n − i times "+
			"on coordinate i, multiply by p^i and add the n + 1 terms of the ghost component."),
})}

var WittGhostInjective = wittGhostInjectiveThm{family.Add(registry.ProofEntry{
	Name: "WittGhostInjective",
	Key:  "prop_36dcb1f09a9e4525",
	Reading: "Over a commutative ring on which multiplication by p " +
		"is injective, a sequence is determined by its ghost components.",
	Deps: []registry.EntryLike{
		characteristic_zero.IntegerMapHom,
		characteristic_zero.IntegerMapPow,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p:num. ∀x y:(num → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"nat_prime(p)",
			"∀a:A. a ∈ R.carrier ∧ integer_map(R, int_of_num(p)) * a = R.zero ⇒ a = R.zero",
			"∀i:num. x(i) ∈ R.carrier ∧ y(i) ∈ R.carrier",
			"∀n:num. witt_ghost(R, p, n, x) = witt_ghost(R, p, n, y)",
		},
		Conclusion: "x = y",
	},
		"Induct on the coordinate. Once the coordinates below n agree, the two n-th ghost components "+
			"differ by p^n times the difference of the n-th coordinates, and p^n is injective on the ring."),
})}

var WittGhostLift = wittGhostLiftThm{family.Add(registry.ProofEntry{
	Name: "WittGhostLift",
	Key:  "prop_277c3047400899a6",
	Reading: "A sequence a of integer polynomials in which a(n+1) is congruent " +
		"modulo p^(n+1) to a(n) with every variable raised to its p-th power is the " +
		"ghost sequence of a sequence of integer polynomials, and witt_lift names " +
		"it. Its n-th term involves only the variables that a(0), …, a(n) involve.",
	Deps: []registry.EntryLike{
		WittGhostCongruent,
		WittGhostInjective,
		nat_prime.PrimeDividesBinomial,
		polynomial_algebra.PolynomialAlgebraCommRingOn,
		polynomial_algebra.PolynomialAlgebraDomain,
		polynomial_algebra.PolynomialAlgebraVarIn,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalHom,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀S:(num → set(prod(num, num))). ∀a:(num → (prod(num, num) → num) → int).",
		Hypotheses: []string{
			"nat_prime(p)",
			"∀n:num. S(n) ⊆ S(n + 1)",
			"∀n:num. a(n) ∈ polynomial_algebra(int_ring, S(n))",
			"∀n:num. ∃c:((prod(num, num) → num) → int). " +
				"    c ∈ witt_polynomials.carrier ∧ " +
				"    a(n + 1) = " +
				"    witt_polynomials.add(«power map»(a(n)), " +
				"        witt_polynomials.mul(polynomial_algebra_const(int_ring, int_of_num(p ^ (n + 1))), c))",
		},
		Conclusion: "(∀n:num. witt_lift(p, a, n) ∈ polynomial_algebra(int_ring, S(n))) ∧ " +
			"(∀n:num. witt_ghost(witt_polynomials, p, n, witt_lift(p, a)) = a(n))",
		Abbrev: Abbrev{
			{Name: "power map", Text: "polynomial_algebra_eval(int_ring, " +
				"    witt_polynomials, " +
				"    polynomial_algebra_const(int_ring), " +
				"    λv:prod(num, num). " +
				"        monoid_pow(witt_polynomials.mul, " +
				"            witt_polynomials.one, " +
				"            polynomial_algebra_var(int_ring, v), " +
				"            p))"},
		},
	},
		"Build the coordinates by recursion. Raising every variable to its p-th power is a ring "+
			"endomorphism congruent to the p-th power map modulo p, so WittGhostCongruent makes the "+
			"contribution of the earlier coordinates to a(n) congruent modulo p^n to their contribution to "+
			"the power map of a(n − 1). The difference is divisible by p^n, and the quotient is the n-th "+
			"coordinate. A coefficient whose p^n-fold multiple vanishes is zero, which keeps the variables "+
			"inside S(n), and WittGhostInjective makes the sequence the one the choice in witt_lift names."),
})}

var WittRingCommutative = wittRingCommutativeThm{family.Add(registry.ProofEntry{
	Name: "WittRingCommutative",
	Key:  "prop_70d92f14ead9a5fe",
	Reading: "The Witt vectors of a commutative ring at a prime form a " +
		"commutative ring: all sequences in the ring, with zero (0, 0, …), " +
		"one (1, 0, …) and the operations the universal polynomials give.",
	Deps: []registry.EntryLike{
		WittGhostLift,
		WittGhostInjective,
		characteristic_zero.IntegerMapHomomorphism,
		polynomial_algebra.PolynomialAlgebraCommRingOn,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalHom,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalSubstitution,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalNatural,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p:num.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"nat_prime(p)",
		},
		Conclusion: "comm_ring_on(witt_ring(R, p))",
	},
		"The ghost components of the generic vectors satisfy the congruence of WittGhostLift, "+
			"and the congruence is kept by termwise sums, differences and products, so the "+
			"universal polynomials exist. Each ring axiom is an identity between two sequences of "+
			"integer polynomials with equal ghost components. WittGhostInjective proves it over the "+
			"integer polynomial ring, and substitution along the integer map of R carries it to R."),
})}

var WittGhostHomomorphism = wittGhostHomomorphismThm{family.Add(registry.ProofEntry{
	Name:    "WittGhostHomomorphism",
	Key:     "prop_55976a5ca809890c",
	Reading: "Every ghost component is a ring homomorphism from the Witt vectors to the ring.",
	Deps: []registry.EntryLike{
		WittGhostLift,
		WittRingCommutative,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalHom,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalSubstitution,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p n:num.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"nat_prime(p)",
		},
		Conclusion: "ring_homomorphism(witt_ring(R, p), R, witt_ghost(R, p, n))",
	},
		"Evaluate the defining ghost identity of the sum and product polynomials at the "+
			"coordinates of two vectors. Evaluation along the integer map is a ring "+
			"homomorphism and commutes with the polynomial that defines the ghost component."),
})}

var WittFunctorial = wittFunctorialThm{family.Add(registry.ProofEntry{
	Name: "WittFunctorial",
	Key:  "prop_61b5501bfcc1872e",
	Reading: "A ring homomorphism applied to every coordinate is a ring " +
		"homomorphism of Witt vectors, and it commutes with the ghost components.",
	Deps: []registry.EntryLike{
		WittRingCommutative,
		characteristic_zero.IntegerMapNatural,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalNatural,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A → B). ∀p:num.",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"nat_prime(p)",
		},
		Conclusion: "ring_homomorphism(witt_ring(R, p), " +
			"    witt_ring(T, p), " +
			"    λx:(num → A). λi:num. f(x(i))) ∧ " +
			"(∀x:(num → A). ∀n:num. " +
			"    x ∈ witt_ring(R, p).carrier ⇒ " +
			"    witt_ghost(T, p, n, λi:num. f(x(i))) = f(witt_ghost(R, p, n, x)))",
	},
		"A ring homomorphism commutes with the integer maps of the two rings, hence with "+
			"the evaluation of every integer polynomial at a point. The operations and the "+
			"ghost components are such evaluations, and the homomorphism keeps zero and one."),
})}

var WittTruncation = wittTruncationThm{family.Add(registry.ProofEntry{
	Name: "WittTruncation",
	Key:  "prop_72895dc2cc243a59",
	Reading: "The vectors of length L form a commutative ring under the truncated " +
		"operations. Cutting a vector after its first L coordinates is a surjective ring " +
		"homomorphism onto it, from the whole ring and from length L+1. Coordinate n of a sum " +
		"or a product therefore reads only coordinates 0, …, n. Length zero is the zero ring.",
	Deps: []registry.EntryLike{
		WittGhostLift,
		WittRingCommutative,
		polynomial_algebra.PolynomialAlgebraSubset,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p L:num.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"nat_prime(p)",
		},
		Conclusion: "comm_ring_on(witt_truncated_ring(R, p, L)) ∧ " +
			"ring_homomorphism(witt_ring(R, p), witt_truncated_ring(R, p, L), witt_truncate(R, L)) ∧ " +
			"image(witt_truncate(R, L), witt_ring(R, p).carrier) = witt_truncated_ring(R, p, L).carrier ∧ " +
			"ring_homomorphism(witt_truncated_ring(R, p, L + 1), " +
			"    witt_truncated_ring(R, p, L), " +
			"    witt_truncate(R, L))",
	},
		"By WittGhostLift the n-th polynomial of each operation involves only the variables of index at "+
			"most n, since the n-th ghost components of the generic vectors do. So the first L coordinates "+
			"of a sum, negative, difference or product depend on the first L coordinates of the arguments. "+
			"The ring axioms of the truncated ring are the images of those of the whole ring."),
})}

var WittShift = wittShiftThm{family.Add(registry.ProofEntry{
	Name: "WittShift",
	Key:  "prop_f92c134ca1b34952",
	Reading: "The shift (x₀, x₁, …) ↦ (0, x₀, x₁, …) is additive, and the ghost component " +
		"of index n+1 of a shifted vector is p times the n-th ghost component of the vector.",
	Deps: []registry.EntryLike{
		WittRingCommutative,
		WittGhostInjective,
		WittGhostHomomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p n:num. ∀x y:(num → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"nat_prime(p)",
			"x ∈ witt_ring(R, p).carrier",
			"y ∈ witt_ring(R, p).carrier",
		},
		Conclusion: "witt_shift(R, witt_ring(R, p).add(x, y)) = " +
			"witt_ring(R, p).add(witt_shift(R, x), witt_shift(R, y)) ∧ " +
			"witt_ghost(R, p, n + 1, witt_shift(R, x)) = " +
			"integer_map(R, int_of_num(p)) * witt_ghost(R, p, n, x)",
	},
		"The ghost formula is a reindexing of the sum, the term of index zero being zero. "+
			"For additivity compare the ghost components of the two sides at generic vectors "+
			"over the integer polynomial ring, where WittGhostInjective applies, and substitute."),
})}

var WittFrobenius = wittFrobeniusThm{family.Add(registry.ProofEntry{
	Name: "WittFrobenius",
	Key:  "prop_c7eae02a5cd9bddc",
	Reading: "The Frobenius of the Witt vectors is the ring endomorphism whose n-th ghost component " +
		"is the ghost component of index n+1. Applied after the shift it is multiplication by p.",
	Deps: []registry.EntryLike{
		WittGhostLift,
		WittGhostInjective,
		WittRingCommutative,
		WittShift,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p:num.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"nat_prime(p)",
		},
		Conclusion: "ring_homomorphism(witt_ring(R, p), witt_ring(R, p), witt_frobenius(R, p)) ∧ " +
			"(∀x:(num → A). ∀n:num. " +
			"    x ∈ witt_ring(R, p).carrier ⇒ " +
			"    witt_ghost(R, p, n, witt_frobenius(R, p, x)) = witt_ghost(R, p, n + 1, x)) ∧ " +
			"(∀x:(num → A). " +
			"    x ∈ witt_ring(R, p).carrier ⇒ " +
			"    witt_frobenius(R, p, witt_shift(R, x)) = " +
			"    witt_ring(R, p).mul(integer_map(witt_ring(R, p), int_of_num(p)), x))",
	},
		"The ghost sequence with its first term dropped satisfies the congruence of "+
			"WittGhostLift, the difference of consecutive terms being p^(n+2) times a variable, "+
			"which gives the Frobenius polynomials. The homomorphism laws and the composite "+
			"with the shift are identities of ghost components over the integer polynomial ring."),
})}

var WittFrobeniusCharacteristic = wittFrobeniusCharacteristicThm{family.Add(registry.ProofEntry{
	Name: "WittFrobeniusCharacteristic",
	Key:  "prop_676264c73701a54c",
	Reading: "Over a ring of characteristic p the Frobenius raises every coordinate to its " +
		"p-th power, and multiplication by p raises every coordinate to its p-th power and shifts.",
	Deps: []registry.EntryLike{
		WittFrobenius,
		WittGhostCongruent,
		WittFunctorial,
		finite_field.FrobeniusRingHomomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p:num. ∀x:(num → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"ring_prime_characteristic(R, p)",
			"x ∈ witt_ring(R, p).carrier",
		},
		Conclusion: "witt_frobenius(R, p, x) = (λi:num. monoid_pow(R.mul, R.one, x(i), p)) ∧ " +
			"witt_ring(R, p).mul(integer_map(witt_ring(R, p), int_of_num(p)), x) = " +
			"witt_shift(R, λi:num. monoid_pow(R.mul, R.one, x(i), p))",
	},
		"Over the integer polynomial ring the ghost components of the Frobenius of a generic "+
			"vector and of the vector of p-th powers differ by p^(n+1) times a variable at index "+
			"n. Two polynomial vectors whose ghost components agree modulo p^(n+1) at every "+
			"index n have coordinates that agree modulo p, by induction on the coordinate. "+
			"Reduce modulo p and substitute. The second formula is the first applied to the "+
			"shifted vector, whose Frobenius is p times the vector by WittFrobenius."),
})}

var WittTeichmuller = wittTeichmullerThm{family.Add(registry.ProofEntry{
	Name: "WittTeichmuller",
	Key:  "prop_c3e88200497b9ff3",
	Reading: "The Teichmüller representative [a] = (a, 0, 0, …) is multiplicative, " +
		"multiplies coordinate i of a vector by a^(p^i), and has n-th ghost component a^(p^n).",
	Deps: []registry.EntryLike{
		WittRingCommutative,
		WittGhostInjective,
		WittGhostHomomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p n:num. ∀a b:A. ∀x:(num → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"nat_prime(p)",
			"a ∈ R.carrier",
			"b ∈ R.carrier",
			"x ∈ witt_ring(R, p).carrier",
		},
		Conclusion: "witt_ring(R, p).mul(witt_teichmuller(R, a), witt_teichmuller(R, b)) = " +
			"witt_teichmuller(R, a * b) ∧ " +
			"witt_ring(R, p).mul(witt_teichmuller(R, a), x) = " +
			"(λi:num. monoid_pow(R.mul, R.one, a, p ^ i) * x(i)) ∧ " +
			"witt_ghost(R, p, n, witt_teichmuller(R, a)) = monoid_pow(R.mul, R.one, a, p ^ n)",
	},
		"The ghost component of a vector supported at index zero is the power of its entry. The n-th "+
			"ghost component of the vector with coordinates a^(p^i) x(i) is a^(p^n) times that of x, so "+
			"over the integer polynomial ring it is the product with the Teichmüller representative by "+
			"WittGhostInjective. Substitute, and take x a second representative for the first formula."),
})}

var WittCoordinateExpansion = wittCoordinateExpansionThm{family.Add(registry.ProofEntry{
	Name: "WittCoordinateExpansion",
	Key:  "prop_3f1d66426155e0c2",
	Reading: "A vector cut after L coordinates is the Witt sum of the vectors " +
		"that carry one of its first L coordinates in place and zero elsewhere.",
	Deps: []registry.EntryLike{
		WittRingCommutative,
		WittGhostInjective,
		WittShift,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p L:num. ∀x:(num → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"nat_prime(p)",
			"x ∈ witt_ring(R, p).carrier",
		},
		Conclusion: "module_sum(witt_ring(R, p).add, " +
			"    witt_ring(R, p).zero, " +
			"    {i:num | i < L}, " +
			"    λi:num. delta_at(R.zero, x(i), i)) = " +
			"witt_truncate(R, L, x)",
	},
		"Induct on L over the integer polynomial ring. The n-th ghost component of "+
			"the vector with the single coordinate x(i) at index i is p^i x(i)^(p^(n−i)) "+
			"for i ≤ n and zero otherwise, so the ghost components of the sum are those "+
			"of the truncated vector. Conclude by WittGhostInjective and substitute."),
})}

var WittDigitCoordinate = wittDigitCoordinateThm{family.Add(registry.ProofEntry{
	Name: "WittDigitCoordinate",
	Key:  "prop_8a30126a8eb04a71",
	Reading: "In characteristic p the product of p^i and the Teichmüller representative of b " +
		"is the vector with the single coordinate b^(p^i) at index i. So the digit b of an " +
		"expansion in powers of p and the Witt coordinate it contributes differ by the p^i-th power.",
	Deps: []registry.EntryLike{
		WittFrobeniusCharacteristic,
		WittRingCommutative,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p i:num. ∀b:A.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"ring_prime_characteristic(R, p)",
			"b ∈ R.carrier",
		},
		Conclusion: "witt_ring(R, p).mul(integer_map(witt_ring(R, p), int_of_num(p ^ i)), " +
			"    witt_teichmuller(R, b)) = " +
			"delta_at(R.zero, monoid_pow(R.mul, R.one, b, p ^ i), i)",
	},
		"Induct on i with the second formula of WittFrobeniusCharacteristic. One more factor "+
			"p raises the single nonzero coordinate to its p-th power and moves it one index up."),
})}

var WittPerfectPowers = wittPerfectPowersThm{family.Add(registry.ProofEntry{
	Name: "WittPerfectPowers",
	Key:  "prop_2a3f6023e0bc5167",
	Reading: "Over a perfect ring of characteristic p a Witt vector is divisible " +
		"by p^L exactly when its first L coordinates vanish, so the vectors of " +
		"length L are the quotient by p^L. Multiplication by p is injective.",
	Deps: []registry.EntryLike{
		WittFrobeniusCharacteristic,
		WittRingCommutative,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p L:num. ∀x:(num → A).",
		Hypotheses: []string{
			"ring_perfect(R, p)",
			"x ∈ witt_ring(R, p).carrier",
		},
		Conclusion: "((∀i:num. i < L ⇒ x(i) = R.zero) ⇔ " +
			"    (∃y:(num → A). " +
			"        y ∈ witt_ring(R, p).carrier ∧ " +
			"        x = witt_ring(R, p).mul(integer_map(witt_ring(R, p), int_of_num(p ^ L)), y))) ∧ " +
			"(witt_ring(R, p).mul(integer_map(witt_ring(R, p), int_of_num(p)), x) = witt_ring(R, p).zero ⇒ " +
			"    x = witt_ring(R, p).zero)",
	},
		"Multiplication by p^L raises every coordinate to its p^L-th power and shifts L "+
			"places, by WittFrobeniusCharacteristic iterated. Surjectivity of the p-th power map "+
			"solves for y coordinate by coordinate, and its injectivity gives the last assertion."),
})}

var WittPerfectDomain = wittPerfectDomainThm{family.Add(registry.ProofEntry{
	Name: "WittPerfectDomain",
	Key:  "prop_616c708ab0e38cc2",
	Reading: "The Witt vectors of a perfect integral " +
		"domain of characteristic p form an integral domain.",
	Deps: []registry.EntryLike{
		WittPerfectPowers,
		WittGhostHomomorphism,
		WittRingCommutative,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀p:num.",
		Hypotheses: []string{
			"ring_perfect(R, p)",
			"integral_domain_on(R)",
		},
		Conclusion: "integral_domain_on(witt_ring(R, p))",
	},
		"A nonzero vector is a power of p times a vector whose coordinate of index zero is nonzero, "+
			"by WittPerfectPowers. The coordinate of index zero is multiplicative, so the product of two "+
			"such vectors has a nonzero coordinate of index zero, and multiplication by p is injective."),
})}
