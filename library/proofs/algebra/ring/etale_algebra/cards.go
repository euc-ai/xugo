package etale_algebra

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/registry"
)

// StandardEtaleIsEtale — A standard étale extension of a base integrally closed in its fraction field is an étale algebra over it.
var StandardEtaleIsEtale = standardEtaleIsEtaleThm{family.Add(registry.ProofEntry{
	Name: "StandardEtaleIsEtale",
	Key:  "prop_a79470537a816700",
	Deps: []registry.EntryLike{
		algebraic_element.MinimalPolynomialDivides,
		integral_element.MonicSubringPowerBasis,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_on(A). ∀S B:set(A).",
		Hypotheses: []string{
			"integrally_closed_in(restrict_ring(field_ring(F), S), " +
				"    subring_localization(field_ring(F), S, {F.zero}))",
			"standard_etale_extension(F, S, B)",
		},
		Conclusion: "etale_algebra(restrict_ring(field_ring(F), S), " +
			"    restrict_ring(field_ring(F), B), " +
			"    λx:A. x)",
	},
		"Let p₀ be the minimal polynomial of θ over the fraction field of S. It divides p there "+
			"(MinimalPolynomialDivides), so its coefficients are integral over S and lie in S, the "+
			"cofactor is over S too, and p₀′(θ) is a unit of B because p′(θ) = p₀′(θ)·h(θ). The powers "+
			"of θ below the degree of p₀ are a basis of S[θ] over S (MonicSubringPowerBasis), so the "+
			"polynomials over S vanishing at θ are the multiples of p₀. Present B by two variables, "+
			"sent to θ and to the inverse of b, and the equations p₀(x₀) and x₁·G(x₀) − 1, G a "+
			"polynomial over S with G(θ) = b: the Jacobian is triangular with determinant p₀′(θ)·b."),
	Reading: "The closure hypothesis is needed because the definition lets p be any monic polynomial " +
		"with the root θ. Over the coordinate ring of a nodal cubic with x + 1 inverted, adjoining the " +
		"square root of x + 1 that lies in the fraction field gives a standard étale extension in the " +
		"sense here that is finite and birational over the base and not equal to it, so not étale. The " +
		"fraction field of S inside F is spelled subring_localization at the zero ideal.",
})}

// EtaleLocallyStandard — An étale algebra inside a field is a standard étale extension after inverting each of finitely many elements generating the unit ideal.
var EtaleLocallyStandard = etaleLocallyStandardThm{family.Add(registry.ProofEntry{
	Name: "EtaleLocallyStandard",
	Key:  "prop_50701c5993969750",
	Build: family.Card(Statement{
		Binders: "∀F:field_on(A). ∀S B:set(A).",
		Hypotheses: []string{
			"subring(field_ring(F), S)",
			"subring(field_ring(F), B)",
			"etale_algebra(restrict_ring(field_ring(F), S), restrict_ring(field_ring(F), B), λx:A. x)",
		},
		Conclusion: "∃E:set(A). " +
			"    finite(E) ∧ " +
			"    E ⊆ B ∧ " +
			"    ideal_span(restrict_ring(field_ring(F), B), E) = B ∧ " +
			"    (∀e:A. e ∈ E ⇒ e ≠ F.zero ∧ standard_etale_extension(F, S, ring_away(field_ring(F), B, e)))",
	},
		"The local structure theorem of étale maps: at each prime q of B some e outside q makes "+
			"B with e inverted a standard étale algebra over S. An étale map is quasi-finite, so by "+
			"Zariski's main theorem B agrees near q with a finite S-algebra; a primitive element of "+
			"the residue field extension, lifted and corrected by Nakayama, gives θ and its monic "+
			"equation, and the invertible Jacobian gives the unit derivative. The image of that "+
			"algebra in F is S[θ] with a denominator inverted. The elements e so obtained lie in no "+
			"prime, so they generate the unit ideal and finitely many of them do."),
	Reading: "The inclusion S ⊆ B is part of etale_algebra, whose structure map here is the " +
		"identity. Each piece is one standard étale extension, not only a tower, and is one over " +
		"S itself, with no element of S inverted first. S is not asked to be integrally closed. " +
		"The route passes through Zariski's main theorem, which the corpus does not state.",
})}

// EtaleOverFieldIff — An algebra over a field is étale exactly when it is finite-dimensional and every element is a root of a separable polynomial.
var EtaleOverFieldIff = etaleOverFieldIffThm{family.Add(registry.ProofEntry{
	Name: "EtaleOverFieldIff",
	Key:  "prop_5fc4bcf86e18522c",
	Deps: []registry.EntryLike{
		algebraic_closure.PrimitiveElement,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_on(A). ∀S:ring_ops(B). ∀f:(A → B).",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(K), S, f)",
		},
		Conclusion: "etale_algebra(field_ring(K), S, f) ⇔ " +
			"finite_dimensional(field_ring(K), scalar_restriction(f, regular_module(S))) ∧ " +
			"(∀s:B. " +
			"    s ∈ S.carrier ⇒ " +
			"    (∃p:(num → A). " +
			"        polynomial_over(K.zero, K.carrier, p) ∧ " +
			"        polynomial_separable(field_ring(K), p) ∧ " +
			"        polynomial_eval(S.add, S.zero, S.mul, S.one, λi:num. f(p(i)), s) = S.zero))",
	},
		"Forward: an invertible Jacobian makes the differentials of S over K vanish, so S is a finite "+
			"product of finite separable field extensions of K; it is finite-dimensional, and an element "+
			"is a root of the product of the distinct minimal polynomials of its components. Backward: a "+
			"separable polynomial is squarefree, so S has no nilpotent and, being finite-dimensional, is "+
			"a finite product of fields, each generated by separable elements. Each factor is K[x]/(q) "+
			"with q separable (PrimitiveElement over an infinite K, a generator of the cyclic unit group "+
			"over a finite one), with invertible derivative; a finite product of presented algebras is "+
			"presented by the union of their variables and one idempotent variable for each factor."),
	Reading: "The right side says S is a finite product of finite separable field extensions of K " +
		"without naming a product of rings: a finite-dimensional algebra whose elements are separable " +
		"over K is reduced, so a product of fields, and each field is separable. The zero ring is on " +
		"both sides, as the empty product. The polynomial is carried to S by f on its coefficients.",
})}
