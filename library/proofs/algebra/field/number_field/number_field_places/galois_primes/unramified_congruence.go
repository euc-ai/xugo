// unramified_congruence.go — at a prime above an unramified rational prime,
// reduction of the integers is one to one on the Galois group over the
// rationals.

package galois_primes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/registry"
)

// UnramifiedCongruentEqual — two elements of the Galois group of a number
// field E over the rationals that agree modulo a prime W above an unramified
// prime p on every integer of E are equal. Over the rational subfield F of E
// and the prime P₀ of F below W, the two lie in the Galois group of E over F
// and induce the same map from the integers of E to the residues at W; W has
// relative ramification index one, and there reduction is one to one on the
// Galois group.
var UnramifiedCongruentEqual = unramifiedCongruentEqualThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedCongruentEqual",
	Key:  "prop_c4afe8154b670c05",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀p:num. ∀W:set(complex). ∀g h:permutation(complex).",
		Hypotheses: []string{
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"W ∈ nf_above(E, p)",
			"g ∈ nf_group(E).carrier",
			"h ∈ nf_group(E).carrier",
			"∀x:complex. x ∈ nf_integers(E).carrier ⇒ permutation_map(g, x) - permutation_map(h, x) ∈ W",
		},
		Conclusion: "g = h",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		p *Expr[Nat],
		W *Expr[Set[Complex]],
		g, h *Expr[Permutation[Complex]],
		galois, unramified, above, gIn, hIn, congruent Fact,
	) {
		integers := a.TermAs[RingOps[Complex]]("nf_integers(E)")
		integerCarrier := a.TermAs[Set[Complex]]("nf_integers(E).carrier")
		overQ := a.Conjuncts(
			a.Unfolded(galois, number_field_places.NfGaloisDef),
			"E is a number field inside ℂ",
			"Galois over the rationals")
		unramifiedP := a.Conjuncts(
			a.Unfolded(unramified, number_field_places.NfUnramifiedDef),
			"p is prime",
			"every prime of E above p has ramification index one")
		F, P0, rational := a.Unpack2As[FieldOps[Complex], Set[Complex]](
			GroupPremises(overQ[0], unramifiedP[0], relative_primes.RationalPrimeFibre.At(E, p)),
			"F",
			"P₀")
		base := a.Conjuncts(
			rational,
			"E extends F",
			"F is the field of rationals",
			"P₀ is a prime of F",
			"with ramification index one",
			"of norm p",
			"the primes of E above P₀ are those above p")
		chosen := a.Have(
			"W lies above P₀",
			"W ∈ nf_fibre(F, E, P₀)",
			By(Normalized, above, base[5]))
		galoisF := a.Have(
			"E is Galois over F",
			"galois_over(E, F.carrier, E.carrier)",
			By(Normalized, overQ[1], base[1]))
		gRelative := a.Have(
			"g lies in the Galois group of E over F",
			"g ∈ nf_relative_group(F, E).carrier",
			By(Normalized, gIn, base[1]))
		hRelative := a.Have(
			"and so does h",
			"h ∈ nf_relative_group(F, E).carrier",
			By(Normalized, hIn, base[1]))
		unramifiedW := a.Have(
			"W has relative ramification index one over P₀",
			"nf_rel_e(F, E, P₀, W) = 1",
			ByArith(above, unramifiedP[1].At(W), base[3], number_field_places.NfRelEDef.At(F, E, P0, W)))
		s := ReadGaloisSetting(
			a, GroupPremises(base[0], base[2], galoisF, GaloisPrimeSetting.At(F, E, P0)))
		ring := a.Have(
			"the integers of E form a commutative ring",
			"comm_ring_on(nf_integers(E))",
			By(s.Domain, integral_domain.Ring.At(integers)))
		maximal := a.Conjuncts(
			GroupPremises(chosen, s.FibrePrimes.At(W)),
			"W is a prime ideal of the integers of E",
			"a maximal one",
			"lying over P₀")[1]
		ideal := a.Have(
			"so W is an ideal",
			"ring_ideal(nf_integers(E), W)",
			By(maximal, ring_ideal.MaximalIdealIdeal.At(integers, W)))
		sameResidues := a.Have(
			"g and h induce the same map from the integers of E to the residues at W",
			Statement{
				Binders:    "∀y:complex.",
				Hypotheses: []string{"y ∈ nf_integers(E).carrier"},
				Conclusion: "ideal_quotient_projection(nf_integers(E), W, permutation_map(g, y)) = " +
					"ideal_quotient_projection(nf_integers(E), W, permutation_map(h, y))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Complex]("y")
				yIn := b.Assume()
				relative := b.TermAs[GroupOps[Permutation[Complex]]]("nf_relative_group(F, E)")
				act := b.TermAs[Fun2[Permutation[Complex], Complex, Complex]]("permutation_map")
				images := b.Have(
					"g(y) and h(y) are integers of E",
					"permutation_map(g, y) ∈ nf_integers(E).carrier ∧ permutation_map(h, y) ∈ nf_integers(E).carrier",
					By(
						s.IntegerAction,
						gRelative,
						hRelative,
						yIn,
						group_action.ActIn.At(relative, integerCarrier, act, g, y),
						group_action.ActIn.At(relative, integerCarrier, act, h, y)))
				b.Show(
					"g(y) − h(y) lies in W, so their classes modulo W agree",
					By(
						s.Sub,
						images,
						ideal,
						yIn,
						congruent.At(y),
						quotient_ring.CosetEqIff.Read(ring).AsFact().At(
							W,
							b.TermAs[Complex]("permutation_map(g, y)"),
							b.TermAs[Complex]("permutation_map(h, y)")),
						quotient_ring.IdealQuotientProjectionDef.At(
							integers,
							W,
							b.TermAs[Complex]("permutation_map(g, y)")),
						quotient_ring.IdealQuotientProjectionDef.At(
							integers,
							W,
							b.TermAs[Complex]("permutation_map(h, y)"))))
			}))
		a.Show(
			"at the unramified W reduction is one to one on the Galois group",
			By(
				base[0],
				base[2],
				chosen,
				galoisF,
				unramifiedW,
				gRelative,
				hRelative,
				sameResidues,
				UnramifiedReductionInjective.At(F, E, P0, W, g, h)))
	}),
})}
