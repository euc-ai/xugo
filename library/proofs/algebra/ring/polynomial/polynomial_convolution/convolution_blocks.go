package polynomial_convolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvolutionMonomialBlocks — a monomial in two blocks evaluates as the
// product of their evaluations. Insert the factors of exponent zero, then
// translate the indices of the second block back to those of the first.
var ConvolutionMonomialBlocks = convolutionMonomialBlocksThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionMonomialBlocks",
	Key:  "prop_5f61318bd186bfe2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀k:num. ∀v:(num → A). ∀m:(num → num).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀i:num. i < 2 * k ⇒ v(i) ∈ R.carrier",
			"m ∈ monomials(«S»)",
		},
		Conclusion: "monomial_eval(R, v, m) = " +
			"module_sum(R.mul, R.one, «I», «term») * module_sum(R.mul, R.one, «I», λi:num. «term»(k + i))",
		Abbrev: Abbrev{
			{Name: "term", Text: "λi:num. monoid_pow(R.mul, R.one, v(i), m(i))"},
			{Name: "I", Text: "{i:num | i < k}"},
			{Name: "J", Text: "image(λi:num. k + i, «I»)"},
			{Name: "S", Text: "{i:num | i < 2 * k}"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			k *Expr[Nat],
			v *Arrow[Nat, A],
			m *Arrow[Nat, Nat],
			ring, values, monomial Fact,
		) {
			monoid := comm_ring.MulMonoidOn.Read(ring)
			S := a.TermAs[Set[Nat]]("«S»")
			I := a.TermAs[Set[Nat]]("«I»")
			J := a.TermAs[Set[Nat]]("«J»")
			shift := a.TermAs[Fun[Nat, Nat]]("λi:num. k + i")
			term := a.TermAs[Fun[Nat, A]]("«term»")
			support := a.Have(
				"All nonzero exponents lie in S and every other factor is one",
				"fun_support(0, m) ⊆ «S» ∧ (∀i:num. i ∈ «S» ∧ i ∉ fun_support(0, m) ⇒ «term»(i) = R.one)",
				BySets(monomial, polynomial_algebra.MonomialSupport.At(S, m), comm_monoid.MonoidPowDef))
			powers := a.Have(
				"Each power in the product belongs to the ring",
				"∀i:num. i < 2 * k ⇒ «term»(i) ∈ R.carrier",
				By(values, comm_monoid.PowIn.Read(monoid)))
			full := a.Have(
				"Include the unit factors to take the product over all variables",
				"monomial_eval(R, v, m) = module_sum(R.mul, R.one, «S», «term»)",
				Simp(Fwd(polynomial_algebra_evaluation.MonomialEvalDef)),
				By(
					powers,
					support,
					num_segment.FiniteBelowStrict,
					finite_sum.ModuleSumSupport.Read(monoid).At(S, a.TermAs[Set[Nat]]("fun_support(0, m)"), term)))
			upper := a.Have(
				"The translate of I by k is the upper half of S",
				"∀i:num. i ∈ «J» ⇔ k ≤ i ∧ i < 2 * k",
				Simp(Fwd(set_basic.InImage)),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Iff()
					b.Forward(
						"Adding k takes each index of I into the upper half",
						func(c *Argument, image Fact) {
							c.Show(
								"The translated index lies between k and 2k",
								ByArith(image))
						})
					b.Backward(
						"Subtracting k gives a preimage in I",
						func(c *Argument, bounds Fact) {
							c.Show(
								"Adding k recovers i",
								Witness(c.TermAs[Nat]("i - k")),
								ByArith(bounds))
						})
				}))
			cover := a.Have(
				"The two blocks cover all variables",
				"«S» = «I» ∪ «J»",
				Simp(Fwd(set_basic.Extension), Fwd(set_basic.InUnion)),
				ByArith(upper))
			apart := a.Have(
				"The first block ends before the second starts",
				"disjoint(«I», «J»)",
				Simp(Fwd(set_algebra.InDisjoint)),
				ByArith(upper))
			injective := a.Have(
				"Translation by k preserves distinct indices",
				"injective_on(«I», λi:num. k + i)",
				Simp(Fwd(functions.InjectiveOnDef)),
				ByArith())
			shifted := a.Have(
				"Each translated index still gives a ring element",
				"∀i:num. i < k ⇒ «term»(k + i) ∈ R.carrier",
				ByArith(powers))
			second := a.Have(
				"Index the second product by the same set as the first",
				"module_sum(R.mul, R.one, «J», «term») = module_sum(R.mul, R.one, «I», λi:num. «term»(k + i))",
				By(
					shifted,
					injective,
					num_segment.FiniteBelowStrict,
					finite_sum.ModuleSumImage.Read(monoid).At(I, shift, term)))
			both := a.Have(
				"All factors on either block belong to the ring",
				"∀i:num. i ∈ «I» ∨ i ∈ «J» ⇒ «term»(i) ∈ R.carrier",
				ByArith(upper, powers))
			a.Show(
				"Split the full product over the two disjoint blocks",
				Simp(Fwd(full), Fwd(cover), Rev(second)),
				By(
					apart,
					both,
					num_segment.FiniteBelowStrict,
					finite_set.FiniteImage.At(shift, I),
					finite_sum.ModuleSumDisjointUnion.Read(monoid).At(I, J, term)))
		}),
})}
