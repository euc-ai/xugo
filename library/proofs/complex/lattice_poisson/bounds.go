// bounds.go — the integer vectors are the integer sequences vanishing from n
// on, a phase has modulus 1, and finitely many positive widths with
// nonnegative sizes beside them lie in one interval [α, ρ].

package lattice_poisson

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// PoissonIndicesZeroTail — the integer vectors of dimension n are the integer
// sequences that vanish from n on: a function indexed by the coordinates below
// n takes any integer there and the default 0 beyond.
var PoissonIndicesZeroTail = poissonIndicesZeroTailThm{family.Add(registry.ProofEntry{
	Name: "PoissonIndicesZeroTail",
	Key:  "prop_8c0be260aa23391d",
	Build: family.Theorem(
		"∀n:num. poisson_indices(n) = {k:num → int | ∀j:num. n ≤ j ⇒ k(j) = int_of_num(0)}",
		func(arg *Argument, n *Expr[Nat]) {
			arg.Show(
				"off the coordinates below n an indexed function takes the default 0",
				Simp(Fwd(PoissonIndicesDef), Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(nat_order.NotLessEq))
		}),
})}

// PoissonPhaseUnit — a phase e^{2πi⟨u, w⟩} has modulus 1, its exponent being
// i times a real number.
var PoissonPhaseUnit = poissonPhaseUnitThm{family.Add(registry.ProofEntry{
	Name: "PoissonPhaseUnit",
	Key:  "prop_a0ed86a42c9b6639",
	Build: family.Theorem(
		"∀n:num. ∀u w:(num → real). |poisson_phase(n, u, w)| = &1",
		func(arg *Argument, n *Expr[Nat], u, w *Arrow[Nat, Real]) {
			arg.Show(
				"e^{iθ} has modulus 1",
				Simp(Fwd(PoissonPhaseDef)),
				By(complex_exp.AbsExpIOfReal))
		}),
})}

// PoissonWidthBounds — n positive widths t(j), each with a nonnegative size
// s(j), lie in one interval [α, ρ] with α > 0 and ρ ≥ 1 that also bounds the
// sizes: α = 1/(1 + Σ 1/t(j)) and ρ = 1 + Σ (t(j) + s(j)), each term of a sum
// of nonnegative terms being at most the sum.
var PoissonWidthBounds = poissonWidthBoundsThm{family.Add(registry.ProofEntry{
	Name: "PoissonWidthBounds",
	Key:  "prop_8c29958231c159b1",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀t s:(num → real).",
		Hypotheses: []string{
			"∀j:num. j < n ⇒ &0 < t(j)",
			"∀j:num. j < n ⇒ &0 ≤ s(j)",
		},
		Conclusion: "∃α ρ:real. &0 < α ∧ &1 ≤ ρ ∧ (∀j:num. j < n ⇒ α ≤ t(j) ∧ t(j) ≤ ρ ∧ s(j) ≤ ρ)",
	}, func(arg *Argument, n *Expr[Nat], t, s *Arrow[Nat, Real], positive, sized Fact) {
		below := arg.TermAs[Set[Nat]]("{j:num | j < n}")
		α, αDef := arg.LetAs[Real]("α", "&1 / (&1 + Σ_{j<n} &1 / t(j))")
		ρ, ρDef := arg.LetAs[Real]("ρ", "&1 + Σ_{j<n} (t(j) + s(j))")
		reciprocals := arg.TermAs[Fun[Nat, Real]]("λj:num. &1 / t(j)")
		sizes := arg.TermAs[Fun[Nat, Real]]("λj:num. t(j) + s(j)")
		reciprocalsPositive := arg.Have(
			"the 1/t(j) below n are nonnegative",
			"∀j:num. j ∈ {j:num | j < n} ⇒ &0 ≤ &1 / t(j)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inRange := c.Assume()
				c.Show(
					"t(j) > 0",
					ByArith(GroupPremises(inRange, positive.At(j))))
			}))
		sizesPositive := arg.Have(
			"and so are the t(j) + s(j)",
			"∀j:num. j ∈ {j:num | j < n} ⇒ &0 ≤ t(j) + s(j)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inRange := c.Assume()
				c.Show(
					"t(j) > 0 and s(j) ≥ 0",
					ByArith(GroupPremises(inRange, positive.At(j)), GroupPremises(inRange, sized.At(j))))
			}))
		reciprocalSum := arg.TermAs[Real]("Σ_{j<n} &1 / t(j)")
		sizeSum := arg.TermAs[Real]("Σ_{j<n} (t(j) + s(j))")
		αPositive := arg.Have(
			"α is positive",
			"&0 < α",
			ByArith(αDef, reciprocalsPositive, real_sum.Nonneg.At(below, reciprocals)))
		ρLarge := arg.Have(
			"ρ is at least 1",
			"&1 ≤ ρ",
			ByArith(ρDef, sizesPositive, real_sum.Nonneg.At(below, sizes)))
		widths := arg.Have(
			"the widths t(j) lie in [α, ρ], and the sizes s(j) are at most ρ",
			"∀j:num. j < n ⇒ α ≤ t(j) ∧ t(j) ≤ ρ ∧ s(j) ≤ ρ",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				jBelow := c.Assume()
				inRange := c.Have(
					"j lies below n",
					"j ∈ {j:num | j < n}",
					By(jBelow))
				c.Show(
					"each term is at most the sum of the nonnegative terms",
					ByArith(
						αDef,
						ρDef,
						jBelow,
						positive.At(j),
						sized.At(j),
						real_sum.Nonneg.At(below, reciprocals),
						c.Have(
							"1/t(j) is at most the sum of the 1/t(i)",
							"&1 / t(j) ≤ Σ_{j<n} &1 / t(j)",
							By(
								num_segment.FiniteBelowStrict.At(n),
								reciprocalsPositive,
								inRange,
								real_order_ring.LessEqRefl.At(reciprocalSum),
								real_sum.TermBound.At(below, reciprocals, reciprocalSum, j))),
						c.Have(
							"t(j) + s(j) is at most the sum",
							"t(j) + s(j) ≤ Σ_{j<n} (t(j) + s(j))",
							By(
								num_segment.FiniteBelowStrict.At(n),
								sizesPositive,
								inRange,
								real_order_ring.LessEqRefl.At(sizeSum),
								real_sum.TermBound.At(below, sizes, sizeSum, j)))))
			}))
		arg.Take(α)
		arg.Take(ρ)
		arg.Show(
			"α and ρ bound the widths and the sizes",
			By(αPositive, ρLarge, widths))
	}),
})}
