package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

// UltraBelowIncrements — if each term is bounded along U by the next
// increment of b and b starts nonnegative along U, then the final value
// bounds the whole sum. Sum the increments and telescope at each index.
var UltraBelowIncrements = ultraBelowIncrementsThm{family.Add(registry.ProofEntry{
	Name: "UltraBelowIncrements",
	Key:  "prop_51c3d3d0b50109e1",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀S:set(B). " +
			"∀δ:(num → B). " +
			"∀r:num. " +
			"∀a:(B → D → real). " +
			"∀b:(num → D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"S = image(δ, {j:num | j < r})",
			"injective_on({j:num | j < r}, δ)",
			"ultra_below(U, λi:D. &0, b(0))",
			"∀j:num. j < r ⇒ ultra_below(U, λi:D. a(δ(j), i) + b(j, i), b(suc(j)))",
		},
		Conclusion: "ultra_below(U, λi:D. Σ_{P∈S} a(P, i), b(r))",
		Abbrev: Abbrev{
			{Name: "initial", Text: "λi:D. &0 < b(0, i) + e / &2"},
			{Name: "total", Text: "λi:D. Σ_{j<r} a(δ(j), i) < Σ_{j<r} (b(j + 1, i) - b(j, i)) + e / &2"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		S *Expr[Set[B]],
		δ *Arrow[Nat, B],
		r *Expr[Nat],
		a *Arrow2[B, D, Real],
		b *Arrow2[Nat, D, Real],
		filter, image, injective, start, step Fact,
	) {
		each := arg.Have(
			"Each term is bounded by the corresponding increment",
			"∀j:num. j ∈ {k:num | k < r} ⇒ ultra_below(U, a(δ(j)), λi:D. b(j + 1, i) - b(j, i))",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inside := c.Assume()
				c.Do(Simp(Fwd(UltraBelowDef)))
				c.FixAs[Real]("e")
				positive := c.Assume()
				shift := c.Have(
					"Subtracting the preceding value preserves the tolerance",
					"∀i:D. a(δ(j), i) + b(j, i) < b(suc(j), i) + e ⇔ a(δ(j), i) < b(j + 1, i) - b(j, i) + e",
					ByArith())
				c.Show(
					"Use the step bound at this tolerance",
					Simp(Rev(shift)),
					BySets(
						step.At(j),
						positive,
						inside,
						UltraBelowDef.At(
							U, c.TermAs[Fun[D, Real]]("λi:D. a(δ(j), i) + b(j, i)"), c.TermAs[Fun[D, Real]]("b(suc(j))"))))
			}))
		indices := arg.TermAs[Set[Nat]]("{j:num | j < r}")
		summed := arg.Have(
			"Sum the comparisons over the first r indices",
			"ultra_below(U, λi:D. Σ_{j<r} a(δ(j), i), λi:D. Σ_{j<r} (b(j + 1, i) - b(j, i)))",
			By(
				filter,
				each,
				num_segment.FiniteBelowStrict.At(r),
				UltraBelowFiniteSum.At(
					U,
					indices,
					arg.TermAs[Fun2[Nat, D, Real]]("λj:num. a(δ(j))"),
					arg.TermAs[Fun2[Nat, D, Real]]("λj:num. λi:D. b(j + 1, i) - b(j, i)"))))
		arg.Do(Simp(Fwd(UltraBelowDef)))
		arg.FixAs[Real]("e")
		positive := arg.Assume()
		half := arg.TermAs[Real]("e / &2")
		estimates := arg.Have(
			"Allow half the tolerance for the starting value and half for the sum",
			"{i:D | «initial»(i)} ∈ U ∧ {i:D | «total»(i)} ∈ U",
			ByArith(
				positive,
				arg.Unfolded(start, UltraBelowDef).At(half),
				arg.Unfolded(summed, UltraBelowDef).At(half)))
		combine := arg.Have(
			"Where both estimates hold, the end value bounds the sum within e",
			"∀i:D. «initial»(i) ∧ «total»(i) ⇒ Σ_{P∈S} a(P, i) < b(r, i) + e",
			Derive(func(c *Argument) {
				c.FixAs[D]("i")
				both := c.Assume()
				term := c.TermAs[Fun[B, Real]]("λP:B. a(P, i)")
				reindex := c.Have(
					"The enumeration counts each element of S once",
					"Σ_{P∈S} a(P, i) = Σ_{j<r} a(δ(j), i)",
					By(image, injective, real_sum.Image.At(indices, δ, term), functions.ComposeApply.At(term, δ)))
				c.Show(
					"Telescope the increments and cancel the starting value",
					ByArith(reindex, both, real_sum.TelescopeBelow.At(c.TermAs[Fun[Nat, Real]]("λj:num. b(j, i)"), r)))
			}))
		inclusion := arg.Have(
			"The comparison set contains the intersection",
			"{i:D | «initial»(i)} ∩ {i:D | «total»(i)} ⊆ {i:D | Σ_{P∈S} a(P, i) < b(r, i) + e}",
			BySets(combine))
		arg.Show(
			"Large sets are closed under intersection and enlargement",
			By(filter, inclusion, estimates, ultrafilter.UltraOnDef.At(U)))
	}),
})}
