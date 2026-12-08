package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CoordinateSwap — exchanging two active coordinates gives a smooth linear
// involution whose derivative is the exchange itself.
var CoordinateSwap = coordinateSwapThm{family.Add(registry.ProofEntry{
	Name: "CoordinateSwap",
	Key:  "prop_4e6dd96427b03603",
	Build: family.Theorem(Statement{
		Binders:    "∀n i j:num.",
		Hypotheses: []string{"i < n", "j < n"},
		Conclusion: "vec_linear(«swap») ∧ " +
			"(∀x:(num → real). «swap»(«swap»(x)) = x) ∧ " +
			"(∀x:(num → real). vec⟨n⟩(x) ⇒ vec⟨n⟩(«swap»(x))) ∧ " +
			"vec_smooth_map_on⟨n, n⟩({x:num → real | vec⟨n⟩(x)}, «swap») ∧ " +
			"(∀x:(num → real). vec⟨n⟩(x) ⇒ vec_derivative_at⟨n, n⟩(«swap», x, «swap»))",
		Abbrev: Abbrev{
			{Name: "swap", Text: "λx:(num → real). λk:num. x(COND(k = i, j, COND(k = j, i, k)))"},
		},
	}, func(a *Argument, n, i, j *Expr[Nat], given Fact) {
		type point = Fun[Nat, Real]
		indices := a.Conjuncts(
			given,
			"i is active",
			"j is active")
		swap := a.TermAs[Fun[point, point]]("«swap»")
		carrier := a.TermAs[Set[point]]("{x:num → real | vec⟨n⟩(x)}")
		linear := a.Have(
			"reindexing commutes with pointwise addition and scalar multiplication",
			"vec_linear(«swap»)",
			Unfold(vec_space.VecLinearDef),
			Unfold(vec_space.VecAddDef),
			Unfold(vec_space.VecScalarMulDef))
		involutive := a.Have(
			"exchanging the same pair twice restores every coordinate",
			"∀x:(num → real). «swap»(«swap»(x)) = x",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				b.Do(Funext())
				b.FixAs[Nat]("k")
				b.Do(ByArith())
			}))
		preserves := a.Have(
			"the exchange fixes every coordinate past the active range",
			"∀x:(num → real). vec⟨n⟩(x) ⇒ vec⟨n⟩(«swap»(x))",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				vector := b.Assume()
				zeroPast := b.Unfolded(vector, vec_space.VecDef)
				b.Do(Unfold(vec_space.VecDef))
				k := b.FixAs[Nat]("k")
				past := b.Assume()
				b.Do(ByArith(zeroPast.At(k), indices[0], indices[1], past))
			}))
		smooth := a.Have(
			"every output coordinate is a fixed smooth coordinate of the input",
			"vec_smooth_map_on⟨n, n⟩({x:num → real | vec⟨n⟩(x)}, «swap»)",
			Unfold(SmoothMapOnDef),
			SplitConj(
				Case(
					"the map preserves the vector carrier",
					Derive(func(b *Argument) {
						x := b.FixAs[point]("x")
						vector := b.Assume()
						b.Do(BySets(vector, preserves.At(x)))
					})),
				Case(
					"each output coordinate is a coordinate projection",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("k")
						b.Assume()
						index := b.TermAs[Nat]("COND(k = i, j, COND(k = j, i, k))")
						b.Do(BySets(SmoothCoordinate.At(n, carrier, index)))
					})),
			))
		derivative := a.Have(
			"a linear carrier map is its own derivative at each vector",
			"∀x:(num → real). vec⟨n⟩(x) ⇒ vec_derivative_at⟨n, n⟩(«swap», x, «swap»)",
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				vector := b.Assume()
				b.Do(By(linear, preserves, vector, At(vec_derivative.VecDerivativeLinear, n, n, swap, x)))
			}))
		a.Show(
			"the exchange has the asserted properties",
			By(linear, involutive, preserves, smooth, derivative))
	}),
})}
