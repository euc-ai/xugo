package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// MeshLimit passes from the gain on finite radial meshes to
// the logarithmic bound. For each window tolerance both comparisons must
// hold for the same query cost G. The lower comparison may still have
// an error tending to zero along the outer ultrafilter.
var MeshLimit = meshLimitThm{family.Add(registry.ProofEntry{
	Name: "MeshLimit",
	Key:  "prop_84720d192c7a756b",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(set(num)). ∀W:(num → set(set(D))). ∀X:(prod(num, D) → real). ∀l u d C:real.",
		Hypotheses: []string{
			"ultra_on(V)",
			"ultra_on(ultra_iterate(V, W))",
			"&0 < l",
			"l < u",
			"&0 < d",
			"&0 ≤ C",
			"∀e:real. " +
				"    &0 < e ⇒ " +
				"    ∃δ:real. " +
				"        &0 < δ ∧ " +
				"        (∀q m s:num. " +
				"            0 < q ∧ " +
				"            0 < s ∧ " +
				"            d / &q < δ ∧ " +
				"            l + d / &q ≤ «r»(q, m, 0) ∧ " +
				"            «r»(q, m, s) + d / &q ≤ u ⇒ " +
				"            ∃G:(num → D → real). " +
				"                (∀a:real. " +
				"                    &0 < a ⇒ " +
				"                    {b:num | ultra_below(W(b), λi:D. C * «mesh»(q, m, s), λi:D. G(b, i) + a)} ∈ " +
				"                    V) ∧ " +
				"                ultra_below(ultra_iterate(V, W), " +
				"                    λz:prod(num, D). G(fst(z), snd(z)), " +
				"                    λz:prod(num, D). X(z) + e))",
		},
		Conclusion: "ultra_below(ultra_iterate(V, W), λz:prod(num, D). C * log(u / l), X)",
		Abbrev: Abbrev{
			{Name: "r", Text: "λq m j:num. &(m+j) * (d / &q)"},
			{Name: "mesh", Text: "λq m s:num. Σ_{j<s} «r»(q,m,j) * (&1 / «r»(q,m,j) - &1 / «r»(q,m,j+1))"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Set[Nat]]],
			W *Arrow2[Nat, Set[D], Bool],
			X *Arrow[Prod[Nat, D], Real],
			l, u, d, C *Expr[Real],
			outer, pairs, positive, band, scale, nonnegative, compare Fact,
		) {
			type point = Prod[Nat, D]
			U := a.TermAs[Set[Set[point]]]("ultra_iterate(V, W)")
			close := a.Have(
				"Split the tolerance among the mesh, the window comparison and the filter order",
				"∀e:real. &0 < e ⇒ {z:prod(num, D) | C * log(u / l) < X(z) + e} ∈ ultra_iterate(V, W)",
				Derive(func(b *Argument) {
					b.FixAs[Real]("e")
					errorPositive := b.Assume()
					third := b.TermAs[Real]("e / &3")
					part := b.Have(
						"Each allowance is positive",
						"&0 < e / &3",
						ByArith(errorPositive))
					_, fine := b.UnpackAs[Real](GroupPremises(part, compare.At(third)), "δ")
					grid := b.Conjuncts(
						fine,
						"The permitted spacing is positive",
						"Every finer interior grid admits both comparisons")
					h, choice := b.LetAs[Real]("h", "min(δ, e / (&3 * (C + &1)))")
					room := b.Have(
						"Keep the mesh loss small even when C vanishes",
						"&0 < h ∧ h ≤ δ ∧ C * h ≤ e / &3",
						ByArith(choice, grid[0], errorPositive, nonnegative))
					q, m, s, mesh := b.Unpack3As[Nat, Nat, Nat](
						GroupPremises(positive, band, scale, room, real_exp_log.LogMeshSum.At(l, u, d, h)),
						"q", "m", "s")
					inside := b.Have(
						"The selected mesh satisfies the two endpoint margins",
						"0 < q ∧ 0 < s ∧ d / &q < δ ∧ l + d / &q ≤ «r»(q, m, 0) ∧ «r»(q, m, s) + d / &q ≤ u",
						ByArith(room, mesh))
					G, bounds := b.UnpackAs[Fun2[Nat, D, Real]](
						GroupPremises(inside, grid[1].At(q, m, s)), "G")
					lower := b.Have(
						"Pass the lower bound on the query cost to the iterated filter",
						"ultra_below(ultra_iterate(V, W), "+
							"    λz:prod(num, D). C * «mesh»(q, m, s), "+
							"    λz:prod(num, D). G(fst(z), snd(z)))",
						By(
							outer,
							bounds,
							probe_limit.UltraIterateClass.At(V, W,
								b.TermAs[Fun2[Nat, D, Real]]("λb:num. λi:D. C * «mesh»(q, m, s)"), G)))
					gain := b.TermAs[Fun[point, Real]]("λz:prod(num, D). C * «mesh»(q, m, s)")
					window := b.TermAs[Fun[point, Real]]("λz:prod(num, D). X(z) + e / &3")
					upper := b.Have(
						"Compare that same query cost with the window reading",
						"ultra_below(ultra_iterate(V, W), "+
							"    λz:prod(num, D). C * «mesh»(q, m, s), "+
							"    λz:prod(num, D). X(z) + e / &3)",
						By(
							pairs,
							bounds,
							lower,
							probe_limit.UltraBelowTransitive.At(U, gain,
								b.TermAs[Fun[point, Real]]("λz:prod(num, D). G(fst(z), snd(z))"), window)))
					large := b.Have(
						"Use another third to turn the order into a strict inequality on a large set",
						"{z:prod(num, D) | C * «mesh»(q, m, s) < X(z) + e / &3 + e / &3} ∈ ultra_iterate(V, W)",
						By(upper, part, probe_limit.UltraBelowDef.At(U, gain, window)))
					estimate := b.Have(
						"The final third covers the weighted logarithmic error",
						"∀z:prod(num, D). C * «mesh»(q, m, s) < X(z) + e / &3 + e / &3 ⇒ C * log(u / l) < X(z) + e",
						ByArith(nonnegative, errorPositive, room, mesh))
					b.Show(
						"Pass to the larger comparison set",
						By(
							pairs,
							large,
							estimate,
							ultrafilter.UltraSuperset.At(
								U,
								b.TermAs[Set[point]]("{z:prod(num, D) | C * «mesh»(q, m, s) < X(z) + e / &3 + e / &3}"),
								b.TermAs[Set[point]]("{z:prod(num, D) | C * log(u / l) < X(z) + e}"))))
				}))
			a.Show(
				"Every positive tolerance works",
				By(close, probe_limit.UltraBelowDef))
		}),
})}
