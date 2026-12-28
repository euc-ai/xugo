package tensor_array

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// TensorRowDecoupling — on a product with an independent input, deduct
// a lower bound on its cost from the upper bound on the mixed readings.
// A width L charged on both sides cancels. The two remaining savings
// s and t, from jets and residues, reduce the width charge of the row.
var TensorRowDecoupling = tensorRowDecouplingThm{family.Add(registry.ProofEntry{
	Name: "TensorRowDecoupling",
	Key:  "prop_b6c097c9d9b3a976",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀X Y:(D → num → group_ops(num)). " +
			"∀I J:(D → num → prod(real, real)). " +
			"∀G R:(D → num → cone_probe(A)). " +
			"∀f h g:(D → num → (num → num) → num). " +
			"∀k n:num. " +
			"∀M r W L s t:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | «on»(i)} ∈ U",
			"ultra_below(U, λi:D. «charge», «fresh»)",
			"ultra_below(U, «joint», λi:D. «bound»)",
		},
		Conclusion: "ultra_below(U, «row», λi:D. M * (r * W - s - t))",
		Abbrev: Abbrev{
			{Name: "on", Text: "λi:D. " +
				"    tensor_functional(K(i), ν(i), p(i)) ∧ " +
				"    cone_context_on(K(i), ν(i), C(i)) ∧ " +
				"    cone_context_on(K(i), ν(i), E(i)) ∧ " +
				"    (∀j:num. " +
				"        j < n ⇒ " +
				"        probe_on(K(i), ν(i), Y(i, j), J(i, j), R(i, j)) ∧ " +
				"        probe_argument(E(i), Y(i, j), J(i, j), g(i, j))) ∧ " +
				"    (∀j:num. " +
				"        j < k ⇒ " +
				"        probe_on(K(i), ν(i), X(i, j), I(i, j), G(i, j)) ∧ " +
				"        probe_argument(C(i), X(i, j), I(i, j), f(i, j)) ∧ " +
				"        probe_argument(E(i), X(i, j), I(i, j), h(i, j)))"},
			{Name: "fresh", Text: "λi:D. probe_list_cost(K(i), p(i), E(i), R(i), g(i), n)"},
			{Name: "row", Text: "λi:D. probe_list_cost(K(i), p(i), C(i), G(i), f(i), k)"},
			{Name: "joint", Text: "λi:D. " +
				"    probe_list_cost(K(i), " +
				"        p(i), " +
				"        cone_product(K(i), C(i), E(i)), " +
				"        λj:num. COND(j < n, R(i, j), G(i, j - n)), " +
				"        λj:num. " +
				"            COND(j < n, " +
				"                λx:(num → num). g(i, j, λv:num. x(C(i).arity + v)), " +
				"                λx:(num → num). " +
				"                    X(i, j - n).mul(f(i, j - n, λv:num. COND(v < C(i).arity, x(v), 0)), " +
				"                        h(i, j - n, λv:num. x(C(i).arity + v)))), " +
				"        n + k)"},
			{Name: "charge", Text: "M * (r * L + s + t)"},
			{Name: "bound", Text: "M * (r * (W + L))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			subtract := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). ∀x y z:(D → real). ∀a b:real.",
				Hypotheses: []string{
					"ultra_on(U)",
					"{i:D | y(i) + x(i) ≤ z(i)} ∈ U",
					"ultra_below(U, λi:D. a, y)",
					"ultra_below(U, z, λi:D. b)",
				},
				Conclusion: "ultra_below(U, x, λi:D. b - a)",
			},
				func(
					arg *Argument,
					U *Expr[Set[Set[D]]],
					x, y, z *Arrow[D, Real],
					a, b *Expr[Real],
					filter, comparison, independent, mixed Fact,
				) {
					lower := arg.Unfolded(independent, probe_limit.UltraBelowDef)
					below := arg.Unfolded(mixed, probe_limit.UltraBelowDef)
					laws := arg.Conjuncts(
						arg.Unfolded(filter, ultrafilter.UltraOnDef),
						"the empty set is small",
						"large sets are closed under intersections",
						"supersets of large sets are large",
						"either a set or its complement is large")
					arg.Do(Unfold(probe_limit.UltraBelowDef))
					arg.Fix("e")
					positive := arg.Assume()
					half := arg.TermAs[Real]("e / &2")
					small := arg.Have(
						"divide the tolerance between the readings",
						"&0 < e / &2",
						ByArith(positive))
					left := arg.Have(
						"the independent cost falls short of its lower bound by less than half the tolerance",
						"{i:D | a < y(i) + e / &2} ∈ U",
						By(lower.At(half), small))
					right := arg.Have(
						"the mixed cost exceeds its bound by less than half the tolerance",
						"{i:D | z(i) < b + e / &2} ∈ U",
						By(below.At(half), small))
					large := arg.Have(
						"impose both estimates where the costs are comparable",
						"{i:D | y(i) + x(i) ≤ z(i)} ∩ {i:D | a < y(i) + e / &2} ∩ {i:D | z(i) < b + e / &2} ∈ U",
						By(comparison, right, left, laws[1]))
					difference := arg.Have(
						"subtract the lower estimate for the independent cost",
						"∀i:D. y(i) + x(i) ≤ z(i) ∧ a < y(i) + e / &2 ∧ z(i) < b + e / &2 ⇒ x(i) < b - a + e",
						ByArith())
					included := arg.Have(
						"the difference bound holds throughout the intersection",
						"{i:D | y(i) + x(i) ≤ z(i)} ∩ {i:D | a < y(i) + e / &2} ∩ {i:D | z(i) < b + e / &2} ⊆ "+
							"{i:D | x(i) < b - a + e}",
						BySets(difference))
					arg.Show(
						"the bound holds along the filter",
						By(laws[2], large, included))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, site_tensor.SiteTensor[A, Fun[Nat, Real]], Real],
					C, E *Arrow[D, cone_context.ConeContext[A]],
					X, Y *Arrow2[D, Nat, group.GroupOps[Nat]],
					I, J *Arrow2[D, Nat, Prod[Real, Real]],
					G, R *Arrow2[D, Nat, cone_probe.ConeProbe[A]],
					f, h, g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
					k, n *Expr[Nat],
					M, r, W, L, s, t *Expr[Real],
					filter, admissible, independent, mixed Fact,
				) {
					decouple := a.Have(
						"decouple the two families at each admissible index",
						"∀i:D. «on»(i) ⇒ «fresh»(i) + «row»(i) ≤ «joint»(i)",
						Derive(func(b *Argument) {
							i := b.FixAs[D]("i")
							valid := b.Assume()
							b.Show(
								"attach the independent readings before the mixed readings",
								By(
									valid,
									term_circuit.ProbeListDecoupling.At(
										K.Apply(i),
										b.TermAs[Fun[A, Real]]("ν(i)"),
										b.TermAs[Fun[site_tensor.SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										C.Apply(i),
										E.Apply(i),
										b.TermAs[Fun[Nat, group.GroupOps[Nat]]]("X(i)"),
										b.TermAs[Fun[Nat, group.GroupOps[Nat]]]("Y(i)"),
										b.TermAs[Fun[Nat, Prod[Real, Real]]]("I(i)"),
										b.TermAs[Fun[Nat, Prod[Real, Real]]]("J(i)"),
										b.TermAs[Fun[Nat, cone_probe.ConeProbe[A]]]("G(i)"),
										b.TermAs[Fun[Nat, cone_probe.ConeProbe[A]]]("R(i)"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("f(i)"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("h(i)"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("g(i)"),
										k,
										n)))
						}))
					subset := a.Have(
						"every admissible index satisfies the cost comparison",
						"{i:D | «on»(i)} ⊆ {i:D | «fresh»(i) + «row»(i) ≤ «joint»(i)}",
						BySets(decouple))
					comparison := a.Have(
						"the comparison therefore holds on a large set",
						"{i:D | «fresh»(i) + «row»(i) ≤ «joint»(i)} ∈ U",
						By(admissible, subset, a.Unfolded(filter, ultrafilter.UltraOnDef)))
					cancel := a.Have(
						"the common width cancels and both savings remain",
						"M * (r * W - s - t) = «bound» - «charge»",
						ByArith())
					a.Show(
						"deduct the independent readings in the limit",
						cancel.Rw(),
						By(
							filter,
							comparison,
							independent,
							mixed,
							At(
								ctx.AtTypeVars(subtract, TypeBinder.BindD[D]()),
								U,
								a.TermAs[Fun[D, Real]]("«row»"),
								a.TermAs[Fun[D, Real]]("«fresh»"),
								a.TermAs[Fun[D, Real]]("«joint»"),
								a.TermAs[Real]("«charge»"),
								a.TermAs[Real]("«bound»"))))
				})
		}),
})}
