package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PortFlowBoundaryBalance — a port flow sums to zero over its openings:
// summed vertex by vertex its values at all the darts vanish, and off the
// openings σ pairs the darts with opposite values, so the interior sum is its
// own negative.
var PortFlowBoundaryBalance = portFlowBoundaryBalanceThm{family.Add(registry.ProofEntry{
	Name:    "PortFlowBoundaryBalance",
	Key:     "prop_6400e8b9997fad55",
	Reading: "Every port flow has zero total over its specified openings.",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀f:(prod(num, num) → real).",
		Hypotheses: []string{"port_map_on(V, σ)", "port_flow(V, σ, C, f)", "C ⊆ port_open(V, σ)"},
		Conclusion: "sum(C, f) = &0",
	}, portFlowBoundaryBalanceSections),
})}

func portFlowBoundaryBalanceSections(ctx *Script, headline string) *GoalStackNode {
	allDarts := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀f:(prod(num, num) → real).",
		Hypotheses: []string{"port_map_on(V, σ)", "port_flow(V, σ, C, f)"},
		Conclusion: "sum(port_darts(V), f) = &0",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		f *Arrow[dart, Real],
		mapped, flow Fact,
	) {
		finite := a.Have(
			"The patch has finitely many vertices",
			"finite(V)",
			By(mapped, PortMapOnDef.At(V, σ)))
		localBalances := a.Have(
			"The four values at each vertex sum to zero",
			"∀v:num. v ∈ V ⇒ Σ_{i<4} f((v, i)) = &0",
			By(flow, PortFlowDef.At(V, σ, C, f)))
		vertexTotal := a.TermAs[Fun[Nat, Real]]("λv:num. Σ_{i<4} f((v, i))")
		a.Show(
			"All dart values sum to the sum of the zero vertex totals",
			By(finite, localBalances, PortDartSum.At(V, f), real_sum.EqZero.At(V, vertexTotal)))
	})
	interiorDarts := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀f:(prod(num, num) → real).",
		Hypotheses: []string{"port_map_on(V, σ)", "port_flow(V, σ, C, f)", "C ⊆ port_open(V, σ)"},
		Conclusion: "sum(port_darts(V) ∖ C, f) = &0",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		f *Arrow[dart, Real],
		mapped, flow, openings Fact,
	) {
		opposes := a.Have(
			"At every dart off the selected boundary the pair values oppose",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ C ⇒ f(d) = -f(σ(d))",
			By(flow, PortFlowDef.At(V, σ, C, f)))
		paired := a.Have(
			"The pairing reindexes the interior and reverses its values",
			Statement{
				Binders:    "∀d:prod(num, num).",
				Hypotheses: []string{"d ∈ port_darts(V) ∖ C"},
				Conclusion: "σ(d) ∈ port_darts(V) ∖ C ∧ σ(σ(d)) = d ∧ -f(σ(d)) = f(d)",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				inside := b.Assume()
				b.Show(
					"σ pairs the darts off the openings among themselves, and f opposes across each pair",
					BySets(mapped, openings, inside, opposes.At(d), PortMateOffOpenings.At(V, σ, C, d)))
			}))
		indices := a.TermAs[Set[dart]]("port_darts(V) ∖ C")
		minus := a.TermAs[Fun[dart, Real]]("λd:prod(num, num). -f(d)")
		sumNeg := a.Have(
			"Reindexing changes the sum into the sum of the negated values",
			"sum(port_darts(V) ∖ C, f) = Σ_{d∈port_darts(V) ∖ C} -f(d)",
			Simp(Fwd(real_sum.RealSumDef)),
			By(
				paired,
				real_ring.MonoidalAdd,
				monoidal.Reindex.At(a.TermAs[Op[Real]]("real_add"), indices, indices, f, minus, σ, σ)))
		a.Show(
			"The interior sum equals its own negative",
			ByArith(sumNeg, real_sum.Neg.At(f, indices)))
	})
	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		f *Arrow[dart, Real],
		mapped, flow, openings Fact,
	) {
		darts := a.TermAs[Set[dart]]("port_darts(V)")
		inside := a.TermAs[Set[dart]]("port_darts(V) ∖ C")
		finite := a.Have(
			"There are finitely many darts, four over each of finitely many vertices",
			"finite(port_darts(V))",
			By(mapped, PortMapOnDef.At(V, σ), PortDartsFinite.At(V)))
		included := a.Have(
			"Every selected opening is a dart",
			"C ⊆ port_darts(V)",
			BySets(openings, PortOpenDef.At(V, σ)))
		partition := a.Have(
			"The boundary and interior form a disjoint finite partition",
			"finite(C) ∧ "+
				"finite(port_darts(V) ∖ C) ∧ "+
				"disjoint(C, port_darts(V) ∖ C) ∧ "+
				"port_darts(V) = C ∪ (port_darts(V) ∖ C)",
			BySets(
				finite,
				included,
				finite_set.FiniteSubset.At(C, darts),
				finite_set.FiniteSubset.At(inside, darts)))
		partitionSum := a.Have(
			"The sum over all darts splits into the boundary sum and the interior sum",
			"sum(port_darts(V), f) = sum(C, f) + sum(port_darts(V) ∖ C, f)",
			By(partition, real_sum.Union.At(C, inside, f)))
		a.Show(
			"The vertex balances make the total vanish and opposition cancels "+
				"the interior, so the selected openings carry zero net flow",
			ByArith(
				mapped,
				flow,
				openings,
				partitionSum,
				At(allDarts, V, σ, C, f),
				At(interiorDarts, V, σ, C, f)))
	})
}
