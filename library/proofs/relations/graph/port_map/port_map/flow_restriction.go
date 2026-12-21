package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// BalancedFlowExists — on a connected port map, values on a set of openings
// that sum to zero extend to a flow: list the openings in order and lift the
// values along OpenRouting's linear lift.
var BalancedFlowExists = balancedFlowExistsThm{family.Add(registry.ProofEntry{
	Name: "BalancedFlowExists",
	Key:  "prop_462ff24b7fc266ba",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀f:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"C ⊆ port_open(V, σ)",
			"sum(C, f) = &0",
		},
		Conclusion: "∃x:(prod(num, num) → real). " +
			"    port_flow(V, σ, C, x) ∧ ∀d:prod(num, num). d ∈ C ⇒ x(d) = f(d)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		f *Arrow[dart, Real],
		mapped, connected, openings, balanced Fact,
	) {
		count := a.TermAs[Nat]("card(C)")
		indices := a.TermAs[Set[Nat]]("{i:num | i < card(C)}")
		b, _, routing := a.Obtain2As[Fun[Nat, dart], Fun2[dart, Nat, Real]](
			"list the openings as b(0), b(1), … and take the linear lift w of OpenRouting",
			"∃b:(num → prod(num, num)). ∃w:(prod(num, num) → num → real). "+
				"    port_boundary(card(C), b) = C ∧ "+
				"    (∀x y:(num → real). "+
				"        sum({i:num | i < card(C)}, x) = &0 ∧ sum({i:num | i < card(C)}, y) = &0 ⇒ "+
				"        port_flow(V, σ, C, port_lift(card(C), w, x)) ∧ "+
				"        (∀i:num. i < card(C) ⇒ port_lift(card(C), w, x, b(i)) = x(i)))",
			By(mapped, connected, openings, OpenRouting.At(V, σ, C, count)))
		parts := a.Conjuncts(
			routing,
			"b lists the openings",
			"a balanced sequence lifts to a flow taking its values")
		onto := a.Have(
			"the openings are the values of b below card(C)",
			"image(b, {i:num | i < card(C)}) = C",
			By(parts[0], PortBoundaryDef.At(count, b)))
		listed := a.Have(
			"there are card(C) indices",
			"finite({i:num | i < card(C)}) ∧ card({i:num | i < card(C)}) = card(C)",
			By(
				num_segment.FiniteBelowStrict.At(count),
				num_segment.HasSizeBelowStrict.At(count),
				cardinality.CardOfSized.At(indices, count)))
		distinct := a.Have(
			"so b lists distinct openings",
			"injective_on({i:num | i < card(C)}, b)",
			By(onto, listed, cardinality.ImageImpInjectiveGen.At(indices, C, b)))
		fb := a.TermAs[Fun[Nat, Real]]("f ∘ b")
		reindexed := a.Have(
			"the sequence f ∘ b sums to the total of f over the openings, zero",
			"sum({i:num | i < card(C)}, f ∘ b) = &0",
			By(distinct, onto, balanced, real_sum.Image.At(indices, b, f)))
		lifted := a.Have(
			"its lift is a flow taking the value f(b(i)) at b(i)",
			"port_flow(V, σ, C, port_lift(card(C), w, f ∘ b)) ∧ "+
				"(∀i:num. i < card(C) ⇒ port_lift(card(C), w, f ∘ b, b(i)) = f(b(i)))",
			By(reindexed, parts[1].At(fb, fb), functions.ComposeApply))
		a.Take(a.TermAs[Fun[dart, Real]]("port_lift(card(C), w, f ∘ b)"))
		a.Show(
			"every opening is some b(i)",
			BySets(lifted, onto))
	}),
})}

// PortInternalMap — the pairs of σ inside a set U of vertices form a port map
// on U: port_internal(U, σ) keeps a pair whose two darts lie over U and fixes
// every other dart.
var PortInternalMap = portInternalMapThm{family.Add(registry.ProofEntry{
	Name: "PortInternalMap",
	Key:  "prop_fe706f73f017bb66",
	Build: family.Theorem(Statement{
		Binders:    "∀V U:set(num). ∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{"port_map_on(V, σ)", "U ⊆ V"},
		Conclusion: "port_map_on(U, port_internal(U, σ))",
	}, func(
		a *Argument,
		V, U *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		mapped, included Fact,
	) {
		τ := a.TermAs[Fun[dart, dart]]("port_internal(U, σ)")
		finite := a.Have(
			"U is finite, lying in V",
			"finite(U)",
			By(mapped, included, PortMapOnDef.At(V, σ), finite_set.FiniteSubset.At(U, V)))
		darts := a.Have(
			"the darts over U are darts over V",
			"port_darts(U) ⊆ port_darts(V)",
			By(included, PortDartsMonotone.At(U, V)))
		outside := a.Have(
			"port_internal(U, σ) fixes the darts not over U",
			"∀d:prod(num, num). d ∉ port_darts(U) ⇒ port_internal(U, σ, d) = d",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				out := b.Assume()
				b.Show(
					"a dart not over U is no inside pair",
					By(out, PortInternalDef.At(U, σ, d)))
			}))
		inside := a.Have(
			"on the darts over U it is an involution",
			Statement{
				Binders: "∀d:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_darts(U)",
				},
				Conclusion: "port_internal(U, σ, d) ∈ port_darts(U) ∧ " +
					"port_internal(U, σ, port_internal(U, σ, d)) = d",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				over := b.Assume()
				twice := b.Have(
					"σ returns σ(d) to d, d being a dart over V",
					"σ(σ(d)) = d",
					BySets(over, darts, mapped, PortMapOnDef.At(V, σ)))
				b.Cases(b.TermAs[Bool]("σ(d) ∈ port_darts(U)"))
				b.When(
					"a pair inside U is kept",
					func(c *Argument, stays Fact) {
						c.Show(
							"both darts keep their partners",
							By(
								Normalized,
								over,
								stays,
								twice,
								PortInternalDef.At(U, σ, d),
								PortInternalDef.At(U, σ, c.TermAs[dart]("σ(d)"))))
					})
				b.Otherwise(
					"a pair leaving U is cut, and d is fixed",
					func(c *Argument, leaves Fact) {
						c.Show(
							"d stays put",
							By(Normalized, over, leaves, PortInternalDef.At(U, σ, d)))
					})
			}))
		a.Show(
			"finiteness and both pairing laws give a port map on U",
			By(finite, outside, inside, PortMapOnDef.At(U, τ)))
	}),
})}

// PortFlowRestrict — a flow restricts to a set U of vertices: where the pairing
// on U agrees with the original and the dart is no opening, the opposition
// holds as before, and every vertex of U balances as before.
var PortFlowRestrict = portFlowRestrictThm{family.Add(registry.ProofEntry{
	Name: "PortFlowRestrict",
	Key:  "prop_3df9b1caf67836ea",
	Build: family.Theorem(Statement{
		Binders: "∀V U:set(num). " +
			"∀σ μ:(prod(num, num) → prod(num, num)). " +
			"∀C D:set(prod(num, num)). " +
			"∀h:(prod(num, num) → real).",
		Hypotheses: []string{
			"U ⊆ V",
			"∀z:prod(num, num). z ∈ port_darts(U) ∧ z ∉ D ⇒ z ∉ C ∧ σ(z) = μ(z)",
			"port_flow(V, μ, C, h)",
		},
		Conclusion: "port_flow(U, σ, D, h)",
	}, func(
		a *Argument,
		V, U *Expr[Set[Nat]],
		σ, μ *Arrow[dart, dart],
		C, D *Expr[Set[dart]],
		h *Arrow[dart, Real],
		included, agrees, flow Fact,
	) {
		darts := a.Have(
			"the darts over U are darts over V",
			"port_darts(U) ⊆ port_darts(V)",
			By(included, PortDartsMonotone.At(U, V)))
		original := a.Conjuncts(
			a.Unfolded(flow, PortFlowDef),
			"h opposes across the pairs of μ off C",
			"h balances at every vertex of V")
		opposes := a.Have(
			"h opposes across the pairs of σ off D",
			"∀z:prod(num, num). z ∈ port_darts(U) ∧ z ∉ D ⇒ h(z) = -h(σ(z))",
			Derive(func(b *Argument) {
				z := b.FixAs[dart]("z")
				closed := b.Assume()
				unchanged := b.Have(
					"z is a dart over V, no opening, with the same partner",
					"z ∈ port_darts(V) ∧ z ∉ C ∧ σ(z) = μ(z)",
					BySets(darts, closed, agrees.At(z)))
				b.Show(
					"as h opposes there for μ",
					By(Normalized, unchanged, original[0].At(z)))
			}))
		balance := a.Have(
			"every vertex of U balances",
			"∀v:num. v ∈ U ⇒ Σ_{i<4} h((v, i)) = &0",
			BySets(included, original[1]))
		a.Show(
			"opposition and balance restrict to U",
			By(opposes, balance, PortFlowDef.At(U, σ, D, h)))
	}),
})}
