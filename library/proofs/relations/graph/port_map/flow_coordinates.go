package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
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

// PortFlowFreedom — the flows of a connected port map with n terminals have
// one free coordinate for each inner pair and each terminal, less one for each
// vertex: over a spanning tree keep one pair per tree edge and open the other
// inner pairs; prescribed values on the opened representatives and on all
// terminals but the first, completed to balance at the first, route through the
// kept tree pairing, and on a tree a flow is fixed by its values at the openings.
var PortFlowFreedom = portFlowFreedomThm{family.Add(registry.ProofEntry{
	Name: "PortFlowFreedom",
	Key:  "prop_975dceb4057c5756",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"0 < n",
			"injective_on({i:num | i < n}, b)",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
		},
		Conclusion: "port_degrees_of_freedom(V, " +
			"    port_flow(V, σ, port_boundary(n, b)), " +
			"    div(card(«paired inner darts»(V, σ)), 2) + n - card(V))",
		Abbrev: Abbrev{
			{Name: "completed boundary", Text: "λ(C:set(prod(num, num))) (p:prod(num, num)) (x:(prod(num, num) → real)) (d:prod(num, num)). " +
				"    COND(d = p, -(real_sum(delete(C,p),x)), x(d))"},
			{Name: "pair representatives", Text: "λ(σ:(prod(num, num) → prod(num, num))) (I:set(prod(num, num))) (H:set(prod(num, num))). " +
				"    H ⊆ I ∧ I = H ∪ image(σ,H) ∧ H ∩ image(σ,H) = ∅"},
			{Name: "paired inner darts", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))). " +
				"    port_darts(V) ∖ port_open(V,σ)"},
			{Name: "vertex pair", Text: "λ(σ:(prod(num, num) → prod(num, num))) (d:prod(num, num)). " +
				"    {fst(d),fst(σ(d))}"},
			{Name: "keep dart pairs", Text: "λ(σ:(prod(num, num) → prod(num, num))) (J:set(prod(num, num))) (d:prod(num, num)). " +
				"    COND(d ∈ J, σ(d), d)"},
			{Name: "pairs selected", Text: "λ(σ:(prod(num, num) → prod(num, num))) (K:set(prod(num, num))). " +
				"    K ∪ image(σ,K)"},
			{Name: "tree port map", Text: "λ(σ:(prod(num, num) → prod(num, num))) (K:set(prod(num, num))) (d:prod(num, num)). " +
				"    «keep dart pairs»(σ,«pairs selected»(σ,K),d)"},
			{Name: "unselected pairs", Text: "λ(σ:(prod(num, num) → prod(num, num))) (H:set(prod(num, num))) (K:set(prod(num, num))). " +
				"    «pairs selected»(σ,H ∖ K)"},
			{Name: "retained pair partition", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))) (H:set(prod(num, num))) (K:set(prod(num, num))). " +
				"    «paired inner darts»(V,σ) = «pairs selected»(σ,K) ∪ «unselected pairs»(σ,H,K) ∧ " +
				"    «pairs selected»(σ,K) ∩ «unselected pairs»(σ,H,K) = ∅"},
			{Name: "opened tree boundary", Text: "λ(σ:(prod(num, num) → prod(num, num))) (H:set(prod(num, num))) (K:set(prod(num, num))) (C:set(prod(num, num))). " +
				"    C ∪ «unselected pairs»(σ,H,K)"},
			{Name: "deleted tree edge", Text: "λ(T:(num → num → bool)) (u:num) (v:num). " +
				"    graph_delete_edge(T,{u,v})"},
			{Name: "tree side", Text: "λ(V:set(num)) (T:(num → num → bool)) (u:num) (v:num). " +
				"    graph_component(V,«deleted tree edge»(T,u,v),u)"},
			{Name: "tree sides separate", Text: "λ(V:set(num)) (T:(num → num → bool)) (u:num) (v:num). " +
				"    u ∈ «tree side»(V,T,u,v) ∧ " +
				"    v ∉ «tree side»(V,T,u,v) ∧ " +
				"    «tree side»(V,T,u,v) ⊆ V ∧ " +
				"    (∀a b:num. " +
				"        a ∈ «tree side»(V,T,u,v) ∧ b ∈ V ∧ b ∉ «tree side»(V,T,u,v) ∧ T(a,b) ⇒ {a,b} = {u,v})"},
			{Name: "tree dart adjacency", Text: "λ(V:set(num)) (T:(num → num → bool)) (σ:(prod(num, num) → prod(num, num))). " +
				"∀d:prod(num, num). " +
				"    d ∈ port_darts(V) ∧ σ(d) ≠ d ⇒ T(fst(d),fst(σ(d)))"},
			{Name: "one actual pair per edge", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))). " +
				"∀d e:prod(num, num). " +
				"    d ∈ port_darts(V) ∧ " +
				"    e ∈ port_darts(V) ∧ " +
				"    σ(d) ≠ d ∧ " +
				"    σ(e) ≠ e ∧ " +
				"    «vertex pair»(σ,d) = «vertex pair»(σ,e) ⇒ " +
				"    d = e ∨ d = σ(e)"},
			{Name: "sole crossing dart", Text: "λ(U:set(num)) (σ:(prod(num, num) → prod(num, num))) (d:prod(num, num)). " +
				"∀e:prod(num, num). " +
				"    e ∈ port_darts(U) ∧ σ(e) ∉ port_darts(U) ⇒ e = d"},
			{Name: "side openings", Text: "λ(U:set(num)) (C:set(prod(num, num))) (d:prod(num, num)). " +
				"    insert(d, C ∩ port_darts(U))"},
			{Name: "free flow darts", Text: "λ(H:set(prod(num, num))) (K:set(prod(num, num))) (C:set(prod(num, num))) (p:prod(num, num)). " +
				"    (H ∖ K) ∪ delete(C,p)"},
			{Name: "prescribed flow values", Text: "λ(σ:(prod(num, num) → prod(num, num))) (H:set(prod(num, num))) (K:set(prod(num, num))) (C:set(prod(num, num))) (t:(prod(num, num) → real)) (d:prod(num, num)). " +
				"    COND(d ∈ C ∨ d ∈ H ∖ K,t(d),-t(σ(d)))"},
			{Name: "completed tree input", Text: "λ(σ:(prod(num, num) → prod(num, num))) (H:set(prod(num, num))) (K:set(prod(num, num))) (C:set(prod(num, num))) (p:prod(num, num)) (t:(prod(num, num) → real)) (d:prod(num, num)). " +
				"    «completed boundary»(«opened tree boundary»(σ, H, K, C), " +
				"        p, " +
				"        «prescribed flow values»(σ, H, K, C, t), " +
				"        d)"},
			{Name: "flow coordinate values", Text: "λ(B:set(prod(num, num))) (t:(prod(num, num) → real)) (x:(prod(num, num) → real)). " +
				"∀d:prod(num, num). " +
				"    d ∈ B ⇒ x(d) = t(d)"},
			{Name: "exact flow coordinates", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))) (C:set(prod(num, num))) (B:set(prod(num, num))). " +
				"∀t:(prod(num, num) → real). " +
				"∃x:(prod(num, num) → real). " +
				"    port_flow(V,σ,C,x) ∧ " +
				"    «flow coordinate values»(B,t,x) ∧ " +
				"    (∀y:(prod(num, num) → real). " +
				"        port_flow(V,σ,C,y) ∧ «flow coordinate values»(B,t,y) ⇒ " +
				"        ∀d:prod(num, num). d ∈ port_darts(V) ⇒ x(d) = y(d))"},
		},
	}, portFlowFreedomSections),
})}

func portFlowFreedomSections(ctx *Script, headline string) *GoalStackNode {
	completedSum := ctx.Lemma(Statement{
		Binders:    "∀C:set(prod(num, num)). ∀p:prod(num, num). ∀x:(prod(num, num) → real).",
		Hypotheses: []string{"finite(C)", "p ∈ C"},
		Conclusion: "Σ_{d∈C} «completed boundary»(C, p, x, d) = &0",
	}, func(
		a *Argument,
		C *Expr[Set[dart]],
		p *Expr[dart],
		x *Arrow[dart, Real],
		finite, member Fact,
	) {
		completed := a.TermAs[Fun[dart, Real]]("«completed boundary»(C, p, x)")
		rest := a.TermAs[Set[dart]]("delete(C, p)")
		offP := a.Have(
			"away from p the completed values are those of x",
			"∀d:prod(num, num). d ∈ delete(C, p) ⇒ «completed boundary»(C, p, x, d) = x(d)",
			Derive(func(b *Argument) {
				b.FixAs[dart]("d")
				other := b.Assume()
				b.Show(
					"d is not p",
					BySets(other))
			}))
		restSum := a.Have(
			"so the completed sum over the other openings is that of x",
			"Σ_{d∈delete(C, p)} «completed boundary»(C, p, x, d) = sum(delete(C, p), x)",
			By(offP, real_sum.Congruence.At(rest, completed, x)))
		split := a.Have(
			"the sum over C is the sum over the others and the value at p",
			"Σ_{d∈delete(C, p)} «completed boundary»(C, p, x, d) = "+
				"Σ_{d∈C} «completed boundary»(C, p, x, d) - «completed boundary»(C, p, x, p)",
			By(finite, member, real_sum.Delete.At(C, completed, p)))
		a.Show(
			"and the value at p is minus the sum of the others",
			ByArith(Normalized, split, restSum))
	})
	lastValue := ctx.Lemma(Statement{
		Binders: "∀C:set(prod(num, num)). ∀p:prod(num, num). ∀x y:(prod(num, num) → real).",
		Hypotheses: []string{
			"finite(C)",
			"p ∈ C",
			"sum(C, x) = sum(C, y)",
			"«flow coordinate values»(delete(C, p), y, x)",
		},
		Conclusion: "x(p) = y(p)",
	}, func(
		a *Argument,
		C *Expr[Set[dart]],
		p *Expr[dart],
		x, y *Arrow[dart, Real],
		finite, member, sameSum, agree Fact,
	) {
		rest := a.TermAs[Set[dart]]("delete(C, p)")
		restSums := a.Have(
			"x and y have the same sum over the other points",
			"sum(delete(C, p), x) = sum(delete(C, p), y)",
			By(agree, real_sum.Congruence.At(rest, x, y)))
		splits := a.Have(
			"each sum over C is the sum over the others and the value at p",
			"sum(delete(C, p), x) = sum(C, x) - x(p) ∧ sum(delete(C, p), y) = sum(C, y) - y(p)",
			By(finite, member, real_sum.Delete.At(C, x, p), real_sum.Delete.At(C, y, p)))
		a.Show(
			"so the values at p agree",
			ByArith(sameSum, restSums, splits))
	})
	keepPairs := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀J:set(prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"J ⊆ port_darts(V)",
			"∀d:prod(num, num). d ∈ J ⇒ σ(d) ∈ J",
		},
		Conclusion: "port_map_on(V, «keep dart pairs»(σ, J))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		J *Expr[Set[dart]],
		mapped, inside, closed Fact,
	) {
		τ := a.TermAs[Fun[dart, dart]]("«keep dart pairs»(σ, J)")
		finite := a.Have(
			"V is finite",
			"finite(V)",
			By(mapped, PortMapOnDef.At(V, σ)))
		outside := a.Have(
			"a dart not over V is not kept, and stays fixed",
			"∀d:prod(num, num). d ∉ port_darts(V) ⇒ «keep dart pairs»(σ, J, d) = d",
			Derive(func(b *Argument) {
				b.FixAs[dart]("d")
				out := b.Assume()
				b.Show(
					"J lies among the darts",
					BySets(out, inside))
			}))
		pairs := a.Have(
			"on the darts the kept pairs are pairs of σ and the rest are fixed",
			Statement{
				Binders: "∀d:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_darts(V)",
				},
				Conclusion: "«keep dart pairs»(σ, J, d) ∈ port_darts(V) ∧ " +
					"«keep dart pairs»(σ, J, «keep dart pairs»(σ, J, d)) = d",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				isDart := b.Assume()
				mate := b.Have(
					"σ sends d to a dart and back",
					"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
					By(mapped, isDart, PortMapOnDef.At(V, σ)))
				b.Cases(b.TermAs[Bool]("d ∈ J"))
				b.When(
					"a kept dart goes to its mate, which is kept too",
					func(c *Argument, kept Fact) {
						c.Show(
							"as σ does",
							By(kept, mate, closed.At(d)))
					})
				b.Otherwise(
					"a dart not kept is fixed",
					func(c *Argument, opened Fact) {
						c.Show(
							"it stays put",
							By(opened, isDart))
					})
			}))
		a.Show(
			"finiteness and both pairing laws give a port map",
			By(finite, outside, pairs, PortMapOnDef.At(V, τ)))
	})
	treeRepresentatives := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀H:set(prod(num, num)). " +
			"∀T:(num → num → bool).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"«pair representatives»(σ, «paired inner darts»(V, σ), H)",
			"graph_edges(V, T) ⊆ graph_edges(V, port_simple(σ))",
		},
		Conclusion: "∃K:set(prod(num, num)). " +
			"    K ⊆ H ∧ " +
			"    injective_on(K, λd:prod(num, num). «vertex pair»(σ, d)) ∧ " +
			"    image(λd:prod(num, num). «vertex pair»(σ, d), K) = graph_edges(V, T)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		H *Expr[Set[dart]],
		T *Arrow2[Nat, Nat, Bool],
		mapped, representatives, treeEdges Fact,
	) {
		label := a.TermAs[Fun[dart, Set[Nat]]]("λd:prod(num, num). «vertex pair»(σ, d)")
		edges := a.TermAs[Set[Set[Nat]]]("graph_edges(V, T)")
		covered := a.Have(
			"every tree edge is the vertex pair of a representative",
			"graph_edges(V, T) ⊆ image(λd:prod(num, num). «vertex pair»(σ, d), H)",
			BySets(treeEdges, mapped, representatives, PortEdgesRepresented.At(V, σ, H)))
		finiteEdges := a.Have(
			"the tree edges form a finite set of represented edges",
			"∃E:set(set(num)). "+
				"    finite(E) ∧ E ⊆ image(λd:prod(num, num). «vertex pair»(σ, d), H) ∧ E = graph_edges(V, T)",
			Derive(func(b *Argument) {
				b.Take(edges)
				b.Show(
					"V is finite",
					By(covered, mapped, PortMapOnDef.At(V, σ), simple_graph.EdgesFinite.At(V, T)))
			}))
		a.Show(
			"choose one representative over each tree edge",
			By(
				finiteEdges,
				finite_set.ExistsFiniteSubsetImageInj.At(
					a.TermAs[Set[Set[Set[Nat]]]]("λE:set(set(num)). E = graph_edges(V, T)"),
					label,
					H)))
	})
	retainedLabels := ctx.Lemma(Statement{
		Binders: "∀σ:(prod(num, num) → prod(num, num)). " +
			"∀I K:set(prod(num, num)). " +
			"∀E:set(set(num)). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"∀x:prod(num, num). x ∈ I ⇒ σ(σ(x)) = x",
			"K ⊆ I",
			"image(λx:prod(num, num). «vertex pair»(σ, x), K) ⊆ E",
			"d ∈ «pairs selected»(σ, K)",
		},
		Conclusion: "«vertex pair»(σ, d) ∈ E",
	}, func(
		a *Argument,
		σ *Arrow[dart, dart],
		I, K *Expr[Set[dart]],
		E *Expr[Set[Set[Nat]]],
		involution, retained, labelled Fact,
		d *Expr[dart],
		selected Fact,
	) {
		e, chosen := a.ObtainAs[dart](
			"d is a retained dart e or its mate",
			"∃e:prod(num, num). e ∈ K ∧ (d = e ∨ d = σ(e))",
			BySets(selected))
		eIn := a.Have(
			"e lies in I",
			"e ∈ I",
			BySets(chosen, retained))
		same := a.Have(
			"d and e join the same two vertices",
			"«vertex pair»(σ, d) = «vertex pair»(σ, e)",
			BySets(chosen, eIn, involution.At(e)))
		label := a.Have(
			"the vertex pair of e is the label of a retained dart",
			"«vertex pair»(σ, e) ∈ image(λx:prod(num, num). «vertex pair»(σ, x), K)",
			BySets(chosen))
		a.Show(
			"so it lies in E, and it is that of d",
			By(
				same,
				label,
				labelled,
				set_basic.SubsetDef.At(
					a.TermAs[Set[Set[Nat]]]("image(λx:prod(num, num). «vertex pair»(σ, x), K)"), E)))
	})
	treePairing := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀K:set(prod(num, num)). " +
			"∀T:(num → num → bool).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"K ⊆ «paired inner darts»(V, σ)",
			"simple_graph_on(V, T)",
			"image(λd:prod(num, num). «vertex pair»(σ, d), K) = graph_edges(V, T)",
		},
		Conclusion: "port_map_on(V, «tree port map»(σ, K)) ∧ " +
			"(∀u v:num. u ∈ V ∧ v ∈ V ⇒ (port_simple(«tree port map»(σ, K), u, v) ⇔ T(u, v)))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		K *Expr[Set[dart]],
		T *Arrow2[Nat, Nat, Bool],
		mapped, retained, simple, treeImage Fact,
	) {
		inner := a.TermAs[Set[dart]]("«paired inner darts»(V, σ)")
		τ := a.TermAs[Fun[dart, dart]]("«tree port map»(σ, K)")
		selection := a.TermAs[Set[dart]]("«pairs selected»(σ, K)")
		involution := a.Have(
			"σ is an involution of the inner darts",
			Statement{
				Binders: "∀x:prod(num, num).",
				Hypotheses: []string{
					"x ∈ «paired inner darts»(V, σ)",
				},
				Conclusion: "σ(x) ∈ «paired inner darts»(V, σ) ∧ σ(σ(x)) = x",
			},
			By(mapped, At(PortInnerMate, V, σ)))
		selected := a.Have(
			"the retained darts and their mates are inner darts, exchanged by σ",
			"«pairs selected»(σ, K) ⊆ «paired inner darts»(V, σ) ∧ "+
				"(∀d:prod(num, num). d ∈ «pairs selected»(σ, K) ⇒ σ(d) ∈ «pairs selected»(σ, K))",
			By(retained, involution, functions.SelectedPairsInvolution.At(inner, K, σ)))
		selectedDarts := a.Have(
			"so they are darts",
			"«pairs selected»(σ, K) ⊆ port_darts(V)",
			BySets(selected))
		mapsOn := a.Have(
			"keeping these pairs and opening the rest gives a port map",
			"port_map_on(V, «tree port map»(σ, K))",
			By(mapped, selectedDarts, selected, At(keepPairs, V, σ, selection)))
		labelled := a.Have(
			"the labels of the retained darts are tree edges",
			"image(λd:prod(num, num). «vertex pair»(σ, d), K) ⊆ graph_edges(V, T)",
			BySets(treeImage))
		labels := a.Have(
			"so every kept dart lies over a tree edge",
			"∀d:prod(num, num). d ∈ «pairs selected»(σ, K) ⇒ «vertex pair»(σ, d) ∈ graph_edges(V, T)",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				kept := b.Assume()
				b.Show(
					"through the retained dart of its pair",
					By(
						kept,
						involution,
						retained,
						labelled,
						At(retainedLabels, σ, inner, K, b.TermAs[Set[Set[Nat]]]("graph_edges(V, T)"), d)))
			}))
		adjacency := a.Have(
			"the kept pairs join exactly the tree's adjacent vertices",
			"∀u v:num. u ∈ V ∧ v ∈ V ⇒ (port_simple(«tree port map»(σ, K), u, v) ⇔ T(u, v))",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				v := b.FixAs[Nat]("v")
				ends := b.Conjuncts(
					b.Assume(),
					"u is a vertex",
					"v is a vertex")
				edgeIff := b.Have(
					"{u, v} is a tree edge exactly when u and v are adjacent in the tree",
					"{u, v} ∈ graph_edges(V, T) ⇔ T(u, v)",
					By(
						ends[0],
						ends[1],
						simple,
						simple_graph.SimpleGraphOn.At(V, T),
						simple_graph.EdgeAdjacent.At(V, T, u, v)))
				b.Iff()
				b.Forward(
					"an edge of the kept pairs lies over a tree edge",
					func(c *Argument, adjacent Fact) {
						d, realizes := c.ObtainAs[dart](
							"a dart d at u is paired by τ with a dart at v",
							"∃d:prod(num, num). d ∈ port_darts(V) ∧ fst(d) = u ∧ fst(«tree port map»(σ, K, d)) = v ∧ u ≠ v",
							By(adjacent, ends[0], PortSimpleDart.At(V, τ, u, v)))
						kept := c.Have(
							"τ moves d, so d is kept and τ(d) = σ(d)",
							"d ∈ «pairs selected»(σ, K) ∧ «tree port map»(σ, K, d) = σ(d)",
							By(Normalized, realizes))
						c.Show(
							"so {u, v} is the label of d, a tree edge",
							By(realizes, kept, edgeIff, labels.At(d)))
					})
				b.Backward(
					"a tree edge is realized by its retained pair",
					func(c *Argument, adjacent Fact) {
						edge := c.Have(
							"{u, v} is a tree edge, the label of a retained dart",
							"{u, v} ∈ image(λd:prod(num, num). «vertex pair»(σ, d), K)",
							By(adjacent, edgeIff, treeImage))
						d, onEdge := c.ObtainAs[dart](
							"let d be that retained dart",
							"∃d:prod(num, num). d ∈ K ∧ «vertex pair»(σ, d) = {u, v}",
							BySets(edge))
						distinct := c.Have(
							"u ≠ v, the tree having no loops",
							"u ≠ v",
							By(adjacent, ends[0], simple, simple_graph.SimpleGraphOn.At(V, T)))
						innerD := c.Have(
							"d and its mate are inner darts",
							"d ∈ «paired inner darts»(V, σ) ∧ σ(d) ∈ «paired inner darts»(V, σ)",
							BySets(onEdge, retained, involution))
						partner := c.Have(
							"τ keeps the pair of d",
							"«tree port map»(σ, K, d) = σ(d) ∧ «tree port map»(σ, K, σ(d)) = d",
							BySets(onEdge, innerD, involution))
						c.Cases(c.TermAs[Bool]("fst(d) = u"))
						c.When(
							"d runs from u to v",
							func(e *Argument, fromU Fact) {
								witness := e.Have(
									"d is a dart at u that τ pairs with a dart at v",
									"∃z:prod(num, num). z ∈ port_darts(V) ∧ fst(z) = u ∧ fst(«tree port map»(σ, K, z)) = v ∧ u ≠ v",
									Derive(func(g *Argument) {
										g.Take(d)
										g.Show(
											"d is a dart over the edge",
											BySets(innerD, partner, onEdge, fromU, distinct))
									}))
								e.Show(
									"so u is adjacent to v in τ",
									By(witness, ends[0], PortSimpleDart.At(V, τ, u, v)))
							})
						c.Otherwise(
							"d runs from v to u, and its mate from u to v",
							func(e *Argument, notFromU Fact) {
								witness := e.Have(
									"σ(d) is a dart at u that τ pairs with a dart at v",
									"∃z:prod(num, num). z ∈ port_darts(V) ∧ fst(z) = u ∧ fst(«tree port map»(σ, K, z)) = v ∧ u ≠ v",
									Derive(func(g *Argument) {
										g.Take(g.TermAs[dart]("σ(d)"))
										g.Show(
											"σ(d) is a dart over the edge",
											BySets(innerD, partner, onEdge, notFromU, distinct))
									}))
								e.Show(
									"so u is adjacent to v in τ",
									By(witness, ends[0], PortSimpleDart.At(V, τ, u, v)))
							})
					})
			}))
		a.Show(
			"the kept pairs form a port map whose simple graph is the tree",
			By(mapsOn, adjacency))
	})
	treePairUnique := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀K:set(prod(num, num)). " +
			"∀d e:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"K ⊆ «paired inner darts»(V, σ)",
			"injective_on(K, λd:prod(num, num). «vertex pair»(σ, d))",
			"d ∈ «pairs selected»(σ, K)",
			"e ∈ «pairs selected»(σ, K)",
			"«vertex pair»(σ, d) = «vertex pair»(σ, e)",
		},
		Conclusion: "d = e ∨ d = σ(e)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		K *Expr[Set[dart]],
		mapped, retained, distinctLabels Fact,
		d, e *Expr[dart],
		dKept, eKept, sameLabel Fact,
	) {
		x, fromX := a.ObtainAs[dart](
			"d is a retained dart x or its mate",
			"∃x:prod(num, num). x ∈ K ∧ (d = x ∨ d = σ(x))",
			BySets(dKept))
		y, fromY := a.ObtainAs[dart](
			"and e is a retained dart y or its mate",
			"∃y:prod(num, num). y ∈ K ∧ (e = y ∨ e = σ(y))",
			BySets(eKept))
		xInner := a.Have(
			"x is an inner dart",
			"x ∈ «paired inner darts»(V, σ)",
			BySets(fromX, retained))
		yInner := a.Have(
			"so is y",
			"y ∈ «paired inner darts»(V, σ)",
			BySets(fromY, retained))
		mates := a.Have(
			"σ returns the mates of x and y to them",
			"σ(σ(x)) = x ∧ σ(σ(y)) = y",
			By(mapped, xInner, yInner, PortInnerMate.At(V, σ, x), PortInnerMate.At(V, σ, y)))
		labels := a.Have(
			"x has the label of d, and y that of e",
			"«vertex pair»(σ, x) = «vertex pair»(σ, d) ∧ «vertex pair»(σ, y) = «vertex pair»(σ, e)",
			BySets(fromX, fromY, mates))
		same := a.Have(
			"retained darts with one label are one dart, so x = y",
			"x = y",
			By(
				labels,
				sameLabel,
				fromX,
				fromY,
				distinctLabels,
				functions.InjectiveOnDef.At(
					K, a.TermAs[Fun[dart, Set[Nat]]]("λd:prod(num, num). «vertex pair»(σ, d)"))))
		a.Show(
			"d and e are then x or its mate, in some order",
			By(same, fromX, fromY, mates))
	})
	retainedAndCut := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀H K:set(prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"«pair representatives»(σ, «paired inner darts»(V, σ), H)",
			"K ⊆ H",
		},
		Conclusion: "«retained pair partition»(V, σ, H, K)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		H, K *Expr[Set[dart]],
		mapped, representatives, retained Fact,
	) {
		inner := a.TermAs[Set[dart]]("«paired inner darts»(V, σ)")
		cut := a.TermAs[Set[dart]]("H ∖ K")
		union := a.Have(
			"the retained and the cut pairs make up all inner pairs",
			"«paired inner darts»(V, σ) = «pairs selected»(σ, K) ∪ «unselected pairs»(σ, H, K)",
			BySets(representatives, retained))
		parts := a.Have(
			"both K and H ∖ K lie among the inner darts",
			"K ⊆ «paired inner darts»(V, σ) ∧ H ∖ K ⊆ «paired inner darts»(V, σ)",
			BySets(representatives, retained))
		involution := a.Have(
			"σ is an involution of the inner darts",
			"∀x:prod(num, num). x ∈ «paired inner darts»(V, σ) ⇒ σ(σ(x)) = x",
			By(mapped, At(PortInnerMate, V, σ)))
		disjoint := a.Have(
			"no pair is both retained and cut",
			"«pairs selected»(σ, K) ∩ «unselected pairs»(σ, H, K) = ∅",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				x := b.FixAs[dart]("x")
				b.Iff()
				b.Forward(
					"a dart in both would have itself or its mate in K "+
						"and in H ∖ K, against one representative per pair",
					func(c *Argument, both Fact) {
						member := c.Have(
							"x lies on a retained pair and on a cut pair",
							"x ∈ «pairs selected»(σ, K) ∧ x ∈ «unselected pairs»(σ, H, K)",
							BySets(both))
						xInner := c.Have(
							"x is an inner dart",
							"x ∈ «paired inner darts»(V, σ)",
							BySets(both, representatives))
						mate := c.Have(
							"σ(x) is inner too, and σ returns it to x",
							"σ(x) ∈ «paired inner darts»(V, σ) ∧ σ(σ(x)) = x",
							By(mapped, xInner, PortInnerMate.At(V, σ, x)))
						inK := c.Have(
							"x or σ(x) lies in K",
							"x ∈ K ∨ σ(x) ∈ K",
							By(member, xInner, parts, involution, functions.SelectedPairsMember.At(inner, K, σ, x)))
						inCut := c.Have(
							"x or σ(x) lies in H ∖ K",
							"x ∈ H ∖ K ∨ σ(x) ∈ H ∖ K",
							By(member, xInner, parts, involution, functions.SelectedPairsMember.At(inner, cut, σ, x)))
						single := c.Have(
							"x and σ(x) are not both representatives",
							"¬(x ∈ H ∧ σ(x) ∈ H)",
							BySets(mate, representatives))
						c.Show(
							"impossible, as K lies in H",
							BySets(inK, inCut, single, retained))
					})
				b.Backward(
					"nothing lies in the empty set",
					func(c *Argument, none Fact) {
						c.Show(
							"the empty set has no elements",
							BySets(none))
					})
			}))
		a.Show(
			"so the inner pairs split into retained and cut",
			By(union, disjoint))
	})
	awayFromCuts := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀H K:set(prod(num, num)). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"«retained pair partition»(V, σ, H, K)",
			"d ∈ port_darts(V)",
			"d ∉ «unselected pairs»(σ, H, K)",
		},
		Conclusion: "«tree port map»(σ, K, d) = σ(d)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		H, K *Expr[Set[dart]],
		partition Fact,
		d *Expr[dart],
		isDart, uncut Fact,
	) {
		either := a.Have(
			"a dart off the cut pairs is retained or fixed by σ",
			"d ∈ «pairs selected»(σ, K) ∨ σ(d) = d",
			BySets(partition, isDart, uncut, PortOpenDef.At(V, σ)))
		a.Show(
			"either way the kept pairing sends it where σ does",
			By(either))
	})
	cutsOpen := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀H K C:set(prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"«pair representatives»(σ, «paired inner darts»(V, σ), H)",
			"K ⊆ H",
			"C ⊆ port_open(V, σ)",
		},
		Conclusion: "«opened tree boundary»(σ, H, K, C) ⊆ port_open(V, «tree port map»(σ, K))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		H, K, C *Expr[Set[dart]],
		mapped, representatives, retained, openings Fact,
	) {
		τ := a.TermAs[Fun[dart, dart]]("«tree port map»(σ, K)")
		partition := a.Have(
			"the inner pairs split into retained and cut",
			"«retained pair partition»(V, σ, H, K)",
			By(mapped, representatives, retained, At(retainedAndCut, V, σ, H, K)))
		a.Show(
			"an original opening or a cut dart is a dart the kept pairing fixes",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				b.FixAs[dart]("x")
				opened := b.Assume()
				isDart := b.Have(
					"x is a dart",
					"x ∈ port_darts(V)",
					BySets(opened, partition, openings, PortOpenDef.At(V, σ)))
				notKept := b.Have(
					"x is fixed by σ or not retained",
					"σ(x) = x ∨ x ∉ «pairs selected»(σ, K)",
					BySets(opened, openings, partition, PortOpenDef.At(V, σ)))
				fixed := b.Have(
					"so the kept pairing fixes it",
					"«tree port map»(σ, K, x) = x",
					By(notKept))
				b.Show(
					"x is an opening of the kept pairing",
					BySets(isDart, fixed, PortOpenDef.At(V, τ)))
			}))
	})
	flowsAcrossCuts := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀H K C:set(prod(num, num)). " +
			"∀x:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"«pair representatives»(σ, «paired inner darts»(V, σ), H)",
			"K ⊆ H",
			"C ⊆ port_open(V, σ)",
		},
		Conclusion: "port_flow(V, σ, C, x) ⇔ " +
			"port_flow(V, «tree port map»(σ, K), «opened tree boundary»(σ, H, K, C), x) ∧ " +
			"«flow coordinate values»(«unselected pairs»(σ, H, K), λd:prod(num, num). -x(σ(d)), x)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		H, K, C *Expr[Set[dart]],
		x *Arrow[dart, Real],
		mapped, representatives, retained, openings Fact,
	) {
		τ := a.TermAs[Fun[dart, dart]]("«tree port map»(σ, K)")
		opened := a.TermAs[Set[dart]]("«opened tree boundary»(σ, H, K, C)")
		partition := a.Have(
			"the inner pairs split into retained and cut",
			"«retained pair partition»(V, σ, H, K)",
			By(mapped, representatives, retained, At(retainedAndCut, V, σ, H, K)))
		a.Iff()
		a.Forward(
			"a flow for σ is one for the kept pairing, the cut pairs opened, and opposes across the cut pairs",
			func(b *Argument, flow Fact) {
				parts := b.Conjuncts(
					b.Unfolded(flow, PortFlowDef),
					"x opposes across the pairs of σ off C",
					"x balances at every vertex")
				keptOpposes := b.Have(
					"x opposes across the kept pairs",
					Statement{
						Binders: "∀d:prod(num, num).",
						Hypotheses: []string{
							"d ∈ port_darts(V)",
							"d ∉ «opened tree boundary»(σ, H, K, C)",
						},
						Conclusion: "x(d) = -x(«tree port map»(σ, K, d))",
					},
					Derive(func(c *Argument) {
						d := c.FixAs[dart]("d")
						off := c.Conjuncts(
							c.Assume(),
							"d is a dart",
							"d is no opening of the kept pairing")
						apart := c.Have(
							"d is neither an original opening nor a cut dart",
							"d ∉ C ∧ d ∉ «unselected pairs»(σ, H, K)",
							BySets(off[1]))
						same := c.Have(
							"so the kept pairing sends d where σ does",
							"«tree port map»(σ, K, d) = σ(d)",
							By(partition, off[0], apart, At(awayFromCuts, V, σ, H, K, d)))
						c.Show(
							"and x opposes there as for σ",
							By(off[0], apart, same, parts[0].At(d)))
					}))
				keptFlow := b.Have(
					"x is a flow of the kept pairing with the cut darts as openings",
					"port_flow(V, «tree port map»(σ, K), «opened tree boundary»(σ, H, K, C), x)",
					By(keptOpposes, parts[1], PortFlowDef.At(V, τ, opened, x)))
				cutOpposes := b.Have(
					"x opposes across the cut pairs",
					"«flow coordinate values»(«unselected pairs»(σ, H, K), λd:prod(num, num). -x(σ(d)), x)",
					Derive(func(c *Argument) {
						d := c.FixAs[dart]("d")
						cutD := c.Assume()
						inner := c.Have(
							"a cut dart is a dart, no opening",
							"d ∈ port_darts(V) ∧ d ∉ C",
							BySets(cutD, partition, openings, PortOpenDef.At(V, σ)))
						c.Show(
							"so x opposes across its pair",
							By(inner, parts[0].At(d)))
					}))
				b.Show(
					"both",
					By(keptFlow, cutOpposes))
			})
		a.Backward(
			"a flow of the kept pairing opposing across the cut pairs is a flow for σ",
			func(b *Argument, both Fact) {
				parts := b.Conjuncts(
					both,
					"x is a flow of the kept pairing",
					"x opposes across the cut pairs")
				kept := b.Conjuncts(
					b.Unfolded(parts[0], PortFlowDef),
					"x opposes across the kept pairs",
					"x balances at every vertex")
				opposes := b.Have(
					"x opposes across every pair of σ off C",
					"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ C ⇒ x(d) = -x(σ(d))",
					Derive(func(c *Argument) {
						d := c.FixAs[dart]("d")
						off := c.Conjuncts(
							c.Assume(),
							"d is a dart",
							"d is no original opening")
						c.Cases(c.TermAs[Bool]("d ∈ «unselected pairs»(σ, H, K)"))
						c.When(
							"on a cut pair by assumption",
							func(e *Argument, cutD Fact) {
								e.Show(
									"x opposes there",
									By(cutD, parts[1].At(d)))
							})
						c.Otherwise(
							"elsewhere the kept pairing sends d where σ does",
							func(e *Argument, uncut Fact) {
								notOpened := e.Have(
									"d is no opening of the kept pairing",
									"d ∉ «opened tree boundary»(σ, H, K, C)",
									BySets(off[1], uncut))
								same := e.Have(
									"the kept pairing sends d where σ does",
									"«tree port map»(σ, K, d) = σ(d)",
									By(partition, off[0], uncut, At(awayFromCuts, V, σ, H, K, d)))
								e.Show(
									"so x opposes there",
									By(off[0], notOpened, same, kept[0].At(d)))
							})
					}))
				b.Show(
					"with the same vertex balances",
					By(opposes, kept[1], PortFlowDef.At(V, σ, C, x)))
			})
	})
	treeEdgeSides := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀T:(num → num → bool). ∀u v:num.",
		Hypotheses: []string{
			"graph_tree(V, T)",
			"u ∈ V",
			"v ∈ V",
			"T(u, v)",
		},
		Conclusion: "«tree sides separate»(V, T, u, v)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		T *Arrow2[Nat, Nat, Bool],
		u, v *Expr[Nat],
		tree, uIn, vIn, adjacent Fact,
	) {
		treeParts := a.Have(
			"a tree is a connected simple graph",
			"simple_graph_on(V, T) ∧ graph_connected(V, T)",
			By(tree, simple_graph.GraphTree.At(V, T)))
		symmetric := a.Have(
			"deleting the edge uv keeps adjacency symmetric",
			"symmetric_on(V, «deleted tree edge»(T, u, v))",
			By(
				treeParts,
				simple_graph.SimpleGraphOn.At(V, T),
				simple_graph.DeleteEdgeSymmetric.At(V, T, a.TermAs[Set[Nat]]("{u, v}"))))
		separated := a.Have(
			"and leaves u unable to reach v",
			"¬graph_reachable(V, «deleted tree edge»(T, u, v), u, v)",
			By(tree, uIn, vIn, adjacent, simple_graph.TreeEdgeSeparates.At(V, T, u, v)))
		sides := a.Have(
			"so the components of u and v partition V, with uv the only tree edge between them",
			"«tree side»(V, T, u, v) ∪ graph_component(V, «deleted tree edge»(T, u, v), v) = V ∧ "+
				"«tree side»(V, T, u, v) ∩ graph_component(V, «deleted tree edge»(T, u, v), v) = ∅ ∧ "+
				"u ∈ «tree side»(V, T, u, v) ∧ "+
				"v ∈ graph_component(V, «deleted tree edge»(T, u, v), v) ∧ "+
				"(∀x y:num. "+
				"    x ∈ «tree side»(V, T, u, v) ∧ "+
				"    y ∈ graph_component(V, «deleted tree edge»(T, u, v), v) ∧ "+
				"    T(x, y) ⇒ "+
				"    {x, y} = {u, v})",
			By(treeParts, symmetric, separated, uIn, vIn, simple_graph.BridgeComponents.At(V, T, u, v)))
		a.Show(
			"the side of u contains u but not v, lies in V, and only uv leaves it",
			BySets(sides))
	})
	bridgeSide := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀T:(num → num → bool). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_tree(V, T)",
			"«tree dart adjacency»(V, T, σ)",
			"«one actual pair per edge»(V, σ)",
			"d ∈ port_darts(V)",
			"σ(d) ≠ d",
		},
		Conclusion: "∃U:set(num). " +
			"    U ⊆ V ∧ d ∈ port_darts(U) ∧ σ(d) ∉ port_darts(U) ∧ «sole crossing dart»(U, σ, d)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		T *Arrow2[Nat, Nat, Bool],
		mapped, tree, overTree, unique Fact,
		d *Expr[dart],
		isDart, moved Fact,
	) {
		w := a.TermAs[Nat]("fst(d)")
		z := a.TermAs[Nat]("fst(σ(d))")
		mate := a.Have(
			"σ sends d to a dart and back",
			"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
			By(mapped, isDart, PortMapOnDef.At(V, σ)))
		ends := a.Have(
			"both ends of the pair are vertices",
			"fst(d) ∈ V ∧ fst(σ(d)) ∈ V",
			By(isDart, mate, PortDartMember.At(V, d), PortDartMember.At(V, a.TermAs[dart]("σ(d)"))))
		edge := a.Have(
			"the pair lies over a tree edge",
			"T(fst(d), fst(σ(d)))",
			By(isDart, moved, overTree.At(d)))
		sides := a.Have(
			"deleting it separates its ends into two sides",
			"«tree sides separate»(V, T, fst(d), fst(σ(d)))",
			By(edge, ends, tree, At(treeEdgeSides, V, T, w, z)))
		side := a.TermAs[Set[Nat]]("«tree side»(V, T, fst(d), fst(σ(d)))")
		separation := a.Conjuncts(
			sides,
			"the side contains the vertex of d",
			"but not that of σ(d)",
			"it lies in V",
			"the tree edge under d is the only one leaving it")
		placed := a.Have(
			"d is a dart over the side and σ(d) is not",
			"«tree side»(V, T, fst(d), fst(σ(d))) ⊆ V ∧ "+
				"d ∈ port_darts(«tree side»(V, T, fst(d), fst(σ(d)))) ∧ "+
				"σ(d) ∉ port_darts(«tree side»(V, T, fst(d), fst(σ(d))))",
			By(
				separation[0],
				separation[1],
				separation[2],
				isDart,
				PortDartMember.At(V, d),
				PortDartMember.At(side, d),
				PortDartMember.At(side, a.TermAs[dart]("σ(d)"))))
		only := a.Have(
			"every other dart leaving the side would lie over another tree edge leaving it",
			"«sole crossing dart»(«tree side»(V, T, fst(d), fst(σ(d))), σ, d)",
			Derive(func(b *Argument) {
				e := b.FixAs[dart]("e")
				leaving := b.Conjuncts(
					b.Assume(),
					"e is a dart over the side",
					"σ(e) is not")
				eIn := b.Have(
					"e is a dart over V",
					"e ∈ port_darts(V)",
					BySets(leaving[0], separation[2], PortDartsMonotone.At(side, V)))
				eMate := b.Have(
					"σ moves e, as σ(e) is elsewhere",
					"σ(e) ∈ port_darts(V) ∧ σ(e) ≠ e",
					By(eIn, leaving[0], leaving[1], mapped, PortMapOnDef.At(V, σ)))
				crossing := b.Have(
					"so e runs from the side to a vertex outside it",
					"fst(e) ∈ «tree side»(V, T, fst(d), fst(σ(d))) ∧ "+
						"fst(σ(e)) ∈ V ∧ "+
						"fst(σ(e)) ∉ «tree side»(V, T, fst(d), fst(σ(d)))",
					By(
						leaving[0],
						leaving[1],
						eMate,
						PortDartMember.At(side, e),
						PortDartMember.At(side, b.TermAs[dart]("σ(e)")),
						PortDartMember.At(V, b.TermAs[dart]("σ(e)"))))
				crossingEdge := b.Have(
					"over a tree edge",
					"T(fst(e), fst(σ(e)))",
					By(eIn, eMate, overTree.At(e)))
				sameEdge := b.Have(
					"which is the edge under d",
					"«vertex pair»(σ, e) = «vertex pair»(σ, d)",
					By(crossing, crossingEdge, separation[3].At(b.TermAs[Nat]("fst(e)"), b.TermAs[Nat]("fst(σ(e))"))))
				orientation := b.Have(
					"one pair lies over each tree edge, so e is d or σ(d)",
					"e = d ∨ e = σ(d)",
					By(eIn, isDart, eMate, moved, sameEdge, unique.At(e, d)))
				b.Show(
					"and σ(d) does not lie over the side",
					By(orientation, crossing, separation[1]))
			}))
		a.Take(side)
		a.Show(
			"the side of d is such a set",
			By(placed, only))
	})
	bridgeFlux := ctx.Lemma(Statement{
		Binders: "∀V U:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀d:prod(num, num). " +
			"∀x y:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"U ⊆ V",
			"C ⊆ port_open(V, σ)",
			"d ∈ port_darts(U)",
			"σ(d) ∉ port_darts(U)",
			"«sole crossing dart»(U, σ, d)",
			"port_flow(V, σ, C, x)",
			"port_flow(V, σ, C, y)",
			"«flow coordinate values»(C, y, x)",
		},
		Conclusion: "x(d) = y(d)",
	}, func(
		a *Argument,
		V, U *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		d *Expr[dart],
		x, y *Arrow[dart, Real],
		mapped, included, openings, dIn, mateOut, sole, xFlow, yFlow, agree Fact,
	) {
		inside := a.TermAs[Fun[dart, dart]]("port_internal(U, σ)")
		sideOpenings := a.TermAs[Set[dart]]("«side openings»(U, C, d)")
		sidePairing := a.Have(
			"the pairs inside U form a port map on U",
			"port_map_on(U, port_internal(U, σ))",
			By(mapped, included, PortInternalMap.At(V, U, σ)))
		sideDarts := a.Have(
			"the openings over U, with d, are darts over U",
			"«side openings»(U, C, d) ⊆ port_darts(U) ∧ d ∈ «side openings»(U, C, d)",
			BySets(dIn))
		finiteSide := a.Have(
			"and finitely many",
			"finite(«side openings»(U, C, d))",
			By(
				sideDarts,
				sidePairing,
				PortMapOnDef.At(U, inside),
				PortDartsFinite.At(U),
				finite_set.FiniteSubset.At(sideOpenings, a.TermAs[Set[dart]]("port_darts(U)"))))
		sideOpen := a.Have(
			"the pairs inside U leave them all open",
			"«side openings»(U, C, d) ⊆ port_open(U, port_internal(U, σ))",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				z := b.FixAs[dart]("z")
				opening := b.Assume()
				over := b.Have(
					"z is a dart over U",
					"z ∈ port_darts(U)",
					BySets(opening, sideDarts))
				fixed := b.Have(
					"d leaves U, and an original opening is fixed by σ, so z is fixed",
					"port_internal(U, σ, z) = z",
					BySets(opening, mateOut, openings, PortOpenDef.At(V, σ), PortInternalDef.At(U, σ, z)))
				b.Show(
					"so z is open inside U",
					BySets(over, fixed, PortOpenDef.At(U, inside)))
			}))
		unchanged := a.Have(
			"a dart over U other than these keeps its partner, which is over U, and is no opening",
			Statement{
				Binders: "∀z:prod(num, num).",
				Hypotheses: []string{
					"z ∈ port_darts(U)",
					"z ∉ «side openings»(U, C, d)",
				},
				Conclusion: "z ∉ C ∧ port_internal(U, σ, z) = σ(z)",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[dart]("z")
				closed := b.Assume()
				stays := b.Have(
					"only d leaves U, so σ(z) is over U",
					"σ(z) ∈ port_darts(U)",
					BySets(closed, sole.At(z)))
				b.Show(
					"so the pair of z is inside U",
					BySets(closed, stays, PortInternalDef.At(U, σ, z)))
			}))
		xSide := a.Have(
			"x restricts to a flow on U whose openings are these",
			"port_flow(U, port_internal(U, σ), «side openings»(U, C, d), x)",
			By(included, unchanged, xFlow, PortFlowRestrict.At(V, U, inside, σ, C, sideOpenings, x)))
		ySide := a.Have(
			"and so does y",
			"port_flow(U, port_internal(U, σ), «side openings»(U, C, d), y)",
			By(included, unchanged, yFlow, PortFlowRestrict.At(V, U, inside, σ, C, sideOpenings, y)))
		sums := a.Have(
			"a flow has zero total over its openings",
			"sum(«side openings»(U, C, d), x) = &0 ∧ sum(«side openings»(U, C, d), y) = &0",
			By(
				sidePairing,
				sideOpen,
				xSide,
				ySide,
				PortFlowBoundaryBalance.At(U, inside, sideOpenings, x),
				PortFlowBoundaryBalance.At(U, inside, sideOpenings, y)))
		others := a.Have(
			"the openings other than d are original openings, where x and y agree",
			"«flow coordinate values»(delete(«side openings»(U, C, d), d), y, x)",
			BySets(agree))
		a.Show(
			"so they agree at d as well",
			By(sideDarts, finiteSide, sums, others, At(lastValue, sideOpenings, d, x, y)))
	})
	treeFlowUnique := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀T:(num → num → bool). " +
			"∀C:set(prod(num, num)). " +
			"∀x y:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_tree(V, T)",
			"«tree dart adjacency»(V, T, σ)",
			"«one actual pair per edge»(V, σ)",
			"C ⊆ port_open(V, σ)",
			"port_flow(V, σ, C, x)",
			"port_flow(V, σ, C, y)",
			"«flow coordinate values»(C, y, x)",
		},
		Conclusion: "«flow coordinate values»(port_darts(V), y, x)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		T *Arrow2[Nat, Nat, Bool],
		C *Expr[Set[dart]],
		x, y *Arrow[dart, Real],
		mapped, tree, overTree, unique, openings, xFlow, yFlow, agree Fact,
	) {
		a.Show(
			"two flows with the same opening values agree at every dart",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				isDart := b.Assume()
				b.Cases(b.TermAs[Bool]("d ∈ C"))
				b.When(
					"at an opening by assumption",
					func(c *Argument, opening Fact) {
						c.Show(
							"x and y agree there",
							By(opening, agree))
					})
				b.Otherwise(
					"off the openings",
					func(c *Argument, notOpening Fact) {
						c.Cases(c.TermAs[Bool]("σ(d) = d"))
						c.When(
							"a fixed dart off the openings opposes itself and carries no flow",
							func(e *Argument, fixed Fact) {
								zero := e.Have(
									"x and y vanish at d",
									"x(d) = &0 ∧ y(d) = &0",
									ByArith(
										fixed,
										notOpening,
										isDart,
										xFlow,
										yFlow,
										PortFlowDef.At(V, σ, C, x),
										PortFlowDef.At(V, σ, C, y)))
								e.Show(
									"so they agree there",
									By(Normalized, zero))
							})
						c.Otherwise(
							"a paired dart is the only dart leaving one side of its tree edge",
							func(e *Argument, moved Fact) {
								U, side := e.ObtainAs[Set[Nat]](
									"take the side U of the tree edge under d",
									"∃U:set(num). U ⊆ V ∧ d ∈ port_darts(U) ∧ σ(d) ∉ port_darts(U) ∧ «sole crossing dart»(U, σ, d)",
									By(mapped, tree, overTree, unique, isDart, moved, At(bridgeSide, V, σ, T, d)))
								e.Show(
									"the flux of x and of y out of U through d agree",
									By(mapped, openings, side, xFlow, yFlow, agree, At(bridgeFlux, V, U, σ, C, d, x, y)))
							})
					})
			}))
	})
	treePairingProperties := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀K:set(prod(num, num)). " +
			"∀T:(num → num → bool).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"K ⊆ «paired inner darts»(V, σ)",
			"graph_tree(V, T)",
			"injective_on(K, λd:prod(num, num). «vertex pair»(σ, d))",
			"image(λd:prod(num, num). «vertex pair»(σ, d), K) = graph_edges(V, T)",
		},
		Conclusion: "port_map_on(V, «tree port map»(σ, K)) ∧ " +
			"graph_connected(V, port_simple(«tree port map»(σ, K))) ∧ " +
			"«tree dart adjacency»(V, T, «tree port map»(σ, K)) ∧ " +
			"«one actual pair per edge»(V, «tree port map»(σ, K))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		K *Expr[Set[dart]],
		T *Arrow2[Nat, Nat, Bool],
		mapped, retained, tree, distinctLabels, treeImage Fact,
	) {
		inner := a.TermAs[Set[dart]]("«paired inner darts»(V, σ)")
		τ := a.TermAs[Fun[dart, dart]]("«tree port map»(σ, K)")
		treeParts := a.Have(
			"a tree is a connected simple graph",
			"simple_graph_on(V, T) ∧ graph_connected(V, T)",
			By(tree, simple_graph.GraphTree.At(V, T)))
		pairing := a.Conjuncts(
			GroupPremises(mapped, retained, treeParts, treeImage, At(treePairing, V, σ, K, T)),
			"the kept pairs form a port map",
			"whose simple graph is the tree")
		connected := a.Have(
			"the kept pairing joins whatever the connected tree joins",
			"graph_connected(V, port_simple(«tree port map»(σ, K)))",
			By(
				treeParts,
				pairing[1],
				simple_graph.ConnectedSupergraph.At(
					V, T, a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(«tree port map»(σ, K))"))))
		involution := a.Have(
			"σ is an involution of the inner darts",
			"∀x:prod(num, num). x ∈ «paired inner darts»(V, σ) ⇒ σ(σ(x)) = x",
			By(mapped, At(PortInnerMate, V, σ)))
		labelled := a.Have(
			"the labels of the retained darts are tree edges",
			"image(λd:prod(num, num). «vertex pair»(σ, d), K) ⊆ graph_edges(V, T)",
			BySets(treeImage))
		overTree := a.Have(
			"every dart the kept pairing moves lies over a tree edge",
			"«tree dart adjacency»(V, T, «tree port map»(σ, K))",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				h := b.Conjuncts(
					b.Assume(),
					"d is a dart",
					"the kept pairing moves d")
				mate := b.Have(
					"its mate is a dart",
					"«tree port map»(σ, K, d) ∈ port_darts(V)",
					By(pairing[0], h[0], PortMapOnDef.At(V, τ)))
				ends := b.Have(
					"the ends of the pair are vertices",
					"fst(d) ∈ V ∧ fst(«tree port map»(σ, K, d)) ∈ V",
					By(
						h[0],
						mate,
						PortDartMember.At(V, d),
						PortDartMember.At(V, b.TermAs[dart]("«tree port map»(σ, K, d)"))))
				kept := b.Have(
					"d is retained, and paired as by σ",
					"d ∈ «pairs selected»(σ, K) ∧ «tree port map»(σ, K, d) = σ(d)",
					By(h[1]))
				label := b.Have(
					"so its label is a tree edge",
					"{fst(d), fst(«tree port map»(σ, K, d))} ∈ graph_edges(V, T)",
					By(
						kept,
						involution,
						retained,
						labelled,
						At(retainedLabels, σ, inner, K, b.TermAs[Set[Set[Nat]]]("graph_edges(V, T)"), d)))
				b.Show(
					"and its ends are adjacent in the tree",
					By(
						label,
						ends,
						treeParts,
						simple_graph.SimpleGraphOn.At(V, T),
						simple_graph.EdgeAdjacent.At(
							V, T, b.TermAs[Nat]("fst(d)"), b.TermAs[Nat]("fst(«tree port map»(σ, K, d))"))))
			}))
		single := a.Have(
			"one kept pair lies over each tree edge",
			"«one actual pair per edge»(V, «tree port map»(σ, K))",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				e := b.FixAs[dart]("e")
				h := b.Conjuncts(
					b.Assume(),
					"d is a dart",
					"e is a dart",
					"the kept pairing moves d",
					"and moves e",
					"d and e lie over the same vertices")
				kept := b.Have(
					"d and e are retained, and paired as by σ",
					"d ∈ «pairs selected»(σ, K) ∧ "+
						"e ∈ «pairs selected»(σ, K) ∧ "+
						"«tree port map»(σ, K, d) = σ(d) ∧ "+
						"«tree port map»(σ, K, e) = σ(e)",
					By(h[2], h[3]))
				same := b.Have(
					"so they have one label for σ",
					"«vertex pair»(σ, d) = «vertex pair»(σ, e)",
					By(kept, h[4]))
				b.Show(
					"and are one dart or mates",
					By(kept, same, mapped, retained, distinctLabels, At(treePairUnique, V, σ, K, d, e)))
			}))
		a.Show(
			"all four properties",
			By(pairing[0], connected, overTree, single))
	})
	completedOpposes := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀H K C:set(prod(num, num)). " +
			"∀p:prod(num, num). " +
			"∀t:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"«pair representatives»(σ, «paired inner darts»(V, σ), H)",
			"K ⊆ H",
			"C ⊆ port_open(V, σ)",
			"p ∈ C",
		},
		Conclusion: "«flow coordinate values»(«unselected pairs»(σ, H, K), " +
			"    λd:prod(num, num). -«completed tree input»(σ, H, K, C, p, t, σ(d)), " +
			"    «completed tree input»(σ, H, K, C, p, t))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		H, K, C *Expr[Set[dart]],
		p *Expr[dart],
		t *Arrow[dart, Real],
		mapped, representatives, retained, openings, root Fact,
	) {
		inner := a.TermAs[Set[dart]]("«paired inner darts»(V, σ)")
		cut := a.TermAs[Set[dart]]("H ∖ K")
		partition := a.Have(
			"the inner pairs split into retained and cut",
			"«retained pair partition»(V, σ, H, K)",
			By(mapped, representatives, retained, At(retainedAndCut, V, σ, H, K)))
		cutInner := a.Have(
			"the cut representatives are inner darts",
			"H ∖ K ⊆ «paired inner darts»(V, σ)",
			BySets(representatives))
		involution := a.Have(
			"σ is an involution of the inner darts",
			"∀x:prod(num, num). x ∈ «paired inner darts»(V, σ) ⇒ σ(σ(x)) = x",
			By(mapped, At(PortInnerMate, V, σ)))
		a.Show(
			"the completed values at the two darts of a cut pair are opposite",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				cutD := b.Assume()
				dInner := b.Have(
					"a cut dart is inner",
					"d ∈ «paired inner darts»(V, σ)",
					BySets(cutD, partition))
				mate := b.Have(
					"as is its mate, which σ returns to d",
					"σ(d) ∈ «paired inner darts»(V, σ) ∧ σ(σ(d)) = d",
					By(mapped, dInner, PortInnerMate.At(V, σ, d)))
				avoids := b.Have(
					"neither is an original opening, so neither is p",
					"d ∉ C ∧ σ(d) ∉ C ∧ d ≠ p ∧ σ(d) ≠ p",
					BySets(dInner, mate, openings, root, PortOpenDef.At(V, σ)))
				cutSide := b.Have(
					"d or σ(d) is the cut representative",
					"d ∈ H ∖ K ∨ σ(d) ∈ H ∖ K",
					By(cutD, dInner, cutInner, involution, functions.SelectedPairsMember.At(inner, cut, σ, d)))
				single := b.Have(
					"but not both, the representatives meeting each pair once",
					"¬(d ∈ H ∧ σ(d) ∈ H)",
					BySets(mate, representatives))
				b.Cases(b.TermAs[Bool]("d ∈ H ∖ K"))
				b.When(
					"d is the cut representative: it is prescribed t(d) and its mate -t(d)",
					func(c *Argument, representative Fact) {
						mateNot := c.Have(
							"σ(d) is not",
							"σ(d) ∉ H ∖ K",
							BySets(representative, single))
						values := c.Have(
							"the completed values at d and σ(d)",
							"«completed tree input»(σ, H, K, C, p, t, d) = t(d) ∧ "+
								"«completed tree input»(σ, H, K, C, p, t, σ(d)) = -t(d)",
							By(Normalized, representative, mateNot, avoids, mate))
						c.Show(
							"are opposite",
							ByArith(values))
					})
				b.Otherwise(
					"σ(d) is the cut representative: it is prescribed t(σ(d)) and d gets -t(σ(d))",
					func(c *Argument, notRepresentative Fact) {
						mateRep := c.Have(
							"σ(d) is the representative",
							"σ(d) ∈ H ∖ K",
							By(notRepresentative, cutSide))
						values := c.Have(
							"the completed values at σ(d) and d",
							"«completed tree input»(σ, H, K, C, p, t, σ(d)) = t(σ(d)) ∧ "+
								"«completed tree input»(σ, H, K, C, p, t, d) = -t(σ(d))",
							By(Normalized, mateRep, notRepresentative, avoids, mate))
						c.Show(
							"are opposite",
							ByArith(values))
					})
			}))
	})
	flowReadsData := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀H K C:set(prod(num, num)). " +
			"∀p:prod(num, num). " +
			"∀t x:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"«pair representatives»(σ, «paired inner darts»(V, σ), H)",
			"K ⊆ H",
			"C ⊆ port_open(V, σ)",
			"port_flow(V, σ, C, x)",
			"«flow coordinate values»(«free flow darts»(H, K, C, p), t, x)",
		},
		Conclusion: "«flow coordinate values»(delete(«opened tree boundary»(σ, H, K, C), p), " +
			"    «prescribed flow values»(σ, H, K, C, t), " +
			"    x)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		H, K, C *Expr[Set[dart]],
		p *Expr[dart],
		t, x *Arrow[dart, Real],
		mapped, representatives, retained, openings, flow, onFree Fact,
	) {
		inner := a.TermAs[Set[dart]]("«paired inner darts»(V, σ)")
		cut := a.TermAs[Set[dart]]("H ∖ K")
		partition := a.Have(
			"the inner pairs split into retained and cut",
			"«retained pair partition»(V, σ, H, K)",
			By(mapped, representatives, retained, At(retainedAndCut, V, σ, H, K)))
		cutInner := a.Have(
			"the cut representatives are inner darts",
			"H ∖ K ⊆ «paired inner darts»(V, σ)",
			BySets(representatives))
		involution := a.Have(
			"σ is an involution of the inner darts",
			"∀z:prod(num, num). z ∈ «paired inner darts»(V, σ) ⇒ σ(σ(z)) = z",
			By(mapped, At(PortInnerMate, V, σ)))
		a.Show(
			"x reads the prescribed values off the free darts and their mates",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				listed := b.Assume()
				b.Cases(b.TermAs[Bool]("d ∈ C ∨ d ∈ H ∖ K"))
				b.When(
					"d is a free dart, where x takes t",
					func(c *Argument, prescribed Fact) {
						free := c.Have(
							"d is free",
							"d ∈ «free flow darts»(H, K, C, p)",
							BySets(prescribed, listed))
						c.Show(
							"so x(d) = t(d)",
							By(free, prescribed, onFree.At(d)))
					})
				b.Otherwise(
					"d is the mate of a cut representative, where x opposes",
					func(c *Argument, other Fact) {
						cutD := c.Have(
							"d lies on a cut pair",
							"d ∈ «unselected pairs»(σ, H, K)",
							BySets(listed, other))
						dInner := c.Have(
							"so d is inner",
							"d ∈ «paired inner darts»(V, σ)",
							BySets(cutD, partition))
						cutSide := c.Have(
							"d or σ(d) is the cut representative",
							"d ∈ H ∖ K ∨ σ(d) ∈ H ∖ K",
							By(cutD, dInner, cutInner, involution, functions.SelectedPairsMember.At(inner, cut, σ, d)))
						mateFree := c.Have(
							"so σ(d) is a free dart",
							"σ(d) ∈ «free flow darts»(H, K, C, p)",
							BySets(other, cutSide))
						apart := c.Have(
							"d is a dart and no opening",
							"d ∈ port_darts(V) ∧ d ∉ C",
							BySets(dInner, other))
						c.Show(
							"so x(d) = -x(σ(d)) = -t(σ(d))",
							By(apart, other, mateFree, onFree.At(c.TermAs[dart]("σ(d)")), flow, PortFlowDef.At(V, σ, C, x)))
					})
			}))
	})
	treeCoordinates := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀H K C:set(prod(num, num)). " +
			"∀p:prod(num, num). " +
			"∀T:(num → num → bool).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"«pair representatives»(σ, «paired inner darts»(V, σ), H)",
			"K ⊆ H",
			"C ⊆ port_open(V, σ)",
			"p ∈ C",
			"graph_tree(V, T)",
			"injective_on(K, λd:prod(num, num). «vertex pair»(σ, d))",
			"image(λd:prod(num, num). «vertex pair»(σ, d), K) = graph_edges(V, T)",
		},
		Conclusion: "«exact flow coordinates»(V, σ, C, «free flow darts»(H, K, C, p))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		H, K, C *Expr[Set[dart]],
		p *Expr[dart],
		T *Arrow2[Nat, Nat, Bool],
		mapped, representatives, retained, openings, root, tree, distinctLabels, treeImage Fact,
	) {
		inner := a.TermAs[Set[dart]]("«paired inner darts»(V, σ)")
		cut := a.TermAs[Set[dart]]("H ∖ K")
		τ := a.TermAs[Fun[dart, dart]]("«tree port map»(σ, K)")
		opened := a.TermAs[Set[dart]]("«opened tree boundary»(σ, H, K, C)")
		keptInner := a.Have(
			"the retained darts and the cut representatives are inner darts",
			"K ⊆ «paired inner darts»(V, σ) ∧ H ∖ K ⊆ «paired inner darts»(V, σ)",
			BySets(representatives, retained))
		treePairing := a.Conjuncts(
			GroupPremises(
				mapped,
				keptInner,
				tree,
				distinctLabels,
				treeImage,
				At(treePairingProperties, V, σ, K, T)),
			"the kept pairs form a port map",
			"which is connected",
			"whose pairs lie over tree edges",
			"one pair over each tree edge")
		openedOpen := a.Have(
			"the original openings and the cut darts are openings of the kept pairing",
			"«opened tree boundary»(σ, H, K, C) ⊆ port_open(V, «tree port map»(σ, K))",
			By(mapped, representatives, retained, openings, At(cutsOpen, V, σ, H, K, C)))
		openedDarts := a.Have(
			"so they are darts",
			"«opened tree boundary»(σ, H, K, C) ⊆ port_darts(V)",
			BySets(openedOpen, PortOpenDef.At(V, τ)))
		finiteOpened := a.Have(
			"and finitely many",
			"finite(«opened tree boundary»(σ, H, K, C))",
			By(
				openedDarts,
				treePairing[0],
				PortMapOnDef.At(V, τ),
				PortDartsFinite.At(V),
				finite_set.FiniteSubset.At(opened, a.TermAs[Set[dart]]("port_darts(V)"))))
		rootOpened := a.Have(
			"p is one of them",
			"p ∈ «opened tree boundary»(σ, H, K, C)",
			BySets(root))
		involution := a.Have(
			"σ is an involution of the inner darts",
			Statement{
				Binders: "∀z:prod(num, num).",
				Hypotheses: []string{
					"z ∈ «paired inner darts»(V, σ)",
				},
				Conclusion: "σ(z) ∈ «paired inner darts»(V, σ) ∧ σ(σ(z)) = z",
			},
			By(mapped, At(PortInnerMate, V, σ)))
		cutPairs := a.Have(
			"σ exchanges the two darts of each cut pair",
			"«unselected pairs»(σ, H, K) ⊆ «paired inner darts»(V, σ) ∧ "+
				"(∀d:prod(num, num). d ∈ «unselected pairs»(σ, H, K) ⇒ σ(d) ∈ «unselected pairs»(σ, H, K))",
			By(keptInner, involution, functions.SelectedPairsInvolution.At(inner, cut, σ)))
		exists := a.Have(
			"any values on the free darts are taken by a flow",
			"∀t:(prod(num, num) → real). ∃x:(prod(num, num) → real). "+
				"    port_flow(V, σ, C, x) ∧ «flow coordinate values»(«free flow darts»(H, K, C, p), t, x)",
			Derive(func(b *Argument) {
				t := b.FixAs[Fun[dart, Real]]("t")
				prescribed := b.TermAs[Fun[dart, Real]]("«prescribed flow values»(σ, H, K, C, t)")
				completed := b.TermAs[Fun[dart, Real]]("«completed tree input»(σ, H, K, C, p, t)")
				balanced := b.Have(
					"prescribe t on the free darts, its negative on their cut mates, and balance at p",
					"Σ_{d∈«opened tree boundary»(σ, H, K, C)} «completed tree input»(σ, H, K, C, p, t, d) = &0",
					By(finiteOpened, rootOpened, At(completedSum, opened, p, prescribed)))
				x, routed := b.ObtainAs[Fun[dart, Real]](
					"route these balanced values through the kept pairing",
					"∃x:(prod(num, num) → real). "+
						"    port_flow(V, «tree port map»(σ, K), «opened tree boundary»(σ, H, K, C), x) ∧ "+
						"    (∀d:prod(num, num). "+
						"        d ∈ «opened tree boundary»(σ, H, K, C) ⇒ "+
						"        x(d) = «completed tree input»(σ, H, K, C, p, t, d))",
					By(
						treePairing[0],
						treePairing[1],
						openedOpen,
						balanced,
						BalancedFlowExists.At(V, τ, opened, completed)))
				route := b.Conjuncts(
					routed,
					"x is a flow of the kept pairing",
					"x takes the completed values at the openings")
				opposite := b.Have(
					"the completed values are opposite across each cut pair",
					"«flow coordinate values»(«unselected pairs»(σ, H, K), "+
						"    λd:prod(num, num). -«completed tree input»(σ, H, K, C, p, t, σ(d)), "+
						"    «completed tree input»(σ, H, K, C, p, t))",
					By(mapped, representatives, retained, openings, root, At(completedOpposes, V, σ, H, K, C, p, t)))
				xOpposes := b.Have(
					"so x opposes across the cut pairs",
					"«flow coordinate values»(«unselected pairs»(σ, H, K), λd:prod(num, num). -x(σ(d)), x)",
					Derive(func(c *Argument) {
						d := c.FixAs[dart]("d")
						cutD := c.Assume()
						both := c.Have(
							"d and σ(d) are openings of the kept pairing",
							"d ∈ «opened tree boundary»(σ, H, K, C) ∧ σ(d) ∈ «opened tree boundary»(σ, H, K, C)",
							BySets(cutD, cutPairs))
						c.Show(
							"where x takes the completed values",
							By(both, cutD, route[1].At(d), route[1].At(c.TermAs[dart]("σ(d)")), opposite.At(d)))
					}))
				flow := b.Have(
					"x is then a flow for σ",
					"port_flow(V, σ, C, x)",
					By(
						mapped,
						representatives,
						retained,
						openings,
						route[0],
						xOpposes,
						At(flowsAcrossCuts, V, σ, H, K, C, x)))
				free := b.Have(
					"taking the values t on the free darts",
					"«flow coordinate values»(«free flow darts»(H, K, C, p), t, x)",
					Derive(func(c *Argument) {
						d := c.FixAs[dart]("d")
						isFree := c.Assume()
						where := c.Have(
							"a free dart is an opening of the kept pairing other than p, prescribed t",
							"d ∈ «opened tree boundary»(σ, H, K, C) ∧ d ≠ p ∧ (d ∈ C ∨ d ∈ H ∖ K)",
							BySets(isFree, representatives, openings, root, PortOpenDef.At(V, σ)))
						c.Show(
							"where the completed value is t(d)",
							By(where, route[1].At(d)))
					}))
				b.Take(x)
				b.Show(
					"x is such a flow",
					By(flow, free))
			}))
		agree := a.Have(
			"two flows with the same values on the free darts agree",
			Statement{
				Binders: "∀t x y:(prod(num, num) → real).",
				Hypotheses: []string{
					"port_flow(V, σ, C, x)",
					"«flow coordinate values»(«free flow darts»(H, K, C, p), t, x)",
					"port_flow(V, σ, C, y)",
					"«flow coordinate values»(«free flow darts»(H, K, C, p), t, y)",
				},
				Conclusion: "«flow coordinate values»(port_darts(V), y, x)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Fun[dart, Real]]("t")
				x := b.FixAs[Fun[dart, Real]]("x")
				y := b.FixAs[Fun[dart, Real]]("y")
				h := b.Conjuncts(
					b.Assume(),
					"x is a flow",
					"x takes the values t on the free darts",
					"y is a flow",
					"y takes the values t on the free darts")
				xKept := b.Have(
					"x is a flow of the kept pairing",
					"port_flow(V, «tree port map»(σ, K), «opened tree boundary»(σ, H, K, C), x)",
					By(mapped, representatives, retained, openings, h[0], At(flowsAcrossCuts, V, σ, H, K, C, x)))
				yKept := b.Have(
					"and so is y",
					"port_flow(V, «tree port map»(σ, K), «opened tree boundary»(σ, H, K, C), y)",
					By(mapped, representatives, retained, openings, h[2], At(flowsAcrossCuts, V, σ, H, K, C, y)))
				sums := b.Have(
					"so each sums to zero over the openings of the kept pairing",
					"sum(«opened tree boundary»(σ, H, K, C), x) = &0 ∧ sum(«opened tree boundary»(σ, H, K, C), y) = &0",
					By(
						treePairing[0],
						openedOpen,
						xKept,
						yKept,
						PortFlowBoundaryBalance.At(V, τ, opened, x),
						PortFlowBoundaryBalance.At(V, τ, opened, y)))
				offRoot := b.Have(
					"off p both take the prescribed values",
					"«flow coordinate values»(delete(«opened tree boundary»(σ, H, K, C), p), y, x)",
					Derive(func(c *Argument) {
						d := c.FixAs[dart]("d")
						listed := c.Assume()
						c.Show(
							"x(d) and y(d) are both the prescribed value",
							By(
								listed,
								mapped,
								representatives,
								retained,
								openings,
								h[0],
								h[1],
								h[2],
								h[3],
								At(flowReadsData, V, σ, H, K, C, p, t, x, d),
								At(flowReadsData, V, σ, H, K, C, p, t, y, d)))
					}))
				atRoot := b.Have(
					"so at p as well, the totals being equal",
					"x(p) = y(p)",
					By(finiteOpened, rootOpened, sums, offRoot, At(lastValue, opened, p, x, y)))
				onOpened := b.Have(
					"so x and y agree at every opening of the kept pairing",
					"«flow coordinate values»(«opened tree boundary»(σ, H, K, C), y, x)",
					BySets(atRoot, offRoot))
				b.Show(
					"and flows of a tree pairing agreeing on its openings agree everywhere",
					By(
						treePairing[0],
						tree,
						treePairing[2],
						treePairing[3],
						openedOpen,
						xKept,
						yKept,
						onOpened,
						At(treeFlowUnique, V, τ, T, opened, x, y)))
			}))
		a.Show(
			"the free darts are exact coordinates of the flows",
			Derive(func(b *Argument) {
				t := b.FixAs[Fun[dart, Real]]("t")
				x, made := b.ObtainAs[Fun[dart, Real]](
					"a flow x with the values t on the free darts",
					"∃x:(prod(num, num) → real). "+
						"    port_flow(V, σ, C, x) ∧ «flow coordinate values»(«free flow darts»(H, K, C, p), t, x)",
					By(exists.At(t)))
				b.Take(x)
				b.Show(
					"any other agrees with it",
					By(made, agree))
			}))
	})
	freeCount := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀H K C:set(prod(num, num)). ∀p:prod(num, num).",
		Hypotheses: []string{
			"finite(H)",
			"K ⊆ H",
			"finite(C)",
			"p ∈ C",
			"H ∩ C = ∅",
			"card(K) + 1 = card(V)",
		},
		Conclusion: "card(«free flow darts»(H, K, C, p)) = card(H) + card(C) - card(V)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		H, K, C *Expr[Set[dart]],
		p *Expr[dart],
		finiteH, retained, finiteC, root, apart, treeSize Fact,
	) {
		cut := a.TermAs[Set[dart]]("H ∖ K")
		rest := a.TermAs[Set[dart]]("delete(C, p)")
		cutCount := a.Have(
			"the cut representatives number card(H) - card(K)",
			"finite(H ∖ K) ∧ card(H ∖ K) = card(H) - card(K)",
			By(finiteH, retained, cardinality.CardDiff.At(H, K), finite_set.FiniteDiff.At(H, K)))
		restCount := a.Have(
			"the openings other than p number card(C) - 1",
			"finite(delete(C, p)) ∧ card(delete(C, p)) = card(C) - 1",
			By(finiteC, root, cardinality.CardDelete.At(C, p), finite_set.FiniteDelete.At(C, p)))
		disjoint := a.Have(
			"no opening is a representative",
			"(H ∖ K) ∩ delete(C, p) = ∅",
			BySets(apart))
		union := a.Have(
			"the free darts are the two kinds together",
			"card(«free flow darts»(H, K, C, p)) = card(H ∖ K) + card(delete(C, p))",
			By(cutCount, restCount, disjoint, cardinality.CardUnion.At(cut, rest)))
		fewer := a.Have(
			"there are at most as many retained darts as representatives",
			"card(K) ≤ card(H)",
			By(finiteH, retained, cardinality.CardSubset.At(K, H)))
		some := a.Have(
			"and at least one opening",
			"1 ≤ card(C)",
			ByArith(Normalized, finiteC, root, cardinality.CardEqZero.At(C), set_basic.MemberNotEmpty.At(C)))
		a.Show(
			"so card(H) - card(K) + card(C) - 1 = card(H) + card(C) - card(V)",
			ByArith(some, fewer, union, treeSize, restCount, cutCount))
	})
	coordinatesWithTree := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀p:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_open(V, σ)",
			"p ∈ C",
			"graph_connected(V, port_simple(σ))",
		},
		Conclusion: "∃H K:set(prod(num, num)). " +
			"    «free flow darts»(H, K, C, p) ⊆ port_darts(V) ∧ " +
			"    card(«free flow darts»(H, K, C, p)) = " +
			"    div(card(«paired inner darts»(V, σ)), 2) + card(C) - card(V) ∧ " +
			"    «exact flow coordinates»(V, σ, C, «free flow darts»(H, K, C, p))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		p *Expr[dart],
		mapped, openings, root, connected Fact,
	) {
		inner := a.TermAs[Set[dart]]("«paired inner darts»(V, σ)")
		darts := a.TermAs[Set[dart]]("port_darts(V)")
		finiteV := a.Have(
			"V is finite",
			"finite(V)",
			By(mapped, PortMapOnDef.At(V, σ)))
		finiteDarts := a.Have(
			"so are its darts",
			"finite(port_darts(V))",
			By(finiteV, PortDartsFinite.At(V)))
		openingDarts := a.Have(
			"the openings are darts",
			"C ⊆ port_darts(V)",
			BySets(openings, PortOpenDef.At(V, σ)))
		finiteC := a.Have(
			"and finitely many",
			"finite(C)",
			By(openingDarts, finiteDarts, finite_set.FiniteSubset.At(C, darts)))
		nonempty := a.Have(
			"the opening p lies at a vertex, so V is not empty",
			"V ≠ ∅",
			BySets(root, openingDarts, PortDartMember.At(V, p)))
		finiteInner := a.Have(
			"there are finitely many inner darts",
			"finite(«paired inner darts»(V, σ))",
			By(finiteDarts, finite_set.FiniteDiff.At(darts, a.TermAs[Set[dart]]("port_open(V, σ)"))))
		H, representatives := a.ObtainAs[Set[dart]](
			"choose one representative in each inner pair",
			"∃H:set(prod(num, num)). "+
				"    «pair representatives»(σ, «paired inner darts»(V, σ), H) ∧ "+
				"    card(«paired inner darts»(V, σ)) = 2 * card(H)",
			By(
				mapped,
				finiteInner,
				At(PortInnerMate, V, σ),
				cardinality.InvolutionRepresentatives.At(inner, σ)))
		T, spanning := a.ObtainAs[Fun2[Nat, Nat, Bool]](
			"choose a spanning tree of the simple graph",
			"∃T:(num → num → bool). graph_tree(V, T) ∧ graph_edges(V, T) ⊆ graph_edges(V, port_simple(σ))",
			By(
				mapped,
				finiteV,
				nonempty,
				connected,
				PortProjection.At(V, σ),
				simple_graph.SpanningTreeExists.At(V, a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"))))
		K, retained := a.ObtainAs[Set[dart]](
			"retain one representative over each tree edge",
			"∃K:set(prod(num, num)). "+
				"    K ⊆ H ∧ "+
				"    injective_on(K, λd:prod(num, num). «vertex pair»(σ, d)) ∧ "+
				"    image(λd:prod(num, num). «vertex pair»(σ, d), K) = graph_edges(V, T)",
			By(mapped, representatives, spanning, At(treeRepresentatives, V, σ, H, T)))
		interior := a.Have(
			"the representatives are darts and no openings",
			"H ⊆ port_darts(V) ∧ H ∩ C = ∅",
			BySets(representatives, openings))
		finite := a.Have(
			"there are finitely many representatives and retained darts",
			"finite(H) ∧ finite(K)",
			By(
				interior,
				finiteDarts,
				retained,
				finite_set.FiniteSubset.At(H, darts),
				finite_set.FiniteSubset.At(K, H)))
		half := a.Have(
			"the representatives count the inner pairs",
			"card(H) = div(card(«paired inner darts»(V, σ)), 2)",
			ByArith(representatives, nat_div_mod.DivMult.At(a.TermAs[Nat]("2"), a.TermAs[Nat]("card(H)"))))
		edgeCount := a.Have(
			"the retained darts count the tree edges once each",
			"card(graph_edges(V, T)) = card(K)",
			By(
				finite,
				retained,
				cardinality.CardImageInj.At(
					a.TermAs[Fun[dart, Set[Nat]]]("λd:prod(num, num). «vertex pair»(σ, d)"), K)))
		treeEdges := a.Have(
			"a spanning tree has one edge fewer than vertices",
			"card(graph_edges(V, T)) + 1 = card(V)",
			By(finiteV, spanning, simple_graph.TreeEdgeCount.At(V, T)))
		treeSize := a.Have(
			"so there is one retained dart fewer than vertices",
			"card(K) + 1 = card(V)",
			ByArith(edgeCount, treeEdges))
		freeDarts := a.Have(
			"the free darts are darts",
			"«free flow darts»(H, K, C, p) ⊆ port_darts(V)",
			BySets(interior, openingDarts))
		freeSize := a.Have(
			"their number is card(H) + card(C) - card(V)",
			"card(«free flow darts»(H, K, C, p)) = card(H) + card(C) - card(V)",
			By(interior, finite, finiteC, retained, root, treeSize, At(freeCount, V, H, K, C, p)))
		exact := a.Have(
			"and they are exact coordinates of the flows",
			"«exact flow coordinates»(V, σ, C, «free flow darts»(H, K, C, p))",
			By(
				mapped,
				representatives,
				retained,
				openings,
				root,
				spanning,
				At(treeCoordinates, V, σ, H, K, C, p, T)))
		a.Take(H)
		a.Take(K)
		a.Show(
			"so H and K give the counted free darts",
			By(freeDarts, freeSize, half, exact))
	})
	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		mapped, connected, positive, distinct, openings Fact,
	) {
		C := a.TermAs[Set[dart]]("port_boundary(n, b)")
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		first := a.Have(
			"the first terminal b(0) is an opening",
			"b(0) ∈ port_boundary(n, b)",
			BySets(positive, PortBoundaryDef.At(n, b)))
		listed := a.Have(
			"there are n indices",
			"finite({i:num | i < n}) ∧ card({i:num | i < n}) = n",
			By(
				num_segment.FiniteBelowStrict.At(n),
				num_segment.HasSizeBelowStrict.At(n),
				cardinality.CardOfSized.At(indices, n)))
		count := a.Have(
			"so n distinct terminals",
			"card(port_boundary(n, b)) = n",
			By(listed, distinct, PortBoundaryDef.At(n, b), cardinality.CardImageInj.At(b, indices)))
		_, _, free := a.Obtain2As[Set[dart], Set[dart]](
			"the free darts of a spanning tree, rooted at b(0)",
			"∃H K:set(prod(num, num)). "+
				"    «free flow darts»(H, K, port_boundary(n, b), b(0)) ⊆ port_darts(V) ∧ "+
				"    card(«free flow darts»(H, K, port_boundary(n, b), b(0))) = "+
				"    div(card(«paired inner darts»(V, σ)), 2) + card(port_boundary(n, b)) - card(V) ∧ "+
				"    «exact flow coordinates»(V, "+
				"        σ, "+
				"        port_boundary(n, b), "+
				"        «free flow darts»(H, K, port_boundary(n, b), b(0)))",
			By(mapped, openings, first, connected, At(coordinatesWithTree, V, σ, C, a.TermAs[dart]("b(0)"))))
		a.Show(
			"they are free coordinates of the flows, as many as counted",
			Simp(Fwd(PortDegreesOfFreedomDef)),
			Derive(func(c *Argument) {
				c.Take(c.TermAs[Set[dart]]("«free flow darts»(H, K, port_boundary(n, b), b(0))"))
				c.Show(
					"with n terminals",
					By(count, free))
			}))
	})
}
