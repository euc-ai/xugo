package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/disk_euler"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

type portDart = Prod[Nat, Nat]

// PanelPatchFacts — a patch with names below M has its terminals among the
// darts, a vertex at its first terminal, a positive bound on the names and a
// positive number of terminals: the terminals are open darts, and the vertex
// of the first terminal has a name below M.
var PanelPatchFacts = panelPatchFactsThm{family.Add(registry.ProofEntry{
	Name: "PanelPatchFacts",
	Key:  "prop_54052e14e7527534",
	Build: family.Theorem(Statement{
		Binders: "∀M n:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p:(num → num).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
			"port_names(V, M, p)",
		},
		Conclusion: "port_boundary(n, b) ⊆ port_darts(V) ∧ fst(b(0)) ∈ V ∧ 0 < M ∧ 0 < n",
	}, func(
		a *Argument,
		M, n *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p *Arrow[Nat, Nat],
		patchF, named Fact,
	) {
		patch := a.Conjuncts(
			a.Unfolded(patchF, port_map.PortPatchDef),
			"σ is a port map on V",
			"V is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		openIn := a.Have(
			"the open darts are darts",
			"port_open(V, σ) ⊆ port_darts(V)",
			Simp(Fwd(port_map.PortOpenDef)),
			BySets())
		onDarts := a.Have(
			"the terminals are darts",
			"port_boundary(n, b) ⊆ port_darts(V)",
			BySets(patch[4], openIn))
		first := a.Have(
			"the first terminal sits at a vertex of V",
			"fst(b(0)) ∈ V",
			BySets(
				patch[2],
				onDarts,
				port_map.PortBoundaryDef,
				port_map.PortDartsDef,
				set_product.InCrossProjections))
		some := a.Have(
			"a vertex has a name below M, so M is positive",
			"0 < M",
			ByArith(
				first,
				a.Conjuncts(
					a.Unfolded(named, PortNamesDef),
					"the names are distinct",
					"the names are below M")[1].At(
					a.TermAs[Nat]("fst(b(0))"))))
		a.Show(
			"the four facts",
			By(onDarts, first, some, patch[2]))
	}),
})}

// PanelTreeLabels — on a patch with names below M, the bases of the tree
// labels, B = (M(n + 1)⁴ + 2)⁴ and L = (M(n + 1)⁴ + 2)²⁰, are positive, and
// some labeling passes the tree checks over the panel labels with every vertex
// reading the number of vertices: the panel labels are distinct names below
// M(n + 1)⁴ (PanelNames), so TreeLabelsExist gives labels that read the size
// of each component, and the patch is connected, so every component is V.
var PanelTreeLabels = panelTreeLabelsThm{family.Add(registry.ProofEntry{
	Name: "PanelTreeLabels",
	Key:  "prop_b5c184c4a8f929fa",
	Build: family.Theorem(Statement{
		Binders: "∀M n B L:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p:(num → num).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
			"port_names(V, M, p)",
			"B = (M * (n + 1) ^ 4 + 2) ^ 4",
			"L = (M * (n + 1) ^ 4 + 2) ^ 20",
		},
		Conclusion: "0 < B ∧ " +
			"0 < L ∧ " +
			"(∃y:(num → num). " +
			"    port_checks(V, σ, «label», L, port_tree_test(B), y) ∧ " +
			"    (∀u:num. u ∈ V ⇒ rem(y(u), B) = card(V)))",
	}, func(
		a *Argument,
		M, n, B, L *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p *Arrow[Nat, Nat],
		patchF, named, base, letters Fact,
	) {
		patch := a.Conjuncts(
			a.Unfolded(patchF, port_map.PortPatchDef),
			"σ is a port map on V",
			"V is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		labels := a.Conjuncts(
			GroupPremises(patch[3], named, At(PanelNames, M, n, V, b, p)),
			"the labels are distinct names below M(n+1)⁴",
			"a port's digit is zero exactly off the boundary",
			"a terminal's digit is its index plus one")
		radices := a.Have(
			"the tree base and the alphabet of the tree labels are positive",
			"0 < B ∧ 0 < L",
			By(
				base,
				letters,
				a.Have(
					"their common base M(n+1)⁴ + 2 is not 0",
					"M * (n + 1) ^ 4 + 2 ≠ 0",
					ByArith()),
				nat_order.PowPositive.At(a.TermAs[Nat]("M * (n + 1) ^ 4 + 2"), a.TermAs[Nat]("4")),
				nat_order.PowPositive.At(a.TermAs[Nat]("M * (n + 1) ^ 4 + 2"), a.TermAs[Nat]("20"))))
		y, sizes := a.UnpackAs[Fun[Nat, Nat]](
			GroupPremises(
				patch[0],
				labels[0],
				At(TreeLabelsExist, a.TermAs[Nat]("M * (n + 1) ^ 4"), V, σ, a.TermAs[Fun[Nat, Nat]]("«label»"))),
			"y")
		sized := a.Conjuncts(
			a.Have(
				"in the bases B and L, y passes the tree checks and records the size of each component",
				"port_checks(V, σ, «label», L, port_tree_test(B), y) ∧ "+
					"(∀u:num. u ∈ V ⇒ rem(y(u), B) = card({v:num | v ∈ V ∧ graph_reachable(V, port_simple(σ), u, v)}))",
				base.Rw(),
				letters.Rw(),
				By(sizes)),
			"y passes the tree checks",
			"y records the size of each component")
		whole := a.Have(
			"the patch is connected, so the component of every vertex is V",
			"∀u:num. u ∈ V ⇒ {v:num | v ∈ V ∧ graph_reachable(V, port_simple(σ), u, v)} = V",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("u")
				inside := a.Assume()
				a.Do(Simp(Fwd(set_basic.Extension)))
				a.Show(
					"u reaches every vertex",
					BySets(
						inside,
						patch[1],
						simple_graph.ConnectedDef.At(V, a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"))))
			}))
		passing := a.Have(
			"y passes the tree checks and reads the number of vertices",
			"∃y:(num → num). "+
				"    port_checks(V, σ, «label», L, port_tree_test(B), y) ∧ "+
				"    (∀u:num. u ∈ V ⇒ rem(y(u), B) = card(V))",
			Witness(y),
			By(sized[0], sized[1], whole))
		a.Show(
			"the bases and the labels",
			By(radices, passing))
	}),
})}

// PortChecksSplit — a radius-one test that asks for the tree test on the
// lowest field of a label, below L, and for a condition R that reads the
// ports only at the four ports, is passed exactly when the lowest fields pass
// the tree checks, the labeling vanishes off V and stays below the alphabet
// bound on V, and R holds at every vertex with the ports read as plain
// functions. The checks hand the test the ports cut off at 4: R does not see
// the cut, and the lowest field of a cut-off label is the cut-off lowest field.
var PortChecksSplit = portChecksSplitThm{family.Add(registry.ProofEntry{
	Name: "PortChecksSplit",
	Key:  "prop_62c609479933d048",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀A B L:num. " +
			"∀z:(num → num). " +
			"∀R:(num → num → (num → num) → (num → num) → (num → num) → bool).",
		Hypotheses: []string{
			"0 < L",
			"∀a x:num. ∀P Q Z P' Q' Z':(num → num). " +
				"    (∀i:num. i < 4 ⇒ P'(i) = P(i) ∧ Q'(i) = Q(i) ∧ Z'(i) = Z(i)) ∧ R(a, x, P, Q, Z) ⇒ " +
				"    R(a, x, P', Q', Z')",
		},
		Conclusion: "port_checks(V, " +
			"    σ, " +
			"    q, " +
			"    A, " +
			"    λa x:num. λP Q Z:(num → num). " +
			"        port_tree_test(B, a, rem(x, L), P, Q, λi:num. rem(Z(i), L)) ∧ R(a, x, P, Q, Z), " +
			"    z) ⇔ " +
			"port_checks(V, σ, q, L, port_tree_test(B), λu:num. rem(z(u), L)) ∧ " +
			"(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ " +
			"(∀u:num. " +
			"    u ∈ V ⇒ " +
			"    z(u) < A ∧ " +
			"    R(q(u), z(u), λi:num. snd(σ((u, i))), λi:num. q(fst(σ((u, i)))), λi:num. z(fst(σ((u, i))))))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		q *Arrow[Nat, Nat],
		A, B, L *Expr[Nat],
		z *Arrow[Nat, Nat],
		R Term,
		positive, local Fact,
	) {
		uncut := a.Have(
			"R reads the cut-off ports as the plain ones",
			"∀a x:num. ∀P Q Z:(num → num). "+
				"    R(a, "+
				"        x, "+
				"        λi:num. COND(i < 4, P(i), 0), "+
				"        λi:num. COND(i < 4, Q(i), 0), "+
				"        λi:num. COND(i < 4, Z(i), 0)) ⇔ "+
				"    R(a, x, P, Q, Z)",
			Derive(func(a *Argument) {
				ownName, x := a.FixAs[Nat]("a"), a.FixAs[Nat]("x")
				P, Q, Z := a.FixAs[Fun[Nat, Nat]]("P"), a.FixAs[Fun[Nat, Nat]]("Q"), a.FixAs[Fun[Nat, Nat]]("Z")
				cutP := a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, P(i), 0)")
				cutQ := a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, Q(i), 0)")
				cutZ := a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, Z(i), 0)")
				a.Show(
					"the cut and the plain ports agree at the four ports",
					By(
						local.At(ownName, x, cutP, cutQ, cutZ, P, Q, Z),
						local.At(ownName, x, P, Q, Z, cutP, cutQ, cutZ)))
			}))
		cutRem := a.Have(
			"the lowest field of a cut-off label is the cut-off lowest field",
			"∀Z:(num → num). (λi:num. rem(COND(i < 4, Z(i), 0), L)) = (λi:num. COND(i < 4, rem(Z(i), L), 0))",
			Derive(func(a *Argument) {
				a.FixAs[Fun[Nat, Nat]]("Z")
				a.Do(Funext())
				a.FixAs[Nat]("i")
				a.Show(
					"the remainder of 0 is 0",
					By(nat_div_mod.ZeroMod.At(L)))
			}))
		nonzero := a.Have(
			"L is not 0",
			"L ≠ 0",
			ByArith(positive))
		below := a.Have(
			"every lowest field is below L",
			"∀u:num. rem(z(u), L) < L",
			a.ForEach(func(u *Expr[Nat]) Action {
				return By(nonzero, nat_div_mod.Division.At(z.Apply(u), L))
			}))
		a.Do(Simp(Fwd(PortChecksDef), Fwd(indexed_functions.IndexedFunctionsDef), Fwd(cutRem), Fwd(uncut)))
		a.Iff()
		a.Forward(
			"a labeling that passes the checks has lowest fields that pass the tree checks",
			func(a *Argument, checks Fact) {
				parts := a.Conjuncts(
					checks,
					"z is a labeling of V below A",
					"every vertex of V passes the test")
				labeling := a.Conjuncts(
					parts[0],
					"z stays below A on V",
					"z vanishes off V")
				off := a.Have(
					"the lowest field vanishes off V",
					"∀u:num. u ∉ V ⇒ rem(z(u), L) = 0",
					Derive(func(a *Argument) {
						u := a.FixAs[Nat]("u")
						outside := a.Assume()
						a.Show(
							"z(u) is 0, and so is its remainder",
							By(Normalized, outside, labeling[1].At(u), nat_div_mod.ZeroMod.At(L)))
					}))
				a.Show(
					"the tree checks, the bound and R at the plain ports",
					By(parts[1], labeling[0], labeling[1], below, off))
			})
		a.Backward(
			"the split conditions are the checks",
			func(a *Argument, split Fact) {
				a.Show(
					"read them back",
					By(split))
			})
	}),
})}

// PanelChecksSplit — the panel checks are passed exactly when the lowest
// fields pass the tree checks, the labeling vanishes off V and stays below the
// alphabet bound on V, and the run, chain, sum and root tests hold at every
// vertex with the ports read as plain functions: these tests read the ports
// only at the four ports, so the split of PortChecksSplit applies.
var PanelChecksSplit = panelChecksSplitThm{family.Add(registry.ProofEntry{
	Name: "PanelChecksSplit",
	Key:  "prop_efd7b9ba3c919c66",
	Build: family.Theorem(Statement{
		Binders: "∀M n B L W Γ:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀A:num. " +
			"∀z:(num → num).",
		Hypotheses: []string{
			"0 < L",
		},
		Conclusion: "port_checks(V, σ, q, A, «check», z) ⇔ " +
			"port_checks(V, σ, q, L, port_tree_test(B), λu:num. rem(z(u), L)) ∧ " +
			"(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ " +
			"(∀u:num. " +
			"    u ∈ V ⇒ " +
			"    z(u) < A ∧ " +
			"    «rest»(q(u), " +
			"        z(u), " +
			"        λi:num. snd(σ((u, i))), " +
			"        λi:num. q(fst(σ((u, i)))), " +
			"        λi:num. z(fst(σ((u, i))))))",
	}, func(
		a *Argument,
		M, n, B, L, W, Γ *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		q *Arrow[Nat, Nat],
		A *Expr[Nat],
		z *Arrow[Nat, Nat],
		positive Fact,
	) {
		local := a.Have(
			"the run, chain, sum and root tests read the ports only at the four ports",
			Statement{
				Binders: "∀a x:num. ∀P Q Z P' Q' Z':(num → num).",
				Hypotheses: []string{
					"∀i:num. i < 4 ⇒ P'(i) = P(i) ∧ Q'(i) = Q(i) ∧ Z'(i) = Z(i)",
					"«rest»(a, x, P, Q, Z)",
				},
				Conclusion: "«rest»(a, x, P', Q', Z')",
			},
			Derive(func(a *Argument) {
				a.FixAs[Nat]("a")
				a.FixAs[Nat]("x")
				a.FixAs[Fun[Nat, Nat]]("P")
				a.FixAs[Fun[Nat, Nat]]("Q")
				a.FixAs[Fun[Nat, Nat]]("Z")
				a.FixAs[Fun[Nat, Nat]]("P'")
				a.FixAs[Fun[Nat, Nat]]("Q'")
				a.FixAs[Fun[Nat, Nat]]("Z'")
				given := a.Conjuncts(
					a.Assume(),
					"the ports agree at the four ports",
					"the run and chain tests at the old ports",
					"the total at the old ports",
					"the root test")
				agree := given[0]
				runs := a.Have(
					"the run and chain tests hold at the new ports",
					"∀j:num. j < 4 ⇒ «run»(a, x, Z'(j), j, P'(j)) ∧ «chain»(a, x, j)",
					Derive(func(a *Argument) {
						j := a.FixAs[Nat]("j")
						below := a.Assume()
						same := a.Conjuncts(
							GroupPremises(below, agree.At(j)),
							"the reverse ports agree at j",
							"the names agree at j",
							"the labels agree at j")
						a.Do(same[0].Rw(), same[2].Rw())
						a.Show(
							"the tests at the old port j",
							By(below, given[1].At(j)))
					}))
				terms := a.Have(
					"each port contributes the same mark and the same child total",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < 4",
						},
						Conclusion: "«mark»(a, x, P', Q', j) = «mark»(a, x, P, Q, j) ∧ " +
							"«child»(a, x, P', Q', Z', j) = «child»(a, x, P, Q, Z, j)",
					},
					Derive(func(a *Argument) {
						j := a.FixAs[Nat]("j")
						below := a.Assume()
						same := a.Conjuncts(
							GroupPremises(below, agree.At(j)),
							"the reverse ports agree at j",
							"the names agree at j",
							"the labels agree at j")
						a.Do(same[0].Rw(), same[1].Rw(), same[2].Rw(), Basic())
					}))
				sums := a.Conjuncts(
					a.Have(
						"so do the sums of the marks and of the child totals",
						"nat_sum({j:num | j < 4}, «mark»(a, x, P', Q')) = nat_sum({j:num | j < 4}, «mark»(a, x, P, Q)) ∧ "+
							"nat_sum({i:num | i < 4}, «child»(a, x, P', Q', Z')) = "+
							"nat_sum({i:num | i < 4}, «child»(a, x, P, Q, Z))",
						By(terms, nat_sum.Congruence)),
					"the weights agree",
					"the sums of the child totals agree")
				a.Do(sums[0].Rw(), sums[1].Rw())
				a.Show(
					"the tests at the new ports",
					By(runs, given[2], given[3]))
			}))
		a.Show(
			"split the checks",
			By(positive, local, At(PortChecksSplit, V, σ, q, A, B, L, z, a.Term("«rest»"))))
	}),
})}

// PanelRunLabels — a labeling passes the run tests at every port of every
// vertex exactly when its kinds, tags and heights, read at each dart, meet the
// run conditions with the dart codes and the boundary digits: at the dart
// (u, j) the dart behind the next port after its mate is the next port after
// the reverse port at the vertex behind port j, and the digit of j in the
// label of u is zero exactly when the dart is off the boundary.
var PanelRunLabels = panelRunLabelsThm{family.Add(registry.ProofEntry{
	Name: "PanelRunLabels",
	Key:  "prop_685da58c40ee26b0",
	Build: family.Theorem(Statement{
		Binders: "∀M n L W Γ:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p z:(num → num).",
		Hypotheses: []string{
			"injective_on({i:num | i < n}, b)",
			"port_names(V, M, p)",
		},
		Conclusion: "(∀u j:num. " +
			"    u ∈ V ∧ j < 4 ⇒ «run»(«label»(u), z(u), z(fst(σ((u, j)))), j, snd(σ((u, j))))) ⇔ " +
			"«run labels»(«terminal», «code», «kinds», «tags», «heights»)",
	}, func(
		a *Argument,
		M, n, L, W, Γ *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p, z *Arrow[Nat, Nat],
		distinct, named Fact,
	) {
		names := a.Conjuncts(
			GroupPremises(distinct, named, At(PanelNames, M, n, V, b, p)),
			"the labels are distinct names",
			"a port's digit is zero exactly off the boundary",
			"a terminal's digit is its index plus one")
		perPort := a.Have(
			"at each port of each vertex the run test is the run condition at its dart",
			Statement{
				Binders: "∀u j:num.",
				Hypotheses: []string{
					"u ∈ V",
					"j < 4",
				},
				Conclusion: "«run»(«label»(u), z(u), z(fst(σ((u, j)))), j, snd(σ((u, j)))) ⇔ " +
					"«meets»(«terminal», «code», «kinds», «tags», «heights», (u, j))",
			},
			Derive(func(a *Argument) {
				u, j := a.FixAs[Nat]("u"), a.FixAs[Nat]("j")
				port := a.Assume()
				a.Do(Simp(Fwd(port_map.PortRotDef)), Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
				a.Show(
					"the digit of the port is zero exactly off the boundary",
					By(port, names[1].At(u, j)))
			}))
		a.Do(Simp(Fwd(port_map.PortDartsDef), Fwd(set_product.InCrossProjections)))
		a.Iff()
		a.Forward(
			"the run tests give the run condition at every dart",
			func(a *Argument, runs Fact) {
				a.FixAs[portDart]("d")
				dart := a.Assume()
				u, j := a.TermAs[Nat]("fst(d)"), a.TermAs[Nat]("snd(d)")
				inside := a.Have(
					"the vertex of d lies in V and its port is below 4",
					"fst(d) ∈ V ∧ snd(d) < 4",
					By(dart))
				test := a.Simplified(GroupPremises(inside, runs.At(u, j)), Fwd(pairs.PairEta))
				same := a.Simplified(GroupPremises(inside, perPort.At(u, j)), Fwd(pairs.PairEta))
				a.Show(
					"the run test at the port of d",
					By(same, test))
			})
		a.Backward(
			"the run condition at every dart gives the run tests",
			func(a *Argument, conditions Fact) {
				u, j := a.FixAs[Nat]("u"), a.FixAs[Nat]("j")
				port := a.Assume()
				dart := a.TermAs[portDart]("(u, j)")
				met := a.Simplified(conditions.At(dart), Fwd(pairs.Fst), Fwd(pairs.Snd))
				same := a.Simplified(GroupPremises(port, perPort.At(u, j)), Fwd(pairs.Fst), Fwd(pairs.Snd))
				a.Show(
					"the run condition at the dart (u, j)",
					By(port, met, same))
			})
	}),
})}

// PanelEulerSum — two for each vertex, two for each of its darts of height 0
// and one for each of its open darts, summed over the vertices, make
// 4|V| + 2(n + 1) exactly when the Euler count of a disk holds, once the darts
// of height 0 are as many as the runs: each count is read dart by dart, and a
// dart whose mate carries its name and its port is open, as names are
// distinct; the inner pairs are the darts less the open ones.
var PanelEulerSum = panelEulerSumThm{family.Add(registry.ProofEntry{
	Name: "PanelEulerSum",
	Key:  "prop_e90d7df946ec0bed",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀H:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(V, q)",
			"card(port_runs(V, σ, n, b)) = card({d:prod(num, num) | d ∈ port_darts(V) ∧ H(d) = 0})",
		},
		Conclusion: "sum(V, λu:num. 2 + sum({j:num | j < 4}, λj:num. 2 * «low»(u, j) + «fixed»(u, j))) = " +
			"4 * card(V) + 2 * (n + 1) ⇔ " +
			"2 * (card(port_runs(V, σ, n, b)) + card(V)) = card(port_darts(V) ∖ port_open(V, σ)) + 2 * (n + 1)",
		Abbrev: Abbrev{
			{Name: "low", Text: "λu j:num. COND(H((u, j)) = 0, 1, 0)"},
			{Name: "fixed", Text: "λu j:num. COND(q(fst(σ((u, j)))) = q(u) ∧ snd(σ((u, j))) = j, 1, 0)"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		n *Expr[Nat],
		b *Arrow[Nat, portDart],
		q *Arrow[Nat, Nat],
		H *Arrow[portDart, Nat],
		portMap, distinct, runs Fact,
	) {
		mapOn := a.Conjuncts(
			a.Unfolded(portMap, port_map.PortMapOnDef),
			"V is finite",
			"σ fixes the pairs off the darts",
			"σ pairs the darts among themselves")
		finite := mapOn[0]
		ports := a.TermAs[Set[Nat]]("{j:num | j < 4}")
		portsFinite := num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4"))
		low := a.TermAs[Fun[Nat, Nat]]("λu:num. sum({j:num | j < 4}, λj:num. «low»(u, j))")
		fixed := a.TermAs[Fun[Nat, Nat]]("λu:num. sum({j:num | j < 4}, λj:num. «fixed»(u, j))")
		perVertex := a.Have(
			"at each vertex the marks add up port by port",
			"∀u:num. "+
				"    sum({j:num | j < 4}, λj:num. 2 * «low»(u, j) + «fixed»(u, j)) = "+
				"    2 * sum({j:num | j < 4}, λj:num. «low»(u, j)) + sum({j:num | j < 4}, λj:num. «fixed»(u, j))",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("u")
				a.Show(
					"split the sum and take the 2 out",
					ByArith(
						portsFinite,
						nat_sum.Add.At(
							a.TermAs[Fun[Nat, Nat]]("λj:num. 2 * «low»(u, j)"),
							a.TermAs[Fun[Nat, Nat]]("λj:num. «fixed»(u, j)"),
							ports),
						nat_sum.ScalarLeft.At(a.TermAs[Nat]("2"), a.TermAs[Fun[Nat, Nat]]("λj:num. «low»(u, j)"), ports)))
			}))
		regroup := a.Have(
			"so the weights are summed vertex by vertex",
			"sum(V, λu:num. 2 + sum({j:num | j < 4}, λj:num. 2 * «low»(u, j) + «fixed»(u, j))) = "+
				"sum(V, "+
				"    λu:num. "+
				"        2 + "+
				"        (2 * sum({j:num | j < 4}, λj:num. «low»(u, j)) + "+
				"            sum({j:num | j < 4}, λj:num. «fixed»(u, j))))",
			By(perVertex, nat_sum.Congruence))
		total := a.Have(
			"the sum is twice the vertices, twice the darts of "+
				"height 0 and the darts whose mate carries their name",
			"sum(V, λu:num. 2 + sum({j:num | j < 4}, λj:num. 2 * «low»(u, j) + «fixed»(u, j))) = "+
				"2 * card(V) + "+
				"2 * sum(V, λu:num. sum({j:num | j < 4}, λj:num. «low»(u, j))) + "+
				"sum(V, λu:num. sum({j:num | j < 4}, λj:num. «fixed»(u, j)))",
			ByArith(
				finite,
				regroup,
				nat_sum.Add.At(
					a.TermAs[Fun[Nat, Nat]]("λu:num. 2"),
					a.TermAs[Fun[Nat, Nat]]("λu:num. "+
						"    2 * sum({j:num | j < 4}, λj:num. «low»(u, j)) + sum({j:num | j < 4}, λj:num. «fixed»(u, j))"),
					V),
				nat_sum.Add.At(
					a.TermAs[Fun[Nat, Nat]]("λu:num. 2 * sum({j:num | j < 4}, λj:num. «low»(u, j))"), fixed, V),
				nat_sum.ScalarLeft.At(a.TermAs[Nat]("2"), low, V),
				nat_sum.SumConst.At(V, a.TermAs[Nat]("2"))))
		heights := a.Have(
			"the darts of height 0 counted vertex by vertex",
			"sum(V, λu:num. sum({j:num | j < 4}, λj:num. «low»(u, j))) = "+
				"card({d:prod(num, num) | d ∈ port_darts(V) ∧ H(d) = 0})",
			By(finite, At(port_map.PortDartTally, V, a.TermAs[Set[portDart]]("λd:prod(num, num). H(d) = 0"))))
		named := a.Simplified(
			GroupPremises(
				finite,
				At(
					port_map.PortDartTally,
					V,
					a.TermAs[Set[portDart]]("λd:prod(num, num). q(fst(σ(d))) = q(fst(d)) ∧ snd(σ(d)) = snd(d)"))),
			Fwd(pairs.Fst),
			Fwd(pairs.Snd))
		fixedOpen := a.Have(
			"a dart whose mate carries its name and its port is open",
			"{d:prod(num, num) | d ∈ port_darts(V) ∧ (q(fst(σ(d))) = q(fst(d)) ∧ snd(σ(d)) = snd(d))} = "+
				"port_open(V, σ)",
			Simp(Fwd(port_map.PortOpenDef), Fwd(set_basic.Extension)),
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				mate := a.TermAs[portDart]("σ(d)")
				same := a.Have(
					"for a dart, the mate carries its name and port exactly when it is the dart",
					"d ∈ port_darts(V) ⇒ (q(fst(σ(d))) = q(fst(d)) ∧ snd(σ(d)) = snd(d) ⇔ σ(d) = d)",
					Derive(func(a *Argument) {
						dart := a.Assume()
						inV := a.Have(
							"the dart and its mate sit at vertices of V",
							"fst(d) ∈ V ∧ fst(σ(d)) ∈ V",
							By(dart, mapOn[2].At(d), port_map.PortDartMember.At(V, d), port_map.PortDartMember.At(V, mate)))
						a.Show(
							"names are distinct, and a pair is its two projections",
							By(inV, distinct, functions.InjectiveOnDef.At(V, q), pairs.PairEta.At(d), pairs.PairEta.At(mate)))
					}))
				a.Show(
					"the two sets agree at d",
					BySets(same))
			}))
		fixedCount := a.Have(
			"so the darts whose mate carries their name are the open darts",
			"sum(V, λu:num. sum({j:num | j < 4}, λj:num. «fixed»(u, j))) = card(port_open(V, σ))",
			By(named, fixedOpen))
		inside := a.Have(
			"the open darts are darts",
			"port_open(V, σ) ⊆ port_darts(V)",
			Simp(Fwd(port_map.PortOpenDef)),
			BySets())
		count := a.Have(
			"there are four darts at each vertex",
			"finite(port_darts(V)) ∧ card(port_darts(V)) = 4 * card(V)",
			By(finite, At(port_map.PortDartCount, V)))
		darts := a.TermAs[Set[portDart]]("port_darts(V)")
		openDarts := a.TermAs[Set[portDart]]("port_open(V, σ)")
		a.Show(
			"the inner pairs are the darts less the open ones",
			ByArith(
				runs,
				total,
				heights,
				fixedCount,
				GroupPremises(count, inside, cardinality.CardDiff.At(darts, openDarts)),
				GroupPremises(count, inside, cardinality.CardSubset.At(openDarts, darts)),
				count))
	}),
})}

// PanelChecksRead — a labeling that passes the panel checks has lowest fields
// that pass the tree checks, vanishes off V, and has dart fields that meet the
// run conditions, totals that add the weights level by level, a root whose
// total is the Euler count, and terminals whose next dart names the next
// terminal: the checks split at the plain ports (PanelChecksSplit), and the
// run tests are the run conditions read dart by dart (PanelRunLabels).
var PanelChecksRead = panelChecksReadThm{family.Add(registry.ProofEntry{
	Name: "PanelChecksRead",
	Key:  "prop_a437cd2f8b7deeed",
	Build: family.Theorem(Statement{
		Binders: "∀M n B L W Γ A:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p z:(num → num).",
		Hypotheses: []string{
			"injective_on({i:num | i < n}, b)",
			"port_names(V, M, p)",
			"0 < L",
			"port_checks(V, σ, «label», A, «check», z)",
		},
		Conclusion: "port_checks(V, σ, «label», L, port_tree_test(B), λu:num. rem(z(u), L)) ∧ " +
			"(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ " +
			"«run labels»(«terminal», «code», «kinds», «tags», «heights») ∧ " +
			"(∀u:num. " +
			"    u ∈ V ⇒ " +
			"    «panel total»(z(u)) = " +
			"    «weight»(«label»(u), z(u), λi:num. snd(σ((u, i))), λi:num. «label»(fst(σ((u, i))))) + " +
			"    nat_sum({i:num | i < 4}, " +
			"        «child»(«label»(u), " +
			"            z(u), " +
			"            λi:num. snd(σ((u, i))), " +
			"            λi:num. «label»(fst(σ((u, i)))), " +
			"            λi:num. z(fst(σ((u, i))))))) ∧ " +
			"(∀u:num. " +
			"    u ∈ V ∧ «depth»(rem(z(u), L)) = 0 ⇒ " +
			"    «panel total»(z(u)) = 4 * rem(rem(z(u), L), B) + 2 * (n + 1)) ∧ " +
			"(∀u j:num. u ∈ V ∧ j < 4 ⇒ «chain»(«label»(u), z(u), j))",
	}, func(
		a *Argument,
		M, n, B, L, W, Γ, A *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p, z *Arrow[Nat, Nat],
		distinct, named, positive, checks Fact,
	) {
		label := a.TermAs[Fun[Nat, Nat]]("«label»")
		splitting := a.Have(
			"the checks split into the tree checks and the tests at the plain ports",
			"port_checks(V, σ, «label», A, «check», z) ⇔ "+
				"port_checks(V, σ, «label», L, port_tree_test(B), λu:num. rem(z(u), L)) ∧ "+
				"(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ "+
				"(∀u:num. "+
				"    u ∈ V ⇒ "+
				"    z(u) < A ∧ "+
				"    «rest»(«label»(u), "+
				"        z(u), "+
				"        λi:num. snd(σ((u, i))), "+
				"        λi:num. «label»(fst(σ((u, i)))), "+
				"        λi:num. z(fst(σ((u, i))))))",
			By(positive, At(PanelChecksSplit, M, n, B, L, W, Γ, V, σ, label, A, z)))
		a.Do(splitting.Rw())
		split := a.Conjuncts(
			checks,
			"the lowest fields pass the tree checks",
			"z vanishes off V",
			"z passes the tests at every vertex")
		at := func(a *Argument, u *Expr[Nat], inV Fact) []Fact {
			return a.Conjuncts(
				GroupPremises(inV, split[2].At(u)),
				"z(u) is below A",
				"the run and chain tests at u",
				"the sum test at u",
				"the root test at u")
		}
		runs := a.Have(
			"the run tests hold at every port",
			"∀u j:num. u ∈ V ∧ j < 4 ⇒ «run»(«label»(u), z(u), z(fst(σ((u, j)))), j, snd(σ((u, j))))",
			Derive(func(a *Argument) {
				u, j := a.FixAs[Nat]("u"), a.FixAs[Nat]("j")
				given := a.Conjuncts(
					a.Assume(),
					"u lies in V",
					"j is a port")
				a.Show(
					"the run test at j",
					By(given[1], at(a, u, given[0])[1].At(j)))
			}))
		chains := a.Have(
			"the chain tests hold at every port",
			"∀u j:num. u ∈ V ∧ j < 4 ⇒ «chain»(«label»(u), z(u), j)",
			Derive(func(a *Argument) {
				u, j := a.FixAs[Nat]("u"), a.FixAs[Nat]("j")
				given := a.Conjuncts(
					a.Assume(),
					"u lies in V",
					"j is a port")
				a.Show(
					"the chain test at j",
					By(given[1], at(a, u, given[0])[1].At(j)))
			}))
		sums := a.Have(
			"each total adds the weight to the totals one level down",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
				},
				Conclusion: "«panel total»(z(u)) = " +
					"«weight»(«label»(u), z(u), λi:num. snd(σ((u, i))), λi:num. «label»(fst(σ((u, i))))) + " +
					"nat_sum({i:num | i < 4}, " +
					"    «child»(«label»(u), " +
					"        z(u), " +
					"        λi:num. snd(σ((u, i))), " +
					"        λi:num. «label»(fst(σ((u, i)))), " +
					"        λi:num. z(fst(σ((u, i))))))",
			},
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inV := a.Assume()
				a.Show(
					"the sum test at u",
					By(inV, split[2].At(u)))
			}))
		root := a.Have(
			"the root test at every vertex",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
					"«depth»(rem(z(u), L)) = 0",
				},
				Conclusion: "«panel total»(z(u)) = 4 * rem(rem(z(u), L), B) + 2 * (n + 1)",
			},
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				given := a.Conjuncts(
					a.Assume(),
					"u lies in V",
					"u has depth 0")
				a.Show(
					"the root test at u",
					By(given[1], at(a, u, given[0])[3]))
			}))
		reading := a.Have(
			"the run tests are the run conditions read dart by dart",
			"(∀u j:num. u ∈ V ∧ j < 4 ⇒ «run»(«label»(u), z(u), z(fst(σ((u, j)))), j, snd(σ((u, j))))) ⇔ "+
				"«run labels»(«terminal», «code», «kinds», «tags», «heights»)",
			By(distinct, named, At(PanelRunLabels, M, n, L, W, Γ, V, σ, b, p, z)))
		labels := a.Have(
			"the dart fields meet the run conditions",
			"«run labels»(«terminal», «code», «kinds», «tags», «heights»)",
			Derive(func(a *Argument) {
				a.Do(reading.RwRev())
				a.Show(
					"the run tests",
					By(runs))
			}))
		a.Show(
			"the facts read off the checks",
			By(split[0], split[1], labels, sums, root, chains))
	}),
})}

// PanelChecksDisk — a patch whose panel checks some labeling passes is a
// disk. The lowest fields pass the tree checks, so they are the spanning-tree
// labels and the root reads the number of vertices; the dart fields meet the
// run conditions, so the darts of height 0 are as many as the runs; the
// totals add the weights level by level, so the root's total is the sum of
// the weights, which the root test makes the Euler count; and the chain test
// at each terminal sends its run to the next terminal. DiskEuler concludes.
var PanelChecksDisk = panelChecksDiskThm{family.Add(registry.ProofEntry{
	Name: "PanelChecksDisk",
	Key:  "prop_49b608aaf297545e",
	Build: family.Theorem(Statement{
		Binders: "∀M n B L W Γ A:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p z:(num → num).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
			"port_names(V, M, p)",
			"B = (M * (n + 1) ^ 4 + 2) ^ 4",
			"L = (M * (n + 1) ^ 4 + 2) ^ 20",
			"port_checks(V, σ, «label», A, «check», z)",
		},
		Conclusion: "port_disk(V, σ, n, b)",
	}, func(
		a *Argument,
		M, n, B, L, W, Γ, A *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p, z *Arrow[Nat, Nat],
		patchF, named, base, letters, checks Fact,
	) {
		patch := a.Conjuncts(
			a.Unfolded(patchF, port_map.PortPatchDef),
			"σ is a port map on V",
			"V is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		basics := a.Conjuncts(
			GroupPremises(patchF, named, At(PanelPatchFacts, M, n, V, σ, b, p)),
			"the terminals are darts",
			"the first terminal sits at a vertex of V",
			"M is positive",
			"n is positive")
		onDarts, first := basics[0], basics[1]
		label := a.TermAs[Fun[Nat, Nat]]("«label»")
		distinct := a.Conjuncts(
			a.Unfolded(
				a.Conjuncts(
					GroupPremises(patch[3], named, At(PanelNames, M, n, V, b, p)),
					"the labels are distinct names below M(n+1)⁴",
					"a port's digit is zero exactly off the boundary",
					"a terminal's digit is its index plus one")[0],
				PortNamesDef),
			"distinct vertices have distinct labels",
			"every label is below M(n+1)⁴")[0]
		nonempty := a.Have(
			"V is not empty",
			"V ≠ ∅",
			BySets(first))
		trees := a.Conjuncts(
			GroupPremises(patchF, named, base, letters, At(PanelTreeLabels, M, n, B, L, V, σ, b, p)),
			"the tree base is positive",
			"the tree alphabet is positive",
			"some tree labels read the number of vertices")
		y, treeLabels := a.UnpackAs[Fun[Nat, Nat]](trees[2], "y")
		sized := a.Conjuncts(
			treeLabels,
			"y passes the tree checks",
			"y reads the number of vertices")
		read := a.Conjuncts(
			GroupPremises(
				patch[3], named, trees[1], checks, At(PanelChecksRead, M, n, B, L, W, Γ, A, V, σ, b, p, z)),
			"the lowest fields pass the tree checks",
			"z vanishes off V",
			"the dart fields meet the run conditions",
			"each total adds the weight to the totals one level down",
			"the root test at every vertex",
			"the chain tests at every port")
		codes := a.Conjuncts(
			GroupPremises(patch[3], named, onDarts, At(PanelCodes, M, n, V, b, p)),
			"distinct darts have distinct codes",
			"every code is below 4M(n+1)⁴",
			"each terminal's digit is its index plus one")
		terminal := a.TermAs[Fun[portDart, Nat]]("«terminal»")
		code := a.TermAs[Fun[portDart, Nat]]("«code»")
		kinds := a.TermAs[Fun[portDart, Nat]]("«kinds»")
		tags := a.TermAs[Fun[portDart, Nat]]("«tags»")
		heights := a.TermAs[Fun[portDart, Nat]]("«heights»")
		runCount := a.Have(
			"the darts of height 0 are as many as the runs",
			"card(port_runs(V, σ, n, b)) = card({d:prod(num, num) | d ∈ port_darts(V) ∧ «heights»(d) = 0})",
			By(
				patch[0],
				codes[0],
				codes[2],
				read[2],
				At(RunLabelsCount, V, σ, n, b, terminal, code, kinds, tags, heights)))
		tree := a.TermAs[Fun[Nat, Nat]]("λu:num. rem(z(u), L)")
		same := a.Have(
			"the lowest fields are those tree labels",
			"(λu:num. rem(z(u), L)) = y",
			By(patch[0], trees[0], read[0], sized[0], At(TreeLabelsUnique, V, σ, label, L, B, tree, y)))
		treeReading := a.Have(
			"the tree checks read at the plain ports",
			"port_checks(V, σ, «label», L, port_tree_test(B), λu:num. rem(z(u), L)) ⇔ "+
				"(∀u:num. u ∉ V ⇒ rem(z(u), L) = 0) ∧ "+
				"(∀u:num. "+
				"    u ∈ V ⇒ "+
				"    rem(z(u), L) < L ∧ "+
				"    port_tree_test(B, "+
				"        «label»(u), "+
				"        rem(z(u), L), "+
				"        λi:num. snd(σ((u, i))), "+
				"        λi:num. «label»(fst(σ((u, i)))), "+
				"        λi:num. rem(z(fst(σ((u, i)))), L)))",
			By(At(PortTreeChecks, V, σ, label, L, B, tree)))
		plain := a.Conjuncts(
			a.Simplified(read[0], Fwd(treeReading)),
			"the lowest fields vanish off V",
			"the lowest fields are below L",
			"the lowest fields pass the tree test at every vertex")[2]
		weight := a.TermAs[Fun[Nat, Nat]](
			"λu:num. «weight»(«label»(u), z(u), λi:num. snd(σ((u, i))), λi:num. «label»(fst(σ((u, i)))))")
		totals, r, rooted := a.Unpack2As[Fun[Nat, Nat], Nat](
			GroupPremises(
				patch[0],
				distinct,
				patch[1],
				plain,
				nonempty,
				At(TreeSumsExist, V, σ, label, tree, weight, B)),
			"S",
			"r")
		tops := a.Conjuncts(
			rooted,
			"S adds the weights level by level",
			"r lies in V",
			"r has depth 0",
			"the total at r is the sum of the weights",
			"no total exceeds it")
		agree := a.Have(
			"the totals of z are those totals",
			"∀u:num. u ∈ V ⇒ «panel total»(z(u)) = S(u)",
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inV := a.Assume()
				a.Show(
					"both obey the recursion of the totals",
					By(
						patch[0],
						trees[0],
						read[3],
						tops[0],
						inV,
						At(
							TreeSumsUnique,
							V,
							σ,
							label,
							tree,
							weight,
							a.TermAs[Fun[Nat, Nat]]("λu:num. «panel total»(z(u))"),
							totals,
							B,
							u)))
			}))
		a.Do(same.RwRev())
		counted := a.Have(
			"so the root reads the number of vertices",
			"rem(rem(z(r), L), B) = card(V)",
			By(tops[1], sized[1].At(r)))
		weights := a.Have(
			"the sum of the weights is the Euler count",
			"sum(V, "+
				"    λu:num. "+
				"        «weight»(«label»(u), z(u), λi:num. snd(σ((u, i))), λi:num. «label»(fst(σ((u, i)))))) = "+
				"4 * card(V) + 2 * (n + 1)",
			By(tops[3], agree.At(r), GroupPremises(tops[1], tops[2], read[4].At(r)), counted))
		counting := a.Simplified(
			GroupPremises(patch[0], distinct, runCount, At(PanelEulerSum, V, σ, n, b, label, heights)),
			Fwd(pairs.Fst),
			Fwd(pairs.Snd))
		euler := a.Have(
			"so the runs and the vertices number the inner pairs and the terminals plus one",
			"2 * (card(port_runs(V, σ, n, b)) + card(V)) = card(port_darts(V) ∖ port_open(V, σ)) + 2 * (n + 1)",
			By(counting, weights))
		chain := a.Have(
			"the run after each terminal ends at the next terminal",
			"∀i:num. i < n ⇒ port_run(σ, port_boundary(n, b), port_rot(b(i)), b(rem(i + 1, n)))",
			Derive(func(a *Argument) {
				i := a.FixAs[Nat]("i")
				index := a.Assume()
				dart := a.Have(
					"the terminal is a dart",
					"fst(b(i)) ∈ V ∧ snd(b(i)) < 4",
					BySets(
						index,
						onDarts,
						port_map.PortBoundaryDef,
						port_map.PortDartsDef,
						set_product.InCrossProjections))
				digit := a.Have(
					"the terminal's digit is its index plus one, so it is not 0",
					"«digit»(«label»(fst(b(i))), snd(b(i))) = i + 1 ∧ «digit»(«label»(fst(b(i))), snd(b(i))) ≠ 0",
					ByArith(GroupPremises(index, codes[2].At(i))))
				next := a.Have(
					"the dart after the terminal has kind 1 and the next index as its tag",
					"«kinds»(port_rot(b(i))) = 1 ∧ «tags»(port_rot(b(i))) = rem(i + 1, n)",
					Derive(func(a *Argument) {
						a.Do(Simp(Fwd(port_map.PortRotDef), Fwd(pairs.Fst), Fwd(pairs.Snd)))
						a.Show(
							"the chain test at the terminal, whose digit is its index plus one",
							By(GroupPremises(dart, read[5].At(a.TermAs[Nat]("fst(b(i))"), a.TermAs[Nat]("snd(b(i))"))), digit))
					}))
				a.Show(
					"so the run ends at the next terminal",
					By(
						patch[0],
						onDarts,
						codes[2],
						read[2],
						index,
						next,
						At(RunLabelsChain, V, σ, n, b, terminal, code, kinds, tags, heights, i)))
			}))
		a.Show(
			"the Euler count and the chain make the patch a disk",
			By(patchF, euler, chain, disk_euler.DiskEuler.At(V, σ, n, b)))
	}),
})}

// PanelChecksUnique — at most one labeling passes the panel checks. Two
// passing labelings have the same tree labels (TreeLabelsUnique), the same
// dart fields (RunLabelsUnique), hence the same weights, and so the same
// totals (TreeSumsUnique); a number is the panel label of its fields
// (PanelLabelOfFields), so they agree on V, and both vanish off V.
var PanelChecksUnique = panelChecksUniqueThm{family.Add(registry.ProofEntry{
	Name: "PanelChecksUnique",
	Key:  "prop_feaea197cd3e07ad",
	Build: family.Theorem(Statement{
		Binders: "∀M n B L W Γ A:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p y z:(num → num).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
			"port_names(V, M, p)",
			"0 < B",
			"0 < L",
			"0 < W",
			"0 < Γ",
			"port_checks(V, σ, «label», A, «check», y)",
			"port_checks(V, σ, «label», A, «check», z)",
		},
		Conclusion: "y = z",
	}, func(
		a *Argument,
		M, n, B, L, W, Γ, A *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p, y, z *Arrow[Nat, Nat],
		patchF, named, base, letters, wide, tagged, checksY, checksZ Fact,
	) {
		patch := a.Conjuncts(
			a.Unfolded(patchF, port_map.PortPatchDef),
			"σ is a port map on V",
			"V is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		onDarts := a.Conjuncts(
			GroupPremises(patchF, named, At(PanelPatchFacts, M, n, V, σ, b, p)),
			"the terminals are darts",
			"the first terminal sits at a vertex of V",
			"M is positive",
			"n is positive")[0]
		label := a.TermAs[Fun[Nat, Nat]]("«label»")
		codes := a.Conjuncts(
			GroupPremises(patch[3], named, onDarts, At(PanelCodes, M, n, V, b, p)),
			"distinct darts have distinct codes",
			"every code is below 4M(n+1)⁴",
			"each terminal's digit is its index plus one")
		readY := a.Conjuncts(
			GroupPremises(
				patch[3], named, letters, checksY, At(PanelChecksRead, M, n, B, L, W, Γ, A, V, σ, b, p, y)),
			"the lowest fields of y pass the tree checks",
			"y vanishes off V",
			"the dart fields of y meet the run conditions",
			"each total of y adds the weight to the totals one level down",
			"the root test for y",
			"the chain tests for y")
		readZ := a.Conjuncts(
			GroupPremises(
				patch[3], named, letters, checksZ, At(PanelChecksRead, M, n, B, L, W, Γ, A, V, σ, b, p, z)),
			"the lowest fields of z pass the tree checks",
			"z vanishes off V",
			"the dart fields of z meet the run conditions",
			"each total of z adds the weight to the totals one level down",
			"the root test for z",
			"the chain tests for z")
		treeY := a.TermAs[Fun[Nat, Nat]]("λu:num. rem(y(u), L)")
		treeZ := a.TermAs[Fun[Nat, Nat]]("λu:num. rem(z(u), L)")
		trees := a.Have(
			"the lowest fields agree",
			"(λu:num. rem(y(u), L)) = (λu:num. rem(z(u), L))",
			By(patch[0], base, readY[0], readZ[0], At(TreeLabelsUnique, V, σ, label, L, B, treeY, treeZ)))
		lowest := a.Have(
			"so they agree at every vertex",
			"∀w:num. rem(y(w), L) = rem(z(w), L)",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("w")
				a.Show(
					"apply both to w",
					By(Normalized, trees))
			}))
		terminal := a.TermAs[Fun[portDart, Nat]]("«terminal»")
		code := a.TermAs[Fun[portDart, Nat]]("«code»")
		darts := a.Have(
			"the dart fields agree",
			Statement{
				Binders: "∀d:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_darts(V)",
				},
				Conclusion: "«kinds»(d) = «kind»(y(fst(d)), snd(d)) ∧ " +
					"«tags»(d) = «tag»(y(fst(d)), snd(d)) ∧ " +
					"«heights»(d) = «height»(y(fst(d)), snd(d))",
			},
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				dart := a.Assume()
				a.Show(
					"both meet the run conditions, which fix the dart fields",
					By(
						patch[0],
						codes[0],
						codes[2],
						readY[2],
						readZ[2],
						dart,
						At(
							RunLabelsUnique,
							V,
							σ,
							n,
							b,
							terminal,
							code,
							a.TermAs[Fun[portDart, Nat]]("λd:prod(num, num). «kind»(y(fst(d)), snd(d))"),
							a.TermAs[Fun[portDart, Nat]]("λd:prod(num, num). «tag»(y(fst(d)), snd(d))"),
							a.TermAs[Fun[portDart, Nat]]("λd:prod(num, num). «height»(y(fst(d)), snd(d))"),
							a.TermAs[Fun[portDart, Nat]]("«kinds»"),
							a.TermAs[Fun[portDart, Nat]]("«tags»"),
							a.TermAs[Fun[portDart, Nat]]("«heights»"),
							d)))
			}))
		fields := a.Have(
			"so the kinds, tags and heights agree at every port of every vertex",
			Statement{
				Binders: "∀u j:num.",
				Hypotheses: []string{
					"u ∈ V",
					"j < 4",
				},
				Conclusion: "«kind»(z(u), j) = «kind»(y(u), j) ∧ " +
					"«tag»(z(u), j) = «tag»(y(u), j) ∧ " +
					"«height»(z(u), j) = «height»(y(u), j)",
			},
			Derive(func(a *Argument) {
				a.FixAs[Nat]("u")
				a.FixAs[Nat]("j")
				port := a.Assume()
				dart := a.TermAs[portDart]("(u, j)")
				isDart := a.Have(
					"(u, j) is a dart",
					"(u, j) ∈ port_darts(V)",
					By(port, a.Simplified(port_map.PortDartMember.At(V, dart), Fwd(pairs.Fst), Fwd(pairs.Snd))))
				a.Show(
					"read at the dart (u, j)",
					By(a.Simplified(GroupPremises(isDart, darts.At(dart)), Fwd(pairs.Fst), Fwd(pairs.Snd))))
			}))
		weightZ := a.TermAs[Fun[Nat, Nat]](
			"λu:num. «weight»(«label»(u), z(u), λi:num. snd(σ((u, i))), λi:num. «label»(fst(σ((u, i)))))")
		sumsY := a.Have(
			"the totals of y add the weights of z over the tree of z",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
				},
				Conclusion: "«panel total»(y(u)) = " +
					"«weight»(«label»(u), z(u), λi:num. snd(σ((u, i))), λi:num. «label»(fst(σ((u, i))))) + " +
					"nat_sum({i:num | i < 4}, " +
					"    λi:num. " +
					"        COND(«down»(«label»(u), " +
					"                z(u), " +
					"                λk:num. snd(σ((u, k))), " +
					"                λk:num. «label»(fst(σ((u, k)))), " +
					"                λk:num. z(fst(σ((u, k)))), " +
					"                i), " +
					"            «panel total»(y(fst(σ((u, i))))), " +
					"            0))",
			},
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inV := a.Assume()
				marks := a.Have(
					"each port marks y as it marks z",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < 4",
						},
						Conclusion: "«mark»(«label»(u), " +
							"    y(u), " +
							"    λi:num. snd(σ((u, i))), " +
							"    λi:num. «label»(fst(σ((u, i)))), " +
							"    j) = " +
							"«mark»(«label»(u), z(u), λi:num. snd(σ((u, i))), λi:num. «label»(fst(σ((u, i)))), j)",
					},
					Derive(func(a *Argument) {
						j := a.FixAs[Nat]("j")
						below := a.Assume()
						same := a.Conjuncts(
							GroupPremises(GroupPremises(inV, below), fields.At(u, j)),
							"the kinds agree at j",
							"the tags agree at j",
							"the heights agree at j")
						a.Do(same[2].RwRev(), Basic())
					}))
				children := a.Have(
					"each port contributes the same child total, read over the tree of z",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
						},
						Conclusion: "«child»(«label»(u), " +
							"    y(u), " +
							"    λk:num. snd(σ((u, k))), " +
							"    λk:num. «label»(fst(σ((u, k)))), " +
							"    λk:num. y(fst(σ((u, k)))), " +
							"    i) = " +
							"COND(«down»(«label»(u), " +
							"        z(u), " +
							"        λk:num. snd(σ((u, k))), " +
							"        λk:num. «label»(fst(σ((u, k)))), " +
							"        λk:num. z(fst(σ((u, k)))), " +
							"        i), " +
							"    «panel total»(y(fst(σ((u, i))))), " +
							"    0)",
					},
					Derive(func(a *Argument) {
						a.FixAs[Nat]("i")
						a.Assume()
						a.Do(lowest.At(u).Rw(), lowest.At(a.TermAs[Nat]("fst(σ((u, i)))")).Rw(), Basic())
					}))
				weights := a.Have(
					"so the weights agree",
					"nat_sum({j:num | j < 4}, "+
						"    «mark»(«label»(u), y(u), λi:num. snd(σ((u, i))), λi:num. «label»(fst(σ((u, i)))))) = "+
						"nat_sum({j:num | j < 4}, "+
						"    «mark»(«label»(u), z(u), λi:num. snd(σ((u, i))), λi:num. «label»(fst(σ((u, i))))))",
					By(marks, nat_sum.Congruence))
				below := a.Have(
					"and so do the sums of the child totals",
					"nat_sum({i:num | i < 4}, "+
						"    «child»(«label»(u), "+
						"        y(u), "+
						"        λk:num. snd(σ((u, k))), "+
						"        λk:num. «label»(fst(σ((u, k)))), "+
						"        λk:num. y(fst(σ((u, k)))))) = "+
						"nat_sum({i:num | i < 4}, "+
						"    λi:num. "+
						"        COND(«down»(«label»(u), "+
						"                z(u), "+
						"                λk:num. snd(σ((u, k))), "+
						"                λk:num. «label»(fst(σ((u, k)))), "+
						"                λk:num. z(fst(σ((u, k)))), "+
						"                i), "+
						"            «panel total»(y(fst(σ((u, i))))), "+
						"            0))",
					By(children, nat_sum.Congruence))
				a.Show(
					"the sum test for y, read with the weights and the tree of z",
					By(a.Simplified(GroupPremises(inV, readY[3].At(u)), Fwd(weights), Fwd(below))))
			}))
		totals := a.Have(
			"so the totals agree",
			"∀u:num. u ∈ V ⇒ «panel total»(y(u)) = «panel total»(z(u))",
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inV := a.Assume()
				a.Show(
					"both obey the recursion of the totals over the tree of z",
					By(
						patch[0],
						base,
						sumsY,
						readZ[3],
						inV,
						At(
							TreeSumsUnique,
							V,
							σ,
							label,
							treeZ,
							weightZ,
							a.TermAs[Fun[Nat, Nat]]("λu:num. «panel total»(y(u))"),
							a.TermAs[Fun[Nat, Nat]]("λu:num. «panel total»(z(u))"),
							B,
							u)))
			}))
		vertex := a.Have(
			"a label is the panel label of its fields, so y and z agree on V",
			"∀u:num. u ∈ V ⇒ y(u) = z(u)",
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inV := a.Assume()
				small := a.Have(
					"the four ports are below 4",
					"0 < 4 ∧ 1 < 4 ∧ 2 < 4 ∧ 3 < 4",
					ByArith())
				back := a.Simplified(
					GroupPremises(letters, wide, tagged, At(PanelLabelOfFields, L, W, Γ, y.Apply(u))))
				zBack := a.Simplified(
					GroupPremises(letters, wide, tagged, At(PanelLabelOfFields, L, W, Γ, z.Apply(u))))
				a.Do(lowest.At(u).RwRev(), GroupPremises(inV, totals.At(u)).RwRev())
				for _, port := range []string{"0", "1", "2", "3"} {
					same := a.Conjuncts(
						GroupPremises(inV, small, fields.At(u, a.TermAs[Nat](port))),
						"the kinds agree at the port",
						"the tags agree at the port",
						"the heights agree at the port")
					a.Do(same[0].Rw(), same[1].Rw(), same[2].Rw())
				}
				a.Show(
					"both are read back from the same fields",
					By(back, zBack))
			}))
		a.Do(Funext())
		u := a.FixAs[Nat]("u")
		a.Cases(a.TermAs[Bool]("u ∈ V"))
		a.When(
			"on V they agree",
			func(a *Argument, inV Fact) {
				a.Show(
					"read at u",
					By(inV, vertex.At(u)))
			})
		a.Otherwise(
			"off V both vanish",
			func(a *Argument, outside Fact) {
				a.Show(
					"both are 0",
					By(Normalized, outside, readY[1].At(u), readZ[1].At(u)))
			})
	}),
})}

// PanelChecksExist — a disk carries a labeling that passes the panel checks.
// The spanning-tree labels give the lowest fields (PanelTreeLabels), the run
// labels give the dart fields (RunLabelsExist), and the weighted subtree
// totals give the totals (TreeSumsExist); packed into one panel label below
// the alphabet bound, they pass every test: the run tests are the run
// conditions, the sum test is the recursion of the totals, the root test is
// the Euler count of the disk, and the chain test is its chain condition
// (DiskEuler).
var PanelChecksExist = panelChecksExistThm{family.Add(registry.ProofEntry{
	Name: "PanelChecksExist",
	Key:  "prop_3238be6aff415700",
	Build: family.Theorem(Statement{
		Binders: "∀M n B L W Γ A:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p:(num → num).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
			"port_names(V, M, p)",
			"B = (M * (n + 1) ^ 4 + 2) ^ 4",
			"L = (M * (n + 1) ^ 4 + 2) ^ 20",
			"4 * (M * (n + 1) ^ 4) ≤ Γ",
			"n ≤ Γ",
			"8 * (M * Γ) ≤ W",
			"4 * M + 2 * n + 2 < W",
			"L * W ^ 5 ≤ A",
			"port_disk(V, σ, n, b)",
		},
		Conclusion: "∃z:(num → num). port_checks(V, σ, «label», A, «check», z)",
	}, func(
		a *Argument,
		M, n, B, L, W, Γ, A *Expr[Nat],
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		b *Arrow[Nat, portDart],
		p *Arrow[Nat, Nat],
		patchF, named, base, letters, codeRoom, indexRoom, fieldRoom, totalRoom, alphabet, disk Fact,
	) {
		patch := a.Conjuncts(
			a.Unfolded(patchF, port_map.PortPatchDef),
			"σ is a port map on V",
			"V is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		finite := a.Conjuncts(
			a.Unfolded(patch[0], port_map.PortMapOnDef),
			"V is finite",
			"σ fixes the pairs off the darts",
			"σ pairs the darts among themselves")[0]
		basics := a.Conjuncts(
			GroupPremises(patchF, named, At(PanelPatchFacts, M, n, V, σ, b, p)),
			"the terminals are darts",
			"the first terminal sits at a vertex of V",
			"M is positive",
			"n is positive")
		onDarts, first := basics[0], basics[1]
		label := a.TermAs[Fun[Nat, Nat]]("«label»")
		names := a.Conjuncts(
			GroupPremises(patch[3], named, At(PanelNames, M, n, V, b, p)),
			"the labels are distinct names below M(n+1)⁴",
			"a port's digit is zero exactly off the boundary",
			"a terminal's digit is its index plus one")
		distinct := a.Conjuncts(
			a.Unfolded(names[0], PortNamesDef),
			"distinct vertices have distinct labels",
			"every label is below M(n+1)⁴")[0]
		nonempty := a.Have(
			"V is not empty",
			"V ≠ ∅",
			BySets(first))
		few := a.Have(
			"V has at most M vertices, its names being distinct and below M",
			"card(V) ≤ M",
			By(finite, named, At(PortNamesCard, V, M, p)))
		euler := a.Conjuncts(
			a.Have(
				"the disk has the Euler count and the chain of its terminals",
				"2 * (card(port_runs(V, σ, n, b)) + card(V)) = "+
					"card(port_darts(V) ∖ port_open(V, σ)) + 2 * (n + 1) ∧ "+
					"(∀i:num. i < n ⇒ port_run(σ, port_boundary(n, b), port_rot(b(i)), b(rem(i + 1, n))))",
				By(patchF, disk, disk_euler.DiskEuler.At(V, σ, n, b))),
			"the Euler count",
			"the run after each terminal ends at the next terminal")
		trees := a.Conjuncts(
			GroupPremises(patchF, named, base, letters, At(PanelTreeLabels, M, n, B, L, V, σ, b, p)),
			"the tree base is positive",
			"the tree alphabet is positive",
			"some tree labels read the number of vertices")
		y, treeLabels := a.UnpackAs[Fun[Nat, Nat]](trees[2], "y")
		sized := a.Conjuncts(
			treeLabels,
			"y passes the tree checks",
			"y reads the number of vertices")
		treeRead := a.Have(
			"the tree checks of y read at the plain ports",
			"port_checks(V, σ, «label», L, port_tree_test(B), y) ⇔ "+
				"(∀u:num. u ∉ V ⇒ y(u) = 0) ∧ "+
				"(∀u:num. "+
				"    u ∈ V ⇒ "+
				"    y(u) < L ∧ "+
				"    port_tree_test(B, "+
				"        «label»(u), "+
				"        y(u), "+
				"        λi:num. snd(σ((u, i))), "+
				"        λi:num. «label»(fst(σ((u, i)))), "+
				"        λi:num. y(fst(σ((u, i))))))",
			By(At(PortTreeChecks, V, σ, label, L, B, y)))
		plain := a.Conjuncts(
			a.Simplified(sized[0], Fwd(treeRead)),
			"y vanishes off V",
			"y is below L on V",
			"y passes the tree test at every vertex")
		codes := a.Conjuncts(
			GroupPremises(patch[3], named, onDarts, At(PanelCodes, M, n, V, b, p)),
			"distinct darts have distinct codes",
			"every code is below 4M(n+1)⁴",
			"each terminal's digit is its index plus one")
		codesLess := a.Have(
			"every code is below Γ",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ «code»(d) < Γ",
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				dart := a.Assume()
				a.Show(
					"the codes are below 4M(n+1)⁴",
					ByArith(codeRoom, GroupPremises(dart, codes[1].At(d))))
			}))
		terminal := a.TermAs[Fun[portDart, Nat]]("«terminal»")
		code := a.TermAs[Fun[portDart, Nat]]("«code»")
		K, G, H, labelled := a.Unpack3As[Fun[portDart, Nat], Fun[portDart, Nat], Fun[portDart, Nat]](
			GroupPremises(
				patch[0],
				codes[0],
				onDarts,
				codes[2],
				codesLess,
				indexRoom,
				At(RunLabelsExist, V, σ, n, b, terminal, code, Γ)),
			"K",
			"G",
			"H")
		kgh := a.Conjuncts(
			labelled,
			"K, G and H meet the run conditions",
			"the kinds are bits, the tags below Γ and the heights below four times the vertices")
		runCount := a.Have(
			"the darts of height 0 are as many as the runs",
			"card(port_runs(V, σ, n, b)) = card({d:prod(num, num) | d ∈ port_darts(V) ∧ H(d) = 0})",
			By(patch[0], codes[0], codes[2], kgh[0], At(RunLabelsCount, V, σ, n, b, terminal, code, K, G, H)))
		weight := a.TermAs[Fun[Nat, Nat]](
			"λu:num. " +
				"    2 + " +
				"    nat_sum({j:num | j < 4}, " +
				"        λj:num. " +
				"            2 * COND(H((u, j)) = 0, 1, 0) + " +
				"            COND(«label»(fst(σ((u, j)))) = «label»(u) ∧ snd(σ((u, j))) = j, 1, 0))")
		weights := a.Have(
			"the weights sum to the Euler count",
			"sum(V, "+
				"    λu:num. "+
				"        2 + "+
				"        nat_sum({j:num | j < 4}, "+
				"            λj:num. "+
				"                2 * COND(H((u, j)) = 0, 1, 0) + "+
				"                COND(«label»(fst(σ((u, j)))) = «label»(u) ∧ snd(σ((u, j))) = j, 1, 0))) = "+
				"4 * card(V) + 2 * (n + 1)",
			By(euler[0], GroupPremises(patch[0], distinct, runCount, At(PanelEulerSum, V, σ, n, b, label, H))))
		_, r, rooted := a.Unpack2As[Fun[Nat, Nat], Nat](
			GroupPremises(
				patch[0],
				distinct,
				patch[1],
				plain[2],
				nonempty,
				At(TreeSumsExist, V, σ, label, y, weight, B)),
			"S",
			"r")
		tops := a.Conjuncts(
			rooted,
			"S adds the weights level by level",
			"r lies in V",
			"r has depth 0",
			"the total at r is the sum of the weights",
			"no total exceeds it")
		portBounds := a.Have(
			"at each port of each vertex the fields are below their bases",
			"∀u:num. "+
				"    u ∈ V ⇒ "+
				"    ∀j:num. "+
				"        j < 4 ⇒ K((u, j)) < 2 ∧ G((u, j)) < Γ ∧ K((u, j)) + 2 * (G((u, j)) + Γ * H((u, j))) < W",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("u")
				inV := a.Assume()
				a.FixAs[Nat]("j")
				below := a.Assume()
				dart := a.TermAs[portDart]("(u, j)")
				isDart := a.Have(
					"(u, j) is a dart",
					"(u, j) ∈ port_darts(V)",
					BySets(inV, below, port_map.PortDartsDef, set_product.InCross))
				a.Show(
					"a height below 4M keeps the field below 8MΓ",
					ByArith(
						GroupPremises(isDart, kgh[1].At(dart)),
						few,
						fieldRoom,
						nat_order.LessEqMulMono.At(Γ, a.TermAs[Nat]("H((u, j)) + 1"), a.TermAs[Nat]("4 * M"))))
			}))
		totalBound := a.Have(
			"every total is below W",
			"∀u:num. u ∈ V ⇒ S(u) < W",
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inV := a.Assume()
				a.Show(
					"a total is at most the Euler count",
					ByArith(GroupPremises(inV, tops[4].At(u)), weights, few, totalRoom))
			}))
		_, packing := a.LetAs[Fun[Nat, Nat]](
			"x",
			"λu:num. "+
				"    y(u) + "+
				"    L * "+
				"    (K((u, 0)) + "+
				"        2 * (G((u, 0)) + Γ * H((u, 0))) + "+
				"        W * "+
				"        (K((u, 1)) + "+
				"            2 * (G((u, 1)) + Γ * H((u, 1))) + "+
				"            W * "+
				"            (K((u, 2)) + "+
				"                2 * (G((u, 2)) + Γ * H((u, 2))) + "+
				"                W * (K((u, 3)) + 2 * (G((u, 3)) + Γ * H((u, 3))) + W * S(u)))))")
		z, zDef := a.LetAs[Fun[Nat, Nat]]("z", "λu:num. COND(u ∈ V, x(u), 0)")
		packed := a.Have(
			"on V, z is the packed label",
			"∀u:num. u ∈ V ⇒ z(u) = x(u)",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("u")
				inV := a.Assume()
				a.Show(
					"read the definition of z",
					By(inV, zDef))
			}))
		fieldsBelow := a.Have(
			"so every dart field is below W",
			"∀u:num. u ∈ V ⇒ ∀j:num. j < 4 ⇒ K((u, j)) + 2 * (G((u, j)) + Γ * H((u, j))) < W",
			By(portBounds))
		atV := a.Have(
			"at a vertex the fields of z are y, the dart labels and S",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
				},
				Conclusion: "rem(z(u), L) = y(u) ∧ " +
					"«panel total»(z(u)) = S(u) ∧ " +
					"(∀j:num. " +
					"    j < 4 ⇒ " +
					"    «kind»(z(u), j) = K((u, j)) ∧ «tag»(z(u), j) = G((u, j)) ∧ «height»(z(u), j) = H((u, j)))",
			},
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inV := a.Assume()
				a.Do(GroupPremises(inV, packed.At(u)).Rw(), packing.Rw())
				a.Show(
					"a panel label is read back field by field",
					By(
						GroupPremises(
							GroupPremises(inV, plain[1].At(u)),
							GroupPremises(inV, portBounds.At(u)),
							At(
								PanelLabelFields,
								L,
								W,
								Γ,
								a.TermAs[Nat]("y(u)"),
								a.TermAs[Nat]("S(u)"),
								a.TermAs[Fun[Nat, Nat]]("λj:num. K((u, j))"),
								a.TermAs[Fun[Nat, Nat]]("λj:num. G((u, j))"),
								a.TermAs[Fun[Nat, Nat]]("λj:num. H((u, j))")))))
			}))
		bound := a.Have(
			"z stays below the alphabet bound on V",
			"∀u:num. u ∈ V ⇒ z(u) < A",
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inV := a.Assume()
				a.Do(GroupPremises(inV, packed.At(u)).Rw(), packing.Rw())
				a.Show(
					"the packed label is below L·W⁵",
					ByArith(
						GroupPremises(
							GroupPremises(inV, plain[1].At(u)),
							GroupPremises(inV, fieldsBelow.At(u)),
							GroupPremises(inV, totalBound.At(u)),
							At(
								PanelLabelBound,
								L,
								W,
								a.TermAs[Nat]("y(u)"),
								a.TermAs[Nat]("S(u)"),
								a.TermAs[Fun[Nat, Nat]]("λj:num. K((u, j)) + 2 * (G((u, j)) + Γ * H((u, j)))"))),
						alphabet))
			}))
		off := a.Have(
			"z vanishes off V",
			"∀u:num. u ∉ V ⇒ z(u) = 0",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("u")
				outside := a.Assume()
				a.Show(
					"read the definition of z",
					By(outside, zDef))
			}))
		treeSame := a.Have(
			"the lowest fields of z are the spanning-tree labels",
			"(λu:num. rem(z(u), L)) = y",
			Derive(func(a *Argument) {
				a.Do(Funext())
				u := a.FixAs[Nat]("u")
				a.Cases(a.TermAs[Bool]("u ∈ V"))
				a.When(
					"on V the lowest field is y",
					func(a *Argument, inV Fact) {
						a.Show(
							"read at u",
							By(inV, atV.At(u)))
					})
				a.Otherwise(
					"off V both vanish",
					func(a *Argument, outside Fact) {
						a.Show(
							"the remainder of 0 is 0",
							By(Normalized, outside, off.At(u), plain[0].At(u), nat_div_mod.ZeroMod.At(L)))
					})
			}))
		dartsAgree := a.Have(
			"the dart fields of z are the dart labels",
			Statement{
				Binders: "∀d:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_darts(V)",
				},
				Conclusion: "«kind»(z(fst(d)), snd(d)) = K(d) ∧ " +
					"«tag»(z(fst(d)), snd(d)) = G(d) ∧ " +
					"«height»(z(fst(d)), snd(d)) = H(d)",
			},
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				dart := a.Assume()
				inside := a.Conjuncts(
					a.Have(
						"the vertex of d lies in V and its port is below 4",
						"fst(d) ∈ V ∧ snd(d) < 4",
						By(dart, port_map.PortDartMember.At(V, d))),
					"the vertex of d lies in V",
					"the port of d is below 4")
				a.Show(
					"read at the vertex and the port of d",
					By(a.Simplified(
						GroupPremises(
							inside[1],
							a.Conjuncts(
								GroupPremises(inside[0], atV.At(a.TermAs[Nat]("fst(d)"))),
								"the lowest field at the vertex of d",
								"the total at the vertex of d",
								"the dart fields at the vertex of d")[2].At(a.TermAs[Nat]("snd(d)"))),
						Fwd(pairs.PairEta))))
			}))
		transferred := a.Have(
			"so the dart fields of z meet the run conditions",
			"«run labels»(«terminal», «code», «kinds», «tags», «heights»)",
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				dart := a.Assume()
				a.Show(
					"K, G and H meet them, and agree with the dart fields of z on the darts",
					By(
						patch[0],
						dartsAgree,
						kgh[0],
						dart,
						At(
							RunLabelsTransfer,
							V,
							σ,
							n,
							b,
							terminal,
							code,
							K,
							G,
							H,
							a.TermAs[Fun[portDart, Nat]]("«kinds»"),
							a.TermAs[Fun[portDart, Nat]]("«tags»"),
							a.TermAs[Fun[portDart, Nat]]("«heights»"),
							d)))
			}))
		reading := a.Have(
			"the run tests are the run conditions read dart by dart",
			"(∀u j:num. u ∈ V ∧ j < 4 ⇒ «run»(«label»(u), z(u), z(fst(σ((u, j)))), j, snd(σ((u, j))))) ⇔ "+
				"«run labels»(«terminal», «code», «kinds», «tags», «heights»)",
			By(patch[3], named, At(PanelRunLabels, M, n, L, W, Γ, V, σ, b, p, z)))
		runs := a.Have(
			"z passes the run tests at every port",
			"∀u j:num. u ∈ V ∧ j < 4 ⇒ «run»(«label»(u), z(u), z(fst(σ((u, j)))), j, snd(σ((u, j))))",
			Derive(func(a *Argument) {
				a.Do(reading.Rw())
				a.Show(
					"the run conditions",
					By(transferred))
			}))
		chains := a.Have(
			"z passes the chain tests at every port",
			"∀u j:num. u ∈ V ∧ j < 4 ⇒ «chain»(«label»(u), z(u), j)",
			Derive(func(a *Argument) {
				u, j := a.FixAs[Nat]("u"), a.FixAs[Nat]("j")
				port := a.Conjuncts(
					a.Assume(),
					"u lies in V",
					"j is a port")
				nonzero := a.Assume()
				onBoundary := a.Have(
					"the port is a terminal",
					"(u, j) ∈ port_boundary(n, b)",
					By(port[0], port[1], nonzero, names[1].At(u, j)))
				i, hit := a.ObtainAs[Nat](
					"the terminal has an index",
					"∃i:num. i < n ∧ b(i) = (u, j)",
					BySets(onBoundary, port_map.PortBoundaryDef, set_basic.InImage))
				at := a.Conjuncts(
					hit,
					"the index is below n",
					"the terminal sits at (u, j)")
				digit := a.Have(
					"its digit is its index plus one",
					"«digit»(«label»(u), j) = i + 1",
					By(GroupPremises(at[0], codes[2].At(i)), at[1], pairs.Fst.At(u, j), pairs.Snd.At(u, j)))
				next := a.Have(
					"the run after the terminal ends at the next terminal, "+
						"so the dart after it has kind 1 and the next index",
					"K(port_rot(b(i))) = 1 ∧ G(port_rot(b(i))) = rem(i + 1, n)",
					By(
						patch[0],
						onDarts,
						codes[2],
						kgh[0],
						at[0],
						GroupPremises(at[0], euler[1].At(i)),
						At(RunLabelsChain, V, σ, n, b, terminal, code, K, G, H, i)))
				rotated := a.Have(
					"the dart after the terminal is the next port of u",
					"port_rot(b(i)) = (u, rem(j + 1, 4))",
					By(Normalized, at[1], port_map.PortRotDef.At(b.Apply(i)), pairs.Fst.At(u, j), pairs.Snd.At(u, j)))
				nextPort := a.Have(
					"the next port is a port",
					"rem(j + 1, 4) < 4",
					By(nat_div_mod.Division.At(a.TermAs[Nat]("j + 1"), a.TermAs[Nat]("4"))))
				a.Show(
					"read the fields of z at the next port",
					By(
						digit,
						next,
						rotated,
						GroupPremises(
							nextPort,
							a.Conjuncts(
								GroupPremises(port[0], atV.At(u)),
								"the lowest field at u",
								"the total at u",
								"the dart fields at u")[2].At(a.TermAs[Nat]("rem(j + 1, 4)")))))
			}))
		sums := a.Have(
			"each total of z adds the weight to the totals one level down",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
				},
				Conclusion: "«panel total»(z(u)) = " +
					"«weight»(«label»(u), z(u), λi:num. snd(σ((u, i))), λi:num. «label»(fst(σ((u, i))))) + " +
					"nat_sum({i:num | i < 4}, " +
					"    «child»(«label»(u), " +
					"        z(u), " +
					"        λi:num. snd(σ((u, i))), " +
					"        λi:num. «label»(fst(σ((u, i)))), " +
					"        λi:num. z(fst(σ((u, i))))))",
			},
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inV := a.Assume()
				atU := a.Conjuncts(
					GroupPremises(inV, atV.At(u)),
					"the lowest field at u",
					"the total at u",
					"the dart fields at u")
				marks := a.Have(
					"each port marks z as the heights and names say",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < 4",
						},
						Conclusion: "«mark»(«label»(u), " +
							"    z(u), " +
							"    λi:num. snd(σ((u, i))), " +
							"    λi:num. «label»(fst(σ((u, i)))), " +
							"    j) = " +
							"2 * COND(H((u, j)) = 0, 1, 0) + " +
							"COND(«label»(fst(σ((u, j)))) = «label»(u) ∧ snd(σ((u, j))) = j, 1, 0)",
					},
					Derive(func(a *Argument) {
						j := a.FixAs[Nat]("j")
						below := a.Assume()
						same := a.Conjuncts(
							GroupPremises(below, atU[2].At(j)),
							"the kind at j",
							"the tag at j",
							"the height at j")
						a.Do(same[2].Rw(), Basic())
					}))
				children := a.Have(
					"each port contributes the child total of S",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
						},
						Conclusion: "«child»(«label»(u), " +
							"    z(u), " +
							"    λk:num. snd(σ((u, k))), " +
							"    λk:num. «label»(fst(σ((u, k)))), " +
							"    λk:num. z(fst(σ((u, k)))), " +
							"    i) = " +
							"COND(«label»(fst(σ((u, i)))) ≠ «label»(u) ∧ " +
							"    «depth»(y(fst(σ((u, i))))) = «depth»(y(u)) + 1 ∧ " +
							"    «port»(y(fst(σ((u, i))))) = snd(σ((u, i))), " +
							"    S(fst(σ((u, i)))), " +
							"    0)",
					},
					Derive(func(a *Argument) {
						i := a.FixAs[Nat]("i")
						below := a.Assume()
						far := a.TermAs[Nat]("fst(σ((u, i)))")
						farIn := a.Have(
							"the vertex behind port i lies in V",
							"fst(σ((u, i))) ∈ V",
							By(inV, below, patch[0], port_map.PortMapDart.At(V, σ, u, i)))
						atFar := a.Conjuncts(
							GroupPremises(farIn, atV.At(far)),
							"the lowest field behind port i",
							"the total behind port i",
							"the dart fields behind port i")
						a.Do(atU[0].Rw(), atFar[0].Rw(), atFar[1].Rw(), Basic())
					}))
				weightSum := a.Have(
					"so the weight of z is the weight of the labels",
					"nat_sum({j:num | j < 4}, "+
						"    «mark»(«label»(u), z(u), λi:num. snd(σ((u, i))), λi:num. «label»(fst(σ((u, i)))))) = "+
						"nat_sum({j:num | j < 4}, "+
						"    λj:num. "+
						"        2 * COND(H((u, j)) = 0, 1, 0) + "+
						"        COND(«label»(fst(σ((u, j)))) = «label»(u) ∧ snd(σ((u, j))) = j, 1, 0))",
					By(marks, nat_sum.Congruence))
				childSum := a.Have(
					"and the child totals of z are those of S",
					"nat_sum({i:num | i < 4}, "+
						"    «child»(«label»(u), "+
						"        z(u), "+
						"        λi:num. snd(σ((u, i))), "+
						"        λi:num. «label»(fst(σ((u, i)))), "+
						"        λi:num. z(fst(σ((u, i)))))) = "+
						"nat_sum({i:num | i < 4}, "+
						"    λi:num. "+
						"        COND(«label»(fst(σ((u, i)))) ≠ «label»(u) ∧ "+
						"            «depth»(y(fst(σ((u, i))))) = «depth»(y(u)) + 1 ∧ "+
						"            «port»(y(fst(σ((u, i))))) = snd(σ((u, i))), "+
						"            S(fst(σ((u, i)))), "+
						"            0))",
					By(children, nat_sum.Congruence))
				a.Do(atU[1].Rw(), weightSum.Rw(), childSum.Rw())
				a.Show(
					"the recursion of S at u",
					By(GroupPremises(inV, tops[0].At(u))))
			}))
		counted := a.Have(
			"the root of y reads the number of vertices",
			"rem(y(r), B) = card(V)",
			By(GroupPremises(tops[1], sized[1].At(r))))
		roots := a.Have(
			"the root test holds at every vertex",
			"∀u:num. "+
				"    u ∈ V ⇒ "+
				"    «depth»(rem(z(u), L)) = 0 ⇒ "+
				"    «panel total»(z(u)) = 4 * rem(rem(z(u), L), B) + 2 * (n + 1)",
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inV := a.Assume()
				atU := a.Conjuncts(
					GroupPremises(inV, atV.At(u)),
					"the lowest field at u",
					"the total at u",
					"the dart fields at u")
				a.Do(atU[0].Rw(), atU[1].Rw())
				top := a.Assume()
				isRoot := a.Have(
					"a vertex of depth 0 is r",
					"u = r",
					By(
						GroupPremises(
							distinct,
							patch[1],
							plain[2],
							inV,
							tops[1],
							top,
							tops[2],
							At(TreeRootUnique, V, σ, label, y, B, u, r))))
				a.Show(
					"the total at r is the Euler count, and the root of y reads the number of vertices",
					By(isRoot, tops[3], weights, counted))
			}))
		tests := a.Have(
			"z passes the tests at every vertex",
			Statement{
				Binders: "∀u:num.",
				Hypotheses: []string{
					"u ∈ V",
				},
				Conclusion: "z(u) < A ∧ " +
					"«rest»(«label»(u), " +
					"    z(u), " +
					"    λi:num. snd(σ((u, i))), " +
					"    λi:num. «label»(fst(σ((u, i)))), " +
					"    λi:num. z(fst(σ((u, i)))))",
			},
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				inV := a.Assume()
				ports := a.Have(
					"the run and chain tests at the ports of u",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < 4",
						},
						Conclusion: "«run»(«label»(u), z(u), z(fst(σ((u, j)))), j, snd(σ((u, j)))) ∧ " +
							"«chain»(«label»(u), z(u), j)",
					},
					Derive(func(a *Argument) {
						j := a.FixAs[Nat]("j")
						below := a.Assume()
						a.Show(
							"the tests at j",
							By(inV, below, runs.At(u, j), chains.At(u, j)))
					}))
				a.Show(
					"the bound and the tests at u",
					By(
						GroupPremises(inV, bound.At(u)),
						ports,
						GroupPremises(inV, sums.At(u)),
						GroupPremises(inV, roots.At(u))))
			}))
		splitting := a.Have(
			"the checks split into the tree checks and the tests at the plain ports",
			"port_checks(V, σ, «label», A, «check», z) ⇔ "+
				"port_checks(V, σ, «label», L, port_tree_test(B), λu:num. rem(z(u), L)) ∧ "+
				"(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ "+
				"(∀u:num. "+
				"    u ∈ V ⇒ "+
				"    z(u) < A ∧ "+
				"    «rest»(«label»(u), "+
				"        z(u), "+
				"        λi:num. snd(σ((u, i))), "+
				"        λi:num. «label»(fst(σ((u, i)))), "+
				"        λi:num. z(fst(σ((u, i))))))",
			By(trees[1], At(PanelChecksSplit, M, n, B, L, W, Γ, V, σ, label, A, z)))
		a.Take(z)
		a.Do(splitting.Rw(), treeSame.Rw(), treeRead.Rw())
		a.Show(
			"the tree checks of y read at the plain ports, z vanishing off V, and the tests",
			By(plain[0], plain[1], plain[2], off, tests))
	}),
})}

// PanelCertificate — a patch with n terminals and distinct names below M is a
// disk exactly when one labeling, and only one, passes a radius-one check
// «check» over an alphabet of (M + n + 2)¹⁰⁰⁰ letters, each vertex named by its
// label: its name plus M times the digits of the terminals at its four ports.
// A passing label packs a tree label below L, then four dart fields below W,
// one for each port, each a kind bit, a tag below Γ and a height, then a total.
// The run test makes the dart fields follow the corner runs, so the darts of
// height 0 count the runs; the chain test makes the dart after each terminal
// name the next terminal; the sum test makes each total add the vertex's Euler
// weight to the totals one level down the spanning tree, so the totals sum the
// Euler weights; and the root test makes the root's total the Euler count
// 4|V| + 2(n + 1). The Euler count and the chain are a disk (DiskEuler): a
// passing labeling makes the patch a disk (PanelChecksDisk), a disk carries
// one (PanelChecksExist), and two passing labelings are equal
// (PanelChecksUnique).
var PanelCertificate = panelCertificateThm{family.Add(registry.ProofEntry{
	Name: "PanelCertificate",
	Key:  "prop_a8d362094565ad24",
	Reading: "For a connected patch with n > 0 marked terminals and at " +
		"most M vertices, disk validity is equivalent to a unique radius-one " +
		"certificate over an alphabet of size at most (M+b+2)^1000.",
	Build: family.Theorem(Statement{
		Binders: "∀M n:num.",
		Conclusion: "∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀b:(num → prod(num, num)). " +
			"∀p:(num → num). " +
			"    port_patch(V, σ, n, b) ∧ port_names(V, M, p) ⇒ " +
			"    (port_disk(V, σ, n, b) ⇔ " +
			"        ∃!z:(num → num). " +
			"            port_checks(V, " +
			"                σ, " +
			"                λv:num. " +
			"                    p(v) + " +
			"                    M * " +
			"                    nat_sum({j:num | j < 4}, " +
			"                        λj:num. " +
			"                            (n + 1) ^ j * " +
			"                            nat_sum({i:num | i < n ∧ b(i) = (v, j)}, λi:num. i + 1)), " +
			"                (M + n + 2) ^ 1000, " +
			"                t, " +
			"                z))",
	}, func(a *Argument, M, n *Expr[Nat]) {
		B, base := a.LetAs[Nat]("B", "(M * (n + 1) ^ 4 + 2) ^ 4")
		L, letters := a.LetAs[Nat]("L", "(M * (n + 1) ^ 4 + 2) ^ 20")
		W, wide := a.LetAs[Nat]("W", "(M + n + 2) ^ 10")
		Γ, tagged := a.LetAs[Nat]("Γ", "(M + n + 2) ^ 6")
		a.Take(a.Term("«check»"))
		V := a.FixAs[Set[Nat]]("V")
		σ := a.FixAs[Fun[portDart, portDart]]("σ")
		b := a.FixAs[Fun[Nat, portDart]]("b")
		p := a.FixAs[Fun[Nat, Nat]]("p")
		given := a.Conjuncts(
			a.Assume(),
			"V, σ, n and b form a patch",
			"p names V below M")
		facts := a.Conjuncts(
			GroupPremises(given[0], given[1], At(PanelPatchFacts, M, n, V, σ, b, p)),
			"the terminals are darts",
			"the first terminal sits at a vertex",
			"M is positive",
			"n is positive")
		room := a.Conjuncts(
			a.Have(
				"the alphabet bounds, written in the bases Γ, W and L the panel checks are stated in",
				"4 * (M * (n + 1) ^ 4) ≤ Γ ∧ "+
					"n ≤ Γ ∧ "+
					"8 * (M * Γ) ≤ W ∧ "+
					"4 * M + 2 * n + 2 < W ∧ "+
					"L * W ^ 5 ≤ (M + n + 2) ^ 1000",
				tagged.Rw(),
				wide.Rw(),
				letters.Rw(),
				By(facts[2], facts[3], At(PanelAlphabet, M, n))),
			"the dart codes fit below Γ",
			"the terminal indices fit below Γ",
			"a dart field fits below W",
			"a total fits below W",
			"a panel label fits below the alphabet")
		positive := a.Have(
			"the four bases are positive",
			"0 < B ∧ 0 < L ∧ 0 < W ∧ 0 < Γ",
			By(
				base,
				letters,
				wide,
				tagged,
				a.Have(
					"their bases are not 0",
					"M * (n + 1) ^ 4 + 2 ≠ 0 ∧ M + n + 2 ≠ 0",
					ByArith()),
				nat_order.PowPositive.At(a.TermAs[Nat]("M * (n + 1) ^ 4 + 2"), a.TermAs[Nat]("4")),
				nat_order.PowPositive.At(a.TermAs[Nat]("M * (n + 1) ^ 4 + 2"), a.TermAs[Nat]("20")),
				nat_order.PowPositive.At(a.TermAs[Nat]("M + n + 2"), a.TermAs[Nat]("10")),
				nat_order.PowPositive.At(a.TermAs[Nat]("M + n + 2"), a.TermAs[Nat]("6"))))
		bases := a.Conjuncts(
			positive,
			"B is positive",
			"L is positive",
			"W is positive",
			"Γ is positive")
		A := a.TermAs[Nat]("(M + n + 2) ^ 1000")
		a.Iff()
		a.Forward(
			"a disk carries exactly one passing labeling",
			func(a *Argument, disk Fact) {
				passing := a.Have(
					"a passing labeling exists",
					"∃z:(num → num). port_checks(V, σ, «label», (M + n + 2) ^ 1000, «check», z)",
					By(
						GroupPremises(
							given[0],
							given[1],
							base,
							letters,
							room[0],
							room[1],
							room[2],
							room[3],
							room[4],
							disk,
							At(PanelChecksExist, M, n, B, L, W, Γ, A, V, σ, b, p))))
				only := a.Have(
					"and two passing labelings are equal",
					Statement{
						Binders: "∀y z:(num → num).",
						Hypotheses: []string{
							"port_checks(V, σ, «label», (M + n + 2) ^ 1000, «check», y)",
							"port_checks(V, σ, «label», (M + n + 2) ^ 1000, «check», z)",
						},
						Conclusion: "y = z",
					},
					Derive(func(a *Argument) {
						y, z := a.FixAs[Fun[Nat, Nat]]("y"), a.FixAs[Fun[Nat, Nat]]("z")
						both := a.Conjuncts(
							a.Assume(),
							"y passes",
							"z passes")
						a.Show(
							"two passing labelings are equal",
							By(GroupPremises(
								given[0],
								given[1],
								bases[0],
								bases[1],
								bases[2],
								bases[3],
								both[0],
								both[1],
								At(PanelChecksUnique, M, n, B, L, W, Γ, A, V, σ, b, p, y, z))))
					}))
				a.Show(
					"exactly one",
					By(passing, only))
			})
		a.Backward(
			"a patch with a passing labeling is a disk",
			func(a *Argument, unique Fact) {
				z, sole := a.UnpackAs[Fun[Nat, Nat]](unique, "z")
				passes := a.Have(
					"z passes the checks",
					"port_checks(V, σ, «label», (M + n + 2) ^ 1000, «check», z)",
					By(sole.At(z)))
				a.Show(
					"the patch is a disk",
					By(GroupPremises(
						given[0],
						given[1],
						base,
						letters,
						passes,
						At(PanelChecksDisk, M, n, B, L, W, Γ, A, V, σ, b, p, z))))
			})
	}),
})}
