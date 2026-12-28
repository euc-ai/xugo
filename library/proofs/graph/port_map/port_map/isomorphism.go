package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PortFlowPullback — a flow of U read through a map π of W into U is a flow of W cut at C, once π
// carries each dart of W off C to a dart of U off D, with its σ-mate to the τ-mate: the values
// across a pair of σ are those across the pair of τ below it, and the four ports of a vertex v of
// W read the four ports of π(v).
var PortFlowPullback = portFlowPullbackThm{family.Add(registry.ProofEntry{
	Name: "PortFlowPullback",
	Key:  "prop_8aac61871a0e167c",
	Build: family.Theorem(Statement{
		Binders: "∀U W:set(num). " +
			"∀τ σ:(prod(num, num) → prod(num, num)). " +
			"∀π:(num → num). " +
			"∀C D:set(prod(num, num)). " +
			"∀h:(prod(num, num) → real).",
		Hypotheses: []string{
			"image(π, W) ⊆ U",
			"∀d:prod(num, num). " +
				"    d ∈ port_darts(W) ∧ d ∉ C ⇒ " +
				"    port_dart_map(π, d) ∉ D ∧ port_dart_map(π, σ(d)) = τ(port_dart_map(π, d))",
			"port_flow(U, τ, D, h)",
		},
		Conclusion: "port_flow(W, σ, C, λd:prod(num, num). h(port_dart_map(π, d)))",
	}, func(
		a *Argument,
		U, W *Expr[Set[Nat]],
		τ, σ *Arrow[dart, dart],
		π *Arrow[Nat, Nat],
		C, D *Expr[dartSet],
		h *Arrow[dart, Real],
		into, carried, flow Fact,
	) {
		laws := a.Conjuncts(
			a.Simplified(flow, Fwd(PortFlowDef)),
			"h is opposite across each pair of τ off D",
			"and sums to zero around each vertex of U")
		opposite, balanced := laws[0], laws[1]
		a.Show(
			"read through π, h keeps both laws of a flow",
			Simp(Fwd(PortFlowDef)),
			SplitConj(
				Case(
					"it is opposite across each pair of σ off C",
					Derive(func(b *Argument) {
						d := b.FixAs[dart]("d")
						given := b.Assume()
						below := b.TermAs[dart]("port_dart_map(π, d)")
						image := b.Have(
							"π carries d to a dart of U off D",
							"port_dart_map(π, d) ∈ port_darts(U) ∧ port_dart_map(π, d) ∉ D",
							BySets(
								into,
								carried.At(d),
								given,
								PortDartMember.At(W, d),
								PortDartMember.At(U, below),
								At(PortDartMapDef, π, d),
								pairs.Fst,
								pairs.Snd))
						b.Show(
							"σ is carried to τ there",
							By(Normalized, opposite.At(below), image, carried.At(d), given))
					})),
				Case(
					"and it sums to zero around each vertex of W",
					Derive(func(b *Argument) {
						v := b.FixAs[Nat]("v")
						inW := b.Assume()
						vertex := b.Have(
							"π carries v to a vertex of U",
							"π(v) ∈ U",
							BySets(into, inW))
						b.Show(
							"as h does around π(v), the darts (v, i) being carried to the darts (π(v), i)",
							Simp(Fwd(PortDartMapDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(balanced.At(π.Apply(v)), vertex))
					}))))
	}),
})}

// PortTotalPullback — two values on the darts of U read through a one-to-one map π of W onto U
// have over W the total they have over U: a vertex v of W reads at its ports what π(v) reads at
// its own, and the sum over W is the sum over its image.
var PortTotalPullback = portTotalPullbackThm{family.Add(registry.ProofEntry{
	Name: "PortTotalPullback",
	Key:  "prop_3892e81048cba0f6",
	Build: family.Theorem(Statement{
		Binders: "∀W U:set(num). ∀π:(num → num). ∀f g:(prod(num, num) → real).",
		Hypotheses: []string{
			"bijective_on(W, U, π)",
		},
		Conclusion: "port_total(W, " +
			"    λd:prod(num, num). f(port_dart_map(π, d)), " +
			"    λd:prod(num, num). g(port_dart_map(π, d))) = " +
			"port_total(U, f, g)",
	}, func(
		a *Argument,
		W, U *Expr[Set[Nat]],
		π *Arrow[Nat, Nat],
		f, g *Arrow[dart, Real],
		bijective Fact,
	) {
		sides := a.Conjuncts(
			a.Simplified(bijective, Fwd(functions.BijectiveOnDef)),
			"π is one-to-one on W",
			"and maps W onto U")
		a.Show(
			"the vertex v of W reads at its ports what π(v) reads, and the sum over W is the sum over U",
			Simp(Fwd(PortTotalDef), Fwd(PortDartMapDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(
				sides[0],
				sides[1],
				real_sum.Image.At(
					W,
					π,
					a.TermAs[Fun[Nat, Real]]("λu:num. port_area(4, λi:num. f((u, i)), λi:num. g((u, i)))")),
				functions.ComposeApply))
	}),
})}

// PortIsomorphismInverse — the inverse of an isomorphism of port maps is an isomorphism back: it
// maps U one-to-one onto V, and a dart e of U is the image of the dart d of V the inverse takes it
// to, so τ(e) is the image of μ(d), which the inverse takes back to μ(d).
var PortIsomorphismInverse = portIsomorphismInverseThm{family.Add(registry.ProofEntry{
	Name: "PortIsomorphismInverse",
	Key:  "prop_2587bff705b13db0",
	Build: family.Theorem(Statement{
		Binders: "∀V U:set(num). ∀μ τ:(prod(num, num) → prod(num, num)). ∀π:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, μ)",
			"port_isomorphism(V, μ, U, τ, π)",
		},
		Conclusion: "port_isomorphism(U, τ, V, μ, inverse_on(V, π))",
	}, func(
		a *Argument,
		V, U *Expr[Set[Nat]],
		μ, τ *Arrow[dart, dart],
		π *Arrow[Nat, Nat],
		mapped, iso Fact,
	) {
		parts := a.Conjuncts(
			a.Simplified(iso, Fwd(PortIsomorphismDef)),
			"π maps V one-to-one onto U",
			"and carries each dart of V with its μ-mate to a dart of U with its τ-mate")
		bijective, carried := parts[0], parts[1]
		back := a.Have(
			"the inverse of π maps U one-to-one onto V",
			"bijective_on(U, V, inverse_on(V, π))",
			By(bijective, functions.BijectiveOnInverse.At(V, U, π)))
		sides := a.Conjuncts(
			a.Simplified(bijective, Fwd(functions.BijectiveOnDef)),
			"π is one-to-one on V",
			"and maps V onto U")
		oneToOne, onto := sides[0], sides[1]
		darts := a.Have(
			"a dart of U comes back to a dart of V, which π carries to it",
			Statement{
				Binders: "∀e:prod(num, num).",
				Hypotheses: []string{
					"e ∈ port_darts(U)",
				},
				Conclusion: "port_dart_map(inverse_on(V, π), e) ∈ port_darts(V) ∧ " +
					"port_dart_map(π, port_dart_map(inverse_on(V, π), e)) = e",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[dart]("e")
				inU := b.Assume()
				u := b.TermAs[Nat]("fst(e)")
				b.Show(
					"its vertex lies in image(π, V), so the inverse of π takes it into V and π brings it back",
					By(
						onto,
						inU,
						PortDartMember.At(U, e),
						PortDartMember.At(V, b.TermAs[dart]("port_dart_map(inverse_on(V, π), e)")),
						PortDartMapDef,
						functions.InverseOnIn.At(V, π, u),
						functions.InverseOnRight.At(V, π, u),
						pairs.PairEta.At(e),
						pairs.Fst,
						pairs.Snd))
			}))
		mates := a.Have(
			"μ pairs the darts of V among themselves",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ μ(d) ∈ port_darts(V)",
			By(mapped, PortMapOnDef))
		left := a.Have(
			"the inverse of π brings a dart of V carried to U back to itself",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ port_dart_map(inverse_on(V, π), port_dart_map(π, d)) = d",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				inV := b.Assume()
				b.Show(
					"π is one-to-one on V",
					By(
						oneToOne,
						inV,
						PortDartMember.At(V, d),
						PortDartMapDef,
						functions.InverseOnLeft.At(V, π, b.TermAs[Nat]("fst(d)")),
						pairs.PairEta.At(d),
						pairs.Fst,
						pairs.Snd))
			}))
		a.Show(
			"the inverse of π is a bijection of U onto V carrying each τ-pair to a μ-pair",
			Simp(Fwd(PortIsomorphismDef)),
			SplitConj(
				Case(
					"it maps U one-to-one onto V",
					By(back)),
				Case(
					"and carries each dart of U with its τ-mate to a dart of V with its μ-mate",
					Derive(func(b *Argument) {
						e := b.FixAs[dart]("e")
						inU := b.Assume()
						d := b.TermAs[dart]("port_dart_map(inverse_on(V, π), e)")
						b.Show(
							"e is the image of a dart d of V, and τ(e) that of μ(d)",
							By(
								darts.At(e),
								inU,
								carried.At(d),
								mates.At(d),
								left.At(b.TermAs[dart]("μ(port_dart_map(inverse_on(V, π), e))"))))
					}))))
	}),
})}

// PortIsomorphismConnected — an isomorphism of port maps carries connectedness: an edge of μ inside
// V leaves x at a port that π carries to the same port of π(x), which τ pairs with a port of the
// image of the other end, so a walk of μ is carried to a walk of τ, and every vertex of U lies above
// one of V.
var PortIsomorphismConnected = portIsomorphismConnectedThm{family.Add(registry.ProofEntry{
	Name: "PortIsomorphismConnected",
	Key:  "prop_d1713f63735f931a",
	Build: family.Theorem(Statement{
		Binders: "∀V U:set(num). ∀μ τ:(prod(num, num) → prod(num, num)). ∀π:(num → num).",
		Hypotheses: []string{
			"port_isomorphism(V, μ, U, τ, π)",
			"graph_connected(V, port_simple(μ))",
		},
		Conclusion: "graph_connected(U, port_simple(τ))",
	}, func(
		a *Argument,
		V, U *Expr[Set[Nat]],
		μ, τ *Arrow[dart, dart],
		π *Arrow[Nat, Nat],
		iso, connected Fact,
	) {
		parts := a.Conjuncts(
			a.Simplified(iso, Fwd(PortIsomorphismDef)),
			"π maps V one-to-one onto U",
			"and carries each dart of V with its μ-mate to a dart of U with its τ-mate")
		bijective, carried := parts[0], parts[1]
		sides := a.Conjuncts(
			a.Simplified(bijective, Fwd(functions.BijectiveOnDef)),
			"π is one-to-one on V",
			"and maps V onto U")
		oneToOne, onto := sides[0], sides[1]
		simpleμ := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(μ)")
		simpleτ := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(τ)")
		edges := a.Have(
			"π carries an edge of μ inside V to an edge of τ",
			"∀x y:num. x ∈ V ∧ y ∈ V ∧ port_simple(μ, x, y) ⇒ port_simple(τ, π(x), π(y))",
			Derive(func(b *Argument) {
				x, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("y")
				edge := b.Assume()
				i, port := b.ObtainAs[Nat](
					"a port i of x leads to y ≠ x",
					"∃i:num. i < 4 ∧ fst(μ((x, i))) = y ∧ x ≠ y",
					By(edge, PortSimpleDef.At(μ, x, y), PortStepDef.At(μ, x, y)))
				xi := b.TermAs[dart]("(x, i)")
				across := b.Have(
					"τ pairs the port i of π(x) with a port of π(y)",
					"fst(τ((π(x), i))) = π(y)",
					By(carried.At(xi), port, edge, PortDartAt.At(V, x, i), PortDartMapDef, pairs.Fst, pairs.Snd))
				distinct := b.Have(
					"π(x) and π(y) differ, π being one-to-one on V",
					"π(x) ≠ π(y)",
					By(port, edge, oneToOne, functions.InjectiveOnDef.At(V, π)))
				b.Show(
					"so π(x) and π(y) are joined by τ",
					By(
						across,
						distinct,
						port,
						PortSimpleDef.At(τ, π.Apply(x), π.Apply(y)),
						PortStepDef.At(τ, π.Apply(x), π.Apply(y))))
			}))
		a.Show(
			"a walk of μ from x to z is carried to a walk of τ from π(x) to π(z)",
			Simp(Fwd(simple_graph.ConnectedDef)),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("u")
				b.FixAs[Nat]("v")
				ends := b.Assume()
				x, atU := b.ObtainAs[Nat](
					"u is the image of a vertex x of V",
					"∃x:num. x ∈ V ∧ π(x) = u",
					BySets(ends, onto))
				z, atV := b.ObtainAs[Nat](
					"and v that of a vertex z",
					"∃z:num. z ∈ V ∧ π(z) = v",
					BySets(ends, onto))
				walk := b.Have(
					"x and z are joined in V",
					"graph_reachable(V, port_simple(μ), x, z)",
					By(connected, atU, atV, simple_graph.ConnectedDef.At(V, simpleμ)))
				step := b.Have(
					"an edge of μ extends a walk of τ from π(x)",
					Statement{
						Binders: "∀p q:num.",
						Hypotheses: []string{
							"p ∈ V",
							"q ∈ V",
							"port_simple(μ, p, q)",
							"graph_reachable(U, port_simple(τ), π(x), π(p))",
						},
						Conclusion: "graph_reachable(U, port_simple(τ), π(x), π(q))",
					},
					Derive(func(c *Argument) {
						p, q := c.FixAs[Nat]("p"), c.FixAs[Nat]("q")
						given := c.Assume()
						images := c.Have(
							"π(p) and π(q) are vertices of U",
							"π(p) ∈ U ∧ π(q) ∈ U",
							BySets(given, onto))
						c.Show(
							"by the carried edge",
							By(
								edges.At(p, q),
								given,
								images,
								simple_graph.AdjacentReachable.At(U, simpleτ, π.Apply(p), π.Apply(q)),
								simple_graph.ReachableTransitive.At(U, simpleτ, π.Apply(x), π.Apply(p), π.Apply(q))))
					}))
				b.Show(
					"walk from x to z along μ",
					By(
						step,
						walk,
						atU,
						atV,
						simple_graph.ReachableReflexive.At(U, simpleτ, π.Apply(x)),
						simple_graph.ReachablePreserves.At(
							V,
							simpleμ,
							b.TermAs[Set[Nat]]("λw:num. graph_reachable(U, port_simple(τ), π(x), π(w))"),
							x,
							z)))
			}))
	}),
})}

// PortDiskIsomorphic — a port map isomorphic to a disk patch is a disk patch: π maps V one-to-one
// onto U, carries each dart of V with its mate to a dart of U with its mate, and carries the stubs
// of V to those of U. The inverse of π is an isomorphism back (PortIsomorphismInverse), so V is
// connected as U is (PortIsomorphismConnected), and its stubs are distinct open darts as their
// images are. Two flows of V cut at its stubs read through the inverse are flows of U cut at the
// stubs of U (PortFlowPullback), with the total they have over V (PortTotalPullback), which the
// disk U gives as the area of their values at the stubs.
var PortDiskIsomorphic = portDiskIsomorphicThm{family.Add(registry.ProofEntry{
	Name: "PortDiskIsomorphic",
	Key:  "prop_b4773fcc49c584aa",
	Build: family.Theorem(Statement{
		Binders: "∀U V:set(num). " +
			"∀τ μ:(prod(num, num) → prod(num, num)). " +
			"∀π:(num → num). " +
			"∀n:num. " +
			"∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_patch(U, τ, n, b)",
			"port_disk(U, τ, n, b)",
			"port_map_on(V, μ)",
			"port_isomorphism(V, μ, U, τ, π)",
			"∀i:num. i < n ⇒ fst(c(i)) ∈ V ∧ port_dart_map(π, c(i)) = b(i)",
		},
		Conclusion: "port_patch(V, μ, n, c) ∧ port_disk(V, μ, n, c)",
	}, func(
		a *Argument,
		U, V *Expr[Set[Nat]],
		τ, μ *Arrow[dart, dart],
		π *Arrow[Nat, Nat],
		n *Expr[Nat],
		b, c *Arrow[Nat, dart],
		patch, disk, mapped, iso, stubs Fact,
	) {
		base := a.Conjuncts(
			a.Simplified(patch, Fwd(PortPatchDef)),
			"τ is a port map on U",
			"U is connected",
			"there is a stub",
			"the stubs of U are distinct",
			"and open")
		connectedU, hasStub, distinctU, openU := base[1], base[2], base[3], base[4]
		ρ := a.TermAs[Fun[Nat, Nat]]("inverse_on(V, π)")
		back := a.Have(
			"the inverse of π is an isomorphism of τ on U onto μ on V",
			"port_isomorphism(U, τ, V, μ, inverse_on(V, π))",
			By(mapped, iso, At(PortIsomorphismInverse, V, U, μ, τ, π)))
		connected := a.Have(
			"V is connected, as U is",
			"graph_connected(V, port_simple(μ))",
			By(back, connectedU, At(PortIsomorphismConnected, U, V, τ, μ, ρ)))
		inverse := a.Conjuncts(
			a.Simplified(back, Fwd(PortIsomorphismDef)),
			"the inverse maps U one-to-one onto V",
			"and carries each dart of U with its τ-mate to a dart of V with its μ-mate")
		inverseOnto, inverseCarried := inverse[0], inverse[1]
		forth := a.Conjuncts(
			a.Simplified(iso, Fwd(PortIsomorphismDef)),
			"π maps V one-to-one onto U",
			"and carries each dart of V with its μ-mate to a dart of U with its τ-mate")
		sides := a.Conjuncts(
			a.Simplified(forth[0], Fwd(functions.BijectiveOnDef)),
			"π is one-to-one on V",
			"and maps V onto U")
		oneToOne, onto := sides[0], sides[1]
		diskU := a.Simplified(disk, Fwd(PortDiskDef))
		stubDarts := a.Have(
			"each stub of V is a dart of V, which the inverse of π takes the stub of U back to",
			"∀i:num. i < n ⇒ c(i) ∈ port_darts(V) ∧ port_dart_map(inverse_on(V, π), b(i)) = c(i)",
			Derive(func(p *Argument) {
				i := p.FixAs[Nat]("i")
				below := p.Assume()
				stubU := p.Have(
					"b(i) is an open dart of U",
					"b(i) ∈ port_darts(U) ∧ snd(b(i)) < 4 ∧ τ(b(i)) = b(i)",
					By(below, openU, At(PortBoundaryOpenStub, U, τ, n, i, b)))
				p.Show(
					"c(i) lies at a vertex of V and at the port of b(i), and π is one-to-one on V",
					By(
						stubs.At(i),
						below,
						stubU,
						oneToOne,
						PortDartMember.At(V, c.Apply(i)),
						PortDartMapDef,
						functions.InverseOnLeft.At(V, π, p.TermAs[Nat]("fst(c(i))")),
						pairs.PairEta.At(c.Apply(i)),
						pairs.Fst,
						pairs.Snd))
			}))
		distinct := a.Have(
			"the stubs of V are distinct, as their images are",
			"injective_on({i:num | i < n}, c)",
			Derive(func(p *Argument) {
				p.Do(Simp(Fwd(functions.InjectiveOnDef)))
				i := p.FixAs[Nat]("i")
				j := p.FixAs[Nat]("j")
				same := p.Assume()
				p.Show(
					"b(i) and b(j) are the images of one dart",
					BySets(
						stubs.At(i),
						stubs.At(j),
						distinctU,
						same,
						functions.InjectiveOnDef.At(p.TermAs[Set[Nat]]("{i:num | i < n}"), b)))
			}))
		open := a.Have(
			"the stubs of V are open: μ fixes c(i), as τ fixes b(i)",
			"port_boundary(n, c) ⊆ port_open(V, μ)",
			Derive(func(p *Argument) {
				fixed := p.Have(
					"μ fixes each stub of V",
					"∀i:num. i < n ⇒ c(i) ∈ port_darts(V) ∧ μ(c(i)) = c(i)",
					Derive(func(q *Argument) {
						i := q.FixAs[Nat]("i")
						below := q.Assume()
						stubU := q.Have(
							"b(i) is a dart of U that τ fixes",
							"b(i) ∈ port_darts(U) ∧ τ(b(i)) = b(i)",
							By(below, openU, At(PortBoundaryOpenStub, U, τ, n, i, b)))
						q.Show(
							"the inverse of π takes the pair of b(i) to that of c(i)",
							By(Normalized, stubDarts.At(i), below, stubU, inverseCarried.At(b.Apply(i))))
					}))
				p.Show(
					"a stub of V is a dart that μ fixes",
					BySets(fixed, PortBoundaryDef.At(n, c), PortOpenDef.At(V, μ)))
			}))
		C := a.TermAs[dartSet]("port_boundary(n, c)")
		B := a.TermAs[dartSet]("port_boundary(n, b)")
		offStubs := a.Have(
			"a dart of U off its stubs comes back off the stubs of V, its τ-mate to the μ-mate",
			Statement{
				Binders: "∀d:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_darts(U)",
					"d ∉ port_boundary(n, b)",
				},
				Conclusion: "port_dart_map(inverse_on(V, π), d) ∉ port_boundary(n, c) ∧ " +
					"port_dart_map(inverse_on(V, π), τ(d)) = μ(port_dart_map(inverse_on(V, π), d))",
			},
			Derive(func(p *Argument) {
				d := p.FixAs[dart]("d")
				given := p.Assume()
				home := p.Have(
					"π brings the dart of V back to d",
					"port_dart_map(π, port_dart_map(inverse_on(V, π), d)) = d",
					By(
						given,
						onto,
						PortDartMember.At(U, d),
						PortDartMapDef,
						functions.InverseOnRight.At(V, π, p.TermAs[Nat]("fst(d)")),
						pairs.PairEta.At(d),
						pairs.Fst,
						pairs.Snd))
				preimage := p.TermAs[dart]("port_dart_map(inverse_on(V, π), d)")
				notStub := p.Have(
					"it is no stub of V, whose image would be a stub of U",
					"port_dart_map(inverse_on(V, π), d) ∉ port_boundary(n, c)",
					By(home, given, stubs, PortBoundaryMember.At(n, c, preimage), PortBoundaryMember.At(n, b, d)))
				p.Show(
					"and the inverse carries the τ-pair of d to a μ-pair",
					By(notStub, inverseCarried.At(d), given))
			}))
		into := a.Have(
			"the inverse of π maps U into V",
			"image(inverse_on(V, π), U) ⊆ V",
			BySets(inverseOnto, functions.BijectiveOnDef.At(U, V, ρ)))
		isDisk := a.Have(
			"V is a disk along its stubs",
			"port_disk(V, μ, n, c)",
			Derive(func(p *Argument) {
				p.Do(Simp(Fwd(PortDiskDef)))
				x := p.FixAs[Fun[dart, Real]]("x")
				y := p.FixAs[Fun[dart, Real]]("y")
				flows := p.Conjuncts(
					p.Assume(),
					"x is a flow of V cut at its stubs",
					"and so is y")
				X := p.TermAs[Fun[dart, Real]]("λd:prod(num, num). x(port_dart_map(inverse_on(V, π), d))")
				Y := p.TermAs[Fun[dart, Real]]("λd:prod(num, num). y(port_dart_map(inverse_on(V, π), d))")
				pulled := p.Have(
					"read through the inverse, x and y are flows of U cut at its stubs",
					"port_flow(U, "+
						"    τ, "+
						"    port_boundary(n, b), "+
						"    λd:prod(num, num). x(port_dart_map(inverse_on(V, π), d))) ∧ "+
						"port_flow(U, τ, port_boundary(n, b), λd:prod(num, num). y(port_dart_map(inverse_on(V, π), d)))",
					By(
						into,
						offStubs,
						flows[0],
						flows[1],
						At(PortFlowPullback, V, U, μ, τ, ρ, B, C, x),
						At(PortFlowPullback, V, U, μ, τ, ρ, B, C, y)))
				total := p.Have(
					"with the total x and y have over V",
					"port_total(U, "+
						"    λd:prod(num, num). x(port_dart_map(inverse_on(V, π), d)), "+
						"    λd:prod(num, num). y(port_dart_map(inverse_on(V, π), d))) = "+
						"port_total(V, x, y)",
					By(inverseOnto, At(PortTotalPullback, U, V, ρ, x, y)))
				area := p.Have(
					"which the disk U gives as the area of their values at its stubs, those of x and y at c",
					"port_area(n, "+
						"    λi:num. x(port_dart_map(inverse_on(V, π), b(i))), "+
						"    λi:num. y(port_dart_map(inverse_on(V, π), b(i)))) = "+
						"port_area(n, λi:num. x(c(i)), λi:num. y(c(i)))",
					By(
						stubDarts,
						PortAreaCongruence.At(
							n,
							p.TermAs[Fun[Nat, Real]]("λi:num. x(port_dart_map(inverse_on(V, π), b(i)))"),
							p.TermAs[Fun[Nat, Real]]("λi:num. y(port_dart_map(inverse_on(V, π), b(i)))"),
							p.TermAs[Fun[Nat, Real]]("λi:num. x(c(i))"),
							p.TermAs[Fun[Nat, Real]]("λi:num. y(c(i))"))))
				p.Show(
					"so the total over V is the area along the stubs of V",
					By(pulled, total, area, diskU.At(X, Y)))
			}))
		a.Show(
			"V is a connected window with a stub, and a disk",
			By(
				mapped,
				distinct,
				open,
				connected,
				hasStub,
				isDisk,
				At(PortWindowDef, V, μ, n, c),
				At(PortPatchWindow, V, μ, n, c)))
	}),
})}
