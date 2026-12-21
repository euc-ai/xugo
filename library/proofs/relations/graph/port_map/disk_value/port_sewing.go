package disk_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PortDiskSewing — two disks sewn at the last boundary dart of the first and
// the first boundary dart of the second give a disk: the joined port map is a
// port map (PortMapJoin); the walk that runs along the first boundary and then
// along the second from its second dart concatenates two injective walks on
// disjoint darts (PortBoundaryConcat) and visits only open darts; and the
// second boundary, started at its second dart, ends at the sewn dart as the
// first does, so the two disks glue there (PortDiskGlue), each flow of the
// sewn map restricting to flows of the two (PortFlowSewnRestrict).
var PortDiskSewing = portDiskSewingThm{family.Add(registry.ProofEntry{
	Name: "PortDiskSewing",
	Key:  "prop_9b07907795a093f3",
	Build: family.Sections(Statement{
		Binders: "∀V W:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀n m:num. " +
			"∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, suc(n), b)",
			"injective_on({i:num | i < suc(n)}, b)",
			"port_boundary(suc(n), b) ⊆ port_open(V, σ)",
			"port_map_on(W, τ)",
			"port_disk(W, τ, 1 + m, c)",
			"injective_on({i:num | i < 1 + m}, c)",
			"port_boundary(1 + m, c) ⊆ port_open(W, τ)",
			"V ∩ W = ∅",
		},
		Conclusion: "port_map_on(V ∪ W, «sewn map») ∧ " +
			"injective_on({i:num | i < n + m}, «joined walk») ∧ " +
			"port_boundary(n + m, «joined walk») ⊆ port_open(V ∪ W, «sewn map») ∧ " +
			"port_disk(V ∪ W, «sewn map», n + m, «joined walk»)",
		Abbrev: Abbrev{
			{Name: "sewn map", Text: "λd:prod(num, num). " +
				"    COND(d = b(n), c(0), COND(d = c(0), b(n), COND(fst(d) ∈ V, σ(d), τ(d))))"},
			{Name: "joined walk", Text: "λi:num. COND(i < n, b(i), c(1 + (i - n)))"},
			{Name: "rotated walk", Text: "λi:num. c(COND(i < m, 1 + i, i - m))"},
		},
	}, portDiskSewingSections),
})}

func portDiskSewingSections(ctx *Script, headline string) *GoalStackNode {
	// Dropping the first index of an injective walk leaves an injective walk
	// that has lost exactly its first dart.
	dropFirstBoundaryPort := ctx.Lemma(Statement{
		Binders: "∀c:(num → prod(num, num)). ∀m:num.",
		Hypotheses: []string{
			"injective_on({i:num | i < 1 + m}, c)",
		},
		Conclusion: "injective_on({i:num | i < m}, λi:num. c(1 + i)) ∧ " +
			"port_boundary(m, λi:num. c(1 + i)) = port_boundary(1 + m, c) ∖ {c(0)}",
	},
		func(a *Argument, c *Arrow[Nat, Prod[Nat, Nat]], m *Expr[Nat], injective Fact) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < 1 + m}")
			shift := a.TermAs[Fun[Nat, Nat]]("λi:num. 1 + i")
			members := a.Have(
				"an index is shifted from one below m exactly when it is below 1 + m and is not 0",
				"∀j:num. j ∈ image(λi:num. 1 + i, {i:num | i < m}) ⇔ j ∈ {i:num | i < 1 + m} ∖ {0}",
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("j")
					sub.Iff()
					sub.Forward(
						"a shifted index is positive and below 1 + m",
						func(e *Argument, shifted Fact) {
							_, preimage := e.Obtain(
								"j is 1 + i for an index i below m",
								"∃i:num. i < m ∧ 1 + i = j",
								BySets(shifted))
							bounds := e.Have(
								"so j is below 1 + m and is not 0",
								"j < 1 + m ∧ j ≠ 0",
								ByArith(preimage))
							e.Show(
								"hence j lies in the difference",
								BySets(bounds))
						})
					sub.Backward(
						"a positive index below 1 + m is shifted from j - 1",
						func(e *Argument, inDifference Fact) {
							bounds := e.Have(
								"j is below 1 + m and is not 0",
								"j < 1 + m ∧ j ≠ 0",
								BySets(inDifference))
							preimage := e.Have(
								"j - 1 is an index below m shifted to j",
								"∃i:num. i < m ∧ 1 + i = j",
								Witness(e.TermAs[Nat]("j - 1")),
								ByArith(bounds))
							e.Show(
								"hence j is a shifted index",
								BySets(preimage))
						})
				}))
			tailIndices := a.Have(
				"shifting the indices below m by one gives those below 1 + m other than 0",
				"image(λi:num. 1 + i, {i:num | i < m}) = {i:num | i < 1 + m} ∖ {0}",
				By(
					members,
					set_basic.Extension.At(
						a.TermAs[Set[Nat]]("image(λi:num. 1 + i, {i:num | i < m})"),
						a.TermAs[Set[Nat]]("{i:num | i < 1 + m} ∖ {0}"))))
			zeroBelow := a.Have(
				"0 is below 1 + m",
				"0 < 1 + m",
				ByArith())
			firstIndex := a.Have(
				"so {0} lies among the indices below 1 + m",
				"{0} ⊆ {i:num | i < 1 + m}",
				BySets(zeroBelow))
			firstValue := a.Have(
				"the image of {0} is {c(0)}",
				"image(c, {0}) = {c(0)}",
				BySets())
			removed := a.Have(
				"c, injective below 1 + m, maps the difference to the difference of the images",
				"image(c, {i:num | i < 1 + m} ∖ {0}) = image(c, {i:num | i < 1 + m}) ∖ image(c, {0})",
				By(
					injective,
					firstIndex,
					set_image.ImageDiffInjOn.At(c, indices, a.TermAs[Set[Nat]]("{0}"), indices),
					set_order.SubsetRefl))
			tailImage := a.Have(
				"the boundary of the tail is the image of the shifted indices under c",
				"port_boundary(m, λi:num. c(1 + i)) = image(c, image(λi:num. 1 + i, {i:num | i < m}))",
				By(
					At(port_map.PortBoundaryDef, m, a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. c(1 + i)")),
					set_image.ImageCompose.At(c, shift, a.TermAs[Set[Nat]]("{i:num | i < m}")),
					functions.ComposeApply.At(c, shift)))
			a.Show(
				"the tail is injective, and its boundary is the image of the shifted indices",
				SplitConj(
					Case(
						"c separates two shifted indices below 1 + m",
						Simp(Fwd(functions.InjectiveOnDef)),
						Derive(func(sub *Argument) {
							sub.FixAs[Nat]("i")
							sub.FixAs[Nat]("j")
							equal := sub.Assume()
							sub.Show(
								"c(1 + i) = c(1 + j) gives 1 + i = 1 + j, so i = j",
								ByArith(injective, equal, functions.InjectiveOnDef.At(indices, c)))
						})),
					Case(
						"the boundary of the tail is c's boundary without c(0)",
						By(
							tailIndices,
							firstValue,
							removed,
							tailImage,
							At(port_map.PortBoundaryDef, a.TermAs[Nat]("1 + m"), c)))))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		V, W *Expr[Set[Nat]],
		σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		n, m *Expr[Nat],
		b, c *Arrow[Nat, Prod[Nat, Nat]],
		mapV, diskV, injectiveB, openB, mapW, diskW, injectiveC, openC, disjoint Fact,
	) {
		union := a.TermAs[Set[Nat]]("V ∪ W")
		sewn := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«sewn map»")
		joinedWalk := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«joined walk»")
		joinedBoundary := a.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(n + m, «joined walk»)")
		boundaryOfB := a.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(suc(n), b)")
		boundaryOfC := a.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(1 + m, c)")
		lastDart := a.TermAs[Prod[Nat, Nat]]("b(n)")
		firstDart := a.TermAs[Prod[Nat, Nat]]("c(0)")
		one := a.TermAs[Nat]("1")
		withoutLast := a.Have(
			"dropping the last index of b drops b(n)",
			"port_boundary(n, b) = port_boundary(suc(n), b) ∖ {b(n)}",
			By(injectiveB, port_map.PortBoundaryDropLast.At(n, b)))
		withoutFirst := a.Have(
			"dropping the first index of c leaves an injective walk without c(0)",
			"injective_on({i:num | i < m}, λi:num. c(1 + i)) ∧ "+
				"port_boundary(m, λi:num. c(1 + i)) = port_boundary(1 + m, c) ∖ {c(0)}",
			By(injectiveC, At(dropFirstBoundaryPort, c, m)))
		boundaryB := a.Have(
			"the boundary of b consists of darts of V",
			"port_boundary(suc(n), b) ⊆ port_darts(V)",
			BySets(openB, At(port_map.PortOpenDef, V, σ)))
		nBelow := a.Have(
			"n is below suc(n)",
			"n < suc(n)",
			ByArith())
		lastB := a.Have(
			"b ends at b(n)",
			"b(n) ∈ port_boundary(suc(n), b)",
			BySets(nBelow, At(port_map.PortBoundaryDef, a.TermAs[Nat]("suc(n)"), b), set_image.ImageI))
		lastOpen := a.Have(
			"b(n) is an open dart of V",
			"b(n) ∈ port_open(V, σ) ∧ b(n) ∈ port_darts(V)",
			BySets(openB, lastB, boundaryB))
		boundaryC := a.Have(
			"the boundary of c consists of darts of W",
			"port_boundary(1 + m, c) ⊆ port_darts(W)",
			BySets(openC, At(port_map.PortOpenDef, W, τ)))
		zeroBelow := a.Have(
			"0 is below 1 + m",
			"0 < 1 + m",
			ByArith())
		firstC := a.Have(
			"c starts at c(0)",
			"c(0) ∈ port_boundary(1 + m, c)",
			BySets(zeroBelow, At(port_map.PortBoundaryDef, a.TermAs[Nat]("1 + m"), c), set_image.ImageI))
		firstOpen := a.Have(
			"c(0) is an open dart of W",
			"c(0) ∈ port_open(W, τ) ∧ c(0) ∈ port_darts(W)",
			BySets(openC, firstC, boundaryC))
		apart := a.Have(
			"the boundaries of b and c are disjoint, lying among the disjoint darts of V and W",
			"disjoint(port_boundary(suc(n), b), port_boundary(1 + m, c))",
			BySets(boundaryB, boundaryC, disjoint, port_map.PortDartsDisjoint.At(V, W)))
		prefixInjective := a.Have(
			"b is injective below n",
			"injective_on({i:num | i < n}, b)",
			BySets(
				injectiveB,
				nat_order.LessThanSucClause,
				functions.InjectiveOnSubset.At(
					b,
					a.TermAs[Set[Nat]]("{i:num | i < n}"),
					a.TermAs[Set[Nat]]("{i:num | i < suc(n)}"))))
		tailsApart := a.Have(
			"b before n and c from 1 on visit disjoint darts",
			"disjoint(port_boundary(n, b), port_boundary(m, λi:num. c(1 + i)))",
			BySets(withoutLast, withoutFirst, apart))
		joined := a.Have(
			"the joined walk concatenates b before n with c from 1 on",
			"injective_on({i:num | i < n + m}, «joined walk») ∧ "+
				"port_boundary(n + m, «joined walk») = port_boundary(n, b) ∪ port_boundary(m, λi:num. c(1 + i))",
			By(
				prefixInjective,
				withoutFirst,
				tailsApart,
				port_map.PortBoundaryConcat.At(n, m, b, a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. c(1 + i)"))))
		sewnBoundary := a.Have(
			"the joined walk visits both boundaries but the sewn pair",
			"port_boundary(n + m, «joined walk») = "+
				"port_boundary(suc(n), b) ∪ port_boundary(1 + m, c) ∖ {b(n), c(0)}",
			BySets(joined, withoutLast, withoutFirst, apart, lastB, firstC))
		pairing := a.Have(
			"the sewn map acts as σ on V and as τ on W off the sewn pair, and swaps b(n) and c(0)",
			"(∀d:prod(num, num). "+
				"    d ∈ port_darts(V) ∧ d ≠ b(n) ⇒ "+
				"    COND(d = b(n), c(0), COND(d = c(0), b(n), COND(fst(d) ∈ V, σ(d), τ(d)))) = σ(d)) ∧ "+
				"(∀d:prod(num, num). "+
				"    d ∈ port_darts(W) ∧ d ≠ c(0) ⇒ "+
				"    COND(d = b(n), c(0), COND(d = c(0), b(n), COND(fst(d) ∈ V, σ(d), τ(d)))) = τ(d)) ∧ "+
				"COND(b(n) = b(n), c(0), COND(b(n) = c(0), b(n), COND(fst(b(n)) ∈ V, σ(b(n)), τ(b(n))))) = "+
				"c(0) ∧ "+
				"COND(c(0) = b(n), c(0), COND(c(0) = c(0), b(n), COND(fst(c(0)) ∈ V, σ(c(0)), τ(c(0))))) = b(n)",
			By(disjoint, lastOpen, firstOpen, port_map.PortMapJoinValues.At(V, W, σ, τ, lastDart, firstDart)))
		sewnRules := a.Conjuncts(
			pairing,
			"the sewn map acts as σ on V off b(n)",
			"the sewn map acts as τ on W off c(0)",
			"the sewn map sends b(n) to c(0)",
			"the sewn map sends c(0) to b(n)")
		rotatedWalk := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«rotated walk»")
		rotated := a.Have(
			"started at its second dart, c is an injective walk of its disk on the same open darts",
			"injective_on({i:num | i < suc(m)}, «rotated walk») ∧ "+
				"port_boundary(suc(m), «rotated walk») = port_boundary(1 + m, c) ∧ "+
				"port_boundary(suc(m), «rotated walk») ⊆ port_open(W, τ) ∧ "+
				"port_disk(W, τ, suc(m), «rotated walk»)",
			ByArith(
				mapW,
				diskW,
				openC,
				injectiveC,
				port_map.PortBoundaryRotation.At(one, m, c),
				port_map.PortDiskRotation.At(W, τ, one, m, c)))
		rotatedEnd := a.Have(
			"the rotated walk ends at c(0)",
			"«rotated walk»(m) = c(0)",
			ByArith())
		walks := a.Have(
			"the joined walk reads b before n and the rotated walk from n on",
			"(∀i:num. i < n ⇒ «joined walk»(i) = b(i)) ∧ "+
				"(∀i:num. i < m ⇒ «joined walk»(n + i) = «rotated walk»(i))",
			ByArith())
		closedDart := a.Have(
			"b(n) is a dart of the union that the joined walk does not visit",
			"b(n) ∈ port_darts(V ∪ W) ∧ b(n) ∉ port_boundary(n + m, «joined walk»)",
			BySets(lastOpen, sewnBoundary, port_map.PortDartsUnion.At(V, W)))
		restricts := a.Have(
			"a flow of the sewn map along the joined walk restricts to flows "+
				"of the two disks, which take opposite values at b(n) and c(0)",
			Statement{
				Binders: "∀f:(prod(num, num) → real).",
				Hypotheses: []string{
					"port_flow(V ∪ W, «sewn map», port_boundary(n + m, «joined walk»), f)",
				},
				Conclusion: "port_flow(V, σ, port_boundary(suc(n), b), f) ∧ " +
					"port_flow(W, τ, port_boundary(suc(m), «rotated walk»), f) ∧ " +
					"f(b(n)) = -f(«rotated walk»(m))",
			},
			Derive(func(sub *Argument) {
				f := sub.FixAs[Fun[Prod[Nat, Nat], Real]]("f")
				flow := sub.Assume()
				sewnFlow := sub.Have(
					"f is a flow of the sewn map off the two boundaries without the sewn pair",
					"port_flow(V ∪ W, "+
						"    «sewn map», "+
						"    port_boundary(suc(n), b) ∪ port_boundary(1 + m, c) ∖ {b(n), c(0)}, "+
						"    f)",
					By(sewnBoundary, flow))
				sides := sub.Have(
					"so f is a flow of each disk on its own boundary",
					"port_flow(V, σ, port_boundary(suc(n), b), f) ∧ port_flow(W, τ, port_boundary(1 + m, c), f)",
					By(
						disjoint,
						sewnRules[0],
						sewnRules[1],
						boundaryB,
						boundaryC,
						lastB,
						firstC,
						sewnFlow,
						port_map.PortFlowSewnRestrict.At(
							V, W, sewn, σ, τ, boundaryOfB, boundaryOfC, lastDart, firstDart, f)))
				cancel := sub.Have(
					"b(n), off the joined walk, is sewn to c(0), so f takes opposite values there",
					"f(b(n)) = -f(c(0))",
					By(flow, sewnRules[2], closedDart, port_map.PortFlowDef.At(union, sewn, joinedBoundary, f)))
				sub.Show(
					"the rotated walk visits the darts of c and ends at c(0)",
					By(sides, cancel, rotated, rotatedEnd))
			}))
		a.Show(
			"the sewn map is a port map, and the joined walk "+
				"an injective boundary of open darts bounding a disk",
			SplitConjAll(
				Case(
					"joining two port maps at an open dart of each gives a port map",
					By(
						mapV,
						mapW,
						disjoint,
						lastOpen,
						firstOpen,
						At(port_map.PortMapJoin, V, W, σ, τ, lastDart, firstDart))),
				Case(
					"the joined walk is injective",
					By(joined)),
				Case(
					"the joined walk visits only open darts of the sewn map",
					Derive(func(sub *Argument) {
						stillOpen := sub.Have(
							"each dart of the joined walk is a dart of the union fixed by the sewn map",
							Statement{
								Binders: "∀d:prod(num, num).",
								Hypotheses: []string{
									"d ∈ port_boundary(n + m, «joined walk»)",
								},
								Conclusion: "d ∈ port_darts(V ∪ W) ∧ " +
									"COND(d = b(n), c(0), COND(d = c(0), b(n), COND(fst(d) ∈ V, σ(d), τ(d)))) = d",
							},
							Derive(func(inner *Argument) {
								d := inner.FixAs[Prod[Nat, Nat]]("d")
								onJoined := inner.Assume()
								located := inner.Have(
									"d lies on the boundary of b or of c and is neither sewn dart",
									"(d ∈ port_boundary(suc(n), b) ∨ d ∈ port_boundary(1 + m, c)) ∧ d ≠ b(n) ∧ d ≠ c(0)",
									BySets(onJoined, sewnBoundary))
								inner.Cases(inner.TermAs[Bool]("d ∈ port_boundary(suc(n), b)"))
								inner.When(
									"a dart on the boundary of b is open in V",
									func(e *Argument, onB Fact) {
										fixed := e.Have(
											"d is a dart of V that σ fixes",
											"d ∈ port_darts(V) ∧ σ(d) = d",
											BySets(openB, onB, At(port_map.PortOpenDef, V, σ)))
										inUnion := e.Have(
											"so d is a dart of the union",
											"d ∈ port_darts(V ∪ W)",
											BySets(
												fixed,
												At(port_map.PortDartMember, V, d),
												At(port_map.PortDartMember, e.TermAs[Set[Nat]]("V ∪ W"), d)))
										e.Show(
											"the sewn map acts as σ at d, which σ fixes",
											By(fixed, inUnion, pairing, located))
									})
								inner.Otherwise(
									"a dart on the boundary of c is open in W",
									func(e *Argument, offB Fact) {
										onC := e.Have(
											"d lies on the boundary of c",
											"d ∈ port_boundary(1 + m, c)",
											By(offB, located))
										fixed := e.Have(
											"d is a dart of W that τ fixes",
											"d ∈ port_darts(W) ∧ τ(d) = d",
											BySets(openC, onC, At(port_map.PortOpenDef, W, τ)))
										inUnion := e.Have(
											"so d is a dart of the union",
											"d ∈ port_darts(V ∪ W)",
											BySets(
												fixed,
												At(port_map.PortDartMember, W, d),
												At(port_map.PortDartMember, e.TermAs[Set[Nat]]("V ∪ W"), d)))
										e.Show(
											"the sewn map acts as τ at d, which τ fixes",
											By(fixed, inUnion, pairing, located))
									})
							}))
						sub.Show(
							"an open dart is a dart the map fixes",
							BySets(stillOpen, At(port_map.PortOpenDef, sub.TermAs[Set[Nat]]("V ∪ W"), sewn)))
					})),
				Case(
					"the two disks glue along b and the rotated walk into a disk along the joined walk",
					By(
						disjoint,
						mapV,
						mapW,
						injectiveB,
						rotated,
						openB,
						diskV,
						walks,
						restricts,
						set_basic.DisjointDef.At(V, W),
						port_map.PortDiskGlue.At(V, W, σ, τ, sewn, n, m, b, rotatedWalk, joinedWalk)))))
	})
}

// PortDiskSplice — a disk sewn into another at the boundary index a of the
// first and the first boundary dart of the second is a disk whose boundary walk
// runs along the first boundary up to a, then along the second, then along the
// rest of the first: rotate the first boundary to end at index a, sew as in
// PortDiskSewing, and rotate the joined walk back, which then agrees with the
// spliced walk index by index.
var PortDiskSplice = portDiskSpliceThm{family.Add(registry.ProofEntry{
	Name: "PortDiskSplice",
	Key:  "prop_6795f3f5c53ac381",
	Build: family.Sections(Statement{
		Binders: "∀V W:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀a b m:num. " +
			"∀p q:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, a + 1 + b, p)",
			"injective_on({i:num | i < a + 1 + b}, p)",
			"port_boundary(a + 1 + b, p) ⊆ port_open(V, σ)",
			"port_map_on(W, τ)",
			"port_disk(W, τ, 1 + m, q)",
			"injective_on({i:num | i < 1 + m}, q)",
			"port_boundary(1 + m, q) ⊆ port_open(W, τ)",
			"V ∩ W = ∅",
		},
		Conclusion: "port_map_on(V ∪ W, «sewn map») ∧ " +
			"port_disk(V ∪ W, «sewn map», a + m + b, «spliced walk») ∧ " +
			"injective_on({i:num | i < a + m + b}, «spliced walk») ∧ " +
			"port_boundary(a + m + b, «spliced walk») ⊆ port_open(V ∪ W, «sewn map»)",
		Abbrev: Abbrev{
			{Name: "sewn map", Text: "λd:prod(num, num). " +
				"    COND(d = p(a), q(0), COND(d = q(0), p(a), COND(fst(d) ∈ V, σ(d), τ(d))))"},
			{Name: "spliced walk", Text: "λi:num. " +
				"    COND(i < a, p(i), COND(i < a + m, q(1 + (i - a)), p(1 + (i - m))))"},
			{Name: "rotated walk", Text: "λi:num. p(COND(i < b, a + 1 + i, i - b))"},
			{Name: "joined walk", Text: "λi:num. " +
				"    COND(i < b + a, p(COND(i < b, a + 1 + i, i - b)), q(1 + (i - (b + a))))"},
			{Name: "turned walk", Text: "λi:num. " +
				"    COND(COND(i < a + m, b + i, i - (a + m)) < b + a, " +
				"        p(COND(COND(i < a + m, b + i, i - (a + m)) < b, " +
				"                a + 1 + COND(i < a + m, b + i, i - (a + m)), " +
				"                COND(i < a + m, b + i, i - (a + m)) - b)), " +
				"        q(1 + (COND(i < a + m, b + i, i - (a + m)) - (b + a))))"},
		},
	}, portDiskSpliceSections),
})}

func portDiskSpliceSections(ctx *Script, headline string) *GoalStackNode {
	// Turning the joined walk back by b places reads, at an index i below
	// a + m + b, the first boundary at i before a, the second at 1 + (i - a)
	// up to a + m, and the first again at 1 + (i - m) after.
	turnedIndices := ctx.Lemma(Statement{
		Binders: "∀a b m i:num.",
		Hypotheses: []string{
			"i < a + m + b",
		},
		Conclusion: "(i < a ⇒ " +
			"    COND(i < a + m, b + i, i - (a + m)) < b + a ∧ " +
			"    COND(COND(i < a + m, b + i, i - (a + m)) < b, " +
			"        a + 1 + COND(i < a + m, b + i, i - (a + m)), " +
			"        COND(i < a + m, b + i, i - (a + m)) - b) = " +
			"    i) ∧ " +
			"(a ≤ i ∧ i < a + m ⇒ " +
			"    b + a ≤ COND(i < a + m, b + i, i - (a + m)) ∧ " +
			"    1 + (COND(i < a + m, b + i, i - (a + m)) - (b + a)) = 1 + (i - a)) ∧ " +
			"(a + m ≤ i ⇒ " +
			"    COND(i < a + m, b + i, i - (a + m)) < b + a ∧ " +
			"    COND(COND(i < a + m, b + i, i - (a + m)) < b, " +
			"        a + 1 + COND(i < a + m, b + i, i - (a + m)), " +
			"        COND(i < a + m, b + i, i - (a + m)) - b) = " +
			"    1 + (i - m))",
	},
		func(arg *Argument, a, b, m, i *Expr[Nat], inRange Fact) {
			arg.Show(
				"evaluate the two rotations on each of the three stretches",
				ByArith(inRange))
		})

	return ctx.Theorem(headline, func(
		arg *Argument,
		V, W *Expr[Set[Nat]],
		σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		a, b, m *Expr[Nat],
		p, q *Arrow[Nat, Prod[Nat, Nat]],
		portMapV, diskV, injectiveV, openV, portMapW, diskW, injectiveW, openW, disjoint Fact,
	) {
		union := arg.TermAs[Set[Nat]]("V ∪ W")
		sewnMap := arg.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«sewn map»")
		afterA := arg.TermAs[Nat]("a + 1")
		rotatedWalk := arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«rotated walk»")
		joinedWalk := arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«joined walk»")
		firstLength := arg.Have(
			"the first boundary has suc(b + a) darts",
			"suc(b + a) = b + (a + 1)",
			ByArith())
		rotated := arg.Have(
			"started after index a, the first boundary is an injective boundary walk of its disk",
			"port_disk(V, σ, suc(b + a), «rotated walk») ∧ "+
				"injective_on({i:num | i < suc(b + a)}, «rotated walk») ∧ "+
				"port_boundary(suc(b + a), «rotated walk») ⊆ port_open(V, σ)",
			By(
				portMapV,
				diskV,
				injectiveV,
				openV,
				firstLength,
				port_map.PortBoundaryRotation.At(afterA, b, p),
				port_map.PortDiskRotation.At(V, σ, afterA, b, p)))
		lastDart := arg.Have(
			"the rotated walk ends at p(a)",
			"p(COND(b + a < b, a + 1 + (b + a), b + a - b)) = p(a)",
			ByArith())
		sewn := arg.Have(
			"sewing the rotated first disk to the second at p(a) and q(0) gives a disk along the joined walk",
			"port_map_on(V ∪ W, «sewn map») ∧ "+
				"port_disk(V ∪ W, «sewn map», b + a + m, «joined walk») ∧ "+
				"injective_on({i:num | i < b + a + m}, «joined walk») ∧ "+
				"port_boundary(b + a + m, «joined walk») ⊆ port_open(V ∪ W, «sewn map»)",
			By(
				lastDart,
				portMapV,
				rotated,
				portMapW,
				diskW,
				injectiveW,
				openW,
				disjoint,
				PortDiskSewing.At(V, W, σ, τ, arg.TermAs[Nat]("b + a"), m, rotatedWalk, q)))
		regrouped := arg.Have(
			"the joined walk has b + (a + m) darts",
			"b + (a + m) = b + a + m",
			ByArith())
		joinedLength := arg.Have(
			"so its indices are those below b + (a + m)",
			"{i:num | i < b + (a + m)} = {i:num | i < b + a + m}",
			BySets(regrouped, set_basic.Extension))
		regroupedSewn := arg.Have(
			"so the joined walk, of length b + (a + m), bounds the sewn disk",
			"port_map_on(V ∪ W, «sewn map») ∧ "+
				"port_disk(V ∪ W, «sewn map», b + (a + m), «joined walk») ∧ "+
				"injective_on({i:num | i < b + (a + m)}, «joined walk») ∧ "+
				"port_boundary(b + (a + m), «joined walk») ⊆ port_open(V ∪ W, «sewn map»)",
			By(regrouped, sewn, joinedLength))
		restAfter := arg.TermAs[Nat]("a + m")
		turned := arg.Have(
			"started after the rest of the first boundary, the joined "+
				"walk is an injective boundary walk of the sewn disk",
			"port_disk(V ∪ W, «sewn map», a + m + b, «turned walk») ∧ "+
				"injective_on({i:num | i < a + m + b}, «turned walk») ∧ "+
				"port_boundary(a + m + b, «turned walk») ⊆ port_open(V ∪ W, «sewn map»)",
			By(
				regroupedSewn,
				port_map.PortBoundaryRotation.At(b, restAfter, joinedWalk),
				port_map.PortDiskRotation.At(union, sewnMap, b, restAfter, joinedWalk)))
		agree := arg.Have(
			"below a + m + b the turned walk is the spliced walk",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < a + m + b",
				},
				Conclusion: "COND(COND(i < a + m, b + i, i - (a + m)) < b + a, " +
					"    p(COND(COND(i < a + m, b + i, i - (a + m)) < b, " +
					"            a + 1 + COND(i < a + m, b + i, i - (a + m)), " +
					"            COND(i < a + m, b + i, i - (a + m)) - b)), " +
					"    q(1 + (COND(i < a + m, b + i, i - (a + m)) - (b + a)))) = " +
					"COND(i < a, p(i), COND(i < a + m, q(1 + (i - a)), p(1 + (i - m))))",
			},
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				inRange := sub.Assume()
				stretches := At(turnedIndices, a, b, m, i)
				sub.Cases(sub.TermAs[Bool]("i < a"))
				sub.When(
					"before a both walks read the first boundary at i",
					func(c *Argument, early Fact) {
						c.Show(
							"the rotations return i",
							ByArith(early, inRange, stretches))
					})
				sub.Otherwise(
					"from a on, the second boundary comes first and then the rest of the first",
					func(c *Argument, late Fact) {
						c.Cases(c.TermAs[Bool]("i < a + m"))
						c.When(
							"up to a + m both walks read the second boundary at 1 + (i - a)",
							func(d *Argument, middle Fact) {
								d.Show(
									"the rotations land on the second boundary",
									ByArith(late, middle, inRange, stretches))
							})
						c.Otherwise(
							"after a + m both walks read the first boundary at 1 + (i - m)",
							func(d *Argument, final Fact) {
								d.Show(
									"the rotations land back on the first boundary",
									ByArith(late, final, inRange, stretches))
							})
					})
			}))
		spliced := arg.Have(
			"so the spliced walk shares its boundary, injectivity and disk with the turned walk",
			"port_boundary(a + m + b, «turned walk») = port_boundary(a + m + b, «spliced walk») ∧ "+
				"injective_on({i:num | i < a + m + b}, «spliced walk») ∧ "+
				"port_disk(V ∪ W, «sewn map», a + m + b, «spliced walk»)",
			By(
				agree,
				turned,
				At(
					PortDiskCongruence,
					union,
					sewnMap,
					arg.TermAs[Nat]("a + m + b"),
					arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«turned walk»"),
					arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«spliced walk»"))))
		arg.Show(
			"the sewn map, with the spliced walk, bounds the sewn disk",
			By(spliced, turned, sewn))
	})
}
