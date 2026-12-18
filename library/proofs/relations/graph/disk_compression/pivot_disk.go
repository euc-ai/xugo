package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// PivotJoinedWalk — the walk of the left join, which marks port 0 of a pivot c,
// the left walk p after its joint and ports 2 and 3 of c, spliced at its port
// l + 2 with a right walk q, visits port 0 of c, p after its joint, port 2 of c
// and q after its joint: it is the joined walk, read port by port.
var PivotJoinedWalk = pivotJoinedWalkThm{family.Add(registry.ProofEntry{
	Name: "PivotJoinedWalk",
	Key:  "prop_981982399b88656c",
	Build: family.Theorem(Statement{
		Binders: "∀c l r:num. ∀p q:(num → prod(num, num)). ∀i:num.",
		Hypotheses: []string{
			"i < l + r + 2",
		},
		Conclusion: "«spliced walk»(i) = «joined walk»(i)",
		Abbrev: Abbrev{
			{Name: "left walk", Text: "λi:num. " +
				"    COND(i < 1, (c, i), COND(i < 1 + l, p(1 + (i - 1)), (c, 1 + (i - l))))"},
			{Name: "spliced walk", Text: "λi:num. " +
				"    COND(i < l + 2, " +
				"        «left walk»(i), " +
				"        COND(i < l + 2 + r, q(1 + (i - (l + 2))), «left walk»(1 + (i - r))))"},
			{Name: "joined walk", Text: "λi:num. " +
				"    COND(i = 0, (c, 0), COND(i ≤ l, p(i), COND(i = l + 1, (c, 2), q(i - (l + 1)))))"},
		},
	},
		func(a *Argument, c, l, r *Expr[Nat], p, q *Arrow[Nat, Prod[Nat, Nat]], i *Expr[Nat], onWalk Fact) {
			pastFirst := a.Unless(
				a.TermAs[Bool]("i = 0"),
				"both walks start at port 0 of the pivot",
				Given(func(b *Argument, first Fact) {
					b.Show(
						"both read (c, 0)",
						ByArith(first))
				}))
			pastLeft := a.Unless(
				a.TermAs[Bool]("i ≤ l"),
				"both walks then visit the left disk after its joint",
				Given(func(b *Argument, left Fact) {
					b.Show(
						"both read p(i)",
						ByArith(pastFirst, left))
				}))
			pastJoint := a.Unless(
				a.TermAs[Bool]("i = l + 1"),
				"both walks then visit port 2 of the pivot",
				Given(func(b *Argument, joint Fact) {
					b.Show(
						"both read (c, 2)",
						ByArith(joint, pastFirst))
				}))
			a.Show(
				"and both end on the right disk after its joint",
				ByArith(pastLeft, pastJoint, onWalk, pastFirst))
		}),
})}

// PivotDiskJoin — a left disk sewn to port 1 and a right disk sewn to port 3 of
// a four-port pivot c, the three pairwise disjoint, make a disk with l + r + 2
// marked ports under the joined map, marked by the joined walk: splice the left
// disk into the pivot, splice the right disk into the result at its port l + 2,
// which is port 3 of the pivot, and read the spliced walk as the joined walk.
var PivotDiskJoin = pivotDiskJoinThm{family.Add(registry.ProofEntry{
	Name: "PivotDiskJoin",
	Key:  "prop_b7615651f0209e9a",
	Build: family.Theorem(Statement{
		Binders: "∀c l r:num. " +
			"∀V W:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀p q:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, 1 + l, p)",
			"injective_on({i:num | i < 1 + l}, p)",
			"port_boundary(1 + l, p) ⊆ port_open(V, σ)",
			"port_map_on(W, τ)",
			"port_disk(W, τ, 1 + r, q)",
			"injective_on({i:num | i < 1 + r}, q)",
			"port_boundary(1 + r, q) ⊆ port_open(W, τ)",
			"V ∩ W = ∅",
			"c ∉ V",
			"c ∉ W",
		},
		Conclusion: "port_map_on({c} ∪ V ∪ W, «joined map») ∧ " +
			"port_disk({c} ∪ V ∪ W, «joined map», l + r + 2, «joined walk») ∧ " +
			"injective_on({i:num | i < l + r + 2}, «joined walk») ∧ " +
			"port_boundary(l + r + 2, «joined walk») ⊆ port_open({c} ∪ V ∪ W, «joined map»)",
		Abbrev: Abbrev{
			{Name: "left map", Text: "λd:prod(num, num). " +
				"    COND(d = (c, 1), " +
				"        p(0), " +
				"        COND(d = p(0), (c, 1), COND(fst(d) ∈ {c}, (λd:prod(num, num). d)(d), σ(d))))"},
			{Name: "left walk", Text: "λi:num. " +
				"    COND(i < 1, (c, i), COND(i < 1 + l, p(1 + (i - 1)), (c, 1 + (i - l))))"},
			{Name: "joined map", Text: "λd:prod(num, num). " +
				"    COND(d = (c, 3), q(0), COND(d = q(0), (c, 3), COND(fst(d) ∈ {c} ∪ V, «left map»(d), τ(d))))"},
			{Name: "joined walk", Text: "λi:num. " +
				"    COND(i = 0, (c, 0), COND(i ≤ l, p(i), COND(i = l + 1, (c, 2), q(i - (l + 1)))))"},
			{Name: "spliced map", Text: "λd:prod(num, num). " +
				"    COND(d = «left walk»(l + 2), " +
				"        q(0), " +
				"        COND(d = q(0), «left walk»(l + 2), COND(fst(d) ∈ {c} ∪ V, «left map»(d), τ(d))))"},
			{Name: "spliced walk", Text: "λi:num. " +
				"    COND(i < l + 2, " +
				"        «left walk»(i), " +
				"        COND(i < l + 2 + r, q(1 + (i - (l + 2))), «left walk»(1 + (i - r))))"},
		},
	},
		func(
			a *Argument,
			c, l, r *Expr[Nat],
			V, W *Expr[Set[Nat]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q *Arrow[Nat, Prod[Nat, Nat]],
			leftMap, leftDisk, leftInjective, leftOpen, rightMap, rightDisk, rightInjective, rightOpen Fact,
			apart, pivotOffLeft, pivotOffRight Fact,
		) {
			pivot := a.Have(
				"the pivot c with its four ports is a disk",
				"port_map_on({c}, λd:prod(num, num). d) ∧ "+
					"port_disk({c}, λd:prod(num, num). d, 4, λi:num. (c, i)) ∧ "+
					"injective_on({i:num | i < 4}, λi:num. (c, i)) ∧ "+
					"port_boundary(4, λi:num. (c, i)) ⊆ port_open({c}, λd:prod(num, num). d)",
				By(OneVertexDisk.At(c, a.TermAs[Nat]("4"))))
			separate := a.Have(
				"the pivot, the left disk and the right disk are pairwise disjoint",
				"{c} ∩ V = ∅ ∧ ({c} ∪ V) ∩ W = ∅",
				BySets(apart, pivotOffLeft, pivotOffRight))
			leftJoin := a.Have(
				"splicing the left disk at port 1 of the pivot gives a disk with 1 + l + 2 ports",
				"port_map_on({c} ∪ V, «left map») ∧ "+
					"port_disk({c} ∪ V, «left map», 1 + l + 2, «left walk») ∧ "+
					"injective_on({i:num | i < 1 + l + 2}, «left walk») ∧ "+
					"port_boundary(1 + l + 2, «left walk») ⊆ port_open({c} ∪ V, «left map»)",
				By(
					leftMap,
					leftDisk,
					leftInjective,
					leftOpen,
					pivot,
					separate,
					PortDiskSplice.At(
						a.TermAs[Set[Nat]]("{c}"),
						V,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d"),
						σ,
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("2"),
						l,
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (c, i)"),
						p)))
			lengths := a.Have(
				"the left join has l + 2 + 1 + 0 ports, and the joined disk l + 2 + r + 0",
				"l + 2 + 1 + 0 = 1 + l + 2 ∧ l + 2 + r + 0 = l + r + 2",
				ByArith())
			leftJoinAtJoint := a.Have(
				"so the left join is a disk split at its port l + 2",
				"port_map_on({c} ∪ V, «left map») ∧ "+
					"port_disk({c} ∪ V, «left map», l + 2 + 1 + 0, «left walk») ∧ "+
					"injective_on({i:num | i < l + 2 + 1 + 0}, «left walk») ∧ "+
					"port_boundary(l + 2 + 1 + 0, «left walk») ⊆ port_open({c} ∪ V, «left map»)",
				By(lengths, leftJoin))
			spliced := a.Have(
				"splicing the right disk at port l + 2 of the left join gives a disk with l + 2 + r + 0 ports",
				"port_map_on({c} ∪ V ∪ W, «spliced map») ∧ "+
					"port_disk({c} ∪ V ∪ W, «spliced map», l + 2 + r + 0, «spliced walk») ∧ "+
					"injective_on({i:num | i < l + 2 + r + 0}, «spliced walk») ∧ "+
					"port_boundary(l + 2 + r + 0, «spliced walk») ⊆ port_open({c} ∪ V ∪ W, «spliced map»)",
				By(
					separate,
					leftJoin,
					leftJoinAtJoint,
					rightMap,
					rightDisk,
					rightInjective,
					rightOpen,
					PortDiskSplice.At(
						a.TermAs[Set[Nat]]("{c} ∪ V"),
						W,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«left map»"),
						τ,
						a.TermAs[Nat]("l + 2"),
						a.TermAs[Nat]("0"),
						r,
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«left walk»"),
						q)))
			jointPort := a.Have(
				"port l + 2 of the left join is port 3 of the pivot",
				"«left walk»(l + 2) = (c, 3)",
				ByArith())
			joinedMap := a.Have(
				"so the spliced map is the joined map",
				"«spliced map» = «joined map»",
				Funext(),
				a.ForEach(func(d *Expr[Prod[Nat, Nat]]) Action { return By(jointPort) }))
			underJoinedMap := a.Have(
				"the spliced disk is a disk with l + r + 2 ports under the joined map",
				"port_map_on({c} ∪ V ∪ W, «joined map») ∧ "+
					"port_disk({c} ∪ V ∪ W, «joined map», l + r + 2, «spliced walk») ∧ "+
					"injective_on({i:num | i < l + r + 2}, «spliced walk») ∧ "+
					"port_boundary(l + r + 2, «spliced walk») ⊆ port_open({c} ∪ V ∪ W, «joined map»)",
				By(joinedMap, lengths, spliced))
			relabelled := a.Have(
				"the spliced walk is the joined walk on its l + r + 2 ports",
				"port_boundary(l + r + 2, «spliced walk») = port_boundary(l + r + 2, «joined walk») ∧ "+
					"injective_on({i:num | i < l + r + 2}, «joined walk») ∧ "+
					"port_disk({c} ∪ V ∪ W, «joined map», l + r + 2, «joined walk»)",
				By(
					At(PivotJoinedWalk, c, l, r, p, q),
					underJoinedMap,
					PortDiskCongruence.At(
						a.TermAs[Set[Nat]]("{c} ∪ V ∪ W"),
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«joined map»"),
						a.TermAs[Nat]("l + r + 2"),
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«spliced walk»"),
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«joined walk»"))))
			a.Show(
				"so the joined walk bounds a disk under the joined map",
				By(underJoinedMap, relabelled))
		}),
})}

// PivotDiskValue — the boundary value of the disk joined at a four-port pivot c,
// at labels below 2^h, sums over the label j of the right joint and the label k
// of the left joint: the pivot's weight at x(0), k, x(l + 1), j, times the value
// of the left disk with k at its joint, times the value of the right disk with j
// at its joint. Splicing the right disk sums over j, splicing the left disk into
// the pivot sums over k, and the pivot is a one-vertex disk.
var PivotDiskValue = pivotDiskValueThm{family.Add(registry.ProofEntry{
	Name: "PivotDiskValue",
	Key:  "prop_c8939d7d894f2707",
	Build: family.Sections(Statement{
		Binders: "∀c l r h:num. " +
			"∀V W:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀p q:(num → prod(num, num)). " +
			"∀f:(num → (num → num) → int). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, 1 + l, p)",
			"injective_on({i:num | i < 1 + l}, p)",
			"port_boundary(1 + l, p) ⊆ port_open(V, σ)",
			"port_map_on(W, τ)",
			"port_disk(W, τ, 1 + r, q)",
			"injective_on({i:num | i < 1 + r}, q)",
			"port_boundary(1 + r, q) ⊆ port_open(W, τ)",
			"V ∩ W = ∅",
			"c ∉ V",
			"c ∉ W",
			"∀i:num. i < l + r + 2 ⇒ x(i) < 2 ^ h",
		},
		Conclusion: "disk_boundary_value({c} ∪ V ∪ W, «joined map», l + r + 2, «joined walk», h, f, x) = " +
			"Σ_{j<2 ^ h} (Σ_{k<2 ^ h} f(c, «pivot labels»(k, j)) * «left value»(k)) * «right value»(j)",
		Abbrev: Abbrev{
			{Name: "left map", Text: "λd:prod(num, num). " +
				"    COND(d = (c, 1), " +
				"        p(0), " +
				"        COND(d = p(0), (c, 1), COND(fst(d) ∈ {c}, (λd:prod(num, num). d)(d), σ(d))))"},
			{Name: "left walk", Text: "λi:num. " +
				"    COND(i < 1, (c, i), COND(i < 1 + l, p(1 + (i - 1)), (c, 1 + (i - l))))"},
			{Name: "joined map", Text: "λd:prod(num, num). " +
				"    COND(d = (c, 3), q(0), COND(d = q(0), (c, 3), COND(fst(d) ∈ {c} ∪ V, «left map»(d), τ(d))))"},
			{Name: "joined walk", Text: "λi:num. " +
				"    COND(i = 0, (c, 0), COND(i ≤ l, p(i), COND(i = l + 1, (c, 2), q(i - (l + 1)))))"},
			{Name: "pivot labels", Text: "λk:num. λj:num. λi:num. " +
				"    COND(i = 0, x(0), COND(i = 1, k, COND(i = 2, x(l + 1), COND(i = 3, j, 0))))"},
			{Name: "left value", Text: "λk:num. " +
				"    disk_boundary_value(V, σ, 1 + l, p, h, f, λi:num. COND(i = 0, k, x(i)))"},
			{Name: "right value", Text: "λj:num. " +
				"    disk_boundary_value(W, τ, 1 + r, q, h, f, λi:num. COND(i = 0, j, x(l + 1 + i)))"},
		},
	}, pivotDiskValueSections),
})}

func pivotDiskValueSections(ctx *Script, headline string) *GoalStackNode {
	// The left join: splicing the left disk at port 1 of the pivot sums over the
	// label k of that joint, the pivot reading x(0), k, x(l + 1) and x(l + 2).
	leftJoinValue := ctx.Lemma(Statement{
		Binders: "∀c l h:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → prod(num, num)). " +
			"∀f:(num → (num → num) → int). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, 1 + l, p)",
			"injective_on({i:num | i < 1 + l}, p)",
			"port_boundary(1 + l, p) ⊆ port_open(V, σ)",
			"c ∉ V",
			"∀i:num. i < 1 + l + 2 ⇒ x(i) < 2 ^ h",
		},
		Conclusion: "disk_boundary_value({c} ∪ V, «left map», 1 + l + 2, «left walk», h, f, x) = " +
			"Σ_{k<2 ^ h} f(c, «left join labels»(k)) * «left value»(k)",
		Abbrev: Abbrev{
			{Name: "left join labels", Text: "λk:num. λi:num. " +
				"    COND(i = 0, x(0), COND(i = 1, k, COND(i = 2, x(l + 1), COND(i = 3, x(l + 2), 0))))"},
			{Name: "spliced pivot labels", Text: "λk:num. λi:num. " +
				"    COND(i = 1, k, x(COND(i < 1, i, i - 1 + l)))"},
		},
	},
		func(
			a *Argument,
			c, l, h *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Prod[Nat, Nat]],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Nat, Nat],
			leftMap, leftDisk, leftInjective, leftOpen, pivotOffLeft, small Fact,
		) {
			identity := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d")
			pivotWalk := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (c, i)")
			pivotVertex := a.TermAs[Set[Nat]]("{c}")
			four := a.TermAs[Nat]("4")
			pivot := a.Have(
				"the pivot c with its four ports is a disk",
				"port_map_on({c}, λd:prod(num, num). d) ∧ "+
					"port_disk({c}, λd:prod(num, num). d, 4, λi:num. (c, i)) ∧ "+
					"injective_on({i:num | i < 4}, λi:num. (c, i)) ∧ "+
					"port_boundary(4, λi:num. (c, i)) ⊆ port_open({c}, λd:prod(num, num). d)",
				By(OneVertexDisk.At(c, four)))
			separate := a.Have(
				"the pivot is no vertex of the left disk",
				"{c} ∩ V = ∅",
				BySets(pivotOffLeft))
			spliced := a.Have(
				"splicing the left disk at port 1 of the pivot sums over the label k of the joint",
				"disk_boundary_value({c} ∪ V, «left map», 1 + l + 2, «left walk», h, f, x) = "+
					"Σ_{k<2 ^ h} disk_boundary_value({c}, λd:prod(num, num). d, 4, λi:num. (c, i), h, f, «spliced pivot labels»(k)) * "+
					"disk_boundary_value(V, σ, 1 + l, p, h, f, λi:num. COND(i = 0, k, x(1 + (i - 1))))",
				By(
					separate,
					pivot,
					leftMap,
					leftDisk,
					leftInjective,
					leftOpen,
					DiskBoundaryValueSplice.At(
						pivotVertex,
						V,
						identity,
						σ,
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("2"),
						l,
						h,
						pivotWalk,
						p,
						f,
						x)))
			outerPorts := a.Have(
				"ports 0, l + 1 and l + 2 of the left join carry labels of x below 2^h",
				"x(0) < 2 ^ h ∧ x(l + 1) < 2 ^ h ∧ x(l + 2) < 2 ^ h",
				ByArith(
					small.At(a.TermAs[Nat]("0")),
					small.At(a.TermAs[Nat]("l + 1")),
					small.At(a.TermAs[Nat]("l + 2"))))
			termwise := a.Have(
				"at each label k of the joint, the pivot reads x(0), "+
					"k, x(l + 1), x(l + 2) and the left disk reads k and x",
				Statement{
					Binders: "∀k:num.",
					Hypotheses: []string{
						"k < 2 ^ h",
					},
					Conclusion: "disk_boundary_value({c}, " +
						"    λd:prod(num, num). d, " +
						"    4, " +
						"    λi:num. (c, i), " +
						"    h, " +
						"    f, " +
						"    «spliced pivot labels»(k)) * " +
						"disk_boundary_value(V, σ, 1 + l, p, h, f, λi:num. COND(i = 0, k, x(1 + (i - 1)))) = " +
						"f(c, «left join labels»(k)) * «left value»(k)",
				},
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("k")
					label := sub.Assume()
					pivotPorts := sub.Have(
						"the pivot's four ports read x(0), k, x(l + 1) and x(l + 2)",
						"∀i:num. i < 4 ⇒ «spliced pivot labels»(k, i) = «left join labels»(k, i)",
						Derive(func(inner *Argument) {
							inner.FixAs[Nat]("i")
							port := inner.Assume()
							pastFirst := inner.Unless(
								inner.TermAs[Bool]("i = 0"),
								"port 0 reads x(0)",
								Given(func(b *Argument, first Fact) {
									b.Show(
										"both read x(0)",
										ByArith(first))
								}))
							pastSecond := inner.Unless(
								inner.TermAs[Bool]("i = 1"),
								"port 1 reads the joint label k",
								Given(func(b *Argument, second Fact) {
									b.Show(
										"both read k",
										ByArith(second))
								}))
							pastThird := inner.Unless(
								inner.TermAs[Bool]("i = 2"),
								"port 2 reads x(l + 1)",
								Given(func(b *Argument, third Fact) {
									b.Show(
										"both read x(l + 1)",
										ByArith(third))
								}))
							fourth := inner.Have(
								"so i is port 3",
								"i = 3",
								ByArith(pastFirst, pastSecond, pastThird, port))
							inner.Show(
								"port 3 reads x(l + 2)",
								ByArith(fourth))
						}))
					leftPorts := sub.Have(
						"the left disk reads k at its joint and x elsewhere",
						"∀i:num. i < 1 + l ⇒ COND(i = 0, k, x(1 + (i - 1))) = COND(i = 0, k, x(i))",
						Derive(func(inner *Argument) {
							inner.FixAs[Nat]("i")
							inner.Assume()
							pastJoint := inner.Unless(
								inner.TermAs[Bool]("i = 0"),
								"the joint reads k",
								Given(func(b *Argument, joint Fact) {
									b.Show(
										"both read k",
										ByArith(joint))
								}))
							inner.Show(
								"past the joint 1 + (i - 1) is i",
								ByArith(pastJoint))
						}))
					pivotValue := sub.Have(
						"so the pivot's value is its value at x(0), k, x(l + 1), x(l + 2)",
						"disk_boundary_value({c}, "+
							"    λd:prod(num, num). d, "+
							"    4, "+
							"    λi:num. (c, i), "+
							"    h, "+
							"    f, "+
							"    «spliced pivot labels»(k)) = "+
							"disk_boundary_value({c}, λd:prod(num, num). d, 4, λi:num. (c, i), h, f, «left join labels»(k))",
						By(
							pivotPorts,
							DiskBoundaryValueCongruence.At(
								pivotVertex,
								identity,
								four,
								h,
								pivotWalk,
								f,
								f,
								sub.TermAs[Fun[Nat, Nat]]("«spliced pivot labels»(k)"),
								sub.TermAs[Fun[Nat, Nat]]("«left join labels»(k)"))))
					leftValue := sub.Have(
						"and the left disk's value is its value at k and x",
						"disk_boundary_value(V, σ, 1 + l, p, h, f, λi:num. COND(i = 0, k, x(1 + (i - 1)))) = "+
							"«left value»(k)",
						By(
							leftPorts,
							DiskBoundaryValueCongruence.At(
								V,
								σ,
								sub.TermAs[Nat]("1 + l"),
								h,
								p,
								f,
								f,
								sub.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, k, x(1 + (i - 1)))"),
								sub.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, k, x(i))"))))
					pivotSmall := sub.Have(
						"the pivot's labels are below 2^h",
						"∀i:num. i < 4 ⇒ «left join labels»(k, i) < 2 ^ h",
						Derive(func(inner *Argument) {
							inner.FixAs[Nat]("i")
							inner.Assume()
							inner.Show(
								"k and the outer labels are below 2^h",
								ByArith(label, outerPorts))
						}))
					padded := sub.Have(
						"padding the pivot's labels by zero past port 3 changes nothing",
						"(λi:num. COND(i < 4, «left join labels»(k, i), 0)) = «left join labels»(k)",
						Funext(),
						sub.ForEach(func(i *Expr[Nat]) Action { return ByArith() }))
					oneVertex := sub.Have(
						"the pivot is a one-vertex disk, so its value is its weight at its labels",
						"disk_boundary_value({c}, "+
							"    λd:prod(num, num). d, "+
							"    4, "+
							"    λi:num. (c, i), "+
							"    h, "+
							"    f, "+
							"    «left join labels»(k)) = "+
							"f(c, λi:num. COND(i < 4, «left join labels»(k, i), 0))",
						By(
							pivotSmall,
							OneVertexDiskValue.At(c, four, h, f, sub.TermAs[Fun[Nat, Nat]]("«left join labels»(k)"))))
					sub.Show(
						"so the term at k is the pivot's weight times the left disk's value",
						By(padded, leftValue, oneVertex, pivotValue))
				}))
			sums := a.Have(
				"hence the sums over k agree",
				"Σ_{k<2 ^ h} disk_boundary_value({c}, λd:prod(num, num). d, 4, λi:num. (c, i), h, f, «spliced pivot labels»(k)) * "+
					"disk_boundary_value(V, σ, 1 + l, p, h, f, λi:num. COND(i = 0, k, x(1 + (i - 1)))) = "+
					"Σ_{k<2 ^ h} f(c, «left join labels»(k)) * «left value»(k)",
				BySets(
					termwise,
					int_sum.Congruence.At(
						a.TermAs[Set[Nat]]("{k:num | k < 2 ^ h}"),
						a.TermAs[Fun[Nat, Int]](
							"λk:num. "+
								"    disk_boundary_value({c}, "+
								"        λd:prod(num, num). d, "+
								"        4, "+
								"        λi:num. (c, i), "+
								"        h, "+
								"        f, "+
								"        «spliced pivot labels»(k)) * "+
								"    disk_boundary_value(V, σ, 1 + l, p, h, f, λi:num. COND(i = 0, k, x(1 + (i - 1))))"),
						a.TermAs[Fun[Nat, Int]](
							"λk:num. f(c, «left join labels»(k)) * «left value»(k)"))))
			a.Show(
				"so the left join's value is the sum over the joint "+
					"label of the pivot's weight times the left value",
				By(spliced, sums))
		})

	// The whole join: splicing the right disk at port l + 2 of the left join,
	// which is port 3 of the pivot, sums over the label j of that joint.
	joinedValue := ctx.Lemma(Statement{
		Binders: "∀c l r h:num. " +
			"∀V W:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀p q:(num → prod(num, num)). " +
			"∀f:(num → (num → num) → int). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, 1 + l, p)",
			"injective_on({i:num | i < 1 + l}, p)",
			"port_boundary(1 + l, p) ⊆ port_open(V, σ)",
			"port_map_on(W, τ)",
			"port_disk(W, τ, 1 + r, q)",
			"injective_on({i:num | i < 1 + r}, q)",
			"port_boundary(1 + r, q) ⊆ port_open(W, τ)",
			"V ∩ W = ∅",
			"c ∉ V",
			"c ∉ W",
		},
		Conclusion: "disk_boundary_value({c} ∪ V ∪ W, «joined map», l + r + 2, «joined walk», h, f, x) = " +
			"Σ_{j<2 ^ h} disk_boundary_value({c} ∪ V, «left map», 1 + l + 2, «left walk», h, f, λi:num. COND(i = l + 2, j, x(i))) * " +
			"«right value»(j)",
		Abbrev: Abbrev{
			{Name: "spliced map", Text: "λd:prod(num, num). " +
				"    COND(d = «left walk»(l + 2), " +
				"        q(0), " +
				"        COND(d = q(0), «left walk»(l + 2), COND(fst(d) ∈ {c} ∪ V, «left map»(d), τ(d))))"},
			{Name: "spliced walk", Text: "λi:num. " +
				"    COND(i < l + 2, " +
				"        «left walk»(i), " +
				"        COND(i < l + 2 + r, q(1 + (i - (l + 2))), «left walk»(1 + (i - r))))"},
		},
	},
		func(
			a *Argument,
			c, l, r, h *Expr[Nat],
			V, W *Expr[Set[Nat]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q *Arrow[Nat, Prod[Nat, Nat]],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Nat, Nat],
			leftMap, leftDisk, leftInjective, leftOpen, rightMap, rightDisk, rightInjective, rightOpen Fact,
			apart, pivotOffLeft, pivotOffRight Fact,
		) {
			leftJoinMap := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«left map»")
			leftJoinWalk := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«left walk»")
			joinedVertices := a.TermAs[Set[Nat]]("{c} ∪ V ∪ W")
			pivot := a.Have(
				"the pivot c with its four ports is a disk",
				"port_map_on({c}, λd:prod(num, num). d) ∧ "+
					"port_disk({c}, λd:prod(num, num). d, 4, λi:num. (c, i)) ∧ "+
					"injective_on({i:num | i < 4}, λi:num. (c, i)) ∧ "+
					"port_boundary(4, λi:num. (c, i)) ⊆ port_open({c}, λd:prod(num, num). d)",
				By(OneVertexDisk.At(c, a.TermAs[Nat]("4"))))
			separate := a.Have(
				"the pivot, the left disk and the right disk are pairwise disjoint",
				"{c} ∩ V = ∅ ∧ ({c} ∪ V) ∩ W = ∅",
				BySets(apart, pivotOffLeft, pivotOffRight))
			leftJoin := a.Have(
				"splicing the left disk at port 1 of the pivot gives a disk with 1 + l + 2 ports",
				"port_map_on({c} ∪ V, «left map») ∧ "+
					"port_disk({c} ∪ V, «left map», 1 + l + 2, «left walk») ∧ "+
					"injective_on({i:num | i < 1 + l + 2}, «left walk») ∧ "+
					"port_boundary(1 + l + 2, «left walk») ⊆ port_open({c} ∪ V, «left map»)",
				By(
					separate,
					pivot,
					leftMap,
					leftDisk,
					leftInjective,
					leftOpen,
					PortDiskSplice.At(
						a.TermAs[Set[Nat]]("{c}"),
						V,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d"),
						σ,
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("2"),
						l,
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (c, i)"),
						p)))
			lengths := a.Have(
				"the left join has l + 2 + 1 + 0 ports, and the joined disk l + 2 + r + 0",
				"l + 2 + 1 + 0 = 1 + l + 2 ∧ l + 2 + r + 0 = l + r + 2",
				ByArith())
			leftJoinAtJoint := a.Have(
				"so the left join is a disk split at its port l + 2",
				"port_map_on({c} ∪ V, «left map») ∧ "+
					"port_disk({c} ∪ V, «left map», l + 2 + 1 + 0, «left walk») ∧ "+
					"injective_on({i:num | i < l + 2 + 1 + 0}, «left walk») ∧ "+
					"port_boundary(l + 2 + 1 + 0, «left walk») ⊆ port_open({c} ∪ V, «left map»)",
				By(lengths, leftJoin))
			spliced := a.Have(
				"splicing the right disk at port l + 2 of the left join sums over the label j of that joint",
				"disk_boundary_value({c} ∪ V ∪ W, «spliced map», l + 2 + r + 0, «spliced walk», h, f, x) = "+
					"Σ_{j<2 ^ h} disk_boundary_value({c} ∪ V, «left map», l + 2 + 1 + 0, «left walk», h, f, λi:num. COND(i = l + 2, j, x(COND(i < l + 2, i, i - 1 + r)))) * "+
					"disk_boundary_value(W, τ, 1 + r, q, h, f, λi:num. COND(i = 0, j, x(l + 2 + (i - 1))))",
				By(
					separate,
					leftJoinAtJoint,
					rightMap,
					rightDisk,
					rightInjective,
					rightOpen,
					DiskBoundaryValueSplice.At(
						a.TermAs[Set[Nat]]("{c} ∪ V"),
						W,
						leftJoinMap,
						τ,
						a.TermAs[Nat]("l + 2"),
						a.TermAs[Nat]("0"),
						r,
						h,
						leftJoinWalk,
						q,
						f,
						x)))
			jointPort := a.Have(
				"port l + 2 of the left join is port 3 of the pivot",
				"«left walk»(l + 2) = (c, 3)",
				ByArith())
			joinedMap := a.Have(
				"so the spliced map is the joined map",
				"«spliced map» = «joined map»",
				Funext(),
				a.ForEach(func(d *Expr[Prod[Nat, Nat]]) Action { return By(jointPort) }))
			sameMap := a.Have(
				"the spliced disk has the joined map and l + r + 2 ports",
				"disk_boundary_value({c} ∪ V ∪ W, «joined map», l + r + 2, «spliced walk», h, f, x) = "+
					"disk_boundary_value({c} ∪ V ∪ W, «spliced map», l + 2 + r + 0, «spliced walk», h, f, x)",
				By(joinedMap, lengths))
			sameWalk := a.Have(
				"and its walk is the joined walk on those ports",
				"disk_boundary_value({c} ∪ V ∪ W, «joined map», l + r + 2, «spliced walk», h, f, x) = "+
					"disk_boundary_value({c} ∪ V ∪ W, «joined map», l + r + 2, «joined walk», h, f, x)",
				By(
					At(PivotJoinedWalk, c, l, r, p, q),
					At(
						DiskBoundaryValueWalkCongruence,
						joinedVertices,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«joined map»"),
						a.TermAs[Nat]("l + r + 2"),
						h,
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«spliced walk»"),
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«joined walk»"),
						f,
						x)))
			termwise := a.Have(
				"at each label j of the joint, the left join reads x "+
					"with j at port l + 2, and the right disk reads j and x",
				"∀j:num. "+
					"    disk_boundary_value({c} ∪ V, "+
					"        «left map», "+
					"        l + 2 + 1 + 0, "+
					"        «left walk», "+
					"        h, "+
					"        f, "+
					"        λi:num. COND(i = l + 2, j, x(COND(i < l + 2, i, i - 1 + r)))) * "+
					"    disk_boundary_value(W, τ, 1 + r, q, h, f, λi:num. COND(i = 0, j, x(l + 2 + (i - 1)))) = "+
					"    disk_boundary_value({c} ∪ V, "+
					"        «left map», "+
					"        1 + l + 2, "+
					"        «left walk», "+
					"        h, "+
					"        f, "+
					"        λi:num. COND(i = l + 2, j, x(i))) * "+
					"    «right value»(j)",
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("j")
					leftPorts := sub.Have(
						"the left join reads j at port l + 2 and x below it",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < l + 2 + 1 + 0",
							},
							Conclusion: "COND(i = l + 2, j, x(COND(i < l + 2, i, i - 1 + r))) = COND(i = l + 2, j, x(i))",
						},
						Derive(func(inner *Argument) {
							inner.FixAs[Nat]("i")
							port := inner.Assume()
							pastJoint := inner.Unless(
								inner.TermAs[Bool]("i = l + 2"),
								"port l + 2 reads j",
								Given(func(b *Argument, joint Fact) {
									b.Show(
										"both read j",
										ByArith(joint))
								}))
							inner.Show(
								"below port l + 2 both read x(i)",
								ByArith(port, pastJoint))
						}))
					rightPorts := sub.Have(
						"the right disk reads j at its joint and x past the left join",
						"∀i:num. i < 1 + r ⇒ COND(i = 0, j, x(l + 2 + (i - 1))) = COND(i = 0, j, x(l + 1 + i))",
						Derive(func(inner *Argument) {
							inner.FixAs[Nat]("i")
							port := inner.Assume()
							pastJoint := inner.Unless(
								inner.TermAs[Bool]("i = 0"),
								"the joint reads j",
								Given(func(b *Argument, joint Fact) {
									b.Show(
										"both read j",
										ByArith(joint))
								}))
							inner.Show(
								"past the joint l + 2 + (i - 1) is l + 1 + i",
								ByArith(port, pastJoint))
						}))
					leftValue := sub.Have(
						"so the left join's value is its value at j and x",
						"disk_boundary_value({c} ∪ V, "+
							"    «left map», "+
							"    l + 2 + 1 + 0, "+
							"    «left walk», "+
							"    h, "+
							"    f, "+
							"    λi:num. COND(i = l + 2, j, x(COND(i < l + 2, i, i - 1 + r)))) = "+
							"disk_boundary_value({c} ∪ V, "+
							"    «left map», "+
							"    l + 2 + 1 + 0, "+
							"    «left walk», "+
							"    h, "+
							"    f, "+
							"    λi:num. COND(i = l + 2, j, x(i)))",
						By(
							leftPorts,
							DiskBoundaryValueCongruence.At(
								sub.TermAs[Set[Nat]]("{c} ∪ V"),
								leftJoinMap,
								sub.TermAs[Nat]("l + 2 + 1 + 0"),
								h,
								leftJoinWalk,
								f,
								f,
								sub.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = l + 2, j, x(COND(i < l + 2, i, i - 1 + r)))"),
								sub.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = l + 2, j, x(i))"))))
					rightValue := sub.Have(
						"and the right disk's value is its value at j and x",
						"disk_boundary_value(W, τ, 1 + r, q, h, f, λi:num. COND(i = 0, j, x(l + 2 + (i - 1)))) = "+
							"«right value»(j)",
						By(
							rightPorts,
							DiskBoundaryValueCongruence.At(
								W,
								τ,
								sub.TermAs[Nat]("1 + r"),
								h,
								q,
								f,
								f,
								sub.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, j, x(l + 2 + (i - 1)))"),
								sub.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, j, x(l + 1 + i))"))))
					sub.Show(
						"so the terms at j agree",
						By(rightValue, leftValue, lengths))
				}))
			sums := a.Have(
				"hence the sums over j agree",
				"Σ_{j<2 ^ h} disk_boundary_value({c} ∪ V, «left map», l + 2 + 1 + 0, «left walk», h, f, λi:num. COND(i = l + 2, j, x(COND(i < l + 2, i, i - 1 + r)))) * "+
					"disk_boundary_value(W, τ, 1 + r, q, h, f, λi:num. COND(i = 0, j, x(l + 2 + (i - 1)))) = "+
					"Σ_{j<2 ^ h} disk_boundary_value({c} ∪ V, «left map», 1 + l + 2, «left walk», h, f, λi:num. COND(i = l + 2, j, x(i))) * "+
					"«right value»(j)",
				By(
					termwise,
					int_sum.Congruence.At(
						a.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}"),
						a.TermAs[Fun[Nat, Int]](
							"λj:num. "+
								"    disk_boundary_value({c} ∪ V, "+
								"        «left map», "+
								"        l + 2 + 1 + 0, "+
								"        «left walk», "+
								"        h, "+
								"        f, "+
								"        λi:num. COND(i = l + 2, j, x(COND(i < l + 2, i, i - 1 + r)))) * "+
								"    disk_boundary_value(W, τ, 1 + r, q, h, f, λi:num. COND(i = 0, j, x(l + 2 + (i - 1))))"),
						a.TermAs[Fun[Nat, Int]](
							"λj:num. "+
								"    disk_boundary_value({c} ∪ V, "+
								"        «left map», "+
								"        1 + l + 2, "+
								"        «left walk», "+
								"        h, "+
								"        f, "+
								"        λi:num. COND(i = l + 2, j, x(i))) * "+
								"    «right value»(j)"))))
			a.Show(
				"so the joined disk's value is the sum over j of the left join's value times the right disk's",
				By(sums, sameWalk, sameMap, spliced))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		c, l, r, h *Expr[Nat],
		V, W *Expr[Set[Nat]],
		σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q *Arrow[Nat, Prod[Nat, Nat]],
		f *Arrow2[Nat, Fun[Nat, Nat], Int],
		x *Arrow[Nat, Nat],
		leftMap, leftDisk, leftInjective, leftOpen, rightMap, rightDisk, rightInjective, rightOpen Fact,
		apart, pivotOffLeft, pivotOffRight, small Fact,
	) {
		joined := a.Have(
			"splicing the right disk at port 3 of the pivot sums over the label j of that joint",
			"disk_boundary_value({c} ∪ V ∪ W, «joined map», l + r + 2, «joined walk», h, f, x) = "+
				"Σ_{j<2 ^ h} disk_boundary_value({c} ∪ V, «left map», 1 + l + 2, «left walk», h, f, λi:num. COND(i = l + 2, j, x(i))) * "+
				"«right value»(j)",
			By(
				leftMap,
				leftDisk,
				leftInjective,
				leftOpen,
				rightMap,
				rightDisk,
				rightInjective,
				rightOpen,
				apart,
				pivotOffLeft,
				pivotOffRight,
				At(joinedValue, c, l, r, h, V, W, σ, τ, p, q, f, x)))
		leftJoin := a.Have(
			"at each label j of that joint, splicing the left "+
				"disk at port 1 sums over the label k of the left joint",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < 2 ^ h",
				},
				Conclusion: "disk_boundary_value({c} ∪ V, " +
					"    «left map», " +
					"    1 + l + 2, " +
					"    «left walk», " +
					"    h, " +
					"    f, " +
					"    λi:num. COND(i = l + 2, j, x(i))) = " +
					"Σ_{k<2 ^ h} f(c, «pivot labels»(k, j)) * «left value»(k)",
			},
			Derive(func(sub *Argument) {
				sub.FixAs[Nat]("j")
				label := sub.Assume()
				relabelled := sub.Have(
					"with j at port l + 2, the labels of the left join stay below 2^h",
					"∀i:num. i < 1 + l + 2 ⇒ COND(i = l + 2, j, x(i)) < 2 ^ h",
					Derive(func(inner *Argument) {
						i := inner.FixAs[Nat]("i")
						port := inner.Assume()
						pastJoint := inner.Unless(
							inner.TermAs[Bool]("i = l + 2"),
							"port l + 2 carries j",
							Given(func(b *Argument, joint Fact) {
								b.Show(
									"j is below 2^h",
									By(joint, label))
							}))
						onJoined := inner.Have(
							"any other port of the left join is a port of the joined disk",
							"i < l + r + 2",
							ByArith(pastJoint, port))
						inner.Show(
							"which carries a label of x below 2^h",
							By(pastJoint, onJoined, small.At(i)))
					}))
				outerLabels := sub.Have(
					"with j at port l + 2, the pivot's outer ports still read x(0) and x(l + 1)",
					"COND(0 = l + 2, j, x(0)) = x(0) ∧ "+
						"COND(l + 1 = l + 2, j, x(l + 1)) = x(l + 1) ∧ "+
						"COND(l + 2 = l + 2, j, x(l + 2)) = j",
					ByArith())
				spliced := sub.Have(
					"splicing the left disk at port 1 sums over the label k of that joint",
					"disk_boundary_value({c} ∪ V, "+
						"    «left map», "+
						"    1 + l + 2, "+
						"    «left walk», "+
						"    h, "+
						"    f, "+
						"    λi:num. COND(i = l + 2, j, x(i))) = "+
						"Σ_{k<2 ^ h} f(c, λi:num. COND(i = 0, COND(0 = l + 2, j, x(0)), COND(i = 1, k, COND(i = 2, COND(l + 1 = l + 2, j, x(l + 1)), COND(i = 3, COND(l + 2 = l + 2, j, x(l + 2)), 0))))) * "+
						"disk_boundary_value(V, σ, 1 + l, p, h, f, λi:num. COND(i = 0, k, COND(i = l + 2, j, x(i))))",
					By(
						relabelled,
						leftMap,
						leftDisk,
						leftInjective,
						leftOpen,
						pivotOffLeft,
						At(
							leftJoinValue, c, l, h, V, σ, p, f, sub.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = l + 2, j, x(i))"))))
				leftLabels := sub.Have(
					"the left disk never reads port l + 2, so it reads k and x",
					"∀k:num. "+
						"    disk_boundary_value(V, "+
						"        σ, "+
						"        1 + l, "+
						"        p, "+
						"        h, "+
						"        f, "+
						"        λi:num. COND(i = 0, k, COND(i = l + 2, j, x(i)))) = "+
						"    «left value»(k)",
					Derive(func(inner *Argument) {
						inner.FixAs[Nat]("k")
						below := inner.Have(
							"below 1 + l no index is l + 2",
							"∀i:num. i < 1 + l ⇒ COND(i = 0, k, COND(i = l + 2, j, x(i))) = COND(i = 0, k, x(i))",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								port := d.Assume()
								d.Show(
									"i is below l + 2",
									ByArith(port))
							}))
						inner.Show(
							"so the two values agree",
							By(
								below,
								DiskBoundaryValueCongruence.At(
									V,
									σ,
									inner.TermAs[Nat]("1 + l"),
									h,
									p,
									f,
									f,
									inner.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, k, COND(i = l + 2, j, x(i)))"),
									inner.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, k, x(i))"))))
					}))
				termwise := sub.Have(
					"so each term of the sum over k is the pivot's weight at x(0), k, x(l + 1), j times the left value",
					"∀k:num. "+
						"    f(c, "+
						"        λi:num. "+
						"            COND(i = 0, "+
						"                COND(0 = l + 2, j, x(0)), "+
						"                COND(i = 1, "+
						"                    k, "+
						"                    COND(i = 2, "+
						"                        COND(l + 1 = l + 2, j, x(l + 1)), "+
						"                        COND(i = 3, COND(l + 2 = l + 2, j, x(l + 2)), 0))))) * "+
						"    disk_boundary_value(V, "+
						"        σ, "+
						"        1 + l, "+
						"        p, "+
						"        h, "+
						"        f, "+
						"        λi:num. COND(i = 0, k, COND(i = l + 2, j, x(i)))) = "+
						"    f(c, «pivot labels»(k, j)) * «left value»(k)",
					sub.ForEach(func(k *Expr[Nat]) Action { return By(leftLabels.At(k), outerLabels) }))
				sums := sub.Have(
					"hence the sums over k agree",
					"Σ_{k<2 ^ h} f(c, λi:num. COND(i = 0, COND(0 = l + 2, j, x(0)), COND(i = 1, k, COND(i = 2, COND(l + 1 = l + 2, j, x(l + 1)), COND(i = 3, COND(l + 2 = l + 2, j, x(l + 2)), 0))))) * "+
						"disk_boundary_value(V, σ, 1 + l, p, h, f, λi:num. COND(i = 0, k, COND(i = l + 2, j, x(i)))) = "+
						"Σ_{k<2 ^ h} f(c, «pivot labels»(k, j)) * «left value»(k)",
					By(
						termwise,
						int_sum.Congruence.At(
							sub.TermAs[Set[Nat]]("{k:num | k < 2 ^ h}"),
							sub.TermAs[Fun[Nat, Int]](
								"λk:num. "+
									"    f(c, "+
									"        λi:num. "+
									"            COND(i = 0, "+
									"                COND(0 = l + 2, j, x(0)), "+
									"                COND(i = 1, "+
									"                    k, "+
									"                    COND(i = 2, "+
									"                        COND(l + 1 = l + 2, j, x(l + 1)), "+
									"                        COND(i = 3, COND(l + 2 = l + 2, j, x(l + 2)), 0))))) * "+
									"    disk_boundary_value(V, σ, 1 + l, p, h, f, λi:num. COND(i = 0, k, COND(i = l + 2, j, x(i))))"),
							sub.TermAs[Fun[Nat, Int]](
								"λk:num. f(c, «pivot labels»(k, j)) * «left value»(k)"))))
				sub.Show(
					"so the left join's value at j is the sum over k",
					By(spliced, sums))
			}))
		termwise := a.Have(
			"so each term of the sum over j is the sum over k times the right value",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < 2 ^ h",
				},
				Conclusion: "disk_boundary_value({c} ∪ V, " +
					"    «left map», " +
					"    1 + l + 2, " +
					"    «left walk», " +
					"    h, " +
					"    f, " +
					"    λi:num. COND(i = l + 2, j, x(i))) * " +
					"«right value»(j) = " +
					"(Σ_{k<2 ^ h} f(c, «pivot labels»(k, j)) * «left value»(k)) * «right value»(j)",
			},
			Derive(func(sub *Argument) {
				j := sub.FixAs[Nat]("j")
				label := sub.Assume()
				sub.Show(
					"by the left join's value at j",
					By(label, leftJoin.At(j)))
			}))
		sums := a.Have(
			"hence the sums over j agree",
			"Σ_{j<2 ^ h} disk_boundary_value({c} ∪ V, «left map», 1 + l + 2, «left walk», h, f, λi:num. COND(i = l + 2, j, x(i))) * "+
				"«right value»(j) = "+
				"Σ_{j<2 ^ h} (Σ_{k<2 ^ h} f(c, «pivot labels»(k, j)) * «left value»(k)) * «right value»(j)",
			BySets(
				termwise,
				int_sum.Congruence.At(
					a.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}"),
					a.TermAs[Fun[Nat, Int]](
						"λj:num. "+
							"    disk_boundary_value({c} ∪ V, "+
							"        «left map», "+
							"        1 + l + 2, "+
							"        «left walk», "+
							"        h, "+
							"        f, "+
							"        λi:num. COND(i = l + 2, j, x(i))) * "+
							"    «right value»(j)"),
					a.TermAs[Fun[Nat, Int]](
						"λj:num. (Σ_{k<2 ^ h} f(c, «pivot labels»(k, j)) * «left value»(k)) * «right value»(j)"))))
		a.Show(
			"so the joined disk's value is the double sum",
			By(sums, joined))
	})
}

// AdapterDiskJoin — a two-port adapter vertex v off a disk, its port 1 sewn to
// the disk's port 0, makes a disk with the same number of ports under the adapter
// map, marked by the adapter walk: port 0 of v, then the disk's ports after its
// first. Splice the disk into the adapter at port 1 and read the spliced map and
// walk as the adapter's.
var AdapterDiskJoin = adapterDiskJoinThm{family.Add(registry.ProofEntry{
	Name: "AdapterDiskJoin",
	Key:  "prop_42776990b6affae9",
	Build: family.Theorem(Statement{
		Binders: "∀v m:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, 1 + m, p)",
			"injective_on({i:num | i < 1 + m}, p)",
			"port_boundary(1 + m, p) ⊆ port_open(V, σ)",
			"v ∉ V",
		},
		Conclusion: "port_map_on({v} ∪ V, «adapter map») ∧ " +
			"port_disk({v} ∪ V, «adapter map», 1 + m, «adapter walk») ∧ " +
			"injective_on({i:num | i < 1 + m}, «adapter walk») ∧ " +
			"port_boundary(1 + m, «adapter walk») ⊆ port_open({v} ∪ V, «adapter map»)",
		Abbrev: Abbrev{
			{Name: "adapter map", Text: "λd:prod(num, num). " +
				"    COND(d = (v, 1), p(0), COND(d = p(0), (v, 1), COND(fst(d) = v, d, σ(d))))"},
			{Name: "adapter walk", Text: "λi:num. COND(i = 0, (v, 0), p(i))"},
			{Name: "spliced map", Text: "λd:prod(num, num). " +
				"    COND(d = (v, 1), " +
				"        p(0), " +
				"        COND(d = p(0), (v, 1), COND(fst(d) ∈ {v}, (λd:prod(num, num). d)(d), σ(d))))"},
			{Name: "spliced walk", Text: "λi:num. " +
				"    COND(i < 1, (v, i), COND(i < 1 + m, p(1 + (i - 1)), (v, 1 + (i - m))))"},
		},
	},
		func(
			a *Argument,
			v, m *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Prod[Nat, Nat]],
			diskMap, disk, injective, open, fresh Fact,
		) {
			adapter := a.Have(
				"the adapter v with its two ports is a disk",
				"port_map_on({v}, λd:prod(num, num). d) ∧ "+
					"port_disk({v}, λd:prod(num, num). d, 2, λi:num. (v, i)) ∧ "+
					"injective_on({i:num | i < 2}, λi:num. (v, i)) ∧ "+
					"port_boundary(2, λi:num. (v, i)) ⊆ port_open({v}, λd:prod(num, num). d)",
				By(OneVertexDisk.At(v, a.TermAs[Nat]("2"))))
			separate := a.Have(
				"the adapter is no vertex of the disk",
				"{v} ∩ V = ∅",
				BySets(fresh))
			spliced := a.Have(
				"splicing the disk at port 1 of the adapter gives a disk with 1 + m + 0 ports",
				"port_map_on({v} ∪ V, «spliced map») ∧ "+
					"port_disk({v} ∪ V, «spliced map», 1 + m + 0, «spliced walk») ∧ "+
					"injective_on({i:num | i < 1 + m + 0}, «spliced walk») ∧ "+
					"port_boundary(1 + m + 0, «spliced walk») ⊆ port_open({v} ∪ V, «spliced map»)",
				By(
					diskMap,
					disk,
					injective,
					open,
					adapter,
					separate,
					PortDiskSplice.At(
						a.TermAs[Set[Nat]]("{v}"),
						V,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d"),
						σ,
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("0"),
						m,
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (v, i)"),
						p)))
			adapterMap := a.Have(
				"the spliced map is the adapter map, a dart at v being one whose vertex is v",
				"«spliced map» = «adapter map»",
				Funext(),
				a.ForEach(func(d *Expr[Prod[Nat, Nat]]) Action { return BySets() }))
			ports := a.Have(
				"the spliced disk has 1 + m ports",
				"1 + m + 0 = 1 + m",
				ByArith())
			underAdapterMap := a.Have(
				"so the spliced disk is a disk with 1 + m ports under the adapter map",
				"port_map_on({v} ∪ V, «adapter map») ∧ "+
					"port_disk({v} ∪ V, «adapter map», 1 + m, «spliced walk») ∧ "+
					"injective_on({i:num | i < 1 + m}, «spliced walk») ∧ "+
					"port_boundary(1 + m, «spliced walk») ⊆ port_open({v} ∪ V, «adapter map»)",
				By(adapterMap, ports, spliced))
			walks := a.Have(
				"the spliced walk is the adapter walk on the 1 + m ports",
				"∀i:num. i < 1 + m ⇒ «spliced walk»(i) = «adapter walk»(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					port := b.Assume()
					pastFirst := b.Unless(
						b.TermAs[Bool]("i = 0"),
						"port 0 is port 0 of the adapter",
						Given(func(side *Argument, first Fact) {
							side.Show(
								"both read (v, 0)",
								ByArith(port, first))
						}))
					b.Show(
						"past port 0 both read p(i)",
						ByArith(pastFirst, port))
				}))
			relabelled := a.Have(
				"so the adapter walk marks the same disk",
				"port_boundary(1 + m, «spliced walk») = port_boundary(1 + m, «adapter walk») ∧ "+
					"injective_on({i:num | i < 1 + m}, «adapter walk») ∧ "+
					"port_disk({v} ∪ V, «adapter map», 1 + m, «adapter walk»)",
				By(
					walks,
					underAdapterMap,
					PortDiskCongruence.At(
						a.TermAs[Set[Nat]]("{v} ∪ V"),
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«adapter map»"),
						a.TermAs[Nat]("1 + m"),
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«spliced walk»"),
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«adapter walk»"))))
			a.Show(
				"hence the adapter walk bounds a disk under the adapter map",
				By(underAdapterMap, relabelled))
		}),
})}

// AdapterDiskValue — the boundary value of a disk joined to a two-port adapter v
// whose table reads F at its two ports is F applied at the label x(0) of port 0
// to the disk's values with each label k at its port 0: splicing the disk at
// port 1 of the adapter sums over the label k of the joint, the adapter, a one-
// vertex disk, reads F(x(0), k), and the disk reads its own table away from v.
var AdapterDiskValue = adapterDiskValueThm{family.Add(registry.ProofEntry{
	Name: "AdapterDiskValue",
	Key:  "prop_ee29c4c36ae1a35e",
	Build: family.Theorem(Statement{
		Binders: "∀v m:num. " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → prod(num, num)). " +
			"∀h:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀F:(num → num → int). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, 1 + m, p)",
			"injective_on({i:num | i < 1 + m}, p)",
			"port_boundary(1 + m, p) ⊆ port_open(V, σ)",
			"v ∉ V",
			"∀i:num. i < 1 + m ⇒ x(i) < 2 ^ h",
		},
		Conclusion: "disk_boundary_value({v} ∪ V, " +
			"    «adapter map», " +
			"    1 + m, " +
			"    «adapter walk», " +
			"    h, " +
			"    «adapter tables», " +
			"    x) = " +
			"Σ_{k<2 ^ h} F(x(0), k) * disk_boundary_value(V, σ, 1 + m, p, h, f, λi:num. COND(i = 0, k, x(i)))",
		Abbrev: Abbrev{
			{Name: "adapter map", Text: "λd:prod(num, num). " +
				"    COND(d = (v, 1), p(0), COND(d = p(0), (v, 1), COND(fst(d) = v, d, σ(d))))"},
			{Name: "adapter walk", Text: "λi:num. COND(i = 0, (v, 0), p(i))"},
			{Name: "adapter tables", Text: "λu:num. λy:(num → num). COND(u = v, F(y(0), y(1)), f(u, y))"},
			{Name: "spliced map", Text: "λd:prod(num, num). " +
				"    COND(d = (v, 1), " +
				"        p(0), " +
				"        COND(d = p(0), (v, 1), COND(fst(d) ∈ {v}, (λd:prod(num, num). d)(d), σ(d))))"},
			{Name: "spliced walk", Text: "λi:num. " +
				"    COND(i < 1, (v, i), COND(i < 1 + m, p(1 + (i - 1)), (v, 1 + (i - m))))"},
			{Name: "adapter labels", Text: "λk:num. λi:num. COND(i = 1, k, x(COND(i < 1, i, i - 1 + m)))"},
			{Name: "disk labels", Text: "λk:num. λi:num. COND(i = 0, k, x(1 + (i - 1)))"},
		},
	},
		func(
			a *Argument,
			v, m *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Prod[Nat, Nat]],
			h *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			F *Arrow2[Nat, Nat, Int],
			x *Arrow[Nat, Nat],
			diskMap, disk, injective, open, fresh, small Fact,
		) {
			identity := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d")
			adapterWalk := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (v, i)")
			adapterVertex := a.TermAs[Set[Nat]]("{v}")
			tables := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«adapter tables»")
			two := a.TermAs[Nat]("2")
			adapter := a.Have(
				"the adapter v with its two ports is a disk",
				"port_map_on({v}, λd:prod(num, num). d) ∧ "+
					"port_disk({v}, λd:prod(num, num). d, 2, λi:num. (v, i)) ∧ "+
					"injective_on({i:num | i < 2}, λi:num. (v, i)) ∧ "+
					"port_boundary(2, λi:num. (v, i)) ⊆ port_open({v}, λd:prod(num, num). d)",
				By(OneVertexDisk.At(v, two)))
			separate := a.Have(
				"the adapter is no vertex of the disk",
				"{v} ∩ V = ∅",
				BySets(fresh))
			spliced := a.Have(
				"splicing the disk at port 1 of the adapter sums over the label k of the joint",
				"disk_boundary_value({v} ∪ V, "+
					"    «spliced map», "+
					"    1 + m + 0, "+
					"    «spliced walk», "+
					"    h, "+
					"    «adapter tables», "+
					"    x) = "+
					"Σ_{k<2 ^ h} disk_boundary_value({v}, λd:prod(num, num). d, 2, λi:num. (v, i), h, «adapter tables», «adapter labels»(k)) * "+
					"disk_boundary_value(V, σ, 1 + m, p, h, «adapter tables», «disk labels»(k))",
				By(
					adapter,
					separate,
					diskMap,
					disk,
					injective,
					open,
					DiskBoundaryValueSplice.At(
						adapterVertex,
						V,
						identity,
						σ,
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("0"),
						m,
						h,
						adapterWalk,
						p,
						tables,
						x)))
			adapterMap := a.Have(
				"the spliced map is the adapter map, a dart at v being one whose vertex is v",
				"«spliced map» = «adapter map» ∧ 1 + m + 0 = 1 + m",
				SplitConj(
					Case(
						"the two maps agree at each dart",
						Funext(),
						a.ForEach(func(d *Expr[Prod[Nat, Nat]]) Action { return BySets() })),
					Case(
						"the spliced disk has 1 + m ports",
						ByArith())))
			walks := a.Have(
				"the spliced walk is the adapter walk on the 1 + m ports",
				"∀i:num. i < 1 + m ⇒ «spliced walk»(i) = «adapter walk»(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					port := b.Assume()
					pastFirst := b.Unless(
						b.TermAs[Bool]("i = 0"),
						"port 0 is port 0 of the adapter",
						Given(func(side *Argument, first Fact) {
							side.Show(
								"both read (v, 0)",
								ByArith(port, first))
						}))
					b.Show(
						"past port 0 both read p(i)",
						ByArith(pastFirst, port))
				}))
			adapterWalkValue := a.Have(
				"so the value along the spliced walk is the value along the adapter walk",
				"disk_boundary_value({v} ∪ V, «adapter map», 1 + m, «spliced walk», h, «adapter tables», x) = "+
					"disk_boundary_value({v} ∪ V, «adapter map», 1 + m, «adapter walk», h, «adapter tables», x)",
				By(
					walks,
					DiskBoundaryValueWalkCongruence.At(
						a.TermAs[Set[Nat]]("{v} ∪ V"),
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«adapter map»"),
						a.TermAs[Nat]("1 + m"),
						h,
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«spliced walk»"),
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«adapter walk»"),
						tables,
						x)))
			termwise := a.Have(
				"at each label k of the joint, the adapter reads F(x(0), k) and the disk its own table",
				Statement{
					Binders: "∀k:num.",
					Hypotheses: []string{
						"k < 2 ^ h",
					},
					Conclusion: "disk_boundary_value({v}, " +
						"    λd:prod(num, num). d, " +
						"    2, " +
						"    λi:num. (v, i), " +
						"    h, " +
						"    «adapter tables», " +
						"    «adapter labels»(k)) = " +
						"F(x(0), k) ∧ " +
						"disk_boundary_value(V, σ, 1 + m, p, h, «adapter tables», «disk labels»(k)) = " +
						"disk_boundary_value(V, σ, 1 + m, p, h, f, λi:num. COND(i = 0, k, x(i)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					label := b.Assume()
					adapterPorts := b.Have(
						"the adapter's two ports read x(0) and k, both below 2^h",
						"∀i:num. i < 2 ⇒ «adapter labels»(k, i) < 2 ^ h",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							port := c.Assume()
							pastFirst := c.Assuming(
								c.TermAs[Bool]("i = 0"),
								"port 1 reads the joint label k",
								Given(func(side *Argument, second Fact) {
									side.Show(
										"k is below 2^h",
										ByArith(port, second, label))
								}))
							c.Show(
								"port 0 reads x(0)",
								ByArith(pastFirst, small.At(c.TermAs[Nat]("0"))))
						}))
					adapterValue := b.Have(
						"the adapter, a one-vertex disk, reads its table at x(0) and k",
						"disk_boundary_value({v}, "+
							"    λd:prod(num, num). d, "+
							"    2, "+
							"    λi:num. (v, i), "+
							"    h, "+
							"    «adapter tables», "+
							"    «adapter labels»(k)) = "+
							"«adapter tables»(v, λi:num. COND(i < 2, «adapter labels»(k, i), 0))",
						By(
							adapterPorts,
							OneVertexDiskValue.At(v, two, h, tables, b.TermAs[Fun[Nat, Nat]]("«adapter labels»(k)"))))
					diskPorts := b.Have(
						"the disk's table is f away from v, and its labels read k at the joint and x elsewhere",
						"(∀u:num. ∀z:(num → num). u ∈ V ⇒ «adapter tables»(u, z) = f(u, z)) ∧ "+
							"(∀i:num. i < 1 + m ⇒ «disk labels»(k, i) = COND(i = 0, k, x(i)))",
						SplitConj(
							Case(
								"v is no vertex of the disk",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("u")
									c.FixAs[Fun[Nat, Nat]]("z")
									inV := c.Assume()
									c.Show(
										"so u is not v",
										BySets(inV, fresh))
								})),
							Case(
								"past the joint 1 + (i - 1) is i",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("i")
									c.Assume()
									pastJoint := c.Unless(
										c.TermAs[Bool]("i = 0"),
										"the joint reads k",
										Given(func(side *Argument, joint Fact) {
											side.Show(
												"both read k",
												ByArith(joint))
										}))
									c.Show(
										"elsewhere both read x(i)",
										ByArith(pastJoint))
								}))))
					b.Show(
						"so the adapter reads F(x(0), k) and the disk reads f",
						SplitConj(
							Case(
								"the adapter's table at its two ports is F(x(0), k)",
								ByArith(adapterValue)),
							Case(
								"the disk's value is unchanged",
								By(
									diskPorts,
									DiskBoundaryValueCongruence.At(
										V,
										σ,
										b.TermAs[Nat]("1 + m"),
										h,
										p,
										tables,
										f,
										b.TermAs[Fun[Nat, Nat]]("«disk labels»(k)"),
										b.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, k, x(i))"))))))
				}))
			summed := a.Have(
				"so the sum over the joint labels is F at x(0) applied to the disk's values",
				"Σ_{k<2 ^ h} disk_boundary_value({v}, λd:prod(num, num). d, 2, λi:num. (v, i), h, «adapter tables», «adapter labels»(k)) * "+
					"disk_boundary_value(V, σ, 1 + m, p, h, «adapter tables», «disk labels»(k)) = "+
					"Σ_{k<2 ^ h} F(x(0), k) * disk_boundary_value(V, σ, 1 + m, p, h, f, λi:num. COND(i = 0, k, x(i)))",
				By(
					termwise,
					int_sum.Congruence.At(
						a.TermAs[Set[Nat]]("{i:num | i < 2 ^ h}"),
						a.TermAs[Fun[Nat, Int]](
							"λk:num. "+
								"    disk_boundary_value({v}, "+
								"        λd:prod(num, num). d, "+
								"        2, "+
								"        λi:num. (v, i), "+
								"        h, "+
								"        «adapter tables», "+
								"        «adapter labels»(k)) * "+
								"    disk_boundary_value(V, σ, 1 + m, p, h, «adapter tables», «disk labels»(k))"),
						a.TermAs[Fun[Nat, Int]](
							"λk:num. F(x(0), k) * disk_boundary_value(V, σ, 1 + m, p, h, f, λi:num. COND(i = 0, k, x(i)))"))))
			a.Show(
				"hence the adapter contracts F with the disk's values",
				By(summed, spliced, adapterMap, adapterWalkValue))
		}),
})}
