package port_map

// The boundary of a walk, its concatenation and its rotation: a dart lies on
// the boundary exactly when the walk visits it, dropping the last index of an
// injective walk drops exactly its last dart, two injective walks with
// disjoint boundaries concatenate to an injective walk on the union, starting
// an injective walk at another index visits the same darts, and a disk stays a
// disk under that rotation.

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PortBoundaryMember — a dart lies on the boundary of a walk exactly when the
// walk visits it at an index below its length: the boundary is the image of
// those indices.
var PortBoundaryMember = portBoundaryMemberThm{family.Add(registry.ProofEntry{
	Name: "PortBoundaryMember",
	Key:  "prop_1dddd7ab4ea8af6c",
	Build: family.Theorem("∀n:num. ∀b:(num → prod(num, num)). ∀d:prod(num, num). "+
		"    d ∈ port_boundary(n, b) ⇔ ∃i:num. i < n ∧ b(i) = d",
		func(a *Argument, n *Expr[Nat], b *Arrow[Nat, Prod[Nat, Nat]], d *Expr[Prod[Nat, Nat]]) {
			a.Show(
				"the boundary is the image of the indices below n",
				BySets(PortBoundaryDef.At(n, b)))
		}),
})}

// PortBoundaryDropLast — the last dart of an injective walk lies on its
// boundary, and dropping the last index drops exactly that dart: the indices
// below n are those below suc(n) other than n, and an injective map sends that
// difference to the difference of the images.
var PortBoundaryDropLast = portBoundaryDropLastThm{family.Add(registry.ProofEntry{
	Name: "PortBoundaryDropLast",
	Key:  "prop_e59980e5d2ffb461",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"injective_on({i:num | i < suc(n)}, b)",
		},
		Conclusion: "b(n) ∈ port_boundary(suc(n), b) ∧ " +
			"port_boundary(n, b) = port_boundary(suc(n), b) ∖ {b(n)}",
	},
		func(a *Argument, n *Expr[Nat], b *Arrow[Nat, Prod[Nat, Nat]], injective Fact) {
			next := a.TermAs[Nat]("suc(n)")
			indices := a.TermAs[Set[Nat]]("{i:num | i < suc(n)}")
			nBelow := a.Have(
				"n is below suc(n)",
				"n < suc(n)",
				ByArith())
			lastIndex := a.Have(
				"so {n} lies among the indices below suc(n)",
				"{n} ⊆ {i:num | i < suc(n)}",
				BySets(nBelow))
			belowN := a.Have(
				"an index is below n exactly when it is below suc(n) and is not n",
				"∀i:num. i < n ⇔ i < suc(n) ∧ i ≠ n",
				a.ForEach(func(i *Expr[Nat]) Action { return ByArith() }))
			fewerIndices := a.Have(
				"the indices below n are those below suc(n) other than n",
				"{i:num | i < n} = {i:num | i < suc(n)} ∖ {n}",
				BySets(belowN))
			lastValue := a.Have(
				"the image of {n} is {b(n)}",
				"image(b, {n}) = {b(n)}",
				BySets())
			removed := a.Have(
				"b, injective below suc(n), maps the difference to the difference of the images",
				"image(b, {i:num | i < suc(n)} ∖ {n}) = image(b, {i:num | i < suc(n)}) ∖ image(b, {n})",
				By(
					injective,
					lastIndex,
					set_image.ImageDiffInjOn.At(b, indices, a.TermAs[Set[Nat]]("{n}"), indices),
					set_order.SubsetRefl.At(indices)))
			a.Show(
				"the boundary is the image of the indices",
				SplitConj(
					Case(
						"b visits b(n) at the index n below suc(n)",
						BySets(nBelow, PortBoundaryDef.At(next, b), set_image.ImageI)),
					Case(
						"dropping the index n drops b(n)",
						By(fewerIndices, lastValue, removed, PortBoundaryDef.At(n, b), PortBoundaryDef.At(next, b)))))
		}),
})}

// PortBoundaryConcat — two injective walks whose boundaries are disjoint
// concatenate to an injective walk on the union of the two boundaries, which
// reads the first walk below its length n and the second at n + i: two indices
// of one segment are separated by that segment's walk, and two of different
// segments name darts of the two disjoint boundaries.
var PortBoundaryConcat = portBoundaryConcatThm{family.Add(registry.ProofEntry{
	Name: "PortBoundaryConcat",
	Key:  "prop_942749c818a86d12",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"injective_on({i:num | i < n}, b)", "injective_on({i:num | i < m}, c)",
			"disjoint(port_boundary(n, b), port_boundary(m, c))",
		},
		Conclusion: "injective_on({i:num | i < n + m}, «concatenated walk») ∧ " +
			"port_boundary(n + m, «concatenated walk») = port_boundary(n, b) ∪ port_boundary(m, c) ∧ " +
			"(∀i:num. i < n ⇒ «concatenated walk»(i) = b(i)) ∧ " +
			"(∀i:num. i < m ⇒ «concatenated walk»(n + i) = c(i))",
		Abbrev: Abbrev{
			{Name: "concatenated walk", Text: "λi:num. COND(i < n, b(i), c(i - n))"},
		},
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		b, c *Arrow[Nat, dart],
		leftDistinct, rightDistinct, disjoint Fact,
	) {
		k, joined := a.LetAs[Fun[Nat, dart]]("k", "«concatenated walk»")
		whole := a.TermAs[Nat]("n + m")
		prefix := a.TermAs[Set[Nat]]("{i:num | i < n}")
		tail := a.TermAs[Set[Nat]]("{i:num | i < m}")
		first := a.Have(
			"below n the concatenation reads the first walk",
			"∀i:num. i < n ⇒ k(i) = b(i)",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("i")
				at := d.Assume()
				d.Show(
					"an index below n reads b",
					By(at, joined))
			}))
		second := a.Have(
			"at n + i the concatenation reads the second walk at i",
			"∀i:num. i < m ⇒ k(n + i) = c(i)",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("i")
				d.Assume()
				d.Show(
					"an index n + i is not below n and reads c at i",
					ByArith(joined))
			}))
		left := a.Have(
			"an index below n names a dart of the first boundary",
			"∀i:num. i < n ⇒ k(i) ∈ port_boundary(n, b)",
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				left := d.Assume()
				d.Do(BySets(left, first.At(i), PortBoundaryDef.At(n, b)))
			}))
		right := a.Have(
			"an index from n on names a dart of the second boundary",
			"∀i:num. i < n + m ∧ ¬(i < n) ⇒ i - n < m ∧ k(i) = c(i - n) ∧ k(i) ∈ port_boundary(m, c)",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("i")
				inTail := d.Assume()
				bounds := d.Have(
					"removing the offset gives an index of the second walk",
					"i - n < m ∧ k(i) = c(i - n)",
					ByArith(inTail, joined))
				d.Do(BySets(bounds, PortBoundaryDef.At(m, c)))
			}))
		injective := a.Have(
			"the concatenation separates its indices",
			"injective_on({i:num | i < n + m}, k)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				j := d.FixAs[Nat]("j")
				given := d.Assume()
				bounds := d.Have(
					"the two indices are in range and name one dart",
					"i < n + m ∧ j < n + m ∧ k(i) = k(j)",
					BySets(given))
				d.Cases(d.TermAs[Bool]("i < n"))
				d.When(
					"i below n: j lies below n too, where the first walk separates them",
					func(e *Argument, iLeft Fact) {
						jLeft := e.Have(
							"j from n on would name a dart of both boundaries",
							"j < n",
							BySets(bounds, iLeft, disjoint, left.At(i), right.At(j)))
						e.Do(BySets(
							bounds,
							iLeft,
							jLeft,
							first.At(i),
							first.At(j),
							leftDistinct,
							functions.InjectiveOnDef.At(prefix, b)))
					})
				d.Otherwise(
					"i from n on: j lies there too, where the second walk separates them",
					func(e *Argument, iRight Fact) {
						jRight := e.Have(
							"j below n would name a dart of both boundaries",
							"¬(j < n)",
							BySets(bounds, iRight, disjoint, right.At(i), left.At(j)))
						rangePair := e.Have(
							"removing the offsets gives indices of the second walk naming one dart",
							"i - n < m ∧ j - n < m ∧ c(i - n) = c(j - n)",
							By(Normalized, bounds, iRight, jRight, right.At(i), right.At(j)))
						equal := e.Have(
							"the second walk is injective, so the shifted indices agree",
							"i - n = j - n",
							BySets(rangePair, rightDistinct, functions.InjectiveOnDef.At(tail, c)))
						e.Do(ByArith(iRight, jRight, equal))
					})
			}))
		image := a.Have(
			"the concatenation visits the darts of both boundaries",
			"port_boundary(n + m, k) = port_boundary(n, b) ∪ port_boundary(m, c)",
			Simp(Fwd(set_basic.Extension.Inst[dart]())),
			Derive(func(d *Argument) {
				d.FixAs[dart]("z")
				d.Iff()
				d.Forward(
					"a dart the concatenation visits is visited by one of the walks",
					func(e *Argument, inJoin Fact) {
						i, place := e.ObtainAs[Nat](
							"the concatenation visits the dart at an index below n + m",
							"∃i:num. i < n + m ∧ z = k(i)",
							BySets(inJoin, PortBoundaryDef.At(whole, k)))
						e.Do(BySets(place, left.At(i), right.At(i)))
					})
				d.Backward(
					"a dart of either boundary is visited by the concatenation",
					func(e *Argument, inEither Fact) {
						e.Cases(e.TermAs[Bool]("z ∈ port_boundary(n, b)"))
						e.When(
							"a dart of the first boundary keeps its index",
							func(f *Argument, leftMem Fact) {
								i, place := f.ObtainAs[Nat](
									"the first walk visits the dart at an index below n",
									"∃i:num. i < n ∧ z = b(i)",
									BySets(leftMem, PortBoundaryDef.At(n, b)))
								bound := f.Have(
									"that index is below n + m",
									"i < n + m",
									ByArith(place))
								f.Do(BySets(place, bound, first.At(i), PortBoundaryDef.At(whole, k)))
							})
						e.Otherwise(
							"a dart of the second boundary moves up by n",
							func(f *Argument, notLeft Fact) {
								rightMem := f.Have(
									"the dart lies on the second boundary",
									"z ∈ port_boundary(m, c)",
									BySets(notLeft, inEither))
								i, place := f.ObtainAs[Nat](
									"the second walk visits the dart at an index below m",
									"∃i:num. i < m ∧ z = c(i)",
									BySets(rightMem, PortBoundaryDef.At(m, c)))
								bound := f.Have(
									"adding n gives an index below n + m",
									"n + i < n + m",
									ByArith(place))
								f.Do(BySets(place, bound, second.At(i), PortBoundaryDef.At(whole, k)))
							})
					})
			}))
		a.Do(SplitConjAll(
			Case(
				"the concatenation is injective",
				By(injective, joined)),
			Case(
				"its boundary is the union of the two boundaries",
				By(image, joined)),
			Case(
				"below n it reads the first walk",
				By(joined, first)),
			Case(
				"at n + i it reads the second walk at i",
				By(Normalized, joined, second)),
		))
	}),
})}

// indexRotationInverse — rotating an index below m + n by n places lands below
// n + m, and rotating it back by m places returns it: an index below m moves
// up to n + i, which lies at n or above, and one from m on moves down to
// i - m, which lies below n.
var indexRotationInverse = indexRotationInverseThm{family.Add(registry.ProofEntry{
	Name: "indexRotationInverse",
	Key:  "prop_8cf384c66c6be169",
	Build: family.Theorem(Statement{
		Binders: "∀n m i:num.",
		Hypotheses: []string{
			"i < m + n",
		},
		Conclusion: "«rotation»(n, m, i) < n + m ∧ «rotation»(m, n, «rotation»(n, m, i)) = i",
		Abbrev: Abbrev{
			{Name: "rotation", Text: "λn m i:num. COND(i < m, n + i, i - m)"},
		},
	},
		func(a *Argument, n, m, i *Expr[Nat], inRange Fact) {
			a.Cases(a.TermAs[Bool]("i < m"))
			a.When(
				"an index below m moves to n + i, which the rotation back returns to i",
				func(b *Argument, early Fact) {
					moved := b.Have(
						"n + i lies below n + m and not below n",
						"n + i < n + m ∧ ¬(n + i < n) ∧ n + i - n = i",
						ByArith(early))
					b.Show(
						"so the rotation back subtracts n",
						By(early, moved))
				})
			a.Otherwise(
				"an index from m on moves to i - m, which the rotation back returns to i",
				func(b *Argument, late Fact) {
					moved := b.Have(
						"i - m lies below n",
						"i - m < n ∧ i - m < n + m ∧ m + (i - m) = i",
						ByArith(late, inRange))
					b.Show(
						"so the rotation back adds m",
						By(late, moved))
				})
		}),
})}

// PortBoundaryRotation — starting an injective walk of length n + m at its
// index n gives an injective walk on the same darts: the rotated walk is b
// after the rotation of the indices below m + n, a bijection onto those below
// n + m since the rotation the other way undoes it (indexRotationInverse).
var PortBoundaryRotation = portBoundaryRotationThm{family.Add(registry.ProofEntry{
	Name: "PortBoundaryRotation",
	Key:  "prop_16639f3ba118c082",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"injective_on({i:num | i < n + m}, b)",
		},
		Conclusion: "injective_on({i:num | i < m + n}, «rotated walk»(b, n, m)) ∧ " +
			"port_boundary(m + n, «rotated walk»(b, n, m)) = port_boundary(n + m, b)",
		Abbrev: Abbrev{
			{Name: "rotation", Text: "λn m i:num. COND(i < m, n + i, i - m)"},
			{Name: "rotated walk", Text: "λb:(num → prod(num, num)). λn m i:num. b(«rotation»(n, m, i))"},
		},
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		b *Arrow[Nat, dart],
		injective Fact,
	) {
		rotated := a.TermAs[Fun[Nat, dart]]("«rotated walk»(b, n, m)")
		rotation := a.TermAs[Fun[Nat, Nat]]("«rotation»(n, m)")
		indices := a.TermAs[Set[Nat]]("{i:num | i < m + n}")
		walked := a.TermAs[Set[Nat]]("{i:num | i < n + m}")
		bijection := a.Have(
			"the rotation is a bijection from the indices below m + n onto those below n + m",
			"injective_on({i:num | i < m + n}, «rotation»(n, m)) ∧ "+
				"image(«rotation»(n, m), {i:num | i < m + n}) = {i:num | i < n + m}",
			BySets(
				At(indexRotationInverse, n, m),
				functions.TwoSidedInverseBijection.At(
					indices,
					walked,
					rotation,
					a.TermAs[Fun[Nat, Nat]]("«rotation»(m, n)"))))
		a.Show(
			"so b after the rotation is injective and visits the darts of b",
			By(
				injective,
				bijection,
				PortBoundaryDef.At(a.TermAs[Nat]("m + n"), rotated),
				PortBoundaryDef.At(a.TermAs[Nat]("n + m"), b),
				functions.BijectiveOnCompose.At(
					indices,
					walked,
					a.TermAs[Set[dart]]("image(b, {i:num | i < n + m})"),
					rotation,
					b,
					rotated)))
	}),
})}

// PortDiskRotation — a disk stays a disk when its boundary walk starts at
// another index: the rotated walk visits the same open darts, and rotating the
// boundary list of a flow, whose values there sum to zero, keeps its area.
var PortDiskRotation = portDiskRotationThm{family.Add(registry.ProofEntry{
	Name: "PortDiskRotation",
	Key:  "prop_c811aa207fe9d7ce",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n m:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, n + m, b)",
			"port_boundary(n + m, b) ⊆ port_open(V, σ)",
			"injective_on({i:num | i < n + m}, b)",
		},
		Conclusion: "port_disk(V, σ, m + n, «rotated walk»(b, n, m))",
		Abbrev: Abbrev{
			{Name: "rotation", Text: "λn m i:num. COND(i < m, n + i, i - m)"},
			{Name: "rotated walk", Text: "λb:(num → prod(num, num)). λn m i:num. b(«rotation»(n, m, i))"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			n, m *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			portMap, disk, open, injective Fact,
		) {
			rotated := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«rotated walk»(b, n, m)")
			sameBoundary := a.Have(
				"the rotated walk visits the darts of b",
				"port_boundary(m + n, «rotated walk»(b, n, m)) = port_boundary(n + m, b)",
				By(injective, At(PortBoundaryRotation, n, m, b)))
			diskIdentity := a.Unfolded(disk, PortDiskDef)
			areaIdentity := a.Have(
				"for two flows on the boundary, the total is the area along the rotated walk",
				Statement{
					Binders: "∀x y:(prod(num, num) → real).",
					Hypotheses: []string{
						"port_flow(V, σ, port_boundary(m + n, «rotated walk»(b, n, m)), x)",
						"port_flow(V, σ, port_boundary(m + n, «rotated walk»(b, n, m)), y)",
					},
					Conclusion: "port_total(V, x, y) = " +
						"port_area(m + n, " +
						"    λi:num. x(b(COND(i < m, n + i, i - m))), " +
						"    λi:num. y(b(COND(i < m, n + i, i - m))))",
				},
				Derive(func(sub *Argument) {
					x := sub.FixAs[Fun[Prod[Nat, Nat], Real]]("x")
					y := sub.FixAs[Fun[Prod[Nat, Nat], Real]]("y")
					flows := sub.Assume()
					flowX := sub.Have(
						"x is a flow on the boundary of b",
						"port_flow(V, σ, port_boundary(n + m, b), x)",
						By(sameBoundary, flows))
					flowY := sub.Have(
						"y is a flow on the boundary of b",
						"port_flow(V, σ, port_boundary(n + m, b), y)",
						By(sameBoundary, flows))
					closedX := sub.Have(
						"the boundary values of x sum to zero",
						"Σ_{i<n + m} x(b(i)) = &0",
						By(portMap, open, injective, flowX, At(PortFlowTerminalSum, V, σ, sub.TermAs[Nat]("n + m"), b, x)))
					closedY := sub.Have(
						"the boundary values of y sum to zero",
						"Σ_{i<n + m} y(b(i)) = &0",
						By(portMap, open, injective, flowY, At(PortFlowTerminalSum, V, σ, sub.TermAs[Nat]("n + m"), b, y)))
					rotation := sub.Have(
						"rotating the closed boundary lists keeps their area",
						"port_area(m + n, "+
							"    λi:num. x(b(COND(i < m, n + i, i - m))), "+
							"    λi:num. y(b(COND(i < m, n + i, i - m)))) = "+
							"port_area(n + m, λi:num. x(b(i)), λi:num. y(b(i)))",
						By(
							closedX,
							closedY,
							At(
								PortAreaRotation,
								n,
								m,
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"))))
					sub.Show(
						"the disk identity along b gives the total",
						By(diskIdentity.At(x, y), rotation, flowX, flowY))
				}))
			a.Show(
				"so the rotated walk bounds the disk",
				By(areaIdentity, At(PortDiskDef, V, σ, a.TermAs[Nat]("m + n"), rotated)))
		}),
})}
