package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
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
				BySets(port_map.PortBoundaryDef.At(n, b)))
		}),
})}

// PortBoundaryRotation — starting an injective walk of length n + m at its
// index n gives an injective walk on the same darts: the rotation of the
// indices below n + m is a bijection, undone by the rotation the other way.
var PortBoundaryRotation = portBoundaryRotationThm{family.Add(registry.ProofEntry{
	Name: "PortBoundaryRotation",
	Key:  "prop_16639f3ba118c082",
	Build: family.Sections(Statement{
		Binders: "∀n m:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"injective_on({i:num | i < n + m}, b)",
		},
		Conclusion: "injective_on({i:num | i < m + n}, «rotated walk») ∧ " +
			"port_boundary(m + n, «rotated walk») = port_boundary(n + m, b)",
		Abbrev: Abbrev{
			{Name: "rotated walk", Text: "λi:num. b(COND(i < m, n + i, i - m))"},
		},
	}, portBoundaryRotationSections),
})}

func portBoundaryRotationSections(ctx *Script, headline string) *GoalStackNode {
	// The rotation by n places sends the indices below m + n to those below
	// n + m, and the rotation back by m places undoes it.
	rotationInverse := ctx.Lemma(Statement{
		Binders: "∀n m i:num.",
		Hypotheses: []string{
			"i < m + n",
		},
		Conclusion: "COND(i < m, n + i, i - m) < n + m ∧ " +
			"COND(COND(i < m, n + i, i - m) < n, " +
			"    m + COND(i < m, n + i, i - m), " +
			"    COND(i < m, n + i, i - m) - n) = " +
			"i",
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
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		n, m *Expr[Nat],
		b *Arrow[Nat, Prod[Nat, Nat]],
		injective Fact,
	) {
		rotated := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«rotated walk»")
		a.Show(
			"the rotated walk is injective and visits the darts of b",
			SplitConj(
				Case(
					"the rotated walk takes equal values only at equal indices",
					Derive(func(sub *Argument) {
						separates := sub.Have(
							"equal values of the rotated walk come from equal rotated indices",
							Statement{
								Binders: "∀i j:num.",
								Hypotheses: []string{
									"i < m + n",
									"j < m + n",
									"b(COND(i < m, n + i, i - m)) = b(COND(j < m, n + j, j - m))",
								},
								Conclusion: "i = j",
							},
							Derive(func(inner *Argument) {
								i := inner.FixAs[Nat]("i")
								j := inner.FixAs[Nat]("j")
								equal := inner.Assume()
								returnsI := inner.Have(
									"the rotation of i stays below n + m and rotates back to i",
									"COND(i < m, n + i, i - m) < n + m ∧ "+
										"COND(COND(i < m, n + i, i - m) < n, "+
										"    m + COND(i < m, n + i, i - m), "+
										"    COND(i < m, n + i, i - m) - n) = "+
										"i",
									By(equal, At(rotationInverse, n, m, i)))
								returnsJ := inner.Have(
									"the rotation of j stays below n + m and rotates back to j",
									"COND(j < m, n + j, j - m) < n + m ∧ "+
										"COND(COND(j < m, n + j, j - m) < n, "+
										"    m + COND(j < m, n + j, j - m), "+
										"    COND(j < m, n + j, j - m) - n) = "+
										"j",
									By(equal, At(rotationInverse, n, m, j)))
								sameRotation := inner.Have(
									"b is injective, so the rotated indices agree",
									"COND(i < m, n + i, i - m) = COND(j < m, n + j, j - m)",
									By(
										equal,
										returnsI,
										returnsJ,
										injective,
										functions.InjectiveOnDef.At(sub.TermAs[Set[Nat]]("{i:num | i < n + m}"), b)))
								inner.Show(
									"rotating both back gives i = j",
									By(sameRotation, returnsI, returnsJ))
							}))
						sub.Show(
							"so the rotated walk is injective",
							By(separates, functions.InjectiveOnDef.At(sub.TermAs[Set[Nat]]("{i:num | i < m + n}"), rotated)))
					})),
				Case(
					"the rotated walk visits exactly the darts of b",
					Derive(func(sub *Argument) {
						members := sub.Have(
							"a dart is visited by the rotated walk exactly when b visits it",
							"∀d:prod(num, num). d ∈ port_boundary(m + n, «rotated walk») ⇔ d ∈ port_boundary(n + m, b)",
							Derive(func(inner *Argument) {
								d := inner.FixAs[Prod[Nat, Nat]]("d")
								visitedByB := inner.Have(
									"b visits d at an index below n + m",
									"d ∈ port_boundary(n + m, b) ⇔ ∃i:num. i < n + m ∧ b(i) = d",
									By(At(PortBoundaryMember, inner.TermAs[Nat]("n + m"), b, d)))
								visitedRotated := inner.Have(
									"the rotated walk visits d at an index below m + n",
									"d ∈ port_boundary(m + n, «rotated walk») ⇔ ∃i:num. i < m + n ∧ b(COND(i < m, n + i, i - m)) = d",
									By(At(PortBoundaryMember, inner.TermAs[Nat]("m + n"), rotated, d)))
								inner.Iff()
								inner.Forward(
									"a visit of the rotated walk at i is a visit of b at the rotation of i",
									func(e *Argument, onRotated Fact) {
										i, visit := e.Obtain(
											"the rotated walk visits d at i",
											"∃i:num. i < m + n ∧ b(COND(i < m, n + i, i - m)) = d",
											By(visitedRotated, onRotated))
										returns := e.Have(
											"the rotation of i is an index below n + m",
											"COND(i < m, n + i, i - m) < n + m ∧ "+
												"COND(COND(i < m, n + i, i - m) < n, "+
												"    m + COND(i < m, n + i, i - m), "+
												"    COND(i < m, n + i, i - m) - n) = "+
												"i",
											By(visit, At(rotationInverse, n, m, i)))
										found := e.Have(
											"so b visits d below n + m",
											"∃i:num. i < n + m ∧ b(i) = d",
											Witness(e.TermAs[Nat]("COND(i < m, n + i, i - m)")),
											By(visit, returns))
										e.Show(
											"hence d lies on the boundary of b",
											By(found, visitedByB))
									})
								inner.Backward(
									"a visit of b at i is a visit of the rotated walk at the rotation of i back",
									func(e *Argument, onB Fact) {
										i, visit := e.Obtain(
											"b visits d at i",
											"∃i:num. i < n + m ∧ b(i) = d",
											By(visitedByB, onB))
										returns := e.Have(
											"the rotation of i back by m is an index below m + n",
											"COND(i < n, m + i, i - n) < m + n ∧ "+
												"COND(COND(i < n, m + i, i - n) < m, "+
												"    n + COND(i < n, m + i, i - n), "+
												"    COND(i < n, m + i, i - n) - m) = "+
												"i",
											By(visit, At(rotationInverse, m, n, i)))
										found := e.Have(
											"so the rotated walk visits d below m + n",
											"∃i:num. i < m + n ∧ b(COND(i < m, n + i, i - m)) = d",
											Witness(e.TermAs[Nat]("COND(i < n, m + i, i - n)")),
											By(Normalized, visit, returns))
										e.Show(
											"hence d lies on the boundary of the rotated walk",
											By(found, visitedRotated))
									})
							}))
						sub.Show(
							"walks visiting the same darts have the same boundary",
							By(
								members,
								set_basic.Extension.At(
									sub.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(m + n, «rotated walk»)"),
									sub.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(n + m, b)"))))
					}))))
	})
}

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
		Conclusion: "port_disk(V, σ, m + n, «rotated walk»)",
		Abbrev: Abbrev{
			{Name: "rotated walk", Text: "λi:num. b(COND(i < m, n + i, i - m))"},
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
			rotated := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«rotated walk»")
			sameBoundary := a.Have(
				"the rotated walk visits the darts of b",
				"port_boundary(m + n, «rotated walk») = port_boundary(n + m, b)",
				By(injective, At(PortBoundaryRotation, n, m, b)))
			diskIdentity := a.Unfolded(disk, port_map.PortDiskDef)
			areaIdentity := a.Have(
				"for two flows on the boundary, the total is the area along the rotated walk",
				Statement{
					Binders: "∀x y:(prod(num, num) → real).",
					Hypotheses: []string{
						"port_flow(V, σ, port_boundary(m + n, «rotated walk»), x)",
						"port_flow(V, σ, port_boundary(m + n, «rotated walk»), y)",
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
						By(
							portMap,
							open,
							injective,
							flowX,
							At(port_map.PortFlowTerminalSum, V, σ, sub.TermAs[Nat]("n + m"), b, x)))
					closedY := sub.Have(
						"the boundary values of y sum to zero",
						"Σ_{i<n + m} y(b(i)) = &0",
						By(
							portMap,
							open,
							injective,
							flowY,
							At(port_map.PortFlowTerminalSum, V, σ, sub.TermAs[Nat]("n + m"), b, y)))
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
				By(areaIdentity, At(port_map.PortDiskDef, V, σ, a.TermAs[Nat]("m + n"), rotated)))
		}),
})}

// PortBoundaryCongruence — two walks that agree at the indices below n visit
// the same darts there: their boundaries are the images of one set under maps
// agreeing on it.
var PortBoundaryCongruence = portBoundaryCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PortBoundaryCongruence",
	Key:  "prop_9ac195e883d03e9c",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ b(i) = c(i)",
		},
		Conclusion: "port_boundary(n, b) = port_boundary(n, c)",
	},
		func(a *Argument, n *Expr[Nat], b, c *Arrow[Nat, Prod[Nat, Nat]], agree Fact) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
			onIndices := a.Have(
				"the walks agree on the indices below n",
				"∀i:num. i ∈ {i:num | i < n} ⇒ b(i) = c(i)",
				BySets(agree))
			a.Show(
				"maps agreeing on a set have the same image of it",
				By(
					Normalized,
					onIndices,
					set_image.ImageCongruence.At(b, c, indices),
					port_map.PortBoundaryDef.At(n, b),
					port_map.PortBoundaryDef.At(n, c)))
		}),
})}

// PortDiskCongruence — a walk agreeing below n with an injective boundary walk
// of a disk is again an injective boundary walk of the disk, with the same
// boundary: it visits the same darts in the same order, so a pair of flows
// reads the same boundary values along both.
var PortDiskCongruence = portDiskCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PortDiskCongruence",
	Key:  "prop_e9431c43a1036bb7",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ b(i) = c(i)",
			"injective_on({i:num | i < n}, b)",
			"port_disk(V, σ, n, b)",
		},
		Conclusion: "port_boundary(n, b) = port_boundary(n, c) ∧ " +
			"injective_on({i:num | i < n}, c) ∧ " +
			"port_disk(V, σ, n, c)",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			n *Expr[Nat],
			b, c *Arrow[Nat, Prod[Nat, Nat]],
			agree, injective, disk Fact,
		) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
			sameBoundary := a.Have(
				"the two walks visit the same darts",
				"port_boundary(n, b) = port_boundary(n, c)",
				By(agree, At(PortBoundaryCongruence, n, b, c)))
			injectiveC := a.Have(
				"c is injective below n, as b is and they agree there",
				"injective_on({i:num | i < n}, c)",
				Derive(func(sub *Argument) {
					separates := sub.Have(
						"equal values of c below n come from equal indices",
						"∀x y:num. x ∈ {i:num | i < n} ∧ y ∈ {i:num | i < n} ∧ c(x) = c(y) ⇒ x = y",
						Derive(func(inner *Argument) {
							x := inner.FixAs[Nat]("x")
							y := inner.FixAs[Nat]("y")
							equal := inner.Assume()
							below := inner.Have(
								"both indices lie below n",
								"x < n ∧ y < n",
								BySets(equal))
							inner.Show(
								"b takes the same values there, and b is injective",
								By(below, equal, agree.At(x), agree.At(y), injective, functions.InjectiveOnDef.At(indices, b)))
						}))
					sub.Show(
						"so c is injective below n",
						By(separates, functions.InjectiveOnDef.At(indices, c)))
				}))
			diskIdentity := a.Unfolded(disk, port_map.PortDiskDef)
			areaIdentity := a.Have(
				"for two flows on the boundary, the total is the area along c",
				Statement{
					Binders: "∀x y:(prod(num, num) → real).",
					Hypotheses: []string{
						"port_flow(V, σ, port_boundary(n, c), x)",
						"port_flow(V, σ, port_boundary(n, c), y)",
					},
					Conclusion: "port_total(V, x, y) = port_area(n, λi:num. x(c(i)), λi:num. y(c(i)))",
				},
				Derive(func(sub *Argument) {
					x := sub.FixAs[Fun[Prod[Nat, Nat], Real]]("x")
					y := sub.FixAs[Fun[Prod[Nat, Nat], Real]]("y")
					flows := sub.Assume()
					flowsB := sub.Have(
						"x and y are flows on the boundary of b",
						"port_flow(V, σ, port_boundary(n, b), x) ∧ port_flow(V, σ, port_boundary(n, b), y)",
						By(Normalized, sameBoundary, flows))
					values := sub.Have(
						"they read the same boundary values along b and along c",
						"∀i:num. i < n ⇒ x(b(i)) = x(c(i)) ∧ y(b(i)) = y(c(i))",
						By(Normalized, agree))
					sub.Show(
						"the disk identity along b gives the total",
						By(
							diskIdentity.At(x, y),
							flowsB,
							values,
							PortAreaCongruence.At(
								n,
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(c(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(c(i))"))))
				}))
			diskC := a.Have(
				"so c bounds the disk",
				"port_disk(V, σ, n, c)",
				By(areaIdentity, port_map.PortDiskDef.At(V, σ, n, c)))
			a.Show(
				"the walks share the boundary, and c is injective and bounds the disk",
				By(sameBoundary, injectiveC, diskC))
		}),
})}

// PortBoundaryLabels — an injective walk reads a word x onto the darts: the
// labels summed at the dart of index i are x(i) alone, and a dart off the
// boundary carries none.
var PortBoundaryLabels = portBoundaryLabelsThm{family.Add(registry.ProofEntry{
	Name: "PortBoundaryLabels",
	Key:  "prop_2fabe3f8ecadccd4",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀b:(num → prod(num, num)). ∀x:(num → num).",
		Hypotheses: []string{
			"injective_on({i:num | i < n}, b)",
		},
		Conclusion: "(∀i:num. i < n ⇒ sum({j:num | j < n ∧ b(j) = b(i)}, x) = x(i)) ∧ " +
			"(∀d:prod(num, num). d ∉ port_boundary(n, b) ⇒ sum({j:num | j < n ∧ b(j) = d}, x) = 0)",
	},
		func(a *Argument, n *Expr[Nat], b *Arrow[Nat, Prod[Nat, Nat]], x *Arrow[Nat, Nat], injective Fact) {
			separates := a.Unfolded(injective, functions.InjectiveOnDef)
			a.Show(
				"an injective walk visits each of its darts at one index and no other dart",
				SplitConj(
					Case(
						"the dart of index i is visited at i alone",
						Derive(func(sub *Argument) {
							i := sub.FixAs[Nat]("i")
							below := sub.Assume()
							only := sub.Have(
								"only the index i visits b(i)",
								"{j:num | j < n ∧ b(j) = b(i)} = {i}",
								BySets(below, separates, set_basic.Extension))
							sub.Show(
								"a sum over one index is its term",
								ByArith(only, nat_sum.Clauses, finite_set.FiniteRules, set_basic.NotInEmpty.At(i)))
						})),
					Case(
						"a dart off the boundary is visited at no index",
						Derive(func(sub *Argument) {
							d := sub.FixAs[Prod[Nat, Nat]]("d")
							off := sub.Assume()
							unvisited := sub.Have(
								"no index below n visits d",
								"¬∃i:num. i < n ∧ b(i) = d",
								By(Normalized, off, PortBoundaryMember.At(n, b, d)))
							none := sub.Have(
								"so no index labels it",
								"{j:num | j < n ∧ b(j) = d} = ∅",
								BySets(unvisited))
							sub.Show(
								"the empty sum is zero",
								By(none, nat_sum.Clauses))
						}))))
		}),
})}
