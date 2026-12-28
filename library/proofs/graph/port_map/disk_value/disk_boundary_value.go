package disk_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// OneVertexDisk — a single vertex under the identity port map, with its first
// s ≤ 4 ports marked in order, is a disk: every port is open, the marked walk
// is injective, and the ports past the boundary carry no flow, so the total of
// two flows is their area along the marked ports.
var OneVertexDisk = oneVertexDiskThm{family.Add(registry.ProofEntry{
	Name: "OneVertexDisk",
	Key:  "prop_235f359af21268d6",
	Build: family.Theorem(Statement{
		Binders: "∀v s:num.",
		Hypotheses: []string{
			"s ≤ 4",
		},
		Conclusion: "port_map_on({v}, λd:prod(num, num). d) ∧ " +
			"injective_on({i:num | i < s}, λi:num. (v, i)) ∧ " +
			"port_boundary(s, λi:num. (v, i)) ⊆ port_open({v}, λd:prod(num, num). d) ∧ " +
			"port_disk({v}, λd:prod(num, num). d, s, λi:num. (v, i))",
	},
		func(a *Argument, v, s *Expr[Nat], fewPorts Fact) {
			vertex := a.TermAs[Set[Nat]]("{v}")
			ports := a.TermAs[Set[Nat]]("{i:num | i < 4}")
			identity := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d")
			walk := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (v, i)")
			boundary := a.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(s, λi:num. (v, i))")
			portMap := a.Have(
				"the identity is a port map on the single vertex",
				"port_map_on({v}, λd:prod(num, num). d)",
				Unfold(port_map.PortMapOnDef),
				By(finite_set.FiniteSing.At(v)))
			injective := a.Have(
				"the walk along the ports of v is injective",
				"injective_on({i:num | i < s}, λi:num. (v, i))",
				Unfold(functions.InjectiveOnDef),
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("x")
					sub.FixAs[Nat]("y")
					equal := sub.Assume()
					sub.Show(
						"the ports (v, x) and (v, y) agree only when x = y",
						By(equal, pairs.PairEq))
				}))
			open := a.Have(
				"the marked ports are open darts of the identity map",
				"port_boundary(s, λi:num. (v, i)) ⊆ port_open({v}, λd:prod(num, num). d)",
				Unfold(set_basic.SubsetDef),
				Derive(func(sub *Argument) {
					d := sub.FixAs[Prod[Nat, Nat]]("d")
					marked := sub.Assume()
					i, visit := sub.ObtainAs[Nat](
						"d is the port (v, i) for some i below s",
						"∃i:num. i < s ∧ (v, i) = d",
						By(marked, port_map.PortBoundaryMember.At(s, walk, d)))
					port := sub.Have(
						"i is a port of v",
						"i < 4",
						ByArith(fewPorts, visit))
					dart := sub.Have(
						"(v, i) is a dart of v",
						"(v, i) ∈ port_darts({v})",
						BySets(port, port_map.PortDartsDef.At(vertex), set_product.InCross.At(vertex, ports, v, i)))
					sub.Show(
						"a dart of v is fixed by the identity map, so it is open",
						BySets(visit, dart, port_map.PortOpenDef.At(vertex, identity)))
				}))
			disk := a.Have(
				"the marked walk bounds a disk",
				"port_disk({v}, λd:prod(num, num). d, s, λi:num. (v, i))",
				Unfold(port_map.PortDiskDef),
				Derive(func(sub *Argument) {
					x := sub.FixAs[Fun[Prod[Nat, Nat], Real]]("x")
					y := sub.FixAs[Fun[Prod[Nat, Nat], Real]]("y")
					flows := sub.Assume()
					spare := sub.Have(
						"both flows vanish at the ports of v past the boundary",
						"∀i:num. s ≤ i ∧ i < 4 ⇒ x((v, i)) = &0 ∧ y((v, i)) = &0",
						Derive(func(inner *Argument) {
							i := inner.FixAs[Nat]("i")
							past := inner.Assume()
							port := inner.TermAs[Prod[Nat, Nat]]("(v, i)")
							offBoundary := inner.Have(
								"(v, i) is a dart of v off the boundary",
								"(v, i) ∈ port_darts({v}) ∧ (v, i) ∉ port_boundary(s, λj:num. (v, j))",
								SplitConj(
									Case(
										"a port below 4 of v is a dart of v",
										BySets(past, port_map.PortDartsDef.At(vertex), set_product.InCross.At(vertex, ports, v, i))),
									Case(
										"the boundary visits only the ports below s",
										Derive(func(c *Argument) {
											earlier := c.Have(
												"the ports below s are other than (v, i)",
												"∀j:num. j < s ⇒ (v, j) ≠ (v, i)",
												Derive(func(e *Argument) {
													e.FixAs[Nat]("j")
													below := e.Assume()
													e.Show(
														"j lies below s, which is at most i",
														ByArith(past, below, pairs.PairEq))
												}))
											c.Show(
												"so the boundary does not visit (v, i)",
												By(earlier, port_map.PortBoundaryMember.At(s, walk, port)))
										}))))
							selfOpposite := inner.Have(
								"off the boundary the identity map makes each flow its own negative",
								"x((v, i)) = -x((v, i)) ∧ y((v, i)) = -y((v, i))",
								By(
									offBoundary,
									flows,
									port_map.PortFlowDef.At(vertex, identity, boundary, x),
									port_map.PortFlowDef.At(vertex, identity, boundary, y)))
							inner.Show(
								"so both flows vanish there",
								ByArith(selfOpposite))
						}))
					total := sub.Have(
						"the total over the single vertex is the area along its four ports",
						"port_total({v}, x, y) = port_area(4, λi:num. x((v, i)), λi:num. y((v, i)))",
						ByArith(
							port_map.PortTotalDef.At(vertex, x, y),
							finite_set.FiniteRules,
							set_basic.NotInEmpty.At(v),
							real_sum.Clauses))
					sub.Show(
						"the ports past the boundary carry no flow, so the area along four ports is the area along s",
						By(
							spare,
							fewPorts,
							total,
							port_map.PortAreaZeroPadding.At(
								s,
								sub.TermAs[Nat]("4"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. x((v, i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y((v, i))"))))
				}))
			a.Show(
				"the four properties of the one-vertex disk",
				By(portMap, injective, open, disk))
		}),
})}

// OneVertexDiskValue — the boundary value of the one-vertex disk at labels
// below 2^h is the vertex weight read at the boundary word padded by zeros:
// each port carries its own label, the ports past the boundary carry zero, and
// the contraction of the identity map is the product of the vertex weights.
var OneVertexDiskValue = oneVertexDiskValueThm{family.Add(registry.ProofEntry{
	Name: "OneVertexDiskValue",
	Key:  "prop_849dde05edd57d85",
	Build: family.Sections(Statement{
		Binders: "∀v s h:num. ∀f:(num → (num → num) → int). ∀x:(num → num).",
		Hypotheses: []string{
			"s ≤ 4",
			"∀i:num. i < s ⇒ x(i) < 2 ^ h",
		},
		Conclusion: "disk_boundary_value({v}, λd:prod(num, num). d, s, λi:num. (v, i), h, f, x) = " +
			"f(v, λi:num. COND(i < s, x(i), 0))",
	}, oneVertexDiskValueSections),
})}

func oneVertexDiskValueSections(ctx *Script, headline string) *GoalStackNode {
	// The marked walk of the one-vertex disk puts the label x(i) at the port
	// (v, i) for i below s, and nothing at the ports past it.
	portLabel := ctx.Lemma("∀v s i:num. ∀x:(num → num). "+
		"    sum({j:num | j < s ∧ (v, j) = (v, i)}, x) = COND(i < s, x(i), 0)",
		func(a *Argument, v, s, i *Expr[Nat], x *Arrow[Nat, Nat]) {
			a.Cases(a.TermAs[Bool]("i < s"))
			a.When(
				"a boundary port carries its own label",
				func(b *Argument, boundary Fact) {
					only := b.Have(
						"only the port i itself sits at (v, i)",
						"{j:num | j < s ∧ (v, j) = (v, i)} = {i}",
						BySets(boundary, pairs.PairEq))
					b.Show(
						"a sum over one index is its term",
						Unfold(nat_sum.NatSumDef),
						By(boundary, only, nat_sum.MonoidalNatAdd, monoidal.Sing.At(b.TermAs[Op[Nat]]("+"), x, i)))
				})
			a.Otherwise(
				"a port past the boundary carries no label",
				func(b *Argument, interior Fact) {
					none := b.Have(
						"no boundary port sits at (v, i)",
						"{j:num | j < s ∧ (v, j) = (v, i)} = ∅",
						BySets(interior, pairs.PairEq))
					b.Show(
						"the empty sum is zero",
						By(interior, none, nat_sum.Clauses.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindC[Nat]())))
				})
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		v, s, h *Expr[Nat],
		f *Arrow2[Nat, Fun[Nat, Nat], Int],
		x *Arrow[Nat, Nat],
		fewPorts, small Fact,
	) {
		vertex := a.TermAs[Set[Nat]]("{v}")
		padded := a.Have(
			"the boundary word padded by zeros stays below 2^h",
			"∀i:num. i < 4 ⇒ COND(i < s, x(i), 0) < 2 ^ h",
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				sub.Assume()
				sub.Show(
					"a label below s is below 2^h, and zero is",
					ByArith(small.At(i)))
			}))
		dartLabels := a.Have(
			"every dart of v carries a label below 2^h",
			"∀d:prod(num, num). d ∈ port_darts({v}) ⇒ sum({i:num | i < s ∧ (v, i) = d}, x) < 2 ^ h",
			Derive(func(sub *Argument) {
				d := sub.FixAs[Prod[Nat, Nat]]("d")
				dart := sub.Assume()
				port := sub.Have(
					"d is a port of v",
					"fst(d) = v ∧ snd(d) < 4",
					BySets(
						dart,
						port_map.PortDartsDef.At(vertex),
						set_product.InCrossProjections.At(vertex, sub.TermAs[Set[Nat]]("{i:num | i < 4}"), d)))
				pair := sub.Have(
					"so d is the pair (v, snd(d))",
					"d = (v, snd(d))",
					By(port, pairs.PairEta))
				label := sub.Have(
					"its label is the padded boundary word at snd(d)",
					"sum({i:num | i < s ∧ (v, i) = d}, x) = COND(snd(d) < s, x(snd(d)), 0)",
					By(pair, At(portLabel, v, s, sub.TermAs[Nat]("snd(d)"), x)))
				sub.Show(
					"and the padded word stays below 2^h",
					By(padded, label, port))
			}))
		contraction := a.Have(
			"the identity map contracts to the product of the vertex weights",
			"port_contract({v}, "+
				"    λd:prod(num, num). d, "+
				"    2 ^ h, "+
				"    f, "+
				"    λd:prod(num, num). sum({i:num | i < s ∧ (v, i) = d}, x)) = "+
				"Π_{w∈{v}} f(w, λi:num. COND(i < 4, sum({j:num | j < s ∧ (v, j) = (w, i)}, x), 0))",
			By(
				dartLabels,
				At(
					PortContractIdentity,
					vertex,
					a.TermAs[Nat]("2 ^ h"),
					f,
					a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). sum({i:num | i < s ∧ (v, i) = d}, x)"))))
		word := a.Have(
			"the labels at the four ports of v are the padded boundary word",
			"(λi:num. COND(i < 4, sum({j:num | j < s ∧ (v, j) = (v, i)}, x), 0)) = "+
				"λi:num. COND(i < s, x(i), 0)",
			Funext(),
			Derive(func(sub *Argument) {
				index := sub.FixAs[Nat]("index")
				label := sub.Have(
					"the port of that index carries the padded word",
					"sum({j:num | j < s ∧ (v, j) = (v, index)}, x) = COND(index < s, x(index), 0)",
					By(At(portLabel, v, s, index, x)))
				sub.Show(
					"past the fourth port both sides are zero, s being at most 4",
					ByArith(label, fewPorts))
			}))
		single := a.Have(
			"the product over the single vertex is its weight at the padded word",
			"Π_{w∈{v}} f(w, λi:num. COND(i < 4, sum({j:num | j < s ∧ (v, j) = (w, i)}, x), 0)) = "+
				"f(v, λi:num. COND(i < s, x(i), 0))",
			By(
				word,
				int_product.IntProductSing.At(
					a.TermAs[Fun[Nat, Int]](
						"λw:num. f(w, λi:num. COND(i < 4, sum({j:num | j < s ∧ (v, j) = (w, i)}, x), 0))"),
					v)))
		a.Show(
			"the boundary value is the contraction at the labels of the marked walk",
			Unfold(DiskBoundaryValueDef),
			By(single, contraction))
	})
}

// OneVertexDiskTable — a single vertex with one marked port realizes any
// function G of the port's label below 2^h that is bounded by 2^H: the table
// reading G at the label, and zero off the alphabet, is bounded by 2^H, and the
// one-vertex disk evaluates it at its port.
var OneVertexDiskTable = oneVertexDiskTableThm{family.Add(registry.ProofEntry{
	Name: "OneVertexDiskTable",
	Key:  "prop_edac00e1d7c36bea",
	Build: family.Theorem(Statement{
		Binders: "∀v h H:num. ∀G:(num → int).",
		Hypotheses: []string{
			"∀z:num. z < 2 ^ h ⇒ |G(z)| ≤ 2 ^ H",
		},
		Conclusion: "∃f:(num → (num → num) → int). " +
			"    (∀z:(num → num). |f(v, z)| ≤ 2 ^ H) ∧ " +
			"    (∀x:(num → num). " +
			"        x(0) < 2 ^ h ⇒ " +
			"        disk_boundary_value({v}, λd:prod(num, num). d, 1, λi:num. (v, i), h, f, x) = G(x(0)))",
	},
		func(a *Argument, v, h, H *Expr[Nat], G *Arrow[Nat, Int], bounded Fact) {
			table := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]](
				"λu:num. λz:(num → num). COND(z(0) < 2 ^ h, G(z(0)), 0)")
			a.Take(table)
			a.Show(
				"the table reads G at the label of the port",
				SplitConj(
					Case(
						"the table is bounded by 2^H",
						Derive(func(sub *Argument) {
							sub.FixAs[Fun[Nat, Nat]]("z")
							sub.Show(
								"G is bounded by 2^H on the alphabet, and so is zero",
								ByArith(bounded.At(sub.TermAs[Nat]("z(0)"))))
						})),
					Case(
						"the one-vertex disk evaluates the table at its port",
						Derive(func(sub *Argument) {
							x := sub.FixAs[Fun[Nat, Nat]]("x")
							inAlphabet := sub.Assume()
							label := sub.Have(
								"the one marked label lies in the alphabet",
								"∀i:num. i < 1 ⇒ x(i) < 2 ^ h",
								Derive(func(inner *Argument) {
									inner.FixAs[Nat]("i")
									first := inner.Assume()
									inner.Show(
										"the only marked position is 0",
										ByArith(first, inAlphabet))
								}))
							value := sub.Have(
								"the one-vertex disk reads the table at its port",
								"disk_boundary_value({v}, "+
									"    λd:prod(num, num). d, "+
									"    1, "+
									"    λi:num. (v, i), "+
									"    h, "+
									"    λu:num. λz:(num → num). COND(z(0) < 2 ^ h, G(z(0)), 0), "+
									"    x) = "+
									"COND(COND(0 < 1, x(0), 0) < 2 ^ h, G(COND(0 < 1, x(0), 0)), 0)",
								By(label, OneVertexDiskValue.At(v, sub.TermAs[Nat]("1"), h, table, x)))
							sub.Show(
								"which is G(x(0)), as x(0) lies in the alphabet",
								ByArith(value, inAlphabet))
						}))))
		}),
})}

// DiskBoundaryValueCongruence — the boundary value reads the vertex weights
// only at the vertices of V and the boundary word only at the indices below n.
var DiskBoundaryValueCongruence = diskBoundaryValueCongruenceThm{family.Add(registry.ProofEntry{
	Name: "DiskBoundaryValueCongruence",
	Key:  "prop_49d383069721ac00",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n h:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀f g:(num → (num → num) → int). " +
			"∀x y:(num → num).",
		Hypotheses: []string{
			"∀v:num. ∀z:(num → num). v ∈ V ⇒ f(v, z) = g(v, z)",
			"∀i:num. i < n ⇒ x(i) = y(i)",
		},
		Conclusion: "disk_boundary_value(V, σ, n, b, h, f, x) = disk_boundary_value(V, σ, n, b, h, g, y)",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			n, h *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			f, g *Arrow2[Nat, Fun[Nat, Nat], Int],
			x, y *Arrow[Nat, Nat],
			weightsAgree, wordsAgree Fact,
		) {
			labels := a.Have(
				"the two boundary words put the same labels on the darts",
				"(λd:prod(num, num). sum({i:num | i < n ∧ b(i) = d}, x)) = "+
					"λd:prod(num, num). sum({i:num | i < n ∧ b(i) = d}, y)",
				Funext(),
				Derive(func(sub *Argument) {
					sub.FixAs[Prod[Nat, Nat]]("d")
					sub.Show(
						"the indices labelling a dart lie below n, where x and y agree",
						Unfold(nat_sum.NatSumDef),
						BySets(
							wordsAgree,
							monoidal.Congruence.At(
								sub.TermAs[Op[Nat]]("+"),
								sub.TermAs[Set[Nat]]("{i:num | i < n ∧ b(i) = d}"),
								x,
								y),
							nat_sum.MonoidalNatAdd))
				}))
			weights := a.Have(
				"the weights f and g agree at the vertices of V",
				"port_contract(V, σ, 2 ^ h, f, λd:prod(num, num). sum({i:num | i < n ∧ b(i) = d}, y)) = "+
					"port_contract(V, σ, 2 ^ h, g, λd:prod(num, num). sum({i:num | i < n ∧ b(i) = d}, y))",
				By(
					weightsAgree,
					At(
						PortContractOpenCongruence,
						V,
						σ,
						a.TermAs[Nat]("2 ^ h"),
						f,
						g,
						a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). sum({i:num | i < n ∧ b(i) = d}, y)"))))
			a.Show(
				"so the contractions at the two words and weights agree",
				Unfold(DiskBoundaryValueDef),
				By(labels, weights))
		}),
})}

// DiskBoundaryValueWalkCongruence — the boundary value of a disk reads its
// marked walk only at the n marked positions: two walks that agree there mark
// every dart at the same positions, so each dart reads the same label sum.
var DiskBoundaryValueWalkCongruence = diskBoundaryValueWalkCongruenceThm{family.Add(registry.ProofEntry{
	Name: "DiskBoundaryValueWalkCongruence",
	Key:  "prop_d7464e6bd39f34d",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n h:num. " +
			"∀b c:(num → prod(num, num)). " +
			"∀f:(num → (num → num) → int). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ b(i) = c(i)",
		},
		Conclusion: "disk_boundary_value(V, σ, n, b, h, f, x) = disk_boundary_value(V, σ, n, c, h, f, x)",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			n, h *Expr[Nat],
			b, c *Arrow[Nat, Prod[Nat, Nat]],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Nat, Nat],
			agree Fact,
		) {
			labels := a.Have(
				"each dart reads the same sum of x under either walk",
				"(λd:prod(num, num). sum({i:num | i < n ∧ b(i) = d}, x)) = "+
					"λd:prod(num, num). sum({i:num | i < n ∧ c(i) = d}, x)",
				Funext(),
				Derive(func(sub *Argument) {
					sub.FixAs[Prod[Nat, Nat]]("d")
					marks := sub.Have(
						"the two walks mark d at the same positions",
						"{i:num | i < n ∧ b(i) = d} = {i:num | i < n ∧ c(i) = d}",
						BySets(agree))
					sub.Show(
						"so the sums over these positions agree",
						By(marks))
				}))
			a.Show(
				"the boundary value reads the walk only through these sums",
				Unfold(DiskBoundaryValueDef),
				By(labels))
		}),
})}

// DiskBoundaryValueSplice — the boundary value of a disk spliced into another
// at the boundary index a is the sum, over the label k of the seam, of the
// product of the two boundary values with both seam darts labelled k and the
// outer labels carried over from the spliced boundary word: the spliced
// boundary is the two boundaries without the seam darts, the contraction of the
// sewn map sums the products of the two contractions over the seam label, and
// each side reads, at its open darts, the labels of the spliced word.
var DiskBoundaryValueSplice = diskBoundaryValueSpliceThm{family.Add(registry.ProofEntry{
	Name: "DiskBoundaryValueSplice",
	Key:  "prop_529a1c2778a4b9c5",
	Build: family.Sections(Statement{
		Binders: "∀V W:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀a b m h:num. " +
			"∀p q:(num → prod(num, num)). " +
			"∀f:(num → (num → num) → int). " +
			"∀x:(num → num).",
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
		Conclusion: "disk_boundary_value(V ∪ W, «sewn map», a + m + b, «spliced walk», h, f, x) = " +
			"Σ_{k<2 ^ h} disk_boundary_value(V, σ, a + 1 + b, p, h, f, λi:num. COND(i = a, k, x(COND(i < a, i, i - 1 + m)))) * " +
			"disk_boundary_value(W, τ, 1 + m, q, h, f, λi:num. COND(i = 0, k, x(a + (i - 1))))",
		Abbrev: Abbrev{
			{Name: "sewn map", Text: "λd:prod(num, num). " +
				"    COND(d = p(a), q(0), COND(d = q(0), p(a), COND(fst(d) ∈ V, σ(d), τ(d))))"},
			{Name: "spliced walk", Text: "λi:num. " +
				"    COND(i < a, p(i), COND(i < a + m, q(1 + (i - a)), p(1 + (i - m))))"},
			{Name: "spliced labels", Text: "λd:prod(num, num). " +
				"    sum({i:num | i < a + m + b ∧ «spliced walk»(i) = d}, x)"},
		},
	}, diskBoundaryValueSpliceSections),
})}

func diskBoundaryValueSpliceSections(ctx *Script, headline string) *GoalStackNode {
	// The index arithmetic of the splice: an index of the first boundary other
	// than a moves to COND(i < a, i, i - 1 + m), an index of the second other
	// than 0 to a + (i - 1), and an index of the spliced walk comes from one of
	// the two.
	boundaryIndices := ctx.Lemma("∀a b m i:num. "+
		"    (i < a + 1 + b ∧ i ≠ a ⇒ "+
		"        COND(i < a, i, i - 1 + m) < a + m + b ∧ "+
		"        (i < a ⇒ i < a + m + b) ∧ "+
		"        (a < i ⇒ a + m ≤ i - 1 + m ∧ 1 + (i - 1 + m - m) = i)) ∧ "+
		"    (0 < i ∧ i < 1 + m ⇒ "+
		"        a ≤ a + (i - 1) ∧ "+
		"        a + (i - 1) < a + m ∧ "+
		"        a + (i - 1) < a + m + b ∧ "+
		"        1 + (a + (i - 1) - a) = i) ∧ "+
		"    (i < a + m + b ⇒ "+
		"        (i < a ⇒ i < a + 1 + b ∧ i ≠ a) ∧ "+
		"        (a ≤ i ∧ i < a + m ⇒ 0 < 1 + (i - a) ∧ 1 + (i - a) < 1 + m) ∧ "+
		"        (a + m ≤ i ⇒ a < 1 + (i - m) ∧ 1 + (i - m) < a + 1 + b))",
		func(arg *Argument, a, b, m, i *Expr[Nat]) {
			arg.Show(
				"the three index maps are the shifts by 0, m - 1 and a - 1",
				ByArith())
		})

	// Moved to its new index, a port of either boundary away from the seam
	// is the same dart on the spliced walk.
	outerPorts := ctx.Lemma("∀a b m i:num. ∀p q:(num → prod(num, num)). "+
		"    (i < a + 1 + b ∧ i ≠ a ⇒ "+
		"        COND(COND(i < a, i, i - 1 + m) < a, "+
		"            p(COND(i < a, i, i - 1 + m)), "+
		"            COND(COND(i < a, i, i - 1 + m) < a + m, "+
		"                q(1 + (COND(i < a, i, i - 1 + m) - a)), "+
		"                p(1 + (COND(i < a, i, i - 1 + m) - m)))) = "+
		"        p(i)) ∧ "+
		"    (0 < i ∧ i < 1 + m ⇒ "+
		"        COND(a + (i - 1) < a, "+
		"            p(a + (i - 1)), "+
		"            COND(a + (i - 1) < a + m, q(1 + (a + (i - 1) - a)), p(1 + (a + (i - 1) - m)))) = "+
		"        q(i))",
		func(arg *Argument, a, b, m, i *Expr[Nat], p, q *Arrow[Nat, Prod[Nat, Nat]]) {
			arg.Show(
				"a port of each boundary lands on itself",
				SplitConj(
					Case(
						"a port of the first boundary keeps its dart",
						Derive(func(sub *Argument) {
							kept := sub.Assume()
							sub.Cases(sub.TermAs[Bool]("i < a"))
							sub.When(
								"before a its index is unchanged",
								func(c *Argument, early Fact) {
									c.Show(
										"the spliced walk reads p at i",
										ByArith(early, kept))
								})
							sub.Otherwise(
								"after a it moves past the m inserted ports",
								func(c *Argument, late Fact) {
									c.Show(
										"the spliced walk reads p at 1 + (i - 1 + m - m) = i",
										ByArith(late, kept, At(boundaryIndices, a, b, m, i)))
								})
						})),
					Case(
						"a port of the second boundary sits among the inserted ports",
						Derive(func(sub *Argument) {
							inserted := sub.Assume()
							sub.Show(
								"the spliced walk reads q at 1 + (a + (i - 1) - a) = i",
								ByArith(inserted, At(boundaryIndices, a, sub.TermAs[Nat]("0"), m, i)))
						}))))
		})

	// The spliced walk visits a dart exactly when the first boundary visits it
	// away from a or the second away from 0.
	splicedMembership := ctx.Lemma("∀a b m:num. ∀p q:(num → prod(num, num)). ∀d:prod(num, num). "+
		"    (∃i:num. "+
		"        i < a + m + b ∧ "+
		"        COND(i < a, p(i), COND(i < a + m, q(1 + (i - a)), p(1 + (i - m)))) = d) ⇔ "+
		"    (∃j:num. j < a + 1 + b ∧ j ≠ a ∧ p(j) = d) ∨ (∃j:num. 0 < j ∧ j < 1 + m ∧ q(j) = d)",
		func(arg *Argument, a, b, m *Expr[Nat], p, q *Arrow[Nat, Prod[Nat, Nat]], d *Expr[Prod[Nat, Nat]]) {
			arg.Iff()
			arg.Forward(
				"a visit of the spliced walk is a visit of one of the two boundaries away from the seam",
				func(sub *Argument, visited Fact) {
					i, visit := sub.UnpackAs[Nat](visited, "i")
					indices := At(boundaryIndices, a, b, m, i)
					sub.Cases(sub.TermAs[Bool]("i < a"))
					sub.When(
						"before a the spliced walk visits p(i)",
						func(c *Argument, early Fact) {
							found := c.Have(
								"p visits d at i, an index other than a",
								"∃j:num. j < a + 1 + b ∧ j ≠ a ∧ p(j) = d",
								Witness(i),
								ByArith(early, visit, indices))
							c.Show(
								"so the first boundary visits d away from a",
								By(found))
						})
					sub.Otherwise(
						"from a on the spliced walk visits the second boundary, then the first again",
						func(c *Argument, late Fact) {
							c.Cases(c.TermAs[Bool]("i < a + m"))
							c.When(
								"up to a + m it visits q(1 + (i - a))",
								func(e *Argument, middle Fact) {
									found := e.Have(
										"q visits d at 1 + (i - a), an index other than 0",
										"∃j:num. 0 < j ∧ j < 1 + m ∧ q(j) = d",
										Witness(e.TermAs[Nat]("1 + (i - a)")),
										ByArith(late, middle, visit, indices))
									e.Show(
										"so the second boundary visits d away from 0",
										By(found))
								})
							c.Otherwise(
								"after a + m it visits p(1 + (i - m))",
								func(e *Argument, final Fact) {
									found := e.Have(
										"p visits d at 1 + (i - m), an index other than a",
										"∃j:num. j < a + 1 + b ∧ j ≠ a ∧ p(j) = d",
										Witness(e.TermAs[Nat]("1 + (i - m)")),
										ByArith(late, final, visit, indices))
									e.Show(
										"so the first boundary visits d away from a",
										By(found))
								})
						})
				})
			arg.Backward(
				"a visit of either boundary away from the seam is a visit of the spliced walk",
				func(sub *Argument, either Fact) {
					sub.Cases(sub.TermAs[Bool]("∃j:num. j < a + 1 + b ∧ j ≠ a ∧ p(j) = d"))
					sub.When(
						"the first boundary visits d at an index j other than a",
						func(c *Argument, onFirst Fact) {
							j, visit := c.UnpackAs[Nat](onFirst, "j")
							c.Take(c.TermAs[Nat]("COND(j < a, j, j - 1 + m)"))
							c.Show(
								"the spliced walk reaches p(j) at its new index",
								By(visit, At(boundaryIndices, a, b, m, j), At(outerPorts, a, b, m, j, p, q)))
						})
					sub.Otherwise(
						"the second boundary visits d at an index j other than 0",
						func(c *Argument, notFirst Fact) {
							j, visit := c.ObtainAs[Nat](
								"q visits d at an index j between 0 and 1 + m",
								"∃j:num. 0 < j ∧ j < 1 + m ∧ q(j) = d",
								By(either, notFirst))
							c.Take(c.TermAs[Nat]("a + (j - 1)"))
							c.Show(
								"the spliced walk reaches q(j) at a + (j - 1)",
								By(visit, At(boundaryIndices, a, b, m, j), At(outerPorts, a, b, m, j, p, q)))
						})
				})
		})

	// An injective walk visits a dart other than its k-th one exactly at an
	// index other than k.
	omittedMembership := ctx.Lemma(Statement{
		Binders: "∀n k:num. ∀p:(num → prod(num, num)). ∀d:prod(num, num).",
		Hypotheses: []string{
			"k < n",
			"injective_on({i:num | i < n}, p)",
		},
		Conclusion: "d ∈ port_boundary(n, p) ∧ d ≠ p(k) ⇔ ∃j:num. j < n ∧ j ≠ k ∧ p(j) = d",
	},
		func(
			arg *Argument,
			n, k *Expr[Nat],
			p *Arrow[Nat, Prod[Nat, Nat]],
			d *Expr[Prod[Nat, Nat]],
			below, injective Fact,
		) {
			visits := arg.Have(
				"d is on the boundary when p visits it below n",
				"d ∈ port_boundary(n, p) ⇔ ∃j:num. j < n ∧ p(j) = d",
				By(port_map.PortBoundaryMember.At(n, p, d)))
			separates := arg.Unfolded(injective, functions.InjectiveOnDef)
			arg.Show(
				"p, being injective, visits p(k) at k alone",
				BySets(visits, below, separates))
		})

	// The spliced boundary is the two boundaries without the seam darts.
	splicedBoundary := ctx.Lemma(Statement{
		Binders: "∀a b m:num. ∀p q:(num → prod(num, num)).",
		Hypotheses: []string{
			"injective_on({i:num | i < a + 1 + b}, p)",
			"injective_on({i:num | i < 1 + m}, q)",
		},
		Conclusion: "port_boundary(a + m + b, " +
			"    λi:num. COND(i < a, p(i), COND(i < a + m, q(1 + (i - a)), p(1 + (i - m))))) = " +
			"port_boundary(a + 1 + b, p) ∖ {p(a)} ∪ (port_boundary(1 + m, q) ∖ {q(0)})",
	},
		func(
			arg *Argument,
			a, b, m *Expr[Nat],
			p, q *Arrow[Nat, Prod[Nat, Nat]],
			injectiveP, injectiveQ Fact,
		) {
			spliced := arg.TermAs[Fun[Nat, Prod[Nat, Nat]]](
				"λi:num. COND(i < a, p(i), COND(i < a + m, q(1 + (i - a)), p(1 + (i - m))))")
			members := arg.Have(
				"a dart is on the spliced boundary exactly when it "+
					"is on one of the two boundaries other than the seam",
				"∀d:prod(num, num). "+
					"    d ∈ "+
					"    port_boundary(a + m + b, "+
					"        λi:num. COND(i < a, p(i), COND(i < a + m, q(1 + (i - a)), p(1 + (i - m))))) ⇔ "+
					"    d ∈ port_boundary(a + 1 + b, p) ∖ {p(a)} ∪ (port_boundary(1 + m, q) ∖ {q(0)})",
				Derive(func(sub *Argument) {
					d := sub.FixAs[Prod[Nat, Nat]]("d")
					seams := sub.Have(
						"the seam indices are marked",
						"a < a + 1 + b ∧ 0 < 1 + m",
						ByArith())
					onFirst := sub.Have(
						"d is on the first boundary other than p(a) when p visits it away from a",
						"d ∈ port_boundary(a + 1 + b, p) ∧ d ≠ p(a) ⇔ ∃j:num. j < a + 1 + b ∧ j ≠ a ∧ p(j) = d",
						By(seams, injectiveP, At(omittedMembership, sub.TermAs[Nat]("a + 1 + b"), a, p, d)))
					onSecond := sub.Have(
						"d is on the second boundary other than q(0) when q visits it away from 0",
						"d ∈ port_boundary(1 + m, q) ∧ d ≠ q(0) ⇔ ∃j:num. j < 1 + m ∧ j ≠ 0 ∧ q(j) = d",
						By(seams, injectiveQ, At(omittedMembership, sub.TermAs[Nat]("1 + m"), sub.TermAs[Nat]("0"), q, d)))
					positive := sub.Have(
						"a positive index is a nonzero one",
						"∀j:num. 0 < j ⇔ j ≠ 0",
						sub.ForEach(func(j *Expr[Nat]) Action { return ByArith() }))
					secondVisits := sub.Have(
						"so q visits d at a positive index exactly when at a nonzero one",
						"(∃j:num. 0 < j ∧ j < 1 + m ∧ q(j) = d) ⇔ ∃j:num. j < 1 + m ∧ j ≠ 0 ∧ q(j) = d",
						By(positive))
					difference := sub.Have(
						"membership in the union of the two differences",
						"d ∈ port_boundary(a + 1 + b, p) ∖ {p(a)} ∪ (port_boundary(1 + m, q) ∖ {q(0)}) ⇔ "+
							"d ∈ port_boundary(a + 1 + b, p) ∧ d ≠ p(a) ∨ (d ∈ port_boundary(1 + m, q) ∧ d ≠ q(0))",
						BySets())
					sub.Show(
						"chain the descriptions of the two sides",
						By(
							At(splicedMembership, a, b, m, p, q, d),
							secondVisits,
							port_map.PortBoundaryMember.At(sub.TermAs[Nat]("a + m + b"), spliced, d),
							difference,
							onSecond,
							onFirst))
				}))
			arg.Show(
				"sets with the same members are equal",
				By(members, set_basic.Extension))
		})

	// A side's boundary word, with the seam index labelled k and the other
	// indices relabelled through L into an outer word e, reads at a dart of D
	// the seam label at the seam darts and the outer label elsewhere, provided
	// the side's walk and e visit the same darts of D off the seam.
	sideLabels := ctx.Lemma(Statement{
		Binders: "∀D:set(prod(num, num)). " +
			"∀n N c k:num. " +
			"∀p e:(num → prod(num, num)). " +
			"∀L:(num → num). " +
			"∀q:prod(num, num). " +
			"∀x:(num → num). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"c < n",
			"q ∉ D",
			"injective_on({i:num | i < n}, p)",
			"injective_on({i:num | i < N}, e)",
			"∀j:num. j < n ∧ j ≠ c ⇒ L(j) < N ∧ e(L(j)) = p(j)",
			"∀d:prod(num, num). d ∈ D ∧ d ∉ port_boundary(n, p) ⇒ d ∉ port_boundary(N, e)",
			"d ∈ D",
		},
		Conclusion: "Σ_{j∈{j:num | j < n ∧ p(j) = d}} COND(j = c, k, x(L(j))) = " +
			"COND(d ∈ {p(c), q}, k, sum({i:num | i < N ∧ e(i) = d}, x))",
	},
		func(
			arg *Argument,
			D *Expr[Set[Prod[Nat, Nat]]],
			n, N, c, k *Expr[Nat],
			p, e *Arrow[Nat, Prod[Nat, Nat]],
			L *Arrow[Nat, Nat],
			q *Expr[Prod[Nat, Nat]],
			x *Arrow[Nat, Nat],
			d *Expr[Prod[Nat, Nat]],
			seamIndex, seamOutside, injectiveP, injectiveE, relabel, outside, inD Fact,
		) {
			sideWord := arg.Conjuncts(
				GroupPremises(
					injectiveP,
					At(PortBoundaryLabels, n, p, arg.TermAs[Fun[Nat, Nat]]("λj:num. COND(j = c, k, x(L(j)))"))),
				"the side word puts its own label at each dart of p",
				"and none off the boundary of p")
			outerWord := arg.Conjuncts(
				GroupPremises(injectiveE, At(PortBoundaryLabels, N, e, x)),
				"the outer word puts its own label at each dart of e",
				"and none off the boundary of e")
			notFar := arg.Have(
				"d is not the far seam dart q",
				"d ≠ q",
				BySets(inD, seamOutside))
			arg.Cases(arg.TermAs[Bool]("d = p(c)"))
			arg.When(
				"at the seam dart p(c) the side word reads the seam label",
				func(sub *Argument, atSeam Fact) {
					label := sub.Have(
						"the side word reads k at p(c)",
						"Σ_{j∈{j:num | j < n ∧ p(j) = d}} COND(j = c, k, x(L(j))) = k",
						By(atSeam, seamIndex, sideWord[0].At(c)))
					seam := sub.Have(
						"d is a seam dart",
						"d ∈ {p(c), q}",
						BySets(atSeam))
					sub.Show(
						"both sides read k",
						By(seam, label))
				})
			arg.Otherwise(
				"away from the seam both words read the outer label",
				func(sub *Argument, offSeam Fact) {
					notSeam := sub.Have(
						"d is no seam dart",
						"d ∉ {p(c), q}",
						BySets(offSeam, notFar))
					sub.Cases(sub.TermAs[Bool]("d ∈ port_boundary(n, p)"))
					sub.When(
						"on the boundary of p, d is visited at an index r other than c",
						func(inner *Argument, onSide Fact) {
							r, visit := inner.ObtainAs[Nat](
								"p visits d at an index r below n",
								"∃r:num. r < n ∧ p(r) = d",
								By(onSide, port_map.PortBoundaryMember.At(n, p, d)))
							notSeamIndex := inner.Have(
								"r is not the seam index",
								"r ≠ c",
								By(Normalized, offSeam, visit))
							outerIndex := inner.Have(
								"e visits d at L(r)",
								"L(r) < N ∧ e(L(r)) = d",
								By(Normalized, notSeamIndex, visit, relabel.At(r)))
							sideValue := inner.Have(
								"the side word reads x(L(r)) at d",
								"Σ_{j∈{j:num | j < n ∧ p(j) = d}} COND(j = c, k, x(L(j))) = x(L(r))",
								By(notSeamIndex, visit, sideWord[0].At(r)))
							outerValue := inner.Have(
								"the outer word reads x(L(r)) at d",
								"sum({i:num | i < N ∧ e(i) = d}, x) = x(L(r))",
								By(outerIndex, outerWord[0].At(L.Apply(r))))
							inner.Show(
								"both read x(L(r))",
								By(notSeam, outerValue, sideValue))
						})
					sub.Otherwise(
						"off the boundary of p neither word labels d",
						func(inner *Argument, offSide Fact) {
							offOuter := inner.Have(
								"d is off the boundary of e too",
								"d ∉ port_boundary(N, e)",
								By(offSide, inD, outside))
							sideZero := inner.Have(
								"the side word reads nothing at d",
								"Σ_{j∈{j:num | j < n ∧ p(j) = d}} COND(j = c, k, x(L(j))) = 0",
								By(offSide, sideWord[1]))
							outerZero := inner.Have(
								"the outer word reads nothing at d",
								"sum({i:num | i < N ∧ e(i) = d}, x) = 0",
								By(offOuter, outerWord[1]))
							inner.Show(
								"both read zero",
								By(notSeam, outerZero, sideZero))
						})
				})
		})

	return ctx.Theorem(headline, func(
		arg *Argument,
		V, W *Expr[Set[Nat]],
		σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		a, b, m, h *Expr[Nat],
		p, q *Arrow[Nat, Prod[Nat, Nat]],
		f *Arrow2[Nat, Fun[Nat, Nat], Int],
		x *Arrow[Nat, Nat],
		portMapV, diskV, injectiveV, openV, portMapW, diskW, injectiveW, openW, disjoint Fact,
	) {
		spliced := arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«spliced walk»")
		labelRange := arg.TermAs[Nat]("2 ^ h")
		leftSeam := arg.TermAs[Prod[Nat, Nat]]("p(a)")
		rightSeam := arg.TermAs[Prod[Nat, Nat]]("q(0)")
		firstLength := arg.TermAs[Nat]("a + 1 + b")
		secondLength := arg.TermAs[Nat]("1 + m")
		splicedLength := arg.TermAs[Nat]("a + m + b")
		boundary := arg.Have(
			"the spliced boundary is the two boundaries without the seam darts",
			"port_boundary(a + m + b, «spliced walk») = "+
				"port_boundary(a + 1 + b, p) ∖ {p(a)} ∪ (port_boundary(1 + m, q) ∖ {q(0)})",
			By(injectiveV, injectiveW, At(splicedBoundary, a, b, m, p, q)))
		splicedInjective := arg.Have(
			"the spliced walk is injective",
			"injective_on({i:num | i < a + m + b}, «spliced walk»)",
			By(
				portMapV,
				diskV,
				injectiveV,
				openV,
				portMapW,
				diskW,
				injectiveW,
				openW,
				disjoint,
				At(PortDiskSplice, V, W, σ, τ, a, b, m, p, q)))
		seamIndices := arg.Have(
			"both seam darts have marked indices",
			"a < a + 1 + b ∧ 0 < 1 + m",
			ByArith())
		leftSeamMarked := arg.Have(
			"the left seam dart lies on the first boundary",
			"p(a) ∈ port_boundary(a + 1 + b, p)",
			By(seamIndices, port_map.PortBoundaryMember.At(firstLength, p, leftSeam)))
		rightSeamMarked := arg.Have(
			"the right seam dart lies on the second boundary",
			"q(0) ∈ port_boundary(1 + m, q)",
			By(seamIndices, port_map.PortBoundaryMember.At(secondLength, q, rightSeam)))
		seamOpen := arg.Have(
			"the seam darts are open, and the two vertex sets are disjoint",
			"p(a) ∈ port_open(V, σ) ∧ q(0) ∈ port_open(W, τ) ∧ disjoint(V, W)",
			BySets(leftSeamMarked, rightSeamMarked, openV, openW, disjoint))
		dartsDisjoint := arg.Have(
			"disjoint vertex sets have disjoint darts",
			"disjoint(port_darts(V), port_darts(W))",
			By(seamOpen, port_map.PortDartsDisjoint.At(V, W)))
		openInDarts := arg.Have(
			"open darts are darts",
			"port_open(V, σ) ⊆ port_darts(V) ∧ port_open(W, τ) ⊆ port_darts(W)",
			Unfold(port_map.PortOpenDef),
			BySets())
		openDisjoint := arg.Have(
			"so the open darts of the two sides are disjoint",
			"port_open(V, σ) ∩ port_open(W, τ) = ∅",
			BySets(openInDarts, dartsDisjoint))
		outerOpen := arg.Have(
			"each seam dart is closed on the other side, and an "+
				"open dart off its own boundary stays off the spliced one",
			"q(0) ∉ port_open(V, σ) ∧ "+
				"p(a) ∉ port_open(W, τ) ∧ "+
				"(∀d:prod(num, num). "+
				"    d ∈ port_open(V, σ) ∧ d ∉ port_boundary(a + 1 + b, p) ⇒ "+
				"    d ∉ port_boundary(a + m + b, «spliced walk»)) ∧ "+
				"(∀d:prod(num, num). "+
				"    d ∈ port_open(W, τ) ∧ d ∉ port_boundary(1 + m, q) ⇒ "+
				"    d ∉ port_boundary(a + m + b, «spliced walk»))",
			BySets(openDisjoint, boundary, leftSeamMarked, rightSeamMarked, openV, openW))
		firstIndices := arg.Have(
			"a port of the first boundary other than a moves to COND(i < a, i, i - 1 + m), at the same dart",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < a + 1 + b",
					"i ≠ a",
				},
				Conclusion: "COND(i < a, i, i - 1 + m) < a + m + b ∧ " +
					"«spliced walk»(COND(i < a, i, i - 1 + m)) = p(i)",
			},
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				kept := sub.Assume()
				sub.Show(
					"by the index arithmetic of the splice",
					By(kept, At(boundaryIndices, a, b, m, i), At(outerPorts, a, b, m, i, p, q)))
			}))
		secondIndices := arg.Have(
			"a port of the second boundary other than 0 moves to a + (i - 1), at the same dart",
			"∀i:num. i < 1 + m ∧ i ≠ 0 ⇒ a + (i - 1) < a + m + b ∧ «spliced walk»(a + (i - 1)) = q(i)",
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				inserted := sub.Assume()
				positive := sub.Have(
					"the index lies strictly between 0 and 1 + m",
					"0 < i ∧ i < 1 + m",
					ByArith(inserted))
				sub.Show(
					"by the index arithmetic of the splice",
					By(positive, At(boundaryIndices, a, b, m, i), At(outerPorts, a, b, m, i, p, q)))
			}))
		leftLabels := arg.Have(
			"at an open dart of V the first side's word reads the "+
				"seam label at the seam and the spliced label elsewhere",
			Statement{
				Binders: "∀k:num. ∀d:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_open(V, σ)",
				},
				Conclusion: "Σ_{i∈{i:num | i < a + 1 + b ∧ p(i) = d}} COND(i = a, k, x(COND(i < a, i, i - 1 + m))) = " +
					"COND(d ∈ {p(a), q(0)}, k, «spliced labels»(d))",
			},
			Derive(func(sub *Argument) {
				k := sub.FixAs[Nat]("k")
				d := sub.FixAs[Prod[Nat, Nat]]("d")
				onOpen := sub.Assume()
				sub.Show(
					"the first boundary and the spliced walk visit the same open darts of V off the seam",
					By(
						seamIndices,
						splicedInjective,
						outerOpen,
						injectiveV,
						firstIndices,
						onOpen,
						At(
							sideLabels,
							sub.TermAs[Set[Prod[Nat, Nat]]]("port_open(V, σ)"),
							firstLength,
							splicedLength,
							a,
							k,
							p,
							spliced,
							sub.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < a, i, i - 1 + m)"),
							rightSeam,
							x,
							d)))
			}))
		rightLabels := arg.Have(
			"at an open dart of W the second side's word reads the "+
				"seam label at the seam and the spliced label elsewhere",
			Statement{
				Binders: "∀k:num. ∀d:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_open(W, τ)",
				},
				Conclusion: "Σ_{i∈{i:num | i < 1 + m ∧ q(i) = d}} COND(i = 0, k, x(a + (i - 1))) = " +
					"COND(d ∈ {q(0), p(a)}, k, «spliced labels»(d))",
			},
			Derive(func(sub *Argument) {
				k := sub.FixAs[Nat]("k")
				d := sub.FixAs[Prod[Nat, Nat]]("d")
				onOpen := sub.Assume()
				sub.Show(
					"the second boundary and the spliced walk visit the same open darts of W off the seam",
					By(
						seamIndices,
						splicedInjective,
						outerOpen,
						injectiveW,
						secondIndices,
						onOpen,
						At(
							sideLabels,
							sub.TermAs[Set[Prod[Nat, Nat]]]("port_open(W, τ)"),
							secondLength,
							splicedLength,
							sub.TermAs[Nat]("0"),
							k,
							q,
							spliced,
							sub.TermAs[Fun[Nat, Nat]]("λi:num. a + (i - 1)"),
							leftSeam,
							x,
							d)))
			}))
		leftContraction := arg.Have(
			"so the first side contracts the same at its own word and at the spliced labels",
			"∀k:num. "+
				"    port_contract(V, "+
				"        σ, "+
				"        2 ^ h, "+
				"        f, "+
				"        λd:prod(num, num). "+
				"            Σ_{i∈{i:num | i < a + 1 + b ∧ p(i) = d}} COND(i = a, k, x(COND(i < a, i, i - 1 + m)))) = "+
				"    port_contract(V, "+
				"        σ, "+
				"        2 ^ h, "+
				"        f, "+
				"        λd:prod(num, num). COND(d ∈ {p(a), q(0)}, k, «spliced labels»(d)))",
			Derive(func(sub *Argument) {
				sub.FixAs[Nat]("k")
				sub.Show(
					"a contraction reads its labels at the open darts only",
					By(
						leftLabels,
						At(
							PortContractOpenLabels,
							V,
							σ,
							labelRange,
							f,
							sub.TermAs[Fun[Prod[Nat, Nat], Nat]](
								"λd:prod(num, num). "+
									"    Σ_{i∈{i:num | i < a + 1 + b ∧ p(i) = d}} COND(i = a, k, x(COND(i < a, i, i - 1 + m)))"),
							sub.TermAs[Fun[Prod[Nat, Nat], Nat]](
								"λd:prod(num, num). COND(d ∈ {p(a), q(0)}, k, «spliced labels»(d))"))))
			}))
		rightContraction := arg.Have(
			"and so does the second side",
			"∀k:num. "+
				"    port_contract(W, "+
				"        τ, "+
				"        2 ^ h, "+
				"        f, "+
				"        λd:prod(num, num). "+
				"            Σ_{i∈{i:num | i < 1 + m ∧ q(i) = d}} COND(i = 0, k, x(a + (i - 1)))) = "+
				"    port_contract(W, "+
				"        τ, "+
				"        2 ^ h, "+
				"        f, "+
				"        λd:prod(num, num). COND(d ∈ {q(0), p(a)}, k, «spliced labels»(d)))",
			Derive(func(sub *Argument) {
				sub.FixAs[Nat]("k")
				sub.Show(
					"a contraction reads its labels at the open darts only",
					By(
						rightLabels,
						At(
							PortContractOpenLabels,
							W,
							τ,
							labelRange,
							f,
							sub.TermAs[Fun[Prod[Nat, Nat], Nat]](
								"λd:prod(num, num). Σ_{i∈{i:num | i < 1 + m ∧ q(i) = d}} COND(i = 0, k, x(a + (i - 1)))"),
							sub.TermAs[Fun[Prod[Nat, Nat], Nat]](
								"λd:prod(num, num). COND(d ∈ {q(0), p(a)}, k, «spliced labels»(d))"))))
			}))
		sewnContraction := arg.Have(
			"the sewn contraction sums the products of the two sides over the common seam label",
			"port_contract(V ∪ W, «sewn map», 2 ^ h, f, «spliced labels») = "+
				"Σ_{k<2 ^ h} port_contract(V, σ, 2 ^ h, f, λd:prod(num, num). COND(d ∈ {p(a), q(0)}, k, «spliced labels»(d))) * "+
				"port_contract(W, τ, 2 ^ h, f, λd:prod(num, num). COND(d ∈ {p(a), q(0)}, k, «spliced labels»(d)))",
			By(
				portMapV,
				portMapW,
				seamOpen,
				At(
					PortContractSewing,
					V,
					W,
					σ,
					τ,
					leftSeam,
					rightSeam,
					labelRange,
					f,
					arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("«spliced labels»"))))
		seamPair := arg.Have(
			"the two orders name the same pair of seam darts",
			"{p(a), q(0)} = {q(0), p(a)}",
			BySets())
		summands := arg.Have(
			"at every seam label the products of the two sides agree in both labellings",
			"(λk:num. "+
				"    port_contract(V, "+
				"        σ, "+
				"        2 ^ h, "+
				"        f, "+
				"        λd:prod(num, num). COND(d ∈ {p(a), q(0)}, k, «spliced labels»(d))) * "+
				"    port_contract(W, "+
				"        τ, "+
				"        2 ^ h, "+
				"        f, "+
				"        λd:prod(num, num). COND(d ∈ {p(a), q(0)}, k, «spliced labels»(d)))) = "+
				"λk:num. "+
				"    port_contract(V, "+
				"        σ, "+
				"        2 ^ h, "+
				"        f, "+
				"        λd:prod(num, num). "+
				"            Σ_{i∈{i:num | i < a + 1 + b ∧ p(i) = d}} COND(i = a, k, x(COND(i < a, i, i - 1 + m)))) * "+
				"    port_contract(W, "+
				"        τ, "+
				"        2 ^ h, "+
				"        f, "+
				"        λd:prod(num, num). Σ_{i∈{i:num | i < 1 + m ∧ q(i) = d}} COND(i = 0, k, x(a + (i - 1))))",
			Funext(),
			Derive(func(sub *Argument) {
				k := sub.FixAs[Nat]("k")
				sub.Show(
					"each side reads the same labels at its open darts",
					By(leftContraction.At(k), rightContraction.At(k), seamPair))
			}))
		arg.Show(
			"the spliced boundary value sums the products of "+
				"the two sides' boundary values over the seam label",
			Unfold(DiskBoundaryValueDef),
			By(sewnContraction, summands))
	})
}

// BoundaryValueDeadStub — a boundary value vanishes at a word whose letter at a stub reaches 2^w,
// where the table of the stub's vertex refuses every labelling reaching 2^w at the stub's port. The
// stub is an open dart at a vertex of V and a port below 4, the boundary reads the letter there,
// the stubs being listed once each, and so the contraction vanishes (PortContractOpenVanishing).
var BoundaryValueDeadStub = boundaryValueDeadStubThm{family.Add(registry.ProofEntry{
	Name: "BoundaryValueDeadStub",
	Key:  "prop_2502c8284b71a1a3",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀h w:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀y:(num → num). " +
			"∀k:num.",
		Hypotheses: []string{
			"finite(V)",
			"injective_on({j:num | j < s}, b)",
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			"k < s",
			"2 ^ w ≤ y(k)",
			"∀z:(num → num). fst(b(k)) ∈ V ∧ snd(b(k)) < 4 ∧ 2 ^ w ≤ z(snd(b(k))) ⇒ f(fst(b(k)), z) = 0",
		},
		Conclusion: "disk_boundary_value(V, σ, s, b, h, f, y) = 0",
		Abbrev: Abbrev{
			{Name: "labels", Text: "λd:prod(num, num). sum({j:num | j < s ∧ b(j) = d}, y)"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			h, w *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			y *Arrow[Nat, Nat],
			k *Expr[Nat],
			finite, listed, opened, stub, large, refusing Fact,
		) {
			open := a.Have(
				"the stub b(k) is an open dart",
				"b(k) ∈ port_open(V, σ)",
				BySets(
					stub,
					opened,
					set_image.FunInImage.At(
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b"), a.TermAs[Set[Nat]]("{j:num | j < s}"), k),
					port_map.PortBoundaryDef))
			port := a.Have(
				"at a vertex of V and a port below 4",
				"fst(b(k)) ∈ V ∧ snd(b(k)) < 4",
				By(stub, opened, At(port_map.PortBoundaryOpenStub, V, σ, s, k, b)))
			refused := a.Have(
				"so the table of its vertex refuses every labelling that reads y(k) at its port",
				"∀z:(num → num). z(snd(b(k))) = y(k) ⇒ f(fst(b(k)), z) = 0",
				By(port, large, refusing))
			read := a.Have(
				"the boundary reads y(k) there, the stubs being listed once each",
				"«labels»(b(k)) = y(k)",
				By(stub, listed, At(PortBoundaryLabels, s, b, y)))
			a.Show(
				"so the contraction vanishes at the stub",
				Unfold(DiskBoundaryValueDef),
				By(
					finite,
					refused,
					read,
					open,
					At(
						PortContractOpenVanishing,
						V,
						σ,
						a.TermAs[Nat]("2 ^ h"),
						f,
						a.TermAs[Fun[Prod[Nat, Nat], Nat]]("«labels»"),
						a.TermAs[Prod[Nat, Nat]]("b(k)"))))
		}),
})}

// BoundaryValueStubMask — at a word whose letters lie below 2^w, tables masked to labels below
// 2^h, and below 2^w at the stubs, have over any wider alphabet 2^H the boundary value the tables
// have over 2^h. Every stub carries its letter, below 2^w, so wherever the open darts of a vertex
// read the boundary the stub clause of the mask holds and the masked table is the table cut at 2^h
// (PortContractOpenCongruence), which contracts over 2^H as the table does over 2^h
// (PortContractTruncate).
var BoundaryValueStubMask = boundaryValueStubMaskThm{family.Add(registry.ProofEntry{
	Name: "BoundaryValueStubMask",
	Key:  "prop_7ef9cbfe850487d6",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀w h H:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀y:(num → num).",
		Hypotheses: []string{
			"finite(V)",
			"injective_on({j:num | j < s}, b)",
			"port_boundary(s, b) ⊆ port_open(V, σ)",
			"h ≤ H",
			"∀k:num. k < s ⇒ y(k) < 2 ^ w",
		},
		Conclusion: "disk_boundary_value(V, σ, s, b, H, «masked», y) = " +
			"disk_boundary_value(V, σ, s, b, h, f, y)",
		Abbrev: Abbrev{
			{Name: "masked", Text: "λv:num. λz:(num → num). " +
				"    COND((∀p:num. p < 4 ⇒ z(p) < 2 ^ h) ∧ " +
				"        (∀p:num. p < 4 ∧ (v, p) ∈ port_boundary(s, b) ⇒ z(p) < 2 ^ w), " +
				"        f(v, z), " +
				"        0)"},
			{Name: "cut", Text: "λv:num. λz:(num → num). COND(∀p:num. p < 4 ⇒ z(p) < 2 ^ h, f(v, z), 0)"},
			{Name: "labels", Text: "λd:prod(num, num). sum({j:num | j < s ∧ b(j) = d}, y)"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			w, h, H *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			y *Arrow[Nat, Nat],
			finite, listed, opened, wider, below Fact,
		) {
			stubs := a.Have(
				"every stub carries its letter, below 2^w",
				"∀d:prod(num, num). d ∈ port_boundary(s, b) ⇒ «labels»(d) < 2 ^ w",
				Derive(func(c *Argument) {
					c.FixAs[Prod[Nat, Nat]]("d")
					onBoundary := c.Assume()
					k, found := c.UnpackAs[Nat](c.Simplified(onBoundary, Fwd(port_map.PortBoundaryMember)), "k")
					c.Show(
						"the stub b(k) reads y(k)",
						By(below.At(k), listed, found, At(PortBoundaryLabels, s, b, y)))
				}))
			agree := a.Have(
				"wherever the open darts of a vertex read the boundary, the stub clause of the mask holds",
				Statement{
					Binders: "∀v:num. ∀z:(num → num).",
					Hypotheses: []string{
						"v ∈ V",
						"∀p:num. p < 4 ∧ (v, p) ∈ port_open(V, σ) ⇒ z(p) = «labels»((v, p))",
					},
					Conclusion: "«masked»(v, z) = «cut»(v, z)",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("v")
					c.FixAs[Fun[Nat, Nat]]("z")
					given := c.Conjuncts(
						c.Assume(),
						"v is a vertex of V",
						"its open darts read the boundary")
					reads := given[1]
					stubClause := c.Have(
						"each stub port of v reads a letter below 2^w",
						"∀p:num. p < 4 ∧ (v, p) ∈ port_boundary(s, b) ⇒ z(p) < 2 ^ w",
						Derive(func(e *Argument) {
							p := e.FixAs[Nat]("p")
							port := e.Assume()
							e.Show(
								"the stub is open, so z reads its letter there",
								By(reads.At(p), stubs.At(e.TermAs[Prod[Nat, Nat]]("(v, p)")), opened, port, set_basic.SubsetDef))
						}))
					c.Show(
						"so the masked table is the cut one",
						By(stubClause))
				}))
			a.Show(
				"so the masked tables contract over 2^H as the cut ones, and these as the tables over 2^h",
				Unfold(DiskBoundaryValueDef),
				By(
					finite,
					agree,
					wider,
					At(
						PortContractOpenCongruence,
						V,
						σ,
						a.TermAs[Nat]("2 ^ H"),
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«masked»"),
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«cut»"),
						a.TermAs[Fun[Prod[Nat, Nat], Nat]]("«labels»")),
					PortContractTruncate.At(V, σ, h, H, f, a.TermAs[Fun[Prod[Nat, Nat], Nat]]("«labels»"))))
		}),
})}
