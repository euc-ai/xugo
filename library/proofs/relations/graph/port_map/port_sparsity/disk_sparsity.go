package port_sparsity

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskSparse bounds the quotient arcs of a limited port map by averaging the selected slots over three-colourings.
var DiskSparse = diskSparseThm{family.Add(registry.ProofEntry{
	Name: "DiskSparse",
	Key:  "prop_fca3df00ea0aee94",
	Reading: "Limited(k) implies Sparse(k). Every connected partition and " +
		"subset S of its clusters have at most 200(#S+k) directed simple arcs.",
	Build: family.Sections(Statement{
		Binders: "∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀k:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_limited(V, σ, k)",
		},
		Conclusion: "port_sparse(V, σ, k)",
		Abbrev: Abbrev{
			{Name: "colour factors", Text: "λi:num. {j:num | j < 3}"},
			{Name: "colourings", Text: "λS:set(num). indexed_functions(S, λi:num. 0, «colour factors»)"},
			{Name: "prescribed colourings", Text: "λ(S:set(num)) (D:set(num)) (h:(num → num)). " +
				"    {c:(num → num) | c ∈ «colourings»(S) ∧ (∀v:num. v ∈ D ⇒ c(v) = h(v))}"},
			{Name: "selected slots", Text: "λ(A:set(prod(num, num))) (r:(num → num → num)) (u:num) (c:(num → num)). " +
				"    {i:num | " +
				"        2 * i + 1 < card(port_neighbours(A, u)) ∧ " +
				"        c(u) = 0 ∧ " +
				"        c(r(u, 2 * i)) = 1 ∧ " +
				"        c(r(u, 2 * i + 1)) = 2}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		rowLength := ctx.Lemma("∀n:num. n ≤ 2 * card({i:num | 2 * i + 1 < n}) + 1",
			func(a *Argument, n *Expr[Nat]) {
				division := a.Have(
					"divide the row length by two",
					"n = div(n, 2) * 2 + rem(n, 2) ∧ rem(n, 2) < 2",
					ByArith(nat_div_mod.Division.At(n, a.TermAs[Nat]("2"))))
				indices := a.Have(
					"a pair fits exactly below the quotient",
					"{i:num | 2 * i + 1 < n} = {i:num | i < div(n, 2)}",
					Simp(Fwd(set_basic.Extension)),
					a.ForEach(func(_ *Expr[Nat]) Action { return ByArith(division) }))
				count := a.Have(
					"the quotient counts complete pairs",
					"card({i:num | 2 * i + 1 < n}) = div(n, 2)",
					By(indices, num_segment.CardBelowStrict.At(a.TermAs[Nat]("div(n, 2)"))))
				a.Show(
					"the remainder leaves at most one entry",
					ByArith(division, count))
			})

		restrictedColourings := ctx.Lemma(Statement{
			Binders:    "∀S D:set(num). ∀h:(num → num).",
			Hypotheses: []string{"finite(S)", "D ⊆ S", "∀v:num. v ∈ D ⇒ h(v) < 3"},
			Conclusion: "has_size(«prescribed colourings»(S, D, h), 3 ^ card(S ∖ D))",
		}, func(a *Argument, S, D *Expr[Set[Nat]], h *Arrow[Nat, Nat], finite, subset, allowed Fact) {
			free, freeDef := a.LetAs[Set[Nat]]("Q", "S ∖ D")
			defaultColour, defaultDef := a.LetAs[Fun[Nat, Nat]]("z", "λi:num. COND(i ∈ D, h(i), 0)")
			factors := a.TermAs[Fun2[Nat, Nat, Bool]]("«colour factors»")
			three := a.TermAs[Nat]("3")
			finiteFree := a.Have(
				"the free coordinates form a finite set",
				"finite(Q)",
				By(Normalized, freeDef, finite, finite_set.FiniteDiff.At(S, D)))
			productSize := a.Have(
				"count the assignments on the free coordinates",
				"has_size(indexed_functions(Q, z, «colour factors»), Π_{i∈Q} card({j:num | j < 3}))",
				By(
					finiteFree,
					num_segment.FiniteBelowStrict.At(three),
					nat_product.HasSizeIndexedFunctions.At(free, defaultColour, factors)))
			power := a.Have(
				"each free coordinate contributes three choices",
				"Π_{i∈Q} card({j:num | j < 3}) = 3 ^ card(Q)",
				By(finiteFree, num_segment.CardBelowStrict.At(three), nat_product.NatProductConst.At(free, three)))
			restriction := a.Have(
				"prescribing colours leaves a function on the remaining coordinates",
				"«prescribed colourings»(S, D, h) = indexed_functions(Q, z, «colour factors»)",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					b.Do(freeDef.Rw(), defaultDef.Rw(), Simp(Fwd(indexed_functions.IndexedFunctionsDef)))
					pointwise := b.Have(
						"the two assignments impose the same conditions at each site",
						"∀i:num. "+
							"    (i ∈ S ⇒ x(i) < 3) ∧ (i ∉ S ⇒ x(i) = 0) ∧ (i ∈ D ⇒ x(i) = h(i)) ⇔ "+
							"    (i ∈ S ∖ D ⇒ x(i) < 3) ∧ (i ∉ S ∖ D ⇒ x(i) = COND(i ∈ D, h(i), 0))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]()
							c.Do(CondRewrite())
							c.Cases(c.TermAs[Bool]("i ∈ D"))
							c.When(
								"the prescribed colour is allowed",
								func(d *Argument, fixed Fact) {
									d.Show(
										"both descriptions prescribe the given value",
										BySets(fixed, subset, allowed.At(i)))
								})
							c.Otherwise(
								"the coordinate retains its original rule",
								func(d *Argument, free Fact) {
									d.Show(
										"free coordinates take a colour in S and default to zero outside S",
										BySets(free))
								})
						}))
					b.Iff()
					b.Forward(
						"a colouring with the prescribed values defines a free assignment",
						func(c *Argument, given Fact) {
							all := c.Have(
								"the free-coordinate rules hold at every site",
								"∀i:num. (i ∈ S ∖ D ⇒ x(i) < 3) ∧ (i ∉ S ∖ D ⇒ x(i) = COND(i ∈ D, h(i), 0))",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]()
									values := d.Have(
										"read the original colouring at this site",
										"(i ∈ S ⇒ x(i) < 3) ∧ (i ∉ S ⇒ x(i) = 0) ∧ (i ∈ D ⇒ x(i) = h(i))",
										BySets(given))
									d.Show(
										"apply the coordinate equivalence",
										By(values, pointwise.At(i)))
								}))
							c.Show(
								"assemble the free assignment",
								BySets(all))
						})
					b.Backward(
						"a free assignment extends with the prescribed values",
						func(c *Argument, given Fact) {
							all := c.Have(
								"the original colouring rules hold at every site",
								"∀i:num. (i ∈ S ⇒ x(i) < 3) ∧ (i ∉ S ⇒ x(i) = 0) ∧ (i ∈ D ⇒ x(i) = h(i))",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]()
									values := d.Have(
										"read the extended assignment at this site",
										"(i ∈ S ∖ D ⇒ x(i) < 3) ∧ (i ∉ S ∖ D ⇒ x(i) = COND(i ∈ D, h(i), 0))",
										BySets(given))
									d.Show(
										"apply the coordinate equivalence",
										By(values, pointwise.At(i)))
								}))
							c.Show(
								"assemble the prescribed colouring",
								BySets(all))
						})
				}))
			a.Show(
				"the free-coordinate product counts the prescribed colourings",
				By(restriction, power, productSize))
		})

		threeSites := ctx.Lemma(Statement{
			Binders:    "∀S:set(num). ∀u v w:num.",
			Hypotheses: []string{"finite(S)", "u ∈ S", "v ∈ S", "w ∈ S", "u ≠ v", "u ≠ w", "v ≠ w"},
			Conclusion: "card({c:(num → num) | c ∈ «colourings»(S) ∧ c(u) = 0 ∧ c(v) = 1 ∧ c(w) = 2}) = " +
				"3 ^ (card(S) - 3)",
		}, func(
			a *Argument,
			S *Expr[Set[Nat]],
			u, v, w *Expr[Nat],
			finite, uIn, vIn, wIn, uv, uw, vw Fact,
		) {
			sites, sitesDef := a.LetAs[Set[Nat]]("D", "{u, v, w}")
			rgb, rgbDef := a.LetAs[Fun[Nat, Nat]]("h", "λi:num. COND(i = u, 0, COND(i = v, 1, 2))")
			sitesIn := a.Have(
				"all three sites are in the vertex set",
				"D ⊆ S",
				sitesDef.Rw(),
				BySets(uIn, vIn, wIn))
			allowed := a.Have(
				"the prescribed values are colours",
				"∀i:num. i ∈ D ⇒ h(i) < 3",
				Derive(func(b *Argument) {
					b.FixAs[Nat]()
					b.Assume()
					b.Show(
						"every branch gives zero one or two",
						rgbDef.Rw(),
						CondRewrite(),
						ByArith())
				}))
			sized := a.Have(
				"count all completions of the prescription",
				"has_size(«prescribed colourings»(S, D, h), 3 ^ card(S ∖ D))",
				By(finite, sitesIn, allowed, At(restrictedColourings, S, sites, rgb)))
			siteCount := a.Have(
				"the prescribed sites are distinct",
				"card(D) = 3",
				sitesDef.Rw(),
				Derive(func(b *Argument) {
					tailFinite := b.Have(
						"the two remaining sites form a finite set",
						"finite({v, w})",
						By(finite_set.FiniteSing.At(w), finite_set.FiniteInsert.At(v, b.TermAs[Set[Nat]]("{w}"))))
					singletonFinite := b.Have(
						"the last site is a singleton",
						"finite({w})",
						By(finite_set.FiniteSing.At(w)))
					firstNew := b.Have(
						"the first site is outside the other two",
						"u ∉ {v, w}",
						BySets(uv, uw))
					secondNew := b.Have(
						"the second site differs from the last",
						"v ∉ {w}",
						BySets(vw))
					b.Show(
						"insert the three sites in turn",
						Simp(Fwd(cardinality.CardClauses), Fwd(cardinality.CardSing)),
						ByArith(tailFinite, singletonFinite, firstNew, secondNew))
				}))
			freeCount := a.Have(
				"three coordinates are removed from the free set",
				"card(S ∖ D) = card(S) - 3",
				By(Normalized, finite, sitesIn, siteCount, cardinality.CardDiff.At(S, sites)))
			colours := a.Have(
				"the prescription assigns red green and blue in order",
				"h(u) = 0 ∧ h(v) = 1 ∧ h(w) = 2",
				rgbDef.Rw(),
				CondRewrite(),
				By(uv, uw, vw))
			match := a.Have(
				"the prescription is equivalent to the three colour tests",
				"{c:(num → num) | c ∈ «colourings»(S) ∧ c(u) = 0 ∧ c(v) = 1 ∧ c(w) = 2} = "+
					"«prescribed colourings»(S, D, h)",
				sitesDef.Rw(),
				Simp(Fwd(set_basic.Extension)),
				a.ForEach(func(_ *Expr[Fun[Nat, Nat]]) Action {
					return BySets(colours)
				}))
			a.Show(
				"the remaining coordinates give the same number of completions for every triple",
				By(match, freeCount, sized, cardinality.CardOfSized))
		})

		rowIncidences := ctx.Lemma(Statement{
			Binders:    "∀T:set(num). ∀C:set(B). ∀R:(num → B → bool). ∀q:num.",
			Hypotheses: []string{"finite(T)", "finite(C)", "∀i:num. i ∈ T ⇒ card({c:B | c ∈ C ∧ R(i, c)}) = q"},
			Conclusion: "Σ_{c∈C} card({i:num | i ∈ T ∧ R(i, c)}) = card(T) * q",
		}, func(
			a *Argument,
			T *Expr[Set[Nat]],
			C *Expr[Set[B]],
			R *Arrow2[Nat, B, Bool],
			q *Expr[Nat],
			finiteT, finiteC, multiplicity Fact,
		) {
			swapped := a.Have(
				"count the row incidences in both orders",
				"Σ_{i∈T} card({c:B | c ∈ C ∧ R(i, c)}) = Σ_{c∈C} card({i:num | i ∈ T ∧ R(i, c)})",
				By(finiteT, finiteC, nat_sum.DoubleCounting.At(T, C, R)))
			constant := a.Have(
				"each pair has the same multiplicity",
				"Σ_{i∈T} card({c:B | c ∈ C ∧ R(i, c)}) = Σ_{i∈T} q",
				By(
					multiplicity,
					nat_sum.Congruence.At(T,
						a.TermAs[Fun[Nat, Nat]]("λi:num. card({c:B | c ∈ C ∧ R(i, c)})"),
						a.TermAs[Fun[Nat, Nat]]("λi:num. q"))))
			a.Show(
				"the incidence count is the number of pairs times their multiplicity",
				By(finiteT, swapped, constant, nat_sum.SumConst.At(T, q)))
		})

		return ctx.Theorem(headline, func(a *Argument,
			V *Expr[Set[Nat]], σ *Arrow[dart, dart], k *Expr[Nat], portMap, limited Fact,
		) {
			a.Show(
				"bound the arc count of every selected quotient",
				Unfold(port_map.PortSparseDef),
				Derive(func(b *Argument) {
					p := b.FixAs[Fun[Nat, Nat]]()
					S := b.FixAs[Set[Nat]]()
					selection := b.Assume()
					parts := b.Conjuncts(
						selection,
						"the clusters are connected",
						"the labels occur in the partition")
					clusters, selected := parts[0], parts[1]
					finite := b.Have(
						"the selected labels lie in the image of the finitely many vertices",
						"finite(S)",
						By(portMap, port_map.PortMapOnDef.At(V, σ), selected, At(port_map.FiniteSubsetOfImage, V, p, S)))
					r, rows := b.ObtainAs[Fun2[Nat, Nat, Nat]](
						"the quotient inherits a row enumeration",
						"∃r:(num → num → num). port_rows(S, port_arcs(V, σ, p, S), k, r)",
						By(portMap, clusters, selected, limited, ContractFlow.At(V, σ, p, S, k)))
					A, arcDef := b.LetAs[dartSet]("A", "port_arcs(V, σ, p, S)")
					_, neighbourDef := b.LetAs[Fun[Nat, Set[Nat]]]("N", "λu:num. port_neighbours(A, u)")
					d, degreeDef := b.LetAs[Fun[Nat, Nat]]("d", "λu:num. card(N(u))")
					_, slotDef := b.LetAs[Fun[Nat, Set[Nat]]]("T", "λu:num. {i:num | 2 * i + 1 < d(u)}")
					_, patternDef := b.LetAs[Fun[Nat, Fun2[Nat, Fun[Nat, Nat], Bool]]]("R",
						"λu i:num. λc:(num → num). c(u) = 0 ∧ c(r(u, 2 * i)) = 1 ∧ c(r(u, 2 * i + 1)) = 2")
					C, colourDef := b.LetAs[Set[Fun[Nat, Nat]]]("C", "«colourings»(S)")
					q, multiplicityDef := b.LetAs[Nat]("q", "3 ^ (card(S) - 3)")
					budget, budgetDef := b.LetAs[Nat]("b", "2 * card(S) + k")
					F, countDef := b.LetAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("F",
						"λu:num. λc:(num → num). card({i:num | i ∈ T(u) ∧ R(u, i, c)})")
					endpoints := b.Have(
						"quotient arcs join distinct selected vertices",
						"∀u v:num. (u, v) ∈ A ⇒ u ∈ S ∧ v ∈ S ∧ u ≠ v",
						Derive(func(c *Argument) {
							u := c.FixAs[Nat]()
							v := c.FixAs[Nat]()
							arc := c.Assume()
							c.Show(
								"read the two endpoints",
								By(
									Normalized,
									arc,
									arcDef,
									At(port_map.PortArcMember, V, σ, p, S, c.TermAs[dart]("(u, v)")),
									pairs.Fst.At(u, v),
									pairs.Snd.At(u, v)))
						}))
					finiteArcs := b.Have(
						"the arcs among finitely many labels are finitely many",
						"finite(A)",
						By(Normalized, finite, arcDef, At(port_map.PortArcsFinite, V, σ, p, S)))
					laid := b.Have(
						"the arcs are the neighbourhoods laid over their sources",
						"A = {(u, v) | u:num, v:num | u ∈ S ∧ v ∈ port_neighbours(A, u)}",
						Simp(Fwd(set_basic.Extension), Fwd(port_map.PortNeighboursDef)),
						b.ForEach(func(e *Expr[dart]) Action {
							return BySets(endpoints, pairs.PairEta.At(e), pairs.Fst, pairs.Snd)
						}))
					degrees := b.Have(
						"directed arcs are counted once by the degrees",
						"card(A) = nat_sum(S, d)",
						By(
							neighbourDef,
							degreeDef,
							finite,
							finiteArcs,
							laid,
							At(port_map.PortNeighboursFinite, A),
							At(port_map.CardProductDependent, S, b.TermAs[Fun[Nat, Set[Nat]]]("port_neighbours(A)"))))

					three := b.TermAs[Nat]("3")
					factors := b.TermAs[Fun2[Nat, Nat, Bool]]("«colour factors»")
					colourSize := b.Have(
						"every site may have any of three colours",
						"has_size(C, 3 ^ card(S))",
						colourDef.Rw(),
						Derive(func(c *Argument) {
							power := c.Have(
								"the product of the colour counts is a power of three",
								"Π_{i∈S} card({j:num | j < 3}) = 3 ^ card(S)",
								By(finite, num_segment.CardBelowStrict.At(three), nat_product.NatProductConst.At(S, three)))
							c.Show(
								"take the product of the finite colour sets",
								By(
									finite,
									power,
									num_segment.FiniteBelowStrict.At(three),
									nat_product.HasSizeIndexedFunctions.At(S, c.TermAs[Fun[Nat, Nat]]("λi:num. 0"), factors)))
						}))
					colourData := b.Conjuncts(
						b.Unfolded(colourSize, cardinality.HasSizeDef),
						"the colouring space is finite",
						"the colouring count is a power of three")
					finiteColours, colourCount := colourData[0], colourData[1]
					positive := b.Have(
						"the completion count is positive",
						"0 < q",
						ByArith(multiplicityDef, nat_order.PowPositive.At(three, b.TermAs[Nat]("card(S) - 3"))))
					colourBound := b.Have(
						"the total colouring count is at most twenty-seven times the completion count",
						"card(C) ≤ 27 * q",
						Derive(func(c *Argument) {
							exponent := c.TermAs[Nat]("card(S) - 3")
							bound := c.Have(
								"the clamped complement exponent plus three is at least the number of sites",
								"card(S) ≤ 3 + (card(S) - 3)",
								ByArith())
							powerOrder := c.Have(
								"the power of three increases with the exponent",
								"3 ^ card(S) ≤ 3 ^ (3 + (card(S) - 3))",
								ByArith(
									bound,
									nat_order.LessEqPow.At(three, c.TermAs[Nat]("card(S)"),
										c.TermAs[Nat]("3 + (card(S) - 3)"))))
							scale := c.Have(
								"restoring three coordinates contributes a factor of twenty-seven",
								"3 ^ (3 + (card(S) - 3)) = 27 * q",
								ByArith(multiplicityDef, nat_arith.PowAdd.At(three, three, exponent)))
							c.Show(
								"compare the full count to the scaled completion count",
								ByArith(colourCount, powerOrder, scale))
						}))

					enumeration := b.Conjuncts(
						b.Unfolded(rows, port_map.PortRowsDef),
						"each row enumerates its neighbours",
						"row areas satisfy the inherited tests")[0]
					enumerates := b.Have(
						"the row maps its degree interval onto the neighbours",
						"∀u:num. u ∈ S ⇒ image(r(u), {i:num | i < d(u)}) = N(u)",
						Derive(func(c *Argument) {
							u := c.FixAs[Nat]()
							inS := c.Assume()
							c.Show(
								"read the inherited enumeration for this row",
								By(neighbourDef, degreeDef, inS, enumeration.At(u)))
						}))
					finiteSlots := b.Have(
						"every candidate slot set is finite",
						"∀u:num. finite(T(u))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]()
							domain := c.TermAs[Set[Nat]]("{i:num | i < d(u)}")
							subset := c.Have(
								"each complete pair is indexed below the row length",
								"T(u) ⊆ {i:num | i < d(u)}",
								slotDef.Rw(),
								Simp(Fwd(set_basic.SubsetDef)),
								Derive(func(e *Argument) {
									e.FixAs[Nat]()
									inSlots := e.Assume()
									e.Show(
										"the first pair index is smaller than its last position",
										ByArith(inSlots))
								}))
							c.Show(
								"bound the slot set by the finite degree interval",
								By(
									subset,
									num_segment.FiniteBelowStrict.At(c.TermAs[Nat]("d(u)")),
									finite_set.FiniteSubset.At(c.TermAs[Set[Nat]]("T(u)"), domain)))
						}))
					rowAverage := b.Have(
						"each complete pair is counted by exactly q colourings",
						"∀u:num. u ∈ S ⇒ (Σ_{c∈C} F(u, c)) = card(T(u)) * q",
						Derive(func(c *Argument) {
							u := c.FixAs[Nat]()
							inS := c.Assume()
							row := c.TermAs[Fun[Nat, Nat]]("r(u)")
							image := c.Have(
								"the row lists all the neighbours",
								"image(r(u), {i:num | i < d(u)}) = N(u)",
								By(inS, enumerates.At(u)))
							injective := c.Have(
								"the row enumerates its neighbours without repetition",
								"injective_on({i:num | i < d(u)}, r(u))",
								By(Normalized, degreeDef, image, At(port_map.ListingInjective, c.TermAs[Set[Nat]]("N(u)"), row)))
							enters := c.Have(
								"a row entry in its degree interval is a neighbour",
								"∀j:num. j < d(u) ⇒ r(u, j) ∈ N(u)",
								Derive(func(e *Argument) {
									j := e.FixAs[Nat]()
									below := e.Assume()
									inImage := e.Have(
										"this index exhibits its row entry in the image",
										"r(u, j) ∈ image(r(u), {i:num | i < d(u)})",
										Simp(Fwd(set_basic.InImage)),
										Derive(func(f *Argument) {
											f.Take(j)
											f.Show(
												"the index is in the degree interval",
												BySets(below))
										}))
									e.Show(
										"the row image equals the neighbours",
										By(inImage, image))
								}))
							uniform := c.Have(
								"a slot prescribes the colours of three distinct vertices",
								"∀i:num. i ∈ T(u) ⇒ card({c:(num → num) | c ∈ C ∧ R(u, i, c)}) = q",
								Derive(func(e *Argument) {
									e.FixAs[Nat]()
									inT := e.Assume()
									v, firstDef := e.LetAs[Nat]("v", "r(u, 2 * i)")
									w, secondDef := e.LetAs[Nat]("w", "r(u, 2 * i + 1)")
									first := e.TermAs[Nat]("2 * i")
									second := e.TermAs[Nat]("2 * i + 1")
									upper := e.Have(
										"the second position fits in the row",
										"2 * i + 1 < d(u)",
										BySets(e.Simplified(inT, Fwd(slotDef))))
									lower := e.Have(
										"the first position also fits in the row",
										"2 * i < d(u)",
										ByArith(upper))
									inRow := e.Have(
										"the two entries are neighbours of the centre",
										"v ∈ N(u) ∧ w ∈ N(u)",
										By(firstDef, secondDef, lower, upper, enters.At(first), enters.At(second)))
									arcMembership := e.Unfolded(e.Simplified(inRow, Fwd(neighbourDef)), port_map.PortNeighboursDef)
									valid := e.Have(
										"the two neighbours are selected and distinct from the centre",
										"v ∈ S ∧ w ∈ S ∧ u ≠ v ∧ u ≠ w",
										BySets(arcMembership, endpoints.At(u, v), endpoints.At(u, w)))
									distinctPositions := e.Have(
										"the consecutive positions differ",
										"2 * i ≠ 2 * i + 1",
										ByArith())
									different := e.Have(
										"the neighbours differ by injectivity of the row",
										"v ≠ w",
										BySets(
											firstDef,
											secondDef,
											lower,
											upper,
											distinctPositions,
											e.Unfolded(injective, functions.InjectiveOnDef).At(first, second)))
									e.Show(
										"the distinct sites leave the same number of free colour choices",
										patternDef.Rw(),
										firstDef.RwRev(),
										secondDef.RwRev(),
										By(
											Normalized,
											finite,
											inS,
											valid,
											different,
											colourDef,
											multiplicityDef,
											At(threeSites, S, u, v, w)))
								}))
							c.Show(
								"count the row incidences by its slots",
								By(
									Normalized,
									finiteColours,
									finiteSlots.At(u),
									uniform,
									countDef,
									At(
										rowIncidences, c.TermAs[Set[Nat]]("T(u)"), C, c.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("R(u)"), q)))
						}))
					perColour := b.Have(
						"each colouring selects at most the inherited slot budget",
						"∀c:(num → num). (Σ_{u∈S} F(u, c)) ≤ b",
						Derive(func(e *Argument) {
							colouring := e.FixAs[Fun[Nat, Nat]]()
							bound := e.Have(
								"the selected pairs satisfy the slot bound",
								"(Σ_{u∈S} card(«selected slots»(port_arcs(V, σ, p, S), r, u, c))) ≤ 2 * card(S) + k",
								By(finite, finiteArcs, rows, arcDef, At(SlotBound, S, A, k, r, colouring)))
							match := e.Have(
								"the incidence summand gives the same slot count",
								"∀u:num. u ∈ S ⇒ F(u, c) = card(«selected slots»(port_arcs(V, σ, p, S), r, u, c))",
								Derive(func(f *Argument) {
									f.FixAs[Nat]()
									f.Assume()
									sets := f.Have(
										"the two predicates select the same slots",
										"{i:num | i ∈ T(u) ∧ R(u, i, c)} = «selected slots»(port_arcs(V, σ, p, S), r, u, c)",
										slotDef.Rw(),
										patternDef.Rw(),
										degreeDef.Rw(),
										neighbourDef.Rw(),
										arcDef.Rw(),
										BySets())
									f.Show(
										"equal slot sets have equal counts",
										By(Normalized, sets, countDef))
								}))
							sums := e.Have(
								"summing the same slot counts gives the same result",
								"(Σ_{u∈S} F(u, c)) = (Σ_{u∈S} card(«selected slots»(port_arcs(V, σ, p, S), r, u, c)))",
								By(
									match,
									nat_sum.Congruence.At(S, e.TermAs[Fun[Nat, Nat]]("λu:num. F(u, c)"),
										e.TermAs[Fun[Nat, Nat]]("λu:num. card(«selected slots»(port_arcs(V, σ, p, S), r, u, c))"))))
							e.Show(
								"apply the slot budget to the incidence count",
								ByArith(budgetDef, bound, sums))
						}))

					L, colourSumDef := b.LetAs[Fun[Fun[Nat, Nat], Nat]]("L", "λc:(num → num). Σ_{u∈S} F(u, c)")
					H, slotCountDef := b.LetAs[Fun[Nat, Nat]]("H", "λu:num. card(T(u))")
					colourMajorant := b.Have(
						"sum the per-colouring bounds",
						"(Σ_{c∈C} L(c)) ≤ (Σ_{c∈C} b)",
						By(
							finiteColours,
							perColour,
							At(port_map.NatSumMonotone, C, L, b.TermAs[Fun[Fun[Nat, Nat], Nat]]("λc:(num → num). b"))))
					incidenceBound := b.Have(
						"the incidence count is bounded by the number of colourings times the budget",
						"(Σ_{c∈C} L(c)) ≤ card(C) * b",
						By(Normalized, finiteColours, colourMajorant, nat_sum.SumConst.At(C, budget)))
					swap := b.Have(
						"sum the incidences by row instead of by colouring",
						"(Σ_{c∈C} L(c)) = (Σ_{u∈S} Σ_{c∈C} F(u, c))",
						By(Normalized, finiteColours, finite, colourSumDef, nat_sum.Swap.At(S, C, F)))
					rowTotals := b.Have(
						"each row contributes q incidences per candidate pair",
						"(Σ_{u∈S} Σ_{c∈C} F(u, c)) = (Σ_{u∈S} (q * H(u)))",
						Derive(func(c *Argument) {
							weighted := c.Have(
								"put the common factor first in each row",
								"∀u:num. u ∈ S ⇒ (Σ_{c∈C} F(u, c)) = q * H(u)",
								Derive(func(e *Argument) {
									u := e.FixAs[Nat]()
									inS := e.Assume()
									e.Show(
										"commute the slot count with the multiplicity",
										By(Normalized, inS, rowAverage.At(u), nat_arith.MulSym.At(e.TermAs[Nat]("H(u)"), q)))
								}))
							c.Show(
								"replace the row totals by their weighted counts",
								By(
									weighted,
									nat_sum.Congruence.At(S, c.TermAs[Fun[Nat, Nat]]("λu:num. Σ_{c∈C} F(u, c)"),
										c.TermAs[Fun[Nat, Nat]]("λu:num. q * H(u)"))))
						}))
					weightedSlots := b.Have(
						"factor out the number of completions",
						"q * (Σ_{u∈S} H(u)) ≤ card(C) * b",
						By(finite, incidenceBound, swap, rowTotals, nat_sum.ScalarLeft.At(q, H, S)))
					weightedBound := b.Have(
						"the weighted budget has at most twenty-seven choices per completion",
						"card(C) * b ≤ q * (27 * b)",
						ByArith(
							colourBound,
							nat_order.LessEqMulMono.At(budget, b.TermAs[Nat]("card(C)"), b.TermAs[Nat]("27 * q"))))
					slotTotal := b.Have(
						"cancel the positive completion count",
						"(Σ_{u∈S} H(u)) ≤ 27 * b",
						ByArith(
							positive,
							weightedSlots,
							weightedBound,
							nat_order.LessEqMulCancel.At(q, b.TermAs[Nat]("Σ_{u∈S} H(u)"), b.TermAs[Nat]("27 * b"))))
					individual := b.Have(
						"each row has at most one unpaired entry",
						"∀u:num. u ∈ S ⇒ d(u) ≤ 2 * H(u) + 1",
						Derive(func(c *Argument) {
							c.FixAs[Nat]()
							c.Assume()
							c.Show(
								"count complete pairs and the possible final entry",
								slotCountDef.Rw(),
								slotDef.Rw(),
								By(At(rowLength, c.TermAs[Nat]("d(u)"))))
						}))
					summed := b.Have(
						"sum the paired and unpaired entries over all rows",
						"(Σ_{u∈S} d(u)) ≤ (Σ_{u∈S} (2 * H(u) + 1))",
						By(
							finite,
							individual,
							At(port_map.NatSumMonotone, S, d, b.TermAs[Fun[Nat, Nat]]("λu:num. 2 * H(u) + 1"))))
					split := b.Have(
						"each pair contributes two entries and the leftovers contribute at most one per row",
						"(Σ_{u∈S} (2 * H(u) + 1)) = 2 * (Σ_{u∈S} H(u)) + card(S)",
						By(
							finite,
							nat_sum.ScalarLeft.At(b.TermAs[Nat]("2"), H, S),
							nat_sum.SumOfOnes.At(S),
							nat_sum.Add.At(
								b.TermAs[Fun[Nat, Nat]]("λu:num. 2 * H(u)"), b.TermAs[Fun[Nat, Nat]]("λu:num. 1"), S)))
					b.Show(
						"the total arc count is at most two hundred times the vertex and test count",
						ByArith(slotTotal, summed, split, degrees, budgetDef))
				}))
		})
	}),
})}
