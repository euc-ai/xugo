package disk_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskTableChain — once j·w + u ≤ h, every table T bounded by 2^h, read on
// words of j + 1 letters whose first j lie below 2^w and whose last lies below
// 2^u, is the boundary value of a disk on the vertices 0, …, j with tables
// bounded by 2^h. By induction on j: a single vertex carries T itself as its
// table. For j + 1, a three-port merge vertex, sewn onto the last boundary
// position of a shorter disk, reads 1 exactly where the label k on its seam is
// x(j + 1)·2^w + x(j); the sum over k of the splice keeps that one label, which
// unpacks into x(j) and x(j + 1), so the shorter disk only has to read the
// table G that unpacks its last letter, a letter w + u wide.
var DiskTableChain = diskTableChainThm{family.Add(registry.ProofEntry{
	Name: "DiskTableChain",
	Key:  "prop_e787bbfc5a50f8a9",
	Build: family.Sections(Statement{
		Binders: "∀w h j u:num. ∀T:((num → num) → int).",
		Hypotheses: []string{
			"j * w + u ≤ h",
			"∀y:(num → num). |T(y)| ≤ 2 ^ h",
		},
		Conclusion: "∃σ:(prod(num, num) → prod(num, num)). " +
			"∃b:(num → prod(num, num)). " +
			"∃f:(num → (num → num) → int). " +
			"    port_map_on({v:num | v ≤ j}, σ) ∧ " +
			"    injective_on({i:num | i < j + 1}, b) ∧ " +
			"    port_boundary(j + 1, b) ⊆ port_open({v:num | v ≤ j}, σ) ∧ " +
			"    port_disk({v:num | v ≤ j}, σ, j + 1, b) ∧ " +
			"    (∀v:num. ∀z:(num → num). v ≤ j ⇒ |f(v, z)| ≤ 2 ^ h) ∧ " +
			"    (∀x:(num → num). " +
			"        (∀i:num. i < j ⇒ x(i) < 2 ^ w) ∧ x(j) < 2 ^ u ⇒ " +
			"        disk_boundary_value({v:num | v ≤ j}, σ, j + 1, b, h, f, x) = " +
			"        T(λi:num. COND(i < j + 1, x(i), 0)))",
		Abbrev: Abbrev{
			{Name: "shorter at", Text: "λk:num. " +
				"    disk_boundary_value({v:num | v ≤ j}, " +
				"        σ₀, " +
				"        j + 1, " +
				"        b₀, " +
				"        h, " +
				"        f', " +
				"        λi:num. COND(i = j, k, x(COND(i < j, i, i - 1 + 2))))"},
			{Name: "merge at", Text: "λk:num. " +
				"    disk_boundary_value({suc(j)}, " +
				"        λd:prod(num, num). d, " +
				"        3, " +
				"        λi:num. (suc(j), i), " +
				"        h, " +
				"        f', " +
				"        λi:num. COND(i = 0, k, x(j + (i - 1))))"},
		},
	}, diskTableChainSections),
})}

func diskTableChainSections(ctx *Script, headline string) *GoalStackNode {
	// Two letters, the low one below 2^w and the high one below 2^u, pack
	// into one label below 2^(w + u), from which division by 2^w unpacks them.
	packTwoLetters := ctx.Lemma(Statement{
		Binders: "∀w u p q:num.",
		Hypotheses: []string{
			"p < 2 ^ w",
			"q < 2 ^ u",
		},
		Conclusion: "div(q * 2 ^ w + p, 2 ^ w) = q ∧ " +
			"rem(q * 2 ^ w + p, 2 ^ w) = p ∧ " +
			"q * 2 ^ w + p < 2 ^ (w + u)",
	},
		func(a *Argument, w, u, p, q *Expr[Nat], low, high Fact) {
			scaled := a.Have(
				"q + 1 ≤ 2^u, so (q + 1)·2^w ≤ 2^u·2^w",
				"(q + 1) * 2 ^ w ≤ 2 ^ u * 2 ^ w",
				ByArith(high))
			a.Show(
				"p is the remainder below 2^w, and the label stays below 2^u·2^w = 2^(w + u)",
				SplitConj(
					Case(
						"division by 2^w returns q with remainder p",
						By(low, nat_div_mod.DivModUniq.At(a.TermAs[Nat]("q * 2 ^ w + p"), a.TermAs[Nat]("2 ^ w"), q, p))),
					Case(
						"the packed label lies below 2^(w + u)",
						ByArith(low, scaled, nat_arith.PowAdd.At(a.TermAs[Nat]("2"), w, u)))))
		})

	// A three-port vertex whose labels lie below 2^h reads its table at them:
	// port 0 carries the seam label k, ports 1 and 2 the letters x(j) and
	// x(j + 1).
	mergeVertexValue := ctx.Lemma(Statement{
		Binders: "∀v h j k:num. ∀f:(num → (num → num) → int). ∀x:(num → num).",
		Hypotheses: []string{
			"k < 2 ^ h",
			"x(j) < 2 ^ h",
			"x(j + 1) < 2 ^ h",
		},
		Conclusion: "disk_boundary_value({v}, " +
			"    λd:prod(num, num). d, " +
			"    3, " +
			"    λi:num. (v, i), " +
			"    h, " +
			"    f, " +
			"    λi:num. COND(i = 0, k, x(j + (i - 1)))) = " +
			"f(v, λi:num. COND(i < 3, COND(i = 0, k, x(j + (i - 1))), 0))",
	},
		func(
			a *Argument,
			v, h, j, k *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Nat, Nat],
			seam, first, second Fact,
		) {
			labels := a.Have(
				"the three marked ports carry labels below 2^h",
				"∀i:num. i < 3 ⇒ COND(i = 0, k, x(j + (i - 1))) < 2 ^ h",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					three := b.Assume()
					b.Cases(b.TermAs[Bool]("i = 0"))
					b.When(
						"port 0 carries the seam label k",
						func(c *Argument, zero Fact) {
							c.Show(
								"k lies below 2^h",
								ByArith(zero, seam))
						})
					b.Otherwise(
						"ports 1 and 2 carry the letters x(j) and x(j + 1)",
						func(c *Argument, notZero Fact) {
							c.Cases(c.TermAs[Bool]("i = 1"))
							c.When(
								"port 1 carries x(j)",
								func(d *Argument, one Fact) {
									d.Show(
										"x(j) lies below 2^h",
										ByArith(one, first))
								})
							c.Otherwise(
								"port 2 carries x(j + 1)",
								func(d *Argument, notOne Fact) {
									d.Show(
										"x(j + 1) lies below 2^h",
										ByArith(notZero, notOne, three, second))
								})
						})
				}))
			a.Show(
				"the one-vertex disk reads its table at the padded labels",
				By(
					labels,
					OneVertexDiskValue.At(
						v, a.TermAs[Nat]("3"), h, f, a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = 0, k, x(j + (i - 1)))"))))
		})

	return ctx.Theorem(headline, func(a *Argument, w, h *Expr[Nat]) {
		a.Induct("j")
		a.Base(
			"one vertex carries T as its table and reads it at its one port",
			func(b *Argument) {
				u := b.FixAs[Nat]("u")
				b.FixAs[Fun[Fun[Nat, Nat], Int]]("T")
				given := b.Conjuncts(
					b.Assume(),
					"the one letter fits the width h",
					"T is bounded by 2^h")
				budget, bounded := given[0], given[1]
				table := b.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λv:num. λz:(num → num). T(z)")
				b.Take(b.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d"))
				b.Take(b.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (0, i)"))
				b.Take(table)
				b.Show(
					"the vertex 0 with its first port marked, its table T, is the disk",
					Simp(Fwd(num_segment.BelowClauses)),
					SplitConj(
						Case(
							"a single vertex is a disk, and its table T is bounded by 2^h",
							By(bounded, OneVertexDisk.At(b.TermAs[Nat]("0"), b.TermAs[Nat]("1")))),
						Case(
							"its boundary value is T at the padded word",
							Derive(func(c *Argument) {
								x := c.FixAs[Fun[Nat, Nat]]("x")
								letter := c.Conjuncts(
									c.Assume(),
									"no letter comes before position 0",
									"the letter x(0) lies below 2^u")[1]
								inAlphabet := c.Have(
									"the one marked label lies below 2^u, so below 2^h",
									"∀i:num. i < 1 ⇒ x(i) < 2 ^ h",
									Derive(func(d *Argument) {
										d.FixAs[Nat]("i")
										marked := d.Assume()
										d.Show(
											"the only marked position is 0",
											ByArith(marked, letter, budget, nat_order.PowTwoMonotone.At(u, h)))
									}))
								c.Show(
									"the one-vertex disk reads its table T at the padded word",
									By(inAlphabet, OneVertexDiskValue.At(c.TermAs[Nat]("0"), c.TermAs[Nat]("1"), h, table, x)))
							}))))
			})
		a.Step(
			"a merge vertex sewn onto the last boundary position unpacks the wide last label into two letters",
			func(b *Argument, shorterChain Fact) {
				j := b.TermAs[Nat]("j")
				nextVertex := b.TermAs[Nat]("suc(j)")
				zero := b.TermAs[Nat]("0")
				two := b.TermAs[Nat]("2")
				positions := b.TermAs[Nat]("j + 1")
				u := b.FixAs[Nat]("u")
				wide := b.TermAs[Nat]("w + u")
				b.FixAs[Fun[Fun[Nat, Nat], Int]]("T")
				given := b.Conjuncts(
					b.Assume(),
					"the word fits the width h",
					"T is bounded by 2^h")
				budget, bounded := given[0], given[1]

				// The shorter disk reads T through the unpacking of its last label.
				G, unpacking := b.LetAs[Fun[Fun[Nat, Nat], Int]](
					"G",
					"λy:(num → num). "+
						"    T(λi:num. "+
						"            COND(i < j, "+
						"                y(i), "+
						"                COND(i = j, rem(y(j), 2 ^ w), COND(i = j + 1, div(y(j), 2 ^ w), 0))))")
				shorterBudget := b.Have(
					"the shorter word, its last letter w + u wide, fits the width h",
					"j * w + (w + u) ≤ h",
					ByArith(budget))
				boundedG := b.Have(
					"G is bounded by 2^h, as T is",
					"∀y:(num → num). |G(y)| ≤ 2 ^ h",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("y")
						c.Show(
							"G reads T at a word",
							unpacking.Rw(),
							By(bounded))
					}))
				σ, walk, f, shorter := b.Unpack3As[Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, Prod[Nat, Nat]], Fun2[Nat, Fun[Nat, Nat], Int]](
					GroupPremises(shorterBudget, boundedG, shorterChain.At(wide, G)),
					"σ₀", "b₀", "f₀")
				old := b.Conjuncts(
					shorter,
					"σ₀ is a port map on the vertices up to j",
					"b₀ is injective on its j + 1 positions",
					"b₀ runs through open darts",
					"(σ₀, b₀) is a disk",
					"the tables f₀ are bounded by 2^h",
					"the shorter disk reads G")
				oldMap, oldInjective, oldOpen, oldDisk, oldBounded, oldValue :=
					old[0], old[1], old[2], old[3], old[4], old[5]

				// The merge vertex suc(j) is sewn at the last boundary position j:
				// its port 0 to the dart b₀(j), its ports 1 and 2 taking the
				// positions j and j + 1 of the walk.
				sewn, sewnDef := b.LetAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
					"σ'",
					"λd:prod(num, num). "+
						"    COND(d = b₀(j), "+
						"        (suc(j), 0), "+
						"        COND(d = (suc(j), 0), b₀(j), COND(fst(d) ∈ {v:num | v ≤ j}, σ₀(d), d)))")
				spliced, splicedDef := b.LetAs[Fun[Nat, Prod[Nat, Nat]]](
					"b'",
					"λi:num. COND(i < j, b₀(i), COND(i < j + 2, (suc(j), 1 + (i - j)), b₀(1 + (i - 2))))")
				tables, tablesDef := b.LetAs[Fun2[Nat, Fun[Nat, Nat], Int]](
					"f'",
					"λv:num. λz:(num → num). "+
						"    COND(v = suc(j), COND(z(0) = z(2) * 2 ^ w + z(1), int_of_num(1), int_of_num(0)), f₀(v, z))")
				merge := b.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (suc(j), i)")
				identity := b.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d")
				oldVertices := b.TermAs[Set[Nat]]("{v:num | v ≤ j}")
				mergeVertex := b.TermAs[Set[Nat]]("{suc(j)}")

				mergeDisk := b.Have(
					"the merge vertex with its first three ports marked is a disk",
					"port_map_on({suc(j)}, λd:prod(num, num). d) ∧ "+
						"injective_on({i:num | i < 3}, λi:num. (suc(j), i)) ∧ "+
						"port_boundary(3, λi:num. (suc(j), i)) ⊆ port_open({suc(j)}, λd:prod(num, num). d) ∧ "+
						"port_disk({suc(j)}, λd:prod(num, num). d, 3, λi:num. (suc(j), i))",
					By(OneVertexDisk.At(nextVertex, b.TermAs[Nat]("3"))))
				notOld := b.Have(
					"no vertex up to j is suc(j)",
					"∀v:num. v ≤ j ⇒ v ≠ suc(j)",
					b.ForEach(func(v *Expr[Nat]) Action { return ByArith() }))
				fresh := b.Have(
					"so the merge vertex is new",
					"{v:num | v ≤ j} ∩ {suc(j)} = ∅",
					BySets(notOld))
				vertices := b.Have(
					"together they are the vertices up to suc(j)",
					"{v:num | v ≤ j} ∪ {suc(j)} = {v:num | v ≤ suc(j)}",
					BySets(num_segment.BelowClauses))
				length := b.Have(
					"the spliced walk has suc(j) + 1 positions",
					"suc(j) + 1 = j + 2",
					ByArith())

				// The splice, read in the names of the new disk.
				sewing := b.Simplified(
					GroupPremises(
						oldMap,
						mergeDisk,
						fresh,
						PortDiskSplice.At(oldVertices, mergeVertex, σ, identity, j, zero, two, walk, merge)),
					Fwd(nat_arith.AddZero),
					Rev(sewnDef),
					Rev(splicedDef),
					Fwd(vertices),
					Rev(length))
				disk := b.Have(
					"sewing the merge vertex onto position j gives a disk on the vertices up to suc(j)",
					"port_map_on({v:num | v ≤ suc(j)}, σ') ∧ "+
						"injective_on({i:num | i < suc(j) + 1}, b') ∧ "+
						"port_boundary(suc(j) + 1, b') ⊆ port_open({v:num | v ≤ suc(j)}, σ') ∧ "+
						"port_disk({v:num | v ≤ suc(j)}, σ', suc(j) + 1, b')",
					By(sewing, oldMap, oldInjective, oldOpen, oldDisk, mergeDisk, fresh))

				weights := b.Have(
					"the tables f' are bounded by 2^h",
					"∀v:num. ∀z:(num → num). v ≤ suc(j) ⇒ |f'(v, z)| ≤ 2 ^ h",
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						z := c.FixAs[Fun[Nat, Nat]]("z")
						upTo := c.Assume()
						c.Cases(c.TermAs[Bool]("v = suc(j)"))
						c.When(
							"the merge table is 0 or 1, and 1 ≤ 2^h",
							func(d *Argument, isMerge Fact) {
								d.Show(
									"so it is bounded by 2^h",
									ByArith(isMerge, tablesDef, nat_order.PowPositive.At(two, h)))
							})
						c.Otherwise(
							"an old vertex keeps its table f₀",
							func(d *Argument, isOld Fact) {
								d.Show(
									"which is bounded by 2^h",
									ByArith(upTo, isOld, tablesDef, oldBounded.At(v, z)))
							})
					}))

				value := b.Have(
					"the new disk reads T at its word",
					Statement{
						Binders: "∀x:(num → num).",
						Hypotheses: []string{
							"∀i:num. i < suc(j) ⇒ x(i) < 2 ^ w",
							"x(suc(j)) < 2 ^ u",
						},
						Conclusion: "disk_boundary_value({v:num | v ≤ suc(j)}, σ', suc(j) + 1, b', h, f', x) = " +
							"T(λi:num. COND(i < suc(j) + 1, x(i), 0))",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Nat]]("x")
						word := c.Conjuncts(
							c.Assume(),
							"the first suc(j) letters lie below 2^w",
							"the last letter lies below 2^u")
						narrow, last := word[0], word[1]
						letters := c.Have(
							"the letters at j and j + 1 lie below 2^w and 2^u",
							"x(j) < 2 ^ w ∧ x(j + 1) < 2 ^ u",
							ByArith(narrow.At(j), last))
						packed := c.Conjuncts(
							GroupPremises(
								letters,
								At(packTwoLetters, w, u, c.TermAs[Nat]("x(j)"), c.TermAs[Nat]("x(j + 1)"))),
							"the label x(j + 1)·2^w + x(j) unpacks to x(j + 1) above 2^w",
							"and to x(j) below",
							"it lies below 2^(w + u)")
						high, low, code := packed[0], packed[1], packed[2]
						powers := c.Have(
							"2^w, 2^u and 2^(w + u) are at most 2^h",
							"2 ^ w ≤ 2 ^ h ∧ 2 ^ u ≤ 2 ^ h ∧ 2 ^ (w + u) ≤ 2 ^ h",
							ByArith(
								shorterBudget,
								nat_order.PowTwoMonotone.At(w, h),
								nat_order.PowTwoMonotone.At(u, h),
								nat_order.PowTwoMonotone.At(wide, h)))

						// The merge vertex reads 1 at exactly one seam label.
						mergeValue := c.Have(
							"the merge vertex reads 1 exactly where its seam label k is x(j + 1)·2^w + x(j)",
							Statement{
								Binders: "∀k:num.",
								Hypotheses: []string{
									"k < 2 ^ h",
								},
								Conclusion: "«merge at»(k) = COND(k = x(j + 1) * 2 ^ w + x(j), int_of_num(1), int_of_num(0))",
							},
							Derive(func(d *Argument) {
								k := d.FixAs[Nat]("k")
								seam := d.Assume()
								d.Show(
									"the merge table compares k with x(j + 1)·2^w + x(j)",
									ByArith(seam, letters, powers, tablesDef, At(mergeVertexValue, nextVertex, h, j, k, tables, x)))
							}))

						// At that label the shorter disk reads G, which unpacks the label
						// back into the word.
						shifted := c.TermAs[Fun[Nat, Nat]](
							"λi:num. COND(i = j, x(j + 1) * 2 ^ w + x(j), x(COND(i < j, i, i - 1 + 2)))")
						shiftedNarrow := c.Have(
							"the word seen by the shorter disk keeps its first j letters below 2^w",
							"∀i:num. i < j ⇒ COND(i = j, x(j + 1) * 2 ^ w + x(j), x(COND(i < j, i, i - 1 + 2))) < 2 ^ w",
							c.ForEach(func(i *Expr[Nat]) Action { return ByArith(narrow.At(i)) }))
						tablesAgree := c.Have(
							"the old vertices keep their tables",
							"∀v:num. ∀z:(num → num). v ∈ {v:num | v ≤ j} ⇒ f'(v, z) = f₀(v, z)",
							ByArith(tablesDef))
						unpacked := c.Have(
							"G at that word is T at the word",
							"G(λi:num. "+
								"        COND(i < j + 1, "+
								"            COND(i = j, x(j + 1) * 2 ^ w + x(j), x(COND(i < j, i, i - 1 + 2))), "+
								"            0)) = "+
								"T(λi:num. COND(i < suc(j) + 1, x(i), 0))",
							unpacking.Rw(),
							Congr(),
							Funext(),
							c.ForEach(func(i *Expr[Nat]) Action { return ByArith(high, low) }))
						shorterAtSeam := c.Have(
							"so the shorter disk, its last label x(j + 1)·2^w + x(j), reads T at the word",
							"«shorter at»(x(j + 1) * 2 ^ w + x(j)) = T(λi:num. COND(i < suc(j) + 1, x(i), 0))",
							ByArith(
								tablesAgree,
								shiftedNarrow,
								code,
								unpacked,
								oldValue.At(shifted),
								DiskBoundaryValueCongruence.At(oldVertices, σ, positions, h, walk, tables, f, shifted, shifted)))

						termwise := c.Have(
							"only the seam label x(j + 1)·2^w + x(j) contributes to the sum",
							Statement{
								Binders: "∀k:num.",
								Hypotheses: []string{
									"k ∈ {k:num | k < 2 ^ h}",
								},
								Conclusion: "«shorter at»(k) * «merge at»(k) = " +
									"COND(k = x(j + 1) * 2 ^ w + x(j), T(λi:num. COND(i < suc(j) + 1, x(i), 0)), int_of_num(0))",
							},
							Derive(func(d *Argument) {
								k := d.FixAs[Nat]("k")
								inRange := d.Assume()
								d.Cases(d.TermAs[Bool]("k = x(j + 1) * 2 ^ w + x(j)"))
								d.When(
									"at the seam label the merge vertex reads 1 and the shorter disk reads T",
									func(e *Argument, matches Fact) {
										e.Show(
											"the product is T at the word",
											ByArith(matches, inRange, mergeValue.At(k), shorterAtSeam))
									})
								d.Otherwise(
									"at any other label the merge vertex reads 0",
									func(e *Argument, differs Fact) {
										e.Show(
											"the product is 0",
											ByArith(differs, inRange, mergeValue.At(k)))
									})
							}))

						// The splice sums the two disks' values over the seam label.
						splice := c.Simplified(
							GroupPremises(
								oldMap,
								mergeDisk,
								fresh,
								DiskBoundaryValueSplice.At(
									oldVertices, mergeVertex, σ, identity, j, zero, two, h, walk, merge, tables, x)),
							Fwd(nat_arith.AddZero),
							Rev(sewnDef),
							Rev(splicedDef),
							Fwd(vertices),
							Rev(length))
						sum := c.Have(
							"the new disk's value is the sum, over the seam label, of the two disks' values",
							"disk_boundary_value({v:num | v ≤ suc(j)}, σ', suc(j) + 1, b', h, f', x) = "+
								"Σ_{k<2 ^ h} «shorter at»(k) * «merge at»(k)",
							By(splice, oldMap, oldInjective, oldOpen, oldDisk, mergeDisk, fresh))
						seamLabels := c.TermAs[Set[Nat]]("{k:num | k < 2 ^ h}")
						collapse := c.Have(
							"a sum with one nonzero term, at a label below 2^h, is that term",
							"Σ_{k<2 ^ h} COND(k = x(j + 1) * 2 ^ w + x(j), T(λi:num. COND(i < suc(j) + 1, x(i), 0)), int_of_num(0)) = "+
								"T(λi:num. COND(i < suc(j) + 1, x(i), 0))",
							ByArith(
								code,
								powers,
								int_sum.Delta.At(
									seamLabels,
									c.TermAs[Fun[Nat, Int]]("λk:num. T(λi:num. COND(i < suc(j) + 1, x(i), 0))"),
									c.TermAs[Nat]("x(j + 1) * 2 ^ w + x(j)"))))
						c.Show(
							"so the new disk reads T at the word",
							By(
								sum,
								termwise,
								collapse,
								int_sum.Congruence.At(
									seamLabels,
									c.TermAs[Fun[Nat, Int]]("λk:num. «shorter at»(k) * «merge at»(k)"),
									c.TermAs[Fun[Nat, Int]](
										"λk:num. "+
											"    COND(k = x(j + 1) * 2 ^ w + x(j), T(λi:num. COND(i < suc(j) + 1, x(i), 0)), int_of_num(0))"))))
					}))

				b.Take(sewn)
				b.Take(spliced)
				b.Take(tables)
				b.Show(
					"the merge vertex sewn onto the shorter disk reads T at the word",
					By(disk, weights, value))
			})
	})
}

// DiskTablePiece — every integer table T bounded by 2^h, read on words of
// s ≥ 1 letters below 2^w padded by zeros, is one bounded disk piece once
// s·w ≤ h: the chain DiskTableChain on the vertices 0, …, s − 1, its last
// letter as narrow as the others, reads T at the word and has s ≤ 3s vertices,
// and off the alphabet both sides are 0.
var DiskTablePiece = diskTablePieceThm{family.Add(registry.ProofEntry{
	Name: "DiskTablePiece",
	Key:  "prop_9d7d594ff0680a88",
	Reading: "T is read at the word padded by zeros past s, so the piece depends on the " +
		"first s letters only. An internal dart of a piece carries a label below 2^h, and s·w " +
		"≤ h is what lets one label carry all s letters packed together; 0 < s is needed, as " +
		"at s = 0 the bound 3s leaves no vertex and the empty disk reads the constant 1.",
	Build: family.Theorem(Statement{
		Binders: "∀s w h:num. ∀T:((num → num) → int).",
		Hypotheses: []string{
			"0 < s",
			"s * w ≤ h",
			"∀x:(num → num). |T(x)| ≤ 2 ^ h",
		},
		Conclusion: "disk_bounded_piece(s, " +
			"    w, " +
			"    h, " +
			"    λx:(num → num). COND(∀i:num. i < s ⇒ x(i) < 2 ^ w, T(λi:num. COND(i < s, x(i), 0)), 0))",
	},
		func(
			a *Argument,
			s, w, h *Expr[Nat],
			T *Arrow[Fun[Nat, Nat], Int],
			positive, budget, bounded Fact,
		) {
			t, last := a.LetAs[Nat]("t", "s - 1")
			count := a.Have(
				"s is t + 1",
				"s = t + 1",
				ByArith(last, positive))
			a.Do(count.Rw())
			chainBudget := a.Have(
				"t + 1 letters of width w fit the width h",
				"t * w + w ≤ h",
				ByArith(budget))
			σ, walk, f, chain := a.Unpack3As[Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, Prod[Nat, Nat]], Fun2[Nat, Fun[Nat, Nat], Int]](
				GroupPremises(chainBudget, bounded, DiskTableChain.At(w, h, t, w, T)),
				"σ", "b", "f")
			parts := a.Conjuncts(
				chain,
				"σ is a port map on the vertices up to t",
				"b is injective on its t + 1 positions",
				"b runs through open darts",
				"(σ, b) is a disk",
				"the tables f are bounded by 2^h",
				"the disk reads T")
			vertices := a.TermAs[Set[Nat]]("{v:num | v ≤ t}")
			size := a.Have(
				"the chain has t + 1 vertices, at most 3(t + 1)",
				"card({v:num | v ≤ t}) ≤ 3 * (t + 1)",
				ByArith(num_segment.Below.At(t), num_segment.Card.At(a.TermAs[Nat]("0"), t)))
			a.Show(
				"the chain disk is the piece",
				Unfold(DiskBoundedPieceDef),
				Witness(vertices),
				Witness(σ),
				Witness(walk),
				Witness(f),
				SplitConj(
					Case(
						"the chain is a disk on t + 1 ≤ 3(t + 1) vertices with tables bounded by 2^h",
						By(parts[0], parts[1], parts[2], parts[3], parts[4], size)),
					Case(
						"on a word below 2^w it reads T, and off the alphabet both sides are 0",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							b.Cases(b.TermAs[Bool]("∀i:num. i < t + 1 ⇒ x(i) < 2 ^ w"))
							b.When(
								"a word below 2^w meets the chain's guards, its last letter as narrow as the others",
								func(c *Argument, word Fact) {
									guards := c.Have(
										"the first t letters and the last lie below 2^w",
										"(∀i:num. i < t ⇒ x(i) < 2 ^ w) ∧ x(t) < 2 ^ w",
										ByArith(word))
									c.Show(
										"so the chain reads T at the word",
										By(word, guards, parts[5].At(x)))
								})
							b.Otherwise(
								"off the alphabet both sides are 0",
								func(c *Argument, notWord Fact) {
									c.Show(
										"both conditionals take their else branch",
										By(notWord))
								})
						}))))
		}),
})}
