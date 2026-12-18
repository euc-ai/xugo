package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map"
	"github.com/euc-ai/xugo/library/registry"
)

// PortAreaCongruence — the oriented area of two lists reads only their entries
// below its length: by induction on the length, the areas of the prefixes
// agree, and the new skew products are formed from equal prefix sums and equal
// last entries.
var PortAreaCongruence = portAreaCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PortAreaCongruence",
	Key:  "prop_449ef6ca778fb840",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀x y u v:(num → real).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ x(i) = u(i) ∧ y(i) = v(i)",
		},
		Conclusion: "port_area(n, x, y) = port_area(n, u, v)",
	},
		func(a *Argument, n *Expr[Nat], x, y, u, v *Arrow[Nat, Real]) {
			a.Induct(n)
			a.Base(
				"two lists of length zero both have zero area",
				func(b *Argument) {
					b.Assume()
					b.Show(
						"no pair of indices lies below zero",
						By(
							At(port_map.PortAreaDef, b.TermAs[Nat]("0"), x, y),
							At(port_map.PortAreaDef, b.TermAs[Nat]("0"), u, v),
							At(real_sum.BelowClauses, b.TermAs[Fun[Nat, Real]]("λj:num. Σ_{i<j} (x(i) * y(j) - y(i) * x(j))")),
							At(real_sum.BelowClauses, b.TermAs[Fun[Nat, Real]]("λj:num. Σ_{i<j} (u(i) * v(j) - v(i) * u(j))"))))
				})
			a.Step(
				"one more agreeing entry adds equal skew products",
				func(b *Argument, ih Fact) {
					agree := b.Assume()
					agreeBelow := b.Have(
						"the lists already agree below n",
						"∀i:num. i < n ⇒ x(i) = u(i) ∧ y(i) = v(i)",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"an index below n is below n + 1",
								By(At(agree, i), below, At(nat_order.LessThanSucClause, i, n)))
						}))
					prefixArea := b.Have(
						"the prefixes of length n have equal areas",
						"port_area(n, x, y) = port_area(n, u, v)",
						By(agreeBelow, ih))
					last := b.Have(
						"the lists agree at index n",
						"x(n) = u(n) ∧ y(n) = v(n)",
						By(At(agree, n), At(nat_order.LessThanSucClause, n, n)))
					onSegment := b.Have(
						"the lists agree on the segment below n",
						"∀i:num. i ∈ {j:num | j < n} ⇒ x(i) = u(i) ∧ y(i) = v(i)",
						BySets(agreeBelow))
					sumX := b.Have(
						"x and u have equal prefix sums",
						"Σ_{i<n} x(i) = Σ_{i<n} u(i)",
						BySets(onSegment, At(real_sum.Congruence.Inst[Nat](), b.TermAs[Set[Nat]]("{i:num | i < n}"), x, u)))
					sumY := b.Have(
						"y and v have equal prefix sums",
						"Σ_{i<n} y(i) = Σ_{i<n} v(i)",
						BySets(onSegment, At(real_sum.Congruence.Inst[Nat](), b.TermAs[Set[Nat]]("{i:num | i < n}"), y, v)))
					skewY := b.Have(
						"the prefix sum of x meets y(n) as that of u meets v(n)",
						"(Σ_{i<n} x(i)) * y(n) = (Σ_{i<n} u(i)) * v(n)",
						By(sumX, last))
					skewX := b.Have(
						"the prefix sum of y meets x(n) as that of v meets u(n)",
						"(Σ_{i<n} y(i)) * x(n) = (Σ_{i<n} v(i)) * u(n)",
						By(sumY, last))
					b.Show(
						"equal prefix areas grow by equal skew products",
						ByArith(
							prefixArea,
							skewY,
							skewX,
							At(port_map.PortAreaSucc, n, x, y),
							At(port_map.PortAreaSucc, n, u, v)))
				})
		}),
})}

// PortAreaZeroPadding — padding a list with zero entries leaves its oriented
// area unchanged: by induction on the padded length, each zero entry forms
// zero skew products with the prefix sums.
var PortAreaZeroPadding = portAreaZeroPaddingThm{family.Add(registry.ProofEntry{
	Name: "PortAreaZeroPadding",
	Key:  "prop_b74e57438694fd1b",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"n ≤ m",
			"∀i:num. n ≤ i ∧ i < m ⇒ x(i) = &0 ∧ y(i) = &0",
		},
		Conclusion: "port_area(m, x, y) = port_area(n, x, y)",
	},
		func(a *Argument, n, m *Expr[Nat], x, y *Arrow[Nat, Real]) {
			a.Induct(m)
			a.Base(
				"a list padded to length zero is empty",
				func(b *Argument) {
					padding := b.Assume()
					empty := b.Have(
						"the unpadded length is zero",
						"n = 0",
						ByArith(padding))
					b.Show(
						"both areas are of length zero",
						By(Normalized, empty))
				})
			a.Step(
				"one more zero entry adds no skew products",
				func(b *Argument, ih Fact) {
					padding := b.Assume()
					parts := b.Conjuncts(
						padding,
						"the unpadded length is at most m + 1",
						"the entries from n to m vanish")
					b.Cases(b.TermAs[Bool]("n = suc(m)"))
					b.When(
						"no padding: the two lengths agree",
						func(c *Argument, unpadded Fact) {
							c.Show(
								"the two areas are of one list",
								By(Normalized, unpadded))
						})
					b.Otherwise(
						"the padding reaches index m",
						func(c *Argument, padded Fact) {
							shorter := c.Have(
								"the unpadded length is at most m",
								"n ≤ m",
								ByArith(padded, parts[0]))
							zeroBelow := c.Have(
								"the entries from n to below m vanish",
								"∀i:num. n ≤ i ∧ i < m ⇒ x(i) = &0 ∧ y(i) = &0",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									inPadding := d.Assume()
									d.Show(
										"an index below m is below m + 1",
										By(At(parts[1], i), inPadding, At(nat_order.LessThanSucClause, i, m)))
								}))
							prefix := c.Have(
								"padding to length m leaves the area",
								"port_area(m, x, y) = port_area(n, x, y)",
								By(ih, shorter, zeroBelow))
							lastZero := c.Have(
								"the entries at index m vanish",
								"x(m) = &0 ∧ y(m) = &0",
								By(At(parts[1], m), shorter, At(nat_order.LessThanSucClause, m, m)))
							c.Show(
								"a zero last entry forms zero skew products",
								ByArith(prefix, lastZero, At(port_map.PortAreaSucc, m, x, y)))
						})
				})
		}),
})}

// PortAreaSewing — sewing two closed walks at a cancelling pair of vectors adds
// their areas. The walk u ends with the vector u(n) balancing its first n, the
// walk z starts with the vector z(0) balancing its last m, the two cancel, and
// the remaining vectors concatenate to x: dropping a balancing end vector
// leaves an area, and the cross term of the concatenation vanishes because
// each block of x sums to the vector it lost.
var PortAreaSewing = portAreaSewingThm{family.Add(registry.ProofEntry{
	Name: "PortAreaSewing",
	Key:  "prop_39a8ac2ef4befc38",
	Build: family.Sections(Statement{
		Binders: "∀n m:num. ∀x y u v z q:(num → real).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ u(i) = x(i) ∧ v(i) = y(i)",
			"∀i:num. i < m ⇒ z(1 + i) = x(n + i) ∧ q(1 + i) = y(n + i)",
			"Σ_{i<n} x(i) = -u(n)",
			"Σ_{i<n} y(i) = -v(n)",
			"Σ_{i<m} x(n + i) = -z(0)",
			"Σ_{i<m} y(n + i) = -q(0)",
			"u(n) = -z(0)",
			"v(n) = -q(0)",
		},
		Conclusion: "port_area(n + m, x, y) = port_area(suc(n), u, v) + port_area(1 + m, z, q)",
	}, portAreaSewingSections),
})}

func portAreaSewingSections(ctx *Script, headline string) *GoalStackNode {
	// A last vector that balances the earlier ones forms skew products with
	// their sums that cancel.
	dropLast := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"Σ_{i<n} x(i) = -x(n)",
			"Σ_{i<n} y(i) = -y(n)",
		},
		Conclusion: "port_area(suc(n), x, y) = port_area(n, x, y)",
	},
		func(a *Argument, n *Expr[Nat], x, y *Arrow[Nat, Real], balanced Fact) {
			a.Show(
				"the last vector's skew products with the prefix sums cancel",
				ByArith(balanced, At(port_map.PortAreaSucc, n, x, y)))
		})

	// A first vector that balances the later ones meets their sums in a cross
	// term that cancels, and alone it has zero area.
	dropFirst := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"Σ_{i<n} x(1 + i) = -x(0)",
			"Σ_{i<n} y(1 + i) = -y(0)",
		},
		Conclusion: "port_area(1 + n, x, y) = port_area(n, λi:num. x(1 + i), λi:num. y(1 + i))",
	},
		func(a *Argument, n *Expr[Nat], x, y *Arrow[Nat, Real], balanced Fact) {
			firstX := a.Have(
				"the block of the first entry of x sums to x(0)",
				"Σ_{i<1} x(i) = x(0)",
				ByArith(
					At(real_sum.BelowClauses, a.TermAs[Fun[Nat, Real]]("λi:num. x(i + 1)")),
					At(real_sum.SumBelowPeelFirst, a.TermAs[Nat]("0"), x)))
			firstY := a.Have(
				"the block of the first entry of y sums to y(0)",
				"Σ_{i<1} y(i) = y(0)",
				ByArith(
					At(real_sum.BelowClauses, a.TermAs[Fun[Nat, Real]]("λi:num. y(i + 1)")),
					At(real_sum.SumBelowPeelFirst, a.TermAs[Nat]("0"), y)))
			emptyArea := a.Have(
				"the empty list has zero area",
				"port_area(0, x, y) = &0",
				By(
					At(port_map.PortAreaDef, a.TermAs[Nat]("0"), x, y),
					At(real_sum.BelowClauses, a.TermAs[Fun[Nat, Real]]("λj:num. Σ_{i<j} (x(i) * y(j) - y(i) * x(j))"))))
			singleArea := a.Have(
				"a single vector has zero area",
				"port_area(1, x, y) = &0",
				ByArith(
					At(real_sum.BelowClauses, x),
					At(real_sum.BelowClauses, y),
					At(port_map.PortAreaSucc, a.TermAs[Nat]("0"), x, y),
					emptyArea))
			a.Show(
				"the cross term of the first vector with the rest cancels",
				ByArith(
					balanced,
					firstX,
					firstY,
					At(port_map.PortAreaConcat, a.TermAs[Nat]("1"), n, x, y),
					singleArea))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		n, m *Expr[Nat],
		x, y, u, v, z, q *Arrow[Nat, Real],
		agreeU, agreeZ, sumX, sumY, tailX, tailY, cancelX, cancelY Fact,
	) {
		onPrefix := a.Have(
			"u and v agree with x and y on the segment below n",
			"∀i:num. i ∈ {j:num | j < n} ⇒ u(i) = x(i) ∧ v(i) = y(i)",
			BySets(agreeU))
		onTail := a.Have(
			"the shifted z and q agree with the tail of x and y on the segment below m",
			"∀i:num. i ∈ {j:num | j < m} ⇒ z(1 + i) = x(n + i) ∧ q(1 + i) = y(n + i)",
			BySets(agreeZ))
		sumU := a.Have(
			"u has the prefix sums of x",
			"Σ_{i<n} u(i) = Σ_{i<n} x(i)",
			BySets(onPrefix, At(real_sum.Congruence.Inst[Nat](), a.TermAs[Set[Nat]]("{i:num | i < n}"), u, x)))
		sumV := a.Have(
			"v has the prefix sums of y",
			"Σ_{i<n} v(i) = Σ_{i<n} y(i)",
			BySets(onPrefix, At(real_sum.Congruence.Inst[Nat](), a.TermAs[Set[Nat]]("{i:num | i < n}"), v, y)))
		sumZ := a.Have(
			"the shifted z sums as the tail of x",
			"Σ_{i<m} z(1 + i) = Σ_{i<m} x(n + i)",
			BySets(
				onTail,
				At(
					real_sum.Congruence.Inst[Nat](),
					a.TermAs[Set[Nat]]("{i:num | i < m}"),
					a.TermAs[Fun[Nat, Real]]("λi:num. z(1 + i)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. x(n + i)"))))
		sumQ := a.Have(
			"the shifted q sums as the tail of y",
			"Σ_{i<m} q(1 + i) = Σ_{i<m} y(n + i)",
			BySets(
				onTail,
				At(
					real_sum.Congruence.Inst[Nat](),
					a.TermAs[Set[Nat]]("{i:num | i < m}"),
					a.TermAs[Fun[Nat, Real]]("λi:num. q(1 + i)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. y(n + i)"))))
		balancedU := a.Have(
			"the last vector of u balances the others",
			"Σ_{i<n} u(i) = -u(n) ∧ Σ_{i<n} v(i) = -v(n)",
			By(sumU, sumV, sumX, sumY))
		closedU := a.Have(
			"dropping the balancing last vector of u leaves its area",
			"port_area(suc(n), u, v) = port_area(n, u, v)",
			By(balancedU, At(dropLast, n, u, v)))
		balancedZ := a.Have(
			"the first vector of z balances the others",
			"Σ_{i<m} z(1 + i) = -z(0) ∧ Σ_{i<m} q(1 + i) = -q(0)",
			By(sumZ, sumQ, tailX, tailY))
		closedZ := a.Have(
			"dropping the balancing first vector of z leaves its area",
			"port_area(1 + m, z, q) = port_area(m, λi:num. z(1 + i), λi:num. q(1 + i))",
			By(balancedZ, At(dropFirst, m, z, q)))
		areaU := a.Have(
			"u and x have equal areas below n",
			"port_area(n, u, v) = port_area(n, x, y)",
			By(agreeU, At(PortAreaCongruence, n, u, v, x, y)))
		areaZ := a.Have(
			"the shifted z and the tail of x have equal areas",
			"port_area(m, λi:num. z(1 + i), λi:num. q(1 + i)) = "+
				"port_area(m, λi:num. x(n + i), λi:num. y(n + i))",
			By(
				agreeZ,
				At(
					PortAreaCongruence,
					m,
					a.TermAs[Fun[Nat, Real]]("λi:num. z(1 + i)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. q(1 + i)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. x(n + i)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. y(n + i)"))))
		split := a.Have(
			"the cross term of the two blocks of x vanishes",
			"port_area(n + m, x, y) = port_area(n, x, y) + port_area(m, λi:num. x(n + i), λi:num. y(n + i))",
			ByArith(sumX, sumY, tailX, tailY, cancelX, cancelY, At(port_map.PortAreaConcat, n, m, x, y)))
		a.Show(
			"the area of x is the sum of the two closed areas",
			By(split, areaU, closedU, closedZ, areaZ))
	})
}

// PortAreaRotation — the area of a closed list of vectors does not depend on
// where the list starts: when x and y sum to zero, starting at index n instead
// of 0 keeps their area. Both orders split into the same two runs, and the
// cross term of the two runs vanishes in each because the runs have opposite
// sums.
var PortAreaRotation = portAreaRotationThm{family.Add(registry.ProofEntry{
	Name: "PortAreaRotation",
	Key:  "prop_7cc98437f9d2dc16",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"Σ_{i<n + m} x(i) = &0",
			"Σ_{i<n + m} y(i) = &0",
		},
		Conclusion: "port_area(m + n, " +
			"    λi:num. x(COND(i < m, n + i, i - m)), " +
			"    λi:num. y(COND(i < m, n + i, i - m))) = " +
			"port_area(n + m, x, y)",
	},
		func(a *Argument, n, m *Expr[Nat], x, y *Arrow[Nat, Real], closedX, closedY Fact) {
			oppositeX := a.Have(
				"the run of x from n sums to minus the run before n",
				"Σ_{i<m} x(n + i) = -Σ_{i<n} x(i)",
				ByArith(closedX, At(real_sum.BelowSplit, n, m, x)))
			oppositeY := a.Have(
				"the run of y from n sums to minus the run before n",
				"Σ_{i<m} y(n + i) = -Σ_{i<n} y(i)",
				ByArith(closedY, At(real_sum.BelowSplit, n, m, y)))
			crossTerm := a.Have(
				"the cross term of the two runs vanishes",
				"(Σ_{i<n} x(i)) * (Σ_{i<m} y(n + i)) - (Σ_{i<n} y(i)) * (Σ_{i<m} x(n + i)) = &0",
				ByArith(oppositeX, oppositeY))
			headX := a.Have(
				"the rotated x begins with the run of x from n",
				"∀i:num. i < m ⇒ x(COND(i < m, n + i, i - m)) = x(n + i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					early := b.Assume()
					b.Show(
						"an index below m reads x at n + i",
						By(early))
				}))
			tailX := a.Have(
				"the rotated x ends with the run of x before n",
				"∀i:num. i < n ⇒ x(COND(m + i < m, n + (m + i), m + i - m)) = x(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Assume()
					shifted := b.Have(
						"the index m + i is not below m and returns to i",
						"¬(m + i < m) ∧ m + i - m = i",
						ByArith())
					b.Show(
						"so the rotated x reads x at i",
						By(Normalized, shifted))
				}))
			headY := a.Have(
				"the rotated y begins with the run of y from n",
				"∀i:num. i < m ⇒ y(COND(i < m, n + i, i - m)) = y(n + i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					early := b.Assume()
					b.Show(
						"an index below m reads y at n + i",
						By(early))
				}))
			tailY := a.Have(
				"the rotated y ends with the run of y before n",
				"∀i:num. i < n ⇒ y(COND(m + i < m, n + (m + i), m + i - m)) = y(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Assume()
					shifted := b.Have(
						"the index m + i is not below m and returns to i",
						"¬(m + i < m) ∧ m + i - m = i",
						ByArith())
					b.Show(
						"so the rotated y reads y at i",
						By(Normalized, shifted))
				}))
			headSumX := a.Have(
				"the rotated x sums over its first m entries as the run of x from n",
				"Σ_{i<m} x(COND(i < m, n + i, i - m)) = Σ_{i<m} x(n + i)",
				By(
					headX,
					At(
						real_sum.Congruence.Inst[Nat](),
						a.TermAs[Set[Nat]]("{i:num | i < m}"),
						a.TermAs[Fun[Nat, Real]]("λi:num. x(n + i)"),
						a.TermAs[Fun[Nat, Real]]("λi:num. x(COND(i < m, n + i, i - m))"))))
			tailSumX := a.Have(
				"the rotated x sums over its last n entries as the run of x before n",
				"Σ_{i<n} x(COND(m + i < m, n + (m + i), m + i - m)) = Σ_{i<n} x(i)",
				By(
					tailX,
					At(
						real_sum.Congruence.Inst[Nat](),
						a.TermAs[Set[Nat]]("{i:num | i < n}"),
						x,
						a.TermAs[Fun[Nat, Real]]("λi:num. x(COND(m + i < m, n + (m + i), m + i - m))"))))
			headSumY := a.Have(
				"the rotated y sums over its first m entries as the run of y from n",
				"Σ_{i<m} y(COND(i < m, n + i, i - m)) = Σ_{i<m} y(n + i)",
				By(
					headY,
					At(
						real_sum.Congruence.Inst[Nat](),
						a.TermAs[Set[Nat]]("{i:num | i < m}"),
						a.TermAs[Fun[Nat, Real]]("λi:num. y(n + i)"),
						a.TermAs[Fun[Nat, Real]]("λi:num. y(COND(i < m, n + i, i - m))"))))
			tailSumY := a.Have(
				"the rotated y sums over its last n entries as the run of y before n",
				"Σ_{i<n} y(COND(m + i < m, n + (m + i), m + i - m)) = Σ_{i<n} y(i)",
				By(
					tailY,
					At(
						real_sum.Congruence.Inst[Nat](),
						a.TermAs[Set[Nat]]("{i:num | i < n}"),
						y,
						a.TermAs[Fun[Nat, Real]]("λi:num. y(COND(m + i < m, n + (m + i), m + i - m))"))))
			rotatedCrossTerm := a.Have(
				"the cross term of the rotated runs is the opposite one, also zero",
				"(Σ_{i<m} x(COND(i < m, n + i, i - m))) * (Σ_{i<n} y(COND(m + i < m, n + (m + i), m + i - m))) - "+
					"(Σ_{i<m} y(COND(i < m, n + i, i - m))) * (Σ_{i<n} x(COND(m + i < m, n + (m + i), m + i - m))) = "+
					"-((Σ_{i<n} x(i)) * (Σ_{i<m} y(n + i)) - (Σ_{i<n} y(i)) * Σ_{i<m} x(n + i))",
				ByArith(headSumX, headSumY, tailSumX, tailSumY))
			headArea := a.Have(
				"the first run of the rotated lists has the area of the run from n",
				"port_area(m, λi:num. x(COND(i < m, n + i, i - m)), λi:num. y(COND(i < m, n + i, i - m))) = "+
					"port_area(m, λi:num. x(n + i), λi:num. y(n + i))",
				By(
					headX,
					headY,
					At(
						PortAreaCongruence,
						m,
						a.TermAs[Fun[Nat, Real]]("λi:num. x(COND(i < m, n + i, i - m))"),
						a.TermAs[Fun[Nat, Real]]("λi:num. y(COND(i < m, n + i, i - m))"),
						a.TermAs[Fun[Nat, Real]]("λi:num. x(n + i)"),
						a.TermAs[Fun[Nat, Real]]("λi:num. y(n + i)"))))
			tailArea := a.Have(
				"the second run of the rotated lists has the area of the run before n",
				"port_area(n, "+
					"    λi:num. x(COND(m + i < m, n + (m + i), m + i - m)), "+
					"    λi:num. y(COND(m + i < m, n + (m + i), m + i - m))) = "+
					"port_area(n, x, y)",
				By(
					tailX,
					tailY,
					At(
						PortAreaCongruence,
						n,
						a.TermAs[Fun[Nat, Real]]("λi:num. x(COND(m + i < m, n + (m + i), m + i - m))"),
						a.TermAs[Fun[Nat, Real]]("λi:num. y(COND(m + i < m, n + (m + i), m + i - m))"),
						x,
						y)))
			a.Show(
				"both orders add the areas of the two runs",
				ByArith(
					rotatedCrossTerm,
					crossTerm,
					headArea,
					tailArea,
					At(
						port_map.PortAreaConcat,
						m,
						n,
						a.TermAs[Fun[Nat, Real]]("λi:num. x(COND(i < m, n + i, i - m))"),
						a.TermAs[Fun[Nat, Real]]("λi:num. y(COND(i < m, n + i, i - m))")),
					At(port_map.PortAreaConcat, n, m, x, y)))
		}),
})}
