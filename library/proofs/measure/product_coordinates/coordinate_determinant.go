package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
)

type coordinateDeterminantFacts struct {
	leibniz, determinantSchur *GoalStackNode
}

func coordinateDeterminantLemmas(ctx *Script) coordinateDeterminantFacts {
	type realMatrix = Fun2[Nat, Nat, Real]
	type permutation = symmetric_group.Permutation[Nat]
	indexOutside := ctx.Lemma("∀n:num. n ∉ «below»(n)", func(a *Argument, n *Expr[Nat]) {
		irreflexive := a.Have(
			"strict order is irreflexive",
			"¬(n < n)",
			ByArith())
		a.Show(
			"membership in the range below n requires strict inequality",
			BySets(irreflexive))
	})
	indexInSuccessor := ctx.Lemma("∀n:num. n ∈ «below»(suc(n))", func(a *Argument, n *Expr[Nat]) {
		final := a.Have(
			"the final index is below the successor",
			"n < suc(n)",
			ByArith())
		a.Show(
			"include the final index in the range below suc(n)",
			BySets(final))
	})
	oldSupport := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀p:permutation(num).",
		Hypotheses: []string{"p ∈ «groupBelow»(suc(n))"},
		Conclusion: "permutation_map(p, n) = n ⇔ p ∈ «groupBelow»(n)",
	}, func(a *Argument, n *Expr[Nat], p *Expr[permutation], support Fact) {
		small := a.TermAs[Set[Nat]]("«below»(n)")
		large := a.TermAs[Set[Nat]]("«below»(suc(n))")
		a.Iff()
		a.Forward(
			"fixing the last coordinate leaves a permutation supported on the shorter range",
			func(b *Argument, fixed Fact) {
				fixesOutside := b.Have(
					"every index outside the shorter range is fixed",
					"∀i:num. i ∉ «below»(n) ⇒ permutation_map(p, i) = i",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						outside := c.Assume()
						notBelow := c.Have(
							"the index is at or beyond the shorter range",
							"¬(i < n)",
							BySets(outside))
						c.Cases(c.Term("i = n"))
						c.When(
							"the last coordinate is fixed by hypothesis",
							func(d *Argument, equal Fact) {
								d.Show(
									"use the last-coordinate hypothesis",
									By(Normalized, equal, fixed))
							})
						c.Otherwise(
							"an index past the last coordinate is outside the larger support",
							func(d *Argument, distinct Fact) {
								past := d.Have(
									"the index is past the larger range",
									"¬(i < suc(n))",
									ByArith(notBelow, distinct))
								outsideLarge := d.Have(
									"the index is outside the larger support",
									"i ∉ «below»(suc(n))",
									BySets(past))
								d.Show(
									"the larger supported permutation fixes this index",
									By(outsideLarge, support, symmetric_group.InSymmetricGroup.At(large, p)))
							})
					}))
				b.Show(
					"the permutation is supported below n",
					By(fixesOutside, symmetric_group.InSymmetricGroup.At(small, p)))
			})
		a.Backward(
			"support below n fixes the last coordinate",
			func(b *Argument, smallSupport Fact) {
				outside := At(indexOutside, n)
				b.Show(
					"the last coordinate is fixed",
					By(outside, smallSupport, symmetric_group.InSymmetricGroup.At(small, p)))
			})
	})
	parityStable := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀p:permutation(num).",
		Hypotheses: []string{"p ∈ «groupBelow»(n)"},
		Conclusion: "permutation_even(suc(n), p) ⇔ permutation_even(n, p)",
	}, func(a *Argument, n *Expr[Nat], p *Expr[permutation], support Fact) {
		small := a.TermAs[Set[Nat]]("«below»(n)")
		active := a.Have(
			"the shorter range is mapped into itself",
			"∀i:num. i < n ⇒ permutation_map(p, i) < n",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				inRange := b.Have(
					"the coordinate is in the shorter range",
					"i ∈ «below»(n)",
					BySets(below))
				image := b.Have(
					"the image lies in the shorter range",
					"permutation_map(p, i) ∈ «below»(n)",
					By(inRange, support, symmetric_group.SymmetricGroupMapsInto.At(small, p, i)))
				b.Show(
					"read the upper bound on the image",
					BySets(image))
			}))
		fixed := a.Have(
			"the added coordinate is fixed",
			"permutation_map(p, n) = n",
			Derive(func(b *Argument) {
				outside := At(indexOutside, n)
				b.Show(
					"fix every coordinate outside the support",
					By(outside, support, symmetric_group.InSymmetricGroup.At(small, p)))
			}))
		inversions := a.Have(
			"an inversion cannot end at the fixed last coordinate",
			"∀i j:num. i < j ∧ j < suc(n) ∧ permutation_map(p, j) < permutation_map(p, i) ⇒ j < n",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				inversion := b.Assume()
				contrary := b.SupposeNot()
				b.Show(
					"the image of i is below the fixed coordinate n",
					ByArith(inversion, contrary, fixed, active.At(i)))
			}))
		criterion := a.Have(
			"the same two indices characterize inversions in each size",
			"∀i j:num. "+
				"    i < j ∧ j < suc(n) ∧ permutation_map(p, j) < permutation_map(p, i) ⇔ "+
				"    i < j ∧ j < n ∧ permutation_map(p, j) < permutation_map(p, i)",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				b.Iff()
				b.Forward(
					"an inversion in the larger range ends before the fixed coordinate",
					func(c *Argument, larger Fact) {
						below := c.Have(
							"the second index belongs to the original range",
							"j < n",
							By(larger, inversions.At(i, j)))
						c.Show(
							"the same two coordinates give an inversion in the shorter range",
							By(larger, below))
					})
				b.Backward(
					"an inversion in the shorter range remains an inversion in the successor range",
					func(c *Argument, shorter Fact) {
						c.Show(
							"only the upper bound on an index changes",
							ByArith(shorter))
					})
			}))
		same := a.Have(
			"adding the fixed last coordinate leaves the inversion set unchanged",
			"permutation_inversions(suc(n), p) = permutation_inversions(n, p)",
			Simp(Fwd(symmetric_group.PermutationInversionsDef), Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, Nat]]("z")
				b.Show(
					"inversion membership depends on the same index inequalities",
					BySets(criterion.At(b.TermAs[Nat]("fst(z)"), b.TermAs[Nat]("snd(z)"))))
			}))

		a.Show(
			"the two parities count the same inversions",
			By(
				Normalized,
				same,
				symmetric_group.PermutationEvenDef.At(a.TermAs[Nat]("suc(n)"), p),
				symmetric_group.PermutationEvenDef.At(n, p)))
	})
	leibniz := ctx.Lemma("∀n:num. ∀M:(num → num → real). "+
		"    determinant(real_ring, n, M) = sum(«groupBelow»(n), «detTerm»(n, M))",
		func(a *Argument, n *Expr[Nat], M *Arrow2[Nat, Nat, Real]) {
			indices := a.TermAs[Set[Nat]]("«below»(n)")
			group := a.TermAs[Set[permutation]]("«groupBelow»(n)")
			term := a.TermAs[Fun[permutation, Real]]("«detTerm»(n, M)")
			finite := a.Have(
				"the group of permutations of the active coordinates is finite",
				"finite(«groupBelow»(n))",
				By(num_segment.FiniteBelowStrict.At(n), symmetric_group.SymmetricGroupFinite.At(indices)))
			products := a.Have(
				"each product in the ring expansion is the ordinary real product",
				"∀p:permutation(num). "+
					"    module_sum(real_mul, &1, «below»(n), λi:num. M(i, permutation_map(p, i))) = "+
					"    real_product(«below»(n), λi:num. M(i, permutation_map(p, i)))",
				Derive(func(b *Argument) {
					b.FixAs[permutation]("p")
					b.Show(
						"multiplicative folding gives the product",
						By(
							num_segment.FiniteBelowStrict.At(n),
							At(finite_sum.ModuleSumIteratedOp.Read(real_ring.MulMonoid), indices,
								b.TermAs[Fun[Nat, Real]]("λi:num. M(i, permutation_map(p, i))")),
							real_product.RealProductDef))
				}))
			summand := a.Have(
				"the ring summand is the signed ordinary coordinate product",
				"(λp:permutation(num). "+
					"    COND(permutation_even(n, p), &1, -&1) * "+
					"    module_sum(real_mul, &1, «below»(n), λi:num. M(i, permutation_map(p, i)))) = "+
					"«detTerm»(n, M)",
				Funext(),
				Derive(func(b *Argument) {
					p := b.FixAs[permutation]("p")
					b.Show(
						"the sign is unchanged and the product has its ordinary real value",
						By(products.At(p)))
				}))
			a.Show(
				"read the determinant definition in the real ring",
				Simp(Fwd(determinant.DeterminantDef), Fwd(real_ring.RealRingDef)),
				summand.Rw(),
				By(finite, real_sum.RealModuleSum.At(term, group)))

		})
	block := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀M K:(num → num → real).",
		Hypotheses: []string{
			"∀j:num. j < n ⇒ M(n, j) = &0",
			"∀i j:num. i < n ∧ j < n ⇒ M(i, j) = K(i, j)",
		},
		Conclusion: "determinant(real_ring, suc(n), M) = M(n, n) * determinant(real_ring, n, K)",
	}, func(a *Argument, n *Expr[Nat], M, K *Expr[realMatrix], lastRowZero, corner Fact) {
		next := a.TermAs[Nat]("suc(n)")
		small := a.TermAs[Set[Nat]]("«below»(n)")
		large := a.TermAs[Set[Nat]]("«below»(suc(n))")
		shortGroup := a.TermAs[Set[permutation]]("«groupBelow»(n)")
		longGroup := a.TermAs[Set[permutation]]("«groupBelow»(suc(n))")
		largeTerm := a.TermAs[Fun[permutation, Real]]("«detTerm»(suc(n), M)")
		shortTerm := a.TermAs[Fun[permutation, Real]]("«detTerm»(n, K)")
		scaled := a.TermAs[Fun[permutation, Real]]("λp:permutation(num). M(n, n) * «detTerm»(n, K, p)")
		last := a.TermAs[Real]("M(n, n)")
		rangeBound := a.Have(
			"each index below n is below its successor",
			"∀i:num. i < n ⇒ i < suc(n)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				short := b.Assume()
				b.Show(
					"increase the upper bound by one",
					ByArith(short))
			}))
		rangeInclusion := a.Have(
			"the shorter range is contained in the successor range",
			"«below»(n) ⊆ «below»(suc(n))",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"include the shorter half-open range",
					BySets(rangeBound.At(i)))
			}))

		groupInclusion := a.Have(
			"the smaller supported group is contained in the larger group",
			"«groupBelow»(n) ⊆ «groupBelow»(suc(n))",
			By(rangeInclusion, symmetric_group.SymmetricGroupMono.At(small, large)))
		lastOutside := At(indexOutside, n)
		lastInRange := At(indexInSuccessor, n)
		othersVanish := a.Have(
			"permutations moving the last coordinate have zero term",
			Statement{
				Binders: "∀p:permutation(num).",
				Hypotheses: []string{
					"p ∈ «groupBelow»(suc(n))",
					"p ∉ «groupBelow»(n)",
				},
				Conclusion: "«detTerm»(suc(n), M, p) = &0",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[permutation]("p")
				outside := b.Assume()
				mapsTo := b.TermAs[Nat]("permutation_map(p, n)")
				image := b.Have(
					"the image of the last coordinate is within the successor range",
					"permutation_map(p, n) ∈ «below»(suc(n))",
					By(outside, lastInRange, symmetric_group.SymmetricGroupMapsInto.At(large, p, n)))
				moves := b.Have(
					"the permutation moves the last coordinate",
					"permutation_map(p, n) ≠ n",
					By(outside, At(oldSupport, n, p)))
				below := b.Have(
					"its image belongs to the preceding coordinates",
					"permutation_map(p, n) < n",
					Derive(func(c *Argument) {
						bounded := c.Have(
							"the image is below the successor",
							"permutation_map(p, n) < suc(n)",
							BySets(image))
						c.Show(
							"the image is below the unchanged last coordinate",
							ByArith(moves, bounded))
					}))
				product := b.Have(
					"the term contains a zero factor from the last row",
					"real_product(«below»(suc(n)), λi:num. M(i, permutation_map(p, i))) = &0",
					By(
						below,
						lastInRange,
						lastRowZero.At(mapsTo),
						num_segment.FiniteBelowStrict.At(next),
						real_product.ProductZero.At(
							large, b.TermAs[Fun[Nat, Real]]("λi:num. M(i, permutation_map(p, i))"), n)))
				b.Show(
					"the signed product vanishes",
					product.Rw(),
					ByArith())
			}))
		survivors := a.Have(
			"every surviving term gains the final diagonal factor",
			"∀p:permutation(num). p ∈ «groupBelow»(n) ⇒ «detTerm»(suc(n), M, p) = M(n, n) * «detTerm»(n, K, p)",
			Derive(func(b *Argument) {
				p := b.FixAs[permutation]("p")
				inGroup := b.Assume()
				row := b.TermAs[Fun[Nat, Real]]("λi:num. M(i, permutation_map(p, i))")
				oldRow := b.TermAs[Fun[Nat, Real]]("λi:num. K(i, permutation_map(p, i))")
				fixed := b.Have(
					"the smaller supported permutation fixes the last coordinate",
					"permutation_map(p, n) = n",
					By(lastOutside, inGroup, symmetric_group.InSymmetricGroup.At(small, p)))
				entries := b.Have(
					"all preceding factors come from the shorter block",
					"∀i:num. i ∈ «below»(n) ⇒ M(i, permutation_map(p, i)) = K(i, permutation_map(p, i))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						image := c.Have(
							"the image coordinate is also in the shorter range",
							"permutation_map(p, i) ∈ «below»(n)",
							By(inGroup, below, symmetric_group.SymmetricGroupMapsInto.At(small, p, i)))
						c.Show(
							"both coordinates belong to the upper-left block",
							BySets(below, image, corner.At(i, c.TermAs[Nat]("permutation_map(p, i)"))))
					}))
				product := b.Have(
					"the enlarged product is the block product times the last entry",
					"real_product(«below»(suc(n)), λi:num. M(i, permutation_map(p, i))) = "+
						"real_product(«below»(n), λi:num. K(i, permutation_map(p, i))) * M(n, n)",
					By(
						entries,
						fixed,
						real_product.Congruence.At(small, row, oldRow),
						real_product.BelowClauses.At(row)))
				parity := b.Have(
					"the sign is unchanged when the last coordinate is fixed",
					"permutation_even(suc(n), p) ⇔ permutation_even(n, p)",
					By(inGroup, At(parityStable, n, p)))
				b.Show(
					"multiply the shorter signed term by the last diagonal entry",
					parity.Rw(),
					product.Rw(),
					ByArith())
			}))
		restricted := a.Have(
			"discard the zero terms outside the shorter group",
			"sum(«groupBelow»(suc(n)), «detTerm»(suc(n), M)) = sum(«groupBelow»(n), «detTerm»(suc(n), M))",
			By(groupInclusion, othersVanish, real_sum.Superset.At(shortGroup, longGroup, largeTerm)))
		scaledSum := a.Have(
			"the remaining sum is the shorter sum with the diagonal factor",
			"sum(«groupBelow»(n), «detTerm»(suc(n), M)) = "+
				"sum(«groupBelow»(n), λp:permutation(num). M(n, n) * «detTerm»(n, K, p))",
			By(survivors, real_sum.Congruence.At(shortGroup, largeTerm, scaled)))
		a.Show(
			"extract the diagonal factor and read the shorter determinant",
			By(
				restricted,
				scaledSum,
				At(leibniz, next, M),
				At(leibniz, n, K),
				real_sum.ScalarLeft.At(last, shortTerm, shortGroup)))
	})

	unitShear := ctx.Lemma("∀n:num. ∀q:(num → real). "+
		"    matrix_over(real_ring, suc(n), «rightShear»(n, q)) ∧ "+
		"    determinant(real_ring, suc(n), «rightShear»(n, q)) = &1",
		func(a *Argument, n *Expr[Nat], q *Expr[Fun[Nat, Real]]) {
			next := a.TermAs[Nat]("suc(n)")
			shear := a.TermAs[realMatrix]("«rightShear»(n, q)")
			transposed := a.TermAs[realMatrix]("transpose(«rightShear»(n, q))")
			identity := a.TermAs[realMatrix]("matrix_identity(real_ring, n)")
			zeros := a.Have(
				"the shear is padded outside the successor matrix",
				"∀i j:num. suc(n) ≤ i ∨ suc(n) ≤ j ⇒ «rightShear»(n, q, i, j) = &0",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					outside := b.Assume()
					b.Show(
						"an inactive row or column vanishes",
						ByArith(outside))
				}))
			shape := a.Have(
				"the shear is a real matrix of successor size",
				"matrix_over(real_ring, suc(n), «rightShear»(n, q))",
				By(zeros, At(matrix.MatrixOverEntries.Read(real_ring.CommRingOn), next, shear), set_basic.InUniv))
			row := a.Have(
				"the transpose has a zero final row before the diagonal",
				"∀j:num. j < n ⇒ transpose(«rightShear»(n, q), n, j) = &0",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					below := b.Assume()
					b.Show(
						"the shear's final column is zero above the diagonal",
						Simp(Fwd(matrix.TransposeDef)),
						ByArith(below))
				}))
			corner := a.Have(
				"the leading block of the transpose is the identity",
				Statement{
					Binders: "∀i j:num.",
					Hypotheses: []string{
						"i < n",
						"j < n",
					},
					Conclusion: "transpose(«rightShear»(n, q), i, j) = matrix_identity(real_ring, n, i, j)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					below := b.Assume()
					b.Show(
						"the off-diagonal entries in the leading block vanish",
						Simp(Fwd(matrix.TransposeDef), Fwd(matrix.MatrixIdentityDef), Fwd(real_ring.RealRingDef)),
						ByArith(below))
				}))
			pivot := a.Have(
				"the last diagonal entry is one",
				"transpose(«rightShear»(n, q), n, n) = &1",
				Simp(Fwd(matrix.TransposeDef)),
				ByArith())
			det := a.Have(
				"the transpose has determinant one",
				"determinant(real_ring, suc(n), transpose(«rightShear»(n, q))) = &1",
				ByArith(
					row,
					corner,
					pivot,
					At(block, n, transposed, identity),
					At(determinant.DeterminantIdentity.Read(real_ring.CommRingOn), n)))
			a.Show(
				"transposition preserves the determinant of the shear",
				By(shape, det, At(determinant.DeterminantTranspose.Read(real_ring.CommRingOn), next, shear)))
		})
	shearProduct := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀M:(num → num → real). ∀q:(num → real). ∀i j:num.",
		Hypotheses: []string{"j ≤ n"},
		Conclusion: "matrix_product(real_ring, suc(n), M, «rightShear»(n, q), i, j) = " +
			"M(i, j) + COND(j < n, M(i, n) * q(j), &0)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M *Expr[realMatrix],
		q *Expr[Fun[Nat, Real]],
		i, j *Expr[Nat],
		active Fact,
	) {
		indices := a.TermAs[Set[Nat]]("«below»(suc(n))")
		f := a.TermAs[Fun[Nat, Real]]("λk:num. M(i, k) * «rightShear»(n, q, k, j)")
		first := a.TermAs[Fun[Nat, Real]]("λk:num. COND(k = j, M(i, j), &0)")
		last := a.TermAs[Fun[Nat, Real]]("λk:num. COND(k = n, COND(j < n, M(i, n) * q(j), &0), &0)")
		add := a.TermAs[Fun[Nat, Real]](
			"λk:num. COND(k = j, M(i, j), &0) + COND(k = n, COND(j < n, M(i, n) * q(j), &0), &0)")
		finite := a.Have(
			"only the active coordinates occur in the sum",
			"finite(«below»(suc(n)))",
			By(num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("suc(n)"))))
		pointwise := a.Have(
			"only the entry at j and the shear term at n contribute",
			Statement{
				Binders: "∀k:num.",
				Hypotheses: []string{
					"k ∈ «below»(suc(n))",
				},
				Conclusion: "M(i, k) * «rightShear»(n, q, k, j) = " +
					"COND(k = j, M(i, j), &0) + COND(k = n, COND(j < n, M(i, n) * q(j), &0), &0)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				inRange := b.Assume()
				below := b.Have(
					"the summation coordinate is active",
					"k < suc(n)",
					BySets(inRange))
				b.Cases(b.Term("k = j"))
				b.When(
					"the diagonal entry contributes the old matrix entry",
					func(c *Argument, diagonal Fact) {
						c.Show(
							"at j the shear contribution vanishes",
							ByArith(diagonal, active, below))
					})
				b.Otherwise(
					"off the diagonal only the last row can contribute",
					func(c *Argument, offDiagonal Fact) {
						c.Cases(c.Term("k = n"))
						c.When(
							"the last row gives the shear term",
							func(d *Argument, lastRow Fact) {
								d.Show(
									"the shear term multiplies the final column",
									ByArith(lastRow, offDiagonal, active))
							})
						c.Otherwise(
							"all other entries vanish",
							func(d *Argument, notLast Fact) {
								d.Show(
									"both indicated summands are zero",
									ByArith(notLast, offDiagonal, active, below))
							})
					})
			}))
		inJ := a.Have(
			"the column index occurs in the sum",
			"j ∈ «below»(suc(n))",
			Derive(func(b *Argument) {
				below := b.Have(
					"the column is below the successor",
					"j < suc(n)",
					ByArith(active))
				b.Show(
					"the column belongs to the summation range",
					BySets(below))
			}))
		inN := At(indexInSuccessor, n)
		expanded := a.Have(
			"matrix multiplication sums the row products",
			"matrix_product(real_ring, suc(n), M, «rightShear»(n, q), i, j) = "+
				"sum(«below»(suc(n)), λk:num. M(i, k) * «rightShear»(n, q, k, j))",
			Simp(Fwd(matrix.MatrixProductDef), Fwd(real_ring.RealRingDef)),
			By(finite, real_sum.RealModuleSum.At(f, indices)))
		a.Show(
			"sum the two individual contributions",
			By(
				finite,
				expanded,
				pointwise,
				inJ,
				inN,
				real_sum.Congruence.At(indices, f, add),
				real_sum.Add.At(first, last, indices),
				real_sum.Delta.At(a.TermAs[Real]("M(i, j)"), indices, j),
				real_sum.Delta.At(a.TermAs[Real]("COND(j < n, M(i, n) * q(j), &0)"), indices, n)))
	})
	schur := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀M:(num → num → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, suc(n), M)",
			"M(n, n) ≠ &0",
		},
		Conclusion: "matrix_over(real_ring, n, «schurBlock»(n, M)) ∧ " +
			"determinant(real_ring, suc(n), M) = M(n, n) * determinant(real_ring, n, «schurBlock»(n, M))",
	}, func(a *Argument, n *Expr[Nat], M *Expr[realMatrix], matrixOver, nonzero Fact) {
		next := a.TermAs[Nat]("suc(n)")
		pivot := a.TermAs[Real]("M(n, n)")
		inverse := a.TermAs[Real]("real_inv(M(n, n))")
		correction := a.TermAs[Fun[Nat, Real]]("«clearCoeff»(n, M)")
		cleared := a.TermAs[realMatrix]("«clearedMatrix»(n, M)")
		smaller := a.TermAs[realMatrix]("«schurBlock»(n, M)")
		shear := a.TermAs[realMatrix]("«rightShear»(n, «clearCoeff»(n, M))")
		padded := a.Have(
			"the Schur block vanishes outside the shorter matrix",
			"∀i j:num. n ≤ i ∨ n ≤ j ⇒ «schurBlock»(n, M, i, j) = &0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				outside := b.Assume()
				b.Show(
					"an inactive coordinate gives the zero branch",
					ByArith(outside))
			}))
		blockOver := a.Have(
			"the Schur block is a real matrix of size n",
			"matrix_over(real_ring, n, «schurBlock»(n, M))",
			By(padded, At(matrix.MatrixOverEntries.Read(real_ring.CommRingOn), n, smaller), set_basic.InUniv))
		multiply := a.Have(
			"the pivot cancels its reciprocal",
			"M(n, n) * real_inv(M(n, n)) = &1",
			By(
				nonzero,
				real_construction.MulLeftInverse.At(pivot),
				real_construction.MulSym.At(pivot, inverse)))
		corner := a.Have(
			"the leading block of the cleared matrix is the Schur block",
			"∀i j:num. i < n ∧ j < n ⇒ «clearedMatrix»(n, M, i, j) = «schurBlock»(n, M, i, j)",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"read the column operation inside the leading block",
					ByArith(below, At(shearProduct, n, M, correction, i, j)))
			}))
		retained := a.Have(
			"the column operation retains the pivot",
			"«clearedMatrix»(n, M, n, n) = M(n, n)",
			ByArith(At(shearProduct, n, M, correction, n, n)))
		clearLast := a.Have(
			"the last row of the cleared matrix vanishes before the pivot",
			"∀j:num. j < n ⇒ «clearedMatrix»(n, M, n, j) = &0",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				formula := b.Have(
					"the last-row entry adds a multiple of the pivot",
					"«clearedMatrix»(n, M, n, j) = M(n, j) + M(n, n) * «clearCoeff»(n, M, j)",
					ByArith(below, At(shearProduct, n, M, correction, n, j)))
				b.Show(
					"the multiple cancels that entry",
					formula.Rw(),
					Simp(
						Fwd(real_ring.MulRightNeg),
						Fwd(real_construction.MulAssoc),
						Fwd(multiply),
						Fwd(real_construction.MulLeftId)),
					ByArith())
			}))
		unit := a.Conjuncts(
			At(unitShear, n, correction),
			"the shear matrix is padded",
			"the shear determinant is one")
		det := a.Have(
			"the column operation preserves the determinant",
			"determinant(real_ring, suc(n), «clearedMatrix»(n, M)) = determinant(real_ring, suc(n), M)",
			ByArith(
				matrixOver,
				unit[0],
				unit[1],
				At(determinant.DeterminantMultiplicative.Read(real_ring.CommRingOn), next, M, shear)))
		a.Show(
			"the cleared last row leaves the pivot times the Schur determinant",
			By(blockOver, clearLast, retained, corner, det, At(block, n, cleared, smaller)))
	})
	return coordinateDeterminantFacts{leibniz: leibniz, determinantSchur: schur}
}
