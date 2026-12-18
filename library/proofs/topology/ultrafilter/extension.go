package ultrafilter

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// FilterExtension extends a family with the finite intersection property to
// an ultrafilter and supplies an ultrafilter containing every natural-number tail.
var FilterExtension = filterExtensionThm{family.Add(registry.ProofEntry{
	Name: "FilterExtension",
	Key:  "prop_2d2643fc865114f8",
	Reading: "Every family with the finite intersection property extends to an " +
		"ultrafilter. In particular some ultrafilter on the natural numbers contains every tail.",
	Build: family.Sections(Statement{
		Binders:    "∀F:set(set(I)).",
		Hypotheses: []string{"«Fip»(F)"},
		Conclusion: "(∃U:set(set(I)). ultra_on(U) ∧ F ⊆ U) ∧ " +
			"(∃V:set(set(num)). ultra_on(V) ∧ (∀n:num. {m:num | n ≤ m} ∈ V))",
		Abbrev: Abbrev{
			{Name: "Fip", Text: "λD:set(set(I)). ∀G:set(set(I)). " +
				"    finite(G) ∧ G ⊆ D ⇒ ∃i:I. ∀A:set(I). A ∈ G ⇒ i ∈ A"},
			{Name: "Maximal", Text: "λD:set(set(I)). ∀S:set(set(I)). D ⊆ S ∧ «Fip»(S) ⇒ S = D"},
			{Name: "Generated", Text: "λD:set(set(I)). " +
				"    {B:set(I) | ∃H:set(set(I)). finite(H) ∧ H ⊆ D ∧ (∀i:I. (∀A:set(I). A ∈ H ⇒ i ∈ A) ⇒ i ∈ B)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		maximalExtension := ctx.Lemma(Statement{
			Binders:    "∀F:set(set(I)).",
			Hypotheses: []string{"«Fip»(F)"},
			Conclusion: "∃U:set(set(I)). F ⊆ U ∧ «Fip»(U) ∧ «Maximal»(U)",
		}, func(a *Argument, F *Expr[Set[Set[I]]], finiteMeets Fact) {
			M, definition := a.LetAs[Set[Set[Set[I]]]]("M", "{S:set(set(I)) | F ⊆ S ∧ «Fip»(S)}")
			admissible := a.Have(
				"read membership in the family of admissible extensions",
				"∀S:set(set(I)). S ∈ M ⇔ F ⊆ S ∧ «Fip»(S)",
				BySets(definition))
			initial := a.Have(
				"the original family is an admissible extension",
				"F ∈ M",
				By(admissible.At(F), finiteMeets, set_order.SubsetRefl.At(F)))
			nonempty := a.Have(
				"the admissible extensions form a nonempty family",
				"M ≠ ∅",
				By(Normalized, initial, set_basic.MemberNotEmpty.At(M)))
			chainUnions := a.Have(
				"a nonempty chain of admissible extensions has an admissible union",
				"∀K:set(set(set(I))). K ⊆ M ∧ K ≠ ∅ ∧ (∀S T:set(set(I)). S ∈ K ∧ T ∈ K ⇒ S ⊆ T ∨ T ⊆ S) ⇒ ⋃K ∈ M",
				Derive(func(b *Argument) {
					K := b.FixAs[Set[Set[Set[I]]]]("K")
					chain := b.Assume()
					union := b.TermAs[Set[Set[I]]]("⋃K")
					W, inChain := b.ObtainAs[Set[Set[I]]](
						"choose a member of the nonempty chain",
						"∃W:set(set(I)). W ∈ K",
						By(chain, set_basic.MemberNotEmpty.At(K)))
					inM := b.Have(
						"the selected family is admissible",
						"W ∈ M",
						By(chain, inChain, set_basic.SubsetDef.At(K, M)))
					containsF := b.Have(
						"the selected family extends the prescribed family",
						"F ⊆ W",
						By(admissible.At(W), inM))
					extendsF := b.Have(
						"the union still extends the prescribed family",
						"F ⊆ ⋃K",
						By(
							containsF,
							inChain,
							set_order.MemberSubsetUnions.At(K, W),
							set_order.SubsetTrans.At(F, W, union)))
					fipUnion := b.Have(
						"finite pieces of the union have a common point",
						"«Fip»(⋃K)",
						Derive(func(c *Argument) {
							G := c.FixAs[Set[Set[I]]]("G")
							finitePiece := c.Assume()
							L, covers := c.ObtainAs[Set[Set[I]]](
								"a finite piece lies in one chain member",
								"∃L:set(set(I)). L ∈ K ∧ G ⊆ L",
								By(chain, finitePiece, finite_set.FiniteSubsetUnionsChain.At(K, G)))
							admissibleL := c.Have(
								"that chain member is admissible",
								"L ∈ M",
								By(chain, covers, set_basic.SubsetDef.At(K, M)))
							fipL := c.Have(
								"that member has the finite intersection property",
								"«Fip»(L)",
								By(admissible.At(L), admissibleL))
							c.Show(
								"the finite piece has a common point in that member",
								By(fipL.At(G), covers, finitePiece))
						}))
					b.Show(
						"the union is admissible",
						By(admissible.At(union), extendsF, fipUnion))
				}))
			U, zorn := a.ObtainAs[Set[Set[I]]](
				"Zorn's lemma gives a maximal admissible extension",
				"∃U:set(set(I)). U ∈ M ∧ (∀S:set(set(I)). S ∈ M ∧ U ⊆ S ⇒ S = U)",
				By(nonempty, chainUnions, order.ZornFamily.At(M)))
			extension := a.Have(
				"the maximal member extends F and has the finite intersection property",
				"F ⊆ U ∧ «Fip»(U)",
				By(admissible.At(U), zorn))
			maximal := a.Have(
				"any larger family with the finite intersection property would be admissible",
				"«Maximal»(U)",
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Set[I]]]("S")
					larger := b.Assume()
					inM := b.Have(
						"the larger family contains F and has the finite intersection property",
						"S ∈ M",
						By(admissible.At(S), extension, larger, set_order.SubsetTrans.At(F, U, S)))
					b.Show(
						"maximality forces equality",
						By(inM, zorn, larger))
				}))
			a.Take(U)
			a.Show(
				"the maximal extension has the stated properties",
				By(extension, maximal))
		})

		obstruction := ctx.Lemma(Statement{
			Binders:    "∀U:set(set(I)). ∀B:set(I).",
			Hypotheses: []string{"«Maximal»(U)", "B ∉ U"},
			Conclusion: "∃H:set(set(I)). finite(H) ∧ H ⊆ U ∧ (∀i:I. (∀A:set(I). A ∈ H ⇒ i ∈ A) ⇒ i ∉ B)",
		}, func(a *Argument, U *Expr[Set[Set[I]]], B *Expr[Set[I]], h Fact) {
			hypotheses := a.Conjuncts(
				h,
				"U is maximal",
				"B is outside U")
			maximalU, omittedB := hypotheses[0], hypotheses[1]
			enlarged := a.TermAs[Set[Set[I]]]("insert(B, U)")
			extends := a.Have(
				"adjoining B extends the family",
				"U ⊆ insert(B, U)",
				BySets())
			proper := a.Have(
				"the extension is strict",
				"insert(B, U) ≠ U",
				By(Normalized, omittedB, set_basic.InInsert.At(U, B, B)))
			fails := a.Have(
				"maximality rules out the finite intersection property for the extension",
				"¬«Fip»(insert(B, U))",
				By(maximalU.At(enlarged), extends, proper))
			Q, bad := a.ObtainAs[Set[Set[I]]](
				"choose a finite part of the extension with no common point",
				"∃Q:set(set(I)). finite(Q) ∧ Q ⊆ insert(B, U) ∧ ¬∃i:I. ∀A:set(I). A ∈ Q ⇒ i ∈ A",
				By(fails))
			avoids := a.Have(
				"a point common to the retained sets cannot lie in B",
				"∀i:I. (∀A:set(I). A ∈ delete(Q, B) ⇒ i ∈ A) ⇒ i ∉ B",
				Derive(func(b *Argument) {
					b.FixAs[I]("i")
					retained := b.Assume()
					wouldMeetQ := b.Have(
						"a point in B would meet every set in Q",
						"i ∈ B ⇒ ∀A:set(I). A ∈ Q ⇒ i ∈ A",
						BySets(retained))
					b.Show(
						"the common point of the retained sets lies outside B",
						By(wouldMeetQ, bad))
				}))
			a.Take(a.TermAs[Set[Set[I]]]("delete(Q, B)"))
			a.Show(
				"deleting B leaves a finite obstruction in U",
				By(avoids, bad, finite_set.FiniteDeleteImp.At(Q, B), set_order.SubsetInsertDelete.At(Q, U, B)))
		})

		containsFiniteMeet := ctx.Lemma(Statement{
			Binders: "∀U:set(set(I)). ∀B:set(I).",
			Hypotheses: []string{
				"«Fip»(U)",
				"«Maximal»(U)",
				"B ∈ «Generated»(U)",
			},
			Conclusion: "B ∈ U",
		}, func(a *Argument, U *Expr[Set[Set[I]]], B *Expr[Set[I]], h Fact) {
			hypotheses := a.Conjuncts(
				h,
				"U has the finite intersection property",
				"U is maximal",
				"B lies in the filter U generates")
			fipU, maximalU, meetInside := hypotheses[0], hypotheses[1], hypotheses[2]
			H, inside := a.UnpackAs[Set[Set[I]]](meetInside, "H")
			omittedB := a.SupposeNot()
			J, outside := a.ObtainAs[Set[Set[I]]](
				"omitting B gives a finite intersection disjoint from B",
				"∃J:set(set(I)). finite(J) ∧ J ⊆ U ∧ (∀i:I. (∀A:set(I). A ∈ J ⇒ i ∈ A) ⇒ i ∉ B)",
				By(maximalU, omittedB, At(obstruction, U, B)))
			_, joint := a.ObtainAs[I](
				"the union of the two finite subfamilies has a common point",
				"∃x:I. ∀A:set(I). A ∈ H ∪ J ⇒ x ∈ A",
				By(
					fipU.At(a.TermAs[Set[Set[I]]]("H ∪ J")),
					inside,
					outside,
					finite_set.FiniteUnionImp.At(H, J),
					set_order.UnionSubset.At(H, J, U)))
			meetsH := a.Have(
				"the common point meets the first subfamily",
				"∀A:set(I). A ∈ H ⇒ x ∈ A",
				BySets(joint))
			meetsJ := a.Have(
				"the common point also meets the obstructing subfamily",
				"∀A:set(I). A ∈ J ⇒ x ∈ A",
				BySets(joint))
			inB := a.Have(
				"the first subfamily forces the common point into B",
				"x ∈ B",
				By(inside, meetsH))
			a.Show(
				"the obstructing subfamily rules out that same point",
				By(outside, meetsJ, inB))
		})

		maximalIsUltra := ctx.Lemma(Statement{
			Binders:    "∀U:set(set(I)).",
			Hypotheses: []string{"«Fip»(U)", "«Maximal»(U)"},
			Conclusion: "ultra_on(U)",
		}, func(a *Argument, U *Expr[Set[Set[I]]], h Fact) {
			hypotheses := a.Conjuncts(
				h,
				"U has the finite intersection property",
				"U is maximal")
			fipU, maximalU := hypotheses[0], hypotheses[1]
			a.Show(
				"check the four ultrafilter laws",
				Unfold(UltraOnDef),
				SplitConjAll(
					Case(
						"the empty set cannot have a common point",
						Derive(func(b *Argument) {
							emptyIn := b.SupposeNot()
							empty := b.TermAs[Set[I]]("∅")
							i, point := b.ObtainAs[I](
								"a singleton family in U must have a common point",
								"∃i:I. ∀A:set(I). A ∈ {∅⟨A:I⟩} ⇒ i ∈ A",
								By(
									fipU.At(b.TermAs[Set[Set[I]]]("{∅⟨A:I⟩}")),
									emptyIn,
									finite_set.FiniteSing.At(empty),
									set_order.SingSubset.At(U, empty)))
							b.Show(
								"that point would lie in the empty set",
								By(point.At(empty), set_basic.InSing.At(empty, empty), set_basic.NotInEmpty.At(i)))
						})),
					Case(
						"the intersection of two members belongs to U",
						Derive(func(b *Argument) {
							A := b.FixAs[Set[I]]("A")
							B := b.FixAs[Set[I]]("B")
							members := b.Assume()
							pairForces := b.Have(
								"the two members witness containment of their meet",
								"∃H:set(set(I)). finite(H) ∧ H ⊆ U ∧ (∀i:I. (∀X:set(I). X ∈ H ⇒ i ∈ X) ⇒ i ∈ A ∩ B)",
								Derive(func(c *Argument) {
									c.Take(c.TermAs[Set[Set[I]]]("{A, B}"))
									common := c.Have(
										"a common point of the pair belongs to the intersection",
										"∀i:I. (∀X:set(I). X ∈ {A, B} ⇒ i ∈ X) ⇒ i ∈ A ∩ B",
										BySets())
									singleton := c.TermAs[Set[Set[I]]]("{B}")
									c.Show(
										"the pair is a finite subfamily of U",
										By(
											common,
											members,
											finite_set.FiniteInsert.At(A, singleton),
											finite_set.FiniteSing.At(B),
											set_order.InsertSubset.At(singleton, U, A),
											set_order.SingSubset.At(U, B)))
								}))
							b.Show(
								"maximality puts the intersection in U",
								By(fipU, maximalU, pairForces, At(containsFiniteMeet, U, b.TermAs[Set[I]]("A ∩ B"))))
						})),
					Case(
						"every superset of a member belongs to U",
						Derive(func(b *Argument) {
							A := b.FixAs[Set[I]]("A")
							B := b.FixAs[Set[I]]("B")
							inclusion := b.Assume()
							singletonForces := b.Have(
								"the member A witnesses a finite intersection contained in B",
								"∃H:set(set(I)). finite(H) ∧ H ⊆ U ∧ (∀i:I. (∀X:set(I). X ∈ H ⇒ i ∈ X) ⇒ i ∈ B)",
								Derive(func(c *Argument) {
									c.Take(c.TermAs[Set[Set[I]]]("{A}"))
									common := c.Have(
										"a point of A lies in B",
										"∀i:I. (∀X:set(I). X ∈ {A} ⇒ i ∈ X) ⇒ i ∈ B",
										BySets(inclusion))
									c.Show(
										"the singleton is a finite subfamily of U",
										By(common, inclusion, finite_set.FiniteSing.At(A), set_order.SingSubset.At(U, A)))
								}))
							b.Show(
								"maximality puts B in U",
								By(fipU, maximalU, singletonForces, At(containsFiniteMeet, U, B)))
						})),
					Case(
						"an omitted set has a complement containing a finite intersection",
						Derive(func(b *Argument) {
							A := b.FixAs[Set[I]]("A")
							b.Cases(b.Term("A ∈ U"))
							b.When(
								"the set itself is a member",
								func(c *Argument, inU Fact) {
									c.Show(
										"the first alternative holds",
										By(inU))
								})
							b.Otherwise(
								"use a finite obstruction to membership",
								func(c *Argument, omitted Fact) {
									J, avoids := c.ObtainAs[Set[Set[I]]](
										"the obstruction has common points only outside A",
										"∃J:set(set(I)). finite(J) ∧ J ⊆ U ∧ (∀i:I. (∀X:set(I). X ∈ J ⇒ i ∈ X) ⇒ i ∉ A)",
										By(maximalU, omitted, At(obstruction, U, A)))
									supported := c.Have(
										"the complement contains the obstructing intersection",
										"∃H:set(set(I)). finite(H) ∧ H ⊆ U ∧ (∀i:I. (∀X:set(I). X ∈ H ⇒ i ∈ X) ⇒ i ∈ 𝕌 ∖ A)",
										Witness(J),
										BySets(avoids))
									c.Show(
										"maximality puts the complement in U",
										By(fipU, maximalU, supported, At(containsFiniteMeet, U, c.TermAs[Set[I]]("𝕌 ∖ A"))))
								})
						})),
				))
		})

		extend := ctx.Lemma(Statement{
			Binders:    "∀F:set(set(I)).",
			Hypotheses: []string{"«Fip»(F)"},
			Conclusion: "∃U:set(set(I)). ultra_on(U) ∧ F ⊆ U",
		}, func(a *Argument, F *Expr[Set[Set[I]]], fip Fact) {
			U, maximal := a.ObtainAs[Set[Set[I]]](
				"choose a maximal extension with the finite intersection property",
				"∃U:set(set(I)). F ⊆ U ∧ «Fip»(U) ∧ «Maximal»(U)",
				By(fip, At(maximalExtension, F)))
			a.Take(U)
			a.Show(
				"the maximal extension is an ultrafilter",
				By(maximal, At(maximalIsUltra, U)))
		})

		tailBound := ctx.Lemma(Statement{
			Binders: "∀G:set(set(num)).",
			Hypotheses: []string{
				"finite(G)",
				"∀A:set(num). A ∈ G ⇒ ∃n:num. A = {m:num | n ≤ m}",
			},
			Conclusion: "∃N:num. ∀p:num. N ≤ p ⇒ ∀A:set(num). A ∈ G ⇒ p ∈ A",
		}, func(a *Argument, _ *Expr[Set[Set[Nat]]], h Fact) {
			hypotheses := a.Conjuncts(
				h,
				"the family is finite",
				"each member is a tail")
			finiteG, eachIsTail := hypotheses[0], hypotheses[1]
			a.Show(
				"induct on the finite family of tails",
				ByInduction(finite_set.FiniteInduct, finiteG, Generalizing(eachIsTail),
					Case(
						"every index works for the empty family",
						Derive(func(b *Argument) {
							b.Assume()
							b.Take(b.TermAs[Nat]("0"))
							b.Show(
								"the empty family places no restrictions",
								BySets())
						})),
					Case(
						"adjoining a tail only raises the required cutoff",
						Derive(func(b *Argument) {
							X := b.FixAs[Set[Nat]]("X")
							s := b.FixAs[Set[Set[Nat]]]("s")
							induction := b.Assume()
							allTails := b.Assume()
							oldTails := b.Have(
								"the earlier members are tails",
								"∀A:set(num). A ∈ s ⇒ ∃n:num. A = {m:num | n ≤ m}",
								BySets(allTails))
							M, oldBound := b.ObtainAs[Nat](
								"choose a common cutoff for the earlier members",
								"∃M:num. ∀p:num. M ≤ p ⇒ ∀A:set(num). A ∈ s ⇒ p ∈ A",
								By(induction, oldTails))
							n, newTail := b.ObtainAs[Nat](
								"read the cutoff of the new tail",
								"∃n:num. X = {m:num | n ≤ m}",
								By(allTails.At(X), set_basic.InInsert.At(s, X, X)))
							cutoff := b.TermAs[Nat]("M + n")
							b.Take(cutoff)
							p := b.FixAs[Nat]("p")
							above := b.Assume()
							aboveOld := b.Have(
								"p is beyond the old cutoff",
								"M ≤ p",
								By(above, nat_order.LessEqAdd.At(M, n), nat_order.LessEqTrans.At(M, cutoff, p)))
							aboveNew := b.Have(
								"p is beyond the new cutoff",
								"n ≤ p",
								By(above, nat_order.LessEqAddLeft.At(M, n), nat_order.LessEqTrans.At(n, cutoff, p)))
							inNew := b.Have(
								"p belongs to the newly adjoined tail",
								"p ∈ X",
								BySets(aboveNew, newTail))
							b.Show(
								"p belongs to all the enlarged family's tails",
								BySets(oldBound.At(p), aboveOld, inNew))
						})),
				))
		})

		return ctx.Theorem(headline, func(a *Argument, F *Expr[Set[Set[I]]], fip Fact) {
			a.Show(
				"extend the prescribed family and the natural-number tails",
				SplitConj(
					Case(
						"the prescribed family has an ultrafilter extension",
						By(fip, At(extend, F))),
					Case(
						"the family of tails also has an ultrafilter extension",
						Derive(func(b *Argument) {
							T, definition := b.LetAs[Set[Set[Nat]]]("T", "{A:set(num) | ∃n:num. A = {m:num | n ≤ m}}")
							inT := b.Have(
								"read membership in the family of tails",
								"∀A:set(num). A ∈ T ⇔ ∃n:num. A = {m:num | n ≤ m}",
								BySets(definition))
							fipT := b.Have(
								"every finite family of tails has a common point",
								"∀G:set(set(num)). finite(G) ∧ G ⊆ T ⇒ ∃i:num. ∀A:set(num). A ∈ G ⇒ i ∈ A",
								Derive(func(c *Argument) {
									G := c.FixAs[Set[Set[Nat]]]("G")
									finiteSubfamily := c.Assume()
									cutoffs := c.Have(
										"each member of the finite subfamily is a tail",
										"∀A:set(num). A ∈ G ⇒ ∃n:num. A = {m:num | n ≤ m}",
										BySets(finiteSubfamily, definition))
									N, bound := c.ObtainAs[Nat](
										"choose a common cutoff for these tails",
										"∃N:num. ∀p:num. N ≤ p ⇒ ∀A:set(num). A ∈ G ⇒ p ∈ A",
										By(finiteSubfamily, cutoffs, At(tailBound, G)))
									c.Take(N)
									c.Show(
										"the cutoff itself belongs to each tail",
										By(bound.At(N), nat_order.LessEqRefl.At(N)))
								}))
							V, extension := b.ObtainAs[Set[Set[Nat]]](
								"extend the tail family on the naturals",
								"∃V:set(set(num)). ultra_on(V) ∧ T ⊆ V",
								By(fipT, At(ctx.AtTypeVars(extend, TypeBinder.BindI[Nat]()), T)))
							allTails := b.Have(
								"each tail belongs to the extension",
								"∀n:num. {m:num | n ≤ m} ∈ V",
								Derive(func(c *Argument) {
									n := c.FixAs[Nat]("n")
									tail := c.TermAs[Set[Nat]]("{m:num | n ≤ m}")
									threshold := c.Have(
										"the tail has threshold n",
										"∃j:num. {m:num | n ≤ m} = {m:num | j ≤ m}",
										Witness(n),
										Refl())
									inFamily := c.Have(
										"the tail lies in the original family",
										"{m:num | n ≤ m} ∈ T",
										By(inT.At(tail), threshold))
									c.Show(
										"the extension contains this tail",
										By(extension, inFamily, set_basic.SubsetDef.At(T, V)))
								}))
							b.Take(V)
							b.Show(
								"the extended ultrafilter contains every tail",
								By(extension, allTails))
						})),
				))
		})
	}),
})}
