// fip_families.go — families of closed sets that meet a compact set in a
// common point: a family refined by sets meeting the compact set, a
// directed family, a chain, and a family indexed by the finite subsets of a
// set that shrinks as the subset grows. Each has the finite intersection
// property on the compact set, which CompactFip turns into a common point.

package compact

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CompactMeetsRefinedFamily — a family F of closed sets meets a compact
// set K once some nonempty family P of sets meeting K refines F: every
// member of P and every member of F contain a member of P. A finite
// subfamily of F is then refined by one member of P, by induction on the
// subfamily, so F has the finite intersection property on K.
var CompactMeetsRefinedFamily = compactMeetsRefinedFamilyThm{family.Add(registry.ProofEntry{
	Name: "CompactMeetsRefinedFamily",
	Key:  "prop_89995fdcfe987255",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K:set(A). ∀F P:set(set(A)).",
		Hypotheses: []string{
			"compact_in(T, K)",
			"P ≠ ∅⟨A:A → bool⟩",
			"∀E:set(A). E ∈ F ⇒ closed_in(T, E)",
			"∀D:set(A). D ∈ P ⇒ K ∩ D ≠ ∅⟨A:A⟩",
			"∀D E:set(A). D ∈ P ∧ E ∈ F ⇒ ∃L:set(A). L ∈ P ∧ L ⊆ D ∩ E",
		},
		Conclusion: "K ∩ ⋂F ≠ ∅⟨A:A⟩",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[Set[A]],
		F, P *Expr[Set[Set[A]]],
		compactK, refinersExist, closedMembers, refinersMeetK, refine Fact,
	) {
		finiteIntersections := a.Have(
			"every finite subfamily of F meets K",
			"∀G:set(set(A)). finite(G) ∧ G ⊆ F ⇒ K ∩ ⋂G ≠ ∅",
			Derive(func(b *Argument) {
				b.FixAs[Set[Set[A]]]("G")
				finiteSubfamily := b.Assume()
				refiner, refinesG := b.Obtain(
					"one member of P lies inside ⋂G",
					"∃L:set(A). L ∈ P ∧ L ⊆ ⋂G",
					Named("L"),
					Derive(func(c *Argument) {
						finiteInF := c.Have(
							"G is finite and its members lie in F",
							"finite(G) ∧ (∀E:set(A). E ∈ G ⇒ E ∈ F)",
							BySets(finiteSubfamily))
						c.Show(
							"refine G one member at a time",
							ByInduction(
								At(
									finite_set.FiniteInductFreshOn.Inst[Set[A]](),
									c.TermAs[Fun[Set[Set[A]], Bool]]("λG:set(set(A)). ∃L:set(A). L ∈ P ∧ L ⊆ ⋂G"),
									c.TermAs[Fun[Set[A], Bool]]("λE:set(A). E ∈ F")),
								finiteInF,
								Case(
									"any member of P lies inside the empty intersection",
									BySets(refinersExist)),
								Case(
									"refine by the added member",
									Derive(func(d *Argument) {
										E := d.FixAs[Set[A]]("E")
										d.FixAs[Set[Set[A]]]("H")
										step := d.Assume()
										parts := d.Conjuncts(
											step,
											"a member of P lies inside ⋂H",
											"E is not in H",
											"H is finite",
											"E is in F",
											"the members of H are in F")
										M, insideH := d.Unpack(parts[0], "M")
										N, insideBoth := d.Obtain(
											"a member of P lies inside M ∩ E",
											"∃N:set(A). N ∈ P ∧ N ⊆ M ∩ E",
											Named("N"),
											By(refine.At(M, E), parts[3], insideH))
										d.Take(N)
										d.Show(
											"it lies inside the enlarged intersection",
											BySets(insideH, insideBoth))
									})),
							))
					}))
				meets := b.Have(
					"K meets the refining member",
					"K ∩ L ≠ ∅",
					By(refinersMeetK.At(refiner), refinesG))
				b.Show(
					"so K meets ⋂G",
					BySets(meets, refinesG))
			}))
		a.Show(
			"by compactness K meets the whole intersection",
			By(closedMembers, finiteIntersections, compactK, CompactFip.At(T, K)))
	}),
})}

// CompactMeetsDirectedFamily — a nonempty downward-directed family of
// closed sets each meeting a compact set K has a point of K in common: the
// family refines itself.
var CompactMeetsDirectedFamily = compactMeetsDirectedFamilyThm{family.Add(registry.ProofEntry{
	Name: "CompactMeetsDirectedFamily",
	Key:  "prop_2fb9f7a985992c01",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K:set(A). ∀F:set(set(A)).",
		Hypotheses: []string{
			"compact_in(T, K)",
			"F ≠ ∅⟨A:A → bool⟩",
			"∀E:set(A). E ∈ F ⇒ closed_in(T, E) ∧ K ∩ E ≠ ∅⟨A:A⟩",
			"∀E D:set(A). E ∈ F ∧ D ∈ F ⇒ ∃L:set(A). L ∈ F ∧ L ⊆ E ∩ D",
		},
		Conclusion: "K ∩ ⋂F ≠ ∅⟨A:A⟩",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[Set[A]],
		F *Expr[Set[Set[A]]],
		compactK, nonempty, closedMeetingK, directed Fact,
	) {
		closedMembers := a.Have(
			"each member is closed",
			"∀E:set(A). E ∈ F ⇒ closed_in(T, E)",
			By(closedMeetingK))
		meetK := a.Have(
			"each member meets K",
			"∀E:set(A). E ∈ F ⇒ K ∩ E ≠ ∅",
			By(closedMeetingK))
		a.Show(
			"the family refines itself",
			By(compactK, nonempty, closedMembers, meetK, directed, At(CompactMeetsRefinedFamily, T, K, F, F)))
	}),
})}

// CompactMeetsChain — a nonempty chain of closed sets each meeting
// a compact set K has a point of K in common: a chain is directed.
var CompactMeetsChain = compactMeetsChainThm{family.Add(registry.ProofEntry{
	Name: "CompactMeetsChain",
	Key:  "prop_b9c0ef337f71bf98",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K:set(A). ∀R:set(I). ∀F:(I → set(A)).",
		Hypotheses: []string{
			"compact_in(T, K)",
			"R ≠ ∅⟨A:I⟩",
			"∀r:I. r ∈ R ⇒ closed_in(T, F(r)) ∧ K ∩ F(r) ≠ ∅⟨A:A⟩",
			"∀r s:I. r ∈ R ∧ s ∈ R ⇒ F(r) ⊆ F(s) ∨ F(s) ⊆ F(r)",
		},
		Conclusion: "∃x:A. x ∈ K ∧ (∀r:I. r ∈ R ⇒ x ∈ F(r))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[Set[A]],
		R, F Term,
		compactK, nonempty, closedMeetingK, chain Fact,
	) {
		closedImage := a.Have(
			"each set of the chain is closed and meets K",
			"∀E:set(A). E ∈ image(F, R) ⇒ closed_in(T, E) ∧ K ∩ E ≠ ∅",
			By(
				closedMeetingK,
				At(
					set_image.ForallInImage,
					F,
					R,
					a.TermAs[Fun[Set[A], Bool]]("λE:set(A). closed_in(T, E) ∧ K ∩ E ≠ ∅"))))
		chainDirected := a.Have(
			"a chain is directed: the smaller of two members lies in both",
			"∀E D:set(A). E ∈ image(F, R) ∧ D ∈ image(F, R) ⇒ ∃L:set(A). L ∈ image(F, R) ∧ L ⊆ E ∩ D",
			Derive(func(b *Argument) {
				E := b.FixAs[Set[A]]("E")
				D := b.FixAs[Set[A]]("D")
				bothIn := b.Assume()
				members := b.Conjuncts(
					bothIn,
					"E is in the chain",
					"D is in the chain")
				inChain, alsoInChain := members[0], members[1]
				indices := b.Have(
					"E and D are F(r) and F(s) for r, s ∈ R",
					"∃r s:I. r ∈ R ∧ s ∈ R ∧ E = F(r) ∧ D = F(s)",
					BySets(alsoInChain, inChain))
				comparable := b.Have(
					"so one contains the other",
					"E ⊆ D ∨ D ⊆ E",
					Derive(func(c *Argument) {
						r, s, atIndices := c.Unpack2(indices, "r", "s")
						c.Show(
							"members of a chain are comparable",
							By(Normalized, chain.At(r, s), atIndices))
					}))
				b.Show(
					"take the smaller",
					comparable.SplitDisj(
						LeftHolds(
							"E is the smaller",
							Given(func(c *Argument, smaller Fact) {
								c.Take(E)
								c.Show(
									"E lies in both",
									BySets(inChain, smaller))
							}),
						),
						RightHolds(
							"D is the smaller",
							Given(func(c *Argument, smaller Fact) {
								c.Take(D)
								c.Show(
									"D lies in both",
									BySets(alsoInChain, smaller))
							}),
						),
					))
			}))
		chainNonempty := a.Have(
			"the chain is nonempty",
			"image(F, R) ≠ ∅",
			BySets(nonempty))
		common := a.Have(
			"so K meets the intersection of the chain",
			"K ∩ ⋂image(F, R) ≠ ∅",
			By(
				compactK,
				chainNonempty,
				closedImage,
				chainDirected,
				At(CompactMeetsDirectedFamily, T, K, a.TermAs[Set[Set[A]]]("image(F, R)"))))
		a.Show(
			"a point of that meet lies in every F(r)",
			BySets(a.Simplified(common, Fwd(set_image.IntersImage))))
	}),
})}

// CompactMeetsFiniteSubsetFamily — closed sets D(S), indexed by the finite subsets
// S of M, shrinking as S grows and each meeting a compact set K, have a
// common point in K: the family is directed, D(S ∪ U) lying inside both
// D(S) and D(U).
var CompactMeetsFiniteSubsetFamily = compactMeetsFiniteSubsetFamilyThm{family.Add(registry.ProofEntry{
	Name: "CompactMeetsFiniteSubsetFamily",
	Key:  "prop_10d0016fe13fb1ea",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(B)). ∀K:set(B). ∀M:set(A). ∀D:(set(A) → set(B)).",
		Hypotheses: []string{
			"compact_in(T, K)",
			"∀S:set(A). finite(S) ∧ S ⊆ M ⇒ closed_in(T, D(S)) ∧ K ∩ D(S) ≠ ∅",
			"∀S U:set(A). S ⊆ U ⇒ D(U) ⊆ D(S)",
		},
		Conclusion: "∃x:B. x ∈ K ∧ (∀S:set(A). finite(S) ∧ S ⊆ M ⇒ x ∈ D(S))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[B]]],
		K *Expr[Set[B]],
		M *Expr[Set[A]],
		D *Arrow[Set[A], Set[B]],
		compactK, closedMeetingK, shrinking Fact,
	) {
		finiteSubsets := a.TermAs[Set[Set[A]]]("{S:set(A) | finite(S) ∧ S ⊆ M}")
		members := a.TermAs[Set[Set[B]]]("image(D, {S:set(A) | finite(S) ∧ S ⊆ M})")
		emptyFinite := a.Have(
			"the empty set is finite",
			"finite(∅⟨A:A⟩)",
			By(finite_set.FiniteRules.Inst[A]()))
		nonempty := a.Have(
			"the family holds D(∅), so it is nonempty",
			"image(D, {S:set(A) | finite(S) ∧ S ⊆ M}) ≠ ∅",
			BySets(emptyFinite))
		closedMeeting := a.Have(
			"each member is closed and meets K",
			"∀E:set(B). E ∈ image(D, {S:set(A) | finite(S) ∧ S ⊆ M}) ⇒ closed_in(T, E) ∧ K ∩ E ≠ ∅",
			By(
				Normalized,
				closedMeetingK,
				set_image.ForallInImage.At(
					D,
					finiteSubsets,
					a.TermAs[Fun[Set[B], Bool]]("λE:set(B). closed_in(T, E) ∧ K ∩ E ≠ ∅"))))
		directedFamily := a.Have(
			"the family is directed: D(S ∪ U) lies inside D(S) and D(U)",
			Statement{
				Binders: "∀E L:set(B).",
				Hypotheses: []string{
					"E ∈ image(D, {S:set(A) | finite(S) ∧ S ⊆ M})",
					"L ∈ image(D, {S:set(A) | finite(S) ∧ S ⊆ M})",
				},
				Conclusion: "∃P:set(B). P ∈ image(D, {S:set(A) | finite(S) ∧ S ⊆ M}) ∧ P ⊆ E ∩ L",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[B]]("E")
				b.FixAs[Set[B]]("L")
				inFamily := b.Conjuncts(
					b.Assume(),
					"E is a member",
					"L is a member")
				S, atS := b.ObtainAs[Set[A]](
					"E is D(S) for a finite S ⊆ M",
					"∃S:set(A). finite(S) ∧ S ⊆ M ∧ E = D(S)",
					Named("S"),
					BySets(inFamily[0]))
				U, atU := b.ObtainAs[Set[A]](
					"L is D(U) for a finite U ⊆ M",
					"∃U:set(A). finite(U) ∧ U ⊆ M ∧ L = D(U)",
					Named("U"),
					BySets(inFamily[1]))
				sParts := b.Conjuncts(
					atS,
					"S is finite",
					"S lies in M",
					"E is D(S)")
				uParts := b.Conjuncts(
					atU,
					"U is finite",
					"U lies in M",
					"L is D(U)")
				union := b.TermAs[Set[A]]("S ∪ U")
				unionFinite := b.Have(
					"S ∪ U is finite",
					"finite(S ∪ U)",
					By(sParts[0], uParts[0], finite_set.FiniteUnionImp.At(S, U)))
				unionPart := b.Have(
					"so S ∪ U is a finite part of M",
					"S ∪ U ∈ {S:set(A) | finite(S) ∧ S ⊆ M}",
					BySets(unionFinite, sParts[1], uParts[1]))
				unionMember := b.Have(
					"and D(S ∪ U) is a member",
					"D(S ∪ U) ∈ image(D, {S:set(A) | finite(S) ∧ S ⊆ M})",
					By(unionPart, set_image.FunInImage.At(D, finiteSubsets, union)))
				parts := b.Have(
					"S and U lie in S ∪ U",
					"S ⊆ S ∪ U ∧ U ⊆ S ∪ U",
					BySets())
				shrinks := b.Have(
					"D(S ∪ U) lies inside D(S) and D(U)",
					"D(S ∪ U) ⊆ D(S) ∧ D(S ∪ U) ⊆ D(U)",
					By(parts, shrinking.At(S, union), shrinking.At(U, union)))
				b.Take(D.Apply(union))
				b.Show(
					"D(S ∪ U) is a member inside E ∩ L",
					BySets(unionMember, shrinks, sParts[2], uParts[2]))
			}))
		meets := a.Have(
			"by compactness K meets the whole family",
			"K ∩ ⋂image(D, {S:set(A) | finite(S) ∧ S ⊆ M}) ≠ ∅",
			By(
				compactK,
				nonempty,
				closedMeeting,
				directedFamily,
				At(CompactMeetsDirectedFamily, T, K, members)))
		x, common := a.ObtainAs[B](
			"a point of K in every member",
			"∃x:B. x ∈ K ∧ x ∈ ⋂image(D, {S:set(A) | finite(S) ∧ S ⊆ M})",
			Named("x"),
			BySets(meets))
		parts := a.Conjuncts(
			common,
			"x lies in K",
			"x lies in every member")
		a.Take(x)
		a.Show(
			"x lies in K and in each D(S)",
			SplitConj(
				Case(
					"x lies in K",
					By(parts[0])),
				Case(
					"x lies in D(S) for every finite S ⊆ M",
					Derive(func(b *Argument) {
						b.FixAs[Set[A]]("S")
						finiteIn := b.Conjuncts(
							b.Assume(),
							"S is finite",
							"S lies in M")
						b.Show(
							"D(S) is a member",
							BySets(parts[1], finiteIn[0], finiteIn[1]))
					}))))
	}),
})}
