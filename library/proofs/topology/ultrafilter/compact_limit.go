package ultrafilter

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// UltraFiniteMeet — an ultrafilter holds the meet of finitely many of its
// sets: by induction on the finite index set, the empty meet is the whole
// index set, which the ultrafilter holds as the complement of the empty
// set it omits, and adjoining an index intersects the meet with one more
// set of the ultrafilter.
var UltraFiniteMeet = ultraFiniteMeetThm{family.Add(registry.ProofEntry{
	Name: "UltraFiniteMeet",
	Key:  "prop_e8088392d45ea95a",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(I)). ∀G:set(B). ∀P:(B → set(I)).",
		Hypotheses: []string{
			"ultra_on(U)",
			"finite(G)",
			"∀C:B. C ∈ G ⇒ P(C) ∈ U",
		},
		Conclusion: "{i:I | ∀C:B. C ∈ G ⇒ i ∈ P(C)} ∈ U",
	}, func(a *Argument, U *Expr[Set[Set[I]]], G *Expr[Set[B]], P *Arrow[B, Set[I]], assumptions Fact) {
		data := a.Conjuncts(
			assumptions,
			"U is an ultrafilter",
			"the index set is finite",
			"each indexed set lies in U")
		filterLaws := a.Conjuncts(
			a.Unfolded(data[0], UltraOnDef),
			"the empty set is outside the ultrafilter",
			"closure under binary intersections",
			"upward closure",
			"the ultrafilter alternative")
		a.Show(
			"finitely many sets of U have their meet in U",
			ByInduction(finite_set.FiniteInduct.Inst[B](), data[1], Generalizing(data[2]),
				Case(
					"the empty meet is the whole index set",
					Derive(func(b *Argument) {
						empty := b.TermAs[Set[I]]("∅")
						complement := b.Have(
							"the complement of the empty set is the whole index set",
							"𝕌⟨A:I⟩ ∖ ∅ = 𝕌",
							BySets())
						universe := b.Have(
							"the whole index set belongs to the ultrafilter",
							"𝕌⟨A:I⟩ ∈ U",
							By(Normalized, filterLaws[0], filterLaws[3].At(empty), complement))
						vacuous := b.Have(
							"no index constrains a point of the empty meet",
							"{i:I | ∀C:B. C ∈ ∅ ⇒ i ∈ P(C)} = 𝕌",
							BySets())
						b.Show(
							"the empty meet is in U",
							By(universe, vacuous))
					})),
				Case(
					"adjoining an index intersects the meet with one more set of U",
					Derive(func(b *Argument) {
						C := b.FixAs[B]("C")
						s := b.FixAs[Set[B]]("s")
						induction := b.Assume()
						allLarge := b.Assume()
						large := b.TermAs[Fun[B, Bool]]("λD:B. P(D) ∈ U")
						insertedAndOld := b.Have(
							"the new set and all earlier sets lie in U",
							"P(C) ∈ U ∧ (∀D:B. D ∈ s ⇒ P(D) ∈ U)",
							By(allLarge, set_basic.ForallInInsert.At(large, C, s)))
						insertion := b.Conjuncts(
							insertedAndOld,
							"the new set lies in U",
							"the earlier sets lie in U")
						oldMeet := b.Have(
							"the earlier sets have their meet in U",
							"{i:I | ∀D:B. D ∈ s ⇒ i ∈ P(D)} ∈ U",
							By(induction, insertion[1]))
						intersection := b.Have(
							"the enlarged meet is the new set intersected with the earlier meet",
							"{i:I | ∀D:B. D ∈ insert(C, s) ⇒ i ∈ P(D)} = P(C) ∩ {i:I | ∀D:B. D ∈ s ⇒ i ∈ P(D)}",
							BySets())
						b.Show(
							"the enlarged meet is in U",
							By(
								insertion[0],
								oldMeet,
								intersection,
								filterLaws[1].At(b.TermAs[Set[I]]("P(C)"), b.TermAs[Set[I]]("{i:I | ∀D:B. D ∈ s ⇒ i ∈ P(D)}"))))
					}))))
	}),
})}

// CompactLimit gives the unique ultrafilter limit of a family in a compact
// Hausdorff space. The limit lies in closed sets with large preimage and is
// preserved by continuous maps and refinements along projections.
var CompactLimit = compactLimitThm{family.Add(registry.ProofEntry{
	Name: "CompactLimit",
	Key:  "prop_b62834f1067e3010",
	Reading: "An ultrafilter in a compact Hausdorff space has a unique limit. Closed " +
		"conditions, continuous operations and refinements along projections preserve the limit.",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(I)). ∀T:set(set(A)). ∀f:(I → A).",
		Hypotheses: []string{
			"ultra_on(U)",
			"hausdorff(T)",
			"compact_in(T, ⋃T)",
			"∀i:I. f(i) ∈ ⋃T",
		},
		Conclusion: "∃x:A. " +
			"    ultra_limit(U, T, f, x) ∧ " +
			"    (∀y:A. ultra_limit(U, T, f, y) ⇒ y = x) ∧ " +
			"    (∀C:set(A). closed_in(T, C) ∧ {i:I | f(i) ∈ C} ∈ U ⇒ x ∈ C) ∧ " +
			"    (∀g:(A → B). ∀V:set(set(B)). " +
			"        continuous_map(T, V, g) ⇒ ultra_limit(U, V, λi:I. g(f(i)), g(x))) ∧ " +
			"    (∀p:(D → I). ∀W:set(set(D)). " +
			"        (∀B:set(I). B ∈ U ⇒ {j:D | p(j) ∈ B} ∈ W) ⇒ ultra_limit(W, T, λj:D. f(p(j)), x))",
		Abbrev: Abbrev{
			{Name: "Preimage", Text: "λh:(I → A). λC:set(A). {i:I | h(i) ∈ C}"},
			{Name: "MeetPreimage", Text: "λh:(I → A). λG:set(set(A)). {i:I | ∀C:set(A). C ∈ G ⇒ h(i) ∈ C}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		closedPoint := ctx.Lemma(Statement{
			Binders:    "∀U:set(set(I)). ∀T:set(set(A)). ∀f:(I → A).",
			Hypotheses: []string{"ultra_on(U)", "compact_in(T, ⋃T)", "∀i:I. f(i) ∈ ⋃T"},
			Conclusion: "∃x:A. x ∈ ⋃T ∧ (∀C:set(A). closed_in(T, C) ∧ «Preimage»(f, C) ∈ U ⇒ x ∈ C)",
		}, func(
			a *Argument,
			U *Expr[Set[Set[I]]],
			T *Expr[Set[Set[A]]],
			f *Arrow[I, A],
			ultra, compactSpace, inSpace Fact,
		) {
			filterLaws := a.Conjuncts(
				a.Unfolded(ultra, UltraOnDef),
				"the empty set is outside the ultrafilter",
				"closure under binary intersections",
				"upward closure",
				"the ultrafilter alternative")
			F, familyDefinition := a.LetAs[Set[Set[A]]](
				"F", "{C:set(A) | closed_in(T, C) ∧ «Preimage»(f, C) ∈ U}")
			inFamily := a.Have(
				"the family consists of the closed sets with large preimage",
				"∀C:set(A). C ∈ F ⇔ closed_in(T, C) ∧ «Preimage»(f, C) ∈ U",
				BySets(familyDefinition))
			closed := a.Have(
				"every member of the family is closed",
				"∀C:set(A). C ∈ F ⇒ closed_in(T, C)",
				Derive(func(b *Argument) {
					C := b.FixAs[Set[A]]("C")
					member := b.Assume()
					b.Show(
						"membership gives closedness",
						By(member, inFamily.At(C)))
				}))
			finiteIntersections := a.Have(
				"each finite subfamily meets in the space",
				"∀G:set(set(A)). finite(G) ∧ G ⊆ F ⇒ ⋃T ∩ ⋂G ≠ ∅",
				Derive(func(b *Argument) {
					G := b.FixAs[Set[Set[A]]]("G")
					finiteSubfamily := b.Assume()
					subfamily := b.Conjuncts(
						finiteSubfamily,
						"the subfamily is finite",
						"the subfamily lies in F")
					large := b.Have(
						"every member of the subfamily has large preimage",
						"∀C:set(A). C ∈ G ⇒ «Preimage»(f, C) ∈ U",
						Derive(func(c *Argument) {
							C := c.FixAs[Set[A]]("C")
							member := c.Assume()
							c.Show(
								"the member belongs to the family of sets with large preimage",
								By(member, subfamily[1], inFamily.At(C), set_basic.SubsetDef.At(G, F)))
						}))
					commonPreimage := b.Have(
						"the common preimage is large",
						"«MeetPreimage»(f, G) ∈ U",
						By(
							ultra,
							subfamily[0],
							large,
							b.Have(
								"it is the meet of the preimages",
								"«MeetPreimage»(f, G) = {i:I | ∀C:set(A). C ∈ G ⇒ i ∈ «Preimage»(f, C)}",
								BySets()),
							At(UltraFiniteMeet, U, G, b.TermAs[Fun[Set[A], Set[I]]]("λC:set(A). «Preimage»(f, C)"))))
					i, common := b.ObtainAs[I](
						"a large preimage contains an index",
						"∃i:I. i ∈ «MeetPreimage»(f, G)",
						By(
							filterLaws[0],
							commonPreimage,
							set_basic.MemberNotEmpty.At(b.TermAs[Set[I]]("«MeetPreimage»(f, G)"))))
					meeting := b.Have(
						"the image of the index meets every member in the space",
						"f(i) ∈ ⋃T ∩ ⋂G",
						BySets(inSpace.At(i), common))
					b.Show(
						"the finite intersection in the space is nonempty",
						By(Normalized, meeting, set_basic.MemberNotEmpty.At(b.TermAs[Set[A]]("⋃T ∩ ⋂G"))))
				}))
			compactIntersections := a.Have(
				"the finite intersection property gives a common point in the compact space",
				Statement{
					Binders: "∀K:set(set(A)).",
					Hypotheses: []string{
						"∀C:set(A). C ∈ K ⇒ closed_in(T, C)",
						"∀G:set(set(A)). finite(G) ∧ G ⊆ K ⇒ ⋃T ∩ ⋂G ≠ ∅",
					},
					Conclusion: "⋃T ∩ ⋂K ≠ ∅",
				},
				By(compactSpace, compact.CompactFip.At(T, a.TermAs[Set[A]]("⋃T"))))
			x, common := a.ObtainAs[A](
				"choose a point that lies in every member of the family",
				"∃x:A. x ∈ ⋃T ∩ ⋂F",
				By(
					closed,
					finiteIntersections,
					compactIntersections.At(F),
					set_basic.MemberNotEmpty.At(a.TermAs[Set[A]]("⋃T ∩ ⋂F"))))
			a.Take(x)
			a.Show(
				"the point lies in the space and satisfies each closed condition",
				SplitConj(
					Case(
						"the point belongs to the space",
						BySets(common)),
					Case(
						"the point satisfies every closed condition with large preimage",
						Derive(func(b *Argument) {
							C := b.FixAs[Set[A]]("C")
							condition := b.Assume()
							b.Show(
								"the closed condition is among the sets containing the point",
								BySets(common, inFamily.At(C), condition))
						})),
				))
		})

		limitFromClosed := ctx.Lemma(Statement{
			Binders: "∀U:set(set(I)). ∀T:set(set(A)). ∀f:(I → A). ∀x:A.",
			Hypotheses: []string{
				"ultra_on(U)", "∀i:I. f(i) ∈ ⋃T", "x ∈ ⋃T",
				"∀C:set(A). closed_in(T, C) ∧ «Preimage»(f, C) ∈ U ⇒ x ∈ C",
			},
			Conclusion: "ultra_limit(U, T, f, x)",
		}, func(
			a *Argument,
			U *Expr[Set[Set[I]]],
			T *Expr[Set[Set[A]]],
			f *Arrow[I, A],
			x *Expr[A],
			ultra, inSpace, xInSpace, closedConditions Fact,
		) {
			filterLaws := a.Conjuncts(
				a.Unfolded(ultra, UltraOnDef),
				"the empty set is outside the ultrafilter",
				"closure under binary intersections",
				"upward closure",
				"the ultrafilter alternative")
			a.Show(
				"the point in all large closed conditions is an ultrafilter limit",
				Unfold(UltraLimitDef),
				SplitConj(
					Case(
						"the point belongs to the space",
						By(xInSpace)),
					Case(
						"every open neighbourhood has large preimage",
						Derive(func(b *Argument) {
							V := b.FixAs[Set[A]]("V")
							neighbourhood := b.Assume()
							conditions := b.Conjuncts(
								neighbourhood,
								"the neighbourhood is open",
								"the neighbourhood contains the point")
							closed := b.Have(
								"the complement in the space is closed",
								"closed_in(T, ⋃T ∖ V)",
								By(conditions[0], topological_space.OpenClosedComplement.At(T, V)))
							outside := b.Have(
								"the point lies outside the complement",
								"x ∉ ⋃T ∖ V",
								BySets(conditions[1]))
							complement := b.TermAs[Set[A]]("⋃T ∖ V")
							small := b.Have(
								"the complement does not have large preimage",
								"«Preimage»(f, ⋃T ∖ V) ∉ U",
								By(closed, outside, closedConditions.At(complement)))
							preimageComplement := b.Have(
								"the complement pulls back to the complementary set of indices",
								"«Preimage»(f, ⋃T ∖ V) = 𝕌 ∖ «Preimage»(f, V)",
								BySets(inSpace))
							preimage := b.TermAs[Set[I]]("«Preimage»(f, V)")
							b.Show(
								"the ultrafilter alternative makes the neighbourhood preimage large",
								By(small, preimageComplement, filterLaws[3].At(preimage)))
						})),
				))
		})

		uniqueLimit := ctx.Lemma(Statement{
			Binders: "∀U:set(set(I)). ∀T:set(set(A)). ∀f:(I → A). ∀x y:A.",
			Hypotheses: []string{
				"ultra_on(U)",
				"hausdorff(T)",
				"ultra_limit(U, T, f, x)",
				"ultra_limit(U, T, f, y)",
			},
			Conclusion: "y = x",
		}, func(
			a *Argument,
			U *Expr[Set[Set[I]]],
			T *Expr[Set[Set[A]]],
			f *Arrow[I, A],
			x, y *Expr[A],
			ultra, hausdorff, limitX, limitY Fact,
		) {
			distinct := a.SupposeNot()
			filterLaws := a.Conjuncts(
				a.Unfolded(ultra, UltraOnDef),
				"the empty set is outside the ultrafilter",
				"closure under binary intersections",
				"upward closure",
				"the ultrafilter alternative")
			atX := a.Conjuncts(
				a.Unfolded(limitX, UltraLimitDef),
				"x belongs to the space",
				"neighbourhoods of x have large preimages")
			atY := a.Conjuncts(
				a.Unfolded(limitY, UltraLimitDef),
				"y belongs to the space",
				"neighbourhoods of y have large preimages")
			separate := a.Unfolded(hausdorff, topological_space.HausdorffDef)
			u, v, disjoint := a.Obtain2As[Set[A], Set[A]](
				"separate the distinct limits by open neighbourhoods",
				"∃u v:set(A). u ∈ T ∧ v ∈ T ∧ x ∈ u ∧ y ∈ v ∧ u ∩ v = ∅",
				By(atX[0], atY[0], distinct, separate.At(x, y)))
			large := a.Have(
				"both neighbourhood preimages belong to the ultrafilter",
				"«Preimage»(f, u) ∈ U ∧ «Preimage»(f, v) ∈ U",
				By(disjoint, atX[1].At(u), atY[1].At(v)))
			emptyMeet := a.Have(
				"the two neighbourhood preimages are disjoint",
				"«Preimage»(f, u) ∩ «Preimage»(f, v) = ∅",
				BySets(disjoint))
			preU := a.TermAs[Set[I]]("«Preimage»(f, u)")
			preV := a.TermAs[Set[I]]("«Preimage»(f, v)")
			a.Show(
				"their intersection cannot be both empty and large",
				By(filterLaws[0], large, emptyMeet, filterLaws[1].At(preU, preV)))
		})

		mapLimit := ctx.Lemma(Statement{
			Binders:    "∀U:set(set(I)). ∀T:set(set(A)). ∀V:set(set(B)). ∀f:(I → A). ∀g:(A → B). ∀x:A.",
			Hypotheses: []string{"continuous_map(T, V, g)", "ultra_limit(U, T, f, x)", "∀i:I. f(i) ∈ ⋃T"},
			Conclusion: "ultra_limit(U, V, λi:I. g(f(i)), g(x))",
		}, func(
			a *Argument,
			U *Expr[Set[Set[I]]],
			T *Expr[Set[Set[A]]],
			V *Expr[Set[Set[B]]],
			f *Arrow[I, A],
			g *Arrow[A, B],
			x *Expr[A],
			continuousMap, limit, inSpace Fact,
		) {
			atX := a.Conjuncts(
				a.Unfolded(limit, UltraLimitDef),
				"x belongs to the source space",
				"neighbourhoods of x have large preimages")
			mapLaws := a.Conjuncts(
				a.Unfolded(continuousMap, continuous.ContinuousMap),
				"the map takes the source into the target",
				"relative preimages of opens are open")
			a.Show(
				"a continuous map carries the limit to the image point",
				Unfold(UltraLimitDef),
				SplitConj(
					Case(
						"the image point belongs to the target space",
						By(atX[0], mapLaws[0].At(x))),
					Case(
						"each open neighbourhood of the image point pulls back to a large set of indices",
						Derive(func(b *Argument) {
							N := b.FixAs[Set[B]]("N")
							neighbourhood := b.Assume()
							conditions := b.Conjuncts(
								neighbourhood,
								"the neighbourhood is open",
								"the neighbourhood contains the image point")
							P, relative := b.LetAs[Set[A]]("P", "preimage_on(⋃T, g, N)")
							open := b.Have(
								"the relative preimage is open in the source",
								"P ∈ T",
								By(Normalized, relative, conditions[0], mapLaws[1].At(N)))
							inPreimage := b.Have(
								"the limit belongs to the relative preimage",
								"x ∈ P",
								BySets(relative, atX[0], conditions[1]))
							large := b.Have(
								"the relative preimage pulls back to a large index set",
								"«Preimage»(f, P) ∈ U",
								By(open, inPreimage, atX[1].At(P)))
							composition := b.Have(
								"the index set is the preimage under the composite",
								"«Preimage»(f, P) = {i:I | g(f(i)) ∈ N}",
								BySets(relative, inSpace))
							b.Show(
								"the composite has large preimage of the target neighbourhood",
								By(large, composition))
						})),
				))
		})

		refineLimit := ctx.Lemma(Statement{
			Binders:    "∀U:set(set(I)). ∀T:set(set(A)). ∀f:(I → A). ∀x:A. ∀p:(D → I). ∀W:set(set(D)).",
			Hypotheses: []string{"ultra_limit(U, T, f, x)", "∀B:set(I). B ∈ U ⇒ {j:D | p(j) ∈ B} ∈ W"},
			Conclusion: "ultra_limit(W, T, λj:D. f(p(j)), x)",
		}, func(
			a *Argument,
			U *Expr[Set[Set[I]]],
			T *Expr[Set[Set[A]]],
			f *Arrow[I, A],
			x *Expr[A],
			p *Arrow[D, I],
			W *Expr[Set[Set[D]]],
			limit, pullback Fact,
		) {
			atX := a.Conjuncts(
				a.Unfolded(limit, UltraLimitDef),
				"x belongs to the space",
				"neighbourhoods of x have large preimages")
			a.Show(
				"the projection refinement keeps the limit",
				Unfold(UltraLimitDef),
				SplitConj(
					Case(
						"the limit still belongs to the space",
						By(atX[0])),
					Case(
						"the projection pulls back each large neighbourhood preimage",
						Derive(func(b *Argument) {
							V := b.FixAs[Set[A]]("V")
							neighbourhood := b.Assume()
							large := b.Have(
								"the original neighbourhood preimage is large",
								"«Preimage»(f, V) ∈ U",
								By(neighbourhood, atX[1].At(V)))
							composition := b.Have(
								"the pulled-back index set is the preimage under the composite",
								"{j:D | p(j) ∈ «Preimage»(f, V)} = {j:D | f(p(j)) ∈ V}",
								BySets())
							preimage := b.TermAs[Set[I]]("«Preimage»(f, V)")
							b.Show(
								"the refined neighbourhood preimage is large",
								By(large, composition, pullback.At(preimage)))
						})),
				))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			U *Expr[Set[Set[I]]],
			T *Expr[Set[Set[A]]],
			f *Arrow[I, A],
			ultra, hausdorff, compactSpace, inSpace Fact,
		) {
			x, common := a.ObtainAs[A](
				"choose a common point of the closed sets with large preimage",
				"∃x:A. x ∈ ⋃T ∧ (∀C:set(A). closed_in(T, C) ∧ «Preimage»(f, C) ∈ U ⇒ x ∈ C)",
				By(ultra, compactSpace, inSpace, At(closedPoint, U, T, f)))
			conditions := a.Conjuncts(
				common,
				"the common point belongs to the space",
				"the common point satisfies the closed conditions")
			limit := a.Have(
				"the common point is an ultrafilter limit",
				"ultra_limit(U, T, f, x)",
				By(ultra, conditions[0], inSpace, conditions[1], At(limitFromClosed, U, T, f, x)))
			a.Take(x)
			a.Show(
				"the chosen point satisfies the limit and preservation properties",
				SplitConjAll(
					Case(
						"the chosen point is a limit",
						By(limit)),
					Case(
						"every limit agrees with the chosen point",
						Derive(func(b *Argument) {
							y := b.FixAs[A]("y")
							otherLimit := b.Assume()
							b.Show(
								"Hausdorff separation gives uniqueness",
								By(ultra, hausdorff, limit, otherLimit, At(uniqueLimit, U, T, f, x, y)))
						})),
					Case(
						"the chosen point satisfies each closed condition",
						By(conditions[1])),
					Case(
						"continuous maps preserve the limit",
						Derive(func(b *Argument) {
							g := b.FixAs[Fun[A, B]]("g")
							V := b.FixAs[Set[Set[B]]]("V")
							continuousMap := b.Assume()
							b.Show(
								"the image of the chosen point is the limit of the composite",
								By(continuousMap, limit, inSpace, At(mapLimit, U, T, V, f, g, x)))
						})),
					Case(
						"projection refinements preserve the limit",
						Derive(func(b *Argument) {
							p := b.FixAs[Fun[D, I]]("p")
							W := b.FixAs[Set[Set[D]]]("W")
							pullback := b.Assume()
							b.Show(
								"the precomposed family converges to the same point",
								By(limit, pullback, At(refineLimit, U, T, f, x, p, W)))
						})),
				))
		})
	}),
})}
