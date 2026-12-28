// countability.go — how the four countability properties stand to each
// other and to subspaces. A countable base gives a countable base at each
// point, a countable dense set (one point from each non-empty member) and a
// countable subcover of every open cover (one member of the cover around
// each member of the base that fits inside one); a compact space has the
// last too. A regular space with that last property is normal. A locally
// compact space with a countable base is the union of a sequence of
// compact sets, each inside the interior of the next.

package countability

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/separation"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// From a countable base
// ---------------------------------------------------------------------------

// SecondCountableImpSeparable — a space with a countable base has a
// countable dense set: a point picked from each non-empty member of the
// base. The picked points are countably many, the image of a part of a
// countable family; they lie in the space, each in its member of the
// base, an open set; and they meet every non-empty open set, which
// holds a member of the base about one of its points. A set of points
// of the space meeting every non-empty open set is dense
// (topological_space.DenseMeetsOpen). The empty member is left out: the
// point picked from it is arbitrary, possibly outside the space.
var SecondCountableImpSeparable = secondCountableImpSeparableThm{family.Add(registry.ProofEntry{
	Name: "SecondCountableImpSeparable",
	Key:  "prop_881b8c2d325a6a07",
	Build: topological_space.IsTopology.Law(Statement{
		Hypotheses: []string{
			"second_countable_space(T)",
		},
		Conclusion: "separable_space(T)",
	},
		func(a *Argument, topology topological_space.IsTopologyFact[on.T], secondCountable Fact) {
			_, base := a.UnpackAs[Set[Set[A]]](a.Unfolded(secondCountable, SecondCountableSpaceDef), "b")
			given := a.Conjuncts(
				base,
				"b is countable",
				"b is a base of the topology")
			countableBase, isBase := given[0], given[1]
			basis := a.Conjuncts(
				a.Unfolded(isBase, topological_space.TopologyBaseDef),
				"the members of b are open",
				"a point of an open set lies in a member of b inside the open set")
			open, around := basis[0], basis[1]
			_, pDef := a.LetAs[Fun[Set[A], A]]("p", "λv:set(A). εx:A. x ∈ v")
			c, cDef := a.LetAs[Set[A]]("c", "image(p, b ∖ {∅})")

			picked := a.Have(
				"a non-empty set holds the point p picks from it",
				"∀v:set(A). v ≠ ∅ ⇒ p(v) ∈ v",
				By(pDef, set_basic.MemberNotEmpty))
			fewer := a.Have(
				"the non-empty members of b are countably many, as b is",
				"countable(b ∖ {∅})",
				By(countableBase, cardinal.CountableSubset, set_order.SubsetDiff))
			countableC := a.Have(
				"so c, their image under p, is countable",
				"countable(c)",
				cDef.Rw(),
				By(fewer, cardinal.CountableImage))
			inSpace := a.Have(
				"c lies in the space: p(v) lies in v, an open set",
				"c ⊆ ⋃T",
				cDef.Rw(),
				Simp(Fwd(set_image.ImageSubsetIff)),
				a.ForEach(func(v *Expr[Set[A]]) Action { return BySets(picked.At(v), open) }))
			meets := a.Have(
				"c meets every non-empty open set",
				"∀u:set(A). u ∈ T ∧ u ≠ ∅ ⇒ u ∩ c ≠ ∅",
				Derive(func(a *Argument) {
					u := a.FixAs[Set[A]]("u")
					assumed := a.Conjuncts(
						a.Assume(),
						"u is open",
						"u is non-empty")
					uOpen, uNonEmpty := assumed[0], assumed[1]
					x, xIn := a.ObtainAs[A](
						"u holds a point x",
						"∃x:A. x ∈ u",
						By(uNonEmpty, set_basic.MemberNotEmpty))
					v, vAround := a.ObtainAs[Set[A]](
						"the base gives a member v of b holding x inside u",
						"∃v:set(A). v ∈ b ∧ x ∈ v ∧ v ⊆ u",
						By(around.At(u, x), uOpen, xIn))
					a.Show(
						"v holds x, so p(v) lies in v, inside u, and in c",
						BySets(picked.At(v), cDef, vAround))
				}))

			a.Do(Unfold(SeparableSpaceDef))
			a.Take(c)
			a.Show(
				"c is a countable set of points of the space meeting every non-empty open set, so dense",
				By(countableC, inSpace, topological_space.DenseMeetsOpen.Read(topology).At(c), meets))
		}),
})}

// SecondCountableImpLindelof — a space with a countable base is
// Lindelöf. Given an open cover, keep the members of the base that fit
// inside some member of the cover, and choose one member of the cover
// around each. The members kept are countably many, a part of the base,
// so the chosen members are too, the image of a countable set. They
// cover the space: a point lies in a member of the cover, an open set,
// so in a member of the base inside it, which is then kept, and the
// member chosen around that one holds the point. No axiom of a topology
// is read: T is any family of sets.
var SecondCountableImpLindelof = secondCountableImpLindelofThm{family.Add(registry.ProofEntry{
	Name: "SecondCountableImpLindelof",
	Key:  "prop_381e13ea2ff16197",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)).",
		Hypotheses: []string{
			"second_countable_space(T)",
		},
		Conclusion: "lindelof_space(T)",
	},
		func(a *Argument, T *Expr[Set[Set[A]]], secondCountable Fact) {
			_, base := a.UnpackAs[Set[Set[A]]](a.Unfolded(secondCountable, SecondCountableSpaceDef), "b")
			given := a.Conjuncts(
				base,
				"b is countable",
				"b is a base of the topology")
			countableBase, isBase := given[0], given[1]
			basis := a.Conjuncts(
				a.Unfolded(isBase, topological_space.TopologyBaseDef),
				"the members of b are open",
				"a point of an open set lies in a member of b inside the open set")
			around := basis[1]

			a.Do(Unfold(LindelofSpaceDef))
			a.FixAs[Set[Set[A]]]("c")
			cover := a.Conjuncts(
				a.Assume(),
				"the members of c are open",
				"c covers the space")
			open, covers := cover[0], cover[1]
			_, qDef := a.LetAs[Fun[Set[A], Set[A]]]("q", "λv:set(A). εw:set(A). w ∈ c ∧ v ⊆ w")
			_, fitDef := a.LetAs[Set[Set[A]]]("b'", "{v:set(A) | v ∈ b ∧ (∃w:set(A). w ∈ c ∧ v ⊆ w)}")
			d, dDef := a.LetAs[Set[Set[A]]]("d", "image(q, b')")

			chosen := a.Have(
				"q(v) is a member of c containing v, wherever c has one containing v",
				"∀v:set(A). (∃w:set(A). w ∈ c ∧ v ⊆ w) ⇒ q(v) ∈ c ∧ v ⊆ q(v)",
				By(HilbertDenoted, qDef))
			within := a.Have(
				"the members of b' are members of b",
				"b' ⊆ b",
				BySets(fitDef))
			countableD := a.Have(
				"so d, the image under q of a part of the countable b, is countable",
				"countable(d)",
				dDef.Rw(),
				By(countableBase, within, cardinal.CountableSubset, cardinal.CountableImage))
			inCover := a.Have(
				"d is a part of c: q(v) is a member of c for every v in b'",
				"d ⊆ c",
				dDef.Rw(),
				Simp(Fwd(set_image.ImageSubsetIff)),
				a.ForEach(func(v *Expr[Set[A]]) Action { return BySets(chosen.At(v), fitDef) }))
			coversD := a.Have(
				"d covers the space",
				"⋃T ⊆ ⋃d",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(a *Argument) {
					x := a.FixAs[A]("x")
					xIn := a.Assume()
					w, wIn := a.ObtainAs[Set[A]](
						"x lies in a member w of the cover",
						"∃w:set(A). w ∈ c ∧ x ∈ w",
						BySets(xIn, covers))
					v, vAround := a.ObtainAs[Set[A]](
						"w is open, so the base gives a member v of b holding x inside w",
						"∃v:set(A). v ∈ b ∧ x ∈ v ∧ v ⊆ w",
						By(around.At(w, x), wIn, open, set_basic.SubsetDef))
					a.Show(
						"v fits inside w, so v lies in b', and x lies in q(v), a member of d",
						dDef.Rw(),
						BySets(chosen.At(v), fitDef, wIn, vAround))
				}))

			a.Take(d)
			a.Show(
				"d is a countable part of c covering the space",
				By(inCover, countableD, coversD))
		}),
})}

// SecondCountableSubtopology — the traces of a countable base on a
// subspace form a countable base of that subspace.
var SecondCountableSubtopology = secondCountableSubtopologyThm{family.Add(registry.ProofEntry{
	Name: "SecondCountableSubtopology",
	Key:  "prop_b7c6003159b61339",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀s:set(A).",
		Hypotheses: []string{
			"second_countable_space(T)",
		},
		Conclusion: "second_countable_space(subtopology(T, s))",
		Abbrev: Abbrev{
			{Name: "trace", Text: "λv:set(A). v ∩ s"},
		},
	},
		func(a *Argument, T *Expr[Set[Set[A]]], s *Expr[Set[A]], secondCountable Fact) {
			b, base := a.UnpackAs[Set[Set[A]]](a.Unfolded(secondCountable, SecondCountableSpaceDef), "b")
			parts := a.Conjuncts(
				base,
				"b is countable",
				"b is a base for T")
			countableBase, isBase := parts[0], parts[1]
			trace := a.TermAs[Fun[Set[A], Set[A]]]("«trace»")

			a.Do(Unfold(SecondCountableSpaceDef))
			a.Take(a.TermAs[Set[Set[A]]]("image(«trace», b)"))
			a.Show(
				"the traces form a base of the subspace and are countable as an image of b",
				By(
					countableBase,
					isBase,
					cardinal.CountableImage.At(trace, b),
					topological_space.SubtopologyBase.At(T, b, s)))
		}),
})}

// ---------------------------------------------------------------------------
// Lindelöf spaces
// ---------------------------------------------------------------------------

// CompactImpLindelof — a compact space is Lindelöf. Each open cover
// has a finite subcover, and that same subcover is countable.
var CompactImpLindelof = compactImpLindelofThm{family.Add(registry.ProofEntry{
	Name: "CompactImpLindelof",
	Key:  "prop_ea2411c15e963691",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)).",
		Hypotheses: []string{
			"compact_in(T, ⋃T)",
		},
		Conclusion: "lindelof_space(T)",
	},
		func(a *Argument, T *Expr[Set[Set[A]]], compactSpace Fact) {
			finiteSubcover := a.Conjuncts(
				a.Unfolded(compactSpace, compact.CompactInDef),
				"the compact set lies in the space",
				"every open cover has a finite subcover")[1]

			a.Do(Unfold(LindelofSpaceDef))
			c := a.FixAs[Set[Set[A]]]("c")
			cover := a.Assume()
			d, subcover := a.ObtainAs[Set[Set[A]]](
				"compactness gives a finite subcover d of c",
				"∃d:set(set(A)). d ⊆ c ∧ finite(d) ∧ ⋃T ⊆ ⋃d",
				By(finiteSubcover.At(c), cover))

			a.Take(d)
			a.Show(
				"the same subcover works because its finiteness gives countability",
				By(subcover, cardinal.FiniteCountable.At(d)))
		}),
})}

// RegularLindelofNormal — a regular Lindelöf space is normal.
var RegularLindelofNormal = regularLindelofNormalThm{family.Add(registry.ProofEntry{
	Name: "RegularLindelofNormal",
	Key:  "prop_b6a8ad3cf40af51e",
	Deps: []registry.EntryLike{
		separation.RegularIffClosedNeighbourhoods,
		cardinal.CountableCover,
		topological_space.UnionClosed,
		topological_space.ClosureClosed,
		topological_space.UnionsOpen,
	},
	Build: family.Card(topological_space.IsTopology.Statement(Statement{
		Hypotheses: []string{
			"regular_space(T)",
			"lindelof_space(T)",
		},
		Conclusion: "normal_space(T)",
	}),
		"For disjoint closed s and t, each point of s has an open neighbourhood whose closure "+
			"misses t (RegularIffClosedNeighbourhoods); those with the complement of s cover the "+
			"space, so countably many, u(n), cover s, and likewise v(n) cover t with closures "+
			"missing s. Removing from u(n) the closures of v(0) to v(n), and from v(n) those of "+
			"u(0) to u(n), leaves open sets (finitely many closed sets unite to a closed set) still "+
			"covering s and t; the two unions are disjoint. The sequences come from CountableCover."),
})}

// SecondCountableOpenCover — a countable open cover by second countable
// subspaces supplies a countable base for the whole space.
var SecondCountableOpenCover = secondCountableOpenCoverThm{family.Add(registry.ProofEntry{
	Name: "SecondCountableOpenCover",
	Key:  "prop_f7d2ba0eafc31b24",
	Deps: []registry.EntryLike{
		cardinal.CountableImage,
		cardinal.CountableUnions,
		topological_space.OpenInSubtopology,
	},
	Build: family.Card(topological_space.IsTopology.Statement(Statement{
		Binders: "∀C:set(set(A)).",
		Hypotheses: []string{
			"countable(C)",
			"C ⊆ T",
			"⋃T ⊆ ⋃C",
			"∀U:set(A). U ∈ C ⇒ second_countable_space(subtopology(T, U))",
		},
		Conclusion: "second_countable_space(T)",
	}),
		"Choose a countable base in each U. Since U is open, its base members are "+
			"open in T (topological_space.OpenInSubtopology); their union refines each "+
			"neighbourhood at each point and is countable by cardinal.CountableImage "+
			"and cardinal.CountableUnions. The empty cover applies to the empty space."),
})}

// LindelofCountableCover — a space covered by countably many Lindelöf
// subspaces is Lindelöf. On each subspace, choose countably many traces
// of the given open cover and lift them to members of the original cover.
// The union of the lifted families is a countable subcover. No axiom of
// a topology is read: T is any family of sets.
var LindelofCountableCover = lindelofCountableCoverThm{family.Add(registry.ProofEntry{
	Name: "LindelofCountableCover",
	Key:  "prop_d9b8a931a74c39a0",
	Build: family.Theorem(Statement{
		Binders: "∀T C:set(set(A)).",
		Hypotheses: []string{
			"countable(C)",
			"⋃T ⊆ ⋃C",
			"∀S:set(A). S ∈ C ⇒ S ⊆ ⋃T ∧ lindelof_space(subtopology(T, S))",
		},
		Conclusion: "lindelof_space(T)",
		Abbrev: Abbrev{
			{Name: "trace", Text: "λv:set(A). v ∩ s"},
			{Name: "traces", Text: "image(«trace», c)"},
		},
	},
		func(a *Argument, T, C *Expr[Set[Set[A]]], covering Fact) {
			parts := a.Conjuncts(
				covering,
				"C is countable",
				"C covers the space",
				"each member of C is a Lindelöf subspace")
			countableC, coversSpace, subspaces := parts[0], parts[1], parts[2]

			a.Do(Simp(Fwd(LindelofSpaceDef)))
			c := a.FixAs[Set[Set[A]]]("c")
			cover := a.Assume()
			localSubcovers := a.Have(
				"each subspace has a countable subcover drawn from the original cover",
				"∀s:set(A). s ∈ C ⇒ ∃e:set(set(A)). e ⊆ c ∧ countable(e) ∧ s ⊆ ⋃e",
				Derive(func(b *Argument) {
					s := b.FixAs[Set[A]]("s")
					inC := b.Assume()
					subspace := b.Have(
						"s lies in the space and is Lindelöf in its subspace topology",
						"s ⊆ ⋃T ∧ lindelof_space(subtopology(T, s))",
						By(subspaces.At(s), inC))
					properties := b.Conjuncts(
						subspace,
						"s lies in the space",
						"the subspace is Lindelöf")
					inside, lindelof := properties[0], properties[1]
					space := b.Have(
						"the subspace has underlying set s because s lies in the space",
						"⋃subtopology(T, s) = s",
						By(topological_space.SubtopologySpaceOfSubset.At(T, s), inside))

					trace := b.TermAs[Fun[Set[A], Set[A]]]("«trace»")
					traceFamily := b.TermAs[Set[Set[A]]]("«traces»")
					openTraces := b.Have(
						"the traces of open sets in c are open in the subspace",
						"«traces» ⊆ subtopology(T, s)",
						Simp(Fwd(topological_space.SubtopologyDef)),
						By(cover, set_image.ImageSubset.At(trace, c, T)))
					coversSubspace := b.Have(
						"each point of s in a member of c lies in its trace on s",
						"⋃subtopology(T, s) ⊆ ⋃«traces»",
						BySets(space, inside, cover))
					subcovers := b.Unfolded(lindelof, LindelofSpaceDef)
					q, chosenTraces := b.ObtainAs[Set[Set[A]]](
						"Lindelöfness gives a countable subcover q of the traces",
						"∃q:set(set(A)). q ⊆ «traces» ∧ countable(q) ∧ ⋃subtopology(T, s) ⊆ ⋃q",
						By(subcovers.At(traceFamily), openTraces, coversSubspace))

					hasOriginal := b.Have(
						"every retained trace comes from an open set in c",
						"∀u:set(A). u ∈ q ⇒ ∃v:set(A). v ∈ c ∧ u = v ∩ s",
						BySets(chosenTraces))
					r, representatives := b.ObtainAs[Fun[Set[A], Set[A]]](
						"choose one original open set r(u) for each retained trace u",
						"∃r:(set(A) → set(A)). ∀u:set(A). u ∈ q ⇒ r(u) ∈ c ∧ u = r(u) ∩ s",
						By(hasOriginal))

					b.Take(b.TermAs[Set[Set[A]]]("image(r, q)"))
					b.Do(SplitConjAll(
						Case(
							"the representatives are members of c",
							BySets(representatives)),
						Case(
							"the representatives are countably many as q is countable",
							By(chosenTraces, cardinal.CountableImage.At(r, q))),
						Case(
							"the representatives cover s because each contains its trace",
							BySets(representatives, space, chosenTraces))))
				}))

			f, chosen := a.ObtainAs[Fun[Set[A], Set[Set[A]]]](
				"choose a countable ambient subcover f(s) of each member s of C",
				"∃f:(set(A) → set(set(A))). ∀s:set(A). s ∈ C ⇒ f(s) ⊆ c ∧ countable(f(s)) ∧ s ⊆ ⋃f(s)",
				By(localSubcovers))
			families := a.TermAs[Set[Set[Set[A]]]]("image(f, C)")
			eachCountable := a.Have(
				"each chosen subcover is countable",
				"∀e:set(set(A)). e ∈ image(f, C) ⇒ countable(e)",
				BySets(chosen))

			a.Take(a.TermAs[Set[Set[A]]]("⋃image(f, C)"))
			a.Do(SplitConjAll(
				Case(
					"the union consists of members of c because each subcover does",
					BySets(chosen)),
				Case(
					"the union joins countably many countable subcovers",
					By(
						countableC,
						eachCountable,
						cardinal.CountableImage.At(f, C),
						cardinal.CountableUnions.At(families))),
				Case(
					"the subcovers together cover the space",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(b *Argument) {
						b.FixAs[A]("x")
						inSpace := b.Assume()
						s, member := b.ObtainAs[Set[A]](
							"x lies in some member s of C",
							"∃s:set(A). s ∈ C ∧ x ∈ s",
							BySets(inSpace, coversSpace))
						b.Show(
							"the subcover chosen for s covers x",
							BySets(chosen.At(s), member))
					}))))
		}),
})}

// ---------------------------------------------------------------------------
// Locally compact spaces
// ---------------------------------------------------------------------------

// LocallyCompactExhaustion — a locally compact space with a countable base
// is the union of a sequence of compact sets, each inside the interior of
// the next.
//
// The open sets lying inside compact sets cover the space
// (compact.LocallyCompactCover), and the space, having a countable base, is
// Lindelöf, so countably many of them, d, cover it. With the empty set
// added, d is the range of a sequence w(0), w(1), …, each w(i) inside a
// chosen compact set h(w(i)). Every compact set s lies in the interior of a
// compact set E(s) (compact.LocallyCompactCompactNeighbourhood). Recursion
// builds K(0) = h(w(0)) and K(j + 1) = h(w(j + 1)) ∪ E(K(j)): by induction
// each K(j) is compact, a union of two compact sets, and holds w(j). K(j)
// lies in the interior of E(K(j)), part of K(j + 1); a point of the space
// lies in some w(i), so in K(i).
var LocallyCompactExhaustion = locallyCompactExhaustionThm{family.Add(registry.ProofEntry{
	Name: "LocallyCompactExhaustion",
	Key:  "prop_ef672409fe791dc0",
	Reading: "Local compactness is the weak form, an open neighbourhood inside a compact set, and " +
		"no separation axiom is asked: the compact sets are chosen, never closures. The empty space is " +
		"exhausted by the empty sets, and a compact space by a sequence that is eventually the space.",
	Build: topological_space.IsTopology.Law(Statement{
		Hypotheses: []string{
			"locally_compact_space(T)",
			"second_countable_space(T)",
		},
		Conclusion: "∃K:(num → set(A)). " +
			"    (∀j:num. compact_in(K(j)) ∧ K(j) ⊆ interior(K(j + 1))) ∧ (∀x:A. x ∈ ⋃T ⇒ ∃j:num. x ∈ K(j))",
	},
		func(
			a *Argument,
			topology topological_space.IsTopologyFact[on.T],
			locallyCompact, secondCountable Fact,
		) {
			T := a.TermAs[Set[Set[A]]]("T")
			_, cDef := a.LetAs[Set[Set[A]]]("c", "{u:set(A) | u ∈ T ∧ ∃k:set(A). compact_in(T, k) ∧ u ⊆ k}")

			open := a.Have(
				"the members of c are open",
				"c ⊆ T",
				BySets(cDef))
			covers := a.Have(
				"c covers the space, the space being locally compact",
				"⋃T ⊆ ⋃c",
				cDef.Rw(),
				By(locallyCompact, At(compact.LocallyCompactCover, T)))
			d, subcover := a.ObtainAs[Set[Set[A]]](
				"the space, having a countable base, is Lindelöf, so a countable part d of c covers it",
				"∃d:set(set(A)). d ⊆ c ∧ countable(d) ∧ ⋃T ⊆ ⋃d",
				By(secondCountable, open, covers, SecondCountableImpLindelof.At(T), LindelofSpaceDef.At(T)))
			parts := a.Conjuncts(
				subcover,
				"d is a part of c",
				"d is countable",
				"d covers the space")
			inC, countableD, coversD := parts[0], parts[1], parts[2]

			empty := a.TermAs[Set[A]]("∅")
			padded := a.TermAs[Set[Set[A]]]("d ∪ {∅}")
			countablePadded := a.Have(
				"d with the empty set added is still countable",
				"countable(d ∪ {∅})",
				By(
					countableD,
					cardinal.CountableUnion.At(d, a.TermAs[Set[Set[A]]]("{∅}")),
					cardinal.FiniteCountable.At(a.TermAs[Set[Set[A]]]("{∅}")),
					finite_set.FiniteSing.At(empty)))
			nonEmpty := a.Have(
				"and it is not empty",
				"d ∪ {∅} ≠ ∅",
				BySets())
			w, enumeration := a.ObtainAs[Fun[Nat, Set[A]]](
				"so it is the range of a sequence w",
				"∃w:(num → set(A)). d ∪ {∅} = image(w, 𝕌)",
				By(countablePadded, nonEmpty, cardinal.CountableEnumeration.At(padded)))
			paddedInC := a.Have(
				"d ∪ {∅} is a part of c: the empty set is open and lies in the compact empty set",
				"d ∪ {∅} ⊆ c",
				BySets(cDef, inC, topological_space.EmptyOpen.Read(topology), compact.EmptyCompact.At(T)))
			wInC := a.Have(
				"each w(i) lies in d ∪ {∅}, so in c",
				"∀i:num. w(i) ∈ c",
				a.ForEach(func(i *Expr[Nat]) Action {
					return BySets(enumeration, paddedInC, set_image.FunInRange.At(w, i))
				}))
			_, chosen := a.ObtainAs[Fun[Set[A], Set[A]]](
				"choose for each member u of c a compact h(u) containing it",
				"∃h:(set(A) → set(A)). ∀u:set(A). u ∈ c ⇒ compact_in(T, h(u)) ∧ u ⊆ h(u)",
				BySets(cDef))
			_, enlarged := a.ObtainAs[Fun[Set[A], Set[A]]](
				"choose for each compact s a compact E(s) holding s in its interior",
				"∃E:(set(A) → set(A)). ∀s:set(A). compact_in(T, s) ⇒ compact_in(T, E(s)) ∧ s ⊆ interior(T, E(s))",
				By(locallyCompact, At(compact.LocallyCompactCompactNeighbourhood, T)))

			K, recursion := a.ObtainAs[Fun[Nat, Set[A]]](
				"recursion builds K(0) = h(w(0)) and K(j + 1) = h(w(j + 1)) ∪ E(K(j))",
				"∃K:(num → set(A)). K(0) = h(w(0)) ∧ ∀j:num. K(j + 1) = h(w(j + 1)) ∪ E(K(j))",
				By(
					peano.Recursion.At(
						a.TermAs[Fun2[Set[A], Nat, Set[A]]]("λS:set(A). λn:num. h(w(n + 1)) ∪ E(S)"),
						a.TermAs[Set[A]]("h(w(0))")),
					nat_arith.Add1))
			threads := a.Conjuncts(
				recursion,
				"K(0) is h(w(0))",
				"K(j + 1) is h(w(j + 1)) ∪ E(K(j))")
			invariant := a.Have(
				"each K(j) is compact and holds w(j)",
				"∀j:num. compact_in(T, K(j)) ∧ w(j) ⊆ K(j)",
				Derive(func(b *Argument) {
					b.Induct("j")
					b.Base(
						"K(0) is h(w(0)), compact and holding w(0)",
						threads[0].Rw(),
						By(chosen.At(b.TermAs[Set[A]]("w(0)")), wInC.At(b.TermAs[Nat]("0"))))
					b.Step(
						"K(j + 1) joins the compact h(w(j + 1)), holding w(j + 1), to the compact E(K(j))",
						func(e *Argument, ih Fact) {
							j := e.TermAs[Nat]("j")
							next := e.TermAs[Nat]("j + 1")
							previous := e.TermAs[Set[A]]("K(j)")
							added := e.TermAs[Set[A]]("w(j + 1)")
							// The step's goal speaks of suc(j); Add1 respells it j + 1, the index
							// the recursion's equation is stated at, before that equation rewrites.
							e.Do(Simp(Fwd(nat_arith.Add1)), threads[1].At(j).Rw())
							e.Show(
								"a union of two compact sets is compact",
								BySets(
									ih,
									enlarged.At(previous),
									chosen.At(added),
									wInC.At(next),
									compact.CompactUnion.At(T, e.TermAs[Set[A]]("h(w(j + 1))"), e.TermAs[Set[A]]("E(K(j))"))))
						})
				}))

			a.Take(K)
			a.Do(SplitConjAll(
				Case(
					"K(j) is compact and lies in the interior of E(K(j)), part of K(j + 1)",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						current := b.TermAs[Set[A]]("K(j)")
						b.Show(
							"the interior grows with the set",
							BySets(
								invariant.At(j),
								enlarged.At(current),
								threads[1].At(j),
								topological_space.InteriorMono.At(T, b.TermAs[Set[A]]("E(K(j))"), b.TermAs[Set[A]]("K(j + 1)"))))
					})),
				Case(
					"a point of the space lies in some w(i), so in K(i)",
					Derive(func(b *Argument) {
						b.FixAs[A]("x")
						xIn := b.Assume()
						i, inW := b.ObtainAs[Nat](
							"d covers the space and its members are values of w, so x lies in some w(i)",
							"∃i:num. x ∈ w(i)",
							BySets(enumeration, xIn, coversD))
						b.Take(i)
						b.Show(
							"w(i) lies in K(i)",
							BySets(invariant.At(i), inW))
					}))))
		}),
})}
