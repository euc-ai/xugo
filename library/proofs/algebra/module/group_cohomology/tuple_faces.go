// tuple_faces.go — the tuples of a group and their faces: the head and
// the tail of a tuple, an entry prepended to a tuple, a face of a tuple,
// and how faces compose and meet the head and the tail.

package group_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupTupleHeadTail — the first entry of an (n + 1)-tuple lies in G, and
// the remaining entries form an n-tuple.
var GroupTupleHeadTail = groupTupleHeadTailThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleHeadTail",
	Key:  "prop_c6001fd8d41b7cdd",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(C). ∀n:num. ∀t:(num → C).",
		Hypotheses: []string{
			"t ∈ group_tuples(G, n + 1)",
		},
		Conclusion: "t(0) ∈ G.carrier ∧ tuple_drop(1, t) ∈ group_tuples(G, n)",
	},
		func(a *Argument, G *Expr[GroupOps[C]], n *Expr[Nat], t *Arrow[Nat, C], tuple Fact) {
			entries := a.Unfolded(tuple, GroupTuplesDef)
			a.Show(
				"read the head and shift the coordinates by one",
				Simp(Fwd(GroupTuplesDef), Fwd(carrier.TupleDropDef)),
				Derive(func(b *Argument) {
					head := b.Have(
						"the first position precedes the padding",
						"0 < n + 1",
						ByArith(),
					)
					tailEntries := b.Have(
						"each entry of the tail before padding is an original entry",
						"∀k:num. k < n ⇒ k + 1 < n + 1",
						ByArith(),
					)
					tailPadding := b.Have(
						"the padding in the tail comes from the original padding",
						"∀k:num. n ≤ k ⇒ n + 1 ≤ k + 1",
						ByArith(),
					)
					b.Show(
						"together the first entry and both conditions for the tail follow",
						BySets(tailEntries, tailPadding, head, entries),
					)
				}),
			)
		}),
})}

// GroupTuplePrepend — a member of G prepended to an n-tuple of G is an
// (n + 1)-tuple.
var GroupTuplePrepend = groupTuplePrependThm{family.Add(registry.ProofEntry{
	Name: "GroupTuplePrepend",
	Key:  "prop_b51cdd4163c53642",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(C). ∀n:num. ∀g:C. ∀t:(num → C).",
		Hypotheses: []string{
			"g ∈ G.carrier",
			"t ∈ group_tuples(G, n)",
		},
		Conclusion: "family_cons(g, t) ∈ group_tuples(G, n + 1)",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[C]],
			n *Expr[Nat],
			g *Expr[C],
			t *Arrow[Nat, C],
			member, tuple Fact,
		) {
			entries := a.Unfolded(tuple, GroupTuplesDef)
			shifted := a.Have(
				"an entry after the first is an entry of t, one place down",
				"∀j:num. j ≠ 0 ∧ j < n + 1 ⇒ j - 1 < n",
				ByArith())
			padded := a.Have(
				"and past n + 1 it is padding of t",
				"∀j:num. n + 1 ≤ j ⇒ j ≠ 0 ∧ n ≤ j - 1",
				ByArith())
			a.Show(
				"g first, then the entries of t, then the identity",
				Simp(Fwd(GroupTuplesDef), Fwd(carrier.PrependEntries)),
				BySets(shifted, padded, member, entries))
		}),
})}

// GroupTupleFaceIn — each face of an (n + 1)-tuple, multiplying two
// neighbours or dropping the last entry, is an n-tuple.
var GroupTupleFaceIn = groupTupleFaceInThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleFaceIn",
	Key:  "prop_1d4a54463cfa9576",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(C). ∀n i:num. ∀t:(num → C).",
		Hypotheses: []string{
			"group_on(G)",
			"t ∈ group_tuples(G, n + 1)",
			"i ≤ n",
		},
		Conclusion: "group_tuple_face(G, n, i, t) ∈ group_tuples(G, n)",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[C]],
			n, i *Expr[Nat],
			t *Arrow[Nat, C],
			grp group.GroupFact[on.G],
			tuple, inRange Fact,
		) {
			entries := a.Unfolded(tuple, GroupTuplesDef)
			a.Show(
				"evaluate the shortened tuple at every coordinate",
				Simp(Fwd(GroupTuplesDef), Fwd(GroupTupleFaceDef)),
				Derive(func(b *Argument) {
					before := b.Have(
						"both possible coordinates before padding occur in the original tuple",
						"∀k:num. k < n ⇒ k < n + 1 ∧ k + 1 < n + 1",
						ByArith(),
					)
					after := b.Have(
						"the remaining positions use the original padding or the identity",
						"∀k:num. n ≤ k ⇒ n + 1 ≤ k + 1 ∧ ¬(k < i) ∧ (i < n ⇒ k ≠ i)",
						ByArith(inRange),
					)
					product := b.Have(
						"the product replacing adjacent entries belongs to G",
						"(i < n) ⇒ (group_mul(G, t(i), t(i + 1)) ∈ group_carrier(G))",
						BySets(entries, before, At(group.MulIn.Read(grp), b.TermAs[C]("t(i)"), b.TermAs[C]("t(i + 1)"))),
					)
					b.Show(
						"all entries before padding belong to the group and later entries are identities",
						BySets(group.OneIn.Read(grp), entries, before, after, product),
					)
				}),
			)
		}),
})}

// multiplicationFacesCommute — two faces of a tuple of n + 2 entries,
// taken at i < j, commute as faces do: face i after face j is face j − 1
// after face i. Compared coordinate by coordinate, the two composites keep
// t(k) before i, multiply at the faces and shift by two past both, and
// where the faces are adjacent both multiply t(i), t(i + 1), t(i + 2).
var multiplicationFacesCommute = multiplicationFacesCommuteThm{family.Add(registry.ProofEntry{
	Name: "multiplicationFacesCommute",
	Key:  "prop_e5c8a3c929f9e712",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(C). ∀n i j:num. ∀t:(num → C).",
		Hypotheses: []string{
			"group_on(G)",
			"t ∈ group_tuples(G, n + 2)",
			"i < j",
			"j ≤ n + 1",
		},
		Conclusion: "group_tuple_face(G, n, i, group_tuple_face(G, n + 1, j, t)) = " +
			"group_tuple_face(G, n, j - 1, group_tuple_face(G, n + 1, i, t))",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[C]],
			n, i, j *Expr[Nat],
			t *Arrow[Nat, C],
			grp group.GroupFact[on.G],
			tuple, below, inRange Fact,
		) {
			entries := a.Have(
				"the entries before the padding lie in G",
				"∀k:num. k < n + 2 ⇒ t(k) ∈ G.carrier",
				BySets(a.Unfolded(tuple, GroupTuplesDef)))
			associative := a.Have(
				"three adjacent entries before the padding associate",
				"i < n ⇒ t(i) * (t(i + 1) * t(i + 2)) = t(i) * t(i + 1) * t(i + 2)",
				Derive(func(b *Argument) {
					interior := b.Assume()
					bounds := b.Have(
						"all three precede the padding",
						"i < n + 2 ∧ i + 1 < n + 2 ∧ i + 2 < n + 2",
						ByArith(interior))
					b.Show(
						"G is associative",
						By(
							bounds,
							entries.At(i),
							entries.At(b.TermAs[Nat]("i + 1")),
							entries.At(b.TermAs[Nat]("i + 2")),
							At(group.AssocOn.Read(grp), b.TermAs[C]("t(i)"), b.TermAs[C]("t(i + 1)"), b.TermAs[C]("t(i + 2)"))))
				}))
			a.Do(Funext())
			a.FixAs[Nat]("k")
			a.Do(Simp(Fwd(GroupTupleFaceDef)))
			afterI := a.Unless(
				a.TermAs[Bool]("k < i"),
				"before both faces each composite keeps t(k)",
				Given(func(b *Argument, before Fact) {
					b.Show(
						"no face has been reached",
						ByArith(before, below, inRange))
				}))
			pastI := a.Unless(
				a.TermAs[Bool]("k = i"),
				"at the first face both composites multiply there",
				Given(func(b *Argument, atI Fact) {
					adjacent := b.Unless(
						b.TermAs[Bool]("i + 1 < j"),
						"faces apart: both multiply t(i) by t(i + 1)",
						Given(func(c *Argument, apart Fact) {
							c.Show(
								"the later face is not yet reached",
								ByArith(afterI, atI, apart, below, inRange))
						}))
					b.Cases(b.TermAs[Bool]("i < n"))
					b.When(
						"adjacent faces: both multiply t(i), t(i + 1) and t(i + 2)",
						func(c *Argument, interior Fact) {
							c.Show(
								"the two groupings agree",
								ByArith(afterI, atI, adjacent, interior, below, inRange, associative))
						})
					b.Otherwise(
						"adjacent faces at the end: both reach the padding",
						func(c *Argument, end Fact) {
							c.Show(
								"both give the identity",
								ByArith(afterI, atI, adjacent, end, below, inRange))
						})
				}))
			beforeJ := a.Unless(
				a.TermAs[Bool]("k < j - 1"),
				"between the faces both composites keep t(k + 1)",
				Given(func(b *Argument, between Fact) {
					b.Show(
						"one face has been passed",
						ByArith(afterI, pastI, between, below, inRange))
				}))
			pastJ := a.Unless(
				a.TermAs[Bool]("k = j - 1"),
				"at the second face both composites multiply t(j) by t(j + 1)",
				Given(func(b *Argument, atJ Fact) {
					b.Show(
						"the second face multiplies",
						ByArith(afterI, pastI, beforeJ, atJ, below, inRange))
				}))
			a.Cases(a.TermAs[Bool]("j < n + 1"))
			a.When(
				"past two multiplying faces both composites keep t(k + 2)",
				func(b *Argument, multiplying Fact) {
					b.Show(
						"both faces have been passed",
						ByArith(afterI, pastI, beforeJ, pastJ, multiplying, below, inRange))
				})
			a.Otherwise(
				"with the terminal face both composites end in the identity",
				func(b *Argument, terminal Fact) {
					b.Show(
						"both reach the padding",
						ByArith(afterI, pastI, beforeJ, pastJ, terminal, below, inRange))
				})
		}),
})}

// laterFaceHeadTail — a face of a tuple at i + 1 keeps its first entry,
// and its tail is the face of the tail at i.
var laterFaceHeadTail = laterFaceHeadTailThm{family.Add(registry.ProofEntry{
	Name: "laterFaceHeadTail",
	Key:  "prop_c5f411910f865a67",
	Build: family.Theorem(
		"∀G:group_ops(C). ∀n i:num. ∀t:(num → C). "+
			"    group_tuple_face(G, n + 1, i + 1, t, 0) = t(0) ∧ "+
			"    tuple_drop(1, group_tuple_face(G, n + 1, i + 1, t)) = "+
			"    group_tuple_face(G, n, i, tuple_drop(1, t))",
		func(a *Argument, G *Expr[GroupOps[C]], n, i *Expr[Nat], t *Arrow[Nat, C]) {
			a.Do(
				SplitConj(
					Case(
						"a later face keeps the first entry",
						Simp(Fwd(GroupTupleFaceDef)),
						ByArith()),
					Case(
						"and takes the preceding face of the tail",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("k")
							b.Show(
								"coordinate by coordinate",
								Simp(Fwd(carrier.TupleDropDef), Fwd(GroupTupleFaceDef)),
								ByArith())
						})),
				))
		}),
})}

// initialFaceHeadTail — the face of a tuple at 0 begins with the product
// of its first two entries, and its tail skips both.
var initialFaceHeadTail = initialFaceHeadTailThm{family.Add(registry.ProofEntry{
	Name: "initialFaceHeadTail",
	Key:  "prop_a3da341569e39548",
	Build: family.Theorem(
		"∀G:group_ops(C). ∀n:num. ∀t:(num → C). "+
			"    group_tuple_face(G, n + 1, 0, t, 0) = t(0) * t(1) ∧ "+
			"    tuple_drop(1, group_tuple_face(G, n + 1, 0, t)) = tuple_drop(2, t)",
		func(a *Argument, G *Expr[GroupOps[C]], n *Expr[Nat], t *Arrow[Nat, C]) {
			a.Do(
				SplitConj(
					Case(
						"the first face multiplies the first two entries",
						Simp(Fwd(GroupTupleFaceDef)),
						ByArith()),
					Case(
						"and its tail skips both",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("k")
							b.Show(
								"coordinate by coordinate",
								Simp(Fwd(carrier.TupleDropDef), Fwd(GroupTupleFaceDef)),
								ByArith())
						})),
				))
		}),
})}
