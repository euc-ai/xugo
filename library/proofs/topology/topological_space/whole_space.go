// whole_space.go — intersections of closed sets in a space whose points
// are the whole type, where the intersection of no sets is the space
// itself, so every intersection of closed sets is closed.

package topological_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// IntersClosedWhole — in a topology on the whole type, any intersection of
// closed sets is closed, the empty one being the space.
var IntersClosedWhole = intersClosedWholeThm{family.Add(registry.ProofEntry{
	Name: "IntersClosedWhole",
	Key:  "prop_f7b993643904cbd2",
	Build: family.Theorem(Statement{
		Binders: "∀T F:set(set(A)).",
		Hypotheses: []string{
			"is_topology(T)",
			"⋃T = 𝕌",
			"∀c:set(A). c ∈ F ⇒ closed_in(T, c)",
		},
		Conclusion: "closed_in(T, ⋂F)",
	}, func(a *Argument, T, F *Expr[Set[Set[A]]], topology, whole, closedMembers Fact) {
		a.Cases(a.TermAs[Bool]("F = ∅⟨A:set(A)⟩"))
		a.When(
			"the empty intersection is the whole space",
			func(b *Argument, empty Fact) {
				space := b.Have(
					"⋂∅ is the space",
					"⋂F = ⋃T",
					BySets(whole, empty))
				b.Show(
					"and the space is closed",
					By(Normalized, space, topology, SpaceClosed.At(T)))
			})
		a.Otherwise(
			"a nonempty intersection of closed sets is closed",
			func(b *Argument, nonempty Fact) {
				b.Show(
					"closed sets are closed under nonempty intersections",
					By(nonempty, closedMembers, At(IntersClosed.Read(topology), F)))
			})
	}),
})}

// IndexedIntersClosedWhole — in a topology on the whole type, the points
// lying in F(j) for every j ∈ J form a closed set when each F(j) is closed:
// they are the intersection of the closed sets F(j).
var IndexedIntersClosedWhole = indexedIntersClosedWholeThm{family.Add(registry.ProofEntry{
	Name: "IndexedIntersClosedWhole",
	Key:  "prop_bef3c278980b271e",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀J:set(B). ∀F:(B → set(A)).",
		Hypotheses: []string{
			"is_topology(T)",
			"⋃T = 𝕌",
			"∀j:B. j ∈ J ⇒ closed_in(T, F(j))",
		},
		Conclusion: "closed_in(T, {x:A | ∀j:B. j ∈ J ⇒ x ∈ F(j)})",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		J *Expr[Set[B]],
		F *Arrow[B, Set[A]],
		topology, whole, closedMembers Fact,
	) {
		closedImage := a.Have(
			"each set of the family is closed",
			"∀E:set(A). E ∈ image(F, J) ⇒ closed_in(T, E)",
			By(
				closedMembers,
				set_image.ForallInImage.At(F, J, a.TermAs[Fun[Set[A], Bool]]("λE:set(A). closed_in(T, E)"))))
		asIntersection := a.Have(
			"the set is the intersection of the family",
			"⋂image(F, J) = {x:A | ∀j:B. j ∈ J ⇒ x ∈ F(j)}",
			By(set_image.IntersImage.At(F, J)))
		a.Show(
			"an intersection of closed sets of a space on the whole type is closed",
			By(
				closedImage,
				asIntersection,
				topology,
				whole,
				IntersClosedWhole.At(T, a.TermAs[Set[Set[A]]]("image(F, J)"))))
	}),
})}
