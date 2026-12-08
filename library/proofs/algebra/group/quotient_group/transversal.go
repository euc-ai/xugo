// transversal.go — a left transversal of a subset of a group: a choice of
// one representative in each of its left cosets, and the coordinates it
// gives a point of the group, its coset's representative and the point of
// the subgroup that carries the one to the other.

package quotient_group

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// LeftTransversalDef — `left_transversal(G, h, r)`: r picks in each left
// coset of h by the carrier a point of the carrier whose coset it is.
var LeftTransversalDef = leftTransversalDefThm{family.Define(registry.DefEntry{
	Name:  "LeftTransversalDef",
	Key:   "prop_ef31cc7be2507cb4",
	Const: "left_transversal",
	Type:  "group_ops(A) → set(A) → (set(A) → A) → bool",
	Equations: []string{
		"∀G:group_ops(A). ∀h:set(A). ∀r:(set(A) → A). " +
			"    left_transversal(G, h, r) ⇔ " +
			"    (∀D:set(A). " +
			"        D ∈ left_cosets(G.mul, G.carrier, h) ⇒ r(D) ∈ G.carrier ∧ D = left_coset(G.mul, r(D), h))",
	},
	Deps: []registry.EntryLike{LeftCosetsDef},
	Reading: "The transversal is the choice function itself, from " +
		"the cosets to their representatives; the set of representatives " +
		"is its image on the cosets. Off the cosets r is not constrained.",
})}

// LeftTransversalExists — a subset of the carrier has a left transversal:
// each of its left cosets is the coset of a point of the carrier, and one
// such point is chosen in every coset.
var LeftTransversalExists = leftTransversalExistsThm{family.Add(registry.ProofEntry{
	Name: "LeftTransversalExists",
	Key:  "prop_fea82300485852e",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀h:set(A).",
		Hypotheses: []string{
			"h ⊆ G.carrier",
		},
		Conclusion: "∃r:(set(A) → A). left_transversal(G, h, r)",
	},
		func(a *Argument, grp group.GroupFact[on.G], h *Expr[Set[A]], hInC Fact) {
			represented := a.Have(
				"each coset is the coset of a point of the carrier",
				"∀D:set(A). D ∈ left_cosets(G.carrier, h) ⇒ ∃x:A. x ∈ G.carrier ∧ D = left_coset(x, h)",
				By(hInC, At(InLeftCosets.Read(grp), h)))
			a.Show(
				"choose such a point in every coset",
				Unfold(LeftTransversalDef),
				By(
					represented,
					functions.ChooseOn.At(
						a.TermAs[Fun2[Set[A], A, Bool]]("λD:set(A). λx:A. x ∈ G.carrier ∧ D = left_coset(x, h)"),
						a.TermAs[Set[Set[A]]]("left_cosets(G.carrier, h)"))))
		}),
})}

// LeftTransversalCoordinates — for a left transversal r of a subgroup h,
// a point x of the carrier is the representative of its coset times a
// point of h: r(xh) lies in the carrier, r(xh)⁻¹·x lies in h, and their
// product is x.
var LeftTransversalCoordinates = leftTransversalCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "LeftTransversalCoordinates",
	Key:  "prop_e8157bcc7c68cb3c",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀h:set(A). ∀r:(set(A) → A). ∀x:A.",
		Hypotheses: []string{
			"subgroup(G, h)",
			"left_transversal(G, h, r)",
			"x ∈ G.carrier",
		},
		Conclusion: "r(left_coset(x, h)) ∈ G.carrier ∧ " +
			"G.inv(r(left_coset(x, h))) * x ∈ h ∧ " +
			"r(left_coset(x, h)) * (G.inv(r(left_coset(x, h))) * x) = x",
	},
		func(
			a *Argument,
			grp group.GroupFact[on.G],
			h *Expr[Set[A]],
			r *Arrow[Set[A], A],
			subgroup, transversal Fact,
			x *Expr[A],
			xIn Fact,
		) {
			subset := a.Have(
				"h lies in the carrier",
				"h ⊆ G.carrier",
				By(subgroup, group.SubgroupSubset))
			coset := a.Have(
				"the coset of x is one of the cosets",
				"left_coset(x, h) ∈ left_cosets(G.carrier, h)",
				By(subset, xIn, At(LeftCosetInLeftCosets.Read(grp), h, x)))
			represents := a.Have(
				"r(xh) is a point of the carrier whose coset is xh",
				"r(left_coset(x, h)) ∈ G.carrier ∧ left_coset(x, h) = left_coset(r(left_coset(x, h)), h)",
				By(coset, a.Unfolded(transversal, LeftTransversalDef).At(a.TermAs[Set[A]]("left_coset(x, h)"))))
			representative := a.TermAs[A]("r(left_coset(x, h))")
			a.Show(
				"x and r(xh) have one coset, so r(xh)⁻¹·x lies in h",
				By(
					subgroup,
					xIn,
					represents,
					At(group.LeftCosetEqOn.Read(grp), representative, x, h),
					At(group.MulInvCancelLeftOn.Read(grp), representative, x)))
		}),
})}
