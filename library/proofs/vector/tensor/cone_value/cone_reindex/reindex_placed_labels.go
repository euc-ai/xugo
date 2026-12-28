// reindex_placed_labels.go — the labels of a placed lettered tensor: the pack of their components
// on the indices placed at their site, and the sites in the plane.
//
// A pack label_pack(t) holds the label t(j) of the index j at the places num_pair(j, k), so
// λk. w(num_pair(j, k)) is the component of a packed label w at the index j: the label on the leg j
// for j below the legs, and the label of a letter at the rear index j past them.

package cone_reindex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/registry"
)

// PlacedLabelPacked — a label w at a site s of the placed lettered tensor of a context X is the pack
// of its own components on the indices placed at s below the legs and the taps, and of λk. 0
// elsewhere. It is the pack of a choice Y of labels of the lettered tensor on the indices placed at
// s (index_placement.SiteGroupLabel); past the legs and the taps the lettered tensor has the one
// label λk. 0 (cone_value.ConeLetteredLabels), so Y is λk. 0 off those indices, and a pack reads back its
// components (index_placement.LabelPackEval).
var PlacedLabelPacked = placedLabelPackedThm{family.Add(registry.ProofEntry{
	Name: "PlacedLabelPacked",
	Key:  "prop_7fe2b65f72e26ca7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:cone_context(A). " +
			"∀γ:(num → prod(num, num → real)). " +
			"∀M:num. " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀w:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, X)",
			"w ∈ «placed».labels(s)",
		},
		Conclusion: "w = " +
			"label_pack(λj:num. " +
			"        COND(cone_rear_placement(X, γ, M, X.site, r, j) = s ∧ j < X.legs + M, " +
			"            λk:num. w(num_pair(j, k)), " +
			"            λk:num. 0))",
		Abbrev: Abbrev{
			{Name: "placed", Text: "site_group(field_ring(K), " +
				"    cone_lettered(K, X, γ, M), " +
				"    cone_rear_placement(X, γ, M, X.site, r))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[ConeContext[A]],
		γ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		M *Expr[Nat],
		r *Expr[Real],
		s *Expr[Fun[Nat, Real]],
		w *Expr[Fun[Nat, Nat]],
		context, label Fact,
	) {
		_, chosen := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"w is the pack of a choice Y of the lettered tensor's labels on the indices placed at s",
			"∃Y:(num → num → num). "+
				"    Y ∈ "+
				"    indexed_functions({i:num | cone_rear_placement(X, γ, M, X.site, r, i) = s}, "+
				"        λi:num. λk:num. 0, "+
				"        cone_lettered(K, X, γ, M).labels) ∧ "+
				"    w = label_pack(Y)",
			By(label, index_placement.SiteGroupLabel),
			Named("Y"))
		choice := a.Conjuncts(
			chosen,
			"Y chooses labels on the indices placed at s",
			"and w is its pack")
		_, assigned := a.ObtainAs[Fun[Nat, Nat]](
			"an assignment x₀, the context having one",
			"∃x:(num → num). x ∈ cone_assignments(X)",
			BySets(context, cone_context.ConeAssignmentsFinite.At(K, ν, X)),
			Named("x₀"))
		labels := a.Have(
			"the lettered tensor has the body's labels at a leg and the letters at a tap",
			"cone_lettered(K, X, γ, M).labels = "+
				"(λj:num. "+
				"    COND(j < X.legs, "+
				"        X.body(x₀).labels(j), "+
				"        COND(j - X.legs < M, "+
				"            {number_label(a) | a | a ∈ X.alphabet(fst(γ(j - X.legs)))}, "+
				"            {λk:num. 0})))",
			By(context, assigned, cone_value.ConeLetteredLabels))
		pastTaps := a.Have(
			"past the legs and the taps Y is λk. 0",
			"∀j:num. ¬(j < X.legs + M) ⇒ Y(j) = (λk:num. 0)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				past := b.Have(
					"j is past the legs, and its offset past the taps",
					"¬(j < X.legs) ∧ ¬(j - X.legs < M)",
					ByArith(b.Assume()))
				beyond := b.Conjuncts(
					past,
					"past the legs",
					"past the taps")
				b.Cases(b.Term("cone_rear_placement(X, γ, M, X.site, r, j) = s"))
				b.When(
					"an index placed at s has a label of the lettered tensor there, which past the taps is λk. 0",
					func(c *Argument, placed Fact) {
						inLabels := c.Have(
							"Y(j) is a label of the lettered tensor at j",
							"Y(j) ∈ cone_lettered(K, X, γ, M).labels(j)",
							By(choice[0], placed, indexed_functions.IndexedFunctionsCoordinate))
						c.Show(
							"the one label λk. 0",
							BySets(c.Simplified(inLabels, Fwd(labels), Fwd(beyond[0]), Fwd(beyond[1]))))
					})
				b.Otherwise(
					"an index placed elsewhere has the label λk. 0",
					func(c *Argument, elsewhere Fact) {
						c.Show(
							"Y is λk. 0 off the indices placed at s",
							ByIndex(choice[0], elsewhere))
					})
			}))
		restricted := a.Have(
			"so Y keeps its labels at the indices placed at s "+
				"below the legs and the taps, and is λk. 0 elsewhere",
			"∀j:num. "+
				"    COND(cone_rear_placement(X, γ, M, X.site, r, j) = s ∧ j < X.legs + M, Y(j), λk:num. 0) = Y(j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.Term("cone_rear_placement(X, γ, M, X.site, r, j) = s ∧ j < X.legs + M"))
				b.When(
					"an index placed at s below them keeps its label",
					func(c *Argument, active Fact) {
						c.Show(
							"Y(j) itself",
							By(active))
					})
				b.Otherwise(
					"any other index has the label λk. 0",
					func(c *Argument, inactive Fact) {
						c.Show(
							"λk. 0 is Y(j)",
							Simp(Fwd(inactive)),
							ByIndex(inactive, pastTaps.At(j), choice[0]))
					})
			}))
		a.Show(
			"so w, the pack of Y, is the pack of its own components there",
			Simp(Fwd(choice[1]), Fwd(index_placement.LabelPackEval)),
			By(restricted))
	}),
})}

// PlacedSitesInPlane — the rear placement of a context puts each leg at its site and each rear index
// at r times the point of its pair, so with the points of the pairs in the plane every index below
// the legs and the taps is placed in the plane (cone_context.ConeLegsInPlane, euclidean.PlaneScale).
var PlacedSitesInPlane = placedSitesInPlaneThm{family.Add(registry.ProofEntry{
	Name: "PlacedSitesInPlane",
	Key:  "prop_b5b8439edbe1c74",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:cone_context(A). " +
			"∀γ:(num → prod(num, num → real)). " +
			"∀M:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"cone_context_on(K, ν, X)",
			"∀l:num. l < M ⇒ snd(γ(l)) ∈ vec_plane",
		},
		Conclusion: "image(cone_rear_placement(X, γ, M, X.site, r), {j:num | j < X.legs + M}) ⊆ vec_plane",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[ConeContext[A]],
		γ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		M *Expr[Nat],
		r *Expr[Real],
		context, points Fact,
	) {
		sites := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("X.site")
		a.Show(
			"every index below the legs and the taps is placed in the plane",
			Simp(Fwd(set_image.ImageSubsetIff)),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inRange := b.Assume()
				b.Cases(b.Term("j < X.legs"))
				b.When(
					"a leg is placed at its site, in the plane",
					func(c *Argument, leg Fact) {
						c.Show(
							"its site",
							By(
								leg,
								cone_context.ConeLegsInPlane.Read(context),
								cone_value.ConeRearPlacementEval.At(X, γ, M, sites, r, j)))
					})
				b.Otherwise(
					"a rear index is placed at r times the point of its pair",
					func(c *Argument, rear Fact) {
						offset := c.Have(
							"it is past the legs, its offset below the taps",
							"X.legs + (j - X.legs) = j ∧ j - X.legs < M",
							ByArith(rear, inRange))
						tap := c.TermAs[Nat]("j - X.legs")
						at := c.Have(
							"so it stands at r times the point of the pair its offset numbers",
							"cone_rear_placement(X, γ, M, X.site, r, j) = (λk:num. r * snd(γ(j - X.legs), k))",
							By(offset, cone_value.ConeRearPlacementEval.At(X, γ, M, sites, r, tap)))
						c.Show(
							"a point of the plane scaled by r",
							By(
								at,
								offset,
								points.At(tap),
								euclidean.PlaneScale.At(r, c.TermAs[Fun[Nat, Real]]("snd(γ(j - X.legs))"))))
					})
			}))
	}),
})}
