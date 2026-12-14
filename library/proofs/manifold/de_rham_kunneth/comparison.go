// Strong induction on the size of a finite smooth good cover propagates the Künneth comparison.

package de_rham_kunneth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/good_cover"
	"github.com/euc-ai/xugo/library/registry"
)

var GoodCoverKunneth = goodCoverKunnethThm{family.Add(registry.ProofEntry{
	Name: "GoodCoverKunneth",
	Key:  "prop_eaba2b121210e4fb",
	Reading: "Empty members and an empty cover are allowed. Cardinality can decrease " +
		"when different members have the same intersection with a removed member, so the " +
		"induction is strong induction on card(𝒮), simultaneous in every cohomological degree.",
	Deps: []registry.EntryLike{
		good_cover.SmoothGoodCoverDef,
		ConvexOpenKunneth,
		EuclideanUnionKunneth,
		de_rham.EmptyCohomology,
		KunnethMapHom,
		KunnethCoefficientModule,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:smooth_manifold_on(B). " +
			"∀U:set(A). " +
			"∀𝒮:set(set(A)). " +
			"∀k:num. " +
			"∀E:set(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real))).",
		Hypotheses: []string{
			"smooth_good_cover(M, U, 𝒮)",
			"finite(𝒮)",
			"de_rham_homogeneous_basis(N, E)",
		},
		Conclusion: "«open comparison»(U, k)",
	},
		"Induct strongly on card(𝒮), simultaneously in every degree k. When 𝒮 = ∅, U = ∅ and "+
			"EmptyCohomology makes both source and target zero modules. Otherwise remove one member V "+
			"∈ 𝒮, leaving 𝒮' = 𝒮 ∖ {V} of smaller cardinality with union W = ⋃𝒮'. Both 𝒮' and {V ∩ O | "+
			"O ∈ 𝒮'} are finite smooth good covers (of W and V ∩ W) of cardinality at most card(𝒮'), "+
			"since every nonempty finite intersection of sets V ∩ O is a nonempty finite intersection "+
			"of members of 𝒮. For V itself, either V = ∅ (EmptyCohomology) or SmoothGoodCoverDef at "+
			"{V} supplies a compatible chart where V is smoothly contractible, giving the comparison "+
			"on V by ConvexOpenKunneth. EuclideanUnionKunneth combines V, W and V ∩ W into U = V ∪ W."),
})}
