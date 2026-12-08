// permutation_images.go — images of sets under a permutation: a point lies in
// the image of a set exactly when its preimage lies in the set, the image
// under the permutation and then under its inverse is the set, two sets with
// the same image are equal, and the inverse of the inverse is the
// permutation.

package symmetric_group

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PermutationImageMember — A point lies in the image of a set under a permutation exactly when the inverse permutation carries it into the set: the point is the image of its own preimage.
var PermutationImageMember = permutationImageMemberThm{family.Add(registry.ProofEntry{
	Name: "PermutationImageMember",
	Key:  "prop_e254eed005033b19",
	Build: family.Theorem(
		"∀p:permutation(A). ∀S:set(A). ∀y:A. "+
			"    y ∈ image(permutation_map(p), S) ⇔ permutation_map(permutation_inverse(p), y) ∈ S",
		func(a *Argument) {
			a.Show(
				"a point is the image of its preimage, and the preimage of an image is the point it came from",
				By(MapInverse, MapInverseRight, set_basic.InImage))
		}),
})}

// PermutationImageInverse — The image of a set under a permutation and then under its inverse, in either order, is the set.
var PermutationImageInverse = permutationImageInverseThm{family.Add(registry.ProofEntry{
	Name: "PermutationImageInverse",
	Key:  "prop_a17359cf2247ecd4",
	Build: family.Theorem(Statement{
		Binders: "∀p:permutation(A). ∀X:set(A).",
		Conclusion: "image(«τ», image(permutation_map(p), X)) = X ∧ " +
			"image(permutation_map(p), image(«τ», X)) = X",
		Abbrev: Abbrev{
			{Name: "τ", Text: "permutation_map(permutation_inverse(p))"},
		},
	},
		func(a *Argument) {
			a.Show(
				"each of the two maps undoes the other at every point",
				BySets(MapInverse, MapInverseRight))
		}),
})}

// PermutationImageEq — Two sets have the same image under a permutation exactly when they are equal: the inverse permutation carries the images back.
var PermutationImageEq = permutationImageEqThm{family.Add(registry.ProofEntry{
	Name: "PermutationImageEq",
	Key:  "prop_74b3785ae4f646ed",
	Build: family.Theorem(Statement{
		Binders:    "∀p:permutation(A). ∀X Y:set(A).",
		Conclusion: "image(permutation_map(p), X) = image(permutation_map(p), Y) ⇔ X = Y",
	},
		func(a *Argument, p *Expr[Permutation[A]], X, Y *Expr[Set[A]]) {
			a.Iff()
			a.Forward(
				"equal images: a point of one set has its image in "+
					"the image of the other, and the inverse undoes it",
				func(b *Argument, same Fact) {
					b.Show(
						"the two sets have the same points",
						BySets(same, MapInverse))
				})
			a.Backward(
				"equal sets have equal images",
				func(b *Argument, same Fact) {
					b.Show(
						"the images have the same points",
						BySets(same))
				})
		}),
})}

// PermutationInverseInverse — The inverse of the inverse of a permutation is the permutation: the two have the same value at every point.
var PermutationInverseInverse = permutationInverseInverseThm{family.Add(registry.ProofEntry{
	Name: "PermutationInverseInverse",
	Key:  "prop_640ddb64b6382a7e",
	Build: family.Theorem(
		"∀p:permutation(A). permutation_inverse(permutation_inverse(p)) = p",
		func(a *Argument) {
			a.Show(
				"both undo the inverse of p, and permutations with the same values are equal",
				By(MapInverse, MapInverseRight, PermutationEq))
		}),
})}
