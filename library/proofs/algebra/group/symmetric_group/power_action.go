// power_action.go — permutations acting on a set: the image under a product
// is the image of the image, a set a permutation maps into, or onto, itself
// its powers map into, or onto, itself, and two permutations that agree on a
// set one of them keeps have powers that agree there.

package symmetric_group

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PermutationPowerMapsInto — a set a permutation maps into itself, each of its
// powers maps into itself: the zeroth power is the identity, and one more
// factor applies p to a point the preceding power left in S.
var PermutationPowerMapsInto = permutationPowerMapsIntoThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowerMapsInto",
	Key:  "prop_8f5bf94f1dab67ff",
	Build: family.Theorem(Statement{
		Binders: "∀p:permutation(A). ∀S:set(A). ∀n:num.",
		Hypotheses: []string{
			"image(permutation_map(p), S) ⊆ S",
		},
		Conclusion: "image(permutation_map(permutation_pow(p, n)), S) ⊆ S",
	}, func(a *Argument, p *Expr[Permutation[A]], S *Expr[Set[A]], n *Expr[Nat], into Fact) {
		a.Induct(n)
		a.Base(
			"the zeroth power is the identity",
			Simp(Fwd(PermutationPowDef)),
			BySets(MapIdentity))
		a.Step(
			"one more factor applies p to a point the preceding power left in S",
			func(b *Argument, ih Fact) {
				b.Show(
					"p maps the preceding image into S",
					Simp(Fwd(PermutationPowDef)),
					BySets(ih, into, MapCompose, set_basic.InImage))
			})
	}),
})}

// PermutationImageCompose — the image under a product of permutations is the
// image under the first of the image under the second.
var PermutationImageCompose = permutationImageComposeThm{family.Add(registry.ProofEntry{
	Name: "PermutationImageCompose",
	Key:  "prop_21512fd9e41e83ff",
	Build: family.Theorem(
		"∀p q:permutation(A). ∀S:set(A). "+
			"    image(permutation_map(p * q), S) = image(permutation_map(p), image(permutation_map(q), S))",
		func(a *Argument, p, q *Expr[Permutation[A]], S *Expr[Set[A]]) {
			a.Show(
				"the product maps x to p(q(x))",
				BySets(MapCompose, set_basic.InImage))
		}),
})}

// PermutationPowerMapsOnto — a set a permutation maps onto itself, each of its
// powers maps onto itself: the image under one more factor is the image under p
// of the preceding image, which is S.
var PermutationPowerMapsOnto = permutationPowerMapsOntoThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowerMapsOnto",
	Key:  "prop_2b124e49bc33391c",
	Build: family.Theorem(Statement{
		Binders: "∀p:permutation(A). ∀S:set(A). ∀n:num.",
		Hypotheses: []string{
			"image(permutation_map(p), S) = S",
		},
		Conclusion: "image(permutation_map(permutation_pow(p, n)), S) = S",
	}, func(a *Argument, p *Expr[Permutation[A]], S *Expr[Set[A]], n *Expr[Nat], onto Fact) {
		a.Induct(n)
		a.Base(
			"the zeroth power is the identity",
			Simp(Fwd(PermutationPowDef)),
			BySets(MapIdentity))
		a.Step(
			"the image under one more factor is the image under p of the preceding image",
			func(b *Argument, ih Fact) {
				b.Show(
					"which is the image of S under p, that is S",
					Simp(Fwd(PermutationPowDef)),
					By(PermutationImageCompose.At(p, b.TermAs[Permutation[A]]("permutation_pow(p, n)"), S), ih, onto))
			})
	}),
})}

// PermutationPowersAgree — two permutations that agree on a set the second
// maps into itself have powers that agree there: both are the iterates of the
// second's map on that set.
var PermutationPowersAgree = permutationPowersAgreeThm{family.Add(registry.ProofEntry{
	Name: "PermutationPowersAgree",
	Key:  "prop_d25cb9f0a004b59e",
	Build: family.Theorem(Statement{
		Binders: "∀p q:permutation(A). ∀S:set(A). ∀n:num. ∀x:A.",
		Hypotheses: []string{
			"∀y:A. y ∈ S ⇒ permutation_map(q, y) ∈ S",
			"∀y:A. y ∈ S ⇒ permutation_map(p, y) = permutation_map(q, y)",
			"x ∈ S",
		},
		Conclusion: "permutation_map(permutation_pow(p, n), x) = permutation_map(permutation_pow(q, n), x)",
	}, func(
		a *Argument,
		p, q *Expr[Permutation[A]],
		S *Expr[Set[A]],
		n *Expr[Nat],
		x *Expr[A],
		stable, agrees, inS Fact,
	) {
		qMap := a.TermAs[Fun[A, A]]("permutation_map(q)")
		a.Show(
			"both powers are the iterates of the map of q on S",
			By(
				Normalized,
				stable,
				agrees,
				inS,
				PermutationPowerAgrees.At(p, qMap, S, n, x),
				PermutationPowerAgrees.At(q, qMap, S, n, x)))
	}),
})}
