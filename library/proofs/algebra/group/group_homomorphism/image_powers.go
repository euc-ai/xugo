// image_powers.go — a homomorphism onto its target carries the n-th powers of
// the source onto the n-th powers of the target.

package group_homomorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ImagePowers — a homomorphism f onto H carries the n-th powers of G onto the
// n-th powers of H: f(xⁿ) is f(x)ⁿ (MapPow), and every point of H is some
// f(x).
var ImagePowers = imagePowersThm{family.Add(registry.ProofEntry{
	Name: "ImagePowers",
	Key:  "prop_2e3e2f82eef0550f",
	Build: GroupHomomorphism.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"image(f, G.carrier) = H.carrier",
		},
		Conclusion: "image(f, {monoid_pow(G.mul, G.one, x, n) | x:A | x ∈ G.carrier}) = " +
			"{monoid_pow(H.mul, H.one, y, n) | y:B | y ∈ H.carrier}",
	},
		func(a *Argument, hom GroupHomomorphismFact[on.G, on.H], n *Expr[Nat], onto Fact) {
			powers := a.Have(
				"f carries the n-th power of a point to the n-th power of its image",
				"∀x:A. x ∈ G.carrier ⇒ f(monoid_pow(G.mul, G.one, x, n)) = monoid_pow(H.mul, H.one, f(x), n)",
				By(hom, MapPow))
			a.Show(
				"a point of H is f(x) for some x, and its n-th power is f(xⁿ)",
				BySets(powers, onto))
		}),
})}
