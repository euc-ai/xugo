// image_transport.go — the values of a function on an image: when G
// agrees with F through M on S, G takes on the image of S under M exactly
// the values F takes on S.

package set_basic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ImageTransport — when T is the image of S under M and G(M(i)) = F(i) for
// every i ∈ S, the values of G on T are the values of F on S.
var ImageTransport = imageTransportThm{family.Add(registry.ProofEntry{
	Name: "ImageTransport",
	Key:  "prop_e2236c1884c3dca",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀T:set(B). ∀M:(A → B). ∀F:(A → C). ∀G:(B → C).",
		Hypotheses: []string{
			"T = image(M, S)",
			"∀i:A. i ∈ S ⇒ G(M(i)) = F(i)",
		},
		Conclusion: "image(G, T) = image(F, S)",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		T *Expr[Set[B]],
		M *Arrow[A, B],
		F *Arrow[A, C],
		G *Arrow[B, C],
		transport Fact,
	) {
		a.Show(
			"the values of G on the image of S under M are the values of F on S",
			BySets(transport))
	}),
})}
