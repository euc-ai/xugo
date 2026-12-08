// image_quotients.go — the image of a homomorphism, and the quotient by
// it, compared across isomorphisms of its source and target.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// QuotientByImageIsomorphism — isomorphisms v of V onto V' and w of W onto
// W' that carry a homomorphism f : V → W to g : V' → W' identify the
// quotient of W by the image of f with the quotient of W' by the image of
// g, a coset going to its image under w: w carries the image of f onto the
// image of g, v being onto.
var QuotientByImageIsomorphism = quotientByImageIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "QuotientByImageIsomorphism",
	Key:  "prop_98c428cc6650993a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀V:module_ops(A, B). " +
			"∀W:module_ops(A, C). " +
			"∀V':module_ops(A, D). " +
			"∀W':module_ops(A, E). " +
			"∀f:(B → C). " +
			"∀g:(D → E). " +
			"∀v:(B → D). " +
			"∀w:(C → E).",
		Hypotheses: []string{
			"module_homomorphism(R, V, W, f)",
			"module_isomorphism(R, V, V', v)",
			"module_isomorphism(R, W, W', w)",
			"∀x:B. x ∈ V.carrier ⇒ w(f(x)) = g(v(x))",
		},
		Conclusion: "module_isomorphism(R, " +
			"    quotient_module(W, image(f, V.carrier)), " +
			"    quotient_module(W', image(g, V'.carrier)), " +
			"    λs:set(C). image(w, s))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		V *Expr[ModuleOps[A, B]],
		W *Expr[ModuleOps[A, C]],
		_ *Expr[ModuleOps[A, D]],
		W1 *Expr[ModuleOps[A, E]],
		f *Arrow[B, C],
		_ *Arrow[D, E],
		_ *Arrow[B, D],
		w *Arrow[C, E],
		linear, viso, wiso, square Fact,
	) {
		vOnto := a.Have(
			"v maps the carrier of V onto that of V'",
			"image(v, V.carrier) = V'.carrier",
			By(a.Unfolded(viso, ModuleIsomorphismDef)))
		images := a.Have(
			"w carries the image of f onto the image of g",
			"image(w, image(f, V.carrier)) = image(g, V'.carrier)",
			vOnto.RwRev(),
			Simp(Fwd(set_basic.Extension)),
			BySets(square))
		a.Show(
			"the isomorphism w passes to the quotients by the two images",
			images.RwRev(),
			By(
				wiso,
				ImageSubmodule.Read(linear),
				QuotientIsomorphism.At(R, W, W1, w, a.TermAs[Set[C]]("image(f, V.carrier)"))))
	}),
})}

// OntoAcrossIsomorphisms — a homomorphism f : V → W that isomorphisms v of
// V onto V' and w of W onto W' carry to a map g onto W' is onto W: w maps
// the image of f onto the image of g, which is all of W', and w is
// one-to-one on W.
var OntoAcrossIsomorphisms = ontoAcrossIsomorphismsThm{family.Add(registry.ProofEntry{
	Name: "OntoAcrossIsomorphisms",
	Key:  "prop_739761bc71c70ede",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀V:module_ops(A, B). " +
			"∀W:module_ops(A, C). " +
			"∀V':module_ops(A, D). " +
			"∀W':module_ops(A, E). " +
			"∀f:(B → C). " +
			"∀g:(D → E). " +
			"∀v:(B → D). " +
			"∀w:(C → E).",
		Hypotheses: []string{
			"module_homomorphism(R, V, W, f)",
			"module_isomorphism(R, V, V', v)",
			"module_isomorphism(R, W, W', w)",
			"∀x:B. x ∈ V.carrier ⇒ w(f(x)) = g(v(x))",
			"image(g, V'.carrier) = W'.carrier",
		},
		Conclusion: "image(f, V.carrier) = W.carrier",
	}, func(
		a *Argument,
		_ *Expr[RingOps[A]],
		_ *Expr[ModuleOps[A, B]],
		_ *Expr[ModuleOps[A, C]],
		_ *Expr[ModuleOps[A, D]],
		_ *Expr[ModuleOps[A, E]],
		_ *Arrow[B, C],
		_ *Arrow[D, E],
		_ *Arrow[B, D],
		w *Arrow[C, E],
		linear, viso, wiso, square, onto Fact,
	) {
		vParts := a.Conjuncts(
			a.Unfolded(viso, ModuleIsomorphismDef),
			"v is linear",
			"v is one-to-one",
			"v is onto V'")
		wParts := a.Conjuncts(
			a.Unfolded(wiso, ModuleIsomorphismDef),
			"w is linear",
			"w is one-to-one",
			"w is onto W'")
		images := a.Have(
			"w maps the image of f and the whole of W to the same set",
			"image(w, image(f, V.carrier)) = image(w, W.carrier)",
			wParts[2].Rw(),
			onto.RwRev(),
			vParts[2].RwRev(),
			Simp(Fwd(set_basic.Extension)),
			BySets(square))
		inside := a.Have(
			"the image of f lies in W",
			"image(f, V.carrier) ⊆ W.carrier",
			BySets(HomIn.Read(linear)))
		carrier := a.TermAs[Set[C]]("W.carrier")
		cancel := a.Have(
			"w, one-to-one on W, tells subsets of W apart by their images",
			"∀s t:set(C). s ⊆ W.carrier ∧ t ⊆ W.carrier ∧ image(w, s) = image(w, t) ⇒ s = t",
			By(wParts[1], set_image.InjectiveOnImage.At(w, carrier)))
		a.Show(
			"so the image of f is W",
			By(
				images,
				inside,
				set_order.SubsetRefl,
				cancel.At(a.TermAs[Set[C]]("image(f, V.carrier)"), carrier)))
	}),
})}
