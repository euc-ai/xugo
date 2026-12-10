// isomorphism_squares.go — a map read through isomorphisms.
//
// A map f of modules that isomorphisms p of its source and q of its target
// carry to an isomorphism h is an isomorphism: it agrees with q⁻¹ ∘ h ∘ p
// on its source. Where p and q land in one module and q ∘ f is p, h is the
// identity of that module, and f is an isomorphism.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"

	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IsomorphismAcrossIsomorphisms — a map f : X → Y that isomorphisms p of X
// onto U and q of Y onto V carry to an isomorphism h : U → V is an
// isomorphism: it agrees on X with the composite of p, h and the inverse of
// q, three isomorphisms.
var IsomorphismAcrossIsomorphisms = isomorphismAcrossIsomorphismsThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismAcrossIsomorphisms",
	Key:  "prop_29d741926c7d94ee",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀X:module_ops(A,B). " +
			"∀Y:module_ops(A,C). " +
			"∀U:module_ops(A,D). " +
			"∀V:module_ops(A,E). " +
			"∀p:(B→D). " +
			"∀q:(C→E). " +
			"∀h:(D→E). " +
			"∀f:(B→C).",
		Hypotheses: []string{
			"module_isomorphism(R,X,U,p)",
			"module_isomorphism(R,Y,V,q)",
			"module_isomorphism(R,U,V,h)",
			"∀x:B. x∈X.carrier ⇒ f(x)∈Y.carrier ∧ q(f(x))=h(p(x))",
		},
		Conclusion: "module_isomorphism(R,X,Y,f)",
		Abbrev: Abbrev{
			{Name: "compose", Text: "inverse_on(Y.carrier, q) ∘ (h ∘ p)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		X *Expr[ModuleOps[A, B]],
		Y *Expr[ModuleOps[A, C]],
		U *Expr[ModuleOps[A, D]],
		V *Expr[ModuleOps[A, E]],
		p *Arrow[B, D],
		q *Arrow[C, E],
		h *Arrow[D, E],
		f *Arrow[B, C],
		source, target, maps, square Fact,
	) {
		path := a.TermAs[Fun[B, E]]("h ∘ p")
		back := a.TermAs[Fun[E, C]]("inverse_on(Y.carrier, q)")
		composite := a.TermAs[Fun[B, C]]("«compose»")
		backIso := a.Have(
			"target coordinate inverse is an isomorphism",
			"module_isomorphism(R, V, Y, inverse_on(Y.carrier, q))",
			By(target, At(IsomorphismInverse, R, Y, V, q)))
		step := a.Have(
			"source coordinates followed by the coordinate map give an isomorphism",
			"module_isomorphism(R,X,V,h ∘ p)",
			By(source, maps, At(IsomorphismCompose, R, X, U, V, p, h)))
		iso := a.Have(
			"the composite of the three named isomorphisms is an isomorphism",
			"module_isomorphism(R,X,Y,«compose»)",
			By(step, backIso, At(IsomorphismCompose, R, X, V, Y, path, back)))
		injective := a.Have(
			"the target coordinate map is injective on Y",
			"injective_on(Y.carrier,q)",
			By(a.Unfolded(target, ModuleIsomorphismDef)))
		agree := a.Have(
			"the original map agrees with the composite on the source carrier",
			"∀x:B. x∈X.carrier ⇒ f(x)=«compose»(x)",
			Simp(Fwd(functions.ComposeApply)),
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				in := b.Assume()
				y := f.Apply(x)
				b.Show(
					"invert the target coordinate of the image",
					By(in, square.At(x), injective, functions.InverseOnLeft.At(b.TermAs[Set[C]]("Y.carrier"), q, y)))
			}))
		a.Show(
			"the original map is therefore an isomorphism",
			By(iso, agree, At(IsomorphismCongruence, R, X, Y, composite, f)))
	}),
})}

// IsomorphismTriangle — a map f : M → N that commutes with isomorphisms p of M
// and q of N onto one module W is an isomorphism: p and q carry it to the
// identity of W, an isomorphism, so IsomorphismAcrossIsomorphisms applies.
var IsomorphismTriangle = isomorphismTriangleThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismTriangle",
	Key:  "prop_965588ce79e105ea",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, C). " +
			"∀W:module_ops(A, D). " +
			"∀p:(B → D). " +
			"∀q:(C → D). " +
			"∀f:(B → C).",
		Hypotheses: []string{
			"module_isomorphism(R, M, W, p)",
			"module_isomorphism(R, N, W, q)",
			"∀x:B. x ∈ M.carrier ⇒ f(x) ∈ N.carrier ∧ q(f(x)) = p(x)",
		},
		Conclusion: "module_isomorphism(R, M, N, f)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, C]],
		W *Expr[ModuleOps[A, D]],
		p *Arrow[B, D],
		q *Arrow[C, D],
		f *Arrow[B, C],
		pIso, qIso, triangle Fact,
	) {
		identity := a.TermAs[Fun[D, D]]("identity_map")
		linear := a.Have(
			"p is linear",
			"module_homomorphism(R, M, W, p)",
			By(pIso, ModuleIsomorphismDef))
		a.Show(
			"p and q carry f to the identity of the module W, an isomorphism",
			By(
				Normalized,
				pIso,
				qIso,
				triangle,
				HomTarget.Read(linear),
				IsomorphismIdentity.At(R, W),
				functions.IdentityApply,
				IsomorphismAcrossIsomorphisms.At(R, M, N, W, W, p, q, identity, f)))
	}),
})}
