// extension.go — over a field, a homomorphism defined on a submodule
// extends to the whole module: a basis of the submodule extends to a basis
// of the module, and the new basis vectors may be sent anywhere, to zero.
// So a homomorphism φ out of M that kills the kernel of a homomorphism
// p : M → P factors through p: it descends to M/ker p, which p identifies
// with its image, and extends from the image to all of P.

package free_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// SubmoduleHomExtends — over a field, a homomorphism g from a submodule W
// of M into N extends to a homomorphism from all of M: take a basis E of
// W, extend it to a basis F of M, send E by g and the rest of F to zero,
// and extend linearly; the extension agrees with g on E, hence on its
// span W.
var SubmoduleHomExtends = submoduleHomExtendsThm{family.Add(registry.ProofEntry{
	Name: "SubmoduleHomExtends",
	Key:  "prop_ce23454ebe5b5a96",
	Build: module.ModuleOn.Law(Statement{
		Binders: "∀N:module_ops(A, C). ∀inv:(A → A). ∀W:set(B). ∀g:(B → C).",
		Hypotheses: []string{
			"ring_subfield(R, inv, R.carrier)",
			"submodule(R, M, W)",
			"module_homomorphism(R, restrict_module(M, W), N, g)",
		},
		Conclusion: "∃f:(B → C). module_homomorphism(R, M, N, f) ∧ (∀w:B. w ∈ W ⇒ f(w) = g(w))",
	},
		func(
			a *Argument,
			moduleOn module.ModuleFact[on.R, on.M],
			N *Expr[ModuleOps[A, C]],
			inv *Arrow[A, A],
			W *Expr[Set[B]],
			g *Arrow[B, C],
			field, sub, hom Fact,
		) {
			_, basisW := a.ObtainAs[Set[B]](
				"W, a module over the field, has a basis",
				"∃E:set(B). module_basis(R, restrict_module(M, W), E)",
				By(hom, field, module_homomorphism.HomSource, linear_independence.BasisExists))
			inM := a.Have(
				"that basis is independent in M and spans W there",
				"module_independent(R, M, E) ∧ module_span(R, M, E) = W",
				By(moduleOn, sub, basisW, linear_independence.BasisRestrict))
			_, basisM := a.ObtainAs[Set[B]](
				"it extends to a basis of M",
				"∃F:set(B). E ⊆ F ∧ module_basis(R, M, F)",
				By(moduleOn, field, inM, linear_independence.BasisExtends))
			values := a.Have(
				"g on E and zero elsewhere take their values in N",
				"∀e:B. COND(e ∈ E, g(e), N.zero) ∈ N.carrier",
				By(
					basisW,
					hom,
					linear_independence.BasisInCarrier,
					module_homomorphism.HomIn,
					set_basic.SubsetDef,
					group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(hom)))))
			f, extension := a.ObtainAs[Fun[B, C]](
				"those values on the basis F extend to a homomorphism f",
				"∃f:(B → C). module_homomorphism(R, M, N, f) ∧ (∀e:B. e ∈ F ⇒ f(e) = COND(e ∈ E, g(e), N.zero))",
				By(
					moduleOn,
					module_homomorphism.HomTarget.Read(hom),
					basisM,
					values,
					Where(BasisLinearExtension, "φ", a.Term("λe:B. COND(e ∈ E, g(e), N.zero)"))))
			a.Take(f)
			onBasis := a.Have(
				"f agrees with g on the basis E of W",
				"∀e:B. e ∈ E ⇒ f(e) = g(e)",
				By(basisM, extension, set_basic.SubsetDef))
			restricted := a.Have(
				"f restricted to W is a homomorphism",
				"module_homomorphism(R, restrict_module(M, W), N, f)",
				By(extension, sub, module_homomorphism.HomRestrictSource))
			onW := a.Have(
				"two homomorphisms agreeing on a basis of W agree on its span, W",
				"∀w:B. w ∈ W ⇒ f(w) = g(w)",
				By(
					onBasis,
					restricted,
					hom,
					basisW,
					linear_independence.HomAgreeOnSpan,
					linear_independence.BasisInCarrier,
					linear_independence.ModuleBasisDef))
			a.Show(
				"f is a homomorphism extending g",
				By(extension, onW))
		}),
})}

// HomFactorsThroughKernel — over a field, a homomorphism φ out of M that
// kills the kernel of a homomorphism p : M → P factors through p: φ = ψ ∘ p
// on M for a homomorphism ψ out of P. φ descends to M/ker p, which p
// identifies with its image; read back through that identification, φ is
// a homomorphism on the image of p, and it extends to all of P.
var HomFactorsThroughKernel = homFactorsThroughKernelThm{family.Add(registry.ProofEntry{
	Name: "HomFactorsThroughKernel",
	Key:  "prop_b53958869679e460",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, C). " +
			"∀P:module_ops(A, D). " +
			"∀inv:(A → A). " +
			"∀p:(B → D). " +
			"∀φ:(B → C).",
		Hypotheses: []string{
			"ring_subfield(R, inv, R.carrier)",
			"module_homomorphism(R, M, P, p)",
			"module_homomorphism(R, M, N, φ)",
			"group_kernel(P.zero, M.carrier, p) ⊆ group_kernel(N.zero, M.carrier, φ)",
		},
		Conclusion: "∃ψ:(D → C). module_homomorphism(R, P, N, ψ) ∧ (∀x:B. x ∈ M.carrier ⇒ ψ(p(x)) = φ(x))",
		Abbrev: Abbrev{
			{Name: "quotient", Text: "quotient_module(M, group_kernel(P.zero, M.carrier, p))"},
			{Name: "class", Text: "λx:B. left_coset(M.add, x, group_kernel(P.zero, M.carrier, p))"},
			{Name: "back", Text: "inverse_on(«quotient».carrier, induced_map(p))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, C]],
		P *Expr[ModuleOps[A, D]],
		inv *Arrow[A, A],
		p *Arrow[B, D],
		φ *Arrow[B, C],
		field, homP, homφ, killed Fact,
	) {
		quotient := a.TermAs[ModuleOps[A, Set[B]]]("«quotient»")
		image := a.TermAs[ModuleOps[A, D]]("restrict_module(P, image(p, M.carrier))")
		kernel := a.TermAs[Set[B]]("group_kernel(P.zero, M.carrier, p)")
		induced := a.TermAs[Fun[Set[B], D]]("induced_map(p)")
		back := a.TermAs[Fun[D, Set[B]]]("«back»")
		descended := a.TermAs[Fun[Set[B], C]]("induced_map(φ)")
		isomorphic := module_homomorphism.FirstIsomorphism.Read(homP)
		descends := a.Have(
			"φ kills the kernel of p, so it descends to the quotient by that kernel",
			"module_homomorphism(R, «quotient», N, induced_map(φ)) ∧ "+
				"(∀x:B. x ∈ M.carrier ⇒ induced_map(φ, «class»(x)) = φ(x))",
			By(killed, homφ, module_homomorphism.KernelSubmodule.Read(homP), module_homomorphism.InducedMapHom))
		classes := a.Have(
			"the class of a point of M is a point of the quotient",
			"∀x:B. x ∈ M.carrier ⇒ «class»(x) ∈ «quotient».carrier",
			Derive(func(b *Argument) {
				b.FixAs[B]("x")
				xIn := b.Assume()
				b.Show(
					"x represents its class",
					By(
						xIn,
						module_homomorphism.HomSource.Read(homP),
						submodule.SubmoduleSubset.Read(module_homomorphism.KernelSubmodule.Read(homP)),
						submodule.QuotientCarrierCoset.At(R, M, kernel, b.TermAs[Set[B]]("«class»(x)"))))
			}))
		constant := a.Have(
			"p is constant on each class: its induced map takes the class of x to p(x)",
			"∀x:B. x ∈ M.carrier ⇒ induced_map(p, «class»(x)) = p(x)",
			By(
				module_homomorphism.KernelSubmodule.Read(homP),
				module_homomorphism.InducedMapHom,
				set_order.SubsetRefl))
		onImage := a.Have(
			"read back through the inverse of p's induced isomorphism, φ is a homomorphism on the image of p",
			"module_homomorphism(R, restrict_module(P, image(p, M.carrier)), N, induced_map(φ) ∘ «back»)",
			By(
				descends,
				isomorphic,
				module_homomorphism.IsomorphismInverse.At(R, quotient, image, induced),
				module_homomorphism.ModuleIsomorphismDef.At(R, image, quotient, back),
				module_homomorphism.HomCompose.At(R, image, quotient, N, back, descended)))
		values := a.Have(
			"and it takes p(x) back to the class of x, then to φ(x)",
			"∀x:B. x ∈ M.carrier ⇒ (induced_map(φ) ∘ «back»)(p(x)) = φ(x)",
			By(
				classes,
				constant,
				descends,
				isomorphic,
				module_homomorphism.ModuleIsomorphismDef.At(R, quotient, image, induced),
				functions.InverseOnLeft,
				functions.ComposeApply))
		ψ, extension := a.ObtainAs[Fun[D, C]](
			"over a field it extends from the image of p to all of P",
			"∃ψ:(D → C). "+
				"    module_homomorphism(R, P, N, ψ) ∧ "+
				"    (∀w:D. w ∈ image(p, M.carrier) ⇒ ψ(w) = (induced_map(φ) ∘ «back»)(w))",
			By(
				field,
				onImage,
				module_homomorphism.HomTarget.Read(homP),
				module_homomorphism.ImageSubmodule.Read(homP),
				SubmoduleHomExtends))
		a.Take(ψ)
		a.Show(
			"ψ agrees with φ ∘ p⁻¹ on the image of p",
			By(values, extension, set_basic.InImage))
	}),
})}
