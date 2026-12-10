// restrictions.go — homomorphisms and isomorphisms restricted to submodules,
// their common kernels and images, and the torsion an isomorphism keeps.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CommonKernelIsomorphism — two module homomorphisms onto, from one module
// and with one kernel, induce an isomorphism of their targets carrying the
// image of each point under the first to its image under the second: each
// identifies the quotient by the common kernel with its target (the first
// isomorphism theorem), and the isomorphism goes back through the first and
// on through the second.
var CommonKernelIsomorphism = commonKernelIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CommonKernelIsomorphism",
	Key:  "prop_ac1acd267cb9822e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀X:module_ops(A, B). " +
			"∀Y:module_ops(A, C). " +
			"∀Z:module_ops(A, D). " +
			"∀f:(B → C). " +
			"∀g:(B → D).",
		Hypotheses: []string{
			"module_homomorphism(R, X, Y, f)",
			"module_homomorphism(R, X, Z, g)",
			"image(f, X.carrier) = Y.carrier",
			"image(g, X.carrier) = Z.carrier",
			"group_kernel(Y.zero, X.carrier, f) = group_kernel(Z.zero, X.carrier, g)",
		},
		Conclusion: "∃ψ:(C → D). module_isomorphism(R, Y, Z, ψ) ∧ (∀x:B. x ∈ X.carrier ⇒ ψ(f(x)) = g(x))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		X *Expr[module_record.ModuleOps[A, B]],
		Y *Expr[module_record.ModuleOps[A, C]],
		Z *Expr[module_record.ModuleOps[A, D]],
		f *Arrow[B, C],
		g *Arrow[B, D],
		fLinear, gLinear, fOnto, gOnto, kernels Fact,
	) {
		kernel := a.TermAs[Set[B]]("group_kernel(Y.zero, X.carrier, f)")
		quotient := a.TermAs[module_record.ModuleOps[A, Set[B]]](
			"quotient_module(X, group_kernel(Y.zero, X.carrier, f))")
		inducedF := a.TermAs[Fun[Set[B], C]]("induced_map(f)")
		inducedG := a.TermAs[Fun[Set[B], D]]("induced_map(g)")
		back := a.TermAs[Fun[C, Set[B]]](
			"inverse_on(quotient_module(X, group_kernel(Y.zero, X.carrier, f)).carrier, induced_map(f))")
		throughF := a.Have(
			"f induces an isomorphism of the quotient by its kernel onto Y",
			"module_isomorphism(R, quotient_module(X, group_kernel(Y.zero, X.carrier, f)), Y, induced_map(f))",
			By(fOnto, FirstIsomorphism.Read(fLinear), module_record.RestrictModuleCarrier.At(Y)))
		throughG := a.Have(
			"g, with the same kernel, induces one of that quotient onto Z",
			"module_isomorphism(R, quotient_module(X, group_kernel(Y.zero, X.carrier, f)), Z, induced_map(g))",
			By(kernels, gOnto, FirstIsomorphism.Read(gLinear), module_record.RestrictModuleCarrier.At(Z)))
		psi, psiDef := a.LetAs[Fun[C, D]](
			"ψ",
			"induced_map(g) ∘ "+
				"inverse_on(quotient_module(X, group_kernel(Y.zero, X.carrier, f)).carrier, induced_map(f))")
		isomorphism := a.Have(
			"going back through the first and on through the second is an isomorphism of Y onto Z",
			"module_isomorphism(R, Y, Z, ψ)",
			By(
				psiDef,
				throughF,
				throughG,
				IsomorphismInverse.At(R, quotient, Y, inducedF),
				IsomorphismCompose.At(R, Y, quotient, Z, back, inducedG)))
		within := a.Have(
			"the kernel of f lies in X and in the kernel of g",
			"group_kernel(Y.zero, X.carrier, f) ⊆ X.carrier ∧ "+
				"group_kernel(Y.zero, X.carrier, f) ⊆ group_kernel(Y.zero, X.carrier, f) ∧ "+
				"group_kernel(Y.zero, X.carrier, f) ⊆ group_kernel(Z.zero, X.carrier, g)",
			BySets(kernels, group_homomorphism.GroupKernelDef))
		commutes := a.Have(
			"it carries the image of a point under f to its image under g",
			"∀x:B. x ∈ X.carrier ⇒ ψ(f(x)) = g(x)",
			Derive(func(b *Argument) {
				b.FixAs[B]("x")
				inX := b.Assume()
				coset := b.TermAs[Set[B]]("left_coset(X.add, x, group_kernel(Y.zero, X.carrier, f))")
				cosetIn := b.Have(
					"the coset of x is a point of the quotient",
					"left_coset(X.add, x, group_kernel(Y.zero, X.carrier, f)) ∈ "+
						"quotient_module(X, group_kernel(Y.zero, X.carrier, f)).carrier",
					By(inX, within, submodule.QuotientCarrierCoset.Read(HomSource.Read(fLinear)).At(kernel, coset)))
				returned := b.Have(
					"going back through the first takes f(x) to the coset of x",
					"inverse_on(quotient_module(X, group_kernel(Y.zero, X.carrier, f)).carrier, "+
						"    induced_map(f), "+
						"    f(x)) = "+
						"left_coset(X.add, x, group_kernel(Y.zero, X.carrier, f))",
					By(
						inX,
						cosetIn,
						within,
						fLinear,
						throughF,
						KernelSubmodule.At(R, X, Y, f),
						InducedMapHom.At(R, X, Y, kernel, f),
						ModuleIsomorphismDef.At(R, quotient, Y, inducedF),
						functions.InverseOnLeft.At(b.TermAs[Set[Set[B]]](
							"quotient_module(X, group_kernel(Y.zero, X.carrier, f)).carrier"), inducedF, coset)))
				b.Show(
					"and the second takes the coset of x to g(x)",
					By(
						psiDef,
						returned,
						inX,
						within,
						fLinear,
						gLinear,
						KernelSubmodule.At(R, X, Y, f),
						InducedMapHom.At(R, X, Z, kernel, g),
						functions.ComposeApply))
			}))
		a.Take(psi)
		a.Show(
			"ψ is the isomorphism",
			By(isomorphism, commutes))
	}),
})}

// CommonKernelPreimageIsomorphism — for two module homomorphisms onto, from
// one module and with one kernel, the second after a choice of preimage
// under the first is an isomorphism of their targets, and the choice does
// not matter: the second takes the chosen preimage of the image of a point
// to its own image of the point. Both are read off the isomorphism the
// common kernel induces (CommonKernelIsomorphism), which takes the image of
// any point under the first to its image under the second.
var CommonKernelPreimageIsomorphism = commonKernelPreimageIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CommonKernelPreimageIsomorphism",
	Key:  "prop_d1c44ae78ef6c523",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀X:module_ops(A, B). " +
			"∀Y:module_ops(A, C). " +
			"∀Z:module_ops(A, D). " +
			"∀f:(B → C). " +
			"∀g:(B → D).",
		Hypotheses: []string{
			"module_homomorphism(R, X, Y, f)",
			"module_homomorphism(R, X, Z, g)",
			"image(f, X.carrier) = Y.carrier",
			"image(g, X.carrier) = Z.carrier",
			"group_kernel(Y.zero, X.carrier, f) = group_kernel(Z.zero, X.carrier, g)",
		},
		Conclusion: "module_isomorphism(R, Y, Z, g ∘ inverse_on(X.carrier, f)) ∧ " +
			"(∀x:B. x ∈ X.carrier ⇒ g(inverse_on(X.carrier, f, f(x))) = g(x))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		X *Expr[module_record.ModuleOps[A, B]],
		Y *Expr[module_record.ModuleOps[A, C]],
		Z *Expr[module_record.ModuleOps[A, D]],
		f *Arrow[B, C],
		g *Arrow[B, D],
		fLinear, gLinear, fOnto, gOnto, kernels Fact,
	) {
		psi, induced := a.UnpackAs[Fun[C, D]](
			GroupPremises(
				fLinear, gLinear, fOnto, gOnto, kernels, CommonKernelIsomorphism.At(R, X, Y, Z, f, g)),
			"ψ")
		parts := a.Conjuncts(
			induced,
			"ψ is an isomorphism",
			"ψ ∘ f is g on X")
		agree := a.Have(
			"on Y, g of the chosen preimage under f is ψ",
			"∀y:C. y ∈ Y.carrier ⇒ g(inverse_on(X.carrier, f, y)) = ψ(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[C]("y")
				inY := b.Assume()
				b.Show(
					"the preimage lies in X and f takes it to y",
					By(
						inY,
						fOnto,
						parts[1].At(b.TermAs[B]("inverse_on(X.carrier, f, y)")),
						functions.InverseOnIn.At(b.TermAs[Set[B]]("X.carrier"), f, y),
						functions.InverseOnRight.At(b.TermAs[Set[B]]("X.carrier"), f, y)))
			}))
		a.Show(
			"so the map is ψ on Y, and the image of a point has no other value",
			SplitConj(
				Case(
					"the map agrees with the isomorphism ψ on Y",
					By(
						agree,
						parts[0],
						functions.ComposeApply,
						IsomorphismCongruence.At(
							R,
							Y,
							Z,
							psi,
							a.TermAs[Fun[C, D]]("g ∘ inverse_on(X.carrier, f)")))),
				Case(
					"at f(x) it is ψ(f(x)), which is g(x)",
					By(Normalized, agree, parts[1], HomIn.Read(fLinear)))))
	}),
})}

// IsomorphismRestricts —an isomorphism of modules restricts to an
// isomorphism between submodules it carries onto each other: on the smaller
// sets it is still additive, linear and one-to-one.
var IsomorphismRestricts = isomorphismRestrictsThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismRestricts",
	Key:  "prop_e428b2d5b7068e0c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀X:module_ops(A, B). " +
			"∀Y:module_ops(A, C). " +
			"∀f:(B → C). " +
			"∀S:set(B). " +
			"∀T:set(C).",
		Hypotheses: []string{
			"module_isomorphism(R, X, Y, f)",
			"module_on(R, restrict_module(X, S))",
			"module_on(R, restrict_module(Y, T))",
			"S ⊆ X.carrier",
			"image(f, S) = T",
		},
		Conclusion: "module_isomorphism(R, restrict_module(X, S), restrict_module(Y, T), f)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		X *Expr[ModuleOps[A, B]],
		Y *Expr[ModuleOps[A, C]],
		f *Arrow[B, C],
		S *Expr[Set[B]],
		T *Expr[Set[C]],
		given Fact,
	) {
		unfolded := a.Simplified(
			given,
			Fwd(ModuleIsomorphismDef),
			Fwd(ModuleHomomorphismDef),
			Fwd(module_record.RestrictModuleDef))
		a.Show(
			"on S the map is still additive, linear and one-to-one, and it carries S onto T",
			Simp(Fwd(ModuleIsomorphismDef), Fwd(ModuleHomomorphismDef), Fwd(module_record.RestrictModuleDef)),
			By(unfolded, functions.InjectiveOnSubset, set_basic.InImage, set_basic.SubsetDef))
	}),
})}

// IsomorphismKeepsTorsion — an isomorphism of modules carries the elements
// a scalar kills onto the elements it kills: the image of such an element is
// killed, the homomorphism keeping zero, and a preimage of a killed element is
// killed, the map being one-to-one.
var IsomorphismKeepsTorsion = isomorphismKeepsTorsionThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismKeepsTorsion",
	Key:  "prop_2446aa05f4fa1f55",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀X:module_ops(A, B). ∀Y:module_ops(A, C). ∀f:(B → C). ∀r:A.",
		Hypotheses: []string{
			"module_isomorphism(R, X, Y, f)",
			"r ∈ R.carrier",
		},
		Conclusion: "image(f, {x:B | x ∈ X.carrier ∧ r • x = X.zero}) = " +
			"{y:C | y ∈ Y.carrier ∧ r • y = Y.zero}",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		X *Expr[ModuleOps[A, B]],
		Y *Expr[ModuleOps[A, C]],
		f *Arrow[B, C],
		r *Expr[A],
		iso, scalar Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(iso, ModuleIsomorphismDef),
			"f is a homomorphism",
			"one-to-one",
			"onto Y")
		hom := parts[0]
		zero := a.Have(
			"f keeps zero",
			"f(X.zero) = Y.zero",
			By(HomZero.Read(hom)))
		a.Show(
			"an element is killed by r exactly when its image is",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				b.FixAs[C]("y")
				b.Iff()
				b.Forward(
					"the image of an element r kills is killed by r",
					func(c *Argument, inImage Fact) {
						c.Show(
							"r commutes with f, which keeps zero",
							By(zero, scalar, inImage, hom, ModuleHomomorphismDef, set_basic.InImage))
					})
				b.Backward(
					"an element r kills is the image of one r kills",
					func(c *Argument, killed Fact) {
						_, preimage := c.ObtainAs[B](
							"y is the image of some x of X",
							"∃x:B. x ∈ X.carrier ∧ f(x) = y",
							By(parts[2], killed, set_basic.InImage))
						xModule := c.Have(
							"X is a module",
							"module_on(R, X)",
							By(hom, ModuleHomomorphismDef))
						members := c.Have(
							"zero and r • x lie in X",
							"X.zero ∈ X.carrier ∧ r • x ∈ X.carrier",
							By(
								comm_monoid.IdentityIn.Read(module.AddMonoidOn.Read(xModule)),
								module.SmulIn.Read(xModule),
								scalar,
								preimage))
						killedX := c.Have(
							"f(r • x) = r • y = zero = f(zero), so r • x is zero, f being one-to-one",
							"r • x = X.zero",
							By(
								zero,
								parts[1],
								scalar,
								killed,
								preimage,
								members,
								hom,
								functions.InjectiveOnDef,
								ModuleHomomorphismDef))
						c.Show(
							"so y is the image of an element r kills",
							By(killedX, preimage, set_basic.InImage))
					})
			}))
	}),
})}

// CommonImageIsomorphism — two one-to-one homomorphisms into one module with
// the same image induce an isomorphism between their sources, through which
// the first is the second: each is an isomorphism onto the common image, and
// the first followed by the inverse of the second is the isomorphism.
var CommonImageIsomorphism = commonImageIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CommonImageIsomorphism",
	Key:  "prop_8e78632c782844b5",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀X:module_ops(A, B). " +
			"∀Y:module_ops(A, C). " +
			"∀W:module_ops(A, D). " +
			"∀f:(B → D). " +
			"∀g:(C → D).",
		Hypotheses: []string{
			"module_homomorphism(R, X, W, f)",
			"injective_on(X.carrier, f)",
			"module_homomorphism(R, Y, W, g)",
			"injective_on(Y.carrier, g)",
			"image(f, X.carrier) = image(g, Y.carrier)",
		},
		Conclusion: "∃ψ:(B → C). module_isomorphism(R, X, Y, ψ) ∧ (∀x:B. x ∈ X.carrier ⇒ g(ψ(x)) = f(x))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		X *Expr[ModuleOps[A, B]],
		Y *Expr[ModuleOps[A, C]],
		W *Expr[ModuleOps[A, D]],
		f *Arrow[B, D],
		g *Arrow[C, D],
		fMap, fInjective, gMap, gInjective, images Fact,
	) {
		inverse := a.TermAs[Fun[D, C]]("inverse_on(Y.carrier, g)")
		common := a.TermAs[ModuleOps[A, D]]("restrict_module(W, image(g, Y.carrier))")
		a.Take(a.Term("inverse_on(Y.carrier, g) ∘ f"))
		isomorphism := a.Have(
			"f onto the common image, followed by the inverse of g onto it, is an isomorphism",
			"module_isomorphism(R, X, Y, inverse_on(Y.carrier, g) ∘ f)",
			By(
				images,
				fInjective,
				gInjective,
				fMap,
				gMap,
				IsomorphismOntoImage.At(R, X, W, f),
				IsomorphismOntoImage.At(R, Y, W, g),
				IsomorphismInverse.At(R, Y, common, g),
				IsomorphismCompose.At(R, X, common, Y, f, inverse)))
		factors := a.Have(
			"and g after it is f, f(x) lying in the image of g",
			"∀x:B. x ∈ X.carrier ⇒ g((inverse_on(Y.carrier, g) ∘ f)(x)) = f(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				member := b.Assume()
				inImage := b.Have(
					"f(x) lies in the image of g",
					"f(x) ∈ image(g, Y.carrier)",
					By(Normalized, images, member, set_image.FunInImage.At(f, b.TermAs[Set[B]]("X.carrier"), x)))
				b.Show(
					"g takes the chosen preimage to f(x)",
					By(
						inImage,
						functions.ComposeApply,
						functions.InverseOnRight.At(b.TermAs[Set[C]]("Y.carrier"), g, f.Apply(x))))
			}))
		a.Show(
			"the composite is the isomorphism",
			By(isomorphism, factors))
	}),
})}

// IsomorphismScalarKernel — an isomorphism of modules carries the kernel of a
// map that agrees with a scalar onto the elements that scalar kills: the
// kernel is the elements the scalar kills (IsomorphismKeepsTorsion).
var IsomorphismScalarKernel = isomorphismScalarKernelThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismScalarKernel",
	Key:  "prop_792f2e0eaa12b2f9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀X:module_ops(A, B). " +
			"∀Y:module_ops(A, C). " +
			"∀f:(B → C). " +
			"∀h:(B → B). " +
			"∀r:A.",
		Hypotheses: []string{
			"module_isomorphism(R, X, Y, f)",
			"r ∈ R.carrier",
			"∀x:B. x ∈ X.carrier ⇒ h(x) = r • x",
		},
		Conclusion: "image(f, group_kernel(X.zero, X.carrier, h)) = {y:C | y ∈ Y.carrier ∧ r • y = Y.zero}",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		X *Expr[ModuleOps[A, B]],
		Y *Expr[ModuleOps[A, C]],
		f *Arrow[B, C],
		h *Arrow[B, B],
		r *Expr[A],
		iso, scalar, agrees Fact,
	) {
		kernel := a.Have(
			"the kernel of h is the elements r kills",
			"group_kernel(X.zero, X.carrier, h) = {x:B | x ∈ X.carrier ∧ r • x = X.zero}",
			Simp(Fwd(group_homomorphism.GroupKernelDef), Fwd(set_basic.Extension)),
			StripQuant(),
			By(Normalized, agrees))
		a.Show(
			"which f carries onto the elements r kills",
			By(kernel, iso, scalar, At(IsomorphismKeepsTorsion, R, X, Y, f, r)))
	}),
})}

// HomomorphismRestricts — a homomorphism of modules restricts to submodules
// it carries into one another: on the smaller sets it is still additive and
// linear.
var HomomorphismRestricts = homomorphismRestrictsThm{family.Add(registry.ProofEntry{
	Name: "HomomorphismRestricts",
	Key:  "prop_cce509008bcdebdd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀X:module_ops(A, B). " +
			"∀Y:module_ops(A, C). " +
			"∀f:(B → C). " +
			"∀S:set(B). " +
			"∀T:set(C).",
		Hypotheses: []string{
			"module_homomorphism(R, X, Y, f)",
			"module_on(R, restrict_module(X, S))",
			"module_on(R, restrict_module(Y, T))",
			"S ⊆ X.carrier",
			"∀u:B. u ∈ S ⇒ f(u) ∈ T",
		},
		Conclusion: "module_homomorphism(R, restrict_module(X, S), restrict_module(Y, T), f)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		X *Expr[ModuleOps[A, B]],
		Y *Expr[ModuleOps[A, C]],
		f *Arrow[B, C],
		S *Expr[Set[B]],
		T *Expr[Set[C]],
		given Fact,
	) {
		unfolded := a.Simplified(given, Fwd(ModuleHomomorphismDef), Fwd(module_record.RestrictModuleDef))
		a.Show(
			"on S the map is still additive and linear, and it carries S into T",
			Simp(Fwd(ModuleHomomorphismDef), Fwd(module_record.RestrictModuleDef)),
			By(unfolded, set_basic.SubsetDef))
	}),
})}
