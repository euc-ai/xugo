// Maps of presheaves of modules read object by object: the identity is
// one, and each component carries sections to sections.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteSheafMapIdentityOnModules — the identity of a module over each object
// is a map of presheaves of modules under any one restriction on both sides:
// each component is the identity of a module, and it commutes with every
// restriction. The restrictions are not asked to be linear, nor the
// modules to be a presheaf.
var SiteSheafMapIdentityOnModules = siteSheafMapIdentityOnModulesThm{family.Add(registry.ProofEntry{
	Name: "SiteSheafMapIdentityOnModules",
	Key:  "prop_8d88ff43144df07e",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(B). ∀C:category_ops(A, M). ∀F:(A → module_ops(B, D)). ∀r:(M → D → D).",
		Hypotheses: []string{"∀U:A. U ∈ C.objects ⇒ module_on(R, F(U))"},
		Conclusion: "site_sheaf_map(R, C, F, r, F, r, λU:A. λx:D. x)",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		r *Arrow2[M, D, D],
		modules Fact,
	) {
		b.Show(
			"each component is the identity of a module, and it commutes with every restriction",
			SiteSheafMapDef.Intro(
				Case(
					"over each object the identity of a module is linear",
					Derive(func(c *Argument) {
						U := c.FixAs[A]("U")
						c.Show(
							"the identity of the module F(U) is linear",
							By(Normalized, c.Assume(), modules.At(U), module_homomorphism.HomIdentity, functions.IdentityApply))
					})),
				Case(
					"and it commutes with the restrictions",
					Basic())))
	}),
})}

// SiteSheafMapIdentity — the identity of a presheaf of modules, taken
// object by object, is a map of presheaves of modules: its sections over
// each object form a module.
var SiteSheafMapIdentity = siteSheafMapIdentityThm{family.Add(registry.ProofEntry{
	Name: "SiteSheafMapIdentity",
	Key:  "prop_7b38ac9c34f3a564",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). ∀C:category_ops(A, M). ∀F:(A → module_ops(B, D)). ∀r:(M → D → D).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, r)",
		},
		Conclusion: "site_sheaf_map(R, C, F, r, F, r, λU:A. λx:D. x)",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		r *Arrow2[M, D, D],
		given Fact,
	) {
		b.Show(
			"the sections over each object form a module, so the identity of each is a map of presheaves",
			By(ModulePresheafModule.Read(given), SiteSheafMapIdentityOnModules))
	}),
})}

// SiteSheafMapSections — a map of presheaves of modules carries a section
// over an object to a section over the same object: its component there is
// linear.
var SiteSheafMapSections = siteSheafMapSectionsThm{family.Add(registry.ProofEntry{
	Name: "SiteSheafMapSections",
	Key:  "prop_a8e2cc6af4680c11",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀r:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀s:(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀U:A. " +
			"∀x:D.",
		Hypotheses: []string{
			"site_sheaf_map(R, C, F, r, G, s, φ)",
			"U ∈ C.objects",
			"x ∈ F(U).carrier",
		},
		Conclusion: "φ(U, x) ∈ G(U).carrier",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		_ *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		_ *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		U *Expr[A],
		x *Expr[D],
		maps, object, section Fact,
	) {
		components := SheafMapLinear.Read(maps).AsFact()
		linear := b.Have(
			"the component over the object is linear",
			"module_homomorphism(R, F(U), G(U), φ(U))",
			By(object, components.At(U)))
		b.Show(
			"a linear map takes a section to a section",
			By(section, module_homomorphism.HomIn.Read(linear).AsFact().At(x)))
	}),
})}
