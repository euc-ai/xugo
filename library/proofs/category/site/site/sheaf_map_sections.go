// Maps of presheaves of modules read object by object: the identity is
// one, and each component carries sections to sections.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteSheafMapIdentity — the identity of a presheaf of modules, taken
// object by object, is a map of presheaves of modules: each component is
// the identity of a module, and it commutes with the restrictions.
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
			"the objectwise identity is natural and linear",
			Simp(Fwd(SiteSheafMapDef)),
			SplitConj(
				Case(
					"identity is linear",
					Derive(func(c *Argument) {
						U := c.FixAs[A]("U")
						object := c.Assume()
						module := c.Have(
							"the object has a module",
							"module_on(R, F(U))",
							By(object, given, ModuleSitePresheafDef.At(R, C, F, r)))
						identity := c.Have(
							"identity is the given sectionwise identity",
							"identity_map = (λy:D. y)",
							Funext(),
							Simp(Fwd(functions.IdentityApply)),
							Basic())
						c.Show(
							"apply module identity linearity",
							identity.RwRev(),
							By(module, module_homomorphism.HomIdentity.At(R, F.Apply(U))))
					})),
				Case(
					"identity commutes with restriction",
					Basic()),
			))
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
		components := b.Conjuncts(
			b.Unfolded(maps, SiteSheafMapDef),
			"the component maps are linear",
			"the map commutes with restrictions")[0]
		linear := b.Have(
			"the component over the object is linear",
			"module_homomorphism(R, F(U), G(U), φ(U))",
			By(object, components.At(U)))
		b.Show(
			"a linear map takes a section to a section",
			By(section, module_homomorphism.HomIn.Read(linear).AsFact().At(x)))
	}),
})}
