package site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/registry"
)

// ModulePresheafPullback — a presheaf of modules on D pulled back along a
// functor Θ from C to D, the sections over an object U those over Θ(U) and
// the restriction along f the restriction along Θ(f), is a presheaf of
// modules on C: each of its laws is the law on D read at the image of an
// object or a morphism, Θ keeping sources, targets, identities and
// composites.
var ModulePresheafPullback = modulePresheafPullbackThm{family.Add(registry.ProofEntry{
	Name: "ModulePresheafPullback",
	Key:  "prop_496082b674283f74",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(H). " +
			"∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀G:(B → module_ops(H, E)). " +
			"∀res:(N → E → E).",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"module_site_presheaf(R, D, G, res)",
		},
		Conclusion: "module_site_presheaf(R, C, λU:A. G(Θ.obj(U)), λf:M. res(Θ.map(f)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[H]],
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		G *Arrow[B, ModuleOps[H, E]],
		res *Arrow2[N, E, E],
		functorial Fact,
		presheaf ModuleSitePresheafDefFact[on.R],
	) {
		laws := a.Conjuncts(
			a.Unfolded(ModulePresheafSets.Read(presheaf), SitePresheafDef),
			"D is a category",
			"restriction carries sections over the target to sections over the source",
			"restriction along an identity fixes a section",
			"restriction along a composite restricts twice")
		ends := category.FunctorMapEnds.Read(functorial)
		a.Do(Simp(Fwd(ModuleSitePresheafDef)), SplitConjAll(
			Case(
				"the scalars are the ring of the presheaf on D",
				By(ModulePresheafRing.Read(presheaf))),
			Case(
				"the sections over the images form a presheaf of sets on C",
				Simp(Fwd(SitePresheafDef)),
				SplitConjAll(
					Case(
						"C is a category",
						By(category.FunctorSourceCategory.Read(functorial))),
					Case(
						"Θ(f) runs from the image of the source of f to the image of its target",
						By(laws[1], ends)),
					Case(
						"Θ sends an identity to the identity of the image",
						By(
							Normalized,
							laws[2],
							category.FunctorPreservesIdentity.Read(functorial),
							category.FunctorObjectImage.Read(functorial))),
					Case(
						"Θ sends a composite to the composite of the images",
						By(laws[3], category.FunctorPreservesComposite.Read(functorial), ends)))),
			Case(
				"the sections over the image of an object form a module",
				By(ModulePresheafModule.Read(presheaf), category.FunctorObjectImage.Read(functorial))),
			Case(
				"restriction along the image of a morphism is linear",
				By(ModulePresheafLinear.Read(presheaf), ends))))
	}),
})}
