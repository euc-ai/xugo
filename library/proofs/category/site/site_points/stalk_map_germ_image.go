// stalk_map_germ_image.go — at a point, the map of stalks a map of
// presheaves of modules induces carries the germ of a section to the germ
// of its image.

package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteStalkMapGermImage — at a point of a site, read through its filtering
// copresheaf, a map of presheaves of modules φ from F to G carries a section
// s over V to a section φ(V, s), and the induced map of stalks carries the
// germ of s at a lift z of the point to the germ of φ(V, s) at z.
var SiteStalkMapGermImage = siteStalkMapGermImageThm{family.Add(registry.ProofEntry{
	Name: "SiteStalkMapGermImage",
	Key:  "prop_23926941330dde9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀V:A. " +
			"∀z:Z. " +
			"∀s:D.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"V ∈ C.objects",
			"z ∈ P(V)",
			"s ∈ F(V).carrier",
		},
		Conclusion: "φ(V, s) ∈ G(V).carrier ∧ " +
			"site_stalk_map(C, " +
			"    P, " +
			"    a, " +
			"    λW:A. G(W).carrier, " +
			"    res', " +
			"    φ, " +
			"    site_germ(C, P, a, λW:A. F(W).carrier, res, V, z, s)) = " +
			"site_germ(C, P, a, λW:A. G(W).carrier, res', V, z, φ(V, s))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resʹ *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		V *Expr[A],
		z *Expr[Z],
		s *Expr[D],
		filtering, source, target, maps, object, lift, section Fact,
	) {
		laws := b.Have(
			"the induced stalk map acts on germ representatives",
			Statement{
				Binders: "∀W:A. ∀x:Z. ∀u:D.",
				Hypotheses: []string{
					"W ∈ C.objects",
					"x ∈ P(W)",
					"u ∈ F(W).carrier",
				},
				Conclusion: "site_stalk_map(C, " +
					"    P, " +
					"    a, " +
					"    λT:A. G(T).carrier, " +
					"    res', " +
					"    φ, " +
					"    site_germ(C, P, a, λT:A. F(T).carrier, res, W, x, u)) = " +
					"site_germ(C, P, a, λT:A. G(T).carrier, res', W, x, φ(W, u))",
			},
			By(filtering, source, target, maps, StalkModule.At[B, A, M, Z, D, E](R, C, P, a, F, res)))
		image := b.Have(
			"the image of the section is a section",
			"φ(V, s) ∈ G(V).carrier",
			By(maps, object, section, At(site.SiteSheafMapSections, R, C, F, res, G, resʹ, φ, V, s)))
		b.Show(
			"compute the image germ using the image of the given section",
			By(image, object, lift, section, laws.At(V, z, s)))
	}),
})}
