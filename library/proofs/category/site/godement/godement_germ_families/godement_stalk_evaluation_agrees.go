package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// godementStalkEvaluationAgrees — two germ families with the same germ at a
// point have the same values at the lifts that represent it.
var godementStalkEvaluationAgrees = godementStalkEvaluationAgreesThm{family.Add(registry.ProofEntry{
	Name: "godementStalkEvaluationAgrees",
	Key:  "prop_352d521b63c020b8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀i:I. " +
			"∀U V:A. " +
			"∀x y:Z. " +
			"∀s t:(prod(I, Z) → set(prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"module_site_presheaf(R, C, F, res)",
			"i ∈ X",
			"U ∈ C.objects",
			"V ∈ C.objects",
			"x ∈ P(i, U)",
			"y ∈ P(i, V)",
			"s ∈ «germFamilies»(U).carrier",
			"t ∈ «germFamilies»(V).carrier",
			"«pointGerm»(U, x, s) = «pointGerm»(V, y, t)",
		},
		Conclusion: "s((i, x)) = t((i, y))",
		Abbrev: Abbrev{
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "pointGerm", Text: "site_germ(C, " +
				"    P(i), " +
				"    a(i), " +
				"    λW:A. «germFamilies»(W).carrier, " +
				"    «germRestriction»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		i *Expr[I],
		U, V *Expr[A],
		x, y *Expr[Z],
		s, t *Expr[germFamily],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the original module presheaf",
			"the selected point index",
			"the first object",
			"the second object",
			"the first lift",
			"the second lift",
			"the first family",
			"the second family",
			"the equal germs")
		point := b.Have(
			"the selected point index defines a point of the site",
			"site_point(C,J,P(i),a(i))",
			By(h[1], h[3]))
		presheaf := b.Have(
			"the families of germs form a module presheaf",
			"module_site_presheaf(R,C,«germFamilies»,«germRestriction»)",
			By(
				h[0],
				h[1],
				h[2],
				site.CoverageDef.At(C, J),
				At(GodementFamiliesPresheaf, R, C, J, X, P, a, F, res)))
		pointP := b.TermAs[Fun[A, Set[Z]]]("P(i)")
		pointA := b.TermAs[Fun2[M, Z, Z]]("a(i)")
		families := b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«germFamilies»")
		restrict := b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»")
		germEq := b.Have(
			"germs of families agree on a common pointed refinement",
			Statement{
				Binders: "∀U V:A. ∀x y:Z. ∀s t:(prod(I, Z) → set(prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"V ∈ C.objects",
					"x ∈ P(i, U)",
					"y ∈ P(i, V)",
					"s ∈ «germFamilies»(U).carrier",
					"t ∈ «germFamilies»(V).carrier",
				},
				Conclusion: "«pointGerm»(U, x, s) = «pointGerm»(V, y, t) ⇔ " +
					"∃g h:M. ∃z:Z. " +
					"    site_point_span(C, P(i), a(i), U, x, V, y, g, h, z) ∧ " +
					"    «germRestriction»(g, s) = «germRestriction»(h, t)",
			},
			By(
				site_points.SitePointFiltering.Read(point),
				presheaf,
				site_points.StalkModule.At[B, A, M, Z, germFamily, germFamily](
					R, C, pointP, pointA, families, restrict)))
		_, _, _, span := b.Obtain3As[M, M, Z](
			"take a pointed refinement on which the two families agree",
			"∃g k:M. ∃z:Z. "+
				"    site_point_span(C,P(i),a(i),U,x,V,y,g,k,z) ∧ «germRestriction»(g,s)=«germRestriction»(k,t)",
			By(h[4], h[5], h[6], h[7], h[8], h[9], h[10], germEq.At(U, V, x, y, s, t)))
		spanData := b.Have(
			"unpack the span's two arrows and its common lift",
			"site_point_span(C,P(i),a(i),U,x,V,y,g,k,z)",
			By(span))
		legs := b.Conjuncts(
			b.Unfolded(spanData, site_points.SitePointSpanDef),
			"the left arrow",
			"the right arrow",
			"their common source",
			"the first target",
			"the second target",
			"the common lift",
			"the left lift is the push-forward",
			"the right lift is the push-forward")
		atLeft := b.Have(
			"the common lift is active over the left source",
			"(i,z)∈godement_lifts(X, P, C.source(g))",
			BySets(h[3], legs[5], godement_trees.GodementLiftsDef, pairs.Fst, pairs.Snd))
		atRight := b.Have(
			"the same lift is active over the right source",
			"(i,z)∈godement_lifts(X, P, C.source(k))",
			By(Normalized, legs[2], atLeft))
		left := b.Have(
			"the left restricted family evaluated at the common lift reads the original value",
			"«germRestriction»(g,s,(i,z))=s((i,x))",
			Simp(
				Fwd(GodementSheafRestrictionDef),
				Fwd(pointed_presheaf.CopresheafPullbackDef),
				Fwd(atLeft),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(legs[6])),
			Basic())
		right := b.Have(
			"the right restricted family evaluated at the common lift reads the original value",
			"«germRestriction»(k,t,(i,z))=t((i,y))",
			Simp(
				Fwd(GodementSheafRestrictionDef),
				Fwd(pointed_presheaf.CopresheafPullbackDef),
				Fwd(atRight),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(legs[7])),
			Basic())
		equal := b.Have(
			"the restrictions are equal as families",
			"«germRestriction»(g,s)=«germRestriction»(k,t)",
			By(span))
		at := b.Have(
			"the restrictions have equal values at the common lift",
			"«germRestriction»(g,s,(i,z))=«germRestriction»(k,t,(i,z))",
			equal.CongrArg(b.Term("λr:(prod(I,Z)→set(prod(A,prod(Z,D)))). r((i,z))")),
			Basic())
		b.Show(
			"the values at the two original lifts are equal",
			By(left, right, at))
	}),
})}
