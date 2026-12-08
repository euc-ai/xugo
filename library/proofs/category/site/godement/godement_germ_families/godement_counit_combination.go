package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// godementCounitGermCombination — evaluation at a lift of the point reads a
// linear relation between germs of germ families as the same relation between
// their values at that lift.
var godementCounitGermCombination = godementCounitGermCombinationThm{family.Add(registry.ProofEntry{
	Name: "godementCounitGermCombination",
	Key:  "prop_c75589917f5815c9",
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
			"∀U V W:A. " +
			"∀x y w:Z. " +
			"∀u v:B. " +
			"∀s t r:(prod(I, Z) → set(prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"module_site_presheaf(R, C, F, res)",
			"i ∈ X",
			"U ∈ C.objects",
			"V ∈ C.objects",
			"W ∈ C.objects",
			"x ∈ P(i, U)",
			"y ∈ P(i, V)",
			"w ∈ P(i, W)",
			"u ∈ R.carrier",
			"v ∈ R.carrier",
			"s ∈ «germFamilies»(U).carrier",
			"t ∈ «germFamilies»(V).carrier",
			"r ∈ «germFamilies»(W).carrier",
			"«pointGerm»(i, W, w, r) = " +
				"«familyStalk».add(«familyStalk».smul(u, «pointGerm»(i, U, x, s)), " +
				"    «familyStalk».smul(v, «pointGerm»(i, V, y, t)))",
		},
		Conclusion: "r((i, w)) = " +
			"«pointStalk».add(«pointStalk».smul(u, s((i, x))), «pointStalk».smul(v, t((i, y))))",
		Abbrev: Abbrev{
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "pointGerm", Text: "λi:I. " +
				"    site_germ(C, P(i), a(i), λV:A. «germFamilies»(V).carrier, «germRestriction»)"},
			{Name: "familyStalk", Text: "site_stalk(C, P(i), a(i), «germFamilies», «germRestriction»)"},
			{Name: "pointStalk", Text: "site_stalk(C, P(i), a(i), F, res)"},
			{Name: "spanSum", Text: "λg:M. λh:M. " +
				"    «germFamilies»(C.source(g)).add( " +
				"        «germFamilies»(C.source(g)).smul(u, «germRestriction»(g, s)), " +
				"        «germFamilies»(C.source(g)).smul(v, «germRestriction»(h, t)))"},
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
		_ *Expr[I],
		U, V, W *Expr[A],
		x, y, w *Expr[Z],
		u, v *Expr[B],
		s, t, r *Expr[germFamily],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the original module presheaf",
			"the point index",
			"the first object",
			"the second object",
			"the third object",
			"the first lift",
			"the second lift",
			"the third lift",
			"the first scalar",
			"the second scalar",
			"the first section",
			"the second section",
			"the result section",
			"the equation of germs")
		point := b.Have(
			"the selected index is a point of the site",
			"site_point(C,J,P(i),a(i))",
			By(h[1], h[3]))
		familyPresheaf := b.Have(
			"families of germs form a module presheaf",
			"module_site_presheaf(R,C,«germFamilies»,«germRestriction»)",
			By(
				h[0],
				h[1],
				h[2],
				site.CoverageDef.At(C, J),
				At(GodementFamiliesPresheaf, R, C, J, X, P, a, F, res)))
		formula := site_points.GermCombinationEquation.At(
			R,
			C,
			J,
			b.TermAs[Fun[A, Set[Z]]]("P(i)"),
			b.TermAs[Fun2[M, Z, Z]]("a(i)"),
			b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«germFamilies»"),
			b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»"),
			U,
			V,
			W,
			x,
			y,
			w,
			u,
			v,
			s,
			t,
			r)
		_, _, _, _, common := b.Obtain4As[M, M, M, Z](
			"choose a common pointed refinement where the families satisfy the combination",
			"∃g h k:M. ∃z:Z. "+
				"    site_point_span(C,P(i),a(i),U,x,V,y,g,h,z) ∧ "+
				"    k∈C.morphisms ∧ "+
				"    C.source(k)=C.source(g) ∧ "+
				"    C.target(k)=W ∧ "+
				"    a(i,k,z)=w ∧ "+
				"    «germRestriction»(k,r)=«spanSum»(g,h)",
			By(append([]any{point, familyPresheaf, formula}, factSliceAsReasons(h[4:])...)...))
		span := b.Have(
			"the first two arrows form a pointed span",
			"site_point_span(C,P(i),a(i),U,x,V,y,g,h,z)",
			By(common))
		legs := b.Conjuncts(
			b.Unfolded(span, site_points.SitePointSpanDef),
			"the left leg",
			"the right leg",
			"the common source",
			"the left target",
			"the right target",
			"the common lift",
			"its left push",
			"its right push")
		active := b.Have(
			"the common lift is a coordinate of the product of germs over the refinement",
			"(i,z)∈godement_lifts(X, P, C.source(g))",
			BySets(h[3], legs[5], godement_trees.GodementLiftsDef, pairs.Fst, pairs.Snd))
		activeH := b.Have(
			"the same coordinate is active over the second source",
			"(i,z)∈godement_lifts(X, P, C.source(h))",
			By(Normalized, active, legs[2]))
		activeK := b.Have(
			"the same coordinate is active over the result source",
			"(i,z)∈godement_lifts(X, P, C.source(k))",
			By(common, active))
		pushK := b.Have(
			"the third arrow pushes the common lift to the result lift",
			"a(i,k,z)=w",
			By(common))
		left := b.Have(
			"evaluate the restricted first family at the common lift",
			"«germRestriction»(g,s,(i,z))=s((i,x))",
			Simp(
				Fwd(GodementSheafRestrictionDef),
				Fwd(pointed_presheaf.CopresheafPullbackDef),
				Fwd(active),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(legs[6])),
			Basic())
		right := b.Have(
			"evaluate the restricted second family at the common lift",
			"«germRestriction»(h,t,(i,z))=t((i,y))",
			Simp(
				Fwd(GodementSheafRestrictionDef),
				Fwd(pointed_presheaf.CopresheafPullbackDef),
				Fwd(activeH),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(legs[7])),
			Basic())
		result := b.Have(
			"evaluate the restricted result family at the common lift",
			"«germRestriction»(k,r,(i,z))=r((i,w))",
			Simp(
				Fwd(GodementSheafRestrictionDef),
				Fwd(pointed_presheaf.CopresheafPullbackDef),
				Fwd(activeK),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(pushK)),
			Basic())
		refEq := b.Have(
			"the restricted result is the combination of the restricted inputs",
			"«germRestriction»(k,r)=«spanSum»(g,h)",
			By(common))
		readEq := b.Have(
			"evaluate the equation of families at the shared lift",
			"«germRestriction»(k,r,(i,z))=«spanSum»(g,h,(i,z))",
			refEq.CongrArg(b.Term("λs:(prod(I,Z)→set(prod(A,prod(Z,D)))). s((i,z))")),
			Basic())
		pointwise := b.Have(
			"product operations at the shared lift give the combination of the two original germs",
			"«spanSum»(g,h,(i,z))=«pointStalk».add(«pointStalk».smul(u,s((i,x))),«pointStalk».smul(v,t( "+
				"            (i,y))))",
			Simp(
				Fwd(GodementSheafDef),
				Fwd(function_module.IndexedProductModuleDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModSmulDef),
				Fwd(active),
				Fwd(pairs.Fst),
				Fwd(left),
				Fwd(right)),
			Basic())
		b.Show(
			"the pointwise combination agrees with the result value",
			By(result, readEq, pointwise))
	}),
})}

func factSliceAsReasons(facts []Fact) []any {
	reasons := make([]any, len(facts))
	for i, f := range facts {
		reasons[i] = f
	}
	return reasons
}
