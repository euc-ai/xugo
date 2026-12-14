package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
)

// restrictionTower commutes restriction with the connecting maps of the
// two Godement towers for one resolution.
func restrictionTower(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → Z → bool). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀ε:(A → D → H). " +
			"∀g:M. " +
			"∀n:num. " +
			"∀s:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀i:I. i ∈ X ⇒ site_point(C, J, P(i), a(i))",
			"module_site_sheaf(R, C, J, F, res)",
			"site_resolution(R, C, J, F, res, E, r, ε)",
			"g ∈ C.morphisms",
			"s ∈ cohomology(«ZAt»(C.target(g), n + 1), 0)",
		},
		Conclusion: "cohomology_map(«FAt»(C.source(g)), " +
			"    «FR», " +
			"    n + 1, " +
			"    «towerOver»(C.target(g), n, 0, s)) = " +
			"«towerOver»(C.source(g), n, 0, cohomology_map(«ZAt»(C.source(g), n + 1), «ZR»(n + 1), 0, s))",
		Abbrev: Abbrev{
			{Name: "FAt", Text: "godement_complex(R,C,X,P,a,F,res)"},
			{Name: "EAt", Text: "λW:A. λj:num. godement_complex(R,C,X,P,a,«complexTerm»(j),r(j),W)"},
			{Name: "ZAt", Text: "λW:A. λj:num. godement_complex(R,C,X,P,a,«resCycles»(j),r(j),W)"},
			{Name: "IAt", Text: "λW:A. λj m:num. " +
				"    godement_complex_map(R,C,X,P,a,«complexTerm»(j),r(j),W,λT:A. λv:H. v)"},
			{Name: "PAt", Text: "λW:A. λj m:num. " +
				"    godement_complex_map(R,C,X,P,a,«resCycles»(j+1),r(j+1),W,λT:A. E(T).d(j))"},
			{Name: "AAt", Text: "λW:A. λm:num. godement_complex_map(R,C,X,P,a,«complexTerm»(0),r(0),W,ε)"},
			{Name: "FR", Text: "λm:num. " +
				"λv:(num → set(prod(num,num → prod(I,Z)) → prod(A,prod(Z,D)))). " +
				"λq:num. " +
				"    godement_restriction(R,C,X,P,a,F,res,q,g,v(q))"},
			{Name: "ER", Text: "λj m:num. " +
				"λv:(num → set(prod(num,num → prod(I,Z)) → prod(A,prod(Z,H)))). " +
				"λq:num. " +
				"    godement_restriction(R,C,X,P,a,«complexTerm»(j),r(j),q,g,v(q))"},
			{Name: "ZR", Text: "λj m:num. " +
				"λv:(num → set(prod(num,num → prod(I,Z)) → prod(A,prod(Z,H)))). " +
				"λq:num. " +
				"    godement_restriction(R,C,X,P,a,«resCycles»(j),r(j),q,g,v(q))"},
			{Name: "towerOver", Text: "λW:A. " +
				"    coconnecting_tower(«FAt»(W),«ZAt»(W),«EAt»(W),«IAt»(W),«PAt»(W),«AAt»(W))"},
		},
	},
		func(
			b *Argument,
			R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
			X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
			E *Arrow[A, ComplexOps[B, H]], r *Expr[Fun3[Nat, M, H, H]], ε *Arrow2[A, D, H],
			g *Expr[M], n *Expr[Nat], s *Expr[Set[resolutionGodementCochain[H]]],
			cover, points, sheaf, resolved, arrow, class Fact,
		) {
			type term = resolutionGodementCochain[H]
			type foot = resolutionGodementCochain[D]
			U, V := b.TermAs[A]("C.target(g)"), b.TermAs[A]("C.source(g)")
			ends := b.Have(
				"the two ends of the morphism are objects",
				"C.source(g) ∈ C.objects ∧ C.target(g) ∈ C.objects",
				By(arrow, category.MorphismEnds.Read(site.CoverageCategory.Read(cover)).AsFact().At(g)))
			rows := b.Conjuncts(
				GroupPremises(cover, sheaf, resolved, ResolutionKernelRows.At(R, C, J, F, res, E, r, ε)),
				"successive cocycle sheaves form short exact rows",
				"the augmentation provides the first short exact row")
			towerRows := func(W *Expr[A]) Fact {
				return GroupPremises(
					cover,
					points,
					sheaf,
					resolved,
					ends,
					ResolutionGodementRows.At(R, C, J, X, P, a, F, res, E, r, ε, W))
			}
			source := b.Conjuncts(
				towerRows(U),
				"the ordinary Godement rows over the target",
				"the Godement foot over the target")
			target := b.Conjuncts(
				towerRows(V),
				"the ordinary Godement rows over the source",
				"the Godement foot over the source")
			FMap := b.Have(
				"restriction gives a cochain map of the two feet",
				"cochain_map(R, «FAt»(C.target(g)), «FAt»(C.source(g)), «FR»)",
				By(
					cover,
					points,
					site.ModuleSheafPresheaf.Read(sheaf),
					arrow,
					godement_complex.GodementRestrictionCochainMap.At(R, C, J, X, P, a, F, res, g)))
			termMaps := b.Have(
				"restriction gives cochain maps for all resolution terms",
				"∀j:num. cochain_map(R, «EAt»(C.target(g), j), «EAt»(C.source(g), j), «ER»(j))",
				Derive(func(d *Argument) {
					j := d.FixAs[Nat]("j")
					row := d.Simplified(rows[0].At(j))
					presheaf := site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(row))
					d.Show(
						"apply Godement restriction to the term sheaf",
						By(
							cover,
							points,
							presheaf,
							arrow,
							godement_complex.GodementRestrictionCochainMap.At(R, C, J, X, P, a,
								d.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(j)"), d.TermAs[Fun2[M, H, H]]("r(j)"), g)))
				}))
			cycleMaps := b.Have(
				"restriction gives cochain maps for all cocycle terms",
				"∀j:num. cochain_map(R, «ZAt»(C.target(g), j), «ZAt»(C.source(g), j), «ZR»(j))",
				Derive(func(d *Argument) {
					j := d.FixAs[Nat]("j")
					row := d.Simplified(rows[0].At(j))
					presheaf := site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(row))
					d.Show(
						"apply Godement restriction to the cocycle sheaf",
						By(
							cover,
							points,
							presheaf,
							arrow,
							godement_complex.GodementRestrictionCochainMap.At(R, C, J, X, P, a,
								d.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(j)"), d.TermAs[Fun2[M, H, H]]("r(j)"), g)))
				}))
			inclusions := b.Have(
				"restriction commutes with the inclusions of cocycles",
				Statement{
					Binders:    "∀j m:num. ∀x:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H)))).",
					Hypotheses: []string{"0 < j", "x ∈ «ZAt»(C.target(g), j).terms(m)"},
					Conclusion: "«ER»(j, m, «IAt»(C.target(g), j, m, x)) = «IAt»(C.source(g), j, m, «ZR»(j, m, x))",
				},
				Derive(func(d *Argument) {
					j, m := d.FixAs[Nat]("j"), d.FixAs[Nat]("m")
					x := d.FixAs[term]("x")
					in := d.Assume()
					row := d.Simplified(rows[0].At(j))
					Z, E :=
						d.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(j)"),
						d.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(j)")
					rj := d.TermAs[Fun2[M, H, H]]("r(j)")
					d.Show(
						"the coefficient inclusion commutes with restriction",
						By(
							cover,
							points,
							arrow,
							in,
							site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(row)),
							site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(row)),
							site.ShortExactInclusion.Read(row),
							At(godement_coefficients.GodementCoefficientRestriction, R, C, X, P, a, Z, rj, E, rj,
								d.TermAs[Fun2[A, H, H]]("λW:A. λv:H. v"), J, g, m, x)))
				}))
			projections := b.Have(
				"restriction commutes with the differentials to the cocycle sheaves",
				Statement{
					Binders:    "∀j m:num. ∀x:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H)))).",
					Hypotheses: []string{"x ∈ «EAt»(C.target(g), j).terms(m)"},
					Conclusion: "«ZR»(j + 1, m, «PAt»(C.target(g), j, m, x)) = «PAt»(C.source(g), j, m, «ER»(j, m, x))",
				},
				Derive(func(d *Argument) {
					j, m := d.FixAs[Nat]("j"), d.FixAs[Nat]("m")
					x := d.FixAs[term]("x")
					in := d.Assume()
					row := d.Simplified(rows[0].At(j))
					d.Show(
						"the coefficient differential commutes with restriction",
						By(
							cover,
							points,
							arrow,
							in,
							site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(row)),
							site.ModuleSheafPresheaf.Read(site.ShortExactQuotientSheaf.Read(row)),
							site.ShortExactProjection.Read(row),
							At(godement_coefficients.GodementCoefficientRestriction, R, C, X, P, a,
								d.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(j)"), d.TermAs[Fun2[M, H, H]]("r(j)"),
								d.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(j + 1)"), d.TermAs[Fun2[M, H, H]]("r(j + 1)"),
								d.TermAs[Fun2[A, H, H]]("λW:A. E(W).d(j)"), J, g, m, x)))
				}))
			augmentation := b.Have(
				"restriction commutes with the augmentation",
				Statement{
					Binders:    "∀m:num. ∀x:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
					Hypotheses: []string{"x ∈ «FAt»(C.target(g)).terms(m)"},
					Conclusion: "«ER»(0, m, «AAt»(C.target(g), m, x)) = «AAt»(C.source(g), m, «FR»(m, x))",
				},
				Derive(func(d *Argument) {
					m := d.FixAs[Nat]("m")
					x := d.FixAs[foot]("x")
					d.Show(
						"the coefficient augmentation commutes with restriction",
						By(
							cover,
							points,
							arrow,
							d.Assume(),
							site.ModuleSheafPresheaf.Read(sheaf),
							site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(rows[1])),
							site.ShortExactInclusion.Read(rows[1]),
							At(godement_coefficients.GodementCoefficientRestriction, R, C, X, P, a, F, res,
								d.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(0)"),
								d.TermAs[Fun2[M, H, H]]("r(0)"), ε, J, g, m, x)))
				}))
			towerMap := b.Have(
				"restriction gives a morphism of the Godement towers",
				"cochain_tower_map(R, "+
					"    «FAt»(C.target(g)), "+
					"    «ZAt»(C.target(g)), "+
					"    «EAt»(C.target(g)), "+
					"    «IAt»(C.target(g)), "+
					"    «PAt»(C.target(g)), "+
					"    «AAt»(C.target(g)), "+
					"    «FAt»(C.source(g)), "+
					"    «ZAt»(C.source(g)), "+
					"    «EAt»(C.source(g)), "+
					"    «IAt»(C.source(g)), "+
					"    «PAt»(C.source(g)), "+
					"    «AAt»(C.source(g)), "+
					"    «FR», "+
					"    «ZR», "+
					"    «ER»)",
				Simp(Fwd(cohomology_long_exact.CochainTowerMapDef)),
				By(FMap, cycleMaps, termMaps, inclusions, projections, augmentation))
			b.Show(
				"the connecting towers commute with the restriction maps",
				By(
					source[0],
					source[1],
					target[0],
					target[1],
					class,
					cohomology_long_exact.CoconnectingTowerNaturality.Read(towerMap).At(n, s)))
		})
}
