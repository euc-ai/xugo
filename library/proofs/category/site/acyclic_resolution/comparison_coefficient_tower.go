package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
)

// coefficientTower applies naturality of the connecting maps to the
// coefficient maps on the two Godement towers.
func coefficientTower(ctx *Script, cocycleMap Fact) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B,D)). " +
			"∀res:(M → D → D). " +
			"∀E:(A → complex_ops(B,H)). " +
			"∀r:(num → M → H → H). " +
			"∀ε:(A → D → H). " +
			"∀F':(A → module_ops(B,G)). " +
			"∀res':(M → G → G). " +
			"∀E':(A → complex_ops(B,N)). " +
			"∀r':(num → M → N → N). " +
			"∀ε':(A → G → N). " +
			"∀φ:(A → D → G). " +
			"∀e:(num → A → H → N). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀s:set(num → set(prod(num,num → prod(I,Z)) → prod(A,prod(Z,H)))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"∀i:I. i ∈ X ⇒ site_point(C,J,P(i),a(i))",
			"module_site_sheaf(R,C,J,F,res)",
			"module_site_sheaf(R,C,J,F',res')",
			"site_resolution(R,C,J,F,res,E,r,ε)",
			"site_resolution(R,C,J,F',res',E',r',ε')",
			"site_resolution_map(R,C,F,res,E,r,ε,F',res',E',r',ε',φ,e)",
			"U ∈ C.objects",
			"s ∈ cohomology(«GZ»(n+1),0)",
		},
		Conclusion: "cohomology_map(«FPrime»,«MF»,n+1,«tower»(n,0,s)) = " +
			"«targetTower»(n,0,cohomology_map(«KPrime»(n+1),«MZ»(n+1),0,s))",
		Abbrev: Abbrev{
			{Name: "ZPrime", Text: "λj:num. λW:A. restrict_module(complex_module(E'(W),j),cocycles(E'(W),j))"},
			{Name: "FPrime", Text: "godement_complex(R,C,X,P,a,F',res',U)"},
			{Name: "GPrime", Text: "λj:num. godement_complex(R,C,X,P,a,«complexTerm'»(j),r'(j),U)"},
			{Name: "KPrime", Text: "λj:num. godement_complex(R,C,X,P,a,«ZPrime»(j),r'(j),U)"},
			{Name: "IPrime", Text: "λj m:num. " +
				"    godement_complex_map(R,C,X,P,a,«complexTerm'»(j),r'(j),U,λW:A. λv:N. v)"},
			{Name: "PPrime", Text: "λj m:num. " +
				"    godement_complex_map(R,C,X,P,a,«ZPrime»(j+1),r'(j+1),U,λW:A. E'(W).d(j))"},
			{Name: "APrime", Text: "λm:num. godement_complex_map(R,C,X,P,a,«complexTerm'»(0),r'(0),U,ε')"},
			{Name: "MF", Text: "λm:num. godement_complex_map(R,C,X,P,a,F',res',U,φ)"},
			{Name: "ME", Text: "λj m:num. godement_complex_map(R,C,X,P,a,«complexTerm'»(j),r'(j),U,e(j))"},
			{Name: "MZ", Text: "λj m:num. godement_complex_map(R,C,X,P,a,«ZPrime»(j),r'(j),U,e(j))"},
			{Name: "tower", Text: "coconnecting_tower( " +
				"    «GF»,«GZ»,«GE»,«resInclusion»,«resProjection»,«resUnit»)"},
			{Name: "targetTower", Text: "coconnecting_tower( " +
				"    «FPrime»,«KPrime»,«GPrime»,«IPrime»,«PPrime»,«APrime»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D],
		E *Arrow[A, ComplexOps[B, H]], r *Expr[Fun3[Nat, M, H, H]], ε *Arrow2[A, D, H],
		Fp *Arrow[A, ModuleOps[B, G]], resp *Arrow2[M, G, G],
		Ep *Arrow[A, ComplexOps[B, N]], rp *Expr[Fun3[Nat, M, N, N]], εp *Arrow2[A, G, N],
		φ *Arrow2[A, D, G], e *Expr[Fun3[Nat, A, H, N]], U *Expr[A], n *Expr[Nat],
		s *Expr[Set[resolutionGodementCochain[H]]],
		cover, points, sheaf, sheafPrime, resolved, resolvedPrime, mapped, object, class Fact,
	) {
		type sourceTerm = resolutionGodementCochain[H]
		type targetTerm = resolutionGodementCochain[N]
		type sourceFoot = resolutionGodementCochain[D]
		type targetFoot = resolutionGodementCochain[G]
		Fmap := ResolutionMapOverSheafMap.Read(mapped).AsFact()
		Emap := ResolutionMapComplexMap.Read(mapped).AsFact()
		aug := ResolutionMapAugmentation.Read(mapped).AsFact()
		src := site.ResolutionComplex.Read(resolved).AsFact()
		dst := site.ResolutionComplex.Read(resolvedPrime).AsFact()
		rows := b.Conjuncts(
			GroupPremises(cover, sheaf, resolved, ResolutionKernelRows.At(R, C, J, F, res, E, r, ε)),
			"the ordinary source rows are short exact",
			"the source augmentation row is short exact")
		rowsPrime := b.Conjuncts(
			GroupPremises(
				cover, sheafPrime, resolvedPrime, ResolutionKernelRows.At(R, C, J, Fp, resp, Ep, rp, εp)),
			"the ordinary target rows are short exact",
			"the target augmentation row is short exact")
		source := b.Conjuncts(
			GroupPremises(cover, points, sheaf, resolved, object,
				ResolutionGodementRows.At(R, C, J, X, P, a, F, res, E, r, ε, U)),
			"the ordinary Godement rows of the source are short exact",
			"the Godement foot of the source is short exact")
		target := b.Conjuncts(
			GroupPremises(cover, points, sheafPrime, resolvedPrime, object,
				ResolutionGodementRows.At(R, C, J, X, P, a, Fp, resp, Ep, rp, εp, U)),
			"the ordinary Godement rows of the target are short exact",
			"the Godement foot of the target is short exact")
		presheaf := site.ModuleSheafPresheaf.Read(sheaf)
		presheafPrime := site.ModuleSheafPresheaf.Read(sheafPrime)
		footMap := b.Have(
			"the coefficient map gives a cochain map of the two feet",
			"cochain_map(R,«GF»,«FPrime»,«MF»)",
			By(
				cover,
				points,
				presheaf,
				presheafPrime,
				Fmap,
				object,
				godement_coefficients.GodementCoefficientMap.At(R, C, J, X, P, a, F, res, Fp, resp, φ, U)))
		termMaps := b.Have(
			"the coefficient maps give cochain maps on the resolution terms",
			"∀j:num. cochain_map(R,«GE»(j),«GPrime»(j),«ME»(j))",
			Derive(func(d *Argument) {
				j := d.FixAs[Nat]("j")
				row, rowPrime := d.Simplified(rows[0].At(j)), d.Simplified(rowsPrime[0].At(j))
				d.Show(
					"apply the coefficient cochain-map law to each term sheaf",
					By(
						cover,
						points,
						object,
						site.SheafComplexMapTermMap.Read(Emap).AsFact().At(j),
						site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(row)),
						site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(rowPrime)),
						godement_coefficients.GodementCoefficientMap.At(R, C, J, X, P, a,
							d.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(j)"), d.TermAs[Fun2[M, H, H]]("r(j)"),
							d.TermAs[Fun[A, ModuleOps[B, N]]]("«complexTerm'»(j)"), d.TermAs[Fun2[M, N, N]]("r'(j)"),
							d.TermAs[Fun2[A, H, N]]("e(j)"), U)))
			}))
		cycleMaps := b.Have(
			"the coefficient maps give cochain maps on the cocycle sheaves",
			"∀j:num. cochain_map(R,«GZ»(j),«KPrime»(j),«MZ»(j))",
			Derive(func(d *Argument) {
				j := d.FixAs[Nat]("j")
				row, rowPrime := d.Simplified(rows[0].At(j)), d.Simplified(rowsPrime[0].At(j))
				d.Show(
					"apply the coefficient cochain-map law to each cocycle sheaf",
					By(
						cover,
						points,
						object,
						src,
						dst,
						Emap,
						cocycleMap.At(R, C, J, E, r, Ep, rp, e, j),
						site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(row)),
						site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(rowPrime)),
						godement_coefficients.GodementCoefficientMap.At(R, C, J, X, P, a,
							d.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(j)"), d.TermAs[Fun2[M, H, H]]("r(j)"),
							d.TermAs[Fun[A, ModuleOps[B, N]]]("«ZPrime»(j)"), d.TermAs[Fun2[M, N, N]]("r'(j)"),
							d.TermAs[Fun2[A, H, N]]("e(j)"), U)))
			}))
		inclusions := b.Have(
			"the coefficient cochain maps commute with the cocycle inclusions",
			Statement{
				Binders:    "∀j m:num. ∀x:(num → set(prod(num,num → prod(I,Z)) → prod(A,prod(Z,H)))).",
				Hypotheses: []string{"0 < j", "x ∈ «GZ»(j).terms(m)"},
				Conclusion: "«ME»(j,m,«resInclusion»(j,m,x)) = «IPrime»(j,m,«MZ»(j,m,x))",
			},
			Derive(func(d *Argument) {
				j, m := d.FixAs[Nat]("j"), d.FixAs[Nat]("m")
				x := d.FixAs[sourceTerm]("x")
				in := d.Assume()
				row, rowPrime := d.Simplified(rows[0].At(j)), d.Simplified(rowsPrime[0].At(j))
				rj, rpj := d.TermAs[Fun2[M, H, H]]("r(j)"), d.TermAs[Fun2[M, N, N]]("r'(j)")
				ej := d.TermAs[Fun2[A, H, N]]("e(j)")
				d.Show(
					"the square of coefficient inclusions commutes on supported cochains",
					By(
						cover,
						points,
						object,
						in,
						src,
						dst,
						Emap,
						cocycleMap.At(R, C, J, E, r, Ep, rp, e, j),
						site.SheafComplexMapTermMap.Read(Emap).AsFact().At(j),
						site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(row)),
						site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(row)),
						site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(rowPrime)),
						site.ModuleSheafPresheaf.Read(site.ShortExactSubSheaf.Read(rowPrime)),
						site.ShortExactInclusion.Read(row),
						site.ShortExactInclusion.Read(rowPrime),
						godement_coefficients.GodementCoefficientSquare.At(R, C, X, P, a,
							d.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(j)"), rj,
							d.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(j)"), rj,
							d.TermAs[Fun[A, ModuleOps[B, N]]]("«ZPrime»(j)"), rpj,
							d.TermAs[Fun[A, ModuleOps[B, N]]]("«complexTerm'»(j)"), rpj,
							d.TermAs[Fun2[A, H, H]]("λW:A. λv:H. v"), ej, ej,
							d.TermAs[Fun2[A, N, N]]("λW:A. λv:N. v"), J, U, m, x)))
			}))
		projections := b.Have(
			"the coefficient cochain maps commute with the differentials to the cocycle sheaves",
			Statement{
				Binders:    "∀j m:num. ∀x:(num → set(prod(num,num → prod(I,Z)) → prod(A,prod(Z,H)))).",
				Hypotheses: []string{"x ∈ «GE»(j).terms(m)"},
				Conclusion: "«MZ»(j+1,m,«resProjection»(j,m,x)) = «PPrime»(j,m,«ME»(j,m,x))",
			},
			Derive(func(d *Argument) {
				j, m := d.FixAs[Nat]("j"), d.FixAs[Nat]("m")
				x := d.FixAs[sourceTerm]("x")
				in := d.Assume()
				next := d.TermAs[Nat]("j+1")
				row, rowPrime := d.Simplified(rows[0].At(j)), d.Simplified(rowsPrime[0].At(j))
				square := d.Have(
					"the resolution differential commutes with the map on sections",
					Statement{
						Binders:    "∀W:A. ∀y:H.",
						Hypotheses: []string{"W ∈ C.objects", "y ∈ «complexTerm»(j,W).carrier"},
						Conclusion: "e(j+1,W,E(W).d(j,y)) = E'(W).d(j,e(j,W,y))",
					},
					Derive(func(p *Argument) {
						W, y := p.FixAs[A]("W"), p.FixAs[H]("y")
						given := p.Assume()
						cochain := p.Have(
							"the resolution map over W is a cochain map",
							"cochain_map(R,E(W),E'(W),λl:num. e(l,W))",
							By(given, site.SheafComplexMapCochainMap.Read(Emap).AsFact().At(W)))
						p.Show(
							"apply the cochain-map square to the given section",
							By(
								given,
								chain_complex.ComplexModuleDef.At(E.Apply(W), j),
								module_record.ModCarrierDef,
								cochain_complex.CochainMapSquare.Read(cochain).AsFact().At(j, y)))
					}))
				d.Show(
					"the square of outgoing coefficient differentials commutes on supported cochains",
					By(
						cover,
						points,
						object,
						in,
						square,
						src,
						dst,
						Emap,
						cocycleMap.At(R, C, J, E, r, Ep, rp, e, next),
						site.SheafComplexMapTermMap.Read(Emap).AsFact().At(j),
						site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(row)),
						site.ModuleSheafPresheaf.Read(site.ShortExactQuotientSheaf.Read(row)),
						site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(rowPrime)),
						site.ModuleSheafPresheaf.Read(site.ShortExactQuotientSheaf.Read(rowPrime)),
						site.ShortExactProjection.Read(row),
						site.ShortExactProjection.Read(rowPrime),
						godement_coefficients.GodementCoefficientSquare.At(R, C, X, P, a,
							d.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(j)"), d.TermAs[Fun2[M, H, H]]("r(j)"),
							d.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(j+1)"), d.TermAs[Fun2[M, H, H]]("r(j+1)"),
							d.TermAs[Fun[A, ModuleOps[B, N]]]("«complexTerm'»(j)"), d.TermAs[Fun2[M, N, N]]("r'(j)"),
							d.TermAs[Fun[A, ModuleOps[B, N]]]("«ZPrime»(j+1)"), d.TermAs[Fun2[M, N, N]]("r'(j+1)"),
							d.TermAs[Fun2[A, H, H]]("λW:A. E(W).d(j)"), d.TermAs[Fun2[A, H, N]]("e(j)"),
							d.TermAs[Fun2[A, H, N]]("e(j+1)"), d.TermAs[Fun2[A, N, N]]("λW:A. E'(W).d(j)"), J, U, m, x)))
			}))
		augmentation := b.Have(
			"the coefficient cochain maps commute with the augmented rows",
			Statement{
				Binders:    "∀m:num. ∀x:(num → set(prod(num,num → prod(I,Z)) → prod(A,prod(Z,D)))).",
				Hypotheses: []string{"x ∈ «GF».terms(m)"},
				Conclusion: "«ME»(0,m,«resUnit»(m,x)) = «APrime»(m,«MF»(m,x))",
			},
			Derive(func(d *Argument) {
				m := d.FixAs[Nat]("m")
				x := d.FixAs[sourceFoot]("x")
				in := d.Assume()
				d.Show(
					"the square of coefficient augmentations commutes on supported cochains",
					By(
						cover,
						points,
						object,
						in,
						aug,
						Fmap,
						presheaf,
						presheafPrime,
						site.SheafComplexMapTermMap.Read(Emap).AsFact().At(d.TermAs[Nat]("0")),
						site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(rows[1])),
						site.ModuleSheafPresheaf.Read(site.ShortExactSheaf.Read(rowsPrime[1])),
						site.ShortExactInclusion.Read(rows[1]),
						site.ShortExactInclusion.Read(rowsPrime[1]),
						godement_coefficients.GodementCoefficientSquare.At(R, C, X, P, a,
							F, res, d.TermAs[Fun[A, ModuleOps[B, H]]]("«complexTerm»(0)"), d.TermAs[Fun2[M, H, H]]("r(0)"),
							Fp, resp, d.TermAs[Fun[A, ModuleOps[B, N]]]("«complexTerm'»(0)"), d.TermAs[Fun2[M, N, N]]("r'(0)"),
							ε, φ, d.TermAs[Fun2[A, H, N]]("e(0)"), εp, J, U, m, x)))
			}))
		towerMap := b.Have(
			"the coefficient maps give a morphism of the Godement towers",
			"cochain_tower_map(R, "+
				"    «GF», "+
				"    «GZ», "+
				"    «GE», "+
				"    «resInclusion», "+
				"    «resProjection», "+
				"    «resUnit», "+
				"    «FPrime», "+
				"    «KPrime», "+
				"    «GPrime», "+
				"    «IPrime», "+
				"    «PPrime», "+
				"    «APrime», "+
				"    «MF», "+
				"    «MZ», "+
				"    «ME»)",
			Simp(Fwd(cohomology_long_exact.CochainTowerMapDef)),
			By(footMap, cycleMaps, termMaps, inclusions, projections, augmentation))
		b.Show(
			"the connecting towers commute with the coefficient cochain maps",
			By(
				source[0],
				source[1],
				target[0],
				target[1],
				class,
				cohomology_long_exact.CoconnectingTowerNaturality.Read(towerMap).At(n, s)))
	})
}
