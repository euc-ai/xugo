package godement_germ_families

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

type familyGerm = Set[Prod[A, Prod[Z, germFamily]]]

// godementStalkCounitLinear — evaluation at the point i is a linear map from
// the stalk of the germ families to the stalk of F.
var godementStalkCounitLinear = godementStalkCounitLinearThm{family.Add(registry.ProofEntry{
	Name: "godementStalkCounitLinear",
	Key:  "prop_97b2ea5b9f495a13",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀i:I.",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"module_site_presheaf(R, C, F, res)",
			"i ∈ X",
		},
		Conclusion: "module_homomorphism(R, «familyStalk», «pointStalk», «evaluate»(i))",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C, X, P, a, F, res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C, X, P, a, F, res)"},
			{Name: "pointGerm", Text: "λi:I. " +
				"    site_germ(C, P(i), a(i), λV:A. «germFamilies»(V).carrier, «germRestriction»)"},
			{Name: "representativeValues", Text: "λi:I. " +
				"λβ:set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))). " +
				"    {r((i, z)):set(prod(A, prod(Z, D))) | " +
				"        V:A, " +
				"        z:Z, " +
				"        r:prod(I, Z) → set(prod(A, prod(Z, D))) | " +
				"        V ∈ C.objects ∧ " +
				"        z ∈ P(i, V) ∧ " +
				"        r ∈ «germFamilies»(V).carrier ∧ " +
				"        «pointGerm»(i, V, z, r) = β}"},
			{Name: "evaluate", Text: "λi:I. λβ:set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))). " +
				"    big_union(«representativeValues»(i, β))"},
			{Name: "familyStalk", Text: "site_stalk(C, P(i), a(i), «germFamilies», «germRestriction»)"},
			{Name: "pointStalk", Text: "site_stalk(C, P(i), a(i), F, res)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the original module presheaf",
			"the index belongs to the point family")
		point := b.Have(
			"the index defines a site point",
			"site_point(C,J,P(i),a(i))",
			By(h[1], h[3]))
		familyPresheaf := b.Have(
			"the families form a module presheaf",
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
		restriction := b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»")
		source := b.Have(
			"the stalk of the families is a module",
			"module_on(R,«familyStalk»)",
			By(
				site_points.SitePointFiltering.Read(point),
				familyPresheaf,
				site_points.StalkModule.At[B, A, M, Z, germFamily, germFamily](
					R, C, pointP, pointA, families, restriction)))
		target := b.Have(
			"the original stalk is a module",
			"module_on(R,«pointStalk»)",
			By(
				site_points.SitePointFiltering.Read(point),
				h[2],
				site_points.StalkModule.At[B, A, M, Z, D, D](R, C, pointP, pointA, F, res)))
		eval := At(godementCounitOnGerm, R, C, J, X, P, a, F, res, i)
		maps := b.Have(
			"the evaluation of a stalk element is an element of the original stalk",
			Statement{
				Binders: "∀γ:set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))).",
				Hypotheses: []string{
					"γ ∈ «familyStalk».carrier",
				},
				Conclusion: "«evaluate»(i, γ) ∈ «pointStalk».carrier",
			},
			Derive(func(c *Argument) {
				gamma := c.FixAs[familyGerm]("γ")
				in := c.Assume()
				W, z, s, valid := c.Obtain3As[A, Z, germFamily](
					"choose a section representing γ",
					"∃V:A. ∃z:Z. ∃s:(prod(I, Z) → set(prod(A, prod(Z, D)))). "+
						"    V ∈ C.objects ∧ z ∈ P(i, V) ∧ s ∈ «germFamilies»(V).carrier ∧ γ = «pointGerm»(i, V, z, s)",
					By(in, site_points.InSiteStalk.At(C, pointP, pointA, families, restriction, gamma)))
				data := c.Conjuncts(
					valid,
					"the representative object",
					"the representative lift",
					"the representative section",
					"the germ equality")
				active := c.Have(
					"the lift of the representative is a coordinate of its family",
					"(i,z)∈godement_lifts(X, P, V)",
					BySets(
						h[3],
						data[1],
						godement_trees.GodementLiftsDef.At(X, P, W),
						pairs.Fst.At(i, z),
						pairs.Snd.At(i, z)))
				coords := c.Have(
					"every active coordinate belongs to its stalk",
					"∀q:prod(I,Z). q∈godement_lifts(X, P, V) ⇒ s(q)∈«germFactors»(q).carrier",
					By(valid, At(GodementFamilyMembership, C, X, P, a, F, res, W, s)))
				at := c.Simplified(GroupPremises(active, coords.At(c.TermAs[pointLift]("(i,z)"))), Fwd(pairs.Fst))
				coordinate := c.Have(
					"the lift therefore reads an element of the original stalk",
					"s((i,z))∈«pointStalk».carrier",
					By(at))
				value := c.Have(
					"evaluation of the represented germ gives the active coordinate",
					"«evaluate»(i,«pointGerm»(i,V,z,s))=s((i,z))",
					By(h[0], h[1], h[2], h[3], data[0], data[1], data[2], eval.At(W, z, s)))
				c.Show(
					"evaluation on a representative reads this valid coordinate",
					Simp(Fwd(data[3]), Fwd(value)),
					By(coordinate))
			}))
		linearCombo := b.Have(
			"evaluation reads every linear combination of germs as the corresponding combination of values",
			Statement{
				Binders: "∀u v:B. ∀α β γ:set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))).",
				Hypotheses: []string{
					"u ∈ R.carrier",
					"v ∈ R.carrier",
					"α ∈ «familyStalk».carrier",
					"β ∈ «familyStalk».carrier",
					"γ ∈ «familyStalk».carrier",
					"γ = «familyStalk».add(«familyStalk».smul(u, α), «familyStalk».smul(v, β))",
				},
				Conclusion: "«evaluate»(i, γ) = " +
					"«pointStalk».add(«pointStalk».smul(u, «evaluate»(i, α)), «pointStalk».smul(v, «evaluate»(i, β)))",
			},
			Derive(func(c *Argument) {
				u, v := c.FixAs[B]("u"), c.FixAs[B]("v")
				alpha, beta, gamma := c.FixAs[familyGerm]("α"), c.FixAs[familyGerm]("β"), c.FixAs[familyGerm]("γ")
				in := c.Assume()
				Wp, zp, sp, validP := c.Obtain3As[A, Z, germFamily](
					"choose a section representing α",
					"∃Vp:A. ∃zp:Z. ∃sp:(prod(I, Z) → set(prod(A, prod(Z, D)))). "+
						"    Vp ∈ C.objects ∧ "+
						"    zp ∈ P(i, Vp) ∧ "+
						"    sp ∈ «germFamilies»(Vp).carrier ∧ "+
						"    α = «pointGerm»(i, Vp, zp, sp)",
					By(in, site_points.InSiteStalk.At(C, pointP, pointA, families, restriction, alpha)))
				Wq, zq, sq, validQ := c.Obtain3As[A, Z, germFamily](
					"choose a section representing β",
					"∃Vq:A. ∃zq:Z. ∃sq:(prod(I, Z) → set(prod(A, prod(Z, D)))). "+
						"    Vq ∈ C.objects ∧ "+
						"    zq ∈ P(i, Vq) ∧ "+
						"    sq ∈ «germFamilies»(Vq).carrier ∧ "+
						"    β = «pointGerm»(i, Vq, zq, sq)",
					By(in, site_points.InSiteStalk.At(C, pointP, pointA, families, restriction, beta)))
				Wr, zr, sr, validR := c.Obtain3As[A, Z, germFamily](
					"choose a section representing γ",
					"∃Vr:A. ∃zr:Z. ∃sr:(prod(I, Z) → set(prod(A, prod(Z, D)))). "+
						"    Vr ∈ C.objects ∧ "+
						"    zr ∈ P(i, Vr) ∧ "+
						"    sr ∈ «germFamilies»(Vr).carrier ∧ "+
						"    γ = «pointGerm»(i, Vr, zr, sr)",
					By(in, site_points.InSiteStalk.At(C, pointP, pointA, families, restriction, gamma)))
				pValues := c.Conjuncts(
					validP,
					"the first representative object",
					"its lift",
					"its section",
					"its germ equation")
				pRead := c.Have(
					"evaluation of the first representative gives its active value",
					"«evaluate»(i, «pointGerm»(i, Vp, zp, sp)) = sp((i, zp))",
					By(h[0], h[1], h[2], h[3], pValues[0], pValues[1], pValues[2], eval.At(Wp, zp, sp)))
				pe := c.Have(
					"the evaluated germ α reads the first value",
					"«evaluate»(i, α) = sp((i, zp))",
					Simp(Fwd(pValues[3]), Fwd(pRead)),
					Basic())
				qValues := c.Conjuncts(
					validQ,
					"the second representative object",
					"its lift",
					"its section",
					"its germ equation")
				qRead := c.Have(
					"evaluation of the second representative gives its active value",
					"«evaluate»(i, «pointGerm»(i, Vq, zq, sq)) = sq((i, zq))",
					By(h[0], h[1], h[2], h[3], qValues[0], qValues[1], qValues[2], eval.At(Wq, zq, sq)))
				qe := c.Have(
					"the evaluated germ β reads the second value",
					"«evaluate»(i, β) = sq((i, zq))",
					Simp(Fwd(qValues[3]), Fwd(qRead)),
					Basic())
				rValues := c.Conjuncts(
					validR,
					"the result representative object",
					"its lift",
					"its section",
					"its germ equation")
				rRead := c.Have(
					"evaluation of the result representative gives its active value",
					"«evaluate»(i, «pointGerm»(i, Vr, zr, sr)) = sr((i, zr))",
					By(h[0], h[1], h[2], h[3], rValues[0], rValues[1], rValues[2], eval.At(Wr, zr, sr)))
				re := c.Have(
					"the evaluated germ γ reads the result value",
					"«evaluate»(i, γ) = sr((i, zr))",
					Simp(Fwd(rValues[3]), Fwd(rRead)),
					Basic())
				data := c.Conjuncts(
					in,
					"the first scalar",
					"the second scalar",
					"the first stalk element",
					"the second stalk element",
					"the output stalk element",
					"the combination equation")
				represented := c.Have(
					"the three representatives satisfy the stalk combination equation",
					"«pointGerm»(i,Vr,zr,sr)=«familyStalk».add( "+
						"    «familyStalk».smul(u,«pointGerm»(i,Vp,zp,sp)),«familyStalk».smul(v,«pointGerm»(i,Vq,zq,sq)))",
					By(c.Simplified(data[5], Fwd(pValues[3]), Fwd(qValues[3]), Fwd(rValues[3]))))
				sum := c.Have(
					"the values at the three lifts satisfy the corresponding combination law",
					"sr((i,zr))=«pointStalk».add(«pointStalk».smul(u,sp((i,zp))),«pointStalk».smul(v,sq((i,zq))))",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						data[0],
						data[1],
						pValues[0],
						pValues[1],
						pValues[2],
						qValues[0],
						qValues[1],
						qValues[2],
						rValues[0],
						rValues[1],
						rValues[2],
						represented,
						At(
							godementCounitGermCombination,
							R,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							i,
							Wp,
							Wq,
							Wr,
							zp,
							zq,
							zr,
							u,
							v,
							sp,
							sq,
							sr)))
				c.Show(
					"use the combination of the evaluated representatives",
					Simp(Fwd(pe), Fwd(qe), Fwd(re), Fwd(sum)),
					Basic())
			}))
		combinations := b.Have(
			"evaluation takes each combination of two germs to the combination of their values",
			Statement{
				Binders: "∀u v:B. ∀α β:set(prod(A, prod(Z, prod(I, Z) → set(prod(A, prod(Z, D)))))).",
				Hypotheses: []string{
					"u ∈ R.carrier",
					"v ∈ R.carrier",
					"α ∈ «familyStalk».carrier",
					"β ∈ «familyStalk».carrier",
				},
				Conclusion: "«evaluate»(i, " +
					"    «familyStalk».add(«familyStalk».smul(u, α), «familyStalk».smul(v, β))) = " +
					"«pointStalk».add(«pointStalk».smul(u, «evaluate»(i, α)), «pointStalk».smul(v, «evaluate»(i, β)))",
			},
			Derive(func(c *Argument) {
				u, v := c.FixAs[B]("u"), c.FixAs[B]("v")
				α, β := c.FixAs[familyGerm]("α"), c.FixAs[familyGerm]("β")
				in := c.Conjuncts(
					c.Assume(),
					"the first scalar",
					"the second scalar",
					"the first germ",
					"the second germ")
				left := c.TermAs[familyGerm]("«familyStalk».smul(u, α)")
				right := c.TermAs[familyGerm]("«familyStalk».smul(v, β)")
				combination := c.TermAs[familyGerm](
					"«familyStalk».add(«familyStalk».smul(u, α), «familyStalk».smul(v, β))")
				closed := c.Have(
					"the combination is a germ of the families",
					"«familyStalk».add(«familyStalk».smul(u, α), «familyStalk».smul(v, β)) ∈ «familyStalk».carrier",
					By(
						in[0],
						in[1],
						in[2],
						in[3],
						module.SmulIn.Read(source).AsFact().At(u, α),
						module.SmulIn.Read(source).AsFact().At(v, β),
						module_record.ModuleAdditiveGroupDef,
						group.MulIn.Read(module.AddGroupOn.Read(source)).AsFact().At(left, right)))
				c.Show(
					"read the combination law at the combination itself",
					By(in[0], in[1], in[2], in[3], closed, linearCombo.At(u, v, α, β, combination)))
			}))
		b.Show(
			"a map taking combinations of two germs to combinations of values is linear",
			By(
				source,
				target,
				maps,
				combinations,
				module_homomorphism.HomFromCombinations.At(
					R,
					b.TermAs[ModuleOps[B, familyGerm]]("«familyStalk»"),
					b.TermAs[ModuleOps[B, pointGerm]]("«pointStalk»"),
					b.TermAs[Fun[familyGerm, pointGerm]]("«evaluate»(i)"))))
	}),
})}
