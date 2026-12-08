package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// CechAugmentationNaturality commutes the degree-zero augmentation with a presheaf map.
var CechAugmentationNaturality = cechAugmentationNaturalityThm{family.Add(registry.ProofEntry{
	Name: "CechAugmentationNaturality", Key: "prop_27bdc1e7cbc1f71b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀rest:(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀s:D.",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,rest)",
			"site_sheaf_map(R,C,F,res,G,rest,φ)",
			"U∈C.objects",
			"S∈J(U)",
			"s∈F(U).carrier",
		},
		Conclusion: "«forward»(«source»)=«target»",
		Abbrev: Abbrev{
			{Name: "source", Text: "site_cech_augmentation(C,F,res,S,s)"},
			{Name: "target", Text: "site_cech_augmentation(C,G,rest,S,φ(U,s))"},
			{Name: "forward", Text: "site_cech_map(C,G,S,φ)"},
			{Name: "composite", Text: "λt:prod(num,num→prod(M,M)). C.compose(fst(snd(t,0)),snd(snd(t,0)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rest *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		U *Expr[A],
		S *Expr[Set[M]],
		s *Expr[D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"coverage",
			"source presheaf",
			"target presheaf",
			"naturality",
			"U is an object",
			"S covers U",
			"s is a section")
		coverage, sourcePresheaf, targetPresheaf, naturality, uObject, sCoversU, sSection :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6]
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		sectionMaps := site.SheafMapLinear.Read(naturality).AsFact()
		natural := site.SheafMapNatural.Read(naturality).AsFact()
		linear := b.Have(
			"the section comparison over U is linear",
			"module_homomorphism(R,F(U),G(U),φ(U))",
			By(uObject, sectionMaps.At(U)))
		value := b.Have(
			"the mapped section belongs to G(U)",
			"φ(U,s)∈G(U).carrier",
			By(sSection, module_homomorphism.HomIn.Read(linear).AsFact().At(s)))
		subset := b.Have(
			"the cover consists of morphisms",
			"S⊆C.morphisms",
			By(coverage, uObject, sCoversU, site.CoveringFamilyArrows.At(C, J, U, S)))
		zero := b.TermAs[Nat]("0")
		source := b.TermAs[Fun[overlapTuple, D]]("«source»")
		target := b.TermAs[Fun[overlapTuple, E]]("«target»")
		mapped := b.TermAs[Fun[overlapTuple, E]]("«forward»(«source»)")
		sourceTerm := b.Have(
			"the source augmentation is a degree-zero cochain",
			"«source»∈site_cech_terms(C,F,res,S,0)",
			By(
				coverage,
				sourcePresheaf,
				uObject,
				sCoversU,
				sSection,
				site.CoveringFamilyArrows.At(C, J, U, S),

				CechAugmentationCocycle.At(R, C, F, res, U, S, s),
				cechZeroCocycle.At(R, C, F, res, S, source)))
		targetTerm := b.Have(
			"the target augmentation is a degree-zero cochain",
			"«target»∈site_cech_terms(C,G,rest,S,0)",
			By(
				coverage,
				targetPresheaf,
				uObject,
				sCoversU,
				value,
				site.CoveringFamilyArrows.At(C, J, U, S),
				CechAugmentationCocycle.At(R, C, G, rest, U, S, φ.Apply(U, s)),
				cechZeroCocycle.At(R, C, G, rest, S, target)))
		mappedTerm := b.Have(
			"the mapped augmentation is a degree-zero cochain",
			"«forward»(«source»)∈site_cech_terms(C,G,rest,S,0)",
			By(
				siteCategory,
				subset,
				naturality,
				sourceTerm,
				CechMapTerms.At(R, C, F, res, G, rest, S, φ, zero, source)))
		b.Show(
			"both cochains have the same value on every overlap tuple",
			Funext(),
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				c.Cases(c.Term("t∈overlap_tuples(C,S,0)"))
				c.When(
					"the coordinate lies in the cover",
					func(d *Argument, active Fact) {
						f := d.TermAs[M]("fst(snd(t,0))")
						k := d.TermAs[M]("snd(snd(t,0))")
						arrow := d.TermAs[M]("«composite»(t)")
						legs := d.Have(
							"the two legs are composable and the covering leg targets U",
							"fst(snd(t,0))∈C.morphisms ∧ "+
								"C.target(fst(snd(t,0)))=U ∧ "+
								"snd(snd(t,0))∈C.morphisms ∧ "+
								"C.target(snd(snd(t,0)))=C.source(fst(snd(t,0)))",
							By(
								coverage,
								active,
								uObject,
								sCoversU,
								OverlapZeroTupleCoordinates.At(C, S, t),
								site.CoverageArrows.At(C, J, U, S, f)))
						ends := d.Have(
							"the composite goes from the overlap source to U",
							"«composite»(t)∈C.morphisms ∧ "+
								"C.source(«composite»(t))=overlap_source(C,t) ∧ "+
								"C.target(«composite»(t))=U",
							By(
								legs,
								category.CompositeMorphism.Read(siteCategory).AsFact().At(k, f),
								OverlapSourceDef.At(C, t)))
						coordinate := d.Have(
							"the induced map applies the section map at the overlap source",
							"«forward»(«source»,t)=φ(overlap_source(C,t),«source»(t))",
							By(active, CechMapAtDegree.At(C, G, S, φ, zero, source, t)))
						square := d.Have(
							"the section map commutes with restriction along the composite",
							"φ(overlap_source(C,t),res(«composite»(t),s))=rest(«composite»(t),φ(U,s))",
							By(ends, sSection, natural.At(arrow, s)))
						d.Show(
							"substitute the two augmentation values",
							Simp(Fwd(coordinate), Fwd(SiteCechAugmentationDef), Fwd(active)),
							By(square))
					})
				c.Otherwise(
					"both degree-zero cochains are padded away from the cover",
					func(d *Argument, off Fact) {
						d.Show(
							"the values are the same zero",
							By(
								off,
								targetTerm,
								mappedTerm,
								InSiteCechTerms.At(C, G, rest, S, zero, target),
								InSiteCechTerms.At(C, G, rest, S, zero, mapped)))
					})
			}))
	}),
})}
