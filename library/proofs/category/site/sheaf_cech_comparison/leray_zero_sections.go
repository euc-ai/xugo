package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// lerayCechZeroSections — the sections of a sheaf of modules over U are its
// degree-zero Čech cohomology on a covering family of U: the augmentation
// identifies the sections with the zero cocycles, and a zero cocycle with
// its class.
var lerayCechZeroSections = lerayCechZeroSectionsThm{family.Add(registry.ProofEntry{
	Name: "lerayCechZeroSections", Key: "prop_9a4324ec5a08c57c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S:set(M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
		},
		Conclusion: "module_isomorphism(R, F(U), cohomology_module(«leftQ», 0), «leftComparison»)",
		Abbrev: Abbrev{
			{Name: "leftQ", Text: "site_cech_complex(R, C, F, res, S)"},
			{Name: "leftUnit", Text: "site_cech_augmentation(C, F, res, S)"},
			{Name: "leftCycle", Text: "restrict_module(complex_module(«leftQ», 0), cocycles(«leftQ», 0))"},
			{Name: "leftClasses", Text: "coset_map(«leftQ».add, coboundaries(«leftQ», 0))"},
			{Name: "leftComparison", Text: "«leftClasses» ∘ «leftUnit»"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		cover, sheaf, obj, familyCover Fact,
	) {
		terms := b.Have(
			"F is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(sheaf, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		coverage := b.Conjuncts(
			b.Unfolded(cover, site.CoverageDef),
			"category",
			"covering arrows",
			"identities",
			"pullbacks",
			"composition")
		arrows := b.Have(
			"the cover consists of morphisms",
			"S⊆C.morphisms",
			BySets(obj, familyCover, coverage[1]))
		Q := b.TermAs[chain_complex.ComplexOps[B, lerayCechCochain]]("«leftQ»")
		Z := b.TermAs[ModuleOps[B, lerayCechCochain]]("«leftCycle»")
		H := b.TermAs[ModuleOps[B, Set[lerayCechCochain]]]("cohomology_module(«leftQ»,0)")
		u := b.TermAs[Fun[D, lerayCechCochain]]("«leftUnit»")
		classes := b.TermAs[Fun[lerayCechCochain, Set[lerayCechCochain]]]("«leftClasses»")
		complex := b.Have(
			"the Čech sections form a complex",
			"cochain_complex(R,«leftQ»)",
			By(terms, arrows, cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		augment := b.Have(
			"the augmentation identifies sections with zero cocycles",
			"module_isomorphism(R,F(U),«leftCycle»,«leftUnit»)",
			By(cover, sheaf, obj, familyCover, cech_complex.CechZero.At(R, C, J, F, res, U, S)))
		quotient := b.Have(
			"zero cocycles identify with their classes",
			"module_isomorphism(R,«leftCycle»,cohomology_module(«leftQ»,0),«leftClasses»)",
			By(complex, At(cochain_complex.CohomologyZeroCocycles, R, Q)))
		b.Show(
			"compose the augmentation and the degree zero class map",
			By(augment, quotient, module_homomorphism.IsomorphismCompose.At(R, F.Apply(U), Z, H, u, classes)))
	}),
})}

// lerayCechZeroSectionsNaturality — a map of presheaves of modules φ from F
// to G commutes with the degree-zero Čech comparison on a covering family S
// of U: the class of the augmentation of a section s of F over U is carried
// to the class of the augmentation of φ(U, s).
var lerayCechZeroSectionsNaturality = lerayCechZeroSectionsNaturalityThm{family.Add(registry.ProofEntry{
	Name: "lerayCechZeroSectionsNaturality", Key: "prop_342f5586df4d7134",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀rest:(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀s:D.",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, rest)",
			"site_sheaf_map(R, C, F, res, G, rest, φ)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"s ∈ F(U).carrier",
		},
		Conclusion: "cohomology_map(«rightQ», λn:num. «map», 0, «leftComparison»(s)) = " +
			"«rightComparison»(φ(U, s))",
		Abbrev: Abbrev{
			{Name: "leftQ", Text: "site_cech_complex(R, C, F, res, S)"},
			{Name: "leftUnit", Text: "site_cech_augmentation(C, F, res, S)"},
			{Name: "leftClasses", Text: "coset_map(«leftQ».add, coboundaries(«leftQ», 0))"},
			{Name: "leftComparison", Text: "«leftClasses» ∘ «leftUnit»"},
			{Name: "rightQ", Text: "site_cech_complex(R, C, G, rest, S)"},
			{Name: "rightUnit", Text: "site_cech_augmentation(C, G, rest, S)"},
			{Name: "rightClasses", Text: "coset_map(«rightQ».add, coboundaries(«rightQ», 0))"},
			{Name: "rightComparison", Text: "«rightClasses» ∘ «rightUnit»"},
			{Name: "map", Text: "site_cech_map(C, G, S, φ)"},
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
		cover, from, to, maps, obj, familyCover, member Fact,
	) {
		type T = Fun[lerayOverlapTuple, E]
		Q := b.TermAs[chain_complex.ComplexOps[B, lerayCechCochain]]("«leftQ»")
		P := b.TermAs[chain_complex.ComplexOps[B, T]]("«rightQ»")
		f := b.TermAs[Fun2[Nat, lerayCechCochain, T]]("λn:num. «map»")
		coverage := b.Conjuncts(
			b.Unfolded(cover, site.CoverageDef),
			"category",
			"covering arrows",
			"identities",
			"pullbacks",
			"composition")
		arrows := b.Have(
			"the cover consists of morphisms",
			"S ⊆ C.morphisms",
			BySets(obj, familyCover, coverage[1]))
		targets := b.Have(
			"the arrows of the cover end at U",
			"∀f:M. f ∈ S ⇒ C.target(f) = U",
			By(obj, familyCover, coverage[1]))
		complexes := b.Have(
			"both section complexes are cochain complexes",
			"cochain_complex(R, «leftQ») ∧ cochain_complex(R, «rightQ»)",
			By(
				from,
				to,
				arrows,
				cech_complex.SiteCechComplex.At(R, C, F, res, S),
				cech_complex.SiteCechComplex.At(R, C, G, rest, S)))
		cochain := b.Have(
			"the natural comparison is a cochain map",
			"cochain_map(R, «leftQ», «rightQ», λn:num. «map»)",
			By(from, to, arrows, maps, At(cech_complex.CechCochainMap, R, C, F, res, G, rest, S, φ)))
		cycle := b.Have(
			"the augmentation of s is a zero cocycle",
			"«leftUnit»(s) ∈ cocycles(«leftQ», 0)",
			By(from, arrows, targets, member, At(cech_complex.CechAugmentationCocycle, R, C, F, res, U, S, s)))
		classes := b.Have(
			"the class of the augmentation is sent to the class of its image",
			"cohomology_map(«rightQ», λn:num. «map», 0, «leftClasses»(«leftUnit»(s))) = "+
				"«rightClasses»(«map»(«leftUnit»(s)))",
			By(
				complexes,
				cochain,
				cycle,
				At(
					sheaf_cohomology.CohomologyZeroCocycleNaturality,
					R,
					Q,
					P,
					f,
					b.TermAs[lerayCechCochain]("«leftUnit»(s)"))))
		natural := b.Have(
			"the map sends the source augmentation to the target augmentation",
			"«map»(«leftUnit»(s)) = «rightUnit»(φ(U, s))",
			By(
				cover,
				from,
				to,
				maps,
				obj,
				familyCover,
				member,
				At(cech_complex.CechAugmentationNaturality, R, C, J, F, res, G, rest, φ, U, S, s)))
		b.Show(
			"rewrite both composite comparisons through the augmentation square",
			Simp(Fwd(functions.ComposeApply)),
			By(classes, natural))
	}),
})}
