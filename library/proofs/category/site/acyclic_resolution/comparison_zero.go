package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ResolutionComparisonZeroValue evaluates the degree-zero comparison at a section whose
// augmentation represents the given class.
var ResolutionComparisonZeroValue = resolutionComparisonZeroValueThm{family.Add(registry.ProofEntry{
	Name: "ResolutionComparisonZeroValue",
	Key:  "prop_7d637e8c663f13ac",
	Build: family.Theorem(Statement{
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
			"∀U:A. " +
			"∀c:set(H). " +
			"∀s:D.",
		Hypotheses: []string{
			"site_resolution(R, C, J, F, res, E, r, ε)",
			"U ∈ C.objects",
			"c ∈ cohomology(E(U), 0)",
			"s ∈ F(U).carrier",
			"ε(U, s) ∈ c",
		},
		Conclusion: "sheaf_resolution_comparison(R, C, X, P, a, F, res, E, r, ε, U, 0, c) = " +
			"«sectionClass»(s)",
	},
		func(
			arg *Argument,
			R *Expr[RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			J *Arrow2[A, Set[M], Bool],
			X *Expr[Set[I]],
			P *Expr[Fun3[I, A, Z, Bool]],
			a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			E *Arrow[A, ComplexOps[B, H]],
			r *Expr[Fun3[Nat, M, H, H]],
			ε *Arrow2[A, D, H],
			U *Expr[A],
			c *Expr[Set[H]],
			s *Expr[D],
			h Fact,
		) {
			given := arg.Conjuncts(
				h,
				"E resolves F",
				"U is an object of the site",
				"c is a degree-zero class",
				"s is a section of F over U",
				"the augmentation of s represents c")
			augmentation := arg.Have(
				"the augmentation identifies F with the zero cocycles",
				"site_sheaf_isomorphism(R, C, F, res, λW:A. «resCycles»(0, W), r(0), ε)",
				By(site.ResolutionAugmentation.Read(given[0])),
			)
			augmentationAtU := arg.Have(
				"the identification over U is an isomorphism of modules",
				"module_isomorphism(R, F(U), «resCycles»(0, U), ε(U))",
				By(given[1], At(site.SheafIsomorphismComponent.Read(augmentation), U)),
			)
			injective := arg.Have(
				"the augmentation is injective on sections",
				"injective_on(F(U).carrier, ε(U))",
				By(
					augmentationAtU,
					At(
						module_homomorphism.ModuleIsomorphismDef.Inst(
							TypeBinder.BindA[B](), TypeBinder.BindB[D](), TypeBinder.BindC[H]()),
						R,
						arg.TermAs[ModuleOps[B, D]]("F(U)"),
						arg.TermAs[ModuleOps[B, H]]("«resCycles»(0, U)"),
						arg.TermAs[Fun[D, H]]("ε(U)"))),
			)
			sheafComplex := arg.Have(
				"a resolution is a sheaf of cochain complexes",
				"site_sheaf_complex(R, C, J, E, r)",
				By(site.ResolutionComplex.Read(given[0])),
			)
			complex := arg.Have(
				"over U the sections form a cochain complex",
				"cochain_complex(R, E(U))",
				By(given[1], At(site.SheafComplexCochainComplex.Read(sheafComplex), U)),
			)
			representative := arg.Have(
				"the augmentation of s is a cocycle whose class is c",
				"ε(U, s) ∈ cocycles(E(U), 0) ∧ c = left_coset(E(U).add, ε(U, s), coboundaries(E(U), 0))",
				By(
					given[4],
					given[2],
					At(
						cochain_complex.CohomologyClassOfMember.Read(complex),
						arg.TermAs[Nat]("0"),
						c,
						arg.TermAs[H]("ε(U, s)"))),
			)
			singleton := arg.Have(
				"a degree-zero class contains just its cocycle",
				"c = {ε(U, s)}",
				By(
					Normalized,
					representative,
					At(cochain_complex.DegreeZeroClassSingleton.Read(complex), arg.TermAs[H]("ε(U, s)"))),
			)
			chosen := arg.Have(
				"the representative chosen by the comparison is the augmentation of s",
				"(εv:H. v ∈ c) = ε(U, s)",
				BySets(HilbertDenoted, singleton, given[4]),
			)
			arg.Show(
				"inverting the augmentation recovers s",
				Simp(Fwd(SheafResolutionComparisonDef)),
				CondRewrite(),
				By(
					Normalized,
					injective,
					given[3],
					chosen,
					At(
						functions.InverseOnLeft.Inst(TypeBinder.BindA[D](), TypeBinder.BindB[H]()),
						arg.TermAs[Set[D]]("F(U).carrier"),
						arg.TermAs[Fun[D, H]]("ε(U)"),
						s)),
			)
		}),
})}
