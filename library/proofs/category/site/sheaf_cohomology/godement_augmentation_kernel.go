package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementAugmentationKernelIsomorphism — the augmentation identifies the
// sections of a sheaf F over U with the kernel of the first Godement
// differential over U.
var GodementAugmentationKernelIsomorphism = godementAugmentationKernelIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "GodementAugmentationKernelIsomorphism", Key: "prop_e66b8c2c881aa7ab",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "module_isomorphism(R, F(U), «Kzero», «unit»)",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λU:A. godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«godementTerm»(n + 1, U).zero, " +
				"        «godementTerm»(n, U).carrier, " +
				"        «godementDifferential»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«godementTerm»(n, U), «cycles»(n, U))"},
			{Name: "pad", Text: "λU:A. " +
				"λn:num. " +
				"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λm:num. " +
				"    COND(m = n, s, «godementTerm»(m, U).zero)"},
			{Name: "Qat", Text: "«Q»(U)"},
			{Name: "Kzero", Text: "«cycleSheaf»(0, U)"},
			{Name: "Zzero", Text: "restrict_module(complex_module(«Qat», 0), cocycles(«Qat», 0))"},
			{Name: "eval", Text: "λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). γ(0)"},
			{Name: "unit", Text: "godement_unit(R, C, X, P, a, F, res, U)"},
			{Name: "aug", Text: "λs:D. «pad»(U, 0, «unit»(s))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[category.CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		cover, points, sheaf, obj Fact,
	) {
		eachPoint := site_points.ConservativePointsArePoints.Read(points).AsFact()
		type Class = Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]
		type Cochain = Fun[Nat, Class]
		P0 := b.TermAs[ModuleOps[B, Class]]("«godementTerm»(0,U)")
		C0 := b.TermAs[ModuleOps[B, Cochain]]("complex_module(«Qat»,0)")
		Z0 := b.TermAs[ModuleOps[B, Cochain]]("«Zzero»")
		K0 := b.TermAs[ModuleOps[B, Class]]("«Kzero»")
		Zs := b.TermAs[Set[Cochain]]("cocycles(«Qat»,0)")
		Ks := b.TermAs[Set[Class]]("«cycles»(0,U)")
		ev := b.TermAs[Fun[Cochain, Class]]("«eval»")
		aug := b.TermAs[Fun[D, Cochain]]("«aug»")
		zero := b.TermAs[Nat]("0")
		one := b.TermAs[Nat]("1")
		firstIndex := b.Have(
			"the degree after zero is one",
			"0+1=1",
			ByArith())
		presheaf := b.Have(
			"the sheaf of coefficients is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(b.Unfolded(sheaf, site.ModuleSiteSheafDef)))
		complex := b.Have(
			"Godement sections form a cochain complex on U",
			"cochain_complex(R,«Qat»)",
			By(
				cover,
				eachPoint,
				presheaf,
				obj,
				At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
		modules := b.Have(
			"the section module in each degree is a module over R",
			"∀m:num. module_on(R,«godementTerm»(m,U))",
			Derive(func(c *Argument) {
				m := c.FixAs[Nat]("m")
				level := c.TermAs[Fun[A, ModuleOps[B, Class]]]("«godementTerm»(m)")
				r := c.TermAs[Fun2[M, Class, Class]]("«godementRestriction»(m)")
				c.Show(
					"the term of degree m is a sheaf of modules, so a module over U",
					By(
						cover,
						eachPoint,
						presheaf,
						obj,
						At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, m),
						site.ModuleSiteSheafDef.At(R, C, J, level, r),
						site.ModuleSitePresheafDef.At(R, C, level, r)))
			}))
		linear := b.Have(
			"the term differential is linear on the section module",
			"module_homomorphism(R,«godementTerm»(0,U),«godementTerm»(1,U),«godementDifferential»(0,U))",
			By(complex, modules, At(godementTermDifferential, R, C, J, X, P, a, F, res, U, zero)))
		Zsub := b.Have(
			"the zero cochain cocycles give a submodule",
			"submodule(R,complex_module(«Qat»,0),cocycles(«Qat»,0))",
			By(At(cochain_complex.CocyclesSubmodule.Read(complex), zero)))
		Ksub := b.Have(
			"the kernel of the term differential is a submodule",
			"submodule(R,«godementTerm»(0,U),«cycles»(0,U))",
			By(module_homomorphism.KernelSubmodule.Read(linear)))
		fullIso := b.Have(
			"the degree zero cochain is its degree zero coordinate",
			"module_isomorphism(R,complex_module(«Qat»,0),«godementTerm»(0,U),«eval»)",
			By(
				complex,
				modules.At(zero),
				At(godementTermCoordinateIsomorphisms, R, C, X, P, a, F, res, U, zero)))
		evaluation := b.Conjuncts(
			b.Unfolded(fullIso, module_homomorphism.ModuleIsomorphismDef),
			"evaluation is linear",
			"evaluation is one-to-one",
			"evaluation is onto")[0]
		toKernel := b.Have(
			"every zero cocycle has its active coordinate in the term kernel",
			"image(«eval»,cocycles(«Qat»,0))⊆«cycles»(0,U)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				c.FixAs[Class]("s")
				γ, rep := c.UnpackAs[Cochain](c.Simplified(c.Assume(), Fwd(set_basic.InImage)), "γ")
				cycle := c.Have(
					"the chosen zero cocycle is supported and killed by the cochain differential",
					"γ∈«Qat».terms(0) ∧ «Qat».d(0,γ)=«Qat».zero",
					BySets(rep, cochain_complex.CocyclesDef))
				data := c.Have(
					"the complex records the term support and pads its differential",
					"(γ∈«Qat».terms(0) ⇔ "+
						"    γ(0)∈«godementTerm»(0,U).carrier ∧ (∀m:num. m≠0 ⇒ γ(m)=«godementTerm»(m,U).zero)) ∧ "+
						"(∀m:num. «Qat».zero(m)=«godementTerm»(m,U).zero) ∧ "+
						"(«Qat».d(0,γ)=«pad»(U,0+1,«godementDifferential»(0,U,γ(0))))",
					By(At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, F, res, U, zero, γ)))
				cycleParts := c.Conjuncts(
					cycle,
					"the representative is supported",
					"its cochain differential is zero")
				coordinates := c.Conjuncts(
					data,
					"the term support",
					"the coordinates of the zero cochain",
					"the padded differential")
				padZero := c.Have(
					"the padded differential is the zero cochain",
					"«pad»(U,0+1,«godementDifferential»(0,U,γ(0)))=«Qat».zero",
					By(cycleParts[1], coordinates[2]))
				oneCoordinate := c.Have(
					"the zero relation holds in degree one",
					"«pad»(U,0+1,«godementDifferential»(0,U,γ(0)))(1)=«Qat».zero(1)",
					padZero.CongrArg(c.Term("λu:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). u(1)")),
					Basic())
				read := c.Have(
					"the degree one coordinate reads the term differential",
					"«pad»(U,0+1,«godementDifferential»(0,U,γ(0)))(1)=«godementDifferential»(0,U,γ(0))",
					Simp(Fwd(firstIndex)),
					Basic())
				out := c.Have(
					"the term differential is zero in degree one",
					"«godementDifferential»(0,U,γ(0))=«godementTerm»(1,U).zero",
					By(oneCoordinate, read, coordinates[1].At(one)))
				inTerm := c.Have(
					"the representative coordinate belongs to the degree zero term",
					"γ(0)∈«godementTerm»(0,U).carrier",
					By(cycleParts[0], coordinates[0]))
				same := c.Have(
					"s is the degree zero coordinate of the cocycle",
					"s=γ(0)",
					By(rep))
				c.Show(
					"the representative coordinate lies in the kernel",
					same.Rw(),
					By(
						inTerm,
						out,
						group_homomorphism.InKernel.At(
							c.TermAs[Class]("«godementTerm»(1,U).zero"),
							c.TermAs[Set[Class]]("«godementTerm»(0,U).carrier"),
							c.TermAs[Fun[Class, Class]]("«godementDifferential»(0,U)"),
							c.TermAs[Class]("γ(0)"))))
			}))
		onto := b.Have(
			"each element of the term kernel pads to a zero cocycle",
			"«cycles»(0,U)⊆image(«eval»,cocycles(«Qat»,0))",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				s := c.FixAs[Class]("s")
				in := c.Assume()
				pad := c.TermAs[Cochain]("«pad»(U,0,s)")
				cycle := c.Have(
					"the padded section is a cocycle in degree zero",
					"«pad»(U,0,s)∈cocycles(«Qat»,0)",
					By(in, At(godement_complex.GodementPaddedCycle, R, C, X, P, a, F, res, U, zero, s)))
				inImage := c.Have(
					"the active coordinate of the padded section lies in the cocycle image",
					"«eval»(«pad»(U,0,s))∈image(«eval»,cocycles(«Qat»,0))",
					By(cycle, set_image.FunInImage.At(ev, Zs, pad)))
				c.Show(
					"the image of the padded section is s",
					By(inImage))
			}))
		image := b.Have(
			"the cocycle image equals the term differential kernel",
			"image(«eval»,cocycles(«Qat»,0))=«cycles»(0,U)",
			By(toKernel, onto, set_order.SubsetAntisym))
		restricted := b.Have(
			"evaluation identifies zero cocycles with the term kernel",
			"module_isomorphism(R,«Zzero»,«Kzero»,«eval»)",
			By(
				fullIso,
				Zsub,
				Ksub,
				image,
				submodule.SubmoduleSubset.At(R, C0, Zs),
				submodule.SubmoduleModuleOn.Read(module_homomorphism.HomSource.Read(evaluation)).At(Zs),
				submodule.SubmoduleModuleOn.Read(module_homomorphism.HomSource.Read(linear)).At(Ks),
				At(module_homomorphism.IsomorphismRestricts, R, C0, P0, ev, Zs, Ks)))
		first := b.Have(
			"the augmentation identifies sections with padded cocycles",
			"module_isomorphism(R,F(U),«Zzero»,«aug»)",
			By(cover, points, sheaf, obj, At(SheafCohomologyZero, R, C, J, X, P, a, F, res, U)))
		comp := b.Have(
			"evaluation of the augmentation is an isomorphism",
			"module_isomorphism(R,F(U),«Kzero»,«eval» ∘ «aug»)",
			By(first, restricted, At(module_homomorphism.IsomorphismCompose, R, F.Apply(U), Z0, K0, aug, ev)))
		agree := b.Have(
			"the composite is the degree-zero Godement unit",
			"∀s:D. s∈F(U).carrier ⇒ «unit»(s)=(«eval» ∘ «aug»)(s)",
			Simp(Fwd(functions.ComposeApply)),
			Basic())
		b.Show(
			"the Godement unit identifies F with the degree-zero kernel",
			By(
				comp,
				agree,
				At(module_homomorphism.IsomorphismCongruence, R, F.Apply(U), K0,
					b.TermAs[Fun[D, Class]]("«eval» ∘ «aug»"), b.TermAs[Fun[D, Class]]("«unit»"))))
	}),
})}
