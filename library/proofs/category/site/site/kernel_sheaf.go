// The kernel of a map of sheaves of modules: over each object the sections
// the map sends to zero, with the restrictions of the source, form a sheaf
// of modules.

package site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/registry"
)

// KernelSheaf — the kernel of a map of sheaves of modules is a sheaf of
// modules: a section of the source sent to zero restricts to one sent to
// zero, and a matching family of such sections glues in the source to a
// section whose image is zero, its restrictions to the cover being zero.
var KernelSheaf = kernelSheafThm{family.Add(registry.ProofEntry{
	Name: "KernelSheaf",
	Key:  "prop_f3de7e0b4a9acf7c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀r:(M → E → E). " +
			"∀p:(A → D → E).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_sheaf(R, C, J, G, r)",
			"site_sheaf_map(R, C, F, res, G, r, p)",
		},
		Conclusion: "module_site_sheaf(R, C, J, «kernel», res)",
		Abbrev: Abbrev{
			{Name: "kernelSections", Text: "λW:A. group_kernel(G(W).zero, F(W).carrier, p(W))"},
			{Name: "kernel", Text: "λW:A. restrict_module(F(W), «kernelSections»(W))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		p *Arrow2[A, D, E],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"the source sheaf",
			"the target sheaf",
			"the sheaf morphism")
		factsF := b.Conjuncts(
			b.Unfolded(h[1], ModuleSiteSheafDef),
			"the source module presheaf",
			"the source sheaf of sets")
		factsG := b.Conjuncts(
			b.Unfolded(h[2], ModuleSiteSheafDef),
			"the target module presheaf",
			"the target sheaf of sets")
		setF := b.Conjuncts(
			b.Unfolded(ModulePresheafSets.Read(factsF[0]).AsFact(), SitePresheafDef),
			"the category",
			"restrictions lie in the source carrier",
			"identity restrictions",
			"composite restrictions")
		shF := b.Conjuncts(
			b.Unfolded(factsF[1], SiteSheafDef),
			"the underlying presheaf",
			"uniqueness of source gluing",
			"existence of source gluing")
		shG := b.Conjuncts(
			b.Unfolded(factsG[1], SiteSheafDef),
			"the target underlying presheaf",
			"uniqueness of target gluing",
			"existence of target gluing")
		linearMaps := SheafMapLinear.Read(h[3]).AsFact()
		naturalMaps := SheafMapNatural.Read(h[3]).AsFact()
		coverArrows := CoverageArrows.Read(h[0]).AsFact()
		sourceModules := ModulePresheafModule.Read(factsF[0]).AsFact()
		sourceRestrictions := ModulePresheafLinear.Read(factsF[0]).AsFact()
		targetRestrictions := ModulePresheafLinear.Read(factsG[0]).AsFact()
		K := b.TermAs[Fun[A, ModuleOps[B, D]]]("«kernel»")
		Kc := b.TermAs[Fun[A, Set[D]]]("λW:A. «kernel»(W).carrier")
		membership := b.Have(
			"the kernel carrier consists of sections sent to zero",
			"∀W:A. ∀s:D. s∈«kernel»(W).carrier ⇔ s∈F(W).carrier ∧ p(W,s)=G(W).zero",
			Derive(func(c *Argument) {
				c.FixAs[A]("W")
				c.FixAs[D]("s")
				c.Show(
					"read the carrier of the restricted module and the kernel condition",
					Simp(
						Fwd(module_record.RestrictModuleDef),
						Fwd(module_record.ModCarrierDef),
						Fwd(group_homomorphism.InKernel)),
					Basic())
			}))
		sub := b.Have(
			"the object kernel is a submodule",
			"∀W:A. W∈C.objects ⇒ submodule(R,F(W),«kernelSections»(W))",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"apply the kernel submodule theorem to the component map",
					By(
						c.Assume(),
						linearMaps.At(W),
						module_homomorphism.KernelSubmodule.At(R, F.Apply(W), G.Apply(W), c.TermAs[Fun[D, E]]("p(W)"))))
			}))
		termModules := b.Have(
			"the restricted kernel at each object is a module",
			"∀W:A. W∈C.objects ⇒ module_on(R,«kernel»(W))",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"the submodule inherits the ambient operations",
					By(
						c.Assume(),
						sourceModules.At(W),
						sub.At(W),
						submodule.SubmoduleModuleOn.At(R, F.Apply(W), c.TermAs[Set[D]]("«kernelSections»(W)"))))
			}))
		ends := b.Have(
			"both ends of any category arrow are objects",
			"∀f:M. f∈C.morphisms ⇒ C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.Show(
					"read the category law for endpoints",
					By(c.Assume(), category.MorphismEnds.Read(setF[0]).AsFact().At(f)))
			}))
		zeroRes := b.Have(
			"target restriction sends zero to zero",
			"∀f:M. f∈C.morphisms ⇒ r(f,G(C.target(f)).zero)=G(C.source(f)).zero",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.Show(
					"the target restriction is linear",
					By(
						c.Assume(),
						targetRestrictions.At(f),
						module_homomorphism.HomZero.At(
							R,
							c.TermAs[ModuleOps[B, E]]("G(C.target(f))"),
							c.TermAs[ModuleOps[B, E]]("G(C.source(f))"),
							c.TermAs[Fun[E, E]]("r(f)"))))
			}))
		closed := b.Have(
			"restrictions preserve the kernel",
			Statement{
				Binders: "∀f:M. ∀s:D.",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"s ∈ «kernel»(C.target(f)).carrier",
				},
				Conclusion: "res(f, s) ∈ «kernel»(C.source(f)).carrier",
			},
			Derive(func(c *Argument) {
				f, s := c.FixAs[M]("f"), c.FixAs[D]("s")
				in := c.Conjuncts(
					c.Assume(),
					"the arrow",
					"the section in the kernel")
				T, W := c.TermAs[A]("C.target(f)"), c.TermAs[A]("C.source(f)")
				read := c.Have(
					"the section belongs to the source and maps to zero",
					"s∈F(C.target(f)).carrier ∧ p(C.target(f),s)=G(C.target(f)).zero",
					By(in[1], membership.At(T, s)))
				c.Show(
					"the restricted section also maps to zero",
					By(
						in[0],
						read,
						setF[1].At(f, s),
						naturalMaps.At(f, s),
						zeroRes.At(f),
						membership.At(W, res.Apply(f, s))))
			}))
		id := b.Have(
			"the identity restriction on the kernel is the ambient identity",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈«kernel»(W).carrier ⇒ res(C.identity(W),s)=s",
			Derive(func(c *Argument) {
				W, s := c.FixAs[A]("W"), c.FixAs[D]("s")
				c.Show(
					"the identity law applies to the source carrier",
					By(c.Assume(), membership.At(W, s), setF[2].At(W, s)))
			}))
		comp := b.Have(
			"kernel restrictions compose as the ambient restrictions",
			Statement{
				Binders: "∀f g:M. ∀s:D.",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"g ∈ C.morphisms",
					"C.target(f) = C.source(g)",
					"s ∈ «kernel»(C.target(g)).carrier",
				},
				Conclusion: "res(C.compose(g, f), s) = res(f, res(g, s))",
			},
			Derive(func(c *Argument) {
				f, g, s := c.FixAs[M]("f"), c.FixAs[M]("g"), c.FixAs[D]("s")
				c.Show(
					"the composition law applies to the source carrier",
					By(c.Assume(), membership.At(c.TermAs[A]("C.target(g)"), s), setF[3].At(f, g, s)))
			}))
		setK := b.Have(
			"the kernel carriers form a presheaf",
			"site_presheaf(C,λW:A. «kernel»(W).carrier,res)",
			By(setF[0], closed, id, comp, SitePresheafDef.At(C, Kc, res)))
		linear := b.Have(
			"the kernel restrictions are linear",
			"∀f:M. f∈C.morphisms ⇒ module_homomorphism(R,«kernel»(C.target(f)),«kernel»(C.source(f)),res(f))",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				in := c.Assume()
				T, W := c.TermAs[A]("C.target(f)"), c.TermAs[A]("C.source(f)")
				st := c.Have(
					"the endpoints are objects",
					"C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
					By(in, ends.At(f)))
				into := c.Have(
					"the ambient restriction carries the target kernel into the source kernel",
					"∀s:D. s∈«kernelSections»(C.target(f)) ⇒ res(f,s)∈«kernelSections»(C.source(f))",
					Derive(func(d *Argument) {
						s := d.FixAs[D]("s")
						mem := d.Assume()
						at := d.Have(
							"the section lies in the restricted target module",
							"s∈«kernel»(C.target(f)).carrier",
							Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
							By(mem))
						image := d.Have(
							"its image lies in the restricted source module",
							"res(f,s)∈«kernel»(C.source(f)).carrier",
							By(in, at, closed.At(f, s)))
						d.Show(
							"read the carrier of the source kernel",
							By(d.Simplified(image, Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef))))
					}))
				c.Show(
					"restrict the linear ambient map to these two submodules",
					By(
						in,
						st,
						sourceRestrictions.At(f),
						sub.At(T),
						sub.At(W),
						into,
						module_homomorphism.HomRestrict.At(
							R,
							F.Apply(T),
							F.Apply(W),
							c.TermAs[Fun[D, D]]("res(f)"),
							c.TermAs[Set[D]]("«kernelSections»(C.target(f))"),
							c.TermAs[Set[D]]("«kernelSections»(C.source(f))"))))
			}))
		modK := b.Have(
			"the kernel is a module presheaf",
			"module_site_presheaf(R,C,«kernel»,res)",
			By(
				ModulePresheafRing.Read(factsF[0]),
				setK,
				termModules,
				linear,
				ModuleSitePresheafDef.At(R, C, K, res)))
		unique := b.Have(
			"uniqueness of gluing for the source also holds in the kernel",
			Statement{
				Binders: "∀U:A. ∀S:set(M). ∀s t:D.",
				Hypotheses: []string{
					"U ∈ C.objects",
					"S ∈ J(U)",
					"s ∈ «kernel»(U).carrier",
					"t ∈ «kernel»(U).carrier",
					"∀f:M. f ∈ S ⇒ res(f, s) = res(f, t)",
				},
				Conclusion: "s = t",
			},
			Derive(func(c *Argument) {
				U, S, s, t := c.FixAs[A]("U"), c.FixAs[Set[M]]("S"), c.FixAs[D]("s"), c.FixAs[D]("t")
				c.Show(
					"both sections lie in the source and agree on the cover",
					By(c.Assume(), membership.At(U, s), membership.At(U, t), shF[1].At(U, S, s, t)))
			}))
		glue := b.Have(
			"a matching family of kernel sections glues to a kernel section",
			Statement{
				Binders: "∀U:A. ∀S:set(M). ∀σ:(M → D).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"S ∈ J(U)",
					"∀f:M. f ∈ S ⇒ σ(f) ∈ «kernel»(C.source(f)).carrier",
					"∀f f' g g':M. " +
						"    f ∈ S ∧ " +
						"    f' ∈ S ∧ " +
						"    g ∈ C.morphisms ∧ " +
						"    g' ∈ C.morphisms ∧ " +
						"    C.target(g) = C.source(f) ∧ " +
						"    C.target(g') = C.source(f') ∧ " +
						"    C.source(g) = C.source(g') ∧ " +
						"    C.compose(f, g) = C.compose(f', g') ⇒ " +
						"    res(g, σ(f)) = res(g', σ(f'))",
				},
				Conclusion: "∃s:D. s ∈ «kernel»(U).carrier ∧ (∀f:M. f ∈ S ⇒ res(f, s) = σ(f))",
			},
			Derive(func(c *Argument) {
				U, S, sigma := c.FixAs[A]("U"), c.FixAs[Set[M]]("S"), c.FixAs[Fun[M, D]]("σ")
				in := c.Conjuncts(
					c.Assume(),
					"the object",
					"the cover",
					"the sections are in their kernels",
					"the sections match")
				local := c.Have(
					"all components belong to the original source sheaf",
					"∀f:M. f∈S ⇒ σ(f)∈F(C.source(f)).carrier",
					Derive(func(d *Argument) {
						f := d.FixAs[M]("f")
						d.Show(
							"use the kernel membership condition",
							By(d.Assume(), in[2].At(f), membership.At(d.TermAs[A]("C.source(f)"), d.TermAs[D]("σ(f)"))))
					}))
				s, glued := c.ObtainAs[D](
					"glue the family in the original source sheaf",
					"∃s:D. s∈F(U).carrier ∧ (∀f:M. f∈S ⇒ res(f,s)=σ(f))",
					By(in[0], in[1], in[3], local, shF[2].At(U, S, sigma)))
				sData := c.Conjuncts(
					glued,
					"the glued source section",
					"its restrictions give the matching family")
				targetHom := c.Have(
					"the coefficient map is linear at the object",
					"module_homomorphism(R,F(U),G(U),p(U))",
					By(in[0], linearMaps.At(U)))
				img := c.Have(
					"the image lies in the target sheaf over the object",
					"p(U,s)∈G(U).carrier",
					By(sData[0], module_homomorphism.HomIn.Read(targetHom).AsFact().At(s)))
				zero := c.Have(
					"zero lies in the target over the object",
					"G(U).zero∈G(U).carrier",
					By(group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(targetHom)))))
				locallyZero := c.Have(
					"the image of the glued section restricts to zero on the cover",
					"∀f:M. f∈S ⇒ r(f,p(U,s))=r(f,G(U).zero)",
					Derive(func(d *Argument) {
						f := d.FixAs[M]("f")
						fIn := d.Assume()
						arrow := d.Have(
							"the cover arrow has target U",
							"f∈C.morphisms ∧ C.target(f)=U",
							By(in[0], in[1], fIn, coverArrows.At(U, S, f)))
						ker := d.Have(
							"the matching component maps to zero",
							"p(C.source(f),σ(f))=G(C.source(f)).zero",
							By(fIn, in[2].At(f), membership.At(d.TermAs[A]("C.source(f)"), d.TermAs[D]("σ(f)"))))
						d.Show(
							"naturality and the glued restrictions give zero on this arrow",
							By(Normalized, fIn, arrow, ker, sData[0], sData[1].At(f), naturalMaps.At(f, s), zeroRes.At(f)))
					}))
				null := c.Have(
					"the image is zero by uniqueness of target gluing",
					"p(U,s)=G(U).zero",
					By(in[0], in[1], img, zero, locallyZero, shG[1].At(U, S, p.Apply(U, s), c.TermAs[E]("G(U).zero"))))
				c.Take(s)
				c.Show(
					"the glued source section lies in the kernel",
					By(null, glued, membership.At(U, s)))
			}))
		sets := b.Have(
			"the kernel carriers form a sheaf of sets",
			"site_sheaf(C,J,λW:A. «kernel»(W).carrier,res)",
			By(setK, unique, glue, SiteSheafDef.At(C, J, Kc, res)))
		b.Show(
			"the kernel is a module sheaf",
			By(modK, sets, ModuleSiteSheafDef.At(R, C, J, K, res)))
	}),
})}
