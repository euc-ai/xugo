package acyclic_resolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
)

// resolutionCocycleMap restricts a map of complexes to its cocycle sheaves.
func resolutionCocycleMap(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀E:(A → complex_ops(B, H)). " +
			"∀r:(num → M → H → H). " +
			"∀E':(A → complex_ops(B, N)). " +
			"∀r':(num → M → N → N). " +
			"∀e:(num → A → H → N). " +
			"∀k:num.",
		Hypotheses: []string{
			"site_sheaf_complex(R,C,J,E,r)",
			"site_sheaf_complex(R,C,J,E',r')",
			"site_sheaf_complex_map(R,C,E,r,E',r',e)",
		},
		Conclusion: "site_sheaf_map(R,C,«resCycles»(k),r(k),«targetCocycles»(k),r'(k),e(k))",
		Abbrev: Abbrev{
			{Name: "targetCocycles", Text: "λj:num. λW:A. " +
				"    restrict_module(complex_module(E'(W),j),cocycles(E'(W),j))"},
			{Name: "targetTerm", Text: "λj:num. λW:A. complex_module(E'(W),j)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		E *Arrow[A, ComplexOps[B, H]], r *Expr[Fun3[Nat, M, H, H]],
		Ep *Arrow[A, ComplexOps[B, N]], rp *Expr[Fun3[Nat, M, N, N]],
		e *Expr[Fun3[Nat, A, H, N]], k *Expr[Nat],
		source, target, cochain Fact,
	) {
		termMap := b.Have(
			"the map in degree k is a map of sheaves",
			"site_sheaf_map(R,C,«complexTerm»(k),r(k),«targetTerm»(k),r'(k),e(k))",
			By(site.SheafComplexMapTermMap.Read(cochain).AsFact().At(k)))
		linear := b.Have(
			"the induced map is linear on each module of cocycles",
			"∀W:A. W ∈ C.objects ⇒ module_homomorphism(R,«resCycles»(k,W),«targetCocycles»(k,W),e(k,W))",
			Derive(func(d *Argument) {
				W := d.FixAs[A]("W")
				object := d.Assume()
				T := Ep.Apply(W)
				src := d.Have(
					"sections of the source form a complex",
					"cochain_complex(R,E(W))",
					By(object, site.SheafComplexCochainComplex.Read(source).AsFact().At(W)))
				dst := d.Have(
					"sections of the target form a complex",
					"cochain_complex(R,E'(W))",
					By(object, site.SheafComplexCochainComplex.Read(target).AsFact().At(W)))
				component := d.Have(
					"the map on sections is a cochain map",
					"cochain_map(R,E(W),E'(W),λj:num. e(j,W))",
					By(object, site.SheafComplexMapCochainMap.Read(cochain).AsFact().At(W)))
				cocycles := d.Have(
					"the section map takes cocycles to cocycles",
					"∀u:H. u ∈ cocycles(E(W),k) ⇒ e(k,W,u) ∈ cocycles(E'(W),k)",
					By(
						dst,
						component,
						cochain_complex.CochainMapCocycles.Read(src).AsFact().At(
							T, d.TermAs[Fun2[Nat, H, N]]("λj:num. e(j,W)"), k)))
				d.Show(
					"restrict the section homomorphism to the two cocycle submodules",
					By(
						object,
						cocycles,
						site.SheafMapLinear.Read(termMap).AsFact().At(W),
						cochain_complex.CocyclesSubmodule.Read(src).AsFact().At(k),
						cochain_complex.CocyclesSubmodule.Read(dst).AsFact().At(k),
						At(module_homomorphism.HomRestrict, R,
							d.TermAs[ModuleOps[B, H]]("«complexTerm»(k,W)"),
							d.TermAs[ModuleOps[B, N]]("«targetTerm»(k,W)"),
							d.TermAs[Fun[H, N]]("e(k,W)"),
							d.TermAs[Set[H]]("cocycles(E(W),k)"),
							d.TermAs[Set[N]]("cocycles(E'(W),k)"))))
			}))
		natural := b.Have(
			"the cocycle maps commute with sheaf restriction",
			Statement{
				Binders:    "∀g:M. ∀u:H.",
				Hypotheses: []string{"g ∈ C.morphisms", "u ∈ «resCycles»(k,C.target(g)).carrier"},
				Conclusion: "e(k,C.source(g),r(k,g,u)) = r'(k,g,e(k,C.target(g),u))",
			},
			Derive(func(d *Argument) {
				g, u := d.FixAs[M]("g"), d.FixAs[H]("u")
				given := d.Assume()
				Q := d.TermAs[ComplexOps[B, H]]("E(C.target(g))")
				term := d.TermAs[ModuleOps[B, H]]("«complexTerm»(k,C.target(g))")
				cycle := d.Have(
					"the given section is a cocycle",
					"u ∈ cocycles(E(C.target(g)),k)",
					By(
						given,
						module_record.RestrictModuleFields.At(term,
							d.TermAs[Set[H]]("cocycles(E(C.target(g)),k)"))))
				inTerm := d.Have(
					"the cocycle is a valid section of the whole term",
					"u ∈ «complexTerm»(k,C.target(g)).carrier",
					By(
						cycle,
						cochain_complex.CocyclesKernel.At(Q, k),
						group_homomorphism.InKernel.At(
							d.TermAs[H]("E(C.target(g)).zero"),
							d.TermAs[Set[H]]("E(C.target(g)).terms(k)"),
							d.TermAs[Fun[H, H]]("E(C.target(g)).d(k)"), u),
						chain_complex.ComplexModuleDef.At(Q, k),
						module_record.ModCarrierDef))
				d.Show(
					"the section restriction law applies to that cocycle",
					By(given, inTerm, site.SheafMapNatural.Read(termMap).AsFact().At(g, u)))
			}))
		b.Show(
			"the induced morphism has linear components and is natural",
			By(
				linear,
				natural,
				site.SiteSheafMapDef.At(R, C,
					b.TermAs[Fun[A, ModuleOps[B, H]]]("«resCycles»(k)"), b.TermAs[Fun2[M, H, H]]("r(k)"),
					b.TermAs[Fun[A, ModuleOps[B, N]]]("«targetCocycles»(k)"), b.TermAs[Fun2[M, N, N]]("r'(k)"),
					b.TermAs[Fun2[A, H, N]]("e(k)"))))
	})
}
