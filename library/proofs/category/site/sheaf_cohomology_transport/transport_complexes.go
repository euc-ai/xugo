// transport_complexes.go — the transport of the complexes of sections and of
// their cohomology along an isomorphism of sites with points.
//
// The transport of cochains reads a cochain degree by degree, so maps of the
// modules of classes that are linear and commute with the differentials
// give a cochain map (godementTermwiseCochainMap). It commutes with the
// differentials and with maps of coefficients, carries the augmentation row
// to the augmentation row of the image, and is an isomorphism on each term,
// hence of the cohomology at each object.

package sheaf_cohomology_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_tree_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// godementTermwiseCochainMap — maps of the modules of classes of two
// Godement complexes, linear and commuting with the differentials, applied
// to a cochain degree by degree are a cochain map of the complexes of
// sections: on the cochains supported in degree n the map is the map of
// classes in degree n, inserted back in degree n, and it carries a
// differential, supported in degree n + 1, to the differential of its
// image.
var godementTermwiseCochainMap = godementTermwiseCochainMapThm{family.Add(registry.ProofEntry{
	Name: "godementTermwiseCochainMap",
	Key:  "prop_ba608a08bbe7cde2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀U U':A. " +
			"∀φ:(num → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). " +
			"∀Φ:((num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → " +
			"        num → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))).",
		Hypotheses: []string{
			"cochain_complex(R, «source complex»)",
			"cochain_complex(R, «target complex»)",
			"∀n:num. module_homomorphism(R, «source term»(n), «target term»(n), φ(n))",
			"∀n:num. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    s ∈ «source term»(n).carrier ⇒ " +
				"    φ(n + 1, «source differential»(n, s)) = «target differential»(n, φ(n, s))",
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). ∀m:num. Φ(γ, m) = φ(m, γ(m))",
		},
		Conclusion: "cochain_map(R, «source complex», «target complex», λn:num. Φ)",
		Abbrev: Abbrev{
			{Name: "source term", Text: "λm:num. godement_module(R, C, X, P, a, F, res, m, U)"},
			{Name: "target term", Text: "λm:num. godement_module(R, C', X', P', a', F', res', m, U')"},
			{Name: "source complex", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "target complex", Text: "godement_complex(R, C', X', P', a', F', res', U')"},
			{Name: "source differential", Text: "λm:num. godement_differential(R, C, X, P, a, F, res, m, U)"},
			{Name: "target differential", Text: "λm:num. " +
				"    godement_differential(R, C', X', P', a', F', res', m, U')"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		C2 *Expr[CategoryOps[A, M]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		F2 *Arrow[A, ModuleOps[B, E]],
		r2 *Arrow2[M, E, E],
		U, U2 *Expr[A],
		φ *Expr[Fun2[Nat, treeClass, targetTreeClass]],
		Φ *Expr[Fun[cochainTreeFamily, targetCochainTreeFamily]],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the source complex",
			"the target complex",
			"the linear term maps",
			"the differential squares",
			"Φ reads a cochain degree by degree")
		read := h[4]
		left := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«source complex»")
		right := b.TermAs[chain_complex.ComplexOps[B, targetCochainTreeFamily]]("«target complex»")
		zeros := b.Have(
			"each term maps its zero to zero",
			"∀m:num. φ(m, «source term»(m).zero) = «target term»(m).zero",
			Derive(func(c *Argument) {
				m := c.FixAs[Nat]("m")
				c.Show(
					"a linear map preserves zero",
					By(
						h[2].At(m),
						module_homomorphism.HomZero.At(
							R,
							c.TermAs[ModuleOps[B, treeClass]]("«source term»(m)"),
							c.TermAs[ModuleOps[B, targetTreeClass]]("«target term»(m)"),
							c.TermAs[Fun[treeClass, targetTreeClass]]("φ(m)"))))
			}))
		linear := b.Have(
			"Φ is linear on each supported term",
			"∀n:num. "+
				"    module_homomorphism(R, "+
				"        complex_module(«source complex», n), "+
				"        complex_module(«target complex», n), "+
				"        Φ)",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				src := c.TermAs[ModuleOps[B, treeClass]]("«source term»(n)")
				dst := c.TermAs[ModuleOps[B, targetTreeClass]]("«target term»(n)")
				sourceTerm := c.TermAs[ModuleOps[B, cochainTreeFamily]]("complex_module(«source complex», n)")
				targetTerm := c.TermAs[ModuleOps[B, targetCochainTreeFamily]]("complex_module(«target complex», n)")
				ev := c.TermAs[Fun[cochainTreeFamily, treeClass]](
					"λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). γ(n)")
				mapped := c.TermAs[Fun[treeClass, targetTreeClass]]("φ(n)")
				put := c.TermAs[Fun[targetTreeClass, targetCochainTreeFamily]](
					"λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). λm:num. " +
						"    COND(m = n, s, «target term»(m).zero)")
				classMap := c.Have(
					"the map on the active class is linear",
					"module_homomorphism(R, «source term»(n), «target term»(n), φ(n))",
					By(h[2].At(n)))
				leftOn := module_homomorphism.HomSource.Read(classMap)
				rightOn := module_homomorphism.HomTarget.Read(classMap)
				readLinear := c.Have(
					"evaluation at the support degree is linear",
					"module_homomorphism(R, "+
						"    complex_module(«source complex», n), "+
						"    «source term»(n), "+
						"    λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). γ(n))",
					By(
						h[0],
						leftOn,
						At(godement_complex.GodementDegreeEvaluation, R, C, X, P, a, F, res, n, U),
						module_homomorphism.ModuleIsomorphismDef.At(R, sourceTerm, src, ev)))
				putLinear := c.Have(
					"insertion at the support degree is linear",
					"module_homomorphism(R, "+
						"    «target term»(n), "+
						"    complex_module(«target complex», n), "+
						"    λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). λm:num. "+
						"        COND(m = n, s, «target term»(m).zero))",
					By(h[1], rightOn, godement_complex.GodementDegreeEvaluation.At(R, C2, X2, P2, a2, F2, r2, n, U2)))
				readMap := c.Have(
					"evaluation followed by the term map is linear",
					"module_homomorphism(R, "+
						"    complex_module(«source complex», n), "+
						"    «target term»(n), "+
						"    λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). φ(n, γ(n)))",
					By(
						readLinear,
						classMap,
						module_homomorphism.HomCompose.At(R, sourceTerm, src, dst, ev, mapped),
						functions.ComposeApply))
				readThenMap := c.TermAs[Fun[cochainTreeFamily, targetTreeClass]](
					"λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). φ(n, γ(n))")
				packed := c.TermAs[Fun[cochainTreeFamily, targetCochainTreeFamily]](
					"λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). λm:num. " +
						"    COND(m = n, φ(n, γ(n)), «target term»(m).zero)")
				packedLinear := c.Have(
					"inserting the mapped active class is linear",
					"module_homomorphism(R, "+
						"    complex_module(«source complex», n), "+
						"    complex_module(«target complex», n), "+
						"    λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). λm:num. "+
						"        COND(m = n, φ(n, γ(n)), «target term»(m).zero))",
					By(
						readMap,
						putLinear,
						module_homomorphism.HomCompose.At(R, sourceTerm, dst, targetTerm, readThenMap, put),
						functions.ComposeApply))
				agrees := c.Have(
					"Φ inserts the mapped active class on the cochains supported in degree n",
					Statement{
						Binders: "∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
						Hypotheses: []string{
							"γ ∈ complex_module(«source complex», n).carrier",
						},
						Conclusion: "Φ(γ) = λm:num. COND(m = n, φ(n, γ(n)), «target term»(m).zero)",
					},
					Derive(func(d *Argument) {
						γ := d.FixAs[cochainTreeFamily]("γ")
						in := d.Assume()
						d.Do(Funext())
						m := d.FixAs[Nat]("m")
						supp := d.Have(
							"an off-degree entry has source value zero",
							"m ≠ n ⇒ γ(m) = «source term»(m).zero",
							By(in, At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, γ)))
						d.Show(
							"evaluate the active component and use zero preservation elsewhere",
							By(supp, read.At(γ, m), zeros.At(m)))
					}))
				c.Show(
					"linear maps agreeing on the source carrier have the same linearity law",
					By(
						packedLinear,
						agrees,
						module_homomorphism.HomCongruence.At(R, sourceTerm, targetTerm, packed, Φ)))
			}))
		commutes := b.Have(
			"Φ commutes with the differentials",
			Statement{
				Binders: "∀n:num. ∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"γ ∈ «source complex».terms(n)",
				},
				Conclusion: "Φ(«source complex».d(n, γ)) = «target complex».d(n, Φ(γ))",
			},
			Derive(func(c *Argument) {
				n, γ := c.FixAs[Nat]("n"), c.FixAs[cochainTreeFamily]("γ")
				in := c.Assume()
				carrier := c.Have(
					"the active term is a carrier class",
					"γ(n) ∈ «source term»(n).carrier",
					By(
						in,
						chain_complex.ComplexModuleDef,
						module_record.ModCarrierDef,
						At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, γ)))
				square := c.Have(
					"the term differential square commutes on the active component",
					"φ(n + 1, «source differential»(n, γ(n))) = «target differential»(n, φ(n, γ(n)))",
					By(carrier, h[3].At(n, c.TermAs[treeClass]("γ(n)"))))
				c.Do(Funext())
				m := c.FixAs[Nat]("m")
				sourcePack := c.Have(
					"the source differential is supported in degree n plus one",
					"«source complex».d(n, γ, m) = "+
						"COND(m = n + 1, «source differential»(n, γ(n)), «source term»(m).zero)",
					Simp(
						Fwd(godement_complex.GodementComplexDef),
						Fwd(cochain_complex.SupportedComplexDef),
						Fwd(chain_complex.ComplexDifferentialDef)),
					Basic())
				targetPack := c.Have(
					"the target differential is supported in the same degree",
					"«target complex».d(n, Φ(γ), m) = "+
						"COND(m = n + 1, «target differential»(n, Φ(γ, n)), «target term»(m).zero)",
					Simp(
						Fwd(godement_complex.GodementComplexDef),
						Fwd(cochain_complex.SupportedComplexDef),
						Fwd(chain_complex.ComplexDifferentialDef)),
					Basic())
				degreeRead := read.At(γ, n)
				diffRead := read.At(c.TermAs[cochainTreeFamily]("«source complex».d(n, γ)"), m)
				c.Cases(c.Term("m = n + 1"))
				c.When(
					"at the differential degree the two maps agree by the term square",
					func(d *Argument, on Fact) {
						d.Show(
							"evaluate both packed differential families on their active degree",
							By(on, sourcePack, targetPack, degreeRead, diffRead, square))
					})
				c.Otherwise(
					"outside the differential degree the maps preserve zero",
					func(d *Argument, off Fact) {
						d.Show(
							"both packed differential values are zero there",
							By(off, sourcePack, targetPack, diffRead, zeros.At(m)))
					})
			}))
		b.Show(
			"Φ is linear on the terms and commutes with the coboundaries",
			By(
				linear,
				commutes,
				cochain_complex.CochainMapDef.At(R, left, right,
					b.TermAs[Fun2[Nat, cochainTreeFamily, targetCochainTreeFamily]]("λn:num. Φ"))))
	}),
})}

// godementTransportCochain — the transport of cochains is a cochain map when
// the transports of classes are linear and commute with the differentials:
// it reads a cochain degree by degree (godementTransportCoordinate), so
// godementTermwiseCochainMap applies.
var godementTransportCochain = godementTransportCochainThm{family.Add(registry.ProofEntry{
	Name: "godementTransportCochain",
	Key:  "prop_8e550fc2abecbc35",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀C':category_ops(A,M). " +
			"∀J':(A→set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I→A→set(Z)). " +
			"∀a':(I→M→Z→Z). " +
			"∀F':(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀Θ:functor_ops(A,M,A,M). " +
			"∀θ:(A→D→E). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A.",
		Hypotheses: []string{
			"cochain_complex(R,«source complex»)",
			"cochain_complex(R,«target complex»)",
			"∀n:num. module_homomorphism(R,«source term»(n),«target term»(n),«term transport»(n))",
			"∀n:num. ∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    s∈«source term»(n).carrier ⇒ " +
				"    «term transport»(n+1,«source differential»(n,s))=«target differential»(n,«term transport»( " +
				"            n,s))",
		},
		Conclusion: "cochain_map(R,«source complex»,«target complex»,λn:num. «site cochain transport»)",
		Abbrev: Abbrev{
			{Name: "source term", Text: "λm:num. godement_module(R,C,X,P,a,F,res,m,U)"},
			{Name: "target term", Text: "λm:num. godement_module(R,C',X',P',a',F',res',m,Θ.obj(U))"},
			{Name: "source complex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "target complex", Text: "godement_complex(R,C',X',P',a',F',res',Θ.obj(U))"},
			{Name: "site cochain transport", Text: "godement_complex_transport( " +
				"    R,C',X',P',a',F',res',X,P,Θ,θ,β,μ,U)"},
			{Name: "term transport", Text: "λm:num. λx:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    «site cochain transport»(λk:num. x,m)"},
			{Name: "source differential", Text: "λm:num. godement_differential(R,C,X,P,a,F,res,m,U)"},
			{Name: "target differential", Text: "λm:num. " +
				"    godement_differential(R,C',X',P',a',F',res',m,Θ.obj(U))"},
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
		Cp *Expr[CategoryOps[A, M]],
		Jp *Arrow2[A, Set[M], Bool],
		Y *Expr[Set[I]],
		Q *Expr[Fun3[I, A, Z, Bool]],
		ap *Expr[Fun3[I, M, Z, Z]],
		Fp *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		given Fact,
	) {
		read := b.Have(
			"the transport reads a cochain degree by degree",
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). ∀m:num. "+
				"    «site cochain transport»(γ, m) = «term transport»(m, γ(m))",
			Derive(func(c *Argument) {
				γ, m := c.FixAs[cochainTreeFamily]("γ"), c.FixAs[Nat]("m")
				c.Show(
					"the transport reads a cochain in each degree at its class there",
					By(At(godementTransportCoordinate, R, X, P, Cp, Y, Q, ap, Fp, rp, Θ, θ, β, μ, U, m, γ)))
			}))
		b.Show(
			"the transports of the classes, applied degree by degree",
			By(
				given,
				read,
				At(
					godementTermwiseCochainMap,
					R,
					C,
					X,
					P,
					a,
					F,
					res,
					Cp,
					Y,
					Q,
					ap,
					Fp,
					rp,
					U,
					b.Term("Θ.obj(U)"),
					b.Term("«term transport»"),
					b.Term("«site cochain transport»"))))
	}),
})}

// godementTransportDifferential — the transport of classes commutes with the
// differential of the resolution.
var godementTransportDifferential = godementTransportDifferentialThm{family.Add(registry.ProofEntry{
	Name: "godementTransportDifferential",
	Key:  "prop_c1e5a7979b52ab17",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀C':category_ops(A,M). " +
			"∀J':(A→set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I→A→set(Z)). " +
			"∀a':(I→M→Z→Z). " +
			"∀F':(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀Θ:functor_ops(A,M,A,M). " +
			"∀θ:(A→D→E). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"U∈C.objects",
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"s∈«source term»(n).carrier",
		},
		Conclusion: "«term transport»(n+1,«source differential»(n,s))=«target differential»( " +
			"    n,«term transport»(n,s))",
		Abbrev: Abbrev{
			{Name: "source term", Text: "λm:num. godement_module(R,C,X,P,a,F,res,m,U)"},
			{Name: "target term", Text: "λm:num. godement_module(R,C',X',P',a',F',res',m,Θ.obj(U))"},
			{Name: "site cochain transport", Text: "godement_complex_transport( " +
				"    R,C',X',P',a',F',res',X,P,Θ,θ,β,μ,U)"},
			{Name: "term transport", Text: "λm:num. λx:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    «site cochain transport»(λk:num. x,m)"},
			{Name: "source differential", Text: "λm:num. godement_differential(R,C,X,P,a,F,res,m,U)"},
			{Name: "target differential", Text: "λm:num. " +
				"    godement_differential(R,C',X',P',a',F',res',m,Θ.obj(U))"},
			{Name: "source classes", Text: "godement_class(R,C,X,P,a,F,res)"},
			{Name: "target classes", Text: "godement_class(R,C',X',P',a',F',res')"},
			{Name: "source faces", Text: "λk:num. " +
				"λj:num. " +
				"λδ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    ⋃{«source classes»(k+1,U,godement_coface(U,j,t)):set( " +
				"            (prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))) | " +
				"        t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        t∈δ}"},
			{Name: "target faces", Text: "λk:num. " +
				"λj:num. " +
				"λδ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))). " +
				"    ⋃{«target classes»(k+1,Θ.obj(U),godement_coface(Θ.obj(U),j,t)):set( " +
				"            (prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))) | " +
				"        t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | " +
				"        t∈δ}"},
			{Name: "source summand", Text: "λk:num. " +
				"λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λi:num. " +
				"    «source term»(k+1).smul(alternating_sign(R.one,R.neg,i),«source faces»(k,i,s))"},
			{Name: "target summand", Text: "λk:num. " +
				"λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))). " +
				"λi:num. " +
				"    «target term»(k+1).smul(alternating_sign(R.one,R.neg,i),«target faces»(k,i,s))"},
			{Name: "source sum", Text: "λk:num. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    module_sum(«source term»(k+1).add,«source term»(k+1).zero,0..k+1,«source summand»(k,s))"},
			{Name: "target sum", Text: "λk:num. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))). " +
				"    module_sum(«target term»(k+1).add,«target term»(k+1).zero,0..k+1,«target summand»(k,s))"},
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
		Cp *Expr[CategoryOps[A, M]],
		Jp *Arrow2[A, Set[M], Bool],
		Y *Expr[Set[I]],
		Q *Expr[Fun3[I, A, Z, Bool]],
		ap *Expr[Fun3[I, M, Z, Z]],
		Fp *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n *Expr[Nat],
		s *Expr[treeClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the site transport",
			"the point transport",
			"the original object",
			"source coverage",
			"each source index is a point",
			"source module presheaf",
			"the source class")
		target := b.Conjuncts(
			b.Have(
				"the target has a coverage, a family of points and a presheaf of modules",
				"coverage(C', J') ∧ «targetSitePoints» ∧ module_site_presheaf(R, C', F', res')",
				By(h[0], h[1], h[3], h[4], h[5], site_isomorphism.SiteTransportTarget)),
			"the target coverage",
			"each target index is a point",
			"the target presheaf")
		next := b.TermAs[Nat]("n+1")
		V := b.TermAs[A]("Θ.obj(U)")
		targetObj := b.Have(
			"the image of U is a target object",
			"Θ.obj(U)∈C'.objects",
			By(
				h[2],
				category.FunctorObjectImage.Read(category.IsomorphismOfCategoriesFunctor.Read(
					site_isomorphism.IsomorphismOfSitesCategories.Read(
						site_isomorphism.SiteTransportSites.Read(h[0])))).AsFact().At(
					U)))
		current := b.Have(
			"transport in degree n is linear",
			"module_homomorphism(R,«source term»(n),«target term»(n),«term transport»(n))",
			By(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				h[5],
				target[0],
				target[1],
				target[2],
				At(
					godementTransportClassLinearity,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					Cp,
					Jp,
					Y,
					Q,
					ap,
					Fp,
					rp,
					Θ,
					θ,
					β,
					μ,
					U,
					n)))
		linear := b.Have(
			"transport in the successor degree is linear",
			"module_homomorphism(R,«source term»(n+1),«target term»(n+1),«term transport»(n+1))",
			By(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				h[5],
				target[0],
				target[1],
				target[2],
				At(
					godementTransportClassLinearity,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					Cp,
					Jp,
					Y,
					Q,
					ap,
					Fp,
					rp,
					Θ,
					θ,
					β,
					μ,
					U,
					next)))
		sourceSums := b.Conjuncts(
			b.Simplified(GroupPremises(
				h[2],
				h[3],
				h[4],
				h[5],
				At(godement_complex.GodementDifferentialValues, R, C, J, X, P, a, F, res, n, U))),
			"linearity of the source differential",
			"the source alternating sum")[1]
		targetSums := b.Conjuncts(
			b.Simplified(GroupPremises(
				targetObj,
				target[0],
				target[1],
				target[2],
				godement_complex.GodementDifferentialValues.At(R, Cp, Jp, Y, Q, ap, Fp, rp, n, V))),
			"linearity of the target differential",
			"the target alternating sum")[1]
		sourceOn := module_homomorphism.HomSource.Read(linear)
		signs := comm_ring.AlternatingSignIn.Read(module.RingOn.Read(sourceOn)).AsFact()
		image := b.TermAs[targetTreeClass]("«term transport»(n,s)")
		imageIn := b.Have(
			"the image class belongs to the target carrier",
			"«term transport»(n,s)∈«target term»(n).carrier",
			By(h[6], module_homomorphism.HomIn.Read(current).AsFact().At(s)))
		idx := b.TermAs[Set[Nat]]("0..n+1")
		src := b.TermAs[ModuleOps[B, treeClass]]("«source term»(n+1)")
		dst := b.TermAs[ModuleOps[B, targetTreeClass]]("«target term»(n+1)")
		f := b.TermAs[Fun[treeClass, targetTreeClass]]("«term transport»(n+1)")
		summands := b.Have(
			"the source summands lie in the carrier and their images are the corresponding target summands",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i ∈ 0 .. n + 1",
				},
				Conclusion: "«source summand»(n, s, i) ∈ «source term»(n + 1).carrier ∧ " +
					"«term transport»(n + 1, «source summand»(n, s, i)) = " +
					"«target summand»(n, «term transport»(n, s), i)",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				bound := c.Have(
					"the index lies in the coface range",
					"i≤n+1",
					By(c.Assume(), num_segment.MembershipFromZero.At(i, next)))
				source := c.Conjuncts(
					c.Simplified(
						GroupPremises(
							h[3], h[4], h[5], bound, At(godement_complex.GodementCofaces, R, C, J, X, P, a, F, res, n, i))),
					"the source coface is a sheaf map",
					"its representative formula")[0]
				faceMap := c.Have(
					"the source coface is linear at U",
					"module_homomorphism(R,«source term»(n),«source term»(n+1),«source faces»(n,i))",
					By(h[2], site.SheafMapLinear.Read(source).AsFact().At(U)))
				faceIn := c.Have(
					"the coface lies in the carrier of the next term",
					"«source faces»(n,i,s)∈«source term»(n+1).carrier",
					By(h[6], module_homomorphism.HomIn.Read(faceMap).AsFact().At(s)))
				square := c.Have(
					"transport commutes with this coface",
					"«term transport»(n+1,«source faces»(n,i,s))=«target faces»(n,i,«term transport»(n,s))",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						h[5],
						target[0],
						target[1],
						target[2],
						h[6],
						bound,
						At(
							godementTransportCofaceClasses,
							R,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							Cp,
							Jp,
							Y,
							Q,
							ap,
							Fp,
							rp,
							Θ,
							θ,
							β,
							μ,
							U,
							n,
							i,
							s)))
				sign := c.TermAs[B]("alternating_sign(R.one,R.neg,i)")
				face := c.TermAs[treeClass]("«source faces»(n,i,s)")
				c.Show(
					"scale the coface by its sign and use linearity of the coefficient map",
					By(
						signs.At(i),
						faceIn,
						square,
						module.SmulIn.Read(sourceOn).AsFact().At(sign, face),
						module_homomorphism.HomSmul.Read(linear).AsFact().At(sign, face)))
			}))
		sourceIn := b.Have(
			"every source summand lies in its carrier",
			"∀i:num. i∈(0..n+1) ⇒ «source summand»(n,s,i)∈«source term»(n+1).carrier",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				in := c.Assume()
				facts := c.Simplified(GroupPremises(in, summands.At(i)))
				c.Show(
					"take membership from the summand law",
					By(facts))
			}))
		equalSummands := b.Have(
			"the images are termwise equal to the target summands",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i ∈ 0 .. n + 1",
				},
				Conclusion: "«term transport»(n + 1, «source summand»(n, s, i)) = " +
					"«target summand»(n, «term transport»(n, s), i)",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				in := c.Assume()
				facts := c.Simplified(GroupPremises(in, summands.At(i)))
				c.Show(
					"take the equality from the summand law",
					By(facts))
			}))
		push := b.Have(
			"the linear coefficient map carries the source sum to the sum of the images",
			"«term transport»(n+1,«source sum»(n,s))=module_sum( "+
				"    «target term»(n+1).add,«target term»(n+1).zero,0..n+1,λi:num. «term transport»(n+1,«source summand»(n,s,i)))",
			By(
				linear,
				sourceIn,
				num_segment.Finite.At(b.Ctx().Nat(0), next),
				module_homomorphism.HomSum.At(
					R, src, dst, f, idx, b.TermAs[Fun[Nat, treeClass]]("«source summand»(n,s)"))))
		value := b.Have(
			"the target sum is the sum of the mapped source summands",
			"module_sum(«target term»(n+1).add,«target term»(n+1).zero,0..n+1,λi:num. «term transport»(n+1,«source summand»(n,s,i)))=«target sum»( "+
				"    n,«term transport»(n,s))",
			By(
				equalSummands,
				finite_sum.ModuleSumCongruence.At(b.TermAs[Op[targetTreeClass]]("«target term»(n+1).add"),
					b.TermAs[targetTreeClass]("«target term»(n+1).zero"), idx,
					b.TermAs[Fun[Nat, targetTreeClass]]("λi:num. «term transport»(n+1,«source summand»(n,s,i))"),
					b.TermAs[Fun[Nat, targetTreeClass]]("«target summand»(n,«term transport»(n,s))"))))
		b.Show(
			"the two alternating differentials commute with the coefficient map",
			By(h[6], imageIn, sourceSums.At(s), targetSums.At(image), push, value))
	}),
})}

// godementTransportCoefficientSquareAt verifies the transport and coefficient square on one cochain coordinate.
var godementTransportCoefficientSquareAt = godementTransportCoefficientSquareAtThm{family.Add(registry.ProofEntry{
	Name: "godementTransportCoefficientSquareAt",
	Key:  "prop_486e0194038064c0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀C':category_ops(A,M). " +
			"∀J':(A→set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I→A→set(Z)). " +
			"∀a':(I→M→Z→Z). " +
			"∀F':(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀Θ:functor_ops(A,M,A,M). " +
			"∀θ:(A→D→E). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀K:(A→module_ops(B,N)). " +
			"∀r:(M→N→N). " +
			"∀K':(A→module_ops(B,G)). " +
			"∀r':(M→G→G). " +
			"∀χ:(A→N→G). " +
			"∀φ:(A→D→N). " +
			"∀φ':(A→E→G). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))).",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"U∈C.objects",
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"site_transport(R,C,J,K,r,C',J',K',r',Θ,χ)",
			"module_site_presheaf(R,C,K,r)",
			"module_site_presheaf(R,C',K',r')",
			"site_sheaf_map(R,C,F,res,K,r,φ)",
			"site_sheaf_map(R,C',F',res',K',r',φ')",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈F(W).carrier ⇒ χ(W,φ(W,s))=φ'(Θ.obj(W),θ(W,s))",
			"γ(n)∈«source term»(n).carrier",
		},
		Conclusion: "«bottom transport»(«source coefficients»(γ),n)=«target coefficients»( " +
			"    «top transport»(γ),n)",
		Abbrev: Abbrev{
			{Name: "source objects", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod(num,num→prod(I,Z)). " +
				"    fst(τ(w))"},
			{Name: "source paths", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_paths(X,P,U,«source objects»(τ))"},
			{Name: "target trees", Text: "godement_trees(C',X',P',F',n,Θ.obj(U))"},
			{Name: "target class at", Text: "λτ':(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"    godement_class(R,C',X',P',a',F',res',n,Θ.obj(U),τ')"},
			{Name: "source class at", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_class(R,C,X,P,a,F,res,n,U,τ)"},
			{Name: "source term", Text: "λm:num. godement_module(R,C,X,P,a,F,res,m,U)"},
			{Name: "target term", Text: "λm:num. godement_module(R,C',X',P',a',F',res',m,Θ.obj(U))"},
			{Name: "normalized tree", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λp:prod(num,num→prod(I,Z)). " +
				"    (fst(t(p)),fst(snd(t(p))),COND(fst(p)=n+1,snd(snd(t(p))),F(fst(t(p))).zero))"},
			{Name: "source coefficient tree", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λp:prod(num,num→prod(I,Z)). " +
				"    (fst(t(p)),fst(snd(t(p))),φ(fst(t(p)),snd(snd(t(p)))))"},
			{Name: "target coefficient tree", Text: "λt':(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λp:prod(num,num→prod(I,Z)). " +
				"    (fst(t'(p)),fst(snd(t'(p))),φ'(fst(t'(p)),snd(snd(t'(p)))))"},
			{Name: "coefficient objects", Text: "λt:prod(num,num→prod(I,Z))→prod(A,prod(Z,N)). " +
				"λp:prod(num,num→prod(I,Z)). " +
				"    fst(t(p))"},
			{Name: "coefficient tree transport", Text: "λt:prod(num,num→prod(I,Z))→prod(A,prod(Z,N)). " +
				"λt':prod(num,num→prod(I,Z))→prod(A,prod(Z,G)). " +
				"∀p:prod(num,num→prod(I,Z)). " +
				"∀L:num. " +
				"    0<L ∧ L≤n+1 ∧ p∈godement_paths(X,P,U,«coefficient objects»(t),L) ⇒ " +
				"    t'(«pathImage»(β, μ, U, «coefficient objects»(t), p)) = «nodeImage»(Θ, μ, χ, t, p)"},
			{Name: "top transport", Text: "godement_complex_transport(R,C',X',P',a',F',res',X,P,Θ,θ,β,μ,U)"},
			{Name: "bottom transport", Text: "godement_complex_transport(R,C',X',P',a',K',r',X,P,Θ,χ,β,μ,U)"},
			{Name: "source coefficients", Text: "godement_complex_map(R,C,X,P,a,K,r,U,φ)"},
			{Name: "target coefficients", Text: "godement_complex_map(R,C',X',P',a',K',r',Θ.obj(U),φ')"},
			{Name: "bottom source term", Text: "godement_module(R,C,X,P,a,K,r,n,U)"},
			{Name: "bottom target class", Text: "godement_class(R,C',X',P',a',K',r',n,Θ.obj(U))"},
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
		Cp *Expr[CategoryOps[A, M]],
		Jp *Arrow2[A, Set[M], Bool],
		Xp *Expr[Set[I]],
		Pp *Expr[Fun3[I, A, Z, Bool]],
		ap *Expr[Fun3[I, M, Z, Z]],
		Fp *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		K *Arrow[A, ModuleOps[B, N]],
		r *Arrow2[M, N, N],
		Kp *Arrow[A, ModuleOps[B, G]],
		rkp *Arrow2[M, G, G],
		χ *Arrow2[A, N, G],
		φ *Arrow2[A, D, N],
		phip *Arrow2[A, E, G],
		U *Expr[A],
		n *Expr[Nat],
		γ *Expr[sourceGodementCochain],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the top site transport",
			"the point transport",
			"the source object",
			"source coverage",
			"each source index is a point",
			"the source presheaf",
			"the bottom site transport",
			"the new source presheaf",
			"the new target presheaf",
			"the source coefficient map",
			"the target coefficient map",
			"the square on sections",
			"the active source class")
		target := b.Conjuncts(
			b.Have(
				"the target has a coverage, a family of points and a presheaf of modules",
				"coverage(C', J') ∧ «targetSitePoints» ∧ module_site_presheaf(R, C', F', res')",
				By(h[0], h[1], h[3], h[4], h[5], site_isomorphism.SiteTransportTarget)),
			"the target coverage",
			"each target index is a point",
			"the target presheaf")
		V := b.TermAs[A]("Θ.obj(U)")
		imageObject := b.Have(
			"the image is a target object",
			"Θ.obj(U)∈C'.objects",
			By(
				h[2],
				category.FunctorObjectImage.Read(category.IsomorphismOfCategoriesFunctor.Read(
					site_isomorphism.IsomorphismOfSitesCategories.Read(
						site_isomorphism.SiteTransportSites.Read(h[0])))).AsFact().At(
					U)))
		representatives := b.Conjuncts(
			GroupPremises(
				h[3],
				h[4],
				h[5],
				h[2],
				At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n, U)),
			"a valid tree is in its own class",
			"carrier classes have a representative",
			"any representative is valid and generates its class")
		σ := b.TermAs[treeClass]("γ(n)")
		original, contained := b.ObtainAs[germTree](
			"choose a representative of the active source class",
			"∃s:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). s∈γ(n)",
			By(h[12], representatives[1].At(σ)))
		valid := b.Have(
			"the representative is valid and generates the class",
			"s∈«godementTrees»(n, U) ∧ γ(n)=«source class at»(s)",
			By(h[12], contained, representatives[2].At(σ, original)))
		t := b.TermAs[germTree]("«normalized tree»(s)")
		normal := b.Conjuncts(
			GroupPremises(
				h[5],
				valid,
				At(godement_tree_transport.GodementTransportNormalizedTree, R, C, X, P, a, F, res, n, U, original)),
			"the normalized tree is valid",
			"normalization does not change the class",
			"all checked sections are in their carrier")
		member := b.Have(
			"the normalized tree belongs to the original class",
			"«normalized tree»(s)∈γ(n)",
			By(valid, normal[0], normal[1], representatives[0].At(t)))
		tp, raw := b.ObtainAs[targetGermTree](
			"choose a transported tree",
			"∃y:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). «treeTransport»(«normalized tree»(s),y)",
			By(
				h[1],
				h[2],
				normal[0],
				At(
					godement_tree_transport.GodementTransportTreeWitness,
					C,
					X,
					P,
					a,
					F,
					Xp,
					Pp,
					ap,
					Θ,
					θ,
					β,
					μ,
					U,
					n,
					t)))
		image := b.Have(
			"the image cochain coordinate is the class of the transported tree",
			"«top transport»(γ,n)=«target class at»(y) ∧ «top transport»(γ,n)∈«target term»(n).carrier",
			By(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				h[5],
				target[0],
				target[1],
				target[2],
				h[12],
				member,
				raw,
				At(
					godementTransportClassValue,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					Cp,
					Jp,
					Xp,
					Pp,
					ap,
					Fp,
					rp,
					Θ,
					θ,
					β,
					μ,
					U,
					n,
					γ,
					t,
					tp)))
		imageValid := b.Have(
			"the transported tree is valid",
			"y∈«target trees»",
			By(
				h[0],
				h[1],
				h[2],
				normal[0],
				raw,
				At(
					godement_tree_transport.GodementTransportTreeValid,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					Cp,
					Jp,
					Xp,
					Pp,
					ap,
					Fp,
					rp,
					Θ,
					θ,
					β,
					μ,
					U,
					n,
					t,
					tp)))
		targetReps := b.Conjuncts(
			GroupPremises(
				target[0],
				target[1],
				target[2],
				imageObject,
				godement_terms.GodementLevelClassRepresented.At(
					R, Cp, Jp, Xp, Pp, ap, Fp, rp, n, V)),
			"a valid image tree belongs to its own class",
			"target carrier classes have representatives",
			"target representatives generate their classes")
		imageMember := b.Have(
			"the transported tree represents the transported cochain entry",
			"y∈«top transport»(γ,n)",
			By(image, imageValid, targetReps[0].At(tp)))
		sourceRep := b.Have(
			"the mapped source tree represents the coefficient image",
			"«source coefficients»(γ,n)∈«bottom source term».carrier ∧ "+
				"«source coefficient tree»(«normalized tree»(s))∈«source coefficients»(γ,n)",
			By(
				h[3],
				h[4],
				h[5],
				h[7],
				h[9],
				h[2],
				h[12],
				member,
				godementCochainCoefficientRepresentative.At(
					R, C, X, P, a, F, res, K, r, φ, J, n, U, γ, t)))
		right := b.Have(
			"transport followed by the coefficient map is represented by the mapped target tree",
			"«target coefficients»(«top transport»(γ),n)=«bottom target class»(«target coefficient tree»(y))",
			By(
				target[0],
				target[1],
				target[2],
				h[8],
				h[10],
				imageObject,
				image,
				imageMember,
				godementCochainCoefficientRepresentative.At(
					R,
					Cp,
					Xp,
					Pp,
					ap,
					Fp,
					rp,
					Kp,
					rkp,
					phip,
					Jp,
					n,
					V,
					b.TermAs[targetCochainTreeFamily]("«top transport»(γ)"),
					tp)))
		mappedRaw := b.Have(
			"mapping coefficients preserves the transported representative relation",
			"«coefficient tree transport»( "+
				"    «source coefficient tree»(«normalized tree»(s)),«target coefficient tree»(y))",
			By(
				raw,
				normal[2],
				h[11],
				At(
					godement_tree_transport.GodementTransportCoefficientTrees,
					C,
					X,
					P,
					F,
					Θ,
					θ,
					β,
					μ,
					χ,
					φ,
					phip,
					U,
					n,
					t,
					tp)))
		left := b.Have(
			"the coefficient map followed by transport is represented by that same tree",
			"«bottom transport»(«source coefficients»(γ),n)=«bottom target class»( "+
				"    «target coefficient tree»(y))",
			By(
				h[6],
				h[1],
				h[2],
				h[3],
				h[4],
				h[7],
				target[0],
				target[1],
				h[8],
				sourceRep,
				mappedRaw,
				godementTransportClassValue.At(
					R,
					C,
					J,
					X,
					P,
					a,
					K,
					r,
					Cp,
					Jp,
					Xp,
					Pp,
					ap,
					Kp,
					rkp,
					Θ,
					χ,
					β,
					μ,
					U,
					n,
					b.TermAs[Fun[Nat, Set[transportCoefficientTree]]]("«source coefficients»(γ)"),
					b.TermAs[transportCoefficientTree]("«source coefficient tree»(«normalized tree»(s))"),
					b.TermAs[transportCoefficientImageTree]("«target coefficient tree»(y)"))))
		b.Show(
			"both cochain coordinates are the class of the same tree",
			By(left, right))
	}),
})}

// godementTransportCoefficientSquare gives naturality of cochain transport with respect to compatible coefficient maps.
var godementTransportCoefficientSquare = godementTransportCoefficientSquareThm{family.Add(registry.ProofEntry{
	Name: "godementTransportCoefficientSquare",
	Key:  "prop_4e541c1f08d50475",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀C':category_ops(A,M). " +
			"∀J':(A→set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I→A→set(Z)). " +
			"∀a':(I→M→Z→Z). " +
			"∀F':(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀Θ:functor_ops(A,M,A,M). " +
			"∀θ:(A→D→E). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀K:(A→module_ops(B,N)). " +
			"∀r:(M→N→N). " +
			"∀K':(A→module_ops(B,G)). " +
			"∀r':(M→G→G). " +
			"∀χ:(A→N→G). " +
			"∀φ:(A→D→N). " +
			"∀φ':(A→E→G). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"U∈C.objects",
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"site_transport(R,C,J,K,r,C',J',K',r',Θ,χ)",
			"module_site_presheaf(R,C,K,r)",
			"module_site_presheaf(R,C',K',r')",
			"site_sheaf_map(R,C,F,res,K,r,φ)",
			"site_sheaf_map(R,C',F',res',K',r',φ')",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈F(W).carrier ⇒ χ(W,φ(W,s))=φ'(Θ.obj(W),θ(W,s))",
			"γ ∈ «source complex».terms(n)",
		},
		Conclusion: "«bottom transport»(«source coefficients»(γ)) = " +
			"«target coefficients»(«top transport»(γ))",
		Abbrev: Abbrev{
			{Name: "source term", Text: "λm:num. godement_module(R,C,X,P,a,F,res,m,U)"},
			{Name: "top transport", Text: "godement_complex_transport(R,C',X',P',a',F',res',X,P,Θ,θ,β,μ,U)"},
			{Name: "bottom transport", Text: "godement_complex_transport(R,C',X',P',a',K',r',X,P,Θ,χ,β,μ,U)"},
			{Name: "source coefficients", Text: "godement_complex_map(R,C,X,P,a,K,r,U,φ)"},
			{Name: "target coefficients", Text: "godement_complex_map(R,C',X',P',a',K',r',Θ.obj(U),φ')"},
			{Name: "source complex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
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
		Cp *Expr[CategoryOps[A, M]],
		Jp *Arrow2[A, Set[M], Bool],
		Xp *Expr[Set[I]],
		Pp *Expr[Fun3[I, A, Z, Bool]],
		ap *Expr[Fun3[I, M, Z, Z]],
		Fp *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		K *Arrow[A, ModuleOps[B, N]],
		r *Arrow2[M, N, N],
		Kp *Arrow[A, ModuleOps[B, G]],
		rkp *Arrow2[M, G, G],
		χ *Arrow2[A, N, G],
		φ *Arrow2[A, D, N],
		phip *Arrow2[A, E, G],
		U *Expr[A],
		n *Expr[Nat],
		γ *Expr[cochainTreeFamily],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the top site transport",
			"the point transport",
			"the source object",
			"source coverage",
			"each source index is a point",
			"the source presheaf",
			"the bottom site transport",
			"the new source presheaf",
			"the new target presheaf",
			"the source coefficient map",
			"the target coefficient map",
			"the square on sections",
			"γ is a cochain of degree n")
		in := h[12]
		coordinates := b.Have(
			"every coordinate is in its source class module",
			"∀m:num. γ(m)∈«source term»(m).carrier",
			By(
				h[3],
				h[4],
				h[5],
				h[2],
				in,
				At(godementSupportedCoordinatesIn, R, C, J, X, P, a, F, res, U, n, γ)))
		b.Do(Funext())
		m := b.FixAs[Nat]("m")
		b.Show(
			"use the transport square on each coordinate",
			By(
				given,
				coordinates.At(m),
				At(
					godementTransportCoefficientSquareAt,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					Cp,
					Jp,
					Xp,
					Pp,
					ap,
					Fp,
					rp,
					Θ,
					θ,
					β,
					μ,
					K,
					r,
					Kp,
					rkp,
					χ,
					φ,
					phip,
					U,
					m,
					γ)))
	}),
})}

// godementTransportAugmentationRows gives the sheaf transports and squares of the two augmented Godement rows.
var godementTransportAugmentationRows = godementTransportAugmentationRowsThm{family.Add(registry.ProofEntry{
	Name: "godementTransportAugmentationRows",
	Key:  "prop_6f004e6d5ebea39c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀C':category_ops(A,M). " +
			"∀J':(A→set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I→A→set(Z)). " +
			"∀a':(I→M→Z→Z). " +
			"∀F':(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀Θ:functor_ops(A,M,A,M). " +
			"∀θ:(A→D→E). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z).",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"∀W:A. ∀n:num. " +
				"    W∈C.objects ⇒ module_isomorphism(R,«level»(n,W),«levelImage»(n,Θ.obj(W)),«class action»(n,W))",
		},
		Conclusion: "«term transport»(0) ∧ " +
			"«cycle transport» ∧ " +
			"(«unit square») ∧ " +
			"«differential square»(0,1)",
		Abbrev: Abbrev{
			{Name: "level", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "resAt", Text: "godement_restriction(R,C,X,P,a,F,res)"},
			{Name: "dif", Text: "godement_differential(R,C,X,P,a,F,res)"},
			{Name: "unitAt", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "cycles", Text: "λW:A. group_kernel(«level»(2,W).zero,«level»(1,W).carrier,«dif»(1,W))"},
			{Name: "cycleModule", Text: "λW:A. restrict_module(«level»(1,W),«cycles»(W))"},
			{Name: "levelImage", Text: "godement_module(R,C',X',P',a',F',res')"},
			{Name: "resImage", Text: "godement_restriction(R,C',X',P',a',F',res')"},
			{Name: "difImage", Text: "godement_differential(R,C',X',P',a',F',res')"},
			{Name: "unitImage", Text: "godement_unit(R,C',X',P',a',F',res')"},
			{Name: "imageCycles", Text: "λW:A. " +
				"    group_kernel(«levelImage»(2,W).zero,«levelImage»(1,W).carrier,«difImage»(1,W))"},
			{Name: "imageCycleModule", Text: "λW:A. restrict_module(«levelImage»(1,W),«imageCycles»(W))"},
			{Name: "cochain action", Text: "λW:A. " +
				"    godement_complex_transport(R,C',X',P',a',F',res',X,P,Θ,θ,β,μ,W)"},
			{Name: "class action", Text: "λn:num. λW:A. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    «cochain action»(W,λm:num. s,n)"},
			{Name: "restriction square", Text: "λn:num. " +
				"∀f:M. " +
				"∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    f∈C.morphisms ∧ s∈«level»(n,C.target(f)).carrier ⇒ " +
				"    «class action»(n,C.source(f),«resAt»(n,f,s))=«resImage»(n,Θ.map(f),«class action»( " +
				"            n,C.target(f),s))"},
			{Name: "term transport", Text: "λn:num. " +
				"    site_transport( " +
				"        R,C,J,«level»(n),«resAt»(n),C',J',«levelImage»(n),«resImage»(n),Θ,«class action»(n))"},
			{Name: "cycle transport", Text: "site_transport( " +
				"    R,C,J,«cycleModule»,«resAt»(1),C',J',«imageCycleModule»,«resImage»(1),Θ,«class action»(1))"},
			{Name: "differential square", Text: "λn:num. " +
				"λm:num. " +
				"∀W:A. " +
				"∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    W∈C.objects ∧ s∈«level»(n,W).carrier ⇒ " +
				"    «class action»(m,W,«dif»(n,W,s))=«difImage»(n,Θ.obj(W),«class action»(n,W,s))"},
			{Name: "unit square", Text: "∀W:A. ∀s:D. " +
				"    W∈C.objects ∧ s∈F(W).carrier ⇒ " +
				"    «class action»(0,W,«unitAt»(W,s))=«unitImage»(Θ.obj(W),θ(W,s))"},
			{Name: "packed source unit", Text: "λW:A. λs:D. λm:num. COND(m=0,«unitAt»(W,s),«level»(m,W).zero)"},
			{Name: "packed target unit", Text: "λW:A. λs:D. λm:num. " +
				"    COND(m=0,«unitImage»(Θ.obj(W),θ(W,s)),«levelImage»(m,Θ.obj(W)).zero)"},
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
		C2 *Expr[CategoryOps[A, M]],
		J2 *Arrow2[A, Set[M], Bool],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		F2 *Arrow[A, ModuleOps[B, E]],
		r2 *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the site transport",
			"the point transport",
			"the source coverage",
			"each source index is a point",
			"the source presheaf",
			"the isomorphisms on class modules")
		target := b.Conjuncts(
			b.Have(
				"the target has a coverage, a family of points and a presheaf of modules",
				"coverage(C', J') ∧ «targetSitePoints» ∧ module_site_presheaf(R, C', F', res')",
				By(h[0], h[1], h[2], h[3], h[4], site_isomorphism.SiteTransportTarget)),
			"the target coverage",
			"each target index is a point",
			"the target presheaf")
		structure := []any{h[0], h[1], h[2], h[3], h[4]}
		sites := site_isomorphism.SiteTransportSites.Read(h[0])
		functor := category.IsomorphismOfCategoriesFunctor.Read(
			site_isomorphism.IsomorphismOfSitesCategories.Read(sites))
		zero, one, two := b.Ctx().Nat(0), b.Ctx().Nat(1), b.Ctx().Nat(2)
		succ0 := b.Have(
			"the first successor is one",
			"0+1=1",
			ByArith())
		succ1 := b.Have(
			"the second successor is two",
			"1+1=2",
			ByArith())
		restrict := b.Have(
			"the term maps commute with restriction",
			"∀n:num. «restriction square»(n)",
			Derive(func(c *Argument) {
				n, f, s := c.FixAs[Nat]("n"), c.FixAs[M]("f"), c.FixAs[treeClass]("s")
				premises := append(append([]any(nil), structure...), c.Assume(),
					At(
						godementTransportClassRestriction,
						R,
						C,
						J,
						X,
						P,
						a,
						F,
						res,
						C2,
						J2,
						X2,
						P2,
						a2,
						F2,
						r2,
						Θ,
						θ,
						β,
						μ,
						n,
						f,
						s))
				c.Show(
					"use the restriction square on class representatives",
					By(premises...))
			}))
		differential := b.Have(
			"the term maps commute with successive differentials",
			"∀n:num. «differential square»(n,n+1)",
			Derive(func(c *Argument) {
				n, W, s := c.FixAs[Nat]("n"), c.FixAs[A]("W"), c.FixAs[treeClass]("s")
				premises := append(append([]any(nil), structure...), c.Assume(),
					At(
						godementTransportDifferential,
						R,
						C,
						J,
						X,
						P,
						a,
						F,
						res,
						C2,
						J2,
						X2,
						P2,
						a2,
						F2,
						r2,
						Θ,
						θ,
						β,
						μ,
						W,
						n,
						s))
				c.Show(
					"use the transported differential on this object and degree",
					By(premises...))
			}))
		d0 := b.Simplified(differential.At(zero), Fwd(succ0))
		d1 := b.Simplified(differential.At(one), Fwd(succ1))
		unit := b.Have(
			"the term maps carry the augmentation on each object",
			"«unit square»",
			Derive(func(c *Argument) {
				W, s := c.FixAs[A]("W"), c.FixAs[D]("s")
				in := c.Conjuncts(
					c.Assume(),
					"the source object",
					"the coefficient section")
				premises := append(append([]any(nil), structure...), in[0],
					At(
						godementTransportForwardResolution,
						R,
						C,
						J,
						X,
						P,
						a,
						F,
						res,
						C2,
						J2,
						X2,
						P2,
						a2,
						F2,
						r2,
						Θ,
						θ,
						β,
						μ,
						W))
				forward := c.Conjuncts(
					GroupPremises(premises...),
					"the cochain map",
					"the augmented cochain equation")[1]
				packed := c.Have(
					"the packed units correspond",
					"«cochain action»(W,«packed source unit»(W,s))=«packed target unit»(W,s)",
					By(in[1], forward.At(s)))
				ev := c.TermAs[Fun[targetCochainTreeFamily, targetTreeClass]](
					"λγ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E))))). γ(0)")
				read := c.Have(
					"the transported and target augmentations have equal degree-zero coordinates",
					"«cochain action»(W,«packed source unit»(W,s),0)=«packed target unit»(W,s,0)",
					packed.CongrArg(ev),
					Basic())
				coord := At(
					godementTransportCoordinate,
					R,
					X,
					P,
					C2,
					X2,
					P2,
					a2,
					F2,
					r2,
					Θ,
					θ,
					β,
					μ,
					W,
					zero,
					c.TermAs[cochainTreeFamily]("«packed source unit»(W,s)"))
				c.Show(
					"the active augmentation coordinate is the class of the unit",
					By(read, coord))
			}))
		first := b.Have(
			"the degree-zero term is transported across the site isomorphism",
			"«term transport»(0)",
			site_isomorphism.SiteTransportDef.Intro(
				Case(
					"Θ is an isomorphism of sites",
					By(sites)),
				Case(
					"the section isomorphisms in degree zero",
					Derive(func(c *Argument) {
						W := c.FixAs[A]("W")
						c.Show(
							"specialize the isomorphism on active values",
							By(c.Assume(), h[5].At(W, zero)))
					})),
				Case(
					"restriction of degree-zero sections",
					By(restrict.At(zero))),
			))
		cycleIsos := b.Have(
			"the degree-one cycle modules are isomorphic on corresponding objects",
			Statement{
				Binders: "∀W:A.",
				Hypotheses: []string{
					"W ∈ C.objects",
				},
				Conclusion: "module_isomorphism(R, " +
					"    «cycleModule»(W), " +
					"    «imageCycleModule»(Θ.obj(W)), " +
					"    «class action»(1, W))",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				in := c.Assume()
				V := c.TermAs[A]("Θ.obj(W)")
				image := c.Have(
					"the functor image is a target object",
					"Θ.obj(W)∈C'.objects",
					By(in, category.FunctorObjectImage.Read(functor).AsFact().At(W)))
				S, T :=
					c.TermAs[ModuleOps[B, treeClass]]("«level»(1,W)"), c.TermAs[ModuleOps[B, treeClass]]("«level»(2,W)")
				S2, T2 :=
					c.TermAs[ModuleOps[B, targetTreeClass]]("«levelImage»(1,Θ.obj(W))"),
					c.TermAs[ModuleOps[B, targetTreeClass]]("«levelImage»(2,Θ.obj(W))")
				d, dp :=
					c.TermAs[Fun[treeClass, treeClass]]("«dif»(1,W)"),
					c.TermAs[Fun[targetTreeClass, targetTreeClass]]("«difImage»(1,Θ.obj(W))")
				m1, m2 :=
					c.TermAs[Fun[treeClass, targetTreeClass]]("«class action»(1,W)"),
					c.TermAs[Fun[treeClass, targetTreeClass]]("«class action»(2,W)")
				sourceLinear := c.Have(
					"the source first differential is linear",
					"module_homomorphism(R,«level»(1,W),«level»(2,W),«dif»(1,W))",
					By(
						in,
						h[2],
						h[3],
						h[4],
						succ1,
						At(godement_complex.GodementDifferentialLinear, R, C, J, X, P, a, F, res, one, W)))
				targetLinear := c.Have(
					"the target first differential is linear",
					"module_homomorphism(R,«levelImage»(1,Θ.obj(W)),«levelImage»(2,Θ.obj(W)),«difImage»(1,Θ.obj(W)))",
					By(
						image,
						target[0],
						target[1],
						target[2],
						succ1,
						At(godement_complex.GodementDifferentialLinear, R, C2, J2, X2, P2, a2, F2, r2, one, V)))
				square := c.Have(
					"the degree-one and degree-two isomorphisms commute with the differential",
					Statement{
						Binders: "∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"s ∈ «level»(1, W).carrier",
						},
						Conclusion: "«class action»(2, W, «dif»(1, W, s)) = " +
							"«difImage»(1, Θ.obj(W), «class action»(1, W, s))",
					},
					Derive(func(e *Argument) {
						s := e.FixAs[treeClass]("s")
						e.Show(
							"specialize the differential square at this object",
							By(in, e.Assume(), d1.At(W, s)))
					}))
				next := c.Conjuncts(
					c.Unfolded(
						c.Have(
							"the class map in degree two is an isomorphism",
							"module_isomorphism(R,«level»(2,W),«levelImage»(2,Θ.obj(W)),«class action»(2,W))",
							By(in, h[5].At(W, two))),
						module_homomorphism.ModuleIsomorphismDef),
					"it is linear",
					"it is one-to-one",
					"it is onto")
				c.Show(
					"restrict the term isomorphism to the corresponding differential kernels",
					By(
						in,
						sourceLinear,
						targetLinear,
						h[5].At(W, one),
						next[0],
						next[1],
						square,
						At(module_homomorphism.ModuleKernelTransportIsomorphism, R, S, T, S2, T2, d, dp, m1, m2)))
			}))
		cycles := b.Have(
			"the first cycle sheaf is transported across the site isomorphism",
			"«cycle transport»",
			site_isomorphism.SiteTransportDef.Intro(
				Case(
					"Θ is an isomorphism of sites",
					By(sites)),
				Case(
					"the cycle-section isomorphisms",
					By(cycleIsos)),
				Case(
					"restrictions of cycles use the degree-one term restrictions",
					Derive(func(c *Argument) {
						f, s := c.FixAs[M]("f"), c.FixAs[treeClass]("s")
						in := c.Assume()
						inside := c.Have(
							"a cycle is a degree-one section",
							"s∈«level»(1,C.target(f)).carrier",
							By(
								in,
								group_homomorphism.InKernel.At(
									c.TermAs[treeClass]("«level»(2,C.target(f)).zero"),
									c.TermAs[Set[treeClass]]("«level»(1,C.target(f)).carrier"),
									c.TermAs[Fun[treeClass, treeClass]]("«dif»(1,C.target(f))"),
									s)))
						c.Show(
							"apply the restriction square on the degree-one class",
							By(in, inside, restrict.At(one, f, s)))
					})),
			))
		b.Show(
			"the two coefficient transports carry the augmentation arrows",
			By(first, cycles, unit, d0))
	}),
})}

// godementTransportCoordinate — the transport of a cochain is, in each
// degree, the transport of its class of that degree.
var godementTransportCoordinate = godementTransportCoordinateThm{family.Add(registry.ProofEntry{
	Name: "godementTransportCoordinate",
	Key:  "prop_6645269e69603824",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀C':category_ops(A, M). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Conclusion: "«cochainTransport»(U, γ, n) = «classTransport»(n, U, γ(n))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		C2 *Expr[CategoryOps[A, M]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		F2 *Arrow[A, ModuleOps[B, E]],
		r2 *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n *Expr[Nat],
		γ *Expr[cochainTreeFamily],
	) {
		constant := b.TermAs[cochainTreeFamily]("λm:num. γ(n)")
		b.Show(
			"both are the union over the trees of the class of γ in degree n",
			By(
				At(GodementComplexTransportDef, R, C2, X2, P2, a2, F2, r2, X, P, Θ, θ, β, μ, U, γ, n),
				At(GodementComplexTransportDef, R, C2, X2, P2, a2, F2, r2, X, P, Θ, θ, β, μ, U, constant, n)))
	}),
})}

// godementTransportForwardResolution — the transport of cochains is a
// cochain map of the complexes of sections, and carries the augmentation of
// a section to the augmentation of its image.
var godementTransportForwardResolution = godementTransportForwardResolutionThm{family.Add(registry.ProofEntry{
	Name: "godementTransportForwardResolution",
	Key:  "prop_984d31839a815c14",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀C':category_ops(A,M). " +
			"∀J':(A→set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I→A→set(Z)). " +
			"∀a':(I→M→Z→Z). " +
			"∀F':(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀Θ:functor_ops(A,M,A,M). " +
			"∀θ:(A→D→E). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A.",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"U∈C.objects",
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
		},
		Conclusion: "cochain_map(R,«source complex»,«target complex»,λn:num. «site cochain transport») ∧ " +
			"(∀s:D. " +
			"    s∈F(U).carrier ⇒ «site cochain transport»(«source augmentation»(s))=«target augmentation»(s))",
		Abbrev: Abbrev{
			{Name: "source term", Text: "λm:num. godement_module(R,C,X,P,a,F,res,m,U)"},
			{Name: "target term", Text: "λm:num. godement_module(R,C',X',P',a',F',res',m,Θ.obj(U))"},
			{Name: "source complex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "target complex", Text: "godement_complex(R,C',X',P',a',F',res',Θ.obj(U))"},
			{Name: "site cochain transport", Text: "godement_complex_transport( " +
				"    R,C',X',P',a',F',res',X,P,Θ,θ,β,μ,U)"},
			{Name: "term transport", Text: "λm:num. λx:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    «site cochain transport»(λk:num. x,m)"},
			{Name: "source differential", Text: "λm:num. godement_differential(R,C,X,P,a,F,res,m,U)"},
			{Name: "target differential", Text: "λm:num. " +
				"    godement_differential(R,C',X',P',a',F',res',m,Θ.obj(U))"},
			{Name: "source unit", Text: "godement_unit(R,C,X,P,a,F,res,U)"},
			{Name: "target unit", Text: "godement_unit(R,C',X',P',a',F',res',Θ.obj(U))"},
			{Name: "source augmentation", Text: "λs:D. λm:num. " +
				"    COND(m=0,«source unit»(s),«source term»(m).zero)"},
			{Name: "target augmentation", Text: "λs:D. λm:num. " +
				"    COND(m=0,«target unit»(θ(U,s)),«target term»(m).zero)"},
			{Name: "source unit tree", Text: "λs:D. λp:prod(num,num→prod(I,Z)). (U,snd(snd(p,0)),s)"},
			{Name: "target unit tree", Text: "λs:D. λq:prod(num,num→prod(I,Z)). " +
				"    (Θ.obj(U),snd(snd(q,0)),θ(U,s))"},
			{Name: "source class zero", Text: "godement_class(R,C,X,P,a,F,res,0,U)"},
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
		Cp *Expr[CategoryOps[A, M]],
		Jp *Arrow2[A, Set[M], Bool],
		Y *Expr[Set[I]],
		Q *Expr[Fun3[I, A, Z, Bool]],
		ap *Expr[Fun3[I, M, Z, Z]],
		Fp *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"site transport",
			"point transport",
			"the original base",
			"source coverage",
			"each source index is a point",
			"source coefficient presheaf")
		target := b.Conjuncts(
			b.Have(
				"the target has a coverage, a family of points and a presheaf of modules",
				"coverage(C', J') ∧ «targetSitePoints» ∧ module_site_presheaf(R, C', F', res')",
				By(h[0], h[1], h[3], h[4], h[5], site_isomorphism.SiteTransportTarget)),
			"the target coverage",
			"each target index is a point",
			"the target presheaf")
		V := b.TermAs[A]("Θ.obj(U)")
		targetObj := b.Have(
			"the original object transports to a target object",
			"Θ.obj(U)∈C'.objects",
			By(
				h[2],
				category.FunctorObjectImage.Read(category.IsomorphismOfCategoriesFunctor.Read(
					site_isomorphism.IsomorphismOfSitesCategories.Read(
						site_isomorphism.SiteTransportSites.Read(h[0])))).AsFact().At(
					U)))
		complexes := b.Have(
			"the source and target complexes are cochain complexes",
			"cochain_complex(R,«source complex») ∧ cochain_complex(R,«target complex»)",
			By(
				h[2],
				h[3],
				h[4],
				h[5],
				targetObj,
				target[0],
				target[1],
				target[2],
				At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U),
				godement_complex.GodementComplexes.At(
					R, Cp, Jp, Y, Q, ap, Fp, rp, V)))
		linear := b.Have(
			"the map on active classes is linear in each degree",
			"∀n:num. module_homomorphism(R,«source term»(n),«target term»(n),«term transport»(n))",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				c.Show(
					"transport is linear on each pair of class modules",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						h[5],
						target[0],
						target[1],
						target[2],
						At(
							godementTransportClassLinearity,
							R,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							Cp,
							Jp,
							Y,
							Q,
							ap,
							Fp,
							rp,
							Θ,
							θ,
							β,
							μ,
							U,
							n)))
			}))
		square := b.Have(
			"transport commutes with the differentials of active classes",
			Statement{
				Binders: "∀n:num. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «source term»(n).carrier",
				},
				Conclusion: "«term transport»(n + 1, «source differential»(n, s)) = " +
					"«target differential»(n, «term transport»(n, s))",
			},
			Derive(func(c *Argument) {
				n, s := c.FixAs[Nat]("n"), c.FixAs[treeClass]("s")
				c.Show(
					"apply the termwise alternating differential square",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						h[5],
						target[0],
						target[1],
						target[2],
						c.Assume(),
						At(
							godementTransportDifferential,
							R,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							Cp,
							Jp,
							Y,
							Q,
							ap,
							Fp,
							rp,
							Θ,
							θ,
							β,
							μ,
							U,
							n,
							s)))
			}))
		cochain := b.Have(
			"the maps of supported terms give a cochain map",
			"cochain_map(R,«source complex»,«target complex»,λn:num. «site cochain transport»)",
			By(
				complexes,
				linear,
				square,
				godementTransportCochain.At(R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					Cp,
					Jp,
					Y,
					Q,
					ap,
					Fp,
					rp,
					Θ,
					θ,
					β,
					μ,
					U)))
		unit := b.Have(
			"the active augmentation coordinate transports the germ of the section",
			"∀s:D. s∈F(U).carrier ⇒ «term transport»(0,«source unit»(s))=«target unit»(θ(U,s))",
			Derive(func(c *Argument) {
				s := c.FixAs[D]("s")
				in := c.Assume()
				t := c.TermAs[germTree]("«source unit tree»(s)")
				tp := c.TermAs[targetGermTree]("«target unit tree»(s)")
				zero := c.Ctx().Nat(0)
				def := c.Have(
					"the source unit is the class of its tree",
					"«source unit»(s)=«source class zero»(«source unit tree»(s))",
					Simp(Fwd(godement_terms.GodementUnitDef)),
					Basic())
				rep := c.Have(
					"the unit tree is valid and lies in its class, a degree-zero class",
					"«source unit tree»(s)∈«source class zero»(«source unit tree»(s)) ∧ "+
						"«source class zero»(«source unit tree»(s))∈«source term»(0).carrier",
					Derive(func(d *Argument) {
						ok := d.Have(
							"the section gives a valid unit tree",
							"«source unit tree»(s)∈godement_trees(C,X,P,F,0,U)",
							By(h[2], in, godement_terms.GodementUnitTree.At(C, X, P, F, U, s)))
						d.Show(
							"the tree belongs to its own class and generates a carrier class",
							By(
								h[4],
								h[5],
								ok,
								At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, F, res, zero, U, t),
								At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, zero, U)))
					}))
				match := At(godement_tree_transport.GodementTransportAugmentationTree, X, P, Θ, θ, β, μ, U, s)
				c.Show(
					"evaluate transport on the corresponding degree-zero representatives",
					Simp(Fwd(godement_terms.GodementUnitDef)),
					By(
						rep,
						def,
						match,
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						h[5],
						target[0],
						target[1],
						target[2],
						At(
							godementTransportClassValue,
							R,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							Cp,
							Jp,
							Y,
							Q,
							ap,
							Fp,
							rp,
							Θ,
							θ,
							β,
							μ,
							U,
							zero,
							c.TermAs[sourceGodementCochain]("λm:num. «source class zero»(«source unit tree»(s))"),
							t,
							tp)))
			}))
		augmentation := b.Have(
			"transport carries the packed augmentation to the packed augmentation",
			Statement{
				Binders: "∀s:D.",
				Hypotheses: []string{
					"s ∈ F(U).carrier",
				},
				Conclusion: "«site cochain transport»(«source augmentation»(s)) = «target augmentation»(s)",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[D]("s")
				in := c.Assume()
				c.Do(Funext())
				m := c.FixAs[Nat]("m")
				coordinate := At(
					godementTransportCoordinate,
					R,
					X,
					P,
					Cp,
					Y,
					Q,
					ap,
					Fp,
					rp,
					Θ,
					θ,
					β,
					μ,
					U,
					m,
					c.TermAs[sourceGodementCochain]("«source augmentation»(s)"))
				c.Cases(c.Term("m=0"))
				c.When(
					"the zeroth component is the unit class",
					func(d *Argument, on Fact) {
						d.Show(
							"apply the augmentation formula in degree zero",
							By(on, coordinate, in, unit.At(s)))
					})
				c.Otherwise(
					"the remaining components are zero",
					func(d *Argument, off Fact) {
						zeroMap := d.Have(
							"the linear term transport sends zero to zero",
							"«term transport»(m,«source term»(m).zero)=«target term»(m).zero",
							By(
								linear.At(m),
								module_homomorphism.HomZero.At(
									R,
									d.TermAs[ModuleOps[B, treeClass]]("«source term»(m)"),
									d.TermAs[ModuleOps[B, targetTreeClass]]("«target term»(m)"),
									d.TermAs[Fun[treeClass, targetTreeClass]]("«term transport»(m)"))))
						d.Show(
							"transport preserves the zero off the augmentation degree",
							By(off, coordinate, zeroMap))
					})
			}))
		b.Show(
			"the cochain map carries the augmentation",
			By(cochain, augmentation))
	}),
})}

// godementSupportedCoordinatesIn — every coordinate of a cochain of degree n
// of the complex of sections lies in the module of classes of its degree:
// the class in degree n, and zero elsewhere.
var godementSupportedCoordinatesIn = godementSupportedCoordinatesInThm{family.Add(registry.ProofEntry{
	Name: "godementSupportedCoordinatesIn",
	Key:  "prop_fd5d38e59e0c105d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀m:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"γ ∈ godement_complex(R, C, X, P, a, F, res, U).terms(n)",
		},
		Conclusion: "γ(m) ∈ «godementTerm»(m, U).carrier",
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
		U *Expr[A],
		n *Expr[Nat],
		γ *Expr[cochainTreeFamily],
		m *Expr[Nat],
		coverage, points, presheaf, root, cochain Fact,
	) {
		support := b.Conjuncts(
			b.Have(
				"the class in degree n is in the module of classes and the other coordinates are zero",
				"γ(n) ∈ «godementTerm»(n, U).carrier ∧ (∀k:num. k ≠ n ⇒ γ(k) = «godementTerm»(k, U).zero)",
				By(
					cochain,
					chain_complex.ComplexModuleDef,
					module_record.ModCarrierDef,
					At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, γ))),
			"the class in degree n",
			"zero elsewhere")
		b.Cases(b.Term("m = n"))
		b.When(
			"in degree n the coordinate is the class",
			func(c *Argument, on Fact) {
				c.Show(
					"the class in degree n is in the module of classes",
					Simp(Fwd(on)),
					By(support[0]))
			})
		b.Otherwise(
			"elsewhere the coordinate is zero",
			func(c *Argument, off Fact) {
				terms := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(m)")
				restriction := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(m)")
				classes := c.Have(
					"the classes of degree m over U are a module",
					"module_on(R, «godementTerm»(m, U))",
					By(
						coverage,
						points,
						presheaf,
						root,
						At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res, m),
						site.ModuleSheafPresheaf.At(R, C, J, terms, restriction),
						site.ModulePresheafModule.At(R, C, terms, restriction, U)))
				zero := c.Have(
					"its zero is a class of degree m",
					"«godementTerm»(m, U).zero ∈ «godementTerm»(m, U).carrier",
					By(group.OneIn.Read(module.AddGroupOn.Read(classes))))
				c.Show(
					"the coordinate is that zero",
					By(off, support[1].At(m), zero))
			})
	}),
})}

// godementTransportCohomologyIsomorphism — a cochain map T of the complexes
// of sections over U and V that reads a cochain in each degree by a map t of
// its class there, t an isomorphism of the modules of classes in every
// degree, induces an isomorphism of the cohomology in each degree: T is then
// an isomorphism of the terms (module_homomorphism.IsomorphismAcrossIsomorphisms).
var godementTransportCohomologyIsomorphism = godementTransportCohomologyIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "godementTransportCohomologyIsomorphism",
	Key:  "prop_cab03543bd585024",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀C':category_ops(A, M). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀V:A. " +
			"∀T:(num → " +
			"        (num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → " +
			"        num → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). " +
			"∀t:(num → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
			"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). " +
			"∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, «Q»)",
			"cochain_complex(R, «Q'»)",
			"cochain_map(R, «Q», «Q'», T)",
			"∀m:num. module_isomorphism(R, «godementTerm»(m, U), «image terms»(m), t(m))",
			"∀m:num. ∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    γ ∈ complex_module(«Q», m).carrier ⇒ T(m, γ, m) = t(m, γ(m))",
		},
		Conclusion: "module_isomorphism(R, " +
			"    sheaf_cohomology(R, C, X, P, a, F, res, U, n), " +
			"    sheaf_cohomology(R, C', X', P', a', F', res', V, n), " +
			"    cohomology_map(«Q'», T, n))",
		Abbrev: Abbrev{
			{Name: "Q", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "Q'", Text: "godement_complex(R, C', X', P', a', F', res', V)"},
			{Name: "image terms", Text: "λm:num. godement_module(R, C', X', P', a', F', res', m, V)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		C2 *Expr[CategoryOps[A, M]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		F2 *Arrow[A, ModuleOps[B, E]],
		r2 *Arrow2[M, E, E],
		V *Expr[A],
		T *Arrow2[Nat, cochainTreeFamily, targetCochainTreeFamily],
		_ *Arrow2[Nat, treeClass, targetTreeClass],
		n *Expr[Nat],
		source, target, cochain, classes, reads Fact,
	) {
		terms := b.Have(
			"T is an isomorphism of the terms in every degree",
			"∀m:num. module_isomorphism(R, complex_module(«Q», m), complex_module(«Q'», m), T(m))",
			Derive(func(c *Argument) {
				m := c.FixAs[Nat]("m")
				S, G :=
					c.TermAs[ModuleOps[B, cochainTreeFamily]]("complex_module(«Q», m)"),
					c.TermAs[ModuleOps[B, targetCochainTreeFamily]]("complex_module(«Q'», m)")
				U0, V0 :=
					c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(m, U)"),
					c.TermAs[ModuleOps[B, targetTreeClass]]("«image terms»(m)")
				sourceRead := c.TermAs[Fun[cochainTreeFamily, treeClass]](
					"λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). γ(m)")
				targetRead := c.TermAs[Fun[targetCochainTreeFamily, targetTreeClass]](
					"λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). γ(m)")
				class := c.TermAs[Fun[treeClass, targetTreeClass]]("t(m)")
				packed := c.TermAs[Fun[cochainTreeFamily, targetCochainTreeFamily]]("T(m)")
				linear := c.Have(
					"t(m) is linear",
					"module_homomorphism(R, «godementTerm»(m, U), «image terms»(m), t(m))",
					By(classes.At(m), module_homomorphism.ModuleIsomorphismDef.At(R, U0, V0, class)))
				sourceIso := c.Have(
					"a cochain of degree m over U is its class in degree m",
					"module_isomorphism(R, "+
						"    complex_module(«Q», m), "+
						"    «godementTerm»(m, U), "+
						"    λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). γ(m))",
					By(
						source,
						module_homomorphism.HomSource.Read(linear),
						At(godement_complex.GodementDegreeEvaluation, R, C, X, P, a, F, res, m, U)))
				targetIso := c.Have(
					"a cochain of degree m over V is its class in degree m",
					"module_isomorphism(R, "+
						"    complex_module(«Q'», m), "+
						"    «image terms»(m), "+
						"    λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). γ(m))",
					By(
						target,
						module_homomorphism.HomTarget.Read(linear),
						At(godement_complex.GodementDegreeEvaluation, R, C2, X2, P2, a2, F2, r2, m, V)))
				hom := c.Have(
					"T(m) is linear",
					"module_homomorphism(R, complex_module(«Q», m), complex_module(«Q'», m), T(m))",
					By(At(cochain_complex.CochainMapHom.Read(cochain), m)))
				square := c.Have(
					"T(m) lands in the terms and reads a cochain by t(m) of its class",
					Statement{
						Binders: "∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
						Hypotheses: []string{
							"γ ∈ complex_module(«Q», m).carrier",
						},
						Conclusion: "T(m, γ) ∈ complex_module(«Q'», m).carrier ∧ T(m, γ, m) = t(m, γ(m))",
					},
					Derive(func(d *Argument) {
						γ := d.FixAs[cochainTreeFamily]("γ")
						d.Show(
							"T(m) is linear, and reads γ by t(m)",
							By(d.Assume(), module_homomorphism.HomIn.Read(hom).AsFact().At(γ), reads.At(m, γ)))
					}))
				c.Show(
					"carry the isomorphism t(m) across the two readings",
					By(
						sourceIso,
						targetIso,
						classes.At(m),
						square,
						At(
							module_homomorphism.IsomorphismAcrossIsomorphisms,
							R,
							S,
							G,
							U0,
							V0,
							sourceRead,
							targetRead,
							class,
							packed)))
			}))
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«Q»")
		Q2 := b.TermAs[chain_complex.ComplexOps[B, targetCochainTreeFamily]]("«Q'»")
		b.Show(
			"a cochain map of isomorphisms induces an isomorphism of cohomology",
			Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
			By(
				source,
				target,
				cochain,
				terms,
				At(cochain_complex.CochainMapCohomologyIsomorphism, R, Q, Q2, T, n)))
	}),
})}
