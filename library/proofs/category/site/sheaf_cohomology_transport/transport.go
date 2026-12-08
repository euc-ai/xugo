package sheaf_cohomology_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// SheafCohomologyTransport — An isomorphism of sites carrying the points and the sheaf induces an isomorphism of cohomology, compatible with composition, with maps of sheaves and with the comparison in degree one, and trivial for an automorphism naturally isomorphic to the identity.
var SheafCohomologyTransport = sheafCohomologyTransportThm{family.Add(registry.ProofEntry{
	Name: "SheafCohomologyTransport",
	Key:  "prop_8c5c3ca071ebafc2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"site_transport(R, C, J, F, res, C', J', F', res', Θ, θ)",
			"site_points_transport(C, X, P, a, X', P', a', Θ, β, μ)",
			"U ∈ C.objects",
		},
		Conclusion: "cochain_map(R, «complex», «complexImage», λn:num. «cochainTransport»(U)) ∧ " +
			"(∀s:D. " +
			"    s ∈ F(U).carrier ⇒ " +
			"    «cochainTransport»(U, " +
			"        λm:num. " +
			"            COND(m = 0, " +
			"                godement_unit(R, C, X, P, a, F, res, U, s), " +
			"                godement_module(R, C, X, P, a, F, res, m, U).zero)) = " +
			"    (λm:num. " +
			"        COND(m = 0, " +
			"            godement_unit(R, C', X', P', a', F', res', Θ.obj(U), θ(U, s)), " +
			"            godement_module(R, C', X', P', a', F', res', m, Θ.obj(U)).zero))) ∧ " +
			"(∀n:num. " +
			"    module_isomorphism(R, " +
			"        sheaf_cohomology(R, C, X, P, a, F, res, U, n), " +
			"        sheaf_cohomology(R, C', X', P', a', F', res', Θ.obj(U), n), " +
			"        cohomology_map(«complexImage», λm:num. «cochainTransport»(U), n))) ∧ " +
			"(∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    κ ∈ sheaf_cohomology(R, C, X, P, a, F, res, U, 1).carrier ⇒ " +
			"    sheaf_cech_comparison(R, " +
			"        C', " +
			"        J', " +
			"        X', " +
			"        P', " +
			"        a', " +
			"        F', " +
			"        res', " +
			"        Θ.obj(U), " +
			"        cohomology_map(«complexImage», λm:num. «cochainTransport»(U), 1, κ)) = " +
			"    site_first_cohomology_transport(R, " +
			"        C, " +
			"        C', " +
			"        J', " +
			"        F', " +
			"        res', " +
			"        Θ, " +
			"        θ, " +
			"        U, " +
			"        sheaf_cech_comparison(R, C, J, X, P, a, F, res, U, κ))) ∧ " +
			"(∀C'':category_ops(A, M). " +
			"∀J'':(A → set(set(M))). " +
			"∀X'':set(I). " +
			"∀P'':(I → A → set(Z)). " +
			"∀a'':(I → M → Z → Z). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀Θ':functor_ops(A, M, A, M). " +
			"∀θ':(A → E → H). " +
			"∀β':(I → I). " +
			"∀μ':(I → A → Z → Z). " +
			"    site_transport(R, C', J', F', res', C'', J'', F'', res'', Θ', θ') ∧ " +
			"    site_points_transport(C', X', P', a', X'', P'', a'', Θ', β', μ') ⇒ " +
			"    (∀n:num. ∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"        γ ∈ «complex».terms(n) ⇒ " +
			"        godement_complex_transport(R, " +
			"            C'', " +
			"            X'', " +
			"            P'', " +
			"            a'', " +
			"            F'', " +
			"            res'', " +
			"            X, " +
			"            P, " +
			"            functor_compose(C, Θ', Θ), " +
			"            λW:A. λs:D. θ'(Θ.obj(W), θ(W, s)), " +
			"            λi:I. β'(β(i)), " +
			"            λi:I. λW:A. λx:Z. μ'(β(i), Θ.obj(W), μ(i, W, x)), " +
			"            U, " +
			"            γ) = " +
			"        godement_complex_transport(R, " +
			"            C'', " +
			"            X'', " +
			"            P'', " +
			"            a'', " +
			"            F'', " +
			"            res'', " +
			"            X', " +
			"            P', " +
			"            Θ', " +
			"            θ', " +
			"            β', " +
			"            μ', " +
			"            Θ.obj(U), " +
			"            «cochainTransport»(U, γ)))) ∧ " +
			"(∀K:(A → module_ops(B, N)). " +
			"∀r:(M → N → N). " +
			"∀K':(A → module_ops(B, G)). " +
			"∀r':(M → G → G). " +
			"∀τ:(A → N → G). " +
			"∀φ:(A → D → N). " +
			"∀φ':(A → E → G). " +
			"    module_site_presheaf(R, C, K, r) ∧ " +
			"    site_transport(R, C, J, K, r, C', J', K', r', Θ, τ) ∧ " +
			"    site_sheaf_map(R, C, F, res, K, r, φ) ∧ " +
			"    site_sheaf_map(R, C', F', res', K', r', φ') ∧ " +
			"    (∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ τ(W, φ(W, s)) = φ'(Θ.obj(W), θ(W, s))) ⇒ " +
			"    (∀n:num. ∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"        γ ∈ «complex».terms(n) ⇒ " +
			"        godement_complex_transport(R, " +
			"            C', " +
			"            X', " +
			"            P', " +
			"            a', " +
			"            K', " +
			"            r', " +
			"            X, " +
			"            P, " +
			"            Θ, " +
			"            τ, " +
			"            β, " +
			"            μ, " +
			"            U, " +
			"            godement_complex_map(R, C, X, P, a, K, r, U, φ, γ)) = " +
			"        godement_complex_map(R, " +
			"            C', " +
			"            X', " +
			"            P', " +
			"            a', " +
			"            K', " +
			"            r', " +
			"            Θ.obj(U), " +
			"            φ', " +
			"            «cochainTransport»(U, γ)))) ∧ " +
			"(∀Ψ:functor_ops(A, M, A, M). ∀ψ:(A → D → D). ∀η:(A → M). ∀β':(I → I). ∀μ':(I → A → Z → Z). " +
			"    site_transport(R, C, J, F, res, C, J, F, res, Ψ, ψ) ∧ " +
			"    site_points_transport(C, X, P, a, X, P, a, Ψ, β', μ') ∧ " +
			"    natural_isomorphism(C, C, identity_functor(C), Ψ, η) ∧ " +
			"    (∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ res(η(W), ψ(W, s)) = s) ∧ " +
			"    η(U) = C.identity(U) ⇒ " +
			"    (∀n:num. ∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"        κ ∈ sheaf_cohomology(R, C, X, P, a, F, res, U, n).carrier ⇒ " +
			"        cohomology_map(godement_complex(R, C, X, P, a, F, res, Ψ.obj(U)), " +
			"            λm:num. godement_complex_transport(R, C, X, P, a, F, res, X, P, Ψ, ψ, β', μ', U), " +
			"            n, " +
			"            κ) = " +
			"        κ))",
		Abbrev: Abbrev{
			{Name: "levelImage", Text: "godement_module(R, C', X', P', a', F', res')"},
			{Name: "complex", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "complexImage", Text: "godement_complex(R, C', X', P', a', F', res', Θ.obj(U))"},
		},
	}, sheafCohomologyTransportProof),
	Reading: "The two sites share their types of objects, morphisms, indices of points and " +
		"lifts, which the automorphisms this is used for do. The points are carried by a bijection " +
		"that is data; the map on cohomology does not depend on it, which the last clause shows in " +
		"the case it treats. There Ψ is an automorphism with a natural isomorphism η from the " +
		"identity along which ψ is inverse to restriction, and η is the identity at U, so the " +
		"image of U is U; unlike CechTransport's last clause this one asks η to be invertible, the " +
		"proof needing the transport of every sheaf. Compatibility with connecting maps is not a " +
		"clause: it follows from the clause on maps of sheaves. The coverage is asked to be " +
		"decomposable only for the clause in degree one, which reads FirstCohomologyIsCech.",
})}

func sheafCohomologyTransportProof(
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
	U *Expr[A],
	given Fact,
) {
	h := b.Conjuncts(
		given,
		"the source decomposable coverage",
		"the source conservative points",
		"the source sheaf",
		"the site transport",
		"the point transport",
		"the source object")
	eachPoint := b.Simplified(site_points.ConservativePointsArePoints.Read(h[1]))
	cover := b.Conjuncts(
		b.Unfolded(h[0], cech_complex.DecomposableCoverageDef),
		"the coverage",
		"the overlap decompositions")[0]
	pre := b.Have(
		"the source module sheaf is a presheaf",
		"module_site_presheaf(R,C,F,res)",
		By(h[2], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
	decomp2 := b.Have(
		"the target coverage admits overlap decompositions",
		"decomposable_coverage(C',J')",
		By(
			h[0],
			site_isomorphism.SiteTransportSites.Read(h[3]),
			At(cech_transport.TransportTargetDecomposableCoverage, C, J, C2, J2, Θ)))
	cover2 := b.Conjuncts(
		b.Unfolded(decomp2, cech_complex.DecomposableCoverageDef),
		"the target coverage",
		"the target overlap decompositions")[0]
	points2 := b.Have(
		"the transported point family is conservative",
		"conservative_points(C', J', X', P', a')",
		By(
			cover,
			h[1],
			site_isomorphism.SiteTransportSites.Read(h[3]),
			h[4],
			At(site_isomorphism.SitePointsTransportConservative, C, J, X, P, a, C2, J2, X2, P2, a2, Θ, β, μ)))
	eachPoint2 := b.Simplified(site_points.ConservativePointsArePoints.Read(points2))
	sheaf2 := b.Have(
		"the transported module presheaf is a sheaf",
		"module_site_sheaf(R,C',J',F',res')",
		By(
			cover,
			h[2],
			h[3],
			At(site_isomorphism.TransportTargetSheaf, R, C, J, F, res, C2, J2, F2, r2, Θ, θ)))
	pre2 := b.Have(
		"the target module sheaf is a presheaf",
		"module_site_presheaf(R,C',F',res')",
		By(sheaf2, site.ModuleSiteSheafDef.At(R, C2, J2, F2, r2)))
	siteDataSites := site_isomorphism.SiteTransportSites.Read(h[3])
	siteDataIso := site_isomorphism.IsomorphismOfSitesCategories.Read(siteDataSites)
	siteDataFunctor := category.IsomorphismOfCategoriesFunctor.Read(siteDataIso)
	V := b.TermAs[A]("Θ.obj(U)")
	object2 := b.Have(
		"the functor image is a target object",
		"Θ.obj(U)∈C'.objects",
		By(h[5], category.FunctorObjectImage.Read(siteDataFunctor).AsFact().At(U)))
	structure := []any{h[3], h[4], cover, eachPoint, pre}
	forward := b.Conjuncts(
		GroupPremises(append(append([]any(nil), structure...), h[5],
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
				U))...),
		"the transport is a cochain map",
		"the augmentation is carried to the target augmentation")
	classIsos := b.Have(
		"the active section classes are isomorphic in all degrees and at all objects",
		Statement{
			Binders: "∀W:A. ∀n:num.",
			Hypotheses: []string{
				"W ∈ C.objects",
			},
			Conclusion: "module_isomorphism(R, " +
				"    «godementTerm»(n, W), " +
				"    «levelImage»(n, Θ.obj(W)), " +
				"    «classTransport»(n, W))",
		},
		Derive(func(c *Argument) {
			W, n := c.FixAs[A]("W"), c.FixAs[Nat]("n")
			premises := append(append([]any(nil), structure...), c.Assume(),
				At(
					godementTransportClassIsomorphism,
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
					n))
			c.Show(
				"apply the isomorphism given by transport of representatives",
				By(premises...))
		}))
	complexF := b.Have(
		"the original section cochains form a complex",
		"cochain_complex(R,«complex»)",
		By(
			cover,
			eachPoint,
			pre,
			h[5],
			At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
	complexG := b.Have(
		"the transported section cochains form a complex",
		"cochain_complex(R,«complexImage»)",
		By(
			cover2,
			eachPoint2,
			pre2,
			object2,
			At(godement_complex.GodementComplexes, R, C2, J2, X2, P2, a2, F2, r2, V)))
	coordinates := b.Have(
		"each cochain coordinate depends only on the class at that coordinate",
		"∀n:num. ∀γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). "+
			"    «cochainTransport»(U, γ,n)=«classTransport»(n,U,γ(n))",
		Derive(func(c *Argument) {
			n, γ := c.FixAs[Nat]("n"), c.FixAs[cochainTreeFamily]("γ")
			c.Show(
				"read the transport on this coordinate",
				By(At(godementTransportCoordinate, R, X, P, C2, X2, P2, a2, F2, r2, Θ, θ, β, μ, U, n, γ)))
		}))
	isoAt := b.Have(
		"the class maps at the given source object are isomorphisms",
		"∀n:num. module_isomorphism(R,«godementTerm»(n,U),«levelImage»(n,Θ.obj(U)),«classTransport»(n,U))",
		Derive(func(c *Argument) {
			n := c.FixAs[Nat]("n")
			c.Show(
				"specialize the active class isomorphisms",
				By(h[5], classIsos.At(U, n)))
		}))
	t := b.TermAs[Fun2[Nat, cochainTreeFamily, targetCochainTreeFamily]](
		"λn:num. «cochainTransport»(U)")
	active := b.TermAs[Fun2[Nat, treeClass, targetTreeClass]]("λn:num. «classTransport»(n,U)")
	rows := b.Conjuncts(
		GroupPremises(append(append([]any(nil), structure...), classIsos,
			At(
				godementTransportAugmentationRows,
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
				μ))...),
		"degree-zero coefficient transport",
		"first cycle coefficient transport",
		"the unit square",
		"the differential square")
	one := b.Ctx().Nat(1)
	atZero := b.TermAs[Fun2[A, treeClass, targetTreeClass]]("«classTransport»(0)")
	atOne := b.TermAs[Fun2[A, treeClass, targetTreeClass]]("«classTransport»(1)")
	value := b.Have(
		"the active coordinate formula holds on first cocycles",
		Statement{
			Binders: "∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
			Hypotheses: []string{
				"γ ∈ cocycles(«complex», 1)",
			},
			Conclusion: "«cochainTransport»(U, γ, 1) = «classTransport»(1, U, γ(1))",
		},
		Derive(func(c *Argument) {
			γ := c.FixAs[cochainTreeFamily]("γ")
			c.Assume()
			c.Show(
				"use the coordinate formula in degree one",
				By(coordinates.At(one, γ)))
		}))
	termRead := b.Have(
		"the active coordinate formula holds on every supported term",
		Statement{
			Binders: "∀n:num. ∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
			Hypotheses: []string{
				"γ ∈ complex_module(«complex», n).carrier",
			},
			Conclusion: "«cochainTransport»(U, γ, n) = «classTransport»(n, U, γ(n))",
		},
		Derive(func(c *Argument) {
			n, γ := c.FixAs[Nat]("n"), c.FixAs[cochainTreeFamily]("γ")
			c.Assume()
			c.Show(
				"use the coordinate formula in the support degree",
				By(coordinates.At(n, γ)))
		}))
	b.Show(
		"the transport is compatible with the resolution, the "+
			"first comparison, and the maps of sites and coefficients",
		SplitConjAll(
			Case(
				"the transport is a cochain map",
				By(forward[0])),
			Case(
				"the transport carries the augmentation",
				By(forward[1])),
			Case(
				"cohomology inherits the termwise isomorphisms",
				By(
					complexF,
					complexG,
					forward[0],
					isoAt,
					termRead,
					At(
						godementTransportCohomologyIsomorphism,
						R,
						C,
						X,
						P,
						a,
						F,
						res,
						U,
						C2,
						X2,
						P2,
						a2,
						F2,
						r2,
						V,
						t,
						active))),
			Case(
				"the degree-one comparison commutes with transport",
				By(
					h[0],
					h[1],
					h[2],
					decomp2,
					points2,
					sheaf2,
					h[3],
					h[5],
					rows[0],
					rows[1],
					rows[2],
					rows[3],
					forward[0],
					value,
					At(
						godementFirstComparisonTransport,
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
						U,
						atZero,
						atOne,
						t))),
			Case(
				"the cochain transport respects composition of site isomorphisms",
				Derive(func(c *Argument) {
					C3, J3 := c.FixAs[CategoryOps[A, M]]("C''"), c.FixAs[Fun2[A, Set[M], Bool]]("J''")
					X3, P3 := c.FixAs[Set[I]]("X''"), c.FixAs[Fun3[I, A, Z, Bool]]("P''")
					a3, F3, r3 :=
						c.FixAs[Fun3[I, M, Z, Z]]("a''"),
						c.FixAs[Fun[A, ModuleOps[B, H]]]("F''"),
						c.FixAs[Fun2[M, H, H]]("res''")
					Θ2, θ2 := c.FixAs[FunctorOps[A, M, A, M]]("Θ'"), c.FixAs[Fun2[A, E, H]]("θ'")
					β2, μ2 := c.FixAs[Fun[I, I]]("β'"), c.FixAs[Fun3[I, A, Z, Z]]("μ'")
					in := c.Conjuncts(
						c.Assume(),
						"the second site transport",
						"the second point transport")
					sites2 := site_isomorphism.SiteTransportSites.Read(in[0])
					cover3 := c.Have(
						"the final site has the transported coverage",
						"coverage(C'', J'')",
						By(cover2, sites2, At(site_isomorphism.IsomorphismOfSitesCoverage, C2, J2, C3, J3, Θ2)))
					points3 := c.Have(
						"each final index is a point",
						"∀i:I. i ∈ X'' ⇒ site_point(C'', J'', P''(i), a''(i))",
						Derive(func(d *Argument) {
							i := d.FixAs[I]("i")
							d.Show(
								"the second transport carries the points",
								By(
									cover2,
									eachPoint2,
									sites2,
									in[1],
									d.Assume(),
									At(
										site_isomorphism.SitePointsTransportPoints, C2, J2, X2, P2, a2, C3, J3, X3, P3, a3, Θ2, β2, μ2, i)))
						}))
					pre3 := c.Have(
						"the final coefficients are a module presheaf",
						"module_site_presheaf(R, C'', F'', res'')",
						By(
							pre2,
							in[0],
							At(site_isomorphism.TransportTargetPresheaf, R, C2, J2, F2, r2, C3, J3, F3, r3, Θ2, θ2)))
					n, γ := c.FixAs[Nat]("n"), c.FixAs[cochainTreeFamily]("γ")
					term := c.Assume()
					coordinates := c.Have(
						"every coordinate of γ is a class of its degree",
						"∀m:num. γ(m) ∈ «godementTerm»(m, U).carrier",
						By(
							cover,
							eachPoint,
							pre,
							h[5],
							term,
							At(godementSupportedCoordinatesIn, R, C, J, X, P, a, F, res, U, n, γ)))
					c.Do(Funext())
					m := c.FixAs[Nat]("m")
					c.Show(
						"in each degree the composite transport is the second after the first",
						By(
							h[3],
							h[4],
							h[5],
							cover,
							eachPoint,
							pre,
							in[0],
							in[1],
							cover3,
							points3,
							pre3,
							coordinates.At(m),
							At(godementTransportComposition,
								R, C, J, X, P, a, F, res, C2, J2, X2, P2, a2, F2, r2, Θ, θ, β, μ, U,
								C3, J3, X3, P3, a3, F3, r3, Θ2, θ2, β2, μ2, m, γ)))
				})),
			Case(
				"the cochain transport commutes with coefficient maps",
				Derive(func(c *Argument) {
					K, r := c.FixAs[Fun[A, ModuleOps[B, N]]]("K"), c.FixAs[Fun2[M, N, N]]("r")
					K2, rk2 := c.FixAs[Fun[A, ModuleOps[B, G]]]("K'"), c.FixAs[Fun2[M, G, G]]("r'")
					τ, phi, phi2 :=
						c.FixAs[Fun2[A, N, G]]("τ"), c.FixAs[Fun2[A, D, N]]("φ"), c.FixAs[Fun2[A, E, G]]("φ'")
					in := c.Conjuncts(
						c.Assume(),
						"the new coefficient presheaf",
						"the new site transport",
						"the source coefficient map",
						"the target coefficient map",
						"the coefficient equation")
					preK := in[0]
					preK2 := c.Have(
						"the new target coefficients are a module presheaf",
						"module_site_presheaf(R,C',K',r')",
						By(preK, in[1], At(site_isomorphism.TransportTargetPresheaf, R, C, J, K, r, C2, J2, K2, rk2, Θ, τ)))
					premises := append(append([]any(nil), structure...), h[5], in[1], preK, preK2, in[2], in[3], in[4],
						At(
							godementTransportCoefficientSquare,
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
							K,
							r,
							K2,
							rk2,
							τ,
							phi,
							phi2,
							U))
					c.Show(
						"read the coefficient square on every supported cochain",
						By(premises...))
				})),
			Case(
				"a naturally trivial automorphism fixes the cohomology classes at the object",
				Derive(func(c *Argument) {
					Psi := c.FixAs[FunctorOps[A, M, A, M]]("Ψ")
					psi := c.FixAs[Fun2[A, D, D]]("ψ")
					η := c.FixAs[Fun[A, M]]("η")
					β2, μ2 := c.FixAs[Fun[I, I]]("β'"), c.FixAs[Fun3[I, A, Z, Z]]("μ'")
					in := c.Assume()
					n := c.FixAs[Nat]("n")
					κ := c.FixAs[Set[cochainTreeFamily]]("κ")
					class := c.Assume()
					c.Show(
						"use the dimension-shifting identity for the automorphism",
						By(
							cover,
							h[1],
							h[2],
							h[5],
							in,
							class,
							At(
								godementAutomorphismTransportIdentity,
								R,
								C,
								J,
								X,
								P,
								a,
								F,
								res,
								Psi,
								psi,
								η,
								β2,
								μ2,
								U,
								n,
								κ)))
				})),
		))
}
