// godement_resolution_maps.go — a map of coefficients induces cochain maps
// of the complexes of sections of the Godement resolutions
// (GodementCoefficientMap), and an isomorphism of sheaves carries exactness
// of the complexes of sections across (GodementCohomologyExactnessTransport).

package godement_coefficients

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementCoefficientMap — a map of presheaves of modules induces, over every object, a cochain map
// between the complexes of sections of the Godement resolutions, acting on the trees of each term:
// in each degree the map of classes commutes with every coface, so the map of supported cochains is
// a cochain map (cochain_complex.SupportedCofaceCochainMap).
var GodementCoefficientMap = godementCoefficientMapThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientMap",
	Key:  "prop_42ab9f293e446282",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"U ∈ C.objects",
		},
		Conclusion: "cochain_map(R, " +
			"    godement_complex(R, C, X, P, a, F, res, U), " +
			"    godement_complex(R, C, X, P, a, G, res', U), " +
			"    λn:num. godement_complex_map(R, C, X, P, a, G, res', U, φ))",
		Abbrev: Abbrev{
			{Name: "targetRestrictionAt", Text: "godement_restriction(R, C, X, P, a, G, res')"},
			{Name: "dstD", Text: "godement_differential(R, C, X, P, a, G, res')"},
			{Name: "dstClass", Text: "godement_class(R, C, X, P, a, G, res')"},
			// The coface j of degree k on classes: the union of the classes of the cofaces of the representatives.
			{Name: "dstCoface", Text: "λk:num. " +
				"λj:num. " +
				"λU:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"    ⋃{«dstClass»(k + 1, U, godement_coface(U, j, t)):set( " +
				"            prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))) | " +
				"        t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)) | " +
				"        t ∈ γ}"},
			{Name: "srcCofaceRep", Text: "λk:num. " +
				"λj:num. " +
				"λU:A. " +
				"∀t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)). " +
				"    t ∈ godement_trees(C, X, P, F, k, U) ⇒ " +
				"    «classCoface»(k, j, U, «godementClass»(k, U, t)) = " +
				"    «godementClass»(k + 1, U, godement_coface(U, j, t))"},
			{Name: "dstCofaceRep", Text: "λk:num. " +
				"λj:num. " +
				"λU:A. " +
				"∀t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)). " +
				"    t ∈ godement_trees(C, X, P, G, k, U) ⇒ " +
				"    «dstCoface»(k, j, U, «dstClass»(k, U, t)) = «dstClass»(k + 1, U, godement_coface(U, j, t))"},
			// The map of classes of degree k over W: the coefficient map applied to a class put at degree k.
			// The complexes of sections over U written out: the supported cochains of the degrees.
			{Name: "sourcePacked", Text: "pack_complex( " +
				"    λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    λδ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
				"    λm:num. " +
				"        «godementTerm»(m, U).add(γ(m), δ(m)), " +
				"    λm:num. «godementTerm»(m, U).zero, " +
				"    λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). λm:num. " +
				"        «godementTerm»(m, U).neg(γ(m)), " +
				"    λu:B. λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). λm:num. " +
				"        «godementTerm»(m, U).smul(u, γ(m)), " +
				"    λn:num. " +
				"        {γ:num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) | " +
				"            γ(n) ∈ «godementTerm»(n, U).carrier ∧ " +
				"            (∀m:num. m ≠ n ⇒ γ(m) = «godementTerm»(m, U).zero)}, " +
				"    λn:num. λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). λm:num. " +
				"        COND(m = n + 1, «godementDifferential»(n, U, γ(n)), «godementTerm»(m, U).zero))"},
			{Name: "targetPacked", Text: "pack_complex( " +
				"    λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). " +
				"    λδ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). " +
				"    λm:num. " +
				"        «targetTerm»(m, U).add(γ(m), δ(m)), " +
				"    λm:num. «targetTerm»(m, U).zero, " +
				"    λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). λm:num. " +
				"        «targetTerm»(m, U).neg(γ(m)), " +
				"    λu:B. λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). λm:num. " +
				"        «targetTerm»(m, U).smul(u, γ(m)), " +
				"    λn:num. " +
				"        {γ:num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))) | " +
				"            γ(n) ∈ «targetTerm»(n, U).carrier ∧ " +
				"            (∀m:num. m ≠ n ⇒ γ(m) = «targetTerm»(m, U).zero)}, " +
				"    λn:num. λγ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)))). λm:num. " +
				"        COND(m = n + 1, «dstD»(n, U, γ(n)), «targetTerm»(m, U).zero))"},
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
		G *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		U *Expr[A],
		coverage, points, source, target, coefficients, object Fact,
	) {
		cofaces := b.Have(
			"over U the cofaces of both resolutions are linear and act on representatives",
			Statement{
				Binders:    "∀n i:num.",
				Hypotheses: []string{"i ≤ n + 1"},
				Conclusion: "module_homomorphism(R, " +
					"    «godementTerm»(n, U), " +
					"    «godementTerm»(n + 1, U), " +
					"    «classCoface»(n, i, U)) ∧ " +
					"«srcCofaceRep»(n, i, U) ∧ " +
					"module_homomorphism(R, «targetTerm»(n, U), «targetTerm»(n + 1, U), «dstCoface»(n, i, U)) ∧ " +
					"«dstCofaceRep»(n, i, U)",
			},
			Derive(func(c *Argument) {
				n, i := c.FixAs[Nat]("n"), c.FixAs[Nat]("i")
				bound := c.Assume()
				sourceLaws := c.Conjuncts(
					GroupPremises(
						coverage,
						points,
						source,
						bound,
						godement_complex.GodementCofaces.At(R, C, J, X, P, a, F, res, n, i)),
					"the source coface is a map of presheaves of modules",
					"it acts on representatives")
				targetLaws := c.Conjuncts(
					GroupPremises(
						coverage,
						points,
						target,
						bound,
						godement_complex.GodementCofaces.At(R, C, J, X, P, a, G, rp, n, i)),
					"the target coface is a map of presheaves of modules",
					"it acts on representatives")
				c.Show(
					"the components over U and the laws at U",
					By(
						object,
						site.SheafMapLinear.Read(sourceLaws[0]).AsFact().At(U),
						sourceLaws[1],
						site.SheafMapLinear.Read(targetLaws[0]).AsFact().At(U),
						targetLaws[1]))
			}))
		b.Have(
			"over U the cofaces of F are linear",
			Statement{
				Binders: "∀n i:num.",
				Hypotheses: []string{
					"i ≤ n + 1",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «godementTerm»(n, U), " +
					"    «godementTerm»(n + 1, U), " +
					"    «classCoface»(n, i, U))",
			},
			Derive(func(c *Argument) {
				n, i := c.FixAs[Nat]("n"), c.FixAs[Nat]("i")
				c.Show(
					"the first of the coface laws",
					By(c.Assume(), cofaces.At(n, i)))
			}))
		b.Have(
			"over U the cofaces of G are linear",
			Statement{
				Binders: "∀n i:num.",
				Hypotheses: []string{
					"i ≤ n + 1",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «targetTerm»(n, U), " +
					"    «targetTerm»(n + 1, U), " +
					"    «dstCoface»(n, i, U))",
			},
			Derive(func(c *Argument) {
				n, i := c.FixAs[Nat]("n"), c.FixAs[Nat]("i")
				c.Show(
					"the third of the coface laws",
					By(c.Assume(), cofaces.At(n, i)))
			}))
		b.Have(
			"over U the differential of F is the alternating sum of its cofaces",
			Statement{
				Binders:    "∀n:num. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{"s ∈ «godementTerm»(n, U).carrier"},
				Conclusion: "«godementDifferential»(n, U, s) = " +
					"module_sum(«godementTerm»(n + 1, U).add, " +
					"    «godementTerm»(n + 1, U).zero, " +
					"    0 .. n + 1, " +
					"    λi:num. " +
					"        «godementTerm»(n + 1, U).smul(alternating_sign(R.one, R.neg, i), " +
					"            «classCoface»(n, i, U, s)))",
			},
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				c.Show(
					"the differential of F in degree n",
					By(
						coverage,
						points,
						source,
						object,
						godement_complex.GodementDifferentialValues.At(R, C, J, X, P, a, F, res, n, U)))
			}))
		b.Have(
			"over U the differential of G is the alternating sum of its cofaces",
			Statement{
				Binders:    "∀n:num. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
				Hypotheses: []string{"s ∈ «targetTerm»(n, U).carrier"},
				Conclusion: "«dstD»(n, U, s) = " +
					"module_sum(«targetTerm»(n + 1, U).add, " +
					"    «targetTerm»(n + 1, U).zero, " +
					"    0 .. n + 1, " +
					"    λi:num. " +
					"        «targetTerm»(n + 1, U).smul(alternating_sign(R.one, R.neg, i), «dstCoface»(n, i, U, s)))",
			},
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				c.Show(
					"the differential of G in degree n",
					By(
						coverage,
						points,
						target,
						object,
						godement_complex.GodementDifferentialValues.At(R, C, J, X, P, a, G, rp, n, U)))
			}))
		b.Have(
			"over U the map of classes is linear in every degree",
			"∀n:num. module_homomorphism(R, «godementTerm»(n, U), «targetTerm»(n, U), «classMap»(n, U))",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				c.Show(
					"the map of classes of degree n",
					By(
						coverage,
						points,
						source,
						target,
						coefficients,
						object,
						GodementCoefficientTermAt.At(R, C, X, P, a, F, res, G, rp, φ, J, n, U)))
			}))
		b.Have(
			"over U the map of classes commutes with every coface",
			Statement{
				Binders: "∀n i:num. ∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ «godementTerm»(n, U).carrier",
					"i ≤ n + 1",
				},
				Conclusion: "«classMap»(n + 1, U, «classCoface»(n, i, U, s)) = " +
					"«dstCoface»(n, i, U, «classMap»(n, U, s))",
			},
			Derive(func(c *Argument) {
				n, i := c.FixAs[Nat]("n"), c.FixAs[Nat]("i")
				s := c.FixAs[treeClass]("s")
				given := c.Conjuncts(
					c.Assume(),
					"s is a class of degree n",
					"i is a coface index")
				laws := c.Conjuncts(
					GroupPremises(given[1], cofaces.At(n, i)),
					"the source coface is linear",
					"it acts on source representatives",
					"the target coface is linear",
					"it acts on target representatives")
				c.Show(
					"the square of the coface i",
					By(
						coverage,
						points,
						source,
						target,
						coefficients,
						object,
						given[0],
						given[1],
						laws[1],
						laws[3],
						godementCoefficientCofaceSquare.At(R, C, X, P, a, F, res, G, rp, φ, J, U, n, i, s)))
			}))
		b.Have(
			"the complex of F over U is the supported complex of its degrees",
			"godement_complex(R, C, X, P, a, F, res, U) = «sourcePacked»",
			Simp(Fwd(godement_complex.GodementComplexDef)),
			Basic())
		b.Have(
			"so is the complex of G",
			"godement_complex(R, C, X, P, a, G, res', U) = «targetPacked»",
			Simp(Fwd(godement_complex.GodementComplexDef)),
			Basic())
		b.Have(
			"the coefficient map of cochains applies the map of classes degree by degree",
			"∀u:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). ∀m:num. "+
				"    godement_complex_map(R, C, X, P, a, G, res', U, φ, u, m) = «classMap»(m, U, u(m))",
			By(At(GodementCoefficientRead, R, C, X, P, a, F, res, G, rp, φ, U)))
		b.Show(
			"the map of supported cochains of two coface families",
			Cite(
				cochain_complex.SupportedCofaceCochainMap,
				R,
				b.TermAs[Fun[Nat, ModuleOps[B, treeClass]]]("λn:num. «godementTerm»(n, U)"),
				b.TermAs[Fun[Nat, ModuleOps[B, targetTreeClass]]]("λn:num. «targetTerm»(n, U)"),
				b.TermAs[Fun3[Nat, Nat, treeClass, treeClass]]("λn:num. λi:num. «classCoface»(n, i, U)"),
				b.TermAs[Fun3[Nat, Nat, targetTreeClass, targetTreeClass]]("λn:num. λi:num. «dstCoface»(n, i, U)"),
				b.TermAs[Fun2[Nat, treeClass, treeClass]]("λn:num. «godementDifferential»(n, U)"),
				b.TermAs[Fun2[Nat, targetTreeClass, targetTreeClass]]("λn:num. «dstD»(n, U)"),
				b.TermAs[Fun2[Nat, treeClass, targetTreeClass]]("λn:num. «classMap»(n, U)"),
				b.TermAs[Fun2[Fun[Nat, treeClass], Nat, targetTreeClass]](
					"godement_complex_map(R, C, X, P, a, G, res', U, φ)"),
				b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]](
					"godement_complex(R, C, X, P, a, F, res, U)"),
				b.TermAs[chain_complex.ComplexOps[B, targetCochainTreeFamily]](
					"godement_complex(R, C, X, P, a, G, res', U)")),
			ApplyResident())
	}),
})}

// GodementCohomologyExactnessTransport preserves vanishing under a natural sectionwise isomorphism.
var GodementCohomologyExactnessTransport = godementCohomologyExactnessTransportThm{family.Add(registry.ProofEntry{
	Name: "GodementCohomologyExactnessTransport", Key: "prop_c2f8dd7f80242877",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀U:A. " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"∀W:A. W∈C.objects ⇒ module_isomorphism(R,F(W),G(W),φ(W))",
			"U∈C.objects",
			"cocycles(«sourceComplexAt»(U),n)=coboundaries(«sourceComplexAt»(U),n)",
		},
		Conclusion: "cocycles(«targetComplexAt»(U),n)=coboundaries(«targetComplexAt»(U),n)",
		Abbrev: Abbrev{
			{Name: "sourceComplexAt", Text: "godement_complex(R,C,X,P,a,F,res)"},
			{Name: "targetComplexAt", Text: "godement_complex(R,C,X,P,a,G,res')"},
			{Name: "coefficientCochainAt", Text: "λW:A. λk:num. godement_complex_map(R,C,X,P,a,G,res',W,φ)"},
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
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		U *Expr[A],
		n *Expr[Nat],
		coverage, points, sourcePresheaf, targetPresheaf, coefficients, isomorphisms, object, exact Fact,
	) {
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«sourceComplexAt»(U)")
		P0 := b.TermAs[chain_complex.ComplexOps[B, targetCochainTreeFamily]]("«targetComplexAt»(U)")
		f := b.TermAs[Fun2[Nat, cochainTreeFamily, targetCochainTreeFamily]]("«coefficientCochainAt»(U)")
		read := func(k *Expr[Nat]) []Fact {
			law := At(GodementCochainIsomorphism, R, C, X, P, a, F, res, G, resPrime, φ, J, U, k)
			return b.Conjuncts(
				GroupPremises(
					coverage, points, sourcePresheaf, targetPresheaf, coefficients, isomorphisms, object, law),
				"the source complex",
				"the target complex",
				"the cochain map",
				"the term isomorphism")
		}
		level := read(n)
		succ := b.TermAs[Nat]("n+1")
		next := read(succ)
		active := b.Conjuncts(
			b.Unfolded(level[3], module_homomorphism.ModuleIsomorphismDef),
			"the active term map is linear",
			"the active term map is injective",
			"the active term map is onto")
		successor := b.Conjuncts(
			b.Unfolded(next[3], module_homomorphism.ModuleIsomorphismDef),
			"the successor term map is linear",
			"the successor term map is injective",
			"the successor term map is onto")
		source := b.Have(
			"the active source module carrier is the cochain term",
			"complex_module(«sourceComplexAt»(U),n).carrier=«sourceComplexAt»(U).terms(n)",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		target := b.Have(
			"the active target module carrier is the cochain term",
			"complex_module(«targetComplexAt»(U),n).carrier=«targetComplexAt»(U).terms(n)",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		nextSource := b.Have(
			"the next source module carrier is the cochain term",
			"complex_module(«sourceComplexAt»(U),n+1).carrier=«sourceComplexAt»(U).terms(n+1)",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		middle := b.Have(
			"the cochain map is onto in degree n",
			"image(«coefficientCochainAt»(U,n),«sourceComplexAt»(U).terms(n))=«targetComplexAt»(U).terms(n)",
			source.RwRev(),
			target.RwRev(),
			By(active[2]))
		inj := b.Have(
			"the cochain map is injective in the successor degree",
			"injective_on(«sourceComplexAt»(U).terms(n+1),«coefficientCochainAt»(U,n+1))",
			nextSource.RwRev(),
			By(successor[1]))
		b.Show(
			"the coefficient cochain map transports exactness",
			By(
				level[0],
				level[1],
				level[2],
				exact,
				middle,
				inj,
				At(cochain_complex.CochainMapTransportsExactness, R, Q, P0, f, n)))
	}),
})}
