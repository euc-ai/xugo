// What the induced maps preserve. A composite of maps of presheaves induces
// the composite cochain map (GodementCoefficientComposition); a map whose
// components are isomorphisms induces isomorphisms of every term
// (GodementCoefficientIsomorphism) and of the complexes of sections, degree
// by degree (GodementCochainIsomorphism), a map of modules read through
// coordinates being an isomorphism when it is one on the coordinates
// (module_homomorphism.IsomorphismAcrossIsomorphisms).

package godement_coefficients

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/registry"
)

type finalGermTree = Fun[liftPath, Prod[A, Prod[Z, H]]]

type finalTreeClass = Set[finalGermTree]

// GodementCoefficientComposition — the cochain maps two composable maps of presheaves φ and ψ
// induce compose: on a cochain over U, the map of ψ ∘ φ is the map of ψ after the map of φ.
var GodementCoefficientComposition = godementCoefficientCompositionThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientComposition",
	Key:  "prop_a801b889129691d4",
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
			"∀L:(A→module_ops(B,H)). " +
			"∀v:(M→H→H). " +
			"∀ψ:(A→E→H). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀γ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"module_site_presheaf(R,C,L,v)",
			"site_sheaf_map(R,C,G,res',L,v,ψ)",
			"U∈C.objects",
			"γ∈«sourceComplex».terms(n)",
		},
		Conclusion: "«compositeCochains»(γ)=«finalCochains»(«middleCochains»(γ))",
		Abbrev: Abbrev{
			{Name: "sourceComplex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "middleCochains", Text: "godement_complex_map(R,C,X,P,a,G,res',U,φ)"},
			{Name: "finalCochains", Text: "godement_complex_map(R,C,X,P,a,L,v,U,ψ)"},
			{Name: "compositeCochains", Text: "godement_complex_map(R,C,X,P,a,L,v,U,λW:A. λs:D. ψ(W,φ(W,s)))"},
			{Name: "middleTreeMap", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). «treeImage»(t)"},
			{Name: "finalTreeMap", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(t(c)),fst(snd(t(c))),ψ(fst(t(c)),snd(snd(t(c)))))"},
			{Name: "compositeTreeMap", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(t(c)),fst(snd(t(c))),ψ(fst(t(c)),φ(fst(t(c)),snd(snd(t(c))))))"},
			{Name: "finalClassAt", Text: "godement_class(R,C,X,P,a,L,v)"},
			// The classes in degree m of the representatives of γ(m), their sections mapped by ψ ∘ φ.
			{Name: "compositeClasses", Text: "λm:num. " +
				"    {«finalClassAt»(m,U,«compositeTreeMap»(s)):set(prod(num,num→prod(I,Z))→prod(A,prod(Z,H))) | " +
				"        s:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        s∈γ(m)}"},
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
		rp *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		L *Arrow[A, ModuleOps[B, H]],
		v *Arrow2[M, H, H],
		ψ *Arrow2[A, E, H],
		U *Expr[A],
		n *Expr[Nat],
		γ *Expr[cochainTreeFamily],
		coverage, points, sourcePresheaf, middlePresheaf, firstMap, finalPresheaf, secondMap, object, supported Fact,
	) {
		support := b.Have(
			"the cochain is supported in its degree",
			"γ(n)∈«godementTerm»(n,U).carrier ∧ (∀m:num. m≠n ⇒ γ(m)=«godementTerm»(m,U).zero)",
			By(
				supported,
				chain_complex.ComplexModuleDef,
				module_record.ModCarrierDef,
				At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, γ)))
		supp := b.Conjuncts(
			support,
			"the active class",
			"the off-degree zeros")
		b.Do(Funext())
		m := b.FixAs[Nat]("m")
		first := b.Have(
			"the first coefficient map is linear and reads the class of each mapped representative",
			"module_homomorphism(R,«godementTerm»(m,U),«targetTerm»(m,U),«classMap»(m,U)) ∧ "+
				"(∀σ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    σ∈«godementTerm»(m,U).carrier ∧ t∈σ ⇒ «classMap»(m,U,σ)=«imageClass»(m,U,t))",
			By(
				coverage,
				points,
				sourcePresheaf,
				middlePresheaf,
				firstMap,
				object,
				At(GodementCoefficientTermAt, R, C, X, P, a, F, res, G, rp, φ, J, m, U)))
		second := b.Have(
			"the second coefficient map reads the class of every mapped representative",
			Statement{
				Binders: "∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
					"∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
				Hypotheses: []string{
					"σ ∈ «targetTerm»(m, U).carrier",
					"t ∈ σ",
				},
				Conclusion: "«finalCochains»(λk:num. COND(k = m, σ, «targetTerm»(k, U).zero), m) = " +
					"«finalClassAt»(m, U, «finalTreeMap»(t))",
			},
			By(
				coverage,
				points,
				middlePresheaf,
				finalPresheaf,
				secondMap,
				object,
				At(GodementCoefficientTermAt, R, C, X, P, a, G, rp, L, v, ψ, J, m, U)))
		firstLaws := b.Conjuncts(
			first,
			"the first term map is linear",
			"the first representative formula")
		srcModule := b.Have(
			"the source term is a module",
			"module_on(R,«godementTerm»(m,U))",
			By(module_homomorphism.HomSource.Read(firstLaws[0])))
		zero := b.Have(
			"the zero of that term is in its carrier",
			"«godementTerm»(m,U).zero∈«godementTerm»(m,U).carrier",
			By(group.OneIn.Read(module.AddGroupOn.Read(srcModule))))
		active := b.Have(
			"every component of the supported family lies in the relevant class carrier",
			"γ(m)∈«godementTerm»(m,U).carrier",
			By(supp[0], supp[1].At(m), zero))
		representatives := At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, m, U)
		t, rep := b.ObtainAs[germTree](
			"choose a representative of the component",
			"∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    t∈godement_trees(C,X,P,F,m,U) ∧ γ(m)=godement_class(R,C,X,P,a,F,res,m,U,t)",
			By(active, representatives))
		member := b.Have(
			"the selected tree belongs to this component's class",
			"t∈γ(m)",
			By(
				points,
				sourcePresheaf,
				rep,
				At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, F, res, m, U, t)))
		readFirst := At(GodementCoefficientRead, R, C, X, P, a, F, res, G, rp, φ, U)
		readNext := At(GodementCoefficientRead, R, C, X, P, a, G, rp, L, v, ψ, U)
		firstRead := b.Have(
			"the first map gives the chosen representative with its coefficients mapped",
			"«middleCochains»(γ,m)=«imageClass»(m,U,t)",
			By(active, member, readFirst.At(γ, m), firstLaws[1].At(b.TermAs[treeClass]("γ(m)"), t)))
		middleTree := b.TermAs[targetGermTree]("«middleTreeMap»(t)")
		validMiddle := b.Have(
			"the mapped tree is a valid representative over the intermediate sheaf",
			"«middleTreeMap»(t)∈godement_trees(C,X,P,G,m,U)",
			By(rep, firstMap, At(GodementCoefficientTree, R, C, X, P, F, res, G, rp, φ, m, U, t)))
		middleRep := b.Have(
			"the mapped tree is a member of the first image, which lies in the carrier",
			"«middleCochains»(γ,m)∈«targetTerm»(m,U).carrier ∧ «middleTreeMap»(t)∈«middleCochains»(γ,m)",
			By(
				firstRead,
				validMiddle,
				points,
				middlePresheaf,
				At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, G, rp, m, U),
				At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, G, rp, m, U, middleTree)))
		all := b.Have(
			"each representative maps under the composite to the same class",
			Statement{
				Binders: "∀s:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ γ(m)",
				},
				Conclusion: "«finalClassAt»(m, U, «compositeTreeMap»(s)) = «finalCochains»(«middleCochains»(γ), m)",
			},
			Derive(func(c *Argument) {
				s := c.FixAs[germTree]("s")
				in := c.Assume()
				read := c.Have(
					"the original first image also uses this representative",
					"«middleCochains»(γ,m)=«imageClass»(m,U,s)",
					By(in, active, readFirst.At(γ, m), firstLaws[1].At(c.TermAs[treeClass]("γ(m)"), s)))
				valid := c.Have(
					"the image of this representative is valid",
					"«middleTreeMap»(s)∈godement_trees(C,X,P,G,m,U)",
					By(
						active,
						in,
						representatives,
						firstMap,
						At(GodementCoefficientTree, R, C, X, P, F, res, G, rp, φ, m, U, s)))
				image := c.TermAs[targetGermTree]("«middleTreeMap»(s)")
				rep := c.Have(
					"it is a representative of the first image",
					"«middleTreeMap»(s)∈«middleCochains»(γ,m)",
					By(
						read,
						valid,
						points,
						middlePresheaf,
						At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, G, rp, m, U, image)))
				iteration := c.Have(
					"the second map can use that first image representative",
					"«finalCochains»(«middleCochains»(γ),m)=«finalClassAt»(m,U,«finalTreeMap»(«middleTreeMap»(s)))",
					By(
						middleRep,
						rep,
						readNext.At(c.TermAs[targetCochainTreeFamily]("«middleCochains»(γ)"), m),
						second.At(c.TermAs[targetTreeClass]("«middleCochains»(γ,m)"), image)))
				equals := c.Have(
					"mapping the tree twice is mapping its sections by the composite over each neighbourhood",
					"«finalTreeMap»(«middleTreeMap»(s))=«compositeTreeMap»(s)",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					Basic())
				c.Show(
					"the two equal trees give the same class",
					By(iteration, equals))
			}))
		single := b.Have(
			"the composite representative classes form a singleton",
			"«compositeClasses»(m)={«finalCochains»(«middleCochains»(γ),m)}",
			Funext(),
			Derive(func(c *Argument) {
				c.FixAs[finalTreeClass]("δ")
				c.Iff()
				c.Forward(
					"each class in the composite image is the iterated class",
					func(d *Argument, in Fact) {
						s, rep := d.ObtainAs[germTree](
							"choose the representative in the composite image",
							"∃s:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
								"    s∈γ(m) ∧ δ=«finalClassAt»(m,U,«compositeTreeMap»(s))",
							BySets(in))
						part := d.Conjuncts(
							rep,
							"the chosen tree belongs to the input class",
							"the image member is its mapped class")
						value := d.Simplified(GroupPremises(part[0], all.At(s)))
						d.Show(
							"the unique iterated value belongs to its singleton",
							Simp(Fwd(part[1]), Fwd(value)),
							BySets())
					})
				c.Backward(
					"the chosen original representative gives the iterated class",
					func(d *Argument, in Fact) {
						value := d.Simplified(GroupPremises(member, all.At(t)))
						only := d.Have(
							"the singleton member is its unique class",
							"δ=«finalCochains»(«middleCochains»(γ),m)",
							BySets(in))
						exists := d.Have(
							"the original chosen representative witnesses membership",
							"∃s:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
								"    s∈γ(m) ∧ δ=«finalClassAt»(m,U,«compositeTreeMap»(s))",
							Derive(func(e *Argument) {
								e.Take(t)
								e.Show(
									"the witness represents the iterated class",
									By(only, member, value))
							}))
						d.Show(
							"the iterated class is in the composite image",
							BySets(exists))
					})
			}))
		composite := b.Have(
			"the composite map takes the union of the representative classes",
			"«compositeCochains»(γ,m)=⋃«compositeClasses»(m)",
			Simp(Fwd(GodementComplexMapDef)),
			Basic())
		b.Show(
			"taking the union of the single composite class gives the iterated value",
			Simp(Fwd(composite), Fwd(single), Fwd(set_algebra.UnionsSing)),
			Basic())
	}),
})}

// GodementCoefficientIsomorphism carries a natural sectionwise isomorphism to every term.
var GodementCoefficientIsomorphism = godementCoefficientIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "GodementCoefficientIsomorphism", Key: "prop_49a773d18eda921c",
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
			"∀n:num. " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"∀W:A. W∈C.objects ⇒ module_isomorphism(R,F(W),G(W),φ(W))",
			"U∈C.objects",
		},
		Conclusion: "module_isomorphism(R,«sourceTerms»(U),«targetTerms»(U),«coefficientOnTerm»(U))",
		Abbrev: Abbrev{
			{Name: "sourceTerms", Text: "λW:A. godement_module(R,C,X,P,a,F,res,n,W)"},
			{Name: "targetTerms", Text: "λW:A. godement_module(R,C,X,P,a,G,res',n,W)"},
			{Name: "targetRestrictions", Text: "godement_restriction(R,C,X,P,a,G,res',n)"},
			{Name: "packSourceTerm", Text: "λW:A. " +
				"λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λk:num. " +
				"    COND(k=n,s,godement_module(R,C,X,P,a,F,res,k,W).zero)"},
			{Name: "coefficientOnTerm", Text: "λW:A. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    godement_complex_map(R,C,X,P,a,G,res',W,φ,«packSourceTerm»(W,s),n)"},
			{Name: "sourceGermFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "sourceFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "sourceLeafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res,fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "sourceLeafCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«sourceLeafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈σ},«sourceGermFactors»( " +
				"            q).zero)"},
			{Name: "targetGermFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),G,res')"},
			{Name: "targetFamilies", Text: "godement_sheaf(C,X,P,a,G,res')"},
			{Name: "targetLeafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. G(W).carrier,res',fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "targetLeafCoordinates", Text: "λW:A. " +
				"λσ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«targetLeafGerm»(τ,q):set(prod(A,prod(Z,E))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | τ∈σ},«targetGermFactors»( " +
				"            q).zero)"},
			{Name: "coordinateStalkMap", Text: "λq:prod(I,Z). " +
				"    site_stalk_map(C,P(fst(q)),a(fst(q)),λW:A. G(W).carrier,res',φ)"},
			{Name: "leafProductMap", Text: "indexed_module_map( " +
				"    godement_lifts(X,P,U),«targetGermFactors»,«coordinateStalkMap»)"},
			{Name: "targetZeroTerm", Text: "godement_module(R,C,X,P,a,G,res',0,U)"},
			{Name: "sourceZeroFamily", Text: "λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λk:num. " +
				"    COND(k=0,σ,godement_module(R,C,X,P,a,F,res,k,U).zero)"},
			{Name: "zeroCoefficient", Text: "λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    godement_complex_map(R,C,X,P,a,G,res',U,φ,«sourceZeroFamily»(σ),0)"},
			{Name: "sourceRootObject", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    fst(τ(«singlePath»(q)))"},
			{Name: "sourceRootLift", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    fst(snd(τ(«singlePath»(q))))"},
			{Name: "sourceTreeBelow", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    τ(«prependLift»(q,c))"},
			{Name: "sourceSubtreeClass", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    godement_class(R,C,X,P,a,F,res,n,«sourceRootObject»(τ,q),«sourceTreeBelow»(τ,q))"},
			{Name: "sourceRootStalks", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«sourceTerms»,«godementRestriction»(n))"},
			{Name: "sourceSubtreeGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «sourceTerms»(W).carrier,«godementRestriction»(n),«sourceRootObject»(τ,q),«sourceRootLift»(τ,q),«sourceSubtreeClass»(τ,q))"},
			{Name: "sourceSubtreeCoordinates", Text: "λW:A. " +
				"λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«sourceSubtreeGerm»(τ,q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈σ},«sourceRootStalks»( " +
				"            q).zero)"},
			{Name: "sourcePreviousFamilies", Text: "godement_sheaf( " +
				"    C,X,P,a,«sourceTerms»,«godementRestriction»(n))"},
			{Name: "sourceNextTerm", Text: "λW:A. godement_module(R,C,X,P,a,F,res,n+1,W)"},
			{Name: "targetRootObject", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    fst(τ(«singlePath»(q)))"},
			{Name: "targetRootLift", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    fst(snd(τ(«singlePath»(q))))"},
			{Name: "targetTreeBelow", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    τ(«prependLift»(q,c))"},
			{Name: "targetSubtreeClass", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λq:prod(I,Z). " +
				"    godement_class(R,C,X,P,a,G,res',n,«targetRootObject»(τ,q),«targetTreeBelow»(τ,q))"},
			{Name: "targetRootStalks", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«targetTerms»,«targetRestrictions»)"},
			{Name: "targetSubtreeGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «targetTerms»(W).carrier,«targetRestrictions»,«targetRootObject»(τ,q),«targetRootLift»(τ,q),«targetSubtreeClass»(τ,q))"},
			{Name: "targetSubtreeCoordinates", Text: "λW:A. " +
				"λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,W),⋃{«targetSubtreeGerm»(τ,q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E))))))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | τ∈σ},«targetRootStalks»( " +
				"            q).zero)"},
			{Name: "targetPreviousFamilies", Text: "godement_sheaf( " +
				"    C,X,P,a,«targetTerms»,«targetRestrictions»)"},
			{Name: "targetNextTerm", Text: "λW:A. godement_module(R,C,X,P,a,G,res',n+1,W)"},
			{Name: "previousStalkMap", Text: "λq:prod(I,Z). " +
				"    site_stalk_map( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «targetTerms»(W).carrier,«targetRestrictions»,«coefficientOnTerm»)"},
			{Name: "subtreeProductMap", Text: "indexed_module_map( " +
				"    godement_lifts(X,P,U),«targetRootStalks»,«previousStalkMap»)"},
			{Name: "packSuccessor", Text: "λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λk:num. " +
				"    COND(k=n+1,σ,godement_module(R,C,X,P,a,F,res,k,U).zero)"},
			{Name: "successorCoefficient", Text: "λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    godement_complex_map(R,C,X,P,a,G,res',U,φ,«packSuccessor»(σ),n+1)"},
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
		n *Expr[Nat],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the original source presheaf",
			"the original target presheaf",
			"the natural coefficient map",
			"the sectionwise isomorphisms")
		cat := b.Have(
			"the site has an underlying category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		zero := b.TermAs[Nat]("0")
		b.Induct(n)
		b.Base(
			"the degree zero term map is an isomorphism",
			func(c *Argument) {
				U := c.FixAs[A]("U")
				obj := c.Assume()
				S := c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(0, U)")
				T := c.TermAs[ModuleOps[B, targetTreeClass]]("«targetZeroTerm»")
				SF := c.TermAs[ModuleOps[B, germFamily]]("«sourceFamilies»(U)")
				TF := c.TermAs[ModuleOps[B, targetGermFamily]]("«targetFamilies»(U)")
				sRead := c.TermAs[Fun[treeClass, germFamily]]("«sourceLeafCoordinates»(U)")
				tRead := c.TermAs[Fun[targetTreeClass, targetGermFamily]]("«targetLeafCoordinates»(U)")
				mapProd := c.TermAs[Fun[germFamily, targetGermFamily]]("«leafProductMap»")
				mapTerm := c.TermAs[Fun[treeClass, targetTreeClass]]("«zeroCoefficient»")
				sourceIso := c.Have(
					"the source term is isomorphic to the family of its leaf germs",
					"module_isomorphism(R,«godementTerm»(0, U),«sourceFamilies»(U),«sourceLeafCoordinates»(U))",
					By(h[0], h[1], h[2], obj, At(godement_terms.GodementDegreeZeroGerms, R, C, J, X, P, a, F, res)))
				targetIso := c.Have(
					"the target term is isomorphic to the family of its leaf germs",
					"module_isomorphism(R,«targetZeroTerm»,«targetFamilies»(U),«targetLeafCoordinates»(U))",
					By(
						h[0],
						h[1],
						h[3],
						obj,
						At(godement_terms.GodementDegreeZeroGerms, R, C, J, X, P, a, G, resPrime)))
				prodIso := c.Have(
					"the coefficient map on the families is an isomorphism",
					"module_isomorphism(R,«sourceFamilies»(U),«targetFamilies»(U),«leafProductMap»)",
					By(
						given,
						At(
							godement_germ_families.GodementFamiliesMapIsomorphism,
							R,
							C,
							X,
							P,
							a,
							F,
							res,
							G,
							resPrime,
							φ,
							J,
							U)))
				term := c.Have(
					"the term coefficient map is linear in degree zero",
					"module_homomorphism(R,«godementTerm»(0, U),«targetZeroTerm»,«zeroCoefficient»)",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						obj,
						At(GodementCoefficientResolution, R, C, X, P, a, F, res, G, resPrime, φ, J, zero)))
				square := c.Have(
					"the term coefficient map has the product map in leaf coordinates",
					Statement{
						Binders: "∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"σ ∈ «godementTerm»(0, U).carrier",
						},
						Conclusion: "«zeroCoefficient»(σ) ∈ «targetZeroTerm».carrier ∧ " +
							"«targetLeafCoordinates»(U, «zeroCoefficient»(σ)) = " +
							"«leafProductMap»(«sourceLeafCoordinates»(U, σ))",
					},
					Derive(func(d *Argument) {
						sigma := d.FixAs[treeClass]("σ")
						in := d.Assume()
						mapped := module_homomorphism.HomIn.Read(term).AsFact().At(sigma)
						t, tIn := d.ObtainAs[germTree](
							"take a representative of σ",
							"∃t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). t ∈ σ",
							By(
								h[1],
								h[2],
								h[3],
								h[4],
								term,
								in,
								At(GodementMappedRepresentatives, R, C, X, P, a, F, res, G, resPrime, φ, J, zero, U, sigma)))
						d.Show(
							"the image is the class of the mapped representative, whose leaf germs are those of σ mapped",
							By(
								h[1],
								h[2],
								h[3],
								h[4],
								obj,
								in,
								tIn,
								cat,
								mapped,
								module_homomorphism.HomTarget.Read(term),
								At(GodementCoefficientLeafValues, R, C, X, P, a, F, res, G, resPrime, φ, J, U, sigma, t),
								At(GodementCoefficientClass, R, C, X, P, a, F, res, G, resPrime, φ, zero, U, sigma, t)))
					}))
				c.Show(
					"the term coefficient map is an isomorphism in degree zero",
					By(
						sourceIso,
						targetIso,
						prodIso,
						square,
						At(
							module_homomorphism.IsomorphismAcrossIsomorphisms,
							R,
							S,
							T,
							SF,
							TF,
							sRead,
							tRead,
							mapProd,
							mapTerm)))
			})
		b.Step(
			"pass to the families of germs at the next degree",
			func(c *Argument, ih Fact) {
				index := c.Have(
					"the successor index is n plus one",
					"suc(n)=n+1",
					ByArith())
				k := c.TermAs[Nat]("n")
				next := c.TermAs[Nat]("n+1")
				c.Show(
					"prove the section isomorphism over each object",
					index.Rw(),
					Derive(func(d *Argument) {
						U := d.FixAs[A]("U")
						obj := d.Assume()
						S := d.TermAs[ModuleOps[B, treeClass]]("«sourceNextTerm»(U)")
						T := d.TermAs[ModuleOps[B, targetTreeClass]]("«targetNextTerm»(U)")
						SF := d.TermAs[ModuleOps[B, sourceSubtreeFamily]]("«sourcePreviousFamilies»(U)")
						TF := d.TermAs[ModuleOps[B, targetSubtreeFamily]]("«targetPreviousFamilies»(U)")
						sRead := d.TermAs[Fun[treeClass, sourceSubtreeFamily]]("«sourceSubtreeCoordinates»(U)")
						tRead := d.TermAs[Fun[targetTreeClass, targetSubtreeFamily]]("«targetSubtreeCoordinates»(U)")
						mapProd := d.TermAs[Fun[sourceSubtreeFamily, targetSubtreeFamily]]("«subtreeProductMap»")
						mapTerm := d.TermAs[Fun[treeClass, targetTreeClass]]("«successorCoefficient»")
						Sprev := d.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«sourceTerms»")
						Tprev := d.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«targetTerms»")
						Sres := d.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)")
						Tres := d.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«targetRestrictions»")
						prev := d.TermAs[Fun2[A, treeClass, targetTreeClass]]("«coefficientOnTerm»")
						sourceIso := d.Have(
							"the source successor term identifies with the family of lower stalk germs",
							"module_isomorphism( "+
								"    R,«sourceNextTerm»(U),«sourcePreviousFamilies»(U),«sourceSubtreeCoordinates»(U))",
							By(h[0], h[1], h[2], obj, At(godement_terms.GodementSuccessorGerms, R, C, J, X, P, a, F, res, k)))
						targetIso := d.Have(
							"the target successor term identifies with the family of lower stalk germs",
							"module_isomorphism( "+
								"    R,«targetNextTerm»(U),«targetPreviousFamilies»(U),«targetSubtreeCoordinates»(U))",
							By(
								h[0],
								h[1],
								h[3],
								obj,
								At(godement_terms.GodementSuccessorGerms, R, C, J, X, P, a, G, resPrime, k)))
						previous := d.Conjuncts(
							d.Have(
								"the previous term map is a morphism of presheaves",
								"module_site_presheaf(R,C,«sourceTerms»,«godementRestriction»(n)) ∧ "+
									"module_site_presheaf(R,C,«targetTerms»,«targetRestrictions») ∧ "+
									"site_sheaf_map( "+
									"    R,C,«sourceTerms»,«godementRestriction»(n),«targetTerms»,«targetRestrictions»,«coefficientOnTerm»)",
								By(
									h[0],
									h[1],
									h[2],
									h[3],
									h[4],
									At(GodementCoefficientResolution, R, C, X, P, a, F, res, G, resPrime, φ, J, k),
									site.ModuleSiteSheafDef.At(R, C, J, Sprev, Sres),
									site.ModuleSiteSheafDef.At(R, C, J, Tprev, Tres))),
							"the previous source presheaf",
							"the previous target presheaf",
							"the previous sheaf map")
						prodIso := d.Have(
							"the induced map of families of lower stalk germs is an isomorphism",
							"module_isomorphism(R,«sourcePreviousFamilies»(U),«targetPreviousFamilies»(U),«subtreeProductMap»)",
							By(
								h[0],
								h[1],
								previous[0],
								previous[1],
								previous[2],
								ih,
								At(
									godement_germ_families.GodementFamiliesMapIsomorphism,
									R,
									C,
									X,
									P,
									a,
									Sprev,
									Sres,
									Tprev,
									Tres,
									prev,
									J,
									U)))
						term := d.Have(
							"the successor term coefficient map is linear",
							"module_homomorphism(R,«sourceNextTerm»(U),«targetNextTerm»(U),«successorCoefficient»)",
							By(
								h[0],
								h[1],
								h[2],
								h[3],
								h[4],
								obj,
								At(GodementCoefficientResolution, R, C, X, P, a, F, res, G, resPrime, φ, J, next)))
						square := d.Have(
							"the successor map is this product map in the subtree coordinates",
							Statement{
								Binders: "∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"σ ∈ «sourceNextTerm»(U).carrier",
								},
								Conclusion: "«successorCoefficient»(σ) ∈ «targetNextTerm»(U).carrier ∧ " +
									"«targetSubtreeCoordinates»(U, «successorCoefficient»(σ)) = " +
									"«subtreeProductMap»(«sourceSubtreeCoordinates»(U, σ))",
							},
							Derive(func(e *Argument) {
								sigma := e.FixAs[treeClass]("σ")
								in := e.Assume()
								image := e.Have(
									"the image of σ lies in the next target term",
									"«successorCoefficient»(σ)∈«targetNextTerm»(U).carrier",
									By(in, module_homomorphism.HomIn.Read(term).AsFact().At(sigma)))
								sourceIn := e.Have(
									"the subtree coordinates of σ lie in the source families",
									"«sourceSubtreeCoordinates»(U,σ)∈«sourcePreviousFamilies»(U).carrier",
									By(
										in,
										sourceIso,
										module_homomorphism.ModuleIsomorphismDef,
										At(
											module_homomorphism.HomIn,
											R,
											e.Term("«sourceNextTerm»(U)"),
											e.Term("«sourcePreviousFamilies»(U)"),
											e.Term("«sourceSubtreeCoordinates»(U)"),
											sigma)))
								targetIn := e.Have(
									"the subtree coordinates of its image lie in the target families",
									"«targetSubtreeCoordinates»(U,«successorCoefficient»(σ))∈«targetPreviousFamilies»(U).carrier",
									By(
										image,
										targetIso,
										module_homomorphism.ModuleIsomorphismDef,
										At(
											module_homomorphism.HomIn,
											R,
											e.Term("«targetNextTerm»(U)"),
											e.Term("«targetPreviousFamilies»(U)"),
											e.Term("«targetSubtreeCoordinates»(U)"),
											e.Term("«successorCoefficient»(σ)"))))
								e.Show(
									"the coefficient map respects the carrier and the subtree coordinates",
									By(
										h[1],
										h[2],
										h[3],
										h[4],
										previous[0],
										previous[1],
										previous[2],
										term,
										sourceIn,
										targetIn,
										in,
										image,
										At(GodementCoefficientSubtrees, R, C, X, P, a, F, res, G, resPrime, φ, J, k, U, sigma)))
							}))
						d.Show(
							"the successor term comparison is an isomorphism",
							By(
								sourceIso,
								targetIso,
								prodIso,
								square,
								At(
									module_homomorphism.IsomorphismAcrossIsomorphisms,
									R,
									S,
									T,
									SF,
									TF,
									sRead,
									tRead,
									mapProd,
									mapTerm)))
					}))
			})
	}),
})}

// GodementCochainIsomorphism carries a natural sectionwise isomorphism to the Godement complexes over each object.
var GodementCochainIsomorphism = godementCochainIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "GodementCochainIsomorphism", Key: "prop_7b8ab9008f3bea71",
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
		},
		Conclusion: "cochain_complex(R,«sourceComplexAt»(U)) ∧ " +
			"cochain_complex(R,«targetComplexAt»(U)) ∧ " +
			"cochain_map(R,«sourceComplexAt»(U),«targetComplexAt»(U),«coefficientCochainAt»(U)) ∧ " +
			"module_isomorphism( " +
			"    R,complex_module(«sourceComplexAt»(U),n),complex_module(«targetComplexAt»(U),n),«coefficientCochainAt»( " +
			"        U,n))",
		Abbrev: Abbrev{
			{Name: "sourceTerms", Text: "λW:A. godement_module(R,C,X,P,a,F,res,n,W)"},
			{Name: "targetTerms", Text: "λW:A. godement_module(R,C,X,P,a,G,res',n,W)"},
			{Name: "targetRestrictions", Text: "godement_restriction(R,C,X,P,a,G,res',n)"},
			{Name: "packSourceTerm", Text: "λW:A. " +
				"λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λk:num. " +
				"    COND(k=n,s,godement_module(R,C,X,P,a,F,res,k,W).zero)"},
			{Name: "coefficientOnTerm", Text: "λW:A. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    godement_complex_map(R,C,X,P,a,G,res',W,φ,«packSourceTerm»(W,s),n)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the source module presheaf",
			"the target module presheaf",
			"the natural coefficient morphism",
			"the sectionwise isomorphisms",
			"the object")
		bundle := At(GodementCoefficientResolution, R, C, X, P, a, F, res, G, resPrime, φ, J, n)
		S := b.TermAs[ModuleOps[B, cochainTreeFamily]]("complex_module(«sourceComplexAt»(U),n)")
		T := b.TermAs[ModuleOps[B, targetCochainTreeFamily]]("complex_module(«targetComplexAt»(U),n)")
		SV := b.TermAs[ModuleOps[B, treeClass]]("«sourceTerms»(U)")
		TV := b.TermAs[ModuleOps[B, targetTreeClass]]("«targetTerms»(U)")
		sources := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«sourceTerms»")
		targets := b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]]("«targetTerms»")
		sRes := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)")
		tRes := b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]]("«targetRestrictions»")
		sEval := b.TermAs[Fun[cochainTreeFamily, treeClass]](
			"λγ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). γ(n)")
		tEval := b.TermAs[Fun[targetCochainTreeFamily, targetTreeClass]](
			"λγ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))). γ(n)")
		sections := b.TermAs[Fun[treeClass, targetTreeClass]]("«coefficientOnTerm»(U)")
		funCochain := b.TermAs[Fun[cochainTreeFamily, targetCochainTreeFamily]](
			"«coefficientCochainAt»(U,n)")
		complexes := b.Conjuncts(
			b.Have(
				"the coefficient map acts on Godement cochain complexes over the object",
				"cochain_complex(R,«sourceComplexAt»(U)) ∧ "+
					"cochain_complex(R,«targetComplexAt»(U)) ∧ "+
					"cochain_map(R,«sourceComplexAt»(U),«targetComplexAt»(U),«coefficientCochainAt»(U))",
				By(h[0], h[1], h[2], h[3], h[4], h[6], bundle)),
			"the source cochain complex",
			"the target cochain complex",
			"the cochain map on sections")
		modules := b.Have(
			"the two active class modules are R-modules",
			"module_on(R,«sourceTerms»(U)) ∧ module_on(R,«targetTerms»(U))",
			By(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				h[6],
				bundle,
				site.ModuleSiteSheafDef.At(R, C, J, sources, sRes),
				site.ModuleSitePresheafDef.At(R, C, sources, sRes),
				site.ModuleSiteSheafDef.At(R, C, J, targets, tRes),
				site.ModuleSitePresheafDef.At(R, C, targets, tRes)))
		sIso := b.Have(
			"the source cochains identify with their active classes",
			"module_isomorphism( "+
				"    R,complex_module(«sourceComplexAt»(U),n),«sourceTerms»(U),λγ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). γ(n))",
			By(
				complexes[0],
				modules,
				At(godement_complex.GodementDegreeEvaluation, R, C, X, P, a, F, res, n, U)))
		tIso := b.Have(
			"the target cochains identify with their active classes",
			"module_isomorphism( "+
				"    R,complex_module(«targetComplexAt»(U),n),«targetTerms»(U),λγ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))). γ(n))",
			By(
				complexes[1],
				modules,
				At(godement_complex.GodementDegreeEvaluation, R, C, X, P, a, G, resPrime, n, U)))
		linear := b.Have(
			"the cochain map is linear in degree n",
			"module_homomorphism( "+
				"    R,complex_module(«sourceComplexAt»(U),n),complex_module(«targetComplexAt»(U),n),«coefficientCochainAt»( "+
				"        U,n))",
			By(At(cochain_complex.CochainMapHom.Read(complexes[2]), n)))
		termIso := b.Have(
			"the class map at the active degree is an isomorphism",
			"module_isomorphism(R,«sourceTerms»(U),«targetTerms»(U),«coefficientOnTerm»(U))",
			By(given, At(GodementCoefficientIsomorphism, R, C, X, P, a, F, res, G, resPrime, φ, J, n)))
		square := b.Have(
			"the cochain map transports supported cochains and commutes with the active coordinates",
			Statement{
				Binders: "∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"γ ∈ complex_module(«sourceComplexAt»(U), n).carrier",
				},
				Conclusion: "«coefficientCochainAt»(U, n, γ) ∈ complex_module(«targetComplexAt»(U), n).carrier ∧ " +
					"«coefficientCochainAt»(U, n, γ, n) = «coefficientOnTerm»(U, γ(n))",
			},
			Derive(func(c *Argument) {
				γ := c.FixAs[cochainTreeFamily]("γ")
				c.Show(
					"use linearity for membership and the term formula for evaluation",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						h[6],
						c.Assume(),
						module_homomorphism.HomIn.Read(linear).AsFact().At(γ),
						bundle))
			}))
		b.Show(
			"the coefficient map is a cochain map and an isomorphism between the given terms",
			By(
				complexes[0],
				complexes[1],
				complexes[2],
				sIso,
				tIso,
				termIso,
				square,
				At(
					module_homomorphism.IsomorphismAcrossIsomorphisms,
					R,
					S,
					T,
					SV,
					TV,
					sEval,
					tEval,
					sections,
					funCochain)))
	}),
})}
