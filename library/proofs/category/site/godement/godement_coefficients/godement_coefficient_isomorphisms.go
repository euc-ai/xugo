// What the induced maps preserve. A composite of maps of presheaves induces
// the composite cochain map (GodementCoefficientComposition), and two maps
// that agree on every section induce one (GodementMapCongruence); a map whose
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
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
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

// GodementMapCongruence — two maps of sheaves of modules F → K that agree on
// every section over every object induce the same map of Godement cochains
// over an object: a tree's image under either map has the tree's objects and
// lifts, and on its full paths, where the tree carries sections, the same
// leaves; along the identity refinement the one image is one times the other
// plus zero times it, so the two images have one class.
var GodementMapCongruence = godementMapCongruenceThm{family.Add(registry.ProofEntry{
	Name: "GodementMapCongruence",
	Key:  "prop_97945b7325af52e2",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀K:(A → module_ops(B, E)). " +
			"∀resK:(M → E → E). " +
			"∀φ φ':(A → D → E). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, K, resK)",
			"site_sheaf_map(R, C, F, res, K, resK, φ)",
			"site_sheaf_map(R, C, F, res, K, resK, φ')",
			"∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ F(V).carrier ⇒ φ(V, s) = φ'(V, s)",
			"U ∈ C.objects",
			"γ ∈ godement_complex(R, C, X, P, a, F, res, U).terms(n)",
		},
		Conclusion: "godement_complex_map(R, C, X, P, a, K, resK, U, φ, γ) = " +
			"godement_complex_map(R, C, X, P, a, K, resK, U, φ', γ)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The image of a tree under φ' is, along the identity refinement, one times its image under φ
		// plus zero times it.
		imageTree := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(B). " +
				"∀C:category_ops(A, M). " +
				"∀J:(A → set(set(M))). " +
				"∀X:set(I). " +
				"∀P:(I → A → set(Z)). " +
				"∀a:(I → M → Z → Z). " +
				"∀F:(A → module_ops(B, D)). " +
				"∀res:(M → D → D). " +
				"∀K:(A → module_ops(B, E)). " +
				"∀resK:(M → E → E). " +
				"∀φ φ':(A → D → E). " +
				"∀n:num. " +
				"∀U:A. " +
				"∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
			Hypotheses: []string{
				"«sitePoints»",
				"module_site_presheaf(R, C, K, resK)",
				"site_sheaf_map(R, C, F, res, K, resK, φ)",
				"∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ F(V).carrier ⇒ φ(V, s) = φ'(V, s)",
				"t ∈ godement_trees(C, X, P, F, n, U)",
			},
			Conclusion: "godement_combination(C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    K, " +
				"    resK, " +
				"    n, " +
				"    U, " +
				"    R.one, " +
				"    «image»(φ, t), " +
				"    R.zero, " +
				"    «image»(φ, t), " +
				"    «image»(φ', t))",
			Abbrev: Abbrev{
				// A tree with its sections replaced by their images under ψ.
				{Name: "image", Text: "λψ:(A → D → E). " +
					"λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"λc:prod(num, num → prod(I, Z)). " +
					"    (fst(τ(c)), fst(snd(τ(c))), ψ(fst(τ(c)), snd(snd(τ(c)))))"},
			},
		}, func(
			b *Argument,
			R *Expr[module_record.RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			J *Arrow2[A, Set[M], Bool],
			X *Expr[Set[I]],
			P *Expr[Fun3[I, A, Z, Bool]],
			a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			K *Arrow[A, ModuleOps[B, E]],
			resK *Arrow2[M, E, E],
			φ, φ1 *Arrow2[A, D, E],
			n *Expr[Nat],
			U *Expr[A],
			t *Expr[germTree],
			points, presheaf, sheafMap, agree, tree Fact,
		) {
			sections := site.ModulePresheafSets.Read(presheaf)
			cat := site.PresheafCategory.Read(sections)
			lifts := b.Have(
				"the lift actions are copresheaves",
				"∀i:I. i ∈ X ⇒ site_copresheaf(C, P(i), a(i))",
				Derive(func(c *Argument) {
					c.FixAs[I]("i")
					Pi := c.TermAs[Fun[A, Set[Z]]]("P(i)")
					ai := c.TermAs[Fun2[M, Z, Z]]("a(i)")
					c.Show(
						"each index of the family is a point",
						By(
							c.Assume(),
							points,
							site_points.SitePointDef.At(C, J, Pi, ai),
							site_points.FilteringCopresheaf.At(C, Pi, ai)))
				}))
			o := b.TermAs[Fun[liftPath, A]]("λc:prod(num, num → prod(I, Z)). fst(t(c))")
			z := b.TermAs[Fun[liftPath, Z]]("λc:prod(num, num → prod(I, Z)). fst(snd(t(c)))")
			g := b.TermAs[Fun[liftPath, M]]("λc:prod(num, num → prod(I, Z)). C.identity(fst(t(c)))")
			b.Show(
				"the identity refinement carries the two images",
				Unfold(godement_trees.GodementCombinationDef),
				Derive(func(c *Argument) {
					c.Take(o)
					c.Take(z)
					c.Take(g)
					c.Take(g)
					c.Take(g)
					path := c.FixAs[liftPath]("c")
					ell := c.FixAs[Nat]("L")
					given := c.Assume()
					neighbourhood := c.Have(
						"the tree chooses an object and a lift, and a section on a full path",
						"fst(t(c)) ∈ C.objects ∧ "+
							"fst(snd(t(c))) ∈ P(fst(snd(c, L - 1)), fst(t(c))) ∧ "+
							"(L = n + 1 ⇒ snd(snd(t(c))) ∈ F(fst(t(c))).carrier)",
						By(given, tree, godement_trees.GodementTreeMembership.At(C, X, P, F, n, U, t)))
					local := c.Conjuncts(
						neighbourhood,
						"the neighbourhood is an object",
						"the point lifts there",
						"the full path has a section")
					valid := c.Have(
						"all nonempty strict prefixes choose objects",
						"∀m:num. m < L ∧ m ≠ 0 ⇒ fst(t(godement_chain_prefix(c, m))) ∈ C.objects",
						Derive(func(d *Argument) {
							m := d.FixAs[Nat]("m")
							within := d.Assume()
							bounds := d.Have(
								"the prefix is nonempty and no longer than the tree",
								"0 < m ∧ m ≤ L ∧ m ≤ n + 1",
								ByArith(within, given))
							prefix := d.Have(
								"the prefix is a path of the tree",
								"godement_chain_prefix(c, m) ∈ "+
									"godement_paths(X, P, U, λc:prod(num, num → prod(I, Z)). fst(t(c)), m)",
								By(given, bounds, godement_trees.GodementPrefixIsPath.At(X, P, U, o, ell, path, m)))
							d.Show(
								"tree validity applies at the prefix",
								By(bounds, prefix, tree, godement_trees.GodementTreeMembership.At(C, X, P, F, n, U, t)))
						}))
					unchanged := c.Have(
						"the identity arrows keep the path",
						"godement_chain_push(a, λc:prod(num, num → prod(I, Z)). C.identity(fst(t(c))), c) = c",
						By(given, lifts, valid, godement_trees.GodementIdentityPush.At(C, X, P, a, U, o, ell, path)))
					V := c.TermAs[A]("fst(t(c))")
					idx := c.TermAs[I]("fst(snd(c, L - 1))")
					last := c.Have(
						"the last index belongs to the family of points",
						"fst(snd(c, L - 1)) ∈ X",
						Derive(func(d *Argument) {
							before := d.Have(
								"the last entry is inside the path",
								"L - 1 < L",
								ByArith(given))
							d.Show(
								"apply the lift membership at the last entry",
								By(before, given, godement_trees.GodementPathMembership.At(X, P, U, o, ell, path)))
						}))
					identityOnLift := c.Have(
						"the identity arrow fixes the lift",
						"a(fst(snd(c, L - 1)), C.identity(fst(t(c))), fst(snd(t(c)))) = fst(snd(t(c)))",
						By(
							last,
							local[0],
							local[1],
							lifts.At(idx),
							site_points.CopresheafIdentity.At(
								C,
								c.TermAs[Fun[A, Set[Z]]]("P(fst(snd(c, L - 1)))"),
								c.TermAs[Fun2[M, Z, Z]]("a(fst(snd(c, L - 1)))"),
								V,
								c.TermAs[Z]("fst(snd(t(c)))"))))
					identityOnSection := c.Have(
						"at full length the image under φ' is one times the image under φ plus zero times it",
						Statement{
							Hypotheses: []string{
								"L = n + 1",
							},
							Conclusion: "resK(C.identity(fst(t(c))), φ'(fst(t(c)), snd(snd(t(c))))) = " +
								"K(fst(t(c))).add( " +
								"    K(fst(t(c))).smul(R.one, resK(C.identity(fst(t(c))), φ(fst(t(c)), snd(snd(t(c)))))), " +
								"    K(fst(t(c))).smul(R.zero, resK(C.identity(fst(t(c))), φ(fst(t(c)), snd(snd(t(c)))))))",
						},
						Derive(func(d *Argument) {
							full := d.Assume()
							section := d.Have(
								"the leaf section lies in the carrier",
								"snd(snd(t(c))) ∈ F(fst(t(c))).carrier",
								By(full, local[2]))
							same := d.Have(
								"the two maps agree on the leaf section",
								"φ(fst(t(c)), snd(snd(t(c)))) = φ'(fst(t(c)), snd(snd(t(c))))",
								By(local[0], section, agree))
							linear := site.SheafMapLinear.Read(sheafMap).AsFact().At(V)
							mapped := d.Have(
								"its image is a section of K",
								"φ(fst(t(c)), snd(snd(t(c)))) ∈ K(fst(t(c))).carrier",
								By(local[0], section, linear, module_homomorphism.HomIn))
							mod := d.Have(
								"the sections of K at the leaf form a module",
								"module_on(R, K(fst(t(c))))",
								By(local[0], site.ModulePresheafModule.Read(presheaf).AsFact().At(V)))
							image := d.TermAs[E]("φ(fst(t(c)), snd(snd(t(c))))")
							d.Show(
								"restriction along the identity fixes the image, one times it is it, and zero times it vanishes",
								By(
									same,
									local[0],
									mapped,
									site.PresheafIdentity.Read(sections).AsFact().At(V, image),
									module.SmulOne.Read(mod).AsFact().At(image),
									module.ZeroSmul.Read(mod).AsFact().At(image),
									group.RightIdentityOn.Read(module.AddGroupOn.Read(mod)).AsFact().At(image),
									module_record.ModuleAdditiveGroupFields))
						}))
					c.Do(unchanged.Rw())
					c.Show(
						"all three refinements have the tree's object and lift, and the leaves agree",
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
						By(
							local[0],
							local[1],
							identityOnLift,
							identityOnSection,
							category.IdentityMorphism.Read(cat).AsFact().At(V)))
				}))
		})

		// In each degree the two maps agree on a class of trees.
		imageClass := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(B). " +
				"∀C:category_ops(A, M). " +
				"∀J:(A → set(set(M))). " +
				"∀X:set(I). " +
				"∀P:(I → A → set(Z)). " +
				"∀a:(I → M → Z → Z). " +
				"∀F:(A → module_ops(B, D)). " +
				"∀res:(M → D → D). " +
				"∀K:(A → module_ops(B, E)). " +
				"∀resK:(M → E → E). " +
				"∀φ φ':(A → D → E). " +
				"∀n:num. " +
				"∀U:A. " +
				"∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
			Hypotheses: []string{
				"coverage(C, J)",
				"«sitePoints»",
				"module_site_presheaf(R, C, F, res)",
				"module_site_presheaf(R, C, K, resK)",
				"site_sheaf_map(R, C, F, res, K, resK, φ)",
				"site_sheaf_map(R, C, F, res, K, resK, φ')",
				"∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ F(V).carrier ⇒ φ(V, s) = φ'(V, s)",
				"U ∈ C.objects",
				"σ ∈ godement_module(R, C, X, P, a, F, res, n, U).carrier",
			},
			Conclusion: "«onTerm»(φ, σ) = «onTerm»(φ', σ)",
			Abbrev: Abbrev{
				// The map ψ induces on a class of trees of degree n over U.
				{Name: "onTerm", Text: "λψ:(A → D → E). " +
					"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"    godement_complex_map(R, " +
					"        C, " +
					"        X, " +
					"        P, " +
					"        a, " +
					"        K, " +
					"        resK, " +
					"        U, " +
					"        ψ, " +
					"        λm:num. COND(m = n, σ, godement_module(R, C, X, P, a, F, res, m, U).zero), " +
					"        n)"},
				{Name: "image", Text: "λψ:(A → D → E). " +
					"λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"λc:prod(num, num → prod(I, Z)). " +
					"    (fst(τ(c)), fst(snd(τ(c))), ψ(fst(τ(c)), snd(snd(τ(c)))))"},
				{Name: "classK", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
					"    godement_class(R, C, X, P, a, K, resK, n, U, τ)"},
			},
		}, func(
			b *Argument,
			R *Expr[module_record.RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			J *Arrow2[A, Set[M], Bool],
			X *Expr[Set[I]],
			P *Expr[Fun3[I, A, Z, Bool]],
			a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			K *Arrow[A, ModuleOps[B, E]],
			resK *Arrow2[M, E, E],
			φ, φ1 *Arrow2[A, D, E],
			n *Expr[Nat],
			U *Expr[A],
			σ *Expr[treeClass],
			coverage, points, presheaf, presheafK, sheafMap, sheafMap1, agree, obj, class Fact,
		) {
			classes := b.Conjuncts(
				GroupPremises(
					coverage,
					points,
					presheaf,
					obj,
					At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n, U)),
				"every tree lies in its class",
				"every class has a member",
				"a member of a class is a tree whose class it is")
			t, member := b.UnpackAs[germTree](GroupPremises(class, classes[1].At(σ)), "t")
			rep := b.Conjuncts(
				GroupPremises(class, member, classes[2].At(σ, t)),
				"t is a tree",
				"σ is the class of t")
			viaφ := b.Conjuncts(
				GroupPremises(
					coverage,
					points,
					presheaf,
					presheafK,
					sheafMap,
					obj,
					At(GodementCoefficientTermAt, R, C, X, P, a, F, res, K, resK, φ, J, n, U)),
				"φ is linear on the classes of degree n",
				"and sends a class to the class of the image of any of its trees")
			viaφ1 := b.Conjuncts(
				GroupPremises(
					coverage,
					points,
					presheaf,
					presheafK,
					sheafMap1,
					obj,
					At(GodementCoefficientTermAt, R, C, X, P, a, F, res, K, resK, φ1, J, n, U)),
				"φ' is linear on the classes of degree n",
				"and sends a class to the class of the image of any of its trees")
			imageφ := b.Have(
				"φ sends σ to the class of the image of t",
				"«onTerm»(φ, σ) = «classK»(«image»(φ, t))",
				By(class, member, viaφ[1].At(σ, t)))
			imageφ1 := b.Have(
				"and so does φ', with its own image",
				"«onTerm»(φ', σ) = «classK»(«image»(φ', t))",
				By(class, member, viaφ1[1].At(σ, t)))
			levels := b.Conjuncts(
				GroupPremises(
					coverage, points, presheafK, At(godement_terms.GodementLevels, R, C, J, X, P, a, K, resK, n)),
				"the term of degree n is a sheaf",
				"restriction pulls trees back",
				"a combination of trees is the combination of their classes")
			ring := site.ModulePresheafRing.Read(presheafK)
			imageφT := b.TermAs[Fun[liftPath, Prod[A, Prod[Z, E]]]]("«image»(φ, t)")
			imageφ1T := b.TermAs[Fun[liftPath, Prod[A, Prod[Z, E]]]]("«image»(φ', t)")
			combination := b.Have(
				"the image under φ' is one times the image under φ plus zero times it",
				"«classK»(«image»(φ', t)) = "+
					"godement_module(R, C, X, P, a, K, resK, n, U).add( "+
					"    godement_module(R, C, X, P, a, K, resK, n, U).smul(R.one, «classK»(«image»(φ, t))), "+
					"    godement_module(R, C, X, P, a, K, resK, n, U).smul(R.zero, «classK»(«image»(φ, t))))",
				By(
					levels[2].At(U, b.TermAs[B]("R.one"), b.TermAs[B]("R.zero"), imageφT, imageφT, imageφ1T),
					obj,
					comm_ring.OneIn.Read(ring),
					comm_ring.ZeroIn.Read(ring),
					rep[0],
					At(GodementCoefficientTree, R, C, X, P, F, res, K, resK, φ, n, U, t),
					At(GodementCoefficientTree, R, C, X, P, F, res, K, resK, φ1, n, U, t),
					sheafMap,
					sheafMap1,
					At(imageTree, R, C, J, X, P, a, F, res, K, resK, φ, φ1, n, U, t),
					points,
					presheafK,
					agree))
			mod := b.Have(
				"the term of K over U is a module",
				"module_on(R, godement_module(R, C, X, P, a, K, resK, n, U))",
				By(obj, site.ModulePresheafModule.Read(site.ModuleSheafPresheaf.Read(levels[0])).AsFact().At(U)))
			inTerm := b.Have(
				"φ sends σ to a class of degree n",
				"«onTerm»(φ, σ) ∈ godement_module(R, C, X, P, a, K, resK, n, U).carrier",
				By(class, module_homomorphism.HomIn.Read(viaφ[0]).AsFact().At(σ)))
			image := b.TermAs[Set[Fun[liftPath, Prod[A, Prod[Z, E]]]]]("«onTerm»(φ, σ)")
			term := b.TermAs[ModuleOps[B, Set[Fun[liftPath, Prod[A, Prod[Z, E]]]]]](
				"godement_module(R, C, X, P, a, K, resK, n, U)")
			combined := b.Have(
				"so φ' sends σ to one times its image under φ plus zero times it",
				"«onTerm»(φ', σ) = "+
					"godement_module(R, C, X, P, a, K, resK, n, U).add( "+
					"    godement_module(R, C, X, P, a, K, resK, n, U).smul(R.one, «onTerm»(φ, σ)), "+
					"    godement_module(R, C, X, P, a, K, resK, n, U).smul(R.zero, «onTerm»(φ, σ)))",
				By(imageφ, imageφ1, combination))
			once := b.Have(
				"one times the image is the image",
				"godement_module(R, C, X, P, a, K, resK, n, U).smul(R.one, «onTerm»(φ, σ)) = «onTerm»(φ, σ)",
				By(inTerm, module.SmulOne.Read(mod).AsFact().At(image)))
			never := b.Have(
				"zero times it is zero",
				"godement_module(R, C, X, P, a, K, resK, n, U).smul(R.zero, «onTerm»(φ, σ)) = "+
					"godement_module(R, C, X, P, a, K, resK, n, U).zero",
				By(inTerm, module.ZeroSmul.Read(mod).AsFact().At(image)))
			plusZero := b.Have(
				"and adding zero changes nothing",
				"godement_module(R, C, X, P, a, K, resK, n, U).add(«onTerm»(φ, σ), "+
					"    godement_module(R, C, X, P, a, K, resK, n, U).zero) = "+
					"«onTerm»(φ, σ)",
				By(
					inTerm,
					module_record.ModuleAdditiveGroupFields.At(term),
					group.RightIdentityOn.Read(module.AddGroupOn.Read(mod)).AsFact().At(image)))
			b.Show(
				"so the two maps agree on σ",
				By(Normalized, combined, once, never, plusZero))
		})

		return ctx.Theorem(headline, func(
			b *Argument,
			R *Expr[module_record.RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			J *Arrow2[A, Set[M], Bool],
			X *Expr[Set[I]],
			P *Expr[Fun3[I, A, Z, Bool]],
			a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			K *Arrow[A, ModuleOps[B, E]],
			resK *Arrow2[M, E, E],
			φ, φ1 *Arrow2[A, D, E],
			U *Expr[A],
			n *Expr[Nat],
			γ *Expr[cochainTreeFamily],
			coverage, points, presheaf, presheafK, sheafMap, sheafMap1, agree, obj, cochain Fact,
		) {
			support := b.Conjuncts(
				b.Have(
					"γ carries a class in degree n and is zero in every other degree",
					"γ(n) ∈ godement_module(R, C, X, P, a, F, res, n, U).carrier ∧ "+
						"(∀m:num. m ≠ n ⇒ γ(m) = godement_module(R, C, X, P, a, F, res, m, U).zero)",
					By(cochain, At(godement_complex.GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, γ))),
				"γ carries a class in degree n",
				"and is zero in every other degree")
			levels := b.Have(
				"every term of F over U is a module",
				"∀m:num. module_on(R, godement_module(R, C, X, P, a, F, res, m, U))",
				Derive(func(c *Argument) {
					m := c.FixAs[Nat]("m")
					sheaves := c.Conjuncts(
						GroupPremises(
							coverage, points, presheaf, At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res, m)),
						"the term of degree m is a sheaf",
						"restriction pulls trees back",
						"a combination of trees is the combination of their classes")
					c.Show(
						"a sheaf of modules has modules of sections",
						By(obj, site.ModulePresheafModule.Read(site.ModuleSheafPresheaf.Read(sheaves[0])).AsFact().At(U)))
				}))
			b.Show(
				"degree by degree, the two maps agree on the class of γ there",
				Funext(),
				Derive(func(c *Argument) {
					m := c.FixAs[Nat]("m")
					component := c.Have(
						"the class of γ in degree m is a class",
						"γ(m) ∈ godement_module(R, C, X, P, a, F, res, m, U).carrier",
						Derive(func(d *Argument) {
							d.Cases(d.Term("m = n"))
							d.When(
								"in degree n it is the class γ carries",
								func(e *Argument, same Fact) {
									e.Show(
										"γ(n) is a class",
										By(Normalized, same, support[0]))
								})
							d.Otherwise(
								"elsewhere it is zero",
								func(e *Argument, other Fact) {
									mod := e.Have(
										"the term of degree m is a module",
										"module_on(R, godement_module(R, C, X, P, a, F, res, m, U))",
										By(levels.At(m)))
									zeroAt := e.Have(
										"γ is zero in degree m",
										"γ(m) = godement_module(R, C, X, P, a, F, res, m, U).zero",
										By(other, support[1].At(m)))
									term := e.TermAs[ModuleOps[B, treeClass]]("godement_module(R, C, X, P, a, F, res, m, U)")
									e.Show(
										"zero is a class",
										By(
											zeroAt,
											group.OneIn.Read(module.AddGroupOn.Read(mod)),
											module_record.ModuleAdditiveGroupFields.At(term)))
								})
						}))
					term := c.TermAs[treeClass]("γ(m)")
					c.Show(
						"each map reads γ in degree m through its class",
						By(
							At(GodementCoefficientRead, R, C, X, P, a, F, res, K, resK, φ, U, γ, m),
							At(GodementCoefficientRead, R, C, X, P, a, F, res, K, resK, φ1, U, γ, m),
							component,
							coverage,
							points,
							presheaf,
							presheafK,
							sheafMap,
							sheafMap1,
							agree,
							obj,
							At(imageClass, R, C, J, X, P, a, F, res, K, resK, φ, φ1, m, U, term)))
				}))
		})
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
		cat := site.CoverageCategory.Read(h[0])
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
									site.ModuleSheafPresheaf.At(R, C, J, Sprev, Sres),
									site.ModuleSheafPresheaf.At(R, C, J, Tprev, Tres))),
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
				site.ModuleSheafPresheaf.At(R, C, J, sources, sRes),
				site.ModulePresheafModule.At(R, C, sources, sRes, U),
				site.ModuleSheafPresheaf.At(R, C, J, targets, tRes),
				site.ModulePresheafModule.At(R, C, targets, tRes, U)))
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
