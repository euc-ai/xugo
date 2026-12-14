// The cofaces of the Godement resolution on classes. The coface at j of a
// tree inserts a level at j whose neighbourhood is the object above with the
// lift itself (godement_coface); on classes it is a map of presheaves of
// modules that reads a class from any representative (GodementCofaces). It
// is built degree by degree through the families of germs: at 0 it is the
// unit of the functor of families of germs (GodementFirstCofaceMap), at 1 of
// degree 0 the second coface (GodementSecondCofaceMap), and at j + 1 of a
// positive degree the coface j one degree down applied on every subtree
// (godementPositiveCofaceMap, GodementShiftCofaceGerms); GodementCofaceViaGerms
// turns each family-of-germs description into a map of classes.

package godement_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementCofaces — for every degree n and every j ≤ n + 1, the coface j on classes of degree n
// is a map of presheaves of modules, and on the class of a tree it is the class of the coface
// tree: by induction on n, from the first coface, the second in degree 0 and the shift.
var GodementCofaces = godementCofacesThm{family.Add(registry.ProofEntry{
	Name: "GodementCofaces",
	Key:  "prop_5e9bb6af82deb1f6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n j:num.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"j≤n+1",
		},
		Conclusion: "«cofaceLaw»(n,j)",
		Abbrev: Abbrev{
			{Name: "cofaceLaw", Text: "λn:num. λj:num. " +
				"    site_sheaf_map( " +
				"        R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«classCoface»( " +
				"            n,j)) ∧ " +
				"    «cofaceOnTrees»(n,j)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the coefficient presheaf")
		first := At(GodementFirstCofaceMap, R, C, J, X, P, a, F, res)
		one := GodementSecondCofaceMap.At(R, C, J, X, P, a, F, res)
		shift := At(godementPositiveCofaceMap, R, C, J, X, P, a, F, res)
		n := b.FixAs[Nat]("n")
		b.Induct(n)
		b.Base(
			"in degree zero the two cofaces come from the unit and its induced map",
			func(c *Argument) {
				c.FixAs[Nat]("j")
				bound := c.Assume()
				c.Cases(c.Term("j=0"))
				c.When(
					"the first coface is the unit at degree zero",
					func(d *Argument, initial Fact) {
						laws := d.Conjuncts(
							d.Simplified(GroupPremises(h[0], h[1], h[2], first.At(d.TermAs[Nat]("0")))),
							"the degree-zero first coface map",
							"its representative law",
							"its germ comparison")
						d.Show(
							"use the first coface laws",
							Simp(Fwd(initial)),
							By(laws[0], laws[1]))
					})
				c.Otherwise(
					"the second coface is the only other admissible one",
					func(d *Argument, nonzero Fact) {
						index := d.Have(
							"the other admissible coface has index one",
							"j=1",
							ByArith(bound, nonzero))
						d.Show(
							"use the second coface laws",
							Simp(Fwd(index)),
							By(h[0], h[1], h[2], one))
					})
			})
		b.Step(
			"a positive index moves the preceding coface to each stalk",
			func(c *Argument, ih Fact) {
				n := c.TermAs[Nat]("n")
				next := c.TermAs[Nat]("n+1")
				step := c.Have(
					"all coface indices in the successor degree give natural linear maps on representatives",
					"∀j:num. j≤n+1+1 ⇒ «cofaceLaw»(n+1,j)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						in := d.Assume()
						d.Cases(d.Term("j=0"))
						d.When(
							"the first coface is the unit at this degree",
							func(e *Argument, initial Fact) {
								laws := e.Conjuncts(
									e.Simplified(GroupPremises(h[0], h[1], h[2], first.At(next))),
									"the successor first coface map",
									"its representative law",
									"its germ comparison")
								e.Show(
									"apply the first coface law at the successor degree",
									Simp(Fwd(initial)),
									By(laws[0], laws[1]))
							})
						d.Otherwise(
							"a positive coface comes from the preceding degree",
							func(e *Argument, nonzero Fact) {
								pred := e.TermAs[Nat]("j-1")
								below := e.Have(
									"the preceding index lies in range",
									"j-1≤n+1",
									ByArith(in, nonzero))
								index := e.Have(
									"the successor of the preceding index is the requested one",
									"j-1+1=j",
									ByArith(nonzero))
								lower := e.Simplified(GroupPremises(below, ih.At(pred)))
								laws := e.Simplified(GroupPremises(h[0], h[1], h[2], below, lower, shift.At(n, pred)), Fwd(index))
								e.Show(
									"induce the preceding map on families of germs",
									By(laws))
							})
					}))
				c.Show(
					"rewrite the successor degree as the natural-number successor",
					Simp(Fwd(nat_arith.Add1)),
					By(step))
			})
	}),
})}

// GodementCofaceViaGerms — a coface on classes is a map of presheaves of modules as soon as its
// subtree germs on representatives are a map h of presheaves: the class map then reads h through
// the successor identification.
var GodementCofaceViaGerms = godementCofaceViaGermsThm{family.Add(registry.ProofEntry{
	Name: "GodementCofaceViaGerms",
	Key:  "prop_28db4325dd72b2ee",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n j:num. " +
			"∀h:(A→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))→prod(I,Z)→set( " +
			"            prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"j≤n+1",
			"site_sheaf_map( " +
				"    R,C,«godementTerm»(n),«godementRestriction»(n),«subtreeGermModule»,«subtreeRestriction»,h)",
			"∀U:A. ∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    U∈C.objects ∧ τ∈«godementTrees»(n,U) ⇒ " +
				"    «subtreeGerms»(U,godement_coface(U,j,τ))=h(U,«godementClass»(n,U,τ))",
		},
		Conclusion: "site_sheaf_map( " +
			"    R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«classCoface»( " +
			"        n,j)) ∧ " +
			"(∀U:A. ∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    U∈C.objects ∧ τ∈«godementTrees»(n,U) ⇒ " +
			"    «classCoface»(n,j,U,«godementClass»(n,U,τ))=«godementClass»(n+1,U,godement_coface(U,j,τ))) ∧ " +
			"(∀U:A. ∀γ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    U∈C.objects ∧ γ∈«godementTerm»(n,U).carrier ⇒ " +
			"    «readSubtrees»(U,«classCoface»(n,j,U,γ))=h(U,γ))",
		Abbrev: Abbrev{
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P, V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flatten»(t))"},
			{Name: "subtreeGermModule", Text: "godement_sheaf( " +
				"    C,X,P,a,«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "readSubtrees", Text: "λV:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P, V),⋃{«classLeafGerm»(«flatten»(t),q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈γ},«lowerStalk»( " +
				"            q).zero)"},
			{Name: "subtreeRestriction", Text: "godement_sheaf_restriction( " +
				"    C,X,P,a,«godementTerm»(n),«godementRestriction»(n))"},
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
		n, j *Expr[Nat],
		h *Arrow2[A, treeClass, subtreeFamily],
		coverage, points, presheaf, position, germsNatural, formula Fact,
	) {
		cat := site.CoverageCategory.Read(coverage)
		next := b.TermAs[Nat]("n+1")
		S, T :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)"),
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n+1)")
		s, t :=
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n+1)")
		L, r :=
			b.TermAs[Fun[A, ModuleOps[B, subtreeFamily]]]("«subtreeGermModule»"),
			b.TermAs[Fun2[M, subtreeFamily, subtreeFamily]]("«subtreeRestriction»")
		f := b.TermAs[Fun2[A, treeClass, treeClass]]("«classCoface»(n,j)")
		read := b.TermAs[Fun2[A, treeClass, subtreeFamily]]("«readSubtrees»")
		levels := At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res)
		siteModules := b.Have(
			"both degrees are module presheaves",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n)) ∧ "+
				"module_site_presheaf(R,C,«godementTerm»(n+1),«godementRestriction»(n+1))",
			By(
				coverage,
				points,
				presheaf,
				levels.At(n),
				levels.At(next),
				site.ModuleSheafPresheaf.At(R, C, J, S, s),
				site.ModuleSheafPresheaf.At(R, C, J, T, t)))
		compare := b.Have(
			"the successor comparison is a natural isomorphism and reads represented classes",
			"(∀U:A. "+
				"    U∈C.objects ⇒ "+
				"    module_isomorphism(R,«godementTerm»(n+1,U),«subtreeGermModule»(U),«readSubtrees»(U))) ∧ "+
				"site_sheaf_map( "+
				"    R,C,«godementTerm»(n+1),«godementRestriction»(n+1),«subtreeGermModule»,«subtreeRestriction»,«readSubtrees») ∧ "+
				"(∀U:A. ∀w:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    U∈C.objects ∧ w∈«godementTrees»(n+1,U) ⇒ "+
				"    «godementClass»(n+1,U,w)∈«godementTerm»(n+1,U).carrier ∧ "+
				"    «readSubtrees»(U,«godementClass»(n+1,U,w))=«subtreeGerms»(U,w))",
			By(
				coverage,
				points,
				presheaf,
				At(godement_terms.GodementSuccessorSheafIdentification, R, C, J, X, P, a, F, res, n)))
		comparison := b.Conjuncts(
			compare,
			"the objectwise isomorphism",
			"the comparison of presheaves",
			"the representative readings")
		unitLinear := site.SheafMapLinear.Read(germsNatural).AsFact()
		represented := At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n)
		cofaces := At(godement_trees.GodementCofaceTrees, C, X, P, F)
		objectData := func(c *Argument, U *Expr[A], obj Fact) []Fact {
			inhabited := c.Have(
				"every source class has a representative in it",
				Statement{
					Binders: "∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
					Hypotheses: []string{
						"γ ∈ «godementTerm»(n, U).carrier",
					},
					Conclusion: "∃τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). τ ∈ γ",
				},
				By(coverage, points, presheaf, obj, represented.At(U)))
			members := c.Have(
				"every source representative is a valid generator",
				Statement{
					Binders: "∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
						"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
					Hypotheses: []string{
						"γ ∈ «godementTerm»(n, U).carrier",
						"τ ∈ γ",
					},
					Conclusion: "τ ∈ «godementTrees»(n, U) ∧ γ = «godementClass»(n, U, τ)",
				},
				By(coverage, points, presheaf, obj, represented.At(U)))
			cofaceClass := c.TermAs[Fun[germTree, treeClass]](
				"λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). «godementClass»(n+1,U,godement_coface(U,j,t))")
			representative := c.Have(
				"coface representatives give the specified germ family of the input class",
				Statement{
					Binders: "∀δ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
						"∀w:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
					Hypotheses: []string{
						"δ ∈ «godementTerm»(n, U).carrier",
						"w ∈ δ",
					},
					Conclusion: "«godementClass»(n + 1, U, godement_coface(U, j, w)) ∈ " +
						"«godementTerm»(n + 1, U).carrier ∧ " +
						"«readSubtrees»(U, «godementClass»(n + 1, U, godement_coface(U, j, w))) = h(U, δ)",
				},
				Derive(func(d *Argument) {
					gamma, tau := d.FixAs[treeClass]("δ"), d.FixAs[germTree]("w")
					rep := d.Have(
						"the chosen tree is a valid generator",
						"w∈«godementTrees»(n,U) ∧ δ=«godementClass»(n,U,w)",
						By(d.Assume(), members.At(gamma, tau)))
					legal := d.Have(
						"the selected coface is a valid tree in the next degree",
						"godement_coface(U,j,w)∈«godementTrees»(n+1,U)",
						By(obj, position, rep, cofaces.At(U, n, j, tau)))
					image := d.TermAs[germTree]("godement_coface(U,j,w)")
					d.Show(
						"the selected coface is read at the specified germ family of its source class",
						By(obj, rep, legal, comparison[2].At(U, image), formula.At(U, tau)))
				}))
			component := c.Have(
				"the union of coface classes is linear and reads each representative",
				"module_homomorphism(R,«godementTerm»(n,U),«godementTerm»(n+1,U),«classCoface»(n,j,U)) ∧ "+
					"(∀δ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
					"∀w:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
					"    δ∈«godementTerm»(n,U).carrier ∧ w∈δ ⇒ "+
					"    «classCoface»(n,j,U,δ)=«godementClass»(n+1,U,godement_coface(U,j,w)) ∧ "+
					"    «readSubtrees»(U,«classCoface»(n,j,U,δ))=h(U,δ))",
				By(
					obj,
					comparison[0].At(U),
					unitLinear.At(U),
					inhabited,
					representative,
					At(module_homomorphism.RepresentativeMapDescends, R,
						c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n,U)"),
						c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n+1,U)"),
						c.TermAs[ModuleOps[B, subtreeFamily]]("«subtreeGermModule»(U)"),
						cofaceClass,
						c.TermAs[Fun[treeClass, subtreeFamily]]("«readSubtrees»(U)"),
						c.TermAs[Fun[treeClass, subtreeFamily]]("h(U)"))))
			return append(c.Conjuncts(
				component,
				"the coface component is linear",
				"the coface reads the germ family on representatives"), inhabited)
		}
		linear := b.Have(
			"the coface components are linear and the comparisons are injective on carrier classes",
			Statement{
				Binders: "∀U:A.",
				Hypotheses: []string{
					"U ∈ C.objects",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «godementTerm»(n, U), " +
					"    «godementTerm»(n + 1, U), " +
					"    «classCoface»(n, j, U)) ∧ " +
					"injective_on(«godementTerm»(n + 1, U).carrier, «readSubtrees»(U))",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				in := c.Assume()
				component := objectData(c, U, in)[0]
				c.Show(
					"use the linear component and the injectivity of the comparison",
					By(
						in,
						component,
						comparison[0].At(U),
						module_homomorphism.ModuleIsomorphismDef.At(
							R,
							c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n+1,U)"),
							c.TermAs[ModuleOps[B, subtreeFamily]]("«subtreeGermModule»(U)"),
							c.TermAs[Fun[treeClass, subtreeFamily]]("«readSubtrees»(U)"))))
			}))
		readCoface := b.Have(
			"the comparison of the selected coface gives the specified germ family",
			Statement{
				Binders: "∀U:A. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"γ ∈ «godementTerm»(n, U).carrier",
				},
				Conclusion: "«readSubtrees»(U, «classCoface»(n, j, U, γ)) = h(U, γ)",
			},
			Derive(func(c *Argument) {
				U, gamma := c.FixAs[A]("U"), c.FixAs[treeClass]("γ")
				in := c.Assume()
				obj := c.Have(
					"the family is evaluated over a site object",
					"U∈C.objects",
					By(in))
				data := objectData(c, U, obj)
				u, rep := c.ObtainAs[germTree](
					"choose a representative of the carrier class",
					"∃u:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). u∈γ",
					By(in, data[2].At(gamma)))
				c.Show(
					"read the selected coface on the chosen representative",
					By(in, rep, data[1].At(gamma, u)))
			}))
		natural := b.Have(
			"the selected coface is a map of module presheaves",
			"site_sheaf_map( "+
				"    R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«classCoface»( "+
				"        n,j))",
			By(
				cat,
				siteModules,
				comparison[1],
				germsNatural,
				linear,
				readCoface,
				At(site.SiteSheafMapThroughInjection, R, C, S, s, T, t, L, r, f, read, h)))
		b.Show(
			"the selected coface map and its effect on tree classes",
			SplitConjAll(
				Case(
					"the selected coface is a map of presheaves",
					By(natural)),
				Case(
					"its value is the class of the selected coface tree",
					Derive(func(c *Argument) {
						U, tau := c.FixAs[A]("U"), c.FixAs[germTree]("τ")
						in := c.Assume()
						own := c.Have(
							"a valid tree belongs to its own class",
							"∀w:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). w∈«godementTrees»(n,U) ⇒ w∈«godementClass»(n,U,w)",
							By(coverage, points, presheaf, in, represented.At(U)))
						class := c.TermAs[treeClass]("«godementClass»(n,U,τ)")
						carrier := c.Have(
							"the valid tree defines a carrier element",
							"«godementClass»(n,U,τ)∈«godementTerm»(n,U).carrier",
							By(in, At(godement_trees.GodementClassCarrier, R, C, X, P, a, F, res, n, U, class)))
						rep := c.Have(
							"the selected tree is in the class it generates",
							"τ∈«godementClass»(n,U,τ)",
							By(in, own.At(tau)))
						obj := c.Have(
							"the representative lies over a site object",
							"U∈C.objects",
							By(in))
						reads := objectData(c, U, obj)[1]
						c.Show(
							"apply the representative description",
							By(carrier, rep, reads.At(class, tau)))
					})),
				Case(
					"the successor comparison reads the specified germ family",
					By(readCoface)),
			))
	}),
})}

// godementFirstCofaceRepresentative — the first coface of a tree of degree n is a tree of degree
// n + 1 whose flattened root at a chain of one lift is U, the lift and the class of the tree.
var godementFirstCofaceRepresentative = godementFirstCofaceRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "godementFirstCofaceRepresentative", Key: "prop_9c45cf416a2b817e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"U∈C.objects", "τ∈godement_trees(C,X,P,F,n,U)"},
		Conclusion: "godement_coface(U,0,τ)∈godement_trees(C,X,P,F,n+1,U) ∧ " +
			"(∀q:prod(I,Z). " +
			"    «flatten»(godement_coface(U,0,τ),«singlePath»(q))=(U,snd(q),«godementClass»(n, U,τ)))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		τ *Expr[germTree],
		object, tree Fact,
	) {
		root := b.Have(
			"the first coface at the root chooses U and the lift itself",
			"∀q:prod(I,Z). godement_coface(U,0,τ, «singlePath»(q))=(U,snd(q),junk)",
			By(At(godement_trees.GodementFirstCofaceRoot, U, τ)))
		tail := b.Have(
			"the first coface's subtree is the original tree on each checked path",
			Statement{
				Binders: "∀q:prod(I, Z). ∀c:prod(num, num → prod(I, Z)).",
				Hypotheses: []string{
					"«nonemptyChain»(c)",
				},
				Conclusion: "«subtree»(godement_coface(U, 0, τ), q, c) = τ(c)",
			},
			Derive(func(c *Argument) {
				q := c.FixAs[pointLift]("q")
				path := c.FixAs[liftPath]("c")
				c.Show(
					"delete the prepended first entry",
					By(c.Assume(), At(godement_trees.GodementFirstCofaceTail, U, τ, q, path)))
			}))
		first := b.TermAs[germTree]("godement_coface(U,0,τ)")
		valid := b.Have(
			"the first coface tree is valid in the successor degree",
			"godement_coface(U,0,τ)∈godement_trees(C,X,P,F,n+1,U)",
			Derive(func(c *Argument) {
				pointwise := c.Have(
					"each lift uses U with the original subtree class",
					Statement{
						Binders: "∀q:prod(I, Z).",
						Hypotheses: []string{
							"q ∈ godement_lifts(X, P, U)",
						},
						Conclusion: "fst(godement_coface(U,0,τ, «singlePath»(q))) ∈ C.objects ∧ " +
							"fst(snd(godement_coface(U,0,τ, «singlePath»(q)))) ∈ " +
							"P(fst(q), fst(godement_coface(U,0,τ, «singlePath»(q)))) ∧ " +
							"«subtree»(godement_coface(U,0,τ), q) ∈ " +
							"godement_trees(C, X, P, F, n, fst(godement_coface(U,0,τ, «singlePath»(q))))",
					},
					Derive(func(d *Argument) {
						q := d.FixAs[pointLift]("q")
						ql := d.Assume()
						qLift := d.Have(
							"the second coordinate of q is its lift to U",
							"snd(q)∈P(fst(q),U)",
							BySets(d.Unfolded(ql, godement_trees.GodementLiftsDef)))
						subValid := d.Have(
							"the first coface's subtree is valid over U",
							"«subtree»(godement_coface(U,0,τ),q)∈godement_trees(C,X,P,F,n,U)",
							By(
								tree,
								tail.At(q),
								At(
									godement_trees.GodementPaddedTreeCongruence,
									C,
									X,
									P,
									F,
									n,
									U,
									d.TermAs[germTree]("«subtree»(godement_coface(U,0,τ),q)"),
									τ)))
						rootHere := d.Have(
							"the coface chooses U and q at this lift",
							"godement_coface(U,0,τ, «singlePath»(q))=(U,snd(q),junk)",
							By(root.At(q)))
						d.Show(
							"the root and the subtree satisfy the three conditions",
							Simp(Fwd(rootHere), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(object, qLift, subValid))
					}))
				c.Show(
					"use the successor tree criterion",
					By(pointwise, At(godement_trees.GodementSuccessorTrees, C, X, P, F, n, U, first)))
			}))
		b.Show(
			"the first coface represents the family of germs of the given class",
			SplitConjAll(
				Case(
					"the first coface is a valid tree",
					By(valid)),
				Case(
					"the flattened representative is given by the original class and the lift",
					Derive(func(c *Argument) {
						q := c.FixAs[pointLift]("q")
						sameClass := c.Have(
							"the subtree represents the same class as the original tree",
							"«godementClass»(n, U,«subtree»(godement_coface(U,0,τ),q))=«godementClass»(n, U,τ)",
							By(
								tail.At(q),
								At(
									godement_trees.GodementPaddedClassCongruence,
									R,
									C,
									X,
									P,
									a,
									F,
									res,
									n,
									U,
									c.TermAs[germTree]("«subtree»(godement_coface(U,0,τ),q)"),
									τ)))
						one := c.Have(
							"the single path has its indicated first lift",
							"snd(«singlePath»(q),0)=q",
							Simp(Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
							Basic())
						rootHere := c.Have(
							"the coface chooses U and q at this lift",
							"godement_coface(U,0,τ, «singlePath»(q))=(U,snd(q),junk)",
							By(root.At(q)))
						c.Show(
							"read the chosen object, lift and section class",
							Simp(Fwd(rootHere), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(one), Fwd(sameClass)),
							Basic())
					}))))
	}),
})}

// GodementFirstCofaceGerms — the subtree germs of the first coface of a tree are, at each lift
// over U, the germ of the class of the tree.
var GodementFirstCofaceGerms = godementFirstCofaceGermsThm{family.Add(registry.ProofEntry{
	Name: "GodementFirstCofaceGerms", Key: "prop_ce45bd7ac665a36b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"U∈C.objects", "τ∈godement_trees(C,X,P,F,n,U)"},
		Conclusion: "«subtreeGerms»(U,godement_coface(U,0,τ))=λq:prod(I,Z). COND(q∈godement_lifts(X,P, U),«lowerGerm»(q),«lowerStalk»(q).zero)",
		Abbrev: Abbrev{
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P, V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flatten»(t))"},
			{Name: "lowerGerm", Text: "λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),U,snd(q),«godementClass»(n, U,τ))"},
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
		n *Expr[Nat],
		U *Expr[A],
		τ *Expr[germTree],
		given Fact,
	) {
		root := b.Have(
			"the flat tree has the original class at every lift over U",
			"∀q:prod(I,Z). "+
				"    «flatten»(godement_coface(U,0,τ),«singlePath»(q))=(U,snd(q),«godementClass»(n, U,τ))",
			By(given, At(godementFirstCofaceRepresentative, R, C, X, P, a, F, res, n, U, τ)))
		b.Show(
			"the first coface records precisely the germs of the original class",
			Funext(),
			Derive(func(c *Argument) {
				q := c.FixAs[pointLift]("q")
				rootAt := c.Have(
					"at q, the flattened coface is the representative of the original class",
					"«flatten»(godement_coface(U,0,τ),«singlePath»(q))=(U,snd(q),«godementClass»(n, U,τ))",
					By(root.At(q)))
				c.Show(
					"replace the representative of the subtree germ",
					Simp(Fwd(rootAt), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					Basic())
			}))
	}),
})}

// GodementFirstCofaceMap — the first coface on classes of degree n is a map of presheaves of
// modules, acts on representatives, and reads in subtree germs as the unit of degree n.
var GodementFirstCofaceMap = godementFirstCofaceMapThm{family.Add(registry.ProofEntry{
	Name: "GodementFirstCofaceMap",
	Key:  "prop_f18d4e2f739f905d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
		},
		Conclusion: "site_sheaf_map( " +
			"    R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«classCoface»( " +
			"        n,0)) ∧ " +
			"(∀U:A. ∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    U∈C.objects ∧ τ∈«godementTrees»(n,U) ⇒ " +
			"    «classCoface»(n,0,U,«godementClass»(n,U,τ))=«godementClass»(n+1,U,godement_coface(U,0,τ))) ∧ " +
			"(∀U:A. ∀γ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    U∈C.objects ∧ γ∈«godementTerm»(n,U).carrier ⇒ " +
			"    «readSubtrees»(U,«classCoface»(n,0,U,γ))=«unitAtLevel»(U,γ))",
		Abbrev: Abbrev{
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P, V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flatten»(t))"},
			{Name: "subtreeGermModule", Text: "godement_sheaf( " +
				"    C,X,P,a,«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "readSubtrees", Text: "λV:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P, V),⋃{«classLeafGerm»(«flatten»(t),q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈γ},«lowerStalk»( " +
				"            q).zero)"},
			{Name: "subtreeRestriction", Text: "godement_sheaf_restriction( " +
				"    C,X,P,a,«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "unitAtLevel", Text: "λV:A. " +
				"λγ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P, V),site_germ(C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n,W).carrier,«godementRestriction»(n),V,snd(q),γ),«lowerStalk»( " +
				"            q).zero)"},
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
		n *Expr[Nat],
		coverage, points, sourcePresheaf Fact,
	) {
		S := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)")
		s := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)")
		degree := b.Have(
			"the current degree is a sheaf of modules",
			"module_site_sheaf(R,C,J,«godementTerm»(n),«godementRestriction»(n))",
			By(
				coverage,
				points,
				sourcePresheaf,
				At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res, n)))
		presheaf := site.ModuleSheafPresheaf.Read(degree)
		unitMap := b.Have(
			"the unit at the current degree is a natural linear map",
			"site_sheaf_map( "+
				"    R,C,«godementTerm»(n),«godementRestriction»(n),«subtreeGermModule»,«subtreeRestriction»,«unitAtLevel»)",
			By(
				coverage,
				points,
				presheaf,
				At(godement_germ_families.GodementSectionGermsNatural, R, C, J, X, P, a, S, s)))
		germs := b.Have(
			"the first coface reads the germs of the input section",
			Statement{
				Binders: "∀U:A. ∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"τ ∈ «godementTrees»(n, U)",
				},
				Conclusion: "«subtreeGerms»(U, godement_coface(U, 0, τ)) = " +
					"«unitAtLevel»(U, «godementClass»(n, U, τ))",
			},
			By(At(GodementFirstCofaceGerms, R, C, X, P, a, F, res, n)))
		bound := b.Have(
			"zero is an admissible coface index",
			"0≤n+1",
			ByArith())
		b.Show(
			"the first coface is induced by the unit and acts on each representative",
			By(
				coverage,
				points,
				sourcePresheaf,
				bound,
				unitMap,
				germs,
				At(GodementCofaceViaGerms, R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					n,
					b.TermAs[Nat]("0"),
					b.TermAs[Fun2[A, treeClass, subtreeFamily]]("«unitAtLevel»"))))
	}),
})}

// GodementSecondZeroCofaceLeaves — the coface 1 of a tree of degree 0 keeps its value at a chain
// of one lift q, and at the chain q, r keeps the object and section of the root at q with the lift
// of r.
var GodementSecondZeroCofaceLeaves = godementSecondZeroCofaceLeavesThm{family.Add(registry.ProofEntry{
	Name: "GodementSecondZeroCofaceLeaves",
	Key:  "prop_e6c2e4314bb03e51",
	Build: family.Theorem(Statement{
		Binders: "∀U:A. ∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). ∀q r:prod(I,Z).",
		Conclusion: "godement_coface(U,1,τ,«singlePath»(q))=τ(«singlePath»(q)) ∧ " +
			"godement_coface(U,1,τ,«prependLift»(q,«singlePath»(r)))= " +
			"(fst(τ(«singlePath»(q))),snd(r),snd(snd(τ(«singlePath»(q)))))",
	}, func(b *Argument, U *Expr[A], τ *Expr[germTree], q, r *Expr[pointLift]) {
		first := b.Have(
			"the singleton has degree one",
			"fst(«singlePath»(q))=1",
			Simp(Fwd(pairs.Fst)),
			Basic())
		prefix := b.Have(
			"the length-one prefix of a prepended singleton is its first lift",
			"godement_chain_prefix(«prependLift»(q,«singlePath»(r)),1)=«singlePath»(q)",
			By(godement_trees.GodementPrefixFirstLift.At(q, b.TermAs[liftPath]("«singlePath»(r)"))))
		second := b.Have(
			"the prepended singleton has degree two and last lift r",
			"fst(«prependLift»(q,«singlePath»(r)))=1+1 ∧ snd(«prependLift»(q,«singlePath»(r)),1)=r",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.PrependEntries), Fwd(carrier.TupleSingleDef)),
			ByArith())
		b.Show(
			"the second coface leaves the root and inserts the section at the child",
			SplitConj(
				Case(
					"the first entry is kept",
					Simp(Fwd(godement_trees.GodementCofaceDef), Fwd(first)),
					ByArith()),
				Case(
					"the inserted leaf has the root section and the child's lift",
					Simp(Fwd(godement_trees.GodementCofaceDef), Fwd(second), Fwd(prefix)),
					ByArith()),
			))
	}),
})}

// GodementSecondZeroCofaceGerms — the subtree germs of the coface 1 of a tree of degree 0 are,
// at each lift, the germs of the unit at the root of the tree.
var GodementSecondZeroCofaceGerms = godementSecondZeroCofaceGermsThm{family.Add(registry.ProofEntry{
	Name: "GodementSecondZeroCofaceGerms",
	Key:  "prop_3a976fb9c8fec77f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"n=0",
			"U∈C.objects",
			"τ∈godement_trees(C,X,P,F,0,U)",
			"godement_coface(U,1,τ)∈godement_trees(C,X,P,F,1,U)",
		},
		Conclusion: "«subtreeGerms»(U,godement_coface(U,1,τ)) = " +
			"(λq:prod(I,Z). " +
			"    COND( " +
			"        q∈godement_lifts(X,P, U),site_germ(C,P(fst(q)),a(fst(q)),λV:A. «godementTerm»(n, V).carrier,«godementRestriction»(n), «root object»(q),«root lift»(q),godement_unit(R,C,X,P,a,F,res,«root object»(q),«root section»(q))),«lowerStalk»( " +
			"            q).zero))",
		Abbrev: Abbrev{
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P, V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flatten»(t))"},
			{Name: "root object", Text: "λq:prod(I,Z). fst(τ(«singlePath»(q)))"},
			{Name: "root lift", Text: "λq:prod(I,Z). fst(snd(τ(«singlePath»(q))))"},
			{Name: "root section", Text: "λq:prod(I,Z). snd(snd(τ(«singlePath»(q))))"},
			{Name: "local unit tree", Text: "λq:prod(I,Z). λc:prod(num,num→prod(I,Z)). " +
				"    («root object»(q),snd(snd(c,0)),«root section»(q))"},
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
		n *Expr[Nat],
		U *Expr[A],
		τ *Expr[germTree],
		coverage, points, presheaf, degreeZero, object, tree, cofaceTree Fact,
	) {
		zero := b.Ctx().Nat(0)
		succ := b.Have(
			"the successor of zero is one",
			"0+1=1",
			ByArith())
		second := b.TermAs[germTree]("godement_coface(U,1,τ)")
		b.Show(
			"read the germs of the units at the original leaf choices",
			Funext(),
			Derive(func(c *Argument) {
				q := c.FixAs[pointLift]("q")
				c.Cases(c.Term("q∈godement_lifts(X,P, U)"))
				c.When(
					"an active lift",
					func(d *Argument, in Fact) {
						V := d.TermAs[A]("«root object»(q)")
						s := d.TermAs[D]("«root section»(q)")
						unit := d.TermAs[germTree]("«local unit tree»(q)")
						sub := d.TermAs[germTree]("«subtree»(godement_coface(U,1,τ),q)")
						root := d.Have(
							"the second coface keeps the original first leaf",
							"godement_coface(U,1,τ, «singlePath»(q))=τ(«singlePath»(q))",
							By(At(GodementSecondZeroCofaceLeaves, U, τ, q, q)))
						valid := d.Have(
							"the original leaf has an object and a section",
							"«root object»(q)∈C.objects ∧ «root section»(q)∈F(«root object»(q)).carrier",
							By(in, tree, At(godement_trees.GodementDegreeZeroTrees, C, X, P, F, U, τ)))
						subtree := d.Have(
							"the second coface subtree is a zero tree at the original leaf object",
							"«subtree»(godement_coface(U,1,τ),q)∈godement_trees(C,X,P,F,0,«root object»(q))",
							By(
								in,
								cofaceTree,
								succ,
								root,
								At(godement_trees.GodementSuccessorTrees, C, X, P, F, zero, U, second)))
						unitTree := d.Have(
							"the leaf section determines the canonical unit tree",
							"«local unit tree»(q)∈godement_trees(C,X,P,F,0,«root object»(q))",
							By(valid, At(godement_terms.GodementUnitTree, C, X, P, F, V, s)))
						equalLeaves := d.Have(
							"the coface subtree and the local unit tree agree at every singleton",
							Statement{
								Binders: "∀r:prod(I, Z).",
								Hypotheses: []string{
									"r ∈ godement_lifts(X,P, «root object»(q))",
								},
								Conclusion: "«subtree»(godement_coface(U,1,τ), q, «singlePath»(r)) = " +
									"«local unit tree»(q, «singlePath»(r))",
							},
							Derive(func(e *Argument) {
								r := e.FixAs[pointLift]("r")
								e.Assume()
								raw := e.Have(
									"read the inserted coface leaf at the full path",
									"godement_coface(U,1,τ,«prependLift»(q,«singlePath»(r)))=(fst(τ(«singlePath»(q))),snd(r),snd( "+
										"        snd(τ(«singlePath»(q)))))",
									By(At(GodementSecondZeroCofaceLeaves, U, τ, q, r)))
								e.Show(
									"the inserted leaf gives the lift's germ of the original section",
									Simp(Fwd(raw), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
									Basic())
							}))
						equalClass := d.Have(
							"the class of the subtree is the local section's unit",
							"«godementClass»(n, «root object»(q),«subtree»(godement_coface(U,1,τ),q))=godement_unit( "+
								"    R,C,X,P,a,F,res,«root object»(q),«root section»(q))",
							Simp(Fwd(godement_terms.GodementUnitDef)),
							By(
								coverage,
								points,
								presheaf,
								degreeZero,
								valid,
								subtree,
								unitTree,
								equalLeaves,
								At(godement_terms.GodementZeroClassesAgree, R, C, J, X, P, a, F, res, V, sub, unit)))
						d.Show(
							"the germ of the local unit is the value at this lift",
							Simp(Fwd(in), Fwd(root), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
							By(equalClass))
					})
				c.Otherwise(
					"outside the lifts to U",
					func(d *Argument, off Fact) {
						d.Show(
							"both germ families have the default zero value",
							Simp(Fwd(off)),
							Basic())
					})
			}))
	}),
})}

// GodementSecondCofaceUnit — below a lift q, the subtree of the coface 1 of a tree of degree 0 has
// the class of the unit of the section at the root of q.
var GodementSecondCofaceUnit = godementSecondCofaceUnitThm{family.Add(registry.ProofEntry{
	Name: "GodementSecondCofaceUnit",
	Key:  "prop_882c707e68d0061a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀q:prod(I,Z).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"τ∈godement_trees(C,X,P,F,0,U)",
			"godement_coface(U,1,τ)∈godement_trees(C,X,P,F,0+1,U)",
			"q∈godement_lifts(X,P,U)",
		},
		Conclusion: "godement_class(R,C,X,P,a,F,res,0,«W»,«nextSubtree»)=godement_unit( " +
			"    R,C,X,P,a,F,res,«W»,«s»)",
		Abbrev: Abbrev{
			{Name: "W", Text: "fst(τ(«singlePath»(q)))"},
			{Name: "s", Text: "snd(snd(τ(«singlePath»(q))))"},
			{Name: "unitTree", Text: "λc:prod(num,num→prod(I,Z)). («W»,snd(snd(c,0)),«s»)"},
			{Name: "nextSubtree", Text: "λc:prod(num,num→prod(I,Z)). " +
				"    godement_coface(U,1,τ, «prependLift»(q,c))"},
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
		U *Expr[A],
		τ *Expr[germTree],
		q *Expr[pointLift],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the module presheaf",
			"the degree-zero tree",
			"the coface tree",
			"the first lift")
		W := b.TermAs[A]("«W»")
		leaf := b.Have(
			"the original leaf has an object and a section",
			"«W»∈C.objects ∧ «s»∈F(«W»).carrier",
			By(h[3], h[5], At(godement_trees.GodementDegreeZeroTrees, C, X, P, F, U, τ)))
		zero := b.TermAs[Nat]("0")
		initial := b.Have(
			"the coface leaves the first representative unchanged",
			"godement_coface(U,1,τ, «singlePath»(q))=τ(«singlePath»(q))",
			By(At(GodementSecondZeroCofaceLeaves, U, τ, q, q)))
		next := b.TermAs[germTree]("godement_coface(U,1,τ)")
		from := At(godement_trees.GodementSuccessorTrees, C, X, P, F, zero, U, next)
		valid := b.Have(
			"the tail is a valid degree-zero tree over the first neighbourhood",
			"«nextSubtree»∈godement_trees(C,X,P,F,0,«W»)",
			By(h[4], h[5], initial, from))
		unit := b.TermAs[germTree]("«unitTree»")
		unitValid := b.Have(
			"the unit section gives a valid degree-zero tree over its object",
			"«unitTree»∈godement_trees(C,X,P,F,0,«W»)",
			Derive(func(c *Argument) {
				checks := c.Have(
					"the unit leaf represents the given section at its own lift",
					Statement{
						Binders: "∀r:prod(I, Z).",
						Hypotheses: []string{
							"r ∈ godement_lifts(X, P, «W»)",
						},
						Conclusion: "fst(«unitTree»(«singlePath»(r))) ∈ C.objects ∧ " +
							"fst(snd(«unitTree»(«singlePath»(r)))) ∈ P(fst(r), fst(«unitTree»(«singlePath»(r)))) ∧ " +
							"snd(snd(«unitTree»(«singlePath»(r)))) ∈ F(fst(«unitTree»(«singlePath»(r)))).carrier",
					},
					Derive(func(d *Argument) {
						d.FixAs[pointLift]("r")
						in := d.Assume()
						lift := d.Have(
							"this coordinate lifts the point to the original neighbourhood",
							"snd(r)∈P(fst(r),«W»)",
							BySets(in, godement_trees.GodementLiftsDef.At(X, P, W)))
						d.Show(
							"the constituent object, lift and section have the required carriers",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
							By(leaf, lift))
					}))
				c.Show(
					"apply the degree-zero tree criterion",
					By(checks, At(godement_trees.GodementDegreeZeroTrees, C, X, P, F, W, unit)))
			}))
		agree := b.Have(
			"the second coface tail and the unit tree have the same leaves",
			Statement{
				Binders: "∀r:prod(I, Z).",
				Hypotheses: []string{
					"r ∈ godement_lifts(X, P, «W»)",
				},
				Conclusion: "«nextSubtree»(«singlePath»(r)) = «unitTree»(«singlePath»(r))",
			},
			Derive(func(c *Argument) {
				r := c.FixAs[pointLift]("r")
				c.Assume()
				inserted := c.Have(
					"the inserted leaf keeps the old object and section",
					"«nextSubtree»(«singlePath»(r))=(«W»,snd(r),«s»)",
					By(At(GodementSecondZeroCofaceLeaves, U, τ, q, r)))
				augmented := c.Have(
					"the augmentation leaf reads the chosen section at the new lift",
					"«unitTree»(«singlePath»(r))=(«W»,snd(r),«s»)",
					Simp(Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
					Basic())
				c.Show(
					"the two leaves have equal representing triples",
					Simp(Fwd(inserted), Fwd(augmented)),
					Basic())
			}))
		b.Show(
			"the coface tail represents the class of the unit section",
			Simp(Fwd(godement_terms.GodementUnitDef)),
			By(
				h[0],
				h[1],
				h[2],
				leaf,
				valid,
				unitValid,
				agree,
				At(
					godement_terms.GodementZeroClassesAgree,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					W,
					b.TermAs[germTree]("«nextSubtree»"),
					unit)))
	}),
})}

// godementSecondCofaceSubtree — in positive degree, the subtree of the coface 1 of a tree below
// a lift agrees, at every chain of full length, with the first coface of the tree's subtree.
var godementSecondCofaceSubtree = godementSecondCofaceSubtreeThm{family.Add(registry.ProofEntry{
	Name: "godementSecondCofaceSubtree",
	Key:  "prop_6e42d74724814df4",
	Build: family.Theorem(Statement{
		Binders:    "∀U:A. ∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). ∀q:prod(I,Z). ∀n:num.",
		Hypotheses: []string{"0<n"},
		Conclusion: "«agreeAtDegree»( " +
			"    λc:prod(num,num→prod(I,Z)). godement_coface(U,1,τ,«prependLift»(q,c)),godement_coface(fst(τ(«singlePath»(q))),0,λc:prod(num,num→prod(I,Z)). τ(«prependLift»(q,c))))",
	}, func(
		b *Argument,
		_ *Expr[A],
		_ *Expr[germTree],
		q *Expr[pointLift],
		_ *Expr[Nat],
		positiveN Fact,
	) {
		c := b.FixAs[liftPath]("c")
		in := b.Assume()
		firstActive := b.Have(
			"the tail is nonempty",
			"0<fst(c)",
			By(in))
		past := b.Have(
			"both cofaces reach the insertion level",
			"¬(fst(c)≤0) ∧ ¬(fst(c)+1≤1)",
			ByArith(firstActive))
		parts := b.Conjuncts(
			past,
			"the tail reaches its root",
			"the prefixed path reaches its second level")
		numerals := b.Have(
			"the calculations at the first two indices",
			"1≠0 ∧ 0≠1 ∧ 1-1=0 ∧ 0+1=1 ∧ ¬(1+1≤1) ∧ ¬(1≤0)",
			ByArith())
		num := b.Conjuncts(
			numerals,
			"one is not zero",
			"zero is not one",
			"the predecessor of one",
			"zero plus one is one",
			"two exceeds one",
			"one exceeds zero")
		b.Cases(b.Term("fst(c)=1"))
		b.When(
			"at the root of the tail only the neighbourhood and lift are read",
			func(d *Argument, one Fact) {
				prefLen := d.Have(
					"the prefixed path stops at the original second level",
					"fst(c)+1=1+1",
					ByArith(one))
				first := d.Have(
					"the prefix of length one is the first lift",
					"godement_chain_prefix(«prependLift»(q,c),1)=«singlePath»(q)",
					By(At(godement_trees.GodementPrefixFirstLift, q, c)))
				entry := d.Have(
					"the second entry of the prefixed path is the first lift of the tail",
					"snd(«prependLift»(q,c),1)=snd(c,0)",
					Simp(Fwd(pairs.Snd), Fwd(carrier.PrependEntries), Fwd(num[0]), Fwd(num[1]), Fwd(num[2])),
					Basic())
				firstNotLeaf := d.Have(
					"the first level of this tail is internal",
					"1≠n+1",
					ByArith(positiveN))
				d.Show(
					"the root object and lift agree and the unused payload is unconstrained",
					Simp(
						Fwd(godement_trees.GodementCofaceDef),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd),
						Fwd(parts[0]),
						Fwd(parts[1]),
						Fwd(first),
						Fwd(entry),
						Fwd(one),
						Fwd(prefLen),
						Fwd(firstNotLeaf),
						Fwd(num[0]),
						Fwd(num[1]),
						Fwd(num[3]),
						Fwd(num[4]),
						Fwd(num[5])),
					Basic())
			})
		b.Otherwise(
			"longer paths read the same deleted tail",
			func(d *Argument, notOne Fact) {
				prefLen := d.Have(
					"the prefixed path is longer than the original second level",
					"1+1≠fst(c)+1",
					ByArith(notOne))
				deleted := d.Have(
					"deleting the second entry leaves the first lift and the shortened tail",
					"godement_chain_delete(«prependLift»(q,c),1)=«prependLift»(q,godement_chain_delete(c,0))",
					Derive(func(e *Argument) {
						zero := e.TermAs[Nat]("0")
						e.Show(
							"shift deletion across the first lift",
							By(firstActive, At(godement_trees.GodementDeleteAfterPrepend, q, c, zero)))
					}))
				left := d.Have(
					"the higher coface reads the shortened prefixed path",
					"godement_coface(U,1,τ,«prependLift»(q,c))=τ(godement_chain_delete(«prependLift»(q,c),1))",
					Simp(Fwd(godement_trees.GodementCofaceDef), Fwd(pairs.Fst), Fwd(parts[1]), Fwd(prefLen)),
					Basic())
				right := d.Have(
					"the subtree coface reads the prefix of the shortened tail",
					"godement_coface(fst(τ(«singlePath»(q))),0,λe:prod(num,num→prod(I,Z)). τ(«prependLift»(q,e)),c)=τ( "+
						"    «prependLift»(q,godement_chain_delete(c,0)))",
					Simp(Fwd(godement_trees.GodementCofaceDef), Fwd(parts[0]), Fwd(num[3]), Fwd(notOne)),
					Basic())
				leftPath := d.Have(
					"deleting the lifted entry gives the same tree value",
					"τ(godement_chain_delete(«prependLift»(q,c),1))=τ(«prependLift»(q,godement_chain_delete(c,0)))",
					deleted.CongrArg(d.Term("τ")),
					Basic())
				d.Show(
					"both cofaces read the same triple at the shortened path",
					Simp(Fwd(left), Fwd(right), Fwd(leftPath)),
					Basic())
			})
	}),
})}

// GodementSecondCofaceMap — the coface 1 on classes of degree 0 is a map of presheaves of modules
// and acts on representatives. Its germ comparison is induced by the augmentation.
var GodementSecondCofaceMap = godementSecondCofaceMapThm{family.Add(registry.ProofEntry{
	Name: "GodementSecondCofaceMap",
	Key:  "prop_feeb253947db7ead",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
		},
		Conclusion: "site_sheaf_map( " +
			"    R,C,«godementTerm»(0),«godementRestriction»(0),«godementTerm»(0 + 1),«godementRestriction»(0 + 1),«secondCofaceMap») ∧ " +
			"(∀U:A. ∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    U∈C.objects ∧ τ∈godement_trees(C,X,P,F,0,U) ⇒ " +
			"    «secondCofaceMap»(U,godement_class(R,C,X,P,a,F,res,0,U,τ))=godement_class( " +
			"        R,C,X,P,a,F,res,0+1,U,godement_coface(U,1,τ))) ∧ " +
			"(∀U:A. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    U ∈ C.objects ∧ γ ∈ «godementTerm»(0, U).carrier ⇒ " +
			"    «readOne»(U, «secondCofaceMap»(U, γ)) = «throughUnit»(U, γ))",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "germFamilies", Text: "godement_sheaf(C,X,P,a,F,res)"},
			{Name: "germRestriction", Text: "godement_sheaf_restriction(C,X,P,a,F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "germs", Text: "λU:A. λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P, U),«leafGerm»(τ,q),«germFactors»(q).zero)"},
			{Name: "readLeaves", Text: "λU:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P, U),⋃{«leafGerm»(τ,q):set(prod(A,prod(Z,D))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈γ},«germFactors»( " +
				"            q).zero)"},
			{Name: "unitSection", Text: "godement_unit(R,C,X,P,a,F,res)"},
			{Name: "secondCofaceMap", Text: "λU:A. λγ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    ⋃{godement_class(R,C,X,P,a,F,res,0+1,U,godement_coface(U,1,t)):set( " +
				"            prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        t∈γ}"},
			{Name: "zeroFactors", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(0),«godementRestriction»(0))"},
			{Name: "stalkUnit", Text: "λq:prod(I,Z). " +
				"    site_stalk_map( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(0, W).carrier,«godementRestriction»(0),«unitSection»)"},
			{Name: "zeroFamilies", Text: "godement_sheaf(C,X,P,a,«godementTerm»(0),«godementRestriction»(0))"},
			{Name: "zeroFamilyRes", Text: "godement_sheaf_restriction( " +
				"    C,X,P,a,«godementTerm»(0),«godementRestriction»(0))"},
			{Name: "unitFamilyMap", Text: "λU:A. " +
				"    indexed_module_map(godement_lifts(X,P, U),«zeroFactors»,«stalkUnit»)"},
			{Name: "throughUnit", Text: "λU:A. λγ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «unitFamilyMap»(U,«readLeaves»(U,γ))"},
			{
				Name: "firstSubtreeClass", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
					"    godement_class(R,C,X,P,a,F,res,0,fst(τ(«singlePath»(q))), " +
					"        λc:prod(num,num→prod(I,Z)). τ(«prependLift»(q,c)))"},
			{Name: "treeAtFirst", Text: "λU:A. λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    COND(q ∈ godement_lifts(X,P,U), " +
				"        site_germ(C,P(fst(q)),a(fst(q)), " +
				"            λW:A. «godementTerm»(0, W).carrier, " +
				"            «godementRestriction»(0), " +
				"            fst(τ(«singlePath»(q))), " +
				"            fst(snd(τ(«singlePath»(q)))), " +
				"            «firstSubtreeClass»(τ,q)), " +
				"        «zeroFactors»(q).zero)"},
			{Name: "flatRoot", Text: "λk:num. " +
				"λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(t(c)),fst(snd(t(c))),godement_class( " +
				"            R,C,X,P,a,F,res,k,fst(t(c)),λd:prod(num,num→prod(I,Z)). t(«prependLift»(snd(c,0),d))))"},
			{Name: "leafAtRoot", Text: "λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    site_germ(C, " +
				"        P(fst(q)), " +
				"        a(fst(q)), " +
				"        λW:A. «godementTerm»(0, W).carrier, " +
				"        «godementRestriction»(0), " +
				"        fst(«flatRoot»(0, t, «singlePath»(q))), " +
				"        fst(snd(«flatRoot»(0, t, «singlePath»(q)))), " +
				"        snd(snd(«flatRoot»(0, t, «singlePath»(q)))))"},
			{Name: "flatGerms", Text: "λU:A. " +
				"λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), «leafAtRoot»(t, q), «zeroFactors»(q).zero)"},
			{Name: "readOne", Text: "λU:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(I, Z). " +
				"    COND(q ∈ godement_lifts(X, P, U), " +
				"        ⋃{«leafAtRoot»(t, q):set( " +
				"                prod(A, prod(Z, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))))) | " +
				"            t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"            t ∈ γ}, " +
				"        «zeroFactors»(q).zero)"},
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
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the source presheaf")
		cat := site.CoverageCategory.Read(h[0])
		T, t :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(0)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(0)")
		L, r :=
			b.TermAs[Fun[A, ModuleOps[B, germFamily]]]("«germFamilies»"),
			b.TermAs[Fun2[M, germFamily, germFamily]]("«germRestriction»")
		L1, r1 :=
			b.TermAs[Fun[A, ModuleOps[B, subtreeFamily]]]("«zeroFamilies»"),
			b.TermAs[Fun2[M, subtreeFamily, subtreeFamily]]("«zeroFamilyRes»")
		unit := b.TermAs[Fun2[A, D, treeClass]]("«unitSection»")
		zero, one := b.TermAs[Nat]("0"), b.TermAs[Nat]("1")
		zeroSheaf := b.Have(
			"the degree-zero term is a sheaf",
			"module_site_sheaf(R,C,J,«godementTerm»(0),«godementRestriction»(0))",
			By(h[0], h[1], h[2], At(godement_terms.GodementZeroSheaf, R, C, J, X, P, a, F, res)))
		zeroPresheaf := site.ModuleSheafPresheaf.Read(zeroSheaf)
		maps := b.Have(
			"the unit and the degree-zero comparison are maps of presheaves",
			"site_sheaf_map( "+
				"    R,C,«godementTerm»(0),«godementRestriction»(0),«germFamilies»,«germRestriction»,«readLeaves») ∧ "+
				"site_sheaf_map(R,C,F,res,«godementTerm»(0),«godementRestriction»(0),«unitSection»)",
			By(h[0], h[1], h[2], At(godement_terms.GodementZeroNaturalMaps, R, C, J, X, P, a, F, res)))
		unitMap := b.Conjuncts(
			maps,
			"the degree-zero comparison",
			"the augmentation")[1]
		unitLaws := b.Conjuncts(
			b.Unfolded(unitMap, site.SiteSheafMapDef),
			"the augmentation components are linear",
			"the augmentation commutes with restriction")
		unitIn := b.Have(
			"the augmentation carries original sections to degree-zero sections",
			"∀W:A. ∀u:D. W∈C.objects ∧ u∈F(W).carrier ⇒ «unitSection»(W,u)∈«godementTerm»(0, W).carrier",
			Derive(func(c *Argument) {
				W, u := c.FixAs[A]("W"), c.FixAs[D]("u")
				in := c.Assume()
				linear := c.Have(
					"the augmentation is linear over the object",
					"module_homomorphism(R,F(W),«godementTerm»(0, W),«unitSection»(W))",
					By(in, unitLaws[0].At(W)))
				c.Show(
					"the section maps into the degree-zero carrier",
					By(in, module_homomorphism.HomIn.Read(linear).AsFact().At(u)))
			}))
		familiesMap := b.Have(
			"the augmentation induces a map on germ family sheaves",
			"site_sheaf_map( "+
				"    R,C,«germFamilies»,«germRestriction»,«zeroFamilies»,«zeroFamilyRes»,«unitFamilyMap»)",
			By(
				h[0],
				h[1],
				h[2],
				zeroPresheaf,
				unitMap,
				At(godement_germ_families.GodementFamiliesMap, R, C, J, X, P, a, F, res, T, t, unit)))
		composite := b.Have(
			"taking germs and applying the augmentation there is natural and linear",
			"site_sheaf_map( "+
				"    R,C,«godementTerm»(0),«godementRestriction»(0),«zeroFamilies»,«zeroFamilyRes»,«throughUnit»)",
			By(
				cat,
				maps,
				familiesMap,
				At(site.SiteSheafMapCompose, R,
					C,
					T,
					t,
					L,
					r,
					L1,
					r1,
					b.TermAs[Fun2[A, treeClass, germFamily]]("«readLeaves»"),
					b.TermAs[Fun2[A, germFamily, subtreeFamily]]("«unitFamilyMap»"))))
		points := h[1]
		bound := b.Have(
			"the second coface index is admissible in degree zero",
			"1≤0+1",
			ByArith())
		formula := b.Have(
			"the second coface is represented through the augmentation on the fibres",
			Statement{
				Binders: "∀U:A. ∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"τ ∈ godement_trees(C, X, P, F, 0, U)",
				},
				Conclusion: "«treeAtFirst»(U, godement_coface(U, 1, τ)) = " +
					"«throughUnit»(U, godement_class(R, C, X, P, a, F, res, 0, U, τ))",
			},
			Derive(func(c *Argument) {
				U, tau := c.FixAs[A]("U"), c.FixAs[germTree]("τ")
				in := c.Assume()
				read := c.Have(
					"the represented degree-zero class is compared to its family of leaf germs",
					"«readLeaves»(U,godement_class(R,C,X,P,a,F,res,0,U,τ))=«germs»(U,τ)",
					By(
						h[0],
						h[1],
						h[2],
						in,
						At(godement_terms.GodementZeroClassValues, R, C, J, X, P, a, F, res, U, tau)))
				valid := c.Have(
					"the second coface tree is valid in the next degree",
					"godement_coface(U,1,τ)∈godement_trees(C,X,P,F,0+1,U)",
					By(in, bound, At(godement_trees.GodementCofaceTrees, C, X, P, F, U, zero, one, tau)))
				c.Show(
					"compare the two germ families coordinate by coordinate",
					Simp(Fwd(read)),
					Funext(),
					Derive(func(d *Argument) {
						q := d.FixAs[pointLift]("q")
						d.Cases(d.Term("q∈godement_lifts(X,P, U)"))
						d.When(
							"at an active lift the subtree is the unit of the original leaf",
							func(e *Argument, active Fact) {
								idx := e.Have(
									"the lift names a point in the family",
									"fst(q)∈X",
									BySets(active, godement_trees.GodementLiftsDef.At(X, P, U)))
								point := e.Have(
									"the lift has its site point",
									"site_point(C,J,P(fst(q)),a(fst(q)))",
									By(idx, points.At(e.TermAs[I]("fst(q)"))))
								W := e.TermAs[A]("fst(τ(«singlePath»(q)))")
								x := e.TermAs[Z]("fst(snd(τ(«singlePath»(q))))")
								v := e.TermAs[D]("snd(snd(τ(«singlePath»(q))))")
								leaf := e.Have(
									"the leaf is a valid representative of its germ",
									"fst(τ(«singlePath»(q)))∈C.objects ∧ "+
										"fst(snd(τ(«singlePath»(q))))∈P(fst(q),fst(τ(«singlePath»(q)))) ∧ "+
										"snd(snd(τ(«singlePath»(q))))∈F(fst(τ(«singlePath»(q)))).carrier",
									By(in, active, At(godement_trees.GodementDegreeZeroTrees, C, X, P, F, U, tau)))
								root := e.Have(
									"the second coface keeps the first pointed neighbourhood",
									"godement_coface(U,1,τ,«singlePath»(q))=τ(«singlePath»(q))",
									By(At(GodementSecondZeroCofaceLeaves, U, tau, q, q)))
								tail := e.Have(
									"the tail class is the augmentation of the leaf section",
									"godement_class(R,C,X,P,a,F,res,0,fst(τ(«singlePath»(q))),λc:prod(num,num→prod(I,Z)). godement_coface(U,1,τ,«prependLift»(q,c)))=«unitSection»( "+
										"    fst(τ(«singlePath»(q))),snd(snd(τ(«singlePath»(q)))))",
									By(
										h[0],
										h[1],
										h[2],
										in,
										valid,
										active,
										At(GodementSecondCofaceUnit, R, C, J, X, P, a, F, res, U, tau, q)))
								mapGerm := site_points.SiteStalkMapGerm.At(
									C,
									e.TermAs[Fun[A, Set[Z]]]("P(fst(q))"),
									e.TermAs[Fun2[M, Z, Z]]("a(fst(q))"),
									e.TermAs[Fun[A, Set[D]]]("λW:A. F(W).carrier"),
									res,
									e.TermAs[Fun[A, Set[treeClass]]]("λW:A. «godementTerm»(0, W).carrier"),
									t,
									unit,
									W,
									x,
									v)
								e.Show(
									"take the germ of the unit section at the same pointed neighbourhood",
									Simp(Fwd(registry.Definer("indexed_module_map")), Fwd(active), Fwd(root), Fwd(tail)),
									By(
										site_points.SitePointFiltering.Read(point),
										site.ModulePresheafSets.Read(zeroPresheaf),
										unitIn,
										unitLaws[1],
										leaf,
										mapGerm))
							})
						d.Otherwise(
							"outside the active lifts both values are zero",
							func(e *Argument, off Fact) {
								e.Show(
									"the target families use the same normalization",
									Simp(Fwd(registry.Definer("indexed_module_map")), Fwd(off)),
									Basic())
							})
					}))
			}))
		germs := At(
			GodementCofaceViaGerms,
			R,
			C,
			J,
			X,
			P,
			a,
			F,
			res,
			zero,
			one,
			b.TermAs[Fun2[A, treeClass, subtreeFamily]]("«throughUnit»"))
		flat := b.Have(
			"the same formula expressed through the flattened tree",
			Statement{
				Binders: "∀U:A. ∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"τ ∈ godement_trees(C, X, P, F, 0, U)",
				},
				Conclusion: "«flatGerms»(U, godement_coface(U, 1, τ)) = " +
					"«throughUnit»(U, godement_class(R, C, X, P, a, F, res, 0, U, τ))",
			},
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
			By(formula))
		all := b.Simplified(GroupPremises(h[0], h[1], h[2], bound, composite, flat, germs))
		b.Show(
			"read the coface on classes, representatives and germ families",
			By(all))
	}),
})}

// godementPositiveCofaceSubtreeClass — in positive degree, the coface j + 1 of a tree keeps its
// root, and its subtree below a lift has the class of the coface j of the tree's subtree.
var godementPositiveCofaceSubtreeClass = godementPositiveCofaceSubtreeClassThm{family.Add(registry.ProofEntry{
	Name: "godementPositiveCofaceSubtreeClass",
	Key:  "prop_d291f067c603a6a8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n j:num. " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀q:prod(I,Z).",
		Hypotheses: []string{"0<n"},
		Conclusion: "«nextCoface»(«singlePath»(q))=τ(«singlePath»(q)) ∧ " +
			"«godementClass»(n, «root»,«subtree»(«nextCoface»,q))=«godementClass»(n, «root»,«tailCoface»)",
		Abbrev: Abbrev{
			{Name: "root", Text: "fst(τ(«singlePath»(q)))"},
			{Name: "nextCoface", Text: "godement_coface(U,j+1,τ)"},
			{Name: "tailCoface", Text: "godement_coface(«root»,j,«subtree»(τ,q))"},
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
		n, j *Expr[Nat],
		U *Expr[A],
		τ *Expr[germTree],
		q *Expr[pointLift],
		pos Fact,
	) {
		guard := b.Have(
			"the first level remains before the inserted position",
			"fst(«singlePath»(q))≤j+1",
			Simp(Fwd(pairs.Fst)),
			ByArith())
		root := b.Have(
			"the positive coface leaves the first representative in place",
			"«nextCoface»(«singlePath»(q))=τ(«singlePath»(q))",
			Simp(Fwd(godement_trees.GodementCofaceDef), Fwd(guard)),
			Basic())
		classes := b.Have(
			"the class of the coface subtree is the coface of the corresponding subtree",
			"«godementClass»(n, «root»,«subtree»(«nextCoface»,q))=«godementClass»(n, «root»,«tailCoface»)",
			Derive(func(c *Argument) {
				c.Cases(c.Term("j=0"))
				c.When(
					"at the first insertion of the subtree, the internal root payload is immaterial",
					func(d *Argument, initial Fact) {
						shifted := d.Have(
							"the zero tail index shifts to one",
							"j+1=1",
							ByArith(initial))
						agreement := d.Have(
							"the two tails have the same pointed neighbourhoods and terminal payloads",
							"«agreeAtDegree»(«subtree»(«nextCoface», q), «tailCoface»)",
							Simp(Fwd(shifted), Fwd(initial)),
							By(pos, At(godementSecondCofaceSubtree, U, τ, q, n)))
						d.Show(
							"class membership only reads leaf payloads",
							By(
								agreement,
								At(
									godement_trees.GodementClassIgnoresInteriorPayload,
									R,
									C,
									X,
									P,
									a,
									F,
									res,
									n,
									d.TermAs[A]("«root»"),
									d.TermAs[germTree]("«subtree»(«nextCoface»,q)"),
									d.TermAs[germTree]("«tailCoface»"))))
					})
				c.Otherwise(
					"at a positive insertion in the tail, both representatives agree",
					func(d *Argument, nonzero Fact) {
						posJ := d.Have(
							"the tail insertion index is positive",
							"0<j",
							ByArith(nonzero))
						equal := d.Have(
							"moving the insertion below the root leaves the same tree",
							"«subtree»(«nextCoface»,q)=«tailCoface»",
							Funext(),
							Derive(func(e *Argument) {
								p := e.FixAs[liftPath]("c")
								e.Show(
									"prepend the first lift and shift the inserted position",
									By(posJ, At(godement_trees.GodementLaterCofaceTail, U, τ, q, p, j)))
							}))
						d.Show(
							"identical representatives determine the same class",
							Simp(Fwd(equal)),
							Basic())
					})
			}))
		b.Show(
			"the first neighbourhood is unchanged and the insertion shifts down one in its subtree",
			By(root, classes))
	}),
})}

// GodementShiftCofaceGerms — the root germs of the coface j + 1 of a tree of degree n + 1 are the
// stalk maps of the coface j of degree n applied to the root germs of the tree.
var GodementShiftCofaceGerms = godementShiftCofaceGermsThm{family.Add(registry.ProofEntry{
	Name: "GodementShiftCofaceGerms",
	Key:  "prop_b0038447ce5460cd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n j:num. " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R,C,«godementTerm»(n+1),«godementRestriction»(n+1))",
			"site_sheaf_map( " +
				"    R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«classCoface»( " +
				"        n,j))",
			"«cofaceOnTrees»(n,j)",
			"τ∈«godementTrees»(n+1,U)",
		},
		Conclusion: "«rootFamily»(n+1,U,godement_coface(U,j+1,τ))=«mapFamily»(U,«rootFamily»(n,U,τ))",
		Abbrev: Abbrev{
			{Name: "pointStalk", Text: "λk:num. λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(k),«godementRestriction»(k))"},
			{Name: "stalkCoface", Text: "λq:prod(I,Z). " +
				"    site_stalk_map( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n+1,W).carrier,«godementRestriction»(n+1),«classCoface»(n,j))"},
			{Name: "mapFamily", Text: "λV:A. " +
				"    indexed_module_map(godement_lifts(X,P, V),«pointStalk»(n+1),«stalkCoface»)"},
			{Name: "rootGerm", Text: "λk:num. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(k,W).carrier,«godementRestriction»(k),fst(t(«singlePath»(q))),fst(snd(t(«singlePath»(q)))),«godementClass»(k,fst(t(«singlePath»(q))),«subtree»(t,q)))"},
			{Name: "rootFamily", Text: "λk:num. " +
				"λV:A. " +
				"λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P, V),«rootGerm»(k,t,q),«pointStalk»(k,q).zero)"},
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
		_ *Expr[Nat],
		j *Expr[Nat],
		U *Expr[A],
		τ *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"each index is a point",
			"the target presheaf",
			"the lower coface map",
			"its representative formula",
			"the valid higher tree")
		n, next := b.TermAs[Nat]("n"), b.TermAs[Nat]("n+1")
		r := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n+1)")
		gcar := b.TermAs[Fun[A, Set[treeClass]]]("λW:A. «godementTerm»(n+1,W).carrier")
		fcar := b.TermAs[Fun[A, Set[treeClass]]]("λW:A. «godementTerm»(n,W).carrier")
		s := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)")
		phi := b.TermAs[Fun2[A, treeClass, treeClass]]("«classCoface»(n,j)")
		mapFacts := b.Conjuncts(
			b.Unfolded(h[2], site.SiteSheafMapDef),
			"the component maps are linear",
			"the coface commutes with restriction")
		mapValues := b.Have(
			"the coface maps sections into the target carrier",
			Statement{
				Binders: "∀V:A. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"V ∈ C.objects",
					"γ ∈ «godementTerm»(n, V).carrier",
				},
				Conclusion: "«classCoface»(n, j, V, γ) ∈ «godementTerm»(n + 1, V).carrier",
			},
			Derive(func(c *Argument) {
				V, gamma := c.FixAs[A]("V"), c.FixAs[treeClass]("γ")
				in := c.Assume()
				linear := c.Have(
					"the lower coface is linear over this object",
					"module_homomorphism(R,«godementTerm»(n,V),«godementTerm»(n+1,V),«classCoface»(n,j,V))",
					By(in, mapFacts[0].At(V)))
				c.Show(
					"the linear map carries this class into the target",
					By(in, module_homomorphism.HomIn.Read(linear).AsFact().At(gamma)))
			}))
		points := h[0]
		description := b.Have(
			"every active root has a valid subtree over its chosen neighbourhood",
			Statement{
				Binders: "∀q:prod(I, Z).",
				Hypotheses: []string{
					"q ∈ godement_lifts(X,P, U)",
				},
				Conclusion: "fst(τ(«singlePath»(q))) ∈ C.objects ∧ " +
					"fst(snd(τ(«singlePath»(q)))) ∈ P(fst(q), fst(τ(«singlePath»(q)))) ∧ " +
					"«subtree»(τ, q) ∈ «godementTrees»(n, fst(τ(«singlePath»(q))))",
			},
			By(h[4], At(godement_trees.GodementSuccessorTrees, C, X, P, F, n, U, τ)))
		positive := b.Have(
			"the destination subtree degree is positive",
			"0<n+1",
			ByArith())
		b.Show(
			"a positive coface acts on each subtree germ through the lower coface",
			Funext(),
			Derive(func(c *Argument) {
				q := c.FixAs[pointLift]("q")
				c.Cases(c.Term("q∈godement_lifts(X,P, U)"))
				c.When(
					"at an active lift, apply the lower coface on its stalk",
					func(d *Argument, active Fact) {
						idx := d.Have(
							"the lift specifies an index in the family",
							"fst(q)∈X",
							BySets(active, godement_trees.GodementLiftsDef.At(X, P, U)))
						point := d.Have(
							"the selected index is a site point",
							"site_point(C,J,P(fst(q)),a(fst(q)))",
							By(idx, points.At(d.TermAs[I]("fst(q)"))))
						W := d.TermAs[A]("fst(τ(«singlePath»(q)))")
						lift := d.TermAs[Z]("fst(snd(τ(«singlePath»(q))))")
						tail := d.TermAs[germTree]("«subtree»(τ,q)")
						gamma := d.TermAs[treeClass]("«godementClass»(n,fst(τ(«singlePath»(q))),«subtree»(τ,q))")
						local := d.Have(
							"the subtree is a valid section representative at the pointed neighbourhood",
							"fst(τ(«singlePath»(q)))∈C.objects ∧ "+
								"fst(snd(τ(«singlePath»(q))))∈P(fst(q),fst(τ(«singlePath»(q)))) ∧ "+
								"«subtree»(τ,q)∈«godementTrees»(n,fst(τ(«singlePath»(q))))",
							By(active, description.At(q)))
						inside := d.Have(
							"the subtree class belongs to the lower module carrier",
							"«godementClass»(n,fst(τ(«singlePath»(q))),«subtree»(τ,q))∈«godementTerm»(n,fst( "+
								"        τ(«singlePath»(q)))).carrier",
							By(local, At(godement_trees.GodementClassCarrier, R, C, X, P, a, F, res, n, W, gamma)))
						first := d.Have(
							"the positive coface keeps the first representative triple",
							"godement_coface(U,j+1,τ,«singlePath»(q))=τ(«singlePath»(q))",
							By(positive, At(godementPositiveCofaceSubtreeClass, R, C, X, P, a, F, res, next, j, U, τ, q)))
						tailRead := d.Have(
							"the class of the shifted subtree is the image of the original subtree class",
							"«godementClass»(n+1,fst(τ(«singlePath»(q))),«subtree»(godement_coface(U,j+1,τ),q))=«classCoface»( "+
								"    n,j,fst(τ(«singlePath»(q))),«godementClass»(n,fst(τ(«singlePath»(q))),«subtree»(τ,q)))",
							By(
								positive,
								local,
								h[3].At(W, tail),
								At(godementPositiveCofaceSubtreeClass, R, C, X, P, a, F, res, next, j, U, τ, q)))
						pointLifts := d.TermAs[Fun[A, Set[Z]]]("P(fst(q))")
						pointAction := d.TermAs[Fun2[M, Z, Z]]("a(fst(q))")
						stalk := site_points.SiteStalkMapGerm.At(
							C, pointLifts, pointAction, fcar, s, gcar, r, phi, W, lift, gamma)
						d.Show(
							"the induced stalk map sends the chosen germ to the germ of that representative image",
							Simp(Fwd(registry.Definer("indexed_module_map")), Fwd(active), Fwd(first), Fwd(tailRead)),
							By(
								site_points.SitePointFiltering.Read(point),
								site.ModulePresheafSets.Read(h[1]),
								mapValues,
								mapFacts[1],
								local,
								inside,
								stalk))
					})
				c.Otherwise(
					"at an inactive lift, both output families are normalized",
					func(d *Argument, off Fact) {
						d.Show(
							"the product map and target family both return the target stalk zero",
							Simp(Fwd(registry.Definer("indexed_module_map")), Fwd(off)),
							Basic())
					})
			}))
	}),
})}

// godementPositiveCofaceMap — when the coface j on classes of degree n is a map of presheaves
// acting on representatives, so is the coface j + 1 on classes of degree n + 1.
var godementPositiveCofaceMap = godementPositiveCofaceMapThm{family.Add(registry.ProofEntry{
	Name: "godementPositiveCofaceMap",
	Key:  "prop_2257ede7aa3c5602",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n j:num.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"j≤n+1",
			"site_sheaf_map( " +
				"    R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«classCoface»( " +
				"        n,j))",
			"«cofaceOnTrees»(n,j)",
		},
		Conclusion: "site_sheaf_map( " +
			"    R,C,«godementTerm»(n+1),«godementRestriction»(n+1),«godementTerm»(n+1+1),«godementRestriction»(n+1+1),«classCoface»( " +
			"        n+1,j+1)) ∧ " +
			"«cofaceOnTrees»(n+1,j+1)",
		Abbrev: Abbrev{
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "subtreeGermModule", Text: "godement_sheaf( " +
				"    C,X,P,a,«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "readSubtrees", Text: "λV:A. " +
				"λγ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P, V),⋃{«classLeafGerm»(«flatten»(t),q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | t∈γ},«lowerStalk»( " +
				"            q).zero)"},
			{Name: "subtreeRestriction", Text: "godement_sheaf_restriction( " +
				"    C,X,P,a,«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "pointStalk", Text: "λk:num. λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(k),«godementRestriction»(k))"},
			{Name: "stalkCoface", Text: "λq:prod(I,Z). " +
				"    site_stalk_map( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n+1,W).carrier,«godementRestriction»(n+1),«classCoface»(n,j))"},
			{Name: "mapFamily", Text: "λV:A. " +
				"    indexed_module_map(godement_lifts(X,P, V),«pointStalk»(n+1),«stalkCoface»)"},
			{Name: "rootGerm", Text: "λk:num. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(k,W).carrier,«godementRestriction»(k),fst(t(«singlePath»(q))),fst(snd(t(«singlePath»(q)))),«godementClass»(k,fst(t(«singlePath»(q))),«subtree»(t,q)))"},
			{Name: "rootFamily", Text: "λk:num. " +
				"λV:A. " +
				"λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P, V),«rootGerm»(k,t,q),«pointStalk»(k,q).zero)"},
			{Name: "nextFamilies", Text: "godement_sheaf(C,X,P,a,«godementTerm»(n+1),«godementRestriction»( " +
				"        n+1))"},
			{Name: "nextFamilyRes", Text: "godement_sheaf_restriction( " +
				"    C,X,P,a,«godementTerm»(n+1),«godementRestriction»(n+1))"},
			{Name: "throughFamilies", Text: "λU:A. λγ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «mapFamily»(U,«readSubtrees»(U,γ))"},
			{Name: "flatRoot", Text: "λk:num. " +
				"λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(t(c)),fst(snd(t(c))),godement_class( " +
				"            R,C,X,P,a,F,res,k,fst(t(c)),λd:prod(num,num→prod(I,Z)). t(«prependLift»(snd(c,0),d))))"},
			{Name: "flatGerms", Text: "λk:num. " +
				"λU:A. " +
				"λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),site_germ(C,P(fst(q)),a(fst(q)),λW:A. godement_module(R,C,X,P,a,F,res,k,W).carrier,godement_restriction(R,C,X,P,a,F,res,k),fst(«flatRoot»(k,t,«singlePath»(q))),fst(snd(«flatRoot»(k,t,«singlePath»(q)))),snd(snd(«flatRoot»(k,t,«singlePath»(q))))),site_stalk( " +
				"            C,P(fst(q)),a(fst(q)),godement_module(R,C,X,P,a,F,res,k),godement_restriction( " +
				"                R,C,X,P,a,F,res,k)).zero)"},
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
		n, j *Expr[Nat],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the given module presheaf",
			"the range of the lower coface",
			"the lower coface is a presheaf map",
			"the lower representative formula")
		cat := site.CoverageCategory.Read(h[0])
		S, T :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)"),
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n+1)")
		s, t :=
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n+1)")
		L, L1 :=
			b.TermAs[Fun[A, ModuleOps[B, subtreeFamily]]]("«subtreeGermModule»"),
			b.TermAs[Fun[A, ModuleOps[B, subtreeFamily]]]("«nextFamilies»")
		r, r1 :=
			b.TermAs[Fun2[M, subtreeFamily, subtreeFamily]]("«subtreeRestriction»"),
			b.TermAs[Fun2[M, subtreeFamily, subtreeFamily]]("«nextFamilyRes»")
		read := b.TermAs[Fun2[A, treeClass, subtreeFamily]]("«readSubtrees»")
		mapFamily := b.TermAs[Fun2[A, subtreeFamily, subtreeFamily]]("«mapFamily»")
		lowerFace := b.TermAs[Fun2[A, treeClass, treeClass]]("«classCoface»(n,j)")
		next, shift := b.TermAs[Nat]("n+1"), b.TermAs[Nat]("j+1")
		levels := At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res)
		presheaves := b.Have(
			"the two lower degrees are presheaves of modules",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n)) ∧ "+
				"module_site_presheaf(R,C,«godementTerm»(n+1),«godementRestriction»(n+1))",
			By(
				h[0],
				h[1],
				h[2],
				levels.At(n),
				levels.At(next),
				site.ModuleSheafPresheaf.At(R, C, J, S, s),
				site.ModuleSheafPresheaf.At(R, C, J, T, t)))
		comp := At(godement_terms.GodementSuccessorSheafIdentification, R, C, J, X, P, a, F, res, n)
		readMap := b.Have(
			"taking subtree germs is a map of presheaves",
			"site_sheaf_map( "+
				"    R,C,«godementTerm»(n+1),«godementRestriction»(n+1),«subtreeGermModule»,«subtreeRestriction»,«readSubtrees»)",
			By(h[0], h[1], h[2], comp))
		familyMap := b.Have(
			"the lower coface induces a map between germ family presheaves",
			"site_sheaf_map( "+
				"    R,C,«subtreeGermModule»,«subtreeRestriction»,«nextFamilies»,«nextFamilyRes»,«mapFamily»)",
			By(
				h[0],
				h[1],
				presheaves,
				h[4],
				At(godement_germ_families.GodementFamiliesMap, R, C, J, X, P, a, S, s, T, t, lowerFace)))
		combined := b.Have(
			"read the subtree germs and apply the lower coface to them",
			"site_sheaf_map( "+
				"    R,C,«godementTerm»(n+1),«godementRestriction»(n+1),«nextFamilies»,«nextFamilyRes»,«throughFamilies»)",
			By(
				cat,
				readMap,
				familyMap,
				At(site.SiteSheafMapCompose, R, C, T, t, L, r, L1, r1, read, mapFamily)))
		comparison := b.Conjuncts(
			b.Simplified(
				GroupPremises(h[0], h[1], h[2], comp),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(carrier.SingleEntry)),
			"the successor comparison is an isomorphism",
			"the comparison is natural",
			"the comparison reads representatives")
		value := b.Have(
			"on representatives the shifted insertion is the image of the lower coface on each stalk",
			Statement{
				Binders: "∀U:A. ∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"τ ∈ «godementTrees»(n + 1, U)",
				},
				Conclusion: "«rootFamily»(n + 1, U, godement_coface(U, j + 1, τ)) = " +
					"«throughFamilies»(U, «godementClass»(n + 1, U, τ))",
			},
			Derive(func(c *Argument) {
				U, tau := c.FixAs[A]("U"), c.FixAs[germTree]("τ")
				in := c.Assume()
				reading := c.Simplified(GroupPremises(in, comparison[2].At(U, tau)))
				reads := c.Conjuncts(
					reading,
					"the represented class is a section",
					"its family is the one read from the tree")[1]
				c.Show(
					"replace the input class by its germ family and shift the coface insertion",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
					By(
						in,
						h[1],
						presheaves,
						h[4],
						h[5],
						reads,
						At(GodementShiftCofaceGerms, R, C, J, X, P, a, F, res, n, j, U, tau)))
			}))
		bound := b.Have(
			"the shifted coface index is in range",
			"j+1≤n+1+1",
			ByArith(h[3]))
		goal := At(GodementCofaceViaGerms, R,
			C,
			J,
			X,
			P,
			a,
			F,
			res,
			next,
			shift,
			b.TermAs[Fun2[A, treeClass, subtreeFamily]]("«throughFamilies»"))
		flat := b.Have(
			"the same formula expressed through the flattened tree",
			Statement{
				Binders: "∀U:A. ∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"U ∈ C.objects",
					"τ ∈ «godementTrees»(n + 1, U)",
				},
				Conclusion: "«flatGerms»(n + 1, U, godement_coface(U, j + 1, τ)) = " +
					"«throughFamilies»(U, «godementClass»(n + 1, U, τ))",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				tau := c.FixAs[germTree]("τ")
				in := c.Assume()
				form := c.Have(
					"the flattened first lift reads the neighbourhood, lift and subtree",
					"«flatGerms»(n+1,U,godement_coface(U,j+1,τ))=«rootFamily»(n+1,U,godement_coface(U,j+1,τ))",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)),
					Basic())
				c.Show(
					"read the shifted insertion through the germ family map",
					Simp(Fwd(form)),
					By(in, value.At(U, tau)))
			}))
		laws := b.Conjuncts(
			b.Simplified(GroupPremises(h[0], h[1], h[2], bound, combined, flat, goal)),
			"the shifted coface is a presheaf map",
			"the class is given by the chosen coface tree",
			"the map through the germ families")
		b.Show(
			"the shifted coface is the natural linear map induced through the germ comparison",
			By(laws[0], laws[1]))
	}),
})}
