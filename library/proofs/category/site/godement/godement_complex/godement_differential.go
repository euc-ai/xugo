// The differential of the Godement resolution and its complex of sections.
// The differential of degree n is the alternating sum of the cofaces on
// classes, linear over each object (GodementDifferentialValues), a map of
// presheaves of modules (godementDifferentialIsSheafMap) natural in the
// restrictions (godementDifferentialOnRestriction, GodementDifferentialRestriction).
// Over each object the families of classes supported in one degree form a
// cochain complex, cochain_complex's supported complex of the cofaces
// (GodementComplexes), read coordinate by coordinate in GodementCochainCoordinates.

package godement_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementDifferentialValues — over an object U the differential of degree n is linear and is the
// alternating sum of the cofaces of degree n.
var GodementDifferentialValues = godementDifferentialValuesThm{family.Add(registry.ProofEntry{
	Name: "GodementDifferentialValues",
	Key:  "prop_ac10692ea842e3f",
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
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
		},
		Conclusion: "module_homomorphism( " +
			"    R,«godementTerm»(n,U),«godementTerm»(n+1,U),«godementDifferential»(n,U)) ∧ " +
			"(∀γ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    γ∈«godementTerm»(n,U).carrier ⇒ «godementDifferential»(n,U,γ)=«classSum»(n,U,γ))",
		Abbrev: Abbrev{
			{Name: "classSum", Text: "λk:num. λV:A. λγ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    module_sum( " +
				"        «godementTerm»(k+1,V).add,«godementTerm»(k+1,V).zero,0..k+1,λi:num. «godementTerm»(k+1,V).smul(alternating_sign(R.one,R.neg, i),«classCoface»(k,i,V,γ)))"},
			{Name: "treeSum", Text: "λV:A. λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    module_sum( " +
				"        «godementTerm»(n+1,V).add,«godementTerm»(n+1,V).zero,0..n+1,λi:num. «godementTerm»(n+1,V).smul(alternating_sign(R.one,R.neg, i),«godementClass»(n+1,V,godement_coface(V,i,τ))))"},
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
		coverage, points, presheaf, object Fact,
	) {
		cofaces := At(GodementCofaces, R, C, J, X, P, a, F, res, n)
		repLaw := At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n, U)
		indices := b.TermAs[Set[Nat]]("0..n+1")
		finite := b.Have(
			"the coface indices form a finite interval",
			"finite(0..n+1)",
			By(num_segment.Finite.At(b.TermAs[Nat]("0"), b.TermAs[Nat]("n+1"))))
		inRange := b.Have(
			"membership in the coface index interval is the bound on the index",
			"∀i:num. i∈(0..n+1) ⇔ i≤n+1",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Show(
					"read the interval membership theorem",
					By(num_segment.MembershipFromZero.At(i, b.TermAs[Nat]("n+1"))))
			}))
		allMaps := b.Have(
			"each admissible coface is linear at the object",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i ∈ 0 .. n + 1",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «godementTerm»(n, U), " +
					"    «godementTerm»(n + 1, U), " +
					"    «classCoface»(n, i, U))",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				in := c.Assume()
				ofPresheaves := c.Have(
					"the coface is a map of presheaves",
					"site_sheaf_map( "+
						"    R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«classCoface»( "+
						"        n,i))",
					By(coverage, points, presheaf, in, inRange.At(i), cofaces.At(i)))
				c.Show(
					"its component is a module homomorphism",
					By(object, c.Unfolded(ofPresheaves, site.SiteSheafMapDef)))
			}))
		zeroBound := b.Have(
			"zero is below the bound",
			"0≤n+1",
			ByArith())
		zeroIn := b.Have(
			"the index zero belongs to the interval",
			"0∈(0..n+1)",
			By(zeroBound, inRange.At(b.TermAs[Nat]("0"))))
		zeroMap := b.Have(
			"the first coface is linear at this object",
			"module_homomorphism(R,«godementTerm»(n,U),«godementTerm»(n+1,U),«classCoface»(n,0,U))",
			By(zeroIn, allMaps.At(b.TermAs[Nat]("0"))))
		S, T :=
			b.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n,U)"),
			b.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n+1,U)")
		source := b.Have(
			"the term in degree n is a module",
			"module_on(R,«godementTerm»(n,U))",
			By(module_homomorphism.HomSource.Read(zeroMap)))
		target := b.Have(
			"the term in degree n plus one is a module",
			"module_on(R,«godementTerm»(n+1,U))",
			By(module_homomorphism.HomTarget.Read(zeroMap)))
		signs := b.Have(
			"each alternating coefficient is a scalar",
			"∀i:num. alternating_sign(R.one,R.neg, i)∈R.carrier",
			By(comm_ring.AlternatingSignIn.Read(module.RingOn.Read(target))))
		linear := b.Have(
			"the alternating sum of the class coface maps is linear",
			"module_homomorphism(R,«godementTerm»(n,U),«godementTerm»(n+1,U),«classSum»(n,U))",
			By(
				source,
				target,
				finite,
				allMaps,
				signs,
				At(module_homomorphism.HomFiniteCombination, R,
					S,
					T,
					indices,
					b.TermAs[Fun[Nat, B]]("alternating_sign(R.one,R.neg)"),
					b.TermAs[Fun2[Nat, treeClass, treeClass]]("λi:num. «classCoface»(n,i,U)"))))
		constantImage := b.Have(
			"the image of a nonempty set under a constant value is a singleton",
			Statement{
				Binders: "∀G:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"∀f:((prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
					"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
					"∀s:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"∃w:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). w ∈ G",
					"∀w:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). w ∈ G ⇒ f(w) = s",
				},
				Conclusion: "{f(w):set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) | " +
					"    w:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
					"    w ∈ G} = " +
					"{s}",
			},
			Derive(func(c *Argument) {
				c.FixAs[treeClass]("G")
				c.FixAs[Fun[germTree, treeClass]]("f")
				c.FixAs[treeClass]("s")
				c.Show(
					"the set contains exactly the common value",
					BySets(c.Assume()))
			}))
		reads := b.Have(
			"the differential equals the alternating class coface sum on the carrier",
			Statement{
				Binders: "∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"γ ∈ «godementTerm»(n, U).carrier",
				},
				Conclusion: "«godementDifferential»(n, U, γ) = «classSum»(n, U, γ)",
			},
			Derive(func(c *Argument) {
				gamma := c.FixAs[treeClass]("γ")
				in := c.Assume()
				representative := c.Have(
					"the input class has a representative",
					"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). τ∈γ",
					By(coverage, points, presheaf, object, in, repLaw))
				all := c.Have(
					"every representative gives the same alternating sum of coface classes",
					"∀w:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). w∈γ ⇒ «treeSum»(U,w)=«classSum»(n,U,γ)",
					Derive(func(d *Argument) {
						w := d.FixAs[germTree]("w")
						member := d.Assume()
						data := d.Have(
							"the member is a valid representative of the given class",
							"w∈«godementTrees»(n,U) ∧ γ=«godementClass»(n,U,w)",
							By(coverage, points, presheaf, object, in, member, repLaw))
						terms := d.Have(
							"the summands of the two sums are equal on the index interval",
							Statement{
								Binders: "∀i:num.",
								Hypotheses: []string{
									"i ∈ 0 .. n + 1",
								},
								Conclusion: "«godementTerm»(n + 1, U).smul(alternating_sign(R.one,R.neg, i), " +
									"    «godementClass»(n + 1, U, godement_coface(U, i, w))) = " +
									"«godementTerm»(n + 1, U).smul(alternating_sign(R.one,R.neg, i), «classCoface»(n, i, U, γ))",
							},
							Derive(func(e *Argument) {
								i := e.FixAs[Nat]("i")
								in := e.Assume()
								law := e.Have(
									"the coface is given by the class of the coface representative",
									"«cofaceOnTrees»(n,i)",
									By(coverage, points, presheaf, in, inRange.At(i), cofaces.At(i)))
								facts := e.Conjuncts(
									data,
									"the tree is valid",
									"it generates the input class")
								face := e.Have(
									"the coface class is the value of the class coface map",
									"«godementClass»(n+1,U,godement_coface(U,i,w))=«classCoface»(n,i,U,γ)",
									Simp(Fwd(facts[1])),
									By(object, facts[0], law.At(U, w)))
								e.Show(
									"scale the common coface class by the same sign",
									face.CongrArg(
										e.Term(
											"λδ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
												"    «godementTerm»(n+1,U).smul(alternating_sign(R.one,R.neg, i),δ)")),
									Basic())
							}))
						d.Show(
							"termwise equality gives equality of the alternating sums",
							By(
								terms,
								finite_sum.ModuleSumCongruence.At(
									d.TermAs[Op[treeClass]]("«godementTerm»(n+1,U).add"),
									d.TermAs[treeClass]("«godementTerm»(n+1,U).zero"),
									indices,
									d.TermAs[Fun[Nat, treeClass]](
										"λi:num. "+
											"    «godementTerm»(n+1,U).smul(alternating_sign(R.one,R.neg, i),«godementClass»( "+
											"            n+1,U,godement_coface(U,i,w)))"),
									d.TermAs[Fun[Nat, treeClass]](
										"λi:num. «godementTerm»(n+1,U).smul(alternating_sign(R.one,R.neg, i),«classCoface»(n,i,U,γ))"))))
					}))
				single := c.Have(
					"the set of representative sums is a singleton",
					"{«treeSum»(U,w):set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | w:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | w∈γ}={ "+
						"    «classSum»(n,U,γ)}",
					By(
						representative,
						all,
						constantImage.At(
							gamma,
							c.TermAs[Fun[germTree, treeClass]]("«treeSum»(U)"),
							c.TermAs[treeClass]("«classSum»(n,U,γ)"))))
				c.Show(
					"the union of this singleton returns the alternating class sum",
					Simp(Fwd(GodementDifferentialDef), Fwd(single)),
					By(set_algebra.UnionsSing.At(c.TermAs[treeClass]("«classSum»(n,U,γ)"))))
			}))
		b.Show(
			"the differential is linear and is computed by the alternating coface sum",
			By(
				linear,
				reads,
				module_homomorphism.HomCongruence.At(
					R,
					S,
					T,
					b.TermAs[Fun[treeClass, treeClass]]("«classSum»(n,U)"),
					b.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(n,U)"))))
	}),
})}

// godementDifferentialIsSheafMap — the differential of each degree is a map of presheaves of
// modules from the term of degree n to the term of degree n + 1.
var godementDifferentialIsSheafMap = godementDifferentialIsSheafMapThm{family.Add(registry.ProofEntry{
	Name: "godementDifferentialIsSheafMap",
	Key:  "prop_17bc1996a4de8512",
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
			"    R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«godementDifferential»( " +
			"        n))",
		Abbrev: Abbrev{
			{Name: "classSum", Text: "λk:num. λV:A. λγ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    module_sum( " +
				"        «godementTerm»(k+1,V).add,«godementTerm»(k+1,V).zero,0..k+1,λi:num. «godementTerm»(k+1,V).smul(alternating_sign(R.one,R.neg, i),«classCoface»(k,i,V,γ)))"},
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
		coverage, points, presheaf Fact,
	) {
		cat := b.Have(
			"the site has its underlying category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		next := b.TermAs[Nat]("n+1")
		levels := At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res)
		differential := At(GodementDifferentialValues, R, C, J, X, P, a, F, res, n)
		cofaces := At(GodementCofaces, R, C, J, X, P, a, F, res, n)
		sourceModules, targetModules :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)"),
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n+1)")
		s, t :=
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n+1)")
		presheaves := b.Have(
			"successive terms are module presheaves",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n)) ∧ "+
				"module_site_presheaf(R,C,«godementTerm»(n+1),«godementRestriction»(n+1))",
			By(
				coverage,
				points,
				presheaf,
				levels.At(n),
				levels.At(next),
				site.ModuleSiteSheafDef.At(R, C, J, sourceModules, s),
				site.ModuleSiteSheafDef.At(R, C, J, targetModules, t)))
		indices := b.TermAs[Set[Nat]]("0..n+1")
		finite := b.Have(
			"the coface indices form a finite interval",
			"finite(0..n+1)",
			By(num_segment.Finite.At(b.TermAs[Nat]("0"), next)))
		ring := b.Have(
			"the scalar ring is commutative",
			"comm_ring_on(R)",
			By(presheaf, site.ModuleSitePresheafDef.At(R, C, F, res)))
		signs := b.Have(
			"the alternating signs are scalars",
			"∀i:num. alternating_sign(R.one,R.neg, i)∈R.carrier",
			By(comm_ring.AlternatingSignIn.Read(ring)))
		b.Show(
			"the alternating differential is a natural linear map",
			Simp(Fwd(site.SiteSheafMapDef)),
			SplitConj(
				Case(
					"its components are linear",
					Derive(func(c *Argument) {
						U := c.FixAs[A]("U")
						c.Show(
							"apply the alternating differential formula at this object",
							By(coverage, points, presheaf, c.Assume(), differential.At(U)))
					})),
				Case(
					"it commutes with a restriction",
					Derive(func(c *Argument) {
						f, gamma := c.FixAs[M]("f"), c.FixAs[treeClass]("γ")
						in := c.Conjuncts(
							c.Assume(),
							"the morphism",
							"the vector at the target")
						U, V := c.TermAs[A]("C.target(f)"), c.TermAs[A]("C.source(f)")
						ends := c.Have(
							"the morphism has object endpoints",
							"C.target(f)∈C.objects ∧ C.source(f)∈C.objects",
							By(in[0], category.MorphismEnds.Read(cat).AsFact().At(f)))
						linear := c.Have(
							"both restrictions are module homomorphisms",
							"module_homomorphism( "+
								"    R,«godementTerm»(n,C.target(f)),«godementTerm»(n,C.source(f)),«godementRestriction»(n,f)) ∧ "+
								"module_homomorphism( "+
								"    R,«godementTerm»(n+1,C.target(f)),«godementTerm»(n+1,C.source(f)),«godementRestriction»( "+
								"        n+1,f))",
							By(
								in[0],
								presheaves,
								site.ModuleSitePresheafDef.At(R, C, sourceModules, s),
								site.ModuleSitePresheafDef.At(R, C, targetModules, t)))
						restrictions := c.Conjuncts(
							linear,
							"restriction in degree n",
							"restriction in degree n plus one")
						base := c.TermAs[treeClass]("«godementRestriction»(n,f,γ)")
						baseIn := c.Have(
							"the restricted input is a source vector",
							"«godementRestriction»(n,f,γ)∈«godementTerm»(n,C.source(f)).carrier",
							By(in[1], module_homomorphism.HomIn.Read(restrictions[0]).AsFact().At(gamma)))
						atTarget := c.Have(
							"the differential at the target is its alternating sum",
							Statement{
								Binders:    "∀δ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{"δ ∈ «godementTerm»(n, C.target(f)).carrier"},
								Conclusion: "«godementDifferential»(n, C.target(f), δ) = «classSum»(n, C.target(f), δ)",
							},
							By(coverage, points, presheaf, ends, differential.At(U)))
						atSource := c.Have(
							"the differential at the source is its alternating sum",
							Statement{
								Binders:    "∀δ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{"δ ∈ «godementTerm»(n, C.source(f)).carrier"},
								Conclusion: "«godementDifferential»(n, C.source(f), δ) = «classSum»(n, C.source(f), δ)",
							},
							By(coverage, points, presheaf, ends, differential.At(V)))
						cofaceMapAt := func(e *Argument, i *Expr[Nat], in Fact) []Fact {
							bound := e.Have(
								"the coface index lies within the degree",
								"i≤n+1",
								By(in, num_segment.MembershipFromZero.At(i, next)))
							mapFact := e.Have(
								"the coface of this index is a natural linear map",
								"site_sheaf_map( "+
									"    R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«classCoface»( "+
									"        n,i))",
								By(coverage, points, presheaf, bound, cofaces.At(i)))
							return e.Conjuncts(
								e.Unfolded(mapFact, site.SiteSheafMapDef),
								"the coface components are linear",
								"the component maps are natural")
						}
						terms := c.Have(
							"each coface of the input is a vector at the target",
							"∀i:num. i∈(0..n+1) ⇒ «classCoface»(n,i,C.target(f),γ)∈«godementTerm»(n+1,C.target(f)).carrier",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								laws := cofaceMapAt(d, i, d.Assume())
								lin := d.Have(
									"the selected coface is linear at the target",
									"module_homomorphism( "+
										"    R,«godementTerm»(n,C.target(f)),«godementTerm»(n+1,C.target(f)),«classCoface»(n,i,C.target( "+
										"            f)))",
									By(ends, laws[0].At(U)))
								d.Show(
									"the coface value is in the target carrier",
									By(in[1], module_homomorphism.HomIn.Read(lin).AsFact().At(gamma)))
							}))
						termwise := c.Have(
							"the restricted cofaces equal the cofaces of the restricted class",
							Statement{
								Binders: "∀i:num.",
								Hypotheses: []string{
									"i ∈ 0 .. n + 1",
								},
								Conclusion: "«godementTerm»(n + 1, C.source(f)).smul(alternating_sign(R.one,R.neg, i), " +
									"    «godementRestriction»(n + 1, f, «classCoface»(n, i, C.target(f), γ))) = " +
									"«godementTerm»(n + 1, C.source(f)).smul(alternating_sign(R.one,R.neg, i), " +
									"    «classCoface»(n, i, C.source(f), «godementRestriction»(n, f, γ)))",
							},
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								laws := cofaceMapAt(d, i, d.Assume())
								d.Show(
									"coface naturality fixes each signed summand",
									By(in[0], in[1], laws[1].At(f, gamma)))
							}))
						preserve := module_homomorphism.HomCombination.At(
							R,
							c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n+1,C.target(f))"),
							c.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n+1,C.source(f))"),
							c.TermAs[Fun[treeClass, treeClass]]("«godementRestriction»(n+1,f)"),
							indices,
							c.TermAs[Fun[Nat, B]]("alternating_sign(R.one,R.neg)"),
							c.TermAs[Fun[Nat, treeClass]]("λi:num. «classCoface»(n,i,C.target(f),γ)"))
						match := finite_sum.ModuleSumCongruence.At(
							c.TermAs[Op[treeClass]]("«godementTerm»(n+1,C.source(f)).add"),
							c.TermAs[treeClass]("«godementTerm»(n+1,C.source(f)).zero"),
							indices,
							c.TermAs[Fun[Nat, treeClass]](
								"λi:num. "+
									"    «godementTerm»(n+1,C.source(f)).smul( "+
									"        alternating_sign(R.one,R.neg, i),«godementRestriction»(n+1,f,«classCoface»( "+
									"                n,i,C.target(f),γ)))"),
							c.TermAs[Fun[Nat, treeClass]](
								"λi:num. "+
									"    «godementTerm»(n+1,C.source(f)).smul(alternating_sign(R.one,R.neg, i),«classCoface»( "+
									"            n,i,C.source(f),«godementRestriction»(n,f,γ)))"))
						c.Show(
							"linearity moves each restriction through the coface sum",
							By(
								in[1],
								baseIn,
								atTarget.At(gamma),
								atSource.At(base),
								restrictions[1],
								finite,
								signs,
								terms,
								termwise,
								preserve,
								match))
					})),
			))
	}),
})}

// godementDifferentialOnRestriction — the differential of degree n commutes with restriction
// along an arrow f, given the restriction and combination laws of the classes of degree n.
var godementDifferentialOnRestriction = godementDifferentialOnRestrictionThm{family.Add(registry.ProofEntry{
	Name: "godementDifferentialOnRestriction", Key: "prop_56836870c3d65332",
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
			"∀f:M. " +
			"∀γ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n))",
			"∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈godement_trees(C,X,P,F,n,C.target(f)) ⇒ " +
				"    «godementRestriction»(n, f,«godementClass»(n, C.target(f),t))=«godementClass»(n, " +
				"        C.source(f),godement_tree_pull(a,f,t))",
			"∀V:A. ∀u' v':B. ∀s' t' r':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u'∈R.carrier ∧ " +
				"    v'∈R.carrier ∧ " +
				"    s'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    t'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    r'∈godement_trees(C,X,P,F,n,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,n,V,u',s',v',t',r') ⇔ " +
				"        «godementClass»(n, V,r')=«godementTerm»(n, V).add( " +
				"            «godementTerm»(n, V).smul(u',«godementClass»(n, V,s')),«godementTerm»(n, V).smul( " +
				"                v',«godementClass»(n, V,t'))))",
			"f∈C.morphisms",
			"τ∈godement_trees(C,X,P,F,n,C.target(f))",
			"τ∈γ",
			"godement_tree_pull(a,f,τ)∈«godementRestriction»(n, f,γ)",
			"«godementDifferential»(n, C.target(f),γ)∈«godementTerm»(n + 1, C.target(f)).carrier",
			"«godementDifferential»(n, C.source(f),«godementRestriction»(n, f,γ))∈«godementTerm»(n + 1, " +
				"    C.source(f)).carrier",
			"module_homomorphism( " +
				"    R,«godementTerm»(n + 1, C.target(f)),«godementTerm»(n + 1, C.source(f)),«godementRestriction»( " +
				"        n + 1, f))",
			"∀W:A. ∀s t:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    W∈C.objects ∧ " +
				"    s∈«godementTerm»(n + 1, W).carrier ∧ " +
				"    t∈«godementTerm»(n + 1, W).carrier ∧ " +
				"    s⊆t ⇒ " +
				"    s=t",
			"∀j:num. " +
				"    j∈«range» ⇒ " +
				"    «coface»(C.target(f),j,τ)∈«godementTerm»(n + 1, C.target(f)).carrier ∧ " +
				"    «coface»(C.source(f),j,godement_tree_pull(a,f,τ))∈«godementTerm»(n + 1, C.source(f)).carrier",
			"∀j:num. j∈«range» ⇒ godement_coface(C.target(f),j,τ)∈«godementTrees»(n + 1, C.target(f))",
			"∀g:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    g∈C.morphisms ∧ t∈«godementTrees»(n + 1, C.target(g)) ⇒ " +
				"    «godementRestriction»(n + 1, g,«godementClass»(n + 1, C.target(g),t))=«godementClass»( " +
				"        n + 1, C.source(g),godement_tree_pull(a,g,t))",
		},
		Conclusion: "«godementDifferential»(n, C.source(f),«godementRestriction»(n, f,γ))=«godementRestriction»( " +
			"    n + 1, f,«godementDifferential»(n, C.target(f),γ))",
		Abbrev: Abbrev{
			{Name: "coface", Text: "λW:A. λj:num. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_class(R,C,X,P,a,F,res,n+1,W,godement_coface(W,j,t))"},
			{Name: "range", Text: "0 .. n+1"},
			{Name: "sign", Text: "λj:num. alternating_sign(R.one,R.neg,j)"},
			{Name: "signed", Text: "λW:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λj:num. " +
				"    «godementTerm»(n + 1, W).smul(«sign»(j),«coface»(W,j,t))"},
			{Name: "sum", Text: "λW:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    module_sum(«godementTerm»(n + 1, W).add,«godementTerm»(n + 1, W).zero,«range»,«signed»(W,t))"},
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
		f *Expr[M],
		γ *Expr[treeClass],
		τ *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the lower module presheaf",
			"restriction in the lower degree on classes",
			"the lower combination law",
			"f is a morphism",
			"the chosen tree is valid",
			"the tree represents gamma",
			"the pulled tree represents the pulled class",
			"the target differential belongs to the successor term",
			"the source differential belongs to the successor term",
			"restriction after the differential is linear",
			"successor classes cannot contain each other strictly",
			"the coface classes belong to the successor terms",
			"the coface trees are valid",
			"restriction in the successor degree on classes")
		U, V := b.TermAs[A]("C.source(f)"), b.TermAs[A]("C.target(f)")
		MV, MU :=
			b.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n + 1, C.target(f))"),
			b.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n + 1, C.source(f))")
		rF := b.TermAs[Fun[treeClass, treeClass]]("«godementRestriction»(n + 1, f)")
		pulled := b.TermAs[germTree]("godement_tree_pull(a,f,τ)")
		pulledClass := b.TermAs[treeClass]("«godementRestriction»(n, f,γ)")
		indices := b.TermAs[Set[Nat]]("«range»")
		from := b.TermAs[Fun[Nat, treeClass]]("«signed»(C.target(f),τ)")
		to := b.TermAs[Fun[Nat, treeClass]]("«signed»(C.source(f),godement_tree_pull(a,f,τ))")
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		ends := b.Have(
			"both ends of f are objects",
			"C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
			By(h[5], category.MorphismEnds.Read(cat).AsFact().At(f)))
		sourceModule := module_homomorphism.HomSource.Read(h[11]).AsFact()
		targetModule := module_homomorphism.HomTarget.Read(h[11]).AsFact()
		dV := b.Have(
			"the differential at the target is the alternating sum over the chosen tree",
			"«godementDifferential»(n, C.target(f),γ)=«sum»(C.target(f),τ)",
			By(
				ends,
				h[7],
				h[9],
				sourceModule,
				h[12].At(V),
				h[13],
				At(GodementDifferentialRepresentative, R, C, J, X, P, a, F, res, n, V, γ, τ)))
		dU := b.Have(
			"the differential at the source is the alternating sum over the pulled tree",
			"«godementDifferential»(n, C.source(f),«godementRestriction»(n, f,γ))=«sum»( "+
				"    C.source(f),godement_tree_pull(a,f,τ))",
			By(
				ends,
				h[8],
				h[10],
				targetModule,
				h[12].At(U),
				h[13],
				At(GodementDifferentialRepresentative, R, C, J, X, P, a, F, res, n, U, pulledClass, pulled)))
		finite := b.Have(
			"the summation index interval is finite",
			"finite(«range»)",
			By(num_segment.Finite.At(b.TermAs[Nat]("0"), b.TermAs[Nat]("n+1"))))
		signs := b.Have(
			"each alternating sign is in the ring",
			"∀j:num. «sign»(j)∈R.carrier",
			By(comm_ring.AlternatingSignIn.Read(module.RingOn.Read(sourceModule))))
		summands := b.Have(
			"the signed coface summands at the target belong to the successor module",
			"∀j:num. j∈«range» ⇒ «signed»(C.target(f),τ,j)∈«godementTerm»(n + 1, C.target(f)).carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				in := c.Assume()
				c.Show(
					"scalar multiplication stays in the successor module",
					By(
						in,
						h[13].At(j),
						signs.At(j),
						module.SmulIn.Read(sourceModule).AsFact().At(
							c.TermAs[B]("«sign»(j)"), c.TermAs[treeClass]("«coface»(C.target(f),j,τ)"))))
			}))
		resSum := b.Have(
			"restriction of the target alternating sum is the sum of the restricted signed cofaces",
			"«godementRestriction»(n + 1, f,«sum»(C.target(f),τ))=module_sum( "+
				"    «godementTerm»(n + 1, C.source(f)).add,«godementTerm»(n + 1, C.source(f)).zero,«range»,λj:num. «godementRestriction»(n + 1, f,«signed»(C.target(f),τ,j)))",
			By(h[11], finite, summands, module_homomorphism.HomSum.At(R, MV, MU, rF, indices, from)))
		coface := b.Have(
			"restriction commutes with each signed coface",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ∈ «range»",
				},
				Conclusion: "«godementRestriction»(n + 1, f, «signed»(C.target(f), τ, j)) = " +
					"«signed»(C.source(f), godement_tree_pull(a, f, τ), j)",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				in := c.Assume()
				base := c.Have(
					"restriction commutes with this coface class",
					"«godementRestriction»(n + 1, f,«coface»(C.target(f),j,τ))=«coface»( "+
						"    C.source(f),j,godement_tree_pull(a,f,τ))",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						h[5],
						h[6],
						h[15],
						in,
						h[14].At(j),
						At(godementRestrictionOfCofaceClass, R, C, J, X, P, a, F, res, n, f, j, τ)))
				mul := module_homomorphism.HomSmul.Read(h[11]).AsFact().At(c.TermAs[B]("«sign»(j)"),
					c.TermAs[treeClass]("«coface»(C.target(f),j,τ)"))
				c.Show(
					"linearity moves the alternating sign past restriction",
					By(in, signs.At(j), h[13].At(j), base, mul))
			}))
		sums := b.Have(
			"restricting the alternating sum gives the alternating sum of the pullback",
			"«godementRestriction»(n + 1, f,«sum»(C.target(f),τ))=«sum»(C.source(f),godement_tree_pull(a,f,τ))",
			By(
				resSum,
				coface,
				finite_sum.ModuleSumCongruence.At(
					b.TermAs[Fun2[treeClass, treeClass, treeClass]]("«godementTerm»(n + 1, C.source(f)).add"),
					b.TermAs[treeClass]("«godementTerm»(n + 1, C.source(f)).zero"),
					indices,
					b.TermAs[Fun[Nat, treeClass]]("λj:num. «godementRestriction»(n + 1, f,«signed»(C.target(f),τ,j))"),
					to)))
		b.Show(
			"the chosen representatives compute both sides of naturality",
			By(dV, dU, sums))
	}),
})}

// godementDifferentialFromFibers — the differential commutes with restriction along f, read on
// classes as fibres of a value map that the restrictions carry along.
var godementDifferentialFromFibers = godementDifferentialFromFibersThm{family.Add(registry.ProofEntry{
	Name: "godementDifferentialFromFibers", Key: "prop_e207c279355b34d2",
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
			"∀f:M. " +
			"∀γ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈godement_trees(C,X,P,F,n,C.target(f)) ⇒ " +
				"    «godementRestriction»(n, f,«godementClass»(n, C.target(f),t))=«godementClass»(n, " +
				"        C.source(f),godement_tree_pull(a,f,t))",
			"∀V:A. ∀u' v':B. ∀s' t' r':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u'∈R.carrier ∧ " +
				"    v'∈R.carrier ∧ " +
				"    s'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    t'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    r'∈godement_trees(C,X,P,F,n,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,n,V,u',s',v',t',r') ⇔ " +
				"        «godementClass»(n, V,r')=«godementTerm»(n, V).add( " +
				"            «godementTerm»(n, V).smul(u',«godementClass»(n, V,s')),«godementTerm»(n, V).smul( " +
				"                v',«godementClass»(n, V,t'))))",
			"f∈C.morphisms",
			"γ∈«godementTerm»(n, C.target(f)).carrier",
			"∀W:A. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    W∈C.objects ∧ t∈godement_trees(C,X,P,F,n,W) ⇒ t∈«godementClass»(n, W,t)",
			"∀W:A. ∀s t:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    W∈C.objects ∧ " +
				"    s∈«godementTerm»(n + 1, W).carrier ∧ " +
				"    t∈«godementTerm»(n + 1, W).carrier ∧ " +
				"    s⊆t ⇒ " +
				"    s=t",
			"∀W:A. ∀j:num. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    W∈C.objects ∧ j∈«range» ∧ t∈godement_trees(C,X,P,F,n,W) ⇒ " +
				"    godement_coface(W,j,t)∈«godementTrees»(n + 1, W)",
			"∀g:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    g∈C.morphisms ∧ t∈«godementTrees»(n + 1, C.target(g)) ⇒ " +
				"    «godementRestriction»(n + 1, g,«godementClass»(n + 1, C.target(g),t))=«godementClass»( " +
				"        n + 1, C.source(g),godement_tree_pull(a,g,t))",
		},
		Conclusion: "«godementDifferential»(n, C.source(f),«godementRestriction»(n, f,γ))=«godementRestriction»( " +
			"    n + 1, f,«godementDifferential»(n, C.target(f),γ))",
		Abbrev: Abbrev{
			{Name: "coface", Text: "λW:A. λj:num. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_class(R,C,X,P,a,F,res,n+1,W,godement_coface(W,j,t))"},
			{Name: "range", Text: "0 .. n+1"},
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
		f *Expr[M],
		γ *Expr[treeClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the module presheaf",
			"the lower representative restriction law",
			"the lower representative combination law",
			"f is a morphism",
			"gamma belongs to the target term",
			"each valid tree belongs to its class",
			"successor classes do not strictly contain each other",
			"all the coface trees are valid",
			"the next representative restriction law")
		U, V := b.TermAs[A]("C.source(f)"), b.TermAs[A]("C.target(f)")
		next := b.TermAs[Nat]("n+1")
		cat := b.Have(
			"the coverage gives a category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		ends := b.Have(
			"the source and target of f are objects",
			"C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
			By(h[5], category.MorphismEnds.Read(cat).AsFact().At(f)))
		Fn := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)")
		Fnext := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n + 1)")
		rn := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)")
		rnext := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n + 1)")
		presheaf := b.Have(
			"both terms are module presheaves",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n)) ∧ "+
				"module_site_presheaf(R,C,«godementTerm»(n + 1),«godementRestriction»(n + 1))",
			By(
				h[0],
				h[1],
				h[2],
				At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, n),
				At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, next),
				site.ModuleSiteSheafDef.At(R, C, J, Fn, rn),
				site.ModuleSiteSheafDef.At(R, C, J, Fnext, rnext)))
		complexes := b.Have(
			"the source and target sections form Godement cochain complexes",
			"cochain_complex(R,godement_complex(R,C,X,P,a,F,res,C.source(f))) ∧ "+
				"cochain_complex(R,godement_complex(R,C,X,P,a,F,res,C.target(f)))",
			By(
				h[0],
				h[1],
				h[2],
				ends,
				At(GodementComplexes, R, C, J, X, P, a, F, res, U),
				At(GodementComplexes, R, C, J, X, P, a, F, res, V)))
		restrictions := b.Conjuncts(
			b.Have(
				"restriction acts linearly in the two consecutive degrees",
				"module_homomorphism( "+
					"    R,«godementTerm»(n, C.target(f)),«godementTerm»(n, C.source(f)),«godementRestriction»(n, "+
					"        f)) ∧ "+
					"module_homomorphism( "+
					"    R,«godementTerm»(n + 1, C.target(f)),«godementTerm»(n + 1, C.source(f)),«godementRestriction»( "+
					"        n + 1, f))",
				By(presheaf, h[5], site.ModuleSitePresheafDef)),
			"restriction is linear in the lower degree",
			"restriction is linear in the next degree")
		τ, rep := b.ObtainAs[germTree](
			"choose a representative of gamma",
			"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    τ∈godement_trees(C,X,P,F,n,C.target(f)) ∧ «godementClass»(n, C.target(f),τ)=γ",
			By(h[6], At(godement_trees.GodementClassCarrier, R, C, X, P, a, F, res, n, V, γ)))
		included := b.Have(
			"the chosen tree belongs to gamma",
			"τ∈γ",
			By(Normalized, ends, rep, h[7].At(V, τ)))
		pulled := b.TermAs[germTree]("godement_tree_pull(a,f,τ)")
		pulledClass := b.TermAs[treeClass]("«godementRestriction»(n, f,γ)")
		pulledValid := b.Have(
			"the pulled tree is valid at the source",
			"godement_tree_pull(a,f,τ)∈godement_trees(C,X,P,F,n,C.source(f))",
			By(cat, h[1], h[5], rep, At(godement_trees.GodementPullTrees, C, J, X, P, a, F, n, f, τ)))
		includedPulled := b.Have(
			"the pulled tree belongs to the restricted class",
			"godement_tree_pull(a,f,τ)∈«godementRestriction»(n, f,γ)",
			By(ends, h[5], rep, pulledValid, h[3].At(f, τ), h[7].At(U, pulled)))
		inS := b.Have(
			"the restricted class belongs to the term at the source",
			"«godementRestriction»(n, f,γ)∈«godementTerm»(n, C.source(f)).carrier",
			By(h[6], module_homomorphism.HomIn.Read(restrictions[0])))
		differentials := b.Have(
			"the two differentials belong to the respective successor terms",
			"«godementDifferential»(n, C.target(f),γ)∈«godementTerm»(n + 1, C.target(f)).carrier ∧ "+
				"«godementDifferential»(n, C.source(f),«godementRestriction»(n, f,γ))∈«godementTerm»(n + 1, "+
				"    C.source(f)).carrier",
			By(
				complexes,
				h[6],
				inS,
				At(GodementDifferentialClassIn, R, C, X, P, a, F, res, n, V, γ),
				At(GodementDifferentialClassIn, R, C, X, P, a, F, res, n, U, pulledClass)))
		validCofaces := b.Have(
			"both trees have valid cofaces at every active index",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ∈ «range»",
				},
				Conclusion: "godement_coface(C.target(f), j, τ) ∈ «godementTrees»(n + 1, C.target(f)) ∧ " +
					"godement_coface(C.source(f), j, godement_tree_pull(a,f,τ)) ∈ «godementTrees»(n + 1, C.source(f))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Show(
					"apply the coface validity rule to the two valid trees",
					By(c.Assume(), ends, rep, pulledValid, h[9].At(V, j, τ), h[9].At(U, j, pulled)))
			}))
		cofaces := b.Have(
			"the classes of both coface trees belong to the appropriate successor modules",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ∈ «range»",
				},
				Conclusion: "«coface»(C.target(f), j, τ) ∈ «godementTerm»(n + 1, C.target(f)).carrier ∧ " +
					"«coface»(C.source(f), j, godement_tree_pull(a,f,τ)) ∈ «godementTerm»(n + 1, C.source(f)).carrier",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				in := c.Assume()
				data := c.Have(
					"each coface class has the displayed valid representative",
					"(∃s:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
						"    s∈«godementTrees»(n + 1, C.target(f)) ∧ "+
						"    «godementClass»(n + 1, C.target(f),s)=«coface»(C.target(f),j,τ)) ∧ "+
						"(∃s:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
						"    s∈«godementTrees»(n + 1, C.source(f)) ∧ "+
						"    «godementClass»(n + 1, C.source(f),s)=«coface»(C.source(f),j,godement_tree_pull(a,f,τ)))",
					SplitConjAll(
						Case(
							"the coface at the target is represented by its own tree",
							Derive(func(d *Argument) {
								d.Take(d.TermAs[germTree]("godement_coface(C.target(f),j,τ)"))
								d.Show(
									"use the valid target coface",
									By(in, validCofaces.At(j)))
							})),
						Case(
							"the coface at the source is represented by its own tree",
							Derive(func(d *Argument) {
								d.Take(d.TermAs[germTree]("godement_coface(C.source(f),j,godement_tree_pull(a,f,τ))"))
								d.Show(
									"use the valid source coface",
									By(in, validCofaces.At(j)))
							}))))
				carrier := At(godement_trees.GodementClassCarrier, R, C, X, P, a, F, res, next)
				c.Show(
					"both valid representatives supply classes",
					By(
						data,
						carrier.At(V, c.TermAs[treeClass]("«coface»(C.target(f),j,τ)")),
						carrier.At(U, c.TermAs[treeClass]("«coface»(C.source(f),j,godement_tree_pull(a,f,τ))"))))
			}))
		b.Show(
			"the signed sum of cofaces commutes with restriction",
			By(
				h[0],
				h[1],
				presheaf,
				h[3],
				h[4],
				h[5],
				rep,
				included,
				includedPulled,
				differentials,
				restrictions[1],
				h[8],
				cofaces,
				validCofaces,
				h[10],
				At(godementDifferentialOnRestriction, R, C, J, X, P, a, F, res, n, f, γ, τ)))
	}),
})}

// godementClassCarrierFibers — when the classes of degree n over U are the fibres of a value map,
// a tree lies in its own class and an inclusion between classes is an equality.
var godementClassCarrierFibers = godementClassCarrierFibersThm{family.Add(registry.ProofEntry{
	Name: "godementClassCarrierFibers", Key: "prop_803682f06a131c5a",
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
			"∀v:((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))→E).",
		Hypotheses: []string{
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    t∈«godementTrees»(n,U) ⇒ «godementClass»(n,U,t)=«carrierFiber»(n,U,t)",
		},
		Conclusion: "(∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    t∈«godementTrees»(n,U) ⇒ t∈«godementClass»(n,U,t)) ∧ " +
			"(∀s t:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    s∈«godementTerm»(n,U).carrier ∧ t∈«godementTerm»(n,U).carrier ∧ s⊆t ⇒ s=t)",
		Abbrev: Abbrev{
			{Name: "carrierFiber", Text: "λk:num. λW:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    {s:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | s∈«godementTrees»(k,W) ∧ v(s)=v(t)}"},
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
		v *Arrow[germTree, E],
		fibers Fact,
	) {
		V := b.TermAs[Set[germTree]]("«godementTrees»(n,U)")
		class := b.TermAs[Fun[germTree, treeClass]]("«godementClass»(n,U)")
		carry := b.Have(
			"the carrier is the image of the valid trees under the class map",
			"∀s:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    s∈«godementTerm»(n,U).carrier ⇔ s∈image(«godementClass»(n,U),«godementTrees»(n,U))",
			Simp(Fwd(set_basic.InImage)),
			By(At(godement_trees.GodementClassCarrier, R, C, X, P, a, F, res, n, U)))
		laws := At(godement_trees.GodementClassFiberLaws, V, class, v)
		contain := b.Have(
			"containment between classes in the image implies equality",
			Statement{
				Binders: "∀s t:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"s ∈ image(«godementClass»(n, U), «godementTrees»(n, U))",
					"t ∈ image(«godementClass»(n, U), «godementTrees»(n, U))",
					"s ⊆ t",
				},
				Conclusion: "s = t",
			},
			By(fibers, laws))
		b.Show(
			"each tree belongs to its own fiber and containment identifies carrier classes",
			SplitConj(
				Case(
					"a valid tree has its own family",
					Derive(func(c *Argument) {
						t := c.FixAs[germTree]("t")
						in := c.Assume()
						c.Show(
							"read the fiber as a set of representatives with the same value",
							BySets(in, fibers.At(t)))
					})),
				Case(
					"both carrier classes therefore lie in the image",
					By(carry, contain)),
			))
	}),
})}

// godementZeroClassReflexivity — a tree of degree 0 over an object lies in its own class.
var godementZeroClassReflexivity = godementZeroClassReflexivityThm{family.Add(registry.ProofEntry{
	Name: "godementZeroClassReflexivity", Key: "prop_63825dd0bfd362d2",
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
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"t∈«godementTrees»(0, U)",
		},
		Conclusion: "t∈«godementClass»(0, U, t)",
		Abbrev: Abbrev{
			{Name: "germFactors", Text: "λq:prod(I,Z). site_stalk(C,P(fst(q)),a(fst(q)),F,res)"},
			{Name: "leafGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. F(W).carrier,res, " +
				"        fst(τ(«singlePath»(q))),fst(snd(τ(«singlePath»(q)))),snd(snd(τ(«singlePath»(q)))))"},
			{Name: "treeGerms", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P, U),«leafGerm»(τ,q),«germFactors»(q).zero)"},
			{Name: "valueFiber", Text: "λs:(prod(I,Z)→set(prod(A,prod(Z,D)))). " +
				"    {τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈«godementTrees»(0, U) ∧ «treeGerms»(τ)=s}"},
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
		given Fact,
	) {
		fibers := b.Have(
			"each zero class is a fiber of the leaf germ family",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «godementTrees»(0, U)",
				},
				Conclusion: "«godementClass»(0, U, t) = «valueFiber»(«treeGerms»(t))",
			},
			By(given, At(godement_terms.GodementZeroClassValues, R, C, J, X, P, a, F, res, U)))
		zero := b.TermAs[Nat]("0")
		values := b.TermAs[Fun[germTree, germFamily]]("«treeGerms»")
		b.Show(
			"each valid tree belongs to its leaf germ fiber",
			By(fibers, At(godementClassCarrierFibers, R, C, X, P, a, F, res, zero, U, values)))
	}),
})}

// godementSuccessorClassLaws — given the restriction and combination laws in degree n, a tree of
// degree n + 1 lies in its own class and an inclusion between classes of degree n + 1 is an
// equality.
var godementSuccessorClassLaws = godementSuccessorClassLawsThm{family.Add(registry.ProofEntry{
	Name: "godementSuccessorClassLaws", Key: "prop_3310d3cdc8a08857",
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
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n))",
			"∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈godement_trees(C,X,P,F,n,C.target(f)) ⇒ " +
				"    «godementRestriction»(n, f,«godementClass»(n, C.target(f),t))=«godementClass»(n, " +
				"        C.source(f),godement_tree_pull(a,f,t))",
			"∀V:A. ∀u' v':B. ∀s' t' r':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u'∈R.carrier ∧ " +
				"    v'∈R.carrier ∧ " +
				"    s'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    t'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    r'∈godement_trees(C,X,P,F,n,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,n,V,u',s',v',t',r') ⇔ " +
				"        «godementClass»(n, V,r')=«godementTerm»(n, V).add( " +
				"            «godementTerm»(n, V).smul(u',«godementClass»(n, V,s')),«godementTerm»(n, V).smul( " +
				"                v',«godementClass»(n, V,t'))))",
			"U∈C.objects",
		},
		Conclusion: "(∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    t∈«godementTrees»(n + 1, U) ⇒ t∈«godementClass»(n + 1, U, t)) ∧ " +
			"(∀s t:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). s∈«carrier» ∧ t∈«carrier» ∧ s⊆t ⇒ s=t)",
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
			{Name: "carrier", Text: "godement_module(R,C,X,P,a,F,res,n+1,U).carrier"},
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
		given Fact,
	) {
		fibers := b.Have(
			"each successor class is a fiber of the subtree germ family",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «godementTrees»(n + 1, U)",
				},
				Conclusion: "«godementClass»(n + 1, U, t) = " +
					"{s:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
					"    s ∈ «godementTrees»(n + 1, U) ∧ «subtreeGerms»(U, s) = «subtreeGerms»(U, t)}",
			},
			By(given, At(godement_terms.GodementSuccessorIdentification, R, C, J, X, P, a, F, res, n, U)))
		next := b.TermAs[Nat]("n+1")
		values := b.TermAs[Fun[germTree, subtreeFamily]]("«subtreeGerms»(U)")
		b.Show(
			"apply the representative and containment laws for fibers",
			By(fibers, At(godementClassCarrierFibers, R, C, X, P, a, F, res, next, U, values)))
	}),
})}

// GodementDifferentialRestriction — the differential of the Godement resolution commutes with
// restriction: for an arrow f, the differential of the restriction of γ is the restriction of the
// differential of γ.
var GodementDifferentialRestriction = godementDifferentialRestrictionThm{family.Add(registry.ProofEntry{
	Name: "GodementDifferentialRestriction", Key: "prop_66b749ff5203b98a",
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
			"∀f:M. " +
			"∀γ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"f∈C.morphisms",
			"γ∈«godementTerm»(n, C.target(f)).carrier",
		},
		Conclusion: "«godementDifferential»(n, C.source(f),«godementRestriction»(n, f,γ))=«godementRestriction»( " +
			"    n + 1, f,«godementDifferential»(n, C.target(f),γ))",
		Abbrev: Abbrev{
			{Name: "range", Text: "0 .. n+1"},
			{Name: "lawRestrict", Text: "λk:num. ∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈«godementTrees»(k,C.target(f)) ⇒ " +
				"    «godementRestriction»(k,f,«godementClass»(k,C.target(f),t))=«godementClass»( " +
				"        k,C.source(f),godement_tree_pull(a,f,t))"},
			{Name: "lawCombine", Text: "λk:num. " +
				"∀V:A. " +
				"∀u v:B. " +
				"∀σ τ ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u∈R.carrier ∧ " +
				"    v∈R.carrier ∧ " +
				"    σ∈«godementTrees»(k,V) ∧ " +
				"    τ∈«godementTrees»(k,V) ∧ " +
				"    ρ∈«godementTrees»(k,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,k,V,u,σ,v,τ,ρ) ⇔ " +
				"        «godementClass»(k,V,ρ)=«godementTerm»(k,V).add( " +
				"            «godementTerm»(k,V).smul(u,«godementClass»(k,V,σ)),«godementTerm»(k,V).smul( " +
				"                v,«godementClass»(k,V,τ))))"},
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
		f *Expr[M],
		γ *Expr[treeClass],
		coverage, points, presheaf, arrow, sourceClass Fact,
	) {
		levels := At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res)
		lower := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)")
		lowerRes := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)")
		next := b.TermAs[Nat]("n+1")
		data := b.Have(
			"the preceding degree is a presheaf with representative restriction and combination",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n)) ∧ "+
				"(∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    f∈C.morphisms ∧ t∈godement_trees(C,X,P,F,n,C.target(f)) ⇒ "+
				"    «godementRestriction»(n, f,«godementClass»(n, C.target(f),t))=«godementClass»(n, "+
				"        C.source(f),godement_tree_pull(a,f,t))) ∧ "+
				"(∀V:A. ∀u' v':B. ∀s' t' r':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    V∈C.objects ∧ "+
				"    u'∈R.carrier ∧ "+
				"    v'∈R.carrier ∧ "+
				"    s'∈godement_trees(C,X,P,F,n,V) ∧ "+
				"    t'∈godement_trees(C,X,P,F,n,V) ∧ "+
				"    r'∈godement_trees(C,X,P,F,n,V) ⇒ "+
				"    (godement_combination(C,X,P,a,F,res,n,V,u',s',v',t',r') ⇔ "+
				"        «godementClass»(n, V,r')=«godementTerm»(n, V).add( "+
				"            «godementTerm»(n, V).smul(u',«godementClass»(n, V,s')),«godementTerm»(n, V).smul( "+
				"                v',«godementClass»(n, V,t')))))",
			By(coverage, points, presheaf, levels.At(n), site.ModuleSiteSheafDef.At(R, C, J, lower, lowerRes)))
		d := b.Conjuncts(
			data,
			"the preceding degree is a presheaf",
			"its restriction acts on representatives",
			"its linear combinations act on representatives")
		successor := b.Have(
			"restriction of successor classes reads the pulled representative",
			Statement{
				Binders: "∀g:M. ∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"g ∈ C.morphisms",
					"t ∈ «godementTrees»(n + 1, C.target(g))",
				},
				Conclusion: "«godementRestriction»(n + 1, g, «godementClass»(n + 1, C.target(g), t)) = " +
					"«godementClass»(n + 1, C.source(g), godement_tree_pull(a, g, t))",
			},
			By(coverage, points, presheaf, levels.At(next)))
		valid := b.Have(
			"each coface has a valid tree representative",
			Statement{
				Binders: "∀W:A. ∀j:num. ∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"W ∈ C.objects",
					"j ∈ «range»",
					"t ∈ «godementTrees»(n, W)",
				},
				Conclusion: "godement_coface(W, j, t) ∈ «godementTrees»(n + 1, W)",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				j := c.FixAs[Nat]("j")
				t := c.FixAs[germTree]("t")
				c.Show(
					"the coface insertion is valid at each index at most n plus one",
					By(
						c.Assume(),
						num_segment.MembershipFromZero.At(j, next),
						At(godement_trees.GodementCofaceTrees, C, X, P, F, W, n, j, t)))
			}))
		own := b.Have(
			"a valid tree belongs to its own class",
			Statement{
				Binders: "∀W:A. ∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"W ∈ C.objects",
					"t ∈ «godementTrees»(n, W)",
				},
				Conclusion: "t ∈ «godementClass»(n, W, t)",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				t := c.FixAs[germTree]("t")
				in := c.Assume()
				c.Cases(c.Term("n=0"))
				c.When(
					"the tree is in degree zero",
					func(e *Argument, zero Fact) {
						validZero := e.Have(
							"the tree is valid in degree zero",
							"t∈«godementTrees»(0,W)",
							By(Normalized, in, zero))
						e.Show(
							"the tree has its own leaf family",
							Simp(Fwd(zero)),
							By(
								coverage,
								points,
								presheaf,
								in,
								validZero,
								At(godementZeroClassReflexivity, R, C, J, X, P, a, F, res, W).At(t)))
					})
				c.Otherwise(
					"the tree is in a successor degree",
					func(e *Argument, nonzero Fact) {
						k, equal := e.ObtainAs[Nat](
							"write the positive degree as a successor",
							"∃k:num. n=k+1",
							Derive(func(p *Argument) {
								p.Take(p.TermAs[Nat]("n-1"))
								p.Show(
									"subtracting one from a positive degree gives its predecessor",
									ByArith(nonzero))
							}))
						laws := e.Have(
							"the preceding term is a presheaf with both representative laws",
							"module_site_presheaf(R,C,«godementTerm»(k),«godementRestriction»(k)) ∧ "+
								"«lawRestrict»(k) ∧ "+
								"«lawCombine»(k)",
							By(coverage, points, presheaf, levels.At(k), site.ModuleSiteSheafDef))
						part := e.Have(
							"each valid successor tree belongs to its class",
							Statement{
								Binders: "∀s:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
								Hypotheses: []string{
									"s ∈ «godementTrees»(k + 1, W)",
								},
								Conclusion: "s ∈ «godementClass»(k + 1, W, s)",
							},
							By(coverage, points, laws, in, At(godementSuccessorClassLaws, R, C, J, X, P, a, F, res, k, W)))
						validSuccessor := e.Have(
							"the tree is valid in the successor degree",
							"t∈«godementTrees»(k+1,W)",
							By(Normalized, in, equal))
						e.Show(
							"the tree has its own subtree germ family",
							Simp(Fwd(equal)),
							By(validSuccessor, part.At(t)))
					})
			}))
		nesting := b.Have(
			"successor classes cannot properly contain each other",
			Statement{
				Binders: "∀W:A. ∀s t:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"W ∈ C.objects",
					"s ∈ «godementTerm»(n + 1, W).carrier",
					"t ∈ «godementTerm»(n + 1, W).carrier",
					"s ⊆ t",
				},
				Conclusion: "s = t",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				s, t := c.FixAs[treeClass]("s"), c.FixAs[treeClass]("t")
				in := c.Assume()
				law := c.Have(
					"the class fibers satisfy containment equality",
					Statement{
						Binders: "∀s t:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
						Hypotheses: []string{
							"s ∈ «godementTerm»(n + 1, W).carrier",
							"t ∈ «godementTerm»(n + 1, W).carrier",
							"s ⊆ t",
						},
						Conclusion: "s = t",
					},
					By(
						coverage,
						points,
						d[0],
						d[1],
						d[2],
						in,
						At(godementSuccessorClassLaws, R, C, J, X, P, a, F, res, n, W)))
				c.Show(
					"apply containment equality to the two given classes",
					By(in, law.At(s, t)))
			}))
		b.Show(
			"the alternating sum of the coface classes commutes with restriction",
			By(
				coverage,
				points,
				presheaf,
				d[1],
				d[2],
				arrow,
				sourceClass,
				own,
				nesting,
				valid,
				successor,
				At(godementDifferentialFromFibers, R, C, J, X, P, a, F, res, n, f, γ)))
	}),
})}

// GodementComplexes — over every object the sections of the terms of the Godement resolution,
// with the alternating sums of their cofaces, form a cochain complex.
var GodementComplexes = godementComplexesThm{family.Add(registry.ProofEntry{
	Name: "GodementComplexes",
	Key:  "prop_8cc6a94cff37a196",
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
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "cochain_complex(R, godement_complex(R, C, X, P, a, F, res, U))",
		Abbrev: Abbrev{
			{Name: "coface", Text: "λk:num. " +
				"λj:num. " +
				"λV:A. " +
				"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    ⋃{godement_class(R, C, X, P, a, F, res, k + 1, V, godement_coface(V, j, t)):set( " +
				"            prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) | " +
				"        t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
				"        t ∈ γ}"},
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
		coverage, points, presheaf, object Fact,
	) {
		cofaces := b.Have(
			"over U the cofaces are linear",
			Statement{
				Binders: "∀n i:num.",
				Hypotheses: []string{
					"i ≤ n + 1",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «godementTerm»(n, U), " +
					"    «godementTerm»(n + 1, U), " +
					"    «coface»(n, i, U))",
			},
			Derive(func(c *Argument) {
				n, i := c.FixAs[Nat]("n"), c.FixAs[Nat]("i")
				bound := c.Assume()
				natural := c.Have(
					"the coface is a map of presheaves of modules",
					"site_sheaf_map(R, "+
						"    C, "+
						"    «godementTerm»(n), "+
						"    «godementRestriction»(n), "+
						"    «godementTerm»(n + 1), "+
						"    «godementRestriction»(n + 1), "+
						"    «coface»(n, i))",
					By(coverage, points, presheaf, bound, GodementCofaces.At(R, C, J, X, P, a, F, res, n, i)))
				c.Show(
					"its component over U",
					By(object, c.Unfolded(natural, site.SiteSheafMapDef)))
			}))
		identities := b.Have(
			"over U the cofaces satisfy the cosimplicial identities",
			Statement{
				Binders: "∀n i j:num. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"γ ∈ «godementTerm»(n, U).carrier",
					"i < j",
					"j ≤ n + 2",
				},
				Conclusion: "«coface»(n + 1, j, U, «coface»(n, i, U, γ)) = " +
					"«coface»(n + 1, i, U, «coface»(n, j - 1, U, γ))",
			},
			Derive(func(c *Argument) {
				n, i := c.FixAs[Nat]("n"), c.FixAs[Nat]("i")
				c.FixAs[Nat]("j")
				gamma := c.FixAs[treeClass]("γ")
				given := c.Assume()
				shifted := c.Have(
					"the identity for i ≤ j − 1 ≤ n + 1",
					"i ≤ j - 1 ∧ j - 1 ≤ n + 1 ∧ j - 1 + 1 = j",
					ByArith(given))
				c.Show(
					"the identity at i and j − 1",
					By(
						coverage,
						points,
						presheaf,
						object,
						given,
						shifted,
						godementClassCofaceIdentity.At(R, C, J, X, P, a, F, res, n, i, c.TermAs[Nat]("j - 1"), U, gamma)))
			}))
		differential := b.Have(
			"over U the differential is the alternating sum of the cofaces",
			Statement{
				Binders: "∀n:num. ∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"γ ∈ «godementTerm»(n, U).carrier",
				},
				Conclusion: "«godementDifferential»(n, U, γ) = " +
					"module_sum(«godementTerm»(n + 1, U).add, " +
					"    «godementTerm»(n + 1, U).zero, " +
					"    0 .. n + 1, " +
					"    λi:num. " +
					"        «godementTerm»(n + 1, U).smul(alternating_sign(R.one, R.neg, i), «coface»(n, i, U, γ)))",
			},
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				c.Show(
					"the differential in degree n",
					By(
						coverage,
						points,
						presheaf,
						object,
						GodementDifferentialValues.At(R, C, J, X, P, a, F, res, n, U)))
			}))
		b.Show(
			"the supported complex of the cofaces over U",
			Simp(Fwd(GodementComplexDef)),
			By(
				cofaces,
				identities,
				differential,
				At(cochain_complex.SupportedCofaceComplex,
					R,
					b.TermAs[Fun[Nat, ModuleOps[B, treeClass]]]("λn:num. «godementTerm»(n, U)"),
					b.TermAs[Fun3[Nat, Nat, treeClass, treeClass]]("λn:num. λi:num. «coface»(n, i, U)"),
					b.TermAs[Fun2[Nat, treeClass, treeClass]]("λn:num. «godementDifferential»(n, U)"))))
	}),
})}

type godementCochain = Fun[Nat, treeClass]

// GodementCochainCoordinates — the coordinates of the complex of sections over U:
// a cochain of degree n is a family whose class of degree n lies in the module of
// that degree and whose other classes are zeros; the zero cochain is the zero in
// every degree; and the differential puts the differential of the class of degree
// n at degree n + 1.
var GodementCochainCoordinates = godementCochainCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "GodementCochainCoordinates", Key: "prop_9e4aaa71f95758e1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀γ:(num→set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Conclusion: "(γ ∈ «Q»(U).terms(n) ⇔ " +
			"    γ(n) ∈ «godementTerm»(n, U).carrier ∧ (∀m:num. m ≠ n ⇒ γ(m) = «godementTerm»(m, U).zero)) ∧ " +
			"(∀m:num. «Q»(U).zero(m) = «godementTerm»(m, U).zero) ∧ " +
			"(«Q»(U).d(n, γ) = «pad»(U, n + 1, «godementDifferential»(n, U, γ(n))))",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λU:A. godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "pad", Text: "λU:A. λn:num. λs:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λm:num. " +
				"    COND(m=n,s,«godementTerm»(m,U).zero)"},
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
		n *Expr[Nat],
		γ *Arrow[Nat, Set[Fun[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]]]],
	) {
		b.Show(
			"the cochain record has exactly the indicated coordinates",
			Simp(
				Fwd(GodementComplexDef),
				Fwd(chain_complex.ComplexTermsDef),
				Fwd(chain_complex.ComplexZeroDef),
				Fwd(chain_complex.ComplexDifferentialDef)),
			BySets())
	}),
})}
