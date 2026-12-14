// quotient_sheaf.go — the local cochain quotients of a manifold as a sheaf
// of complexes: every element of a local quotient over an open set is the
// class of a cochain there, the class of the zero cochain its zero; the
// quotients are complexes and presheaves of real modules whose coboundaries
// commute with restriction; two classes over an open set agree when their
// representatives agree near every point; a partition of unity on an open
// submanifold is locally finite near each of its points; and so each degree
// is local and glues, the glued representative weighting the given ones by
// the partition at the first vertex of each simplex, and the local quotients
// are a sheaf of cochain complexes on the open sets.

package singular_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_local_cochain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/registry"
)

type (
	openInclusion   = category.MorphismTriple[Set[A], Bool]
	singularSimplex = Fun[Fun[Nat, Real], A]
	singularCochain = Fun[singularSimplex, Real]
	// cochainCosets is an element of a local quotient: in each degree a coset
	// of the locally zero cochains.
	cochainCosets = Fun2[Nat, singularCochain, Bool]
)

// LocalQuotientClass — on a manifold, every element of a degree of the local
// quotient over an open set W is the class of a cochain of K inside W: taking
// classes maps the cochains onto the quotient
// (singular_local_cochain.LocalClassOnto).
var LocalQuotientClass = localQuotientClassThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientClass",
	Key:  "prop_c77bc11db6ceb4e7",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀W:set(A). " +
			"∀j:num. " +
			"∀s:(num → set(((num → real) → A) → real)).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"W ∈ M.topology",
			"s ∈ «localQuotient»(W).terms(j)",
		},
		Conclusion: "∃c:(((num → real) → A) → real). " +
			"    c ∈ «localCochains»(W).terms(j) ∧ s = «localClass»(W, j, c)",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
		W *Expr[Set[A]],
		open Fact,
		j *Expr[Nat],
		s *Expr[cochainCosets],
		sIn Fact,
	) {
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		onto := a.Simplified(
			GroupPremises(topology, inSingular, open, singular_local_cochain.LocalClassOnto.At(T, K, W, j)))
		a.Show(
			"s lies in the image of the class map",
			By(a.Simplified(sIn, Rev(onto)), set_basic.InImage))
	}),
})}

// LocalZeroClass — on a manifold, over an open set W the class of the zero
// cochain is the zero of the local quotient: taking classes is linear in each
// degree (singular_local_cochain.LocalQuotientCochainComplex), and a linear
// map keeps zero.
var LocalZeroClass = localZeroClassThm{family.Add(registry.ProofEntry{
	Name: "LocalZeroClass",
	Key:  "prop_a9de155e5aa107e1",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A). ∀W:set(A). ∀j:num.",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"W ∈ M.topology",
		},
		Conclusion: "«localClass»(W, j, λσ:((num → real) → A). &0) = «localQuotient»(W).zero",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
		W *Expr[Set[A]],
		open Fact,
		j *Expr[Nat],
	) {
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		onW := a.Conjuncts(
			GroupPremises(
				topology, inSingular, open, singular_local_cochain.LocalQuotientCochainComplex.At(T, K, W)),
			"the local quotient over W is a cochain complex",
			"taking classes is a cochain map onto it")
		classMap := a.Have(
			"in degree j taking classes is linear",
			"module_homomorphism(real_ring, "+
				"    complex_module(«localCochains»(W), j), "+
				"    complex_module(«localQuotient»(W), j), "+
				"    «localClass»(W, j))",
			By(cochain_complex.CochainMapHom.Read(onW[1]).At(j)))
		a.Show(
			"a linear map keeps zero, and the zero cochain is the zero of the cochains",
			By(
				module_homomorphism.HomZero.Read(classMap),
				chain_complex.ComplexModuleDef,
				singular_cohomology.ComplexOfDef))
	}),
})}

// LocalQuotientPresheafComplex — on a manifold, for K a simplicial subset of
// the singular set with its faces and degeneracies, the local quotients are
// cochain complexes over the open sets, each degree is a presheaf of real
// modules under restriction of classes, and the coboundaries commute with
// the restrictions. Restriction along an inclusion is a cochain map keeping
// the locally zero cochains (LocalCochainPresheaf), so it passes to the
// quotients (singular_local_cochain.LocalQuotientPassage); every element of a quotient is a class,
// and the class of a cochain restricts to the class of its restriction, so
// the identity and the composition laws are those of the cochains.
var LocalQuotientPresheafComplex = localQuotientPresheafComplexThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientPresheafComplex",
	Key:  "prop_1899b68bc247952b",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{"simplicial_subset(singular_set(M.topology), K)"},
		Conclusion: "(∀W:set(A). W ∈ M.topology ⇒ cochain_complex(real_ring, «localQuotient»(W))) ∧ " +
			"(∀j:num. " +
			"    module_site_presheaf(real_ring, " +
			"        open_site(M.topology), " +
			"        λW:set(A). complex_module(«localQuotient»(W), j), " +
			"        «quotientRestrict»(j))) ∧ " +
			"(∀j:num. " +
			"    site_sheaf_map(real_ring, " +
			"        open_site(M.topology), " +
			"        λW:set(A). complex_module(«localQuotient»(W), j), " +
			"        «quotientRestrict»(j), " +
			"        λW:set(A). complex_module(«localQuotient»(W), j + 1), " +
			"        «quotientRestrict»(j + 1), " +
			"        λW:set(A). «localQuotient»(W).d(j)))",
	}, func(a *Argument, manifold Fact, K *Expr[SimplicialOps[singularSimplex]], inSingular Fact) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		C := a.TermAs[category.CategoryOps[Set[A], openInclusion]]("open_site(M.topology)")
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		parts := open_site.OpenSiteParts.At(T)
		quotients := a.Conjuncts(
			GroupPremises(topology, inSingular, singular_local_cochain.LocalQuotientComplex.At(T, K)),
			"over an open set the local quotient is a cochain complex the classes "+
				"map onto, and maps keeping the locally zero cochains pass to it",
			"restricting a class along an inclusion gives the class of the restriction")
		cochains := a.Conjuncts(
			GroupPremises(inSingular, singular_local_cochain.LocalCochainPresheaf.At(T, K)),
			"in each degree the local cochains are a presheaf of modules",
			"restriction along an inclusion is a cochain map keeping the locally zero cochains")
		complexes := a.Have(
			"over an open set the local quotient is a cochain complex",
			"∀W:set(A). W ∈ M.topology ⇒ cochain_complex(real_ring, «localQuotient»(W))",
			By(topology, inSingular, singular_local_cochain.LocalQuotientCochainComplex))
		restriction := a.Have(
			"restriction along an inclusion passes to the local quotients as a cochain map",
			Statement{
				Binders:    "∀f:morphism_triple(set(A), bool).",
				Hypotheses: []string{"f ∈ open_site(M.topology).morphisms"},
				Conclusion: "cochain_map(real_ring, " +
					"    «localQuotient»(f.target), " +
					"    «localQuotient»(f.source), " +
					"    λj:num. «quotientRestrict»(j, f))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[openInclusion]("f")
				morphism := b.Assume()
				ends := b.Conjuncts(
					b.Have(
						"both ends of f are open",
						"f.source ∈ M.topology ∧ f.target ∈ M.topology",
						By(morphism, parts)),
					"the source of f is open",
					"the target of f is open")
				source := b.TermAs[Set[A]]("f.source")
				target := b.TermAs[Set[A]]("f.target")
				restricts := b.Conjuncts(
					GroupPremises(morphism, cochains[1].At(f)),
					"restriction along f is a cochain map",
					"keeping the locally zero cochains")
				subcomplex := b.Simplified(
					GroupPremises(
						topology,
						inSingular,
						ends[0],
						singular_local_cochain.LocallyZeroSubcomplex.At(T, K, source)))
				b.Show(
					"restriction along f keeps the locally zero cochains, so it passes to the local quotients",
					By(
						topology,
						inSingular,
						ends[1],
						subcomplex,
						restricts[0],
						restricts[1],
						singular_local_cochain.LocalQuotientPassage.At(
							T,
							K,
							target,
							b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(f.source)"),
							b.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(M.topology, K, f.source)"),
							b.TermAs[Fun2[Nat, singularCochain, singularCochain]](
								"«restrictTo»(f.source)"))))
			}))
		a.Show(
			"the local quotients are complexes, presheaves of modules in "+
				"each degree, and their coboundaries commute with restriction",
			SplitConjAll(
				Case(
					"over an open set the local quotient is a cochain complex",
					By(complexes)),
				Case(
					"in each degree the local quotients are a presheaf of modules",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						cochainSets := b.Have(
							"the local cochains of degree j are a presheaf of sets under restriction",
							"site_presheaf(open_site(M.topology), "+
								"    λU:set(A). complex_module(«localCochains»(U), j).carrier, "+
								"    λf:morphism_triple(set(A), bool). "+
								"        singular_cochain_restriction(singular_restricted_set(K, f.source), j))",
							By(cochains[0].At(j), site.ModulePresheafSets))
						siteCategory := b.Have(
							"the open sets and their inclusions form a category",
							"category(open_site(M.topology))",
							By(cochainSets, site.PresheafCategory))
						identity := b.Have(
							"restricting along an identity fixes every class",
							Statement{
								Binders: "∀U:set(A). ∀s:(num → set(((num → real) → A) → real)).",
								Hypotheses: []string{
									"U ∈ open_site(M.topology).objects",
									"s ∈ complex_module(«localQuotient»(U), j).carrier",
								},
								Conclusion: "«quotientRestrict»(j, open_site(M.topology).identity(U), s) = s",
							},
							Derive(func(c *Argument) {
								U := c.FixAs[Set[A]]("U")
								s := c.FixAs[cochainCosets]("s")
								given := c.Conjuncts(
									c.Assume(),
									"U is an open set",
									"s is an element of the quotient over U")
								open := c.Have(
									"U is open",
									"U ∈ M.topology",
									By(given[0], parts))
								cochain, represented := c.ObtainAs[singularCochain](
									"s is the class of a cochain c over U",
									"∃c:(((num → real) → A) → real). c ∈ «localCochains»(U).terms(j) ∧ s = «localClass»(U, j, c)",
									By(GroupPremises(
										manifold,
										inSingular,
										open,
										c.Simplified(given[1], Fwd(chain_complex.ComplexModuleDef)),
										At(LocalQuotientClass, M, K, U, j, s))))
								c.Show(
									"the identity restricts c to itself",
									By(
										given[0],
										represented,
										parts,
										category.IdentityMorphism.At(C, U),
										siteCategory,
										quotients[1],
										site.PresheafIdentity.At(
											C,
											c.TermAs[Fun2[Set[A], singularCochain, Bool]](
												"λU:set(A). complex_module(«localCochains»(U), j).carrier"),
											c.TermAs[Fun2[openInclusion, singularCochain, singularCochain]](
												"λf:morphism_triple(set(A), bool). "+
													"    singular_cochain_restriction(singular_restricted_set(K, f.source), j)"),
											U,
											cochain),
										cochainSets,
										chain_complex.ComplexModuleDef))
							}))
						compose := b.Have(
							"restricting along a composite is restricting in two steps",
							Statement{
								Binders: "∀f g:morphism_triple(set(A), bool). ∀s:(num → set(((num → real) → A) → real)).",
								Hypotheses: []string{
									"f ∈ open_site(M.topology).morphisms",
									"g ∈ open_site(M.topology).morphisms",
									"open_site(M.topology).target(f) = open_site(M.topology).source(g)",
									"s ∈ complex_module(«localQuotient»(open_site(M.topology).target(g)), j).carrier",
								},
								Conclusion: "«quotientRestrict»(j, open_site(M.topology).compose(g, f), s) = " +
									"«quotientRestrict»(j, f, «quotientRestrict»(j, g, s))",
							},
							Derive(func(c *Argument) {
								f := c.FixAs[openInclusion]("f")
								g := c.FixAs[openInclusion]("g")
								s := c.FixAs[cochainCosets]("s")
								given := c.Conjuncts(
									c.Assume(),
									"f is an inclusion",
									"g is an inclusion",
									"f ends where g starts",
									"s is an element of the quotient over the target of g")
								ends := c.Have(
									"the ends of f and g are open, and the composite runs from the source of f to the target of g",
									"f.source ∈ M.topology ∧ "+
										"f.target ∈ M.topology ∧ "+
										"g.source ∈ M.topology ∧ "+
										"g.target ∈ M.topology ∧ "+
										"f.target = g.source ∧ "+
										"open_site(M.topology).compose(g, f) ∈ open_site(M.topology).morphisms ∧ "+
										"open_site(M.topology).compose(g, f).source = f.source ∧ "+
										"open_site(M.topology).compose(g, f).target = g.target",
									By(given[0], given[1], given[2], parts, category.CompositeMorphism.At(C, f, g), siteCategory))
								cochain, represented := c.ObtainAs[singularCochain](
									"s is the class of a cochain c over the target of g",
									"∃c:(((num → real) → A) → real). "+
										"    c ∈ «localCochains»(g.target).terms(j) ∧ s = «localClass»(g.target, j, c)",
									By(
										given[3],
										ends,
										parts,
										chain_complex.ComplexModuleDef,
										GroupPremises(
											manifold,
											inSingular,
											At(LocalQuotientClass, M, K, c.TermAs[Set[A]]("g.target"), j, s))))
								inG := c.Conjuncts(
									represented,
									"c is a cochain over the target of g",
									"s is its class")
								restrictedByG := c.Have(
									"restricting c along g gives a cochain over the source of g",
									"singular_cochain_restriction(singular_restricted_set(K, g.source), j, c) ∈ "+
										"«localCochains»(g.source).terms(j)",
									By(
										inG[0],
										cochain_complex.CochainMapIn.Read(
											c.Conjuncts(
												GroupPremises(given[1], cochains[1].At(g)),
												"restriction along g is a cochain map",
												"keeping the locally zero cochains")[0]).At(j, cochain)))
								composite := c.TermAs[openInclusion]("open_site(M.topology).compose(g, f)")
								restrictedByGTerm := c.TermAs[singularCochain](
									"singular_cochain_restriction(singular_restricted_set(K, g.source), j, c)")
								c.Show(
									"both ways round s goes to the class of c restricted to the source of f",
									CalcEq(
										Leg(
											c.Term("«quotientRestrict»(j, open_site(M.topology).compose(g, f), «localClass»(g.target, j, c))"),
											"s is the class of c",
											By(Normalized, inG[1])),
										Leg(
											c.Term(
												"«localClass»(f.source, "+
													"    j, "+
													"    singular_cochain_restriction(singular_restricted_set(K, f.source), j, c))"),
											"the composite is an inclusion from the source of f into the target of g",
											By(ends, inG[0], quotients[1].At(composite, j, cochain))),
										Leg(
											c.Term(
												"«localClass»(f.source, "+
													"    j, "+
													"    singular_cochain_restriction(singular_restricted_set(K, f.source), "+
													"        j, "+
													"        singular_cochain_restriction(singular_restricted_set(K, g.source), j, c)))"),
											"restricting the cochain along the composite is restricting it twice",
											By(
												given[0],
												given[1],
												given[2],
												ends,
												inG[0],
												parts,
												chain_complex.ComplexModuleDef,
												site.PresheafCompose.At(
													C,
													c.TermAs[Fun2[Set[A], singularCochain, Bool]](
														"λU:set(A). complex_module(«localCochains»(U), j).carrier"),
													c.TermAs[Fun2[openInclusion, singularCochain, singularCochain]](
														"λf:morphism_triple(set(A), bool). "+
															"    singular_cochain_restriction(singular_restricted_set(K, f.source), j)"),
													f,
													g,
													cochain),
												cochainSets)),
										Leg(
											c.Term(
												"«quotientRestrict»(j, "+
													"    f, "+
													"    «localClass»(g.source, "+
													"        j, "+
													"        singular_cochain_restriction(singular_restricted_set(K, g.source), j, c)))"),
											"restricting its class along f is the class of its restriction",
											By(given[0], ends, restrictedByG, quotients[1].At(f, j, restrictedByGTerm))),
										Leg(
											c.Term("«quotientRestrict»(j, f, «quotientRestrict»(j, g, «localClass»(g.target, j, c)))"),
											"restricting the class of c along g is the class of its restriction",
											By(given[1], inG[0], quotients[1].At(g, j, cochain))),
										FinalLeg(
											"s is the class of c",
											By(Normalized, inG[1]))))
							}))
						b.Show(
							"the local quotients of degree j are a presheaf of modules",
							site.ModuleSitePresheafDef.Intro(
								Case(
									"the real numbers are a commutative ring",
									By(real_ring.CommRingOn)),
								Case(
									"their elements are a presheaf of sets under restriction",
									site.SitePresheafDef.Intro(
										Case(
											"on the category of the open sets",
											By(siteCategory)),
										Case(
											"restriction carries an element over the target to one over the source",
											Derive(func(c *Argument) {
												f := c.FixAs[openInclusion]("f")
												s := c.FixAs[cochainCosets]("s")
												given := c.Conjuncts(
													c.Assume(),
													"f is an inclusion",
													"s is an element over its target")
												c.Show(
													"restriction along f is a cochain map of the local quotients",
													By(
														given[1],
														parts,
														chain_complex.ComplexModuleDef,
														cochain_complex.CochainMapIn.Read(
															c.Simplified(GroupPremises(given[0], restriction.At(f)))).At(j, s)))
											})),
										Case(
											"restricting along an identity fixes it",
											By(identity)),
										Case(
											"restricting along a composite is restricting twice",
											By(compose)))),
								Case(
									"over an open set the elements of degree j are a module",
									Derive(func(c *Argument) {
										U := c.FixAs[Set[A]]("U")
										open := c.Assume()
										c.Show(
											"a degree of a cochain complex is a module",
											By(cochain_complex.CochainModules.Read(c.Simplified(GroupPremises(open, complexes.At(U)))).At(j)))
									})),
								Case(
									"restriction along an inclusion is linear",
									Derive(func(c *Argument) {
										f := c.FixAs[openInclusion]("f")
										morphism := c.Assume()
										c.Show(
											"a cochain map is linear in each degree",
											By(
												parts,
												cochain_complex.CochainMapHom.Read(
													c.Simplified(GroupPremises(morphism, restriction.At(f)))).At(j)))
									}))))
					})),
				Case(
					"in each degree the coboundary commutes with restriction",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.Show(
							"the coboundary of degree j is a map of the presheaves",
							site.SiteSheafMapDef.Intro(
								Case(
									"over an open set it is linear",
									Derive(func(c *Argument) {
										U := c.FixAs[Set[A]]("U")
										open := c.Assume()
										c.Show(
											"the coboundary of a cochain complex is linear",
											By(
												cochain_complex.CochainCoboundaryHom.Read(
													c.Simplified(GroupPremises(open, complexes.At(U)))).At(j)))
									})),
								Case(
									"it commutes with restriction, restriction being a cochain map",
									Derive(func(c *Argument) {
										f := c.FixAs[openInclusion]("f")
										s := c.FixAs[cochainCosets]("s")
										given := c.Conjuncts(
											c.Assume(),
											"f is an inclusion",
											"s is an element over its target")
										c.Show(
											"the square of the cochain map along f",
											By(
												given[0],
												given[1],
												parts,
												chain_complex.ComplexModuleDef,
												c.Simplified(GroupPremises(given[0], restriction.At(f))),
												cochain_complex.CochainMapSquare.At(
													realRing,
													c.TermAs[chain_complex.ComplexOps[Real, cochainCosets]]("«localQuotient»(f.target)"),
													c.TermAs[chain_complex.ComplexOps[Real, cochainCosets]]("«localQuotient»(f.source)"),
													c.TermAs[Fun2[Nat, cochainCosets, cochainCosets]](
														"λj:num. «quotientRestrict»(j, f)"),
													j,
													s)))
									}))))
					}))))
	}),
})}

// LocalClassEq — over an open set W, two cochains of K inside W have the same
// local class exactly when every point of W has an open neighbourhood inside
// W on whose simplices they agree. The classes are equal when the cosets are,
// so when the difference is locally zero (SubmoduleCosetEq): it vanishes on
// the simplices small for an open cover of W, and the traces on W of the
// members of the cover are such neighbourhoods; conversely the open sets on
// whose simplices the two agree are such a cover.
var LocalClassEq = localClassEqThm{family.Add(registry.ProofEntry{
	Name: "LocalClassEq",
	Key:  "prop_4df248574f93ed6a",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀W:set(A). " +
			"∀j:num. " +
			"∀c d:(((num → real) → A) → real).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"W ∈ M.topology",
			"c ∈ «localCochains»(W).terms(j)",
			"d ∈ «localCochains»(W).terms(j)",
		},
		Conclusion: "«localClass»(W, j, c) = «localClass»(W, j, d) ⇔ " +
			"(∀x:A. " +
			"    x ∈ W ⇒ " +
			"    (∃V:set(A). " +
			"        V ∈ M.topology ∧ " +
			"        x ∈ V ∧ " +
			"        V ⊆ W ∧ " +
			"        (∀σ:((num → real) → A). σ ∈ singular_restricted_set(K, V).simplices(j) ⇒ c(σ) = d(σ))))",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
		W *Expr[Set[A]],
		open Fact,
		j *Expr[Nat],
		c *Expr[singularCochain],
		cIn Fact,
		d *Expr[singularCochain],
		dIn Fact,
	) {
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		subcomplex := a.Conjuncts(
			a.Unfolded(
				a.Simplified(
					GroupPremises(
						topology, inSingular, open, singular_local_cochain.LocallyZeroSubcomplex.At(T, K, W))),
				cochain_complex.CochainSubcomplexDef),
			"the cochains of K inside W are a complex",
			"in each degree the locally zero cochains are a submodule",
			"the coboundary keeps them")
		cochains := a.Have(
			"in degree j the cochains of K inside W are a module",
			"module_on(real_ring, complex_module(«localCochains»(W), j))",
			By(cochain_complex.CochainModules.Read(subcomplex[0]).At(j)))
		classes := a.Have(
			"the classes of c and d agree exactly when their cosets do",
			"«localClass»(W, j, c) = «localClass»(W, j, d) ⇔ "+
				"left_coset(«localCochains»(W).add, c, singular_local_zero(M.topology, K, W, j)) = "+
				"left_coset(«localCochains»(W).add, d, singular_local_zero(M.topology, K, W, j))",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"a class is the coset at its degree",
					func(c *Argument, same Fact) {
						c.Show(
							"so the cosets of c and d agree",
							By(same, cochain_complex.QuotientComplexClassDef))
					})
				b.Backward(
					"a class is the coset at its degree and the locally zero cochains elsewhere",
					func(c *Argument, same Fact) {
						c.Show(
							"so equal cosets give equal classes",
							Simp(Fwd(cochain_complex.QuotientComplexClassDef), Fwd(same)),
							Basic())
					})
			}))
		cosets := a.Have(
			"the cosets of c and d agree exactly when c - d is locally zero",
			"left_coset(«localCochains»(W).add, c, singular_local_zero(M.topology, K, W, j)) = "+
				"left_coset(«localCochains»(W).add, d, singular_local_zero(M.topology, K, W, j)) ⇔ "+
				"(λσ:((num → real) → A). c(σ) + -d(σ)) ∈ singular_local_zero(M.topology, K, W, j)",
			By(
				cIn,
				dIn,
				subcomplex[1].At(j),
				chain_complex.ComplexModuleDef,
				singular_cohomology.ComplexOfDef,
				At(
					submodule.SubmoduleCosetEq.Read(cochains),
					a.TermAs[Set[singularCochain]]("singular_local_zero(M.topology, K, W, j)"),
					c,
					d)))
		additive := module.AddGroupOn.Read(cochains)
		difference := a.Have(
			"c - d is a cochain of K inside W",
			"(λσ:((num → real) → A). c(σ) + -d(σ)) ∈ «localCochains»(W).terms(j)",
			By(cIn, dIn, group.MulIn.Read(additive), group.InvIn.Read(additive)))
		locallyZero := a.Have(
			"c - d is locally zero exactly when it is a cochain inside "+
				"W vanishing on the simplices small for some open cover of W",
			"(λσ:((num → real) → A). c(σ) + -d(σ)) ∈ singular_local_zero(M.topology, K, W, j) ⇔ "+
				"(λσ:((num → real) → A). c(σ) + -d(σ)) ∈ «localCochains»(W).terms(j) ∧ "+
				"(∃𝒰:set(set(A)). "+
				"    𝒰 ⊆ M.topology ∧ "+
				"    W ⊆ ⋃𝒰 ∧ "+
				"    (∀σ:((num → real) → A). "+
				"        σ ∈ singular_small_set(singular_restricted_set(K, W), 𝒰).simplices(j) ⇒ "+
				"        c(σ) + -d(σ) = &0))",
			Simp(
				Fwd(singular_local_cochain.SingularLocalZeroDef),
				Fwd(singular_cohomology.RestrictionDef),
				Fwd(functions.NormalizeOnDefaultIff)),
			BySets())
		covers := a.Have(
			"c and d agree on the simplices small for an open cover of W exactly "+
				"when each point of W has an open neighbourhood in W where they agree",
			"(∃𝒰:set(set(A)). "+
				"    𝒰 ⊆ M.topology ∧ "+
				"    W ⊆ ⋃𝒰 ∧ "+
				"    (∀σ:((num → real) → A). "+
				"        σ ∈ singular_small_set(singular_restricted_set(K, W), 𝒰).simplices(j) ⇒ "+
				"        c(σ) + -d(σ) = &0)) ⇔ "+
				"(∀x:A. "+
				"    x ∈ W ⇒ "+
				"    (∃V:set(A). "+
				"        V ∈ M.topology ∧ "+
				"        x ∈ V ∧ "+
				"        V ⊆ W ∧ "+
				"        (∀σ:((num → real) → A). σ ∈ singular_restricted_set(K, V).simplices(j) ⇒ c(σ) = d(σ))))",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"the trace on W of a member of the cover holding a point is such a neighbourhood",
					func(c *Argument, covered Fact) {
						_, cover := c.UnpackAs[Set[Set[A]]](covered, "𝒰")
						coverParts := c.Conjuncts(
							cover,
							"𝒰 is open",
							"𝒰 covers W",
							"c - d vanishes on the simplices inside W small for 𝒰")
						c.FixAs[A]("x")
						inW := c.Assume()
						G, member := c.ObtainAs[Set[A]](
							"x lies in a member G of 𝒰",
							"∃G:set(A). G ∈ 𝒰 ∧ x ∈ G",
							BySets(inW, coverParts[1]))
						memberParts := c.Conjuncts(
							member,
							"G is a member of 𝒰",
							"x lies in G")
						openG := c.Have(
							"G is open, a member of an open cover",
							"G ∈ M.topology",
							BySets(memberParts[0], coverParts[0]))
						c.Take(c.TermAs[Set[A]]("G ∩ W"))
						c.Show(
							"G ∩ W is open, holds x, lies in W, and its simplices are small for 𝒰",
							SplitConjAll(
								Case(
									"the intersection of two open sets is open",
									By(openG, open, At(topological_space.InterOpen.Read(topology), G, W))),
								Case(
									"x lies in G and in W",
									BySets(inW, memberParts[1])),
								Case(
									"G ∩ W lies in W",
									BySets()),
								Case(
									"a simplex inside G ∩ W lies inside W and inside G, a member of 𝒰",
									Derive(func(e *Argument) {
										σ := e.FixAs[singularSimplex]("σ")
										inside := e.Simplified(e.Assume(), Fwd(singular_set.RestrictedSetDef))
										small := e.Have(
											"σ is a simplex of K inside W small for 𝒰",
											"σ ∈ singular_small_set(singular_restricted_set(K, W), 𝒰).simplices(j)",
											Simp(Fwd(singular_set.SmallSetDef), Fwd(singular_set.RestrictedSetDef)),
											BySets(inside, memberParts[0]))
										e.Show(
											"c - d vanishes at σ",
											ByArith(coverParts[2].At(σ), small))
									}))))
					})
				b.Backward(
					"the open sets on whose simplices c and d agree cover W",
					func(c *Argument, local Fact) {
						c.Take(c.TermAs[Set[Set[A]]](
							"{V:set(A) | " +
								"    V ∈ M.topology ∧ " +
								"    (∀σ:((num → real) → A). σ ∈ singular_restricted_set(K, V).simplices(j) ⇒ c(σ) = d(σ))}"))
						c.Show(
							"they are open, cover W, and c - d vanishes on the simplices inside one of them",
							SplitConjAll(
								Case(
									"they are open",
									BySets()),
								Case(
									"each point of W has one",
									BySets(local)),
								Case(
									"a simplex small for them lies inside one, where c and d agree",
									Derive(func(e *Argument) {
										e.FixAs[singularSimplex]("σ")
										small := e.Simplified(e.Assume(), Fwd(singular_set.SmallSetDef), Fwd(singular_set.RestrictedSetDef))
										agree := e.Have(
											"σ lies inside one of them, where c and d agree",
											"c(σ) = d(σ)",
											By(small))
										e.Show(
											"so c - d vanishes at σ",
											ByArith(agree))
									}))))
					})
			}))
		a.Show(
			"the classes agree when the cosets do, when c - d is "+
				"locally zero, when c and d agree near every point of W",
			By(classes, cosets, locallyZero, difference, covers))
	}),
})}

// LocalQuotientSeparated — on a manifold, two elements of a local quotient
// over an open set U that restrict to the same class on every member of an
// open cover of U are equal. They are the classes of cochains c and d over U;
// on a member W the classes of their restrictions agree, so every point of W
// has an open neighbourhood inside W on whose simplices c and d agree
// (LocalClassEq), and these neighbourhoods, for all the members, make the
// classes of c and d agree over U.
var LocalQuotientSeparated = localQuotientSeparatedThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientSeparated",
	Key:  "prop_c2d8aa5d8116dab0",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀j:num. " +
			"∀U:set(A). " +
			"∀𝒱:set(set(A)). " +
			"∀s t:(num → set(((num → real) → A) → real)).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"U ∈ M.topology",
			"𝒱 ⊆ M.topology",
			"⋃𝒱 = U",
			"s ∈ «localQuotient»(U).terms(j)",
			"t ∈ «localQuotient»(U).terms(j)",
			"∀W:set(A). " +
				"    W ∈ 𝒱 ⇒ " +
				"    «quotientRestrict»(j, mk_morphism(W, U, ⊤), s) = " +
				"    «quotientRestrict»(j, mk_morphism(W, U, ⊤), t)",
		},
		Conclusion: "s = t",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
		j *Expr[Nat],
		U *Expr[Set[A]],
		open Fact,
		𝒱 *Expr[Set[Set[A]]],
		membersOpen, union Fact,
		s *Expr[cochainCosets],
		sIn Fact,
		t *Expr[cochainCosets],
		tIn, agree Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		parts := open_site.OpenSiteParts.At(T)
		quotients := a.Conjuncts(
			GroupPremises(topology, inSingular, singular_local_cochain.LocalQuotientComplex.At(T, K)),
			"over an open set the local quotient is a cochain complex the classes "+
				"map onto, and maps keeping the locally zero cochains pass to it",
			"restricting a class along an inclusion gives the class of the restriction")
		cochains := a.Conjuncts(
			GroupPremises(inSingular, singular_local_cochain.LocalCochainPresheaf.At(T, K)),
			"in each degree the local cochains are a presheaf of modules",
			"restriction along an inclusion is a cochain map keeping the locally zero cochains")
		c, sClass := a.ObtainAs[singularCochain](
			"s is the class of a cochain c over U",
			"∃c:(((num → real) → A) → real). c ∈ «localCochains»(U).terms(j) ∧ s = «localClass»(U, j, c)",
			By(GroupPremises(manifold, inSingular, open, sIn, At(LocalQuotientClass, M, K, U, j, s))))
		d, tClass := a.ObtainAs[singularCochain](
			"t is the class of a cochain d over U",
			"∃d:(((num → real) → A) → real). d ∈ «localCochains»(U).terms(j) ∧ t = «localClass»(U, j, d)",
			By(GroupPremises(manifold, inSingular, open, tIn, At(LocalQuotientClass, M, K, U, j, t))))
		cParts := a.Conjuncts(
			sClass,
			"c is a cochain over U",
			"s is its class")
		dParts := a.Conjuncts(
			tClass,
			"d is a cochain over U",
			"t is its class")
		agreeNear := a.Have(
			"every point of U has an open neighbourhood inside U on whose simplices c and d agree",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ U"},
				Conclusion: "∃V:set(A). " +
					"    V ∈ M.topology ∧ " +
					"    x ∈ V ∧ " +
					"    V ⊆ U ∧ " +
					"    (∀σ:((num → real) → A). σ ∈ singular_restricted_set(K, V).simplices(j) ⇒ c(σ) = d(σ))",
			},
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				inU := b.Assume()
				W, member := b.ObtainAs[Set[A]](
					"x lies in a member W of 𝒱",
					"∃W:set(A). W ∈ 𝒱 ∧ x ∈ W",
					BySets(inU, union))
				wParts := b.Conjuncts(
					member,
					"W is a member of 𝒱",
					"x lies in W")
				openW := b.Have(
					"W is open",
					"W ∈ M.topology",
					BySets(wParts[0], membersOpen))
				insideU := b.Have(
					"W lies in U",
					"W ⊆ U",
					BySets(wParts[0], union))
				inclusion := b.TermAs[openInclusion]("mk_morphism(W, U, ⊤)")
				morphism := b.Have(
					"the inclusion of W in U is a morphism of the open site",
					"mk_morphism(W, U, ⊤) ∈ open_site(M.topology).morphisms",
					By(openW, open, insideU, parts))
				restriction := b.Conjuncts(
					GroupPremises(morphism, cochains[1].At(inclusion)),
					"restriction to W is a cochain map",
					"keeping the locally zero cochains")
				restrictedC := b.TermAs[singularCochain](
					"singular_cochain_restriction(singular_restricted_set(K, W), j, c)")
				restrictedD := b.TermAs[singularCochain](
					"singular_cochain_restriction(singular_restricted_set(K, W), j, d)")
				classesW := b.Have(
					"the restrictions of c and d to W have the same class there",
					"«localClass»(W, j, singular_cochain_restriction(singular_restricted_set(K, W), j, c)) = "+
						"«localClass»(W, j, singular_cochain_restriction(singular_restricted_set(K, W), j, d))",
					By(
						cParts[1],
						dParts[1],
						agree.At(W),
						wParts[0],
						morphism,
						cParts[0],
						dParts[0],
						quotients[1].At(inclusion, j, c),
						quotients[1].At(inclusion, j, d)))
				cochainsW := b.Have(
					"the restrictions of c and d are cochains over W",
					"singular_cochain_restriction(singular_restricted_set(K, W), j, c) ∈ "+
						"«localCochains»(W).terms(j) ∧ "+
						"singular_cochain_restriction(singular_restricted_set(K, W), j, d) ∈ «localCochains»(W).terms(j)",
					By(
						cParts[0],
						dParts[0],
						cochain_complex.CochainMapIn.Read(restriction[0]).At(j, c),
						cochain_complex.CochainMapIn.Read(restriction[0]).At(j, d)))
				V, near := b.ObtainAs[Set[A]](
					"x has an open neighbourhood V inside W on whose simplices the restrictions agree",
					"∃V:set(A). "+
						"    V ∈ M.topology ∧ "+
						"    x ∈ V ∧ "+
						"    V ⊆ W ∧ "+
						"    (∀σ:((num → real) → A). "+
						"        σ ∈ singular_restricted_set(K, V).simplices(j) ⇒ "+
						"        singular_cochain_restriction(singular_restricted_set(K, W), j, c, σ) = "+
						"        singular_cochain_restriction(singular_restricted_set(K, W), j, d, σ))",
					By(
						classesW,
						wParts[1],
						GroupPremises(
							manifold,
							inSingular,
							openW,
							cochainsW,
							At(LocalClassEq, M, K, W, j, restrictedC, restrictedD))))
				nearParts := b.Conjuncts(
					near,
					"V is open",
					"x lies in V",
					"V lies in W",
					"the restrictions agree on the simplices inside V")
				b.Take(V)
				b.Show(
					"V is open, holds x, lies in U, and c and d agree on its simplices, which lie inside W",
					SplitConjAll(
						Case(
							"V is open",
							By(nearParts[0])),
						Case(
							"V holds x",
							By(nearParts[1])),
						Case(
							"V lies in W, inside U",
							BySets(nearParts[2], insideU)),
						Case(
							"on a simplex inside V, inside W, the restrictions are c and d",
							Derive(func(e *Argument) {
								σ := e.FixAs[singularSimplex]("σ")
								inside := e.Assume()
								insideW := e.Have(
									"σ, a simplex of K inside V, lies inside W",
									"σ ∈ singular_restricted_set(K, W).simplices(j)",
									Simp(Fwd(singular_set.RestrictedSetDef)),
									BySets(e.Simplified(inside, Fwd(singular_set.RestrictedSetDef)), nearParts[2]))
								simplices := e.TermAs[Set[singularSimplex]]("singular_restricted_set(K, W).simplices(j)")
								zero := e.TermAs[Real]("&0")
								e.Show(
									"so c and d agree at σ",
									By(
										inside,
										nearParts[3],
										singular_cohomology.RestrictionDef,
										functions.NormalizeOnIn.At(simplices, zero, c, σ),
										functions.NormalizeOnIn.At(simplices, zero, d, σ),
										insideW))
							}))))
			}))
		a.Show(
			"so c and d have the same class over U",
			By(
				cParts[1],
				dParts[1],
				agreeNear,
				GroupPremises(
					manifold, inSingular, open, cParts[0], dParts[0], At(LocalClassEq, M, K, U, j, c, d))))
	}),
})}

// LocalQuotientGlue — on a manifold, elements g(W) of the local quotients
// over the members W of an open cover of an open set U that restrict to the
// same class on every overlap are the restrictions of one element over U.
// Choose a cochain γ(W) of class g(W) on each member and a locally finite
// partition of unity φ on the open submanifold U subordinate to the cover,
// and let c take at a simplex inside U the sum, over the members whose weight
// is not zero at its first vertex, of that weight times γ(W). A point x of a
// member V has a neighbourhood on which only finitely many weights are
// anywhere not zero; each of those weights vanishes near x or has x in its
// member, and then γ(W) agrees with γ(V) near x (LocalClassEq on the
// overlap). On the common neighbourhood of these finitely many, c is γ(V),
// the weights summing to one; so c restricts to the class g(V) on V.
var LocalQuotientGlue = localQuotientGlueThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientGlue",
	Key:  "prop_1e61aa8102c01167",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀j:num. " +
			"∀U:set(A). " +
			"∀𝒱:set(set(A)). " +
			"∀g:(set(A) → num → set(((num → real) → A) → real)).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"U ∈ M.topology",
			"𝒱 ⊆ M.topology",
			"⋃𝒱 = U",
			"∀W:set(A). W ∈ 𝒱 ⇒ g(W) ∈ «localQuotient»(W).terms(j)",
			"∀W W':set(A). " +
				"    W ∈ 𝒱 ∧ W' ∈ 𝒱 ⇒ " +
				"    «quotientRestrict»(j, mk_morphism(W ∩ W', W, ⊤), g(W)) = " +
				"    «quotientRestrict»(j, mk_morphism(W ∩ W', W', ⊤), g(W'))",
		},
		Conclusion: "∃s:(num → set(((num → real) → A) → real)). " +
			"    s ∈ «localQuotient»(U).terms(j) ∧ " +
			"    (∀W:set(A). W ∈ 𝒱 ⇒ «quotientRestrict»(j, mk_morphism(W, U, ⊤), s) = g(W))",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
		j *Expr[Nat],
		U *Expr[Set[A]],
		open Fact,
		𝒱 *Expr[Set[Set[A]]],
		membersOpen, union Fact,
		g *Arrow[Set[A], cochainCosets],
		inQuotients, compatible Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		parts := open_site.OpenSiteParts.At(T)
		quotients := a.Conjuncts(
			GroupPremises(topology, inSingular, singular_local_cochain.LocalQuotientComplex.At(T, K)),
			"over an open set the local quotient is a cochain complex the classes "+
				"map onto, and maps keeping the locally zero cochains pass to it",
			"restricting a class along an inclusion gives the class of the restriction")
		cochains := a.Conjuncts(
			GroupPremises(inSingular, singular_local_cochain.LocalCochainPresheaf.At(T, K)),
			"in each degree the local cochains are a presheaf of modules",
			"restriction along an inclusion is a cochain map keeping the locally zero cochains")
		restricts := a.Have(
			"restricting the class of a cochain to a smaller open set gives the class of its restriction there",
			Statement{
				Binders: "∀X Y:set(A). ∀e:(((num → real) → A) → real).",
				Hypotheses: []string{
					"X ∈ M.topology",
					"Y ∈ M.topology",
					"X ⊆ Y",
					"e ∈ «localCochains»(Y).terms(j)",
				},
				Conclusion: "«quotientRestrict»(j, mk_morphism(X, Y, ⊤), «localClass»(Y, j, e)) = " +
					"«localClass»(X, j, singular_cochain_restriction(singular_restricted_set(K, X), j, e)) ∧ " +
					"singular_cochain_restriction(singular_restricted_set(K, X), j, e) ∈ «localCochains»(X).terms(j)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("X")
				b.FixAs[Set[A]]("Y")
				e := b.FixAs[singularCochain]("e")
				given := b.Conjuncts(
					b.Assume(),
					"X is open",
					"Y is open",
					"X lies in Y",
					"e is a cochain over Y")
				inclusion := b.TermAs[openInclusion]("mk_morphism(X, Y, ⊤)")
				morphism := b.Have(
					"the inclusion of X in Y is a morphism of the open site",
					"mk_morphism(X, Y, ⊤) ∈ open_site(M.topology).morphisms",
					By(given[0], given[1], given[2], parts))
				restriction := b.Conjuncts(
					GroupPremises(morphism, cochains[1].At(inclusion)),
					"restriction to X is a cochain map",
					"keeping the locally zero cochains")
				b.Show(
					"the class of e restricts to the class of its restriction, a cochain over X",
					By(
						given[3],
						morphism,
						quotients[1].At(inclusion, j, e),
						cochain_complex.CochainMapIn.Read(restriction[0]).At(j, e)))
			}))
		restrictInside := a.Have(
			"on a simplex of K inside a part of X the restriction of a cochain to X is the cochain",
			Statement{
				Binders:    "∀X Y:set(A). ∀e:(((num → real) → A) → real). ∀σ:((num → real) → A).",
				Hypotheses: []string{"Y ⊆ X", "σ ∈ singular_restricted_set(K, Y).simplices(j)"},
				Conclusion: "singular_cochain_restriction(singular_restricted_set(K, X), j, e, σ) = e(σ)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("X")
				b.FixAs[Set[A]]("Y")
				e := b.FixAs[singularCochain]("e")
				σ := b.FixAs[singularSimplex]("σ")
				inside := b.Conjuncts(
					b.Assume(),
					"Y lies in X",
					"σ is a simplex of K inside Y")
				insideX := b.Have(
					"so σ is a simplex of K inside X",
					"σ ∈ singular_restricted_set(K, X).simplices(j)",
					Simp(Fwd(singular_set.RestrictedSetDef)),
					BySets(inside[0], b.Simplified(inside[1], Fwd(singular_set.RestrictedSetDef))))
				b.Show(
					"so the restriction keeps the value of e at σ",
					By(
						insideX,
						singular_cohomology.RestrictionDef,
						functions.NormalizeOnIn.At(
							b.TermAs[Set[singularSimplex]]("singular_restricted_set(K, X).simplices(j)"),
							b.TermAs[Real]("&0"),
							e,
							σ)))
			}))
		classesEach := a.Have(
			"every g(W) is the class of a cochain over W",
			Statement{
				Binders:    "∀W:set(A).",
				Hypotheses: []string{"W ∈ 𝒱"},
				Conclusion: "∃c:(((num → real) → A) → real). " +
					"    c ∈ «localCochains»(W).terms(j) ∧ g(W) = «localClass»(W, j, c)",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Set[A]]("W")
				member := b.Assume()
				openW := b.Have(
					"W is open",
					"W ∈ M.topology",
					BySets(member, membersOpen))
				b.Show(
					"g(W) is an element of the quotient over W",
					By(GroupPremises(
						manifold,
						inSingular,
						openW,
						b.Simplified(GroupPremises(member, inQuotients.At(W))),
						At(LocalQuotientClass, M, K, W, j, b.TermAs[cochainCosets]("g(W)")))))
			}))
		_, representatives := a.ObtainAs[Fun[Set[A], singularCochain]](
			"choose a cochain γ(W) of class g(W) on each member W",
			"∃γ:(set(A) → ((num → real) → A) → real). ∀W:set(A). "+
				"    W ∈ 𝒱 ⇒ γ(W) ∈ «localCochains»(W).terms(j) ∧ g(W) = «localClass»(W, j, γ(W))",
			By(classesEach))
		overlaps := a.Have(
			"every point of an overlap W ∩ V has an open neighbourhood inside it on which γ(W) and γ(V) agree",
			Statement{
				Binders:    "∀W V:set(A). ∀x:A.",
				Hypotheses: []string{"W ∈ 𝒱", "V ∈ 𝒱", "x ∈ W ∩ V"},
				Conclusion: "∃N:set(A). " +
					"    N ∈ M.topology ∧ " +
					"    x ∈ N ∧ " +
					"    N ⊆ W ∩ V ∧ " +
					"    (∀σ:((num → real) → A). σ ∈ singular_restricted_set(K, N).simplices(j) ⇒ γ(W, σ) = γ(V, σ))",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Set[A]]("W")
				V := b.FixAs[Set[A]]("V")
				b.FixAs[A]("x")
				given := b.Conjuncts(
					b.Assume(),
					"W is a member",
					"V is a member",
					"x lies in both")
				wRep := b.Conjuncts(
					GroupPremises(given[0], representatives.At(W)),
					"γ(W) is a cochain over W",
					"g(W) is its class")
				vRep := b.Conjuncts(
					GroupPremises(given[1], representatives.At(V)),
					"γ(V) is a cochain over V",
					"g(V) is its class")
				openW := b.Have(
					"W is open",
					"W ∈ M.topology",
					BySets(given[0], membersOpen))
				openV := b.Have(
					"V is open",
					"V ∈ M.topology",
					BySets(given[1], membersOpen))
				overlap := b.Have(
					"W ∩ V is open",
					"W ∩ V ∈ M.topology",
					By(openW, openV, At(topological_space.InterOpen.Read(topology), W, V)))
				inBoth := b.Have(
					"W ∩ V lies in W and in V",
					"W ∩ V ⊆ W ∧ W ∩ V ⊆ V",
					BySets())
				WV := b.TermAs[Set[A]]("W ∩ V")
				γW := b.TermAs[singularCochain]("γ(W)")
				γV := b.TermAs[singularCochain]("γ(V)")
				fromW := b.Conjuncts(
					GroupPremises(overlap, openW, inBoth, wRep[0], restricts.At(WV, W, γW)),
					"restricting g(W) to W ∩ V gives the class of the restriction of γ(W)",
					"which is a cochain over W ∩ V")
				fromV := b.Conjuncts(
					GroupPremises(overlap, openV, inBoth, vRep[0], restricts.At(WV, V, γV)),
					"restricting g(V) to W ∩ V gives the class of the restriction of γ(V)",
					"which is a cochain over W ∩ V")
				same := b.Have(
					"the restrictions of γ(W) and γ(V) to W ∩ V have the same class there",
					"«localClass»(W ∩ V, "+
						"    j, "+
						"    singular_cochain_restriction(singular_restricted_set(K, W ∩ V), j, γ(W))) = "+
						"«localClass»(W ∩ V, j, singular_cochain_restriction(singular_restricted_set(K, W ∩ V), j, γ(V)))",
					By(GroupPremises(given[0], given[1], compatible.At(W, V)), wRep[1], vRep[1], fromW[0], fromV[0]))
				N, near := b.ObtainAs[Set[A]](
					"x has an open neighbourhood N inside W ∩ V on whose simplices the restrictions agree",
					"∃N:set(A). "+
						"    N ∈ M.topology ∧ "+
						"    x ∈ N ∧ "+
						"    N ⊆ W ∩ V ∧ "+
						"    (∀σ:((num → real) → A). "+
						"        σ ∈ singular_restricted_set(K, N).simplices(j) ⇒ "+
						"        singular_cochain_restriction(singular_restricted_set(K, W ∩ V), j, γ(W), σ) = "+
						"        singular_cochain_restriction(singular_restricted_set(K, W ∩ V), j, γ(V), σ))",
					By(
						same,
						given[2],
						GroupPremises(
							manifold,
							inSingular,
							overlap,
							fromW[1],
							fromV[1],
							At(
								LocalClassEq,
								M,
								K,
								WV,
								j,
								b.TermAs[singularCochain](
									"singular_cochain_restriction(singular_restricted_set(K, W ∩ V), j, γ(W))"),
								b.TermAs[singularCochain](
									"singular_cochain_restriction(singular_restricted_set(K, W ∩ V), j, γ(V))")))))
				nearParts := b.Conjuncts(
					near,
					"N is open",
					"x lies in N",
					"N lies in W ∩ V",
					"the restrictions agree on the simplices inside N")
				b.Take(N)
				b.Show(
					"N is open, holds x, lies in W ∩ V, and on its simplices the restrictions are γ(W) and γ(V)",
					SplitConjAll(
						Case(
							"N is open",
							By(nearParts[0])),
						Case(
							"N holds x",
							By(nearParts[1])),
						Case(
							"N lies in W ∩ V",
							By(nearParts[2])),
						Case(
							"a simplex inside N lies inside W ∩ V",
							Derive(func(c *Argument) {
								σ := c.FixAs[singularSimplex]("σ")
								inside := c.Assume()
								c.Show(
									"so γ(W) and γ(V) agree at σ",
									By(
										inside,
										nearParts[3],
										GroupPremises(nearParts[2], inside, restrictInside.At(WV, N, γW, σ)),
										GroupPremises(nearParts[2], inside, restrictInside.At(WV, N, γV, σ))))
							}))))
			}))
		φ, partition := a.ObtainAs[Fun2[Set[A], A, Real]](
			"a locally finite partition of unity φ on the open submanifold U, subordinate to the members",
			"∃φ:(set(A) → A → real). manifold_locally_finite_partition(open_submanifold(M, U), 𝒱, φ)",
			By(GroupPremises(
				manifold, open, membersOpen, union, smooth_manifold.OpenSubmanifoldPartition.At(M, U, 𝒱))))
		weights := a.Conjuncts(
			GroupPremises(
				manifold, open, partition, smooth_manifold.OpenSubmanifoldPartitionLocal.At(M, U, 𝒱, φ)),
			"near each point of U only finitely many weights are anywhere not zero",
			"a weight vanishes near each point of U outside its member",
			"the weights not zero at a point of U sum to one there")
		firstVertex := a.Have(
			"a simplex inside a set takes its first vertex into it",
			"∀σ:((num → real) → A). ∀X:set(A). image(σ, euclidean_simplex(j)) ⊆ X ⇒ σ(basis_vector(0)) ∈ X",
			BySets(euclidean_simplex.VertexInSimplex.At(j, a.TermAs[Nat]("0")), nat_order.ZeroLessEq.At(j)))
		c, cDef := a.LetAs[singularCochain](
			"c",
			"λσ:((num → real) → A). "+
				"    COND(σ ∈ singular_restricted_set(K, U).simplices(j), "+
				"        Σ_{W∈{W:set(A) | W ∈ 𝒱 ∧ φ(W, σ(basis_vector(0))) ≠ &0}} φ(W, σ(basis_vector(0))) * "+
				"        γ(W, σ), "+
				"        &0)")
		agreeNear := a.Have(
			"c agrees with γ(V) near each point of a member V",
			Statement{
				Binders:    "∀V:set(A). ∀x:A.",
				Hypotheses: []string{"V ∈ 𝒱", "x ∈ V"},
				Conclusion: "∃N:set(A). " +
					"    N ∈ M.topology ∧ " +
					"    x ∈ N ∧ " +
					"    N ⊆ V ∧ " +
					"    (∀σ:((num → real) → A). σ ∈ singular_restricted_set(K, N).simplices(j) ⇒ c(σ) = γ(V, σ))",
			},
			Derive(func(b *Argument) {
				V := b.FixAs[Set[A]]("V")
				x := b.FixAs[A]("x")
				given := b.Conjuncts(
					b.Assume(),
					"V is a member",
					"x lies in V")
				openV := b.Have(
					"V is open",
					"V ∈ M.topology",
					BySets(given[0], membersOpen))
				insideU := b.Have(
					"V lies in U",
					"V ⊆ U",
					BySets(given[0], union))
				inU := b.Have(
					"x lies in U",
					"x ∈ U",
					BySets(given[1], insideU))
				O, finitelyMany := b.UnpackAs[Set[A]](GroupPremises(inU, weights[0].At(x)), "O")
				near := b.Conjuncts(
					finitelyMany,
					"O is open",
					"x lies in O",
					"O lies in U",
					"only finitely many weights are anywhere not zero on O")
				termsNear := b.Have(
					"for each member W, x has an open neighbourhood on whose "+
						"simplices the term of W is the same with γ(W) as with γ(V)",
					Statement{
						Binders:    "∀W:set(A).",
						Hypotheses: []string{"W ∈ 𝒱"},
						Conclusion: "∃N:set(A). " +
							"    N ∈ M.topology ∧ " +
							"    x ∈ N ∧ " +
							"    (∀σ:((num → real) → A). " +
							"        σ ∈ singular_restricted_set(K, N).simplices(j) ⇒ " +
							"        φ(W, σ(basis_vector(0))) * γ(W, σ) = φ(W, σ(basis_vector(0))) * γ(V, σ))",
					},
					Derive(func(d *Argument) {
						W := d.FixAs[Set[A]]("W")
						member := d.Assume()
						d.Cases(d.Term("x ∈ W"))
						d.When(
							"x lies in W ∩ V, where γ(W) and γ(V) agree near x",
							func(e *Argument, inW Fact) {
								inOverlap := e.Have(
									"x lies in W ∩ V",
									"x ∈ W ∩ V",
									BySets(inW, given[1]))
								N, agree := e.UnpackAs[Set[A]](
									GroupPremises(member, given[0], inOverlap, overlaps.At(W, V, x)),
									"N")
								agreeParts := e.Conjuncts(
									agree,
									"N is open",
									"x lies in N",
									"N lies in W ∩ V",
									"γ(W) and γ(V) agree on the simplices inside N")
								e.Take(N)
								e.Show(
									"on the simplices inside N the two terms agree",
									By(agreeParts[0], agreeParts[1], agreeParts[3]))
							})
						d.Otherwise(
							"x lies outside W, so the weight of W vanishes near x",
							func(e *Argument, outside Fact) {
								O2, vanishes := e.ObtainAs[Set[A]](
									"the weight of W vanishes on an open neighbourhood O' of x",
									"∃O':set(A). O' ∈ M.topology ∧ x ∈ O' ∧ O' ⊆ U ∧ (∀y:A. y ∈ O' ⇒ φ(W, y) = &0)",
									By(outside, GroupPremises(member, inU, weights[1].At(W, x))))
								vanishParts := e.Conjuncts(
									vanishes,
									"O' is open",
									"x lies in O'",
									"O' lies in U",
									"the weight of W vanishes on O'")
								e.Take(O2)
								e.Show(
									"O' is open, holds x, and both terms vanish on its simplices",
									SplitConjAll(
										Case(
											"O' is open",
											By(vanishParts[0])),
										Case(
											"O' holds x",
											By(vanishParts[1])),
										Case(
											"the weight of W vanishes at the first vertex of a simplex inside O'",
											Derive(func(f *Argument) {
												σ := f.FixAs[singularSimplex]("σ")
												inside := f.Conjuncts(
													f.Simplified(f.Assume(), Fwd(singular_set.RestrictedSetDef)),
													"σ is a simplex of K",
													"σ lies inside O'")
												zero := f.Have(
													"the weight of W vanishes at the first vertex of σ",
													"φ(W, σ(basis_vector(0))) = &0",
													By(vanishParts[3], GroupPremises(inside[1], firstVertex.At(σ, O2))))
												f.Show(
													"so both terms vanish",
													ByArith(zero))
											}))))
							})
					}))
				_, chosen := b.ObtainAs[Fun[Set[A], Set[A]]](
					"choose such a neighbourhood ν(W) for each member W",
					"∃ν:(set(A) → set(A)). ∀W:set(A). "+
						"    W ∈ 𝒱 ⇒ "+
						"    ν(W) ∈ M.topology ∧ "+
						"    x ∈ ν(W) ∧ "+
						"    (∀σ:((num → real) → A). "+
						"        σ ∈ singular_restricted_set(K, ν(W)).simplices(j) ⇒ "+
						"        φ(W, σ(basis_vector(0))) * γ(W, σ) = φ(W, σ(basis_vector(0))) * γ(V, σ))",
					By(termsNear))
				cutting := b.TermAs[Set[Set[A]]](
					"insert(O ∩ V, image(ν, {W:set(A) | W ∈ 𝒱 ∧ (∃y:A. y ∈ O ∧ φ(W, y) ≠ &0)}))")
				N, nDef := b.LetAs[Set[A]](
					"N",
					"⋂insert(O ∩ V, image(ν, {W:set(A) | W ∈ 𝒱 ∧ (∃y:A. y ∈ O ∧ φ(W, y) ≠ &0)}))")
				openOV := b.Have(
					"O ∩ V is open",
					"O ∩ V ∈ M.topology",
					By(near[0], openV, At(topological_space.InterOpen.Read(topology), O, V)))
				finiteFamily := b.Have(
					"O ∩ V and the ν(W) for the weights not zero somewhere on O are finitely many",
					"finite(insert(O ∩ V, image(ν, {W:set(A) | W ∈ 𝒱 ∧ (∃y:A. y ∈ O ∧ φ(W, y) ≠ &0)})))",
					By(near[3], finite_set.FiniteInsert, finite_set.FiniteImage))
				neighbourhoods := b.Have(
					"each ν(W) is an open set holding x",
					"∀W:set(A). W ∈ 𝒱 ⇒ ν(W) ∈ M.topology ∧ x ∈ ν(W)",
					By(chosen))
				openFamily := b.Have(
					"they are open sets",
					"insert(O ∩ V, image(ν, {W:set(A) | W ∈ 𝒱 ∧ (∃y:A. y ∈ O ∧ φ(W, y) ≠ &0)})) ⊆ M.topology",
					Simp(Fwd(set_order.InsertSubset), Fwd(set_image.ImageSubsetIff)),
					BySets(openOV, neighbourhoods))
				openN := b.Have(
					"so their intersection N is open",
					"N ∈ M.topology",
					By(
						nDef,
						finiteFamily,
						set_algebra.InsertNotEmpty,
						openFamily,
						At(topological_space.IntersOpen.Read(topology), cutting)))
				pointsOfN := b.Have(
					"the points of N are those of O ∩ V lying in each of those ν(W)",
					"∀z:A. z ∈ N ⇔ z ∈ O ∩ V ∧ (∀W:set(A). W ∈ 𝒱 ∧ (∃y:A. y ∈ O ∧ φ(W, y) ≠ &0) ⇒ z ∈ ν(W))",
					Simp(
						Fwd(nDef),
						Fwd(set_algebra.IntersInsert),
						Fwd(set_basic.InInter),
						Fwd(set_basic.InInters),
						Fwd(set_image.ForallInImage)),
					BySets())
				insideN := b.Have(
					"a simplex inside N lies inside O, inside V, and "+
						"inside ν(W) for every weight not zero somewhere on O",
					Statement{
						Binders:    "∀σ:((num → real) → A).",
						Hypotheses: []string{"image(σ, euclidean_simplex(j)) ⊆ N"},
						Conclusion: "image(σ, euclidean_simplex(j)) ⊆ O ∧ " +
							"image(σ, euclidean_simplex(j)) ⊆ V ∧ " +
							"(∀W:set(A). W ∈ 𝒱 ∧ (∃y:A. y ∈ O ∧ φ(W, y) ≠ &0) ⇒ image(σ, euclidean_simplex(j)) ⊆ ν(W))",
					},
					BySets(pointsOfN))
				b.Take(N)
				b.Show(
					"N is open, holds x, lies in V, and on its simplices c is γ(V)",
					SplitConjAll(
						Case(
							"N is open",
							By(openN)),
						Case(
							"x lies in O, in V and in every ν(W)",
							BySets(pointsOfN, near[1], given[1], neighbourhoods)),
						Case(
							"N lies in V",
							BySets(pointsOfN)),
						Case(
							"at a simplex inside N the weighted sum is γ(V)",
							Derive(func(d *Argument) {
								σ := d.FixAs[singularSimplex]("σ")
								inside := d.Conjuncts(
									d.Simplified(d.Assume(), Fwd(singular_set.RestrictedSetDef)),
									"σ is a simplex of K",
									"σ lies inside N")
								where := d.Conjuncts(
									GroupPremises(inside[1], insideN.At(σ)),
									"σ lies inside O",
									"σ lies inside V",
									"σ lies inside ν(W) for every weight not zero somewhere on O")
								simplexInU := d.Have(
									"σ is a simplex of K inside U",
									"σ ∈ singular_restricted_set(K, U).simplices(j)",
									Simp(Fwd(singular_set.RestrictedSetDef)),
									BySets(inside[0], where[1], insideU))
								vertexIn := d.Have(
									"the first vertex of σ lies in O and in U",
									"σ(basis_vector(0)) ∈ O ∧ σ(basis_vector(0)) ∈ U",
									BySets(where[0], near[2], firstVertex))
								termwise := d.Have(
									"for each member whose weight is not zero at the first vertex, its term is the same with γ(V)",
									Statement{
										Binders:    "∀W:set(A).",
										Hypotheses: []string{"W ∈ {W:set(A) | W ∈ 𝒱 ∧ φ(W, σ(basis_vector(0))) ≠ &0}"},
										Conclusion: "φ(W, σ(basis_vector(0))) * γ(W, σ) = φ(W, σ(basis_vector(0))) * γ(V, σ)",
									},
									Derive(func(e *Argument) {
										W := e.FixAs[Set[A]]("W")
										member := e.Conjuncts(
											e.Assume(),
											"W is a member",
											"its weight is not zero at the first vertex of σ")
										insideNu := e.Have(
											"σ lies inside ν(W), the weight of W being not zero at a point of O",
											"image(σ, euclidean_simplex(j)) ⊆ ν(W)",
											By(member[0], member[1], vertexIn, where[2]))
										e.Show(
											"so the terms agree at σ",
											By(inside[0], insideNu, singular_set.RestrictedSetDef, GroupPremises(member[0], chosen.At(W))))
									}))
								d.Show(
									"c at σ is the weighted sum of the γ(W), which is γ(V) times the sum of the weights",
									CalcEq(
										Leg(
											d.Term(
												"Σ_{W∈{W:set(A) | W ∈ 𝒱 ∧ φ(W, σ(basis_vector(0))) ≠ &0}} φ(W, σ(basis_vector(0))) * γ(W, σ)"),
											"σ lies inside U, where c is the weighted sum of the representatives",
											Simp(Fwd(cDef), Fwd(simplexInU))),
										Leg(
											d.Term(
												"Σ_{W∈{W:set(A) | W ∈ 𝒱 ∧ φ(W, σ(basis_vector(0))) ≠ &0}} φ(W, σ(basis_vector(0))) * γ(V, σ)"),
											"term by term the representatives can be replaced by γ(V)",
											By(termwise, real_sum.Congruence)),
										Leg(
											d.Term(
												"(Σ_{W∈{W:set(A) | W ∈ 𝒱 ∧ φ(W, σ(basis_vector(0))) ≠ &0}} φ(W, σ(basis_vector(0)))) * γ(V, σ)"),
											"γ(V, σ) comes out of the sum",
											By(real_sum.ScalarRight)),
										FinalLeg(
											"the weights at the first vertex sum to one",
											ByArith(GroupPremises(vertexIn, weights[2].At(d.TermAs[A]("σ(basis_vector(0))")))))))
							}))))
			}))
		cIn := a.Have(
			"c is a cochain over U, zero off the simplices inside U",
			"c ∈ «localCochains»(U).terms(j)",
			By(cDef, singular_cohomology.ComplexOfDef))
		onto := a.Simplified(
			GroupPremises(topology, inSingular, open, singular_local_cochain.LocalClassOnto.At(T, K, U, j)))
		a.Take(a.TermAs[cochainCosets]("«localClass»(U, j, c)"))
		a.Show(
			"the class of c lies in the quotient over U and restricts to g(W) on each member W",
			SplitConjAll(
				Case(
					"the class of a cochain over U is an element of the quotient",
					Simp(Rev(onto)),
					By(cIn, set_image.FunInImage)),
				Case(
					"on a member W the class of c restricts to the class of γ(W), which is g(W)",
					Derive(func(b *Argument) {
						W := b.FixAs[Set[A]]("W")
						member := b.Assume()
						openW := b.Have(
							"W is open",
							"W ∈ M.topology",
							BySets(member, membersOpen))
						insideU := b.Have(
							"W lies in U",
							"W ⊆ U",
							BySets(member, union))
						wRep := b.Conjuncts(
							GroupPremises(member, representatives.At(W)),
							"γ(W) is a cochain over W",
							"g(W) is its class")
						toW := b.Conjuncts(
							GroupPremises(openW, open, insideU, cIn, restricts.At(W, U, c)),
							"restricting the class of c to W gives the class of its restriction",
							"which is a cochain over W")
						agreeW := b.Have(
							"every point of W has an open neighbourhood inside "+
								"W on whose simplices the restriction of c is γ(W)",
							Statement{
								Binders:    "∀x:A.",
								Hypotheses: []string{"x ∈ W"},
								Conclusion: "∃N:set(A). " +
									"    N ∈ M.topology ∧ " +
									"    x ∈ N ∧ " +
									"    N ⊆ W ∧ " +
									"    (∀σ:((num → real) → A). " +
									"        σ ∈ singular_restricted_set(K, N).simplices(j) ⇒ " +
									"        singular_cochain_restriction(singular_restricted_set(K, W), j, c, σ) = γ(W, σ))",
							},
							Derive(func(d *Argument) {
								x := d.FixAs[A]("x")
								inW := d.Assume()
								N, near := d.UnpackAs[Set[A]](GroupPremises(member, inW, agreeNear.At(W, x)), "N")
								nearParts := d.Conjuncts(
									near,
									"N is open",
									"x lies in N",
									"N lies in W",
									"c is γ(W) on the simplices inside N")
								d.Take(N)
								d.Show(
									"N is open, holds x, lies in W, and the restriction of c is c there",
									SplitConjAll(
										Case(
											"N is open",
											By(nearParts[0])),
										Case(
											"N holds x",
											By(nearParts[1])),
										Case(
											"N lies in W",
											By(nearParts[2])),
										Case(
											"a simplex inside N lies inside W, where the restriction of c is c",
											Derive(func(e *Argument) {
												σ := e.FixAs[singularSimplex]("σ")
												inside := e.Assume()
												e.Show(
													"so the restriction of c is γ(W) at σ",
													By(inside, nearParts[3], GroupPremises(nearParts[2], inside, restrictInside.At(W, N, c, σ))))
											}))))
							}))
						γW := b.TermAs[singularCochain]("γ(W)")
						restricted := b.TermAs[singularCochain](
							"singular_cochain_restriction(singular_restricted_set(K, W), j, c)")
						b.Show(
							"so the class of c restricts to the class of γ(W), which is g(W)",
							By(
								toW[0],
								wRep[1],
								agreeW,
								GroupPremises(
									manifold,
									inSingular,
									openW,
									toW[1],
									wRep[0],
									At(LocalClassEq, M, K, W, j, restricted, γW))))
					}))))
	}),
})}

// LocalQuotientSheaf — on a manifold, for K a simplicial subset of the
// singular set with its faces and degeneracies, the local quotients are a
// sheaf of cochain complexes on the open sets. They are complexes and in each
// degree presheaves of modules whose coboundaries commute with restriction
// (LocalQuotientPresheafComplex); a sheaf of sets on the open site is a sheaf
// of the topology (OpenSiteCoverage), and each degree is one: a presheaf of
// the topology (OpenSitePresheaf), whose elements are determined by their
// restrictions to an open cover (LocalQuotientSeparated) and glue from
// restrictions agreeing on the overlaps (LocalQuotientGlue).
var LocalQuotientSheaf = localQuotientSheafThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientSheaf",
	Key:  "prop_ed92c110f75d2451",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{"simplicial_subset(singular_set(M.topology), K)"},
		Conclusion: "site_sheaf_complex(real_ring, " +
			"    open_site(M.topology), " +
			"    open_site_coverage(M.topology), " +
			"    «localQuotient», " +
			"    «quotientRestrict»)",
	}, func(a *Argument, manifold Fact, K *Expr[SimplicialOps[singularSimplex]], inSingular Fact) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		parts := open_site.OpenSiteParts.At(T)
		layers := a.Conjuncts(
			GroupPremises(manifold, inSingular, At(LocalQuotientPresheafComplex, M, K)),
			"over an open set the local quotient is a cochain complex",
			"in each degree the local quotients are a presheaf of modules",
			"the coboundaries commute with restriction")
		coverage := a.Conjuncts(
			GroupPremises(topology, open_site.OpenSiteCoverage.At[A, cochainCosets](T)),
			"the covering families are a coverage of the open site",
			"a sheaf of sets on the open site is a sheaf of the topology")
		a.Show(
			"complexes over the open sets, a sheaf of modules in "+
				"each degree, with coboundaries commuting with restriction",
			site.SiteSheafComplexDef.Intro(
				Case(
					"over each open set the local quotient is a cochain complex",
					By(layers[0], parts)),
				Case(
					"in each degree the local quotients are a sheaf of modules",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						elements := b.TermAs[Fun2[Set[A], cochainCosets, Bool]](
							"λU:set(A). complex_module(«localQuotient»(U), j).carrier")
						restriction := b.TermAs[Fun2[openInclusion, cochainCosets, cochainCosets]]("«quotientRestrict»(j)")
						sets := b.Have(
							"the elements of degree j are a presheaf of sets on the open site",
							"site_presheaf(open_site(M.topology), "+
								"    λU:set(A). complex_module(«localQuotient»(U), j).carrier, "+
								"    «quotientRestrict»(j))",
							By(layers[1].At(j), site.ModulePresheafSets))
						b.Show(
							"a presheaf of modules whose elements are a sheaf of the topology",
							Unfold(site.ModuleSiteSheafDef),
							SplitConj(
								Case(
									"a presheaf of modules",
									By(layers[1].At(j))),
								Case(
									"whose elements are a sheaf of sets on the site, that is a sheaf of the topology",
									Simp(Fwd(coverage[1])),
									presheaf.Sheaf.Intro(
										Case(
											"restricting along the inclusions, a presheaf of the topology",
											By(topology, sets, At(open_site.OpenSitePresheaf, T, elements, restriction))),
										Case(
											"elements agreeing on the members of an open cover are equal",
											Derive(func(c *Argument) {
												U := c.FixAs[Set[A]]("U")
												𝒱 := c.FixAs[Set[Set[A]]]("𝒱")
												s := c.FixAs[cochainCosets]("s")
												t := c.FixAs[cochainCosets]("t")
												given := c.Assume()
												c.Show(
													"by the locality of the local quotients",
													By(
														manifold,
														inSingular,
														given,
														chain_complex.ComplexModuleDef,
														At(LocalQuotientSeparated, M, K, j, U, 𝒱, s, t)))
											})),
										Case(
											"elements agreeing on the overlaps of an open cover glue",
											Derive(func(c *Argument) {
												U := c.FixAs[Set[A]]("U")
												𝒱 := c.FixAs[Set[Set[A]]]("𝒱")
												g := c.FixAs[Fun[Set[A], cochainCosets]]("g")
												given := c.Assume()
												c.Show(
													"by the gluing of the local quotients",
													By(
														manifold,
														inSingular,
														given,
														chain_complex.ComplexModuleDef,
														At(LocalQuotientGlue, M, K, j, U, 𝒱, g)))
											}))))))
					})),
				Case(
					"the coboundaries commute with restriction",
					By(layers[2]))))
	}),
})}
