// resolution.go — the local cochain quotients resolve the locally constant
// functions. Taking a locally constant function's values at the vertices is a
// map of sheaves into the 0-cocycles of the local quotients. Where the points have small neighbourhoods on whose 0-simplices
// the 0-cocycles are constant, that map is one-to-one and onto; where they
// have small neighbourhoods with acyclic cochains, the quotients are locally
// exact in positive degree (LocalQuotientResolution). The balls of a
// compatible chart with convex image are such neighbourhoods for the
// continuous and for the smooth singular simplices (ContinuousBall,
// SmoothBall), so their local quotients resolve the locally constant
// functions (LocalCochainResolution).

package singular_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_singular"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_local_cochain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/connected"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/registry"
)

// VertexAugmentationMap — on a manifold, for K a simplicial subset of the
// singular set, taking a locally constant function's values at the vertices
// and passing to the local quotient is a map of sheaves into the 0-cocycles.
// The vertex cochain is linear, and its class is a cocycle: near each point
// the function is constant on an open V, and on an edge inside V the
// coboundary is the difference of two equal values (singular_cohomology.EdgeCoboundary), so the
// coboundary's class is that of zero (LocalClassEq). Restricting the function
// restricts the vertex cochain, a vertex of a simplex inside the smaller set
// lying there.
var VertexAugmentationMap = vertexAugmentationMapThm{family.Add(registry.ProofEntry{
	Name: "VertexAugmentationMap",
	Key:  "prop_ed63e3aa7604530e",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{"simplicial_subset(singular_set(M.topology), K)"},
		Conclusion: "site_sheaf_map(real_ring, " +
			"    open_site(M.topology), " +
			"    «constants», " +
			"    «constantRestrict», " +
			"    λW:set(A). " +
			"        restrict_module(complex_module(«localQuotient»(W), 0), " +
			"            cocycles(«localQuotient»(W), 0)), " +
			"    «quotientRestrict»(0), " +
			"    «vertexAugmentation»)",
	}, func(a *Argument, manifold Fact, K *Expr[SimplicialOps[singularSimplex]], inSingular Fact) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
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
		constants := a.Have(
			"the locally constant functions are a presheaf of real modules",
			"module_site_presheaf(real_ring, open_site(M.topology), «constants», «constantRestrict»)",
			By(open_site.LocallyConstantRealSheaf.Read(topology), site.ModuleSheafPresheaf))
		a.Show(
			"the vertex class is linear into the 0-cocycles and commutes with restriction",
			site.SiteSheafMapDef.Intro(
				Case(
					"over each open set it is linear into the 0-cocycles",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						open := b.Assume()
						onU := b.Conjuncts(
							GroupPremises(open, quotients[0].At(U)),
							"the locally zero cochains over U are a subcomplex",
							"the local quotient over U is a cochain complex",
							"taking classes is a cochain map onto it",
							"every element of it is a class",
							"a cochain map keeping the locally zero cochains passes to it")
						vertexCochain := b.TermAs[Fun[Fun[A, Real], singularCochain]](
							"λs:(A → real). λσ:((num → real) → A). " +
								"    COND(σ ∈ singular_restricted_set(K, U).simplices(0), s(σ(basis_vector(0))), &0)")
						constantsU := b.TermAs[module_record.ModuleOps[Real, Fun[A, Real]]]("«constants»(U)")
						cochainsU := b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(U)")
						quotientU := b.TermAs[chain_complex.ComplexOps[Real, cochainCosets]]("«localQuotient»(U)")
						classU := b.TermAs[Fun2[Nat, singularCochain, cochainCosets]]("«localClass»(U)")
						vertexLinear := b.Have(
							"taking values at the vertices is linear",
							"module_homomorphism(real_ring, "+
								"    «constants»(U), "+
								"    complex_module(«localCochains»(U), 0), "+
								"    λs:(A → real). λσ:((num → real) → A). "+
								"        COND(σ ∈ singular_restricted_set(K, U).simplices(0), s(σ(basis_vector(0))), &0))",
							module_homomorphism.ModuleHomomorphismDef.Intro(
								Case(
									"the locally constant functions on U are a module",
									By(open, parts, Read(site.ModulePresheafModule, constants).At(U))),
								Case(
									"the 0-cochains inside U are a module",
									By(open, parts, Read(site.ModulePresheafModule, b.Simplified(cochains[0].At(zero))).At(U))),
								Case(
									"a vertex cochain vanishes off the 0-simplices inside U",
									BySets()),
								Case(
									"the vertex cochain of a sum is the sum of the vertex cochains",
									Derive(func(c *Argument) {
										c.FixAs[Fun[A, Real]]("u")
										c.FixAs[Fun[A, Real]]("v")
										c.Assume()
										c.Do(Funext())
										c.FixAs[singularSimplex]("σ")
										c.Cases(c.Term("σ ∈ singular_restricted_set(K, U).simplices(0)"))
										c.When(
											"at a 0-simplex inside U the vertex lies in U",
											func(d *Argument, inside Fact) {
												d.Show(
													"both sides add the two values at the vertex",
													BySets(inside, euclidean_simplex.SimplexZeroPoint, singular_set.RestrictedSetDef))
											})
										c.Otherwise(
											"elsewhere both sides vanish",
											func(d *Argument, outside Fact) {
												d.Show(
													"zero plus zero is zero",
													ByArith(outside))
											})
									})),
								Case(
									"the vertex cochain of a multiple is the multiple of the vertex cochain",
									Derive(func(c *Argument) {
										c.FixAs[Real]("r")
										c.FixAs[Fun[A, Real]]("u")
										c.Assume()
										c.Do(Funext())
										c.FixAs[singularSimplex]("σ")
										c.Cases(c.Term("σ ∈ singular_restricted_set(K, U).simplices(0)"))
										c.When(
											"at a 0-simplex inside U the vertex lies in U",
											func(d *Argument, inside Fact) {
												d.Show(
													"both sides scale the value at the vertex",
													BySets(inside, euclidean_simplex.SimplexZeroPoint, singular_set.RestrictedSetDef))
											})
										c.Otherwise(
											"elsewhere both sides vanish",
											func(d *Argument, outside Fact) {
												d.Show(
													"a multiple of zero is zero",
													ByArith(outside))
											})
									}))))
						cocycle := b.Have(
							"the vertex class of a locally constant function is a 0-cocycle",
							Statement{
								Binders:    "∀s:(A → real).",
								Hypotheses: []string{"s ∈ «constants»(U).carrier"},
								Conclusion: "«vertexAugmentation»(U, s) ∈ cocycles(«localQuotient»(U), 0)",
							},
							Derive(func(c *Argument) {
								s := c.FixAs[Fun[A, Real]]("s")
								inConstants := c.Assume()
								locallyConstant := c.Conjuncts(
									c.Unfolded(inConstants, open_site.LocallyConstantSheafDef),
									"s is a function on U",
									"s is locally constant on U")
								v, vDef := c.LetAs[singularCochain](
									"v",
									"λσ:((num → real) → A). "+
										"    COND(σ ∈ singular_restricted_set(K, U).simplices(0), s(σ(basis_vector(0))), &0)")
								vIn := c.Have(
									"v is a 0-cochain inside U",
									"v ∈ «localCochains»(U).terms(0)",
									By(
										vDef,
										inConstants,
										module_homomorphism.HomIn.At(
											realRing,
											constantsU,
											c.TermAs[module_record.ModuleOps[Real, singularCochain]](
												"complex_module(«localCochains»(U), 0)"),
											vertexCochain,
											s)))
								vanishes := c.Have(
									"near each point of U the coboundary of v vanishes on the edges",
									Statement{
										Binders:    "∀x:A.",
										Hypotheses: []string{"x ∈ U"},
										Conclusion: "∃V:set(A). " +
											"    V ∈ M.topology ∧ " +
											"    x ∈ V ∧ " +
											"    V ⊆ U ∧ " +
											"    (∀σ:((num → real) → A). " +
											"        σ ∈ K.simplices(1) ∧ image(σ, euclidean_simplex(1)) ⊆ V ⇒ " +
											"        «localCochains»(U).d(0, v, σ) = &0)",
									},
									Derive(func(d *Argument) {
										d.FixAs[A]("x")
										inU := d.Assume()
										V, constantNear := d.ObtainAs[Set[A]](
											"s is constant on an open V around x inside U",
											"∃V:set(A). V ∈ M.topology ∧ x ∈ V ∧ V ⊆ U ∧ (∀y:A. y ∈ V ⇒ s(y) = s(x))",
											By(inU, locallyConstant[1], connected.LocallyConstantOnDef))
										near := d.Conjuncts(
											constantNear,
											"V is open",
											"x lies in V",
											"V lies in U",
											"s is constant on V")
										d.Take(V)
										d.Show(
											"V is such a neighbourhood",
											SplitConj(
												Case(
													"V is an open neighbourhood of x inside U",
													By(near[0], near[1], near[2])),
												Case(
													"on an edge inside V the coboundary of v vanishes",
													Derive(func(e *Argument) {
														σ := e.FixAs[singularSimplex]("σ")
														inV := e.Assume()
														closed := e.Conjuncts(
															e.Unfolded(
																e.Have(
																	"the simplices of K inside V are closed under faces",
																	"sub_simplicial_set(K, singular_restricted_set(K, V).simplices)",
																	By(
																		inSingular,
																		singular_local_cochain.RestrictedSetSubset.At(T, K, V),
																		simplicial_set.SimplicialSubsetClosed)),
																simplicial_set.SubSimplicialSetDef),
															"they are simplices of K",
															"their faces stay inside V",
															"their degeneracies stay inside V")
														faces := e.Have(
															"the two ends of the edge are 0-simplices of K inside V",
															"K.d(1, 0, σ) ∈ singular_restricted_set(K, V).simplices(0) ∧ "+
																"K.d(1, 1, σ) ∈ singular_restricted_set(K, V).simplices(0)",
															By(inV, closed[1].At(zero, zero, σ), closed[1].At(zero, one, σ)))
														ends := e.Have(
															"the edge and its ends lie inside U, the vertices of the ends inside V",
															"σ ∈ singular_restricted_set(K, U).simplices(1) ∧ "+
																"K.d(1, 0, σ) ∈ singular_restricted_set(K, U).simplices(0) ∧ "+
																"K.d(1, 1, σ) ∈ singular_restricted_set(K, U).simplices(0) ∧ "+
																"K.d(1, 0, σ)(basis_vector(0)) ∈ V ∧ "+
																"K.d(1, 1, σ)(basis_vector(0)) ∈ V",
															BySets(near[2], inV, faces, euclidean_simplex.SimplexZeroPoint, singular_set.RestrictedSetDef))
														e.Show(
															"v takes the value s(x) at both ends",
															ByArith(
																ends,
																vDef,
																singular_cohomology.EdgeCoboundary.At(
																	e.TermAs[SimplicialOps[singularSimplex]]("singular_restricted_set(K, U)"), v, σ),
																singular_set.RestrictedSetDef,
																near[3].At(e.TermAs[A]("K.d(1, 0, σ)(basis_vector(0))")),
																near[3].At(e.TermAs[A]("K.d(1, 1, σ)(basis_vector(0))"))))
													}))))
									}))
								afterZero := c.TermAs[Nat]("0 + 1")
								coboundaryTerms := c.Have(
									"the coboundary of v and zero are 1-cochains inside U",
									"«localCochains»(U).d(0, v) ∈ «localCochains»(U).terms(0 + 1) ∧ "+
										"(λσ:((num → real) → A). &0) ∈ «localCochains»(U).terms(0 + 1)",
									Simp(Fwd(singular_cohomology.ComplexOfDef)),
									BySets())
								coboundaryClass := c.Have(
									"so the coboundary of v has the class of zero",
									"«localClass»(U, 0 + 1, «localCochains»(U).d(0, v)) = "+
										"«localClass»(U, 0 + 1, λσ:((num → real) → A). &0)",
									By(
										manifold,
										inSingular,
										open,
										coboundaryTerms,
										vanishes,
										At(
											LocalClassEq,
											M,
											K,
											U,
											afterZero,
											c.TermAs[singularCochain]("«localCochains»(U).d(0, v)"),
											c.TermAs[singularCochain]("λσ:((num → real) → A). &0"))))
								classOfZero := c.Have(
									"the class of zero is the zero of the quotient",
									"«localClass»(U, 0 + 1, λσ:((num → real) → A). &0) = «localQuotient»(U).zero",
									By(
										onU[2],
										cochain_complex.CochainMapHom.At(realRing, cochainsU, quotientU, classU, afterZero),
										module_homomorphism.HomZero,
										singular_cohomology.ComplexOfDef,
										chain_complex.ComplexModuleDef))
								square := c.Have(
									"the class map commutes with the coboundary",
									"«localQuotient»(U).d(0, «localClass»(U, 0, v)) = "+
										"«localClass»(U, 0 + 1, «localCochains»(U).d(0, v))",
									By(
										vIn,
										onU[2],
										cochain_complex.CochainMapSquare.At(realRing, cochainsU, quotientU, classU, zero, v)))
								closedClass := c.Have(
									"the class of v has coboundary zero",
									"«localQuotient»(U).d(0, «localClass»(U, 0, v)) = «localQuotient»(U).zero",
									By(square, coboundaryClass, classOfZero))
								c.Show(
									"a class of the quotient with coboundary zero is a 0-cocycle",
									Simp(Fwd(cochain_complex.CocyclesDef)),
									By(
										closedClass,
										vIn,
										onU[2],
										cochain_complex.CochainMapIn.At(realRing, cochainsU, quotientU, classU, zero, v)))
							}))
						quotientZeroU := b.TermAs[module_record.ModuleOps[Real, cochainCosets]](
							"complex_module(«localQuotient»(U), 0)")
						composite := b.Have(
							"the vertex class is linear into the 0-cochains of the quotient",
							"module_homomorphism(real_ring, "+
								"    «constants»(U), "+
								"    complex_module(«localQuotient»(U), 0), "+
								"    «vertexAugmentation»(U))",
							By(
								onU[2],
								vertexLinear,
								cochain_complex.CochainMapHom.At(realRing, cochainsU, quotientU, classU, zero),
								module_homomorphism.HomCompose.At(
									realRing,
									constantsU,
									b.TermAs[module_record.ModuleOps[Real, singularCochain]]("complex_module(«localCochains»(U), 0)"),
									quotientZeroU,
									vertexCochain,
									b.TermAs[Fun[singularCochain, cochainCosets]]("«localClass»(U, 0)")),
								functions.ComposeApply))
						b.Show(
							"so it is linear into the 0-cocycles",
							By(
								cocycle,
								onU[1],
								composite,
								cochain_complex.CocyclesSubmodule.At(realRing, quotientU, zero),
								module_homomorphism.HomCorestrict.At(
									realRing,
									constantsU,
									quotientZeroU,
									b.TermAs[Fun[Fun[A, Real], cochainCosets]]("«vertexAugmentation»(U)"),
									b.TermAs[Set[cochainCosets]]("cocycles(«localQuotient»(U), 0)"))))
					})),
				Case(
					"restricting a function restricts its vertex class",
					Derive(func(b *Argument) {
						b.FixAs[openInclusion]("f")
						b.FixAs[Fun[A, Real]]("s")
						given := b.Conjuncts(
							b.Assume(),
							"f is an inclusion of open sets",
							"s is locally constant on the target of f")
						vertexIn := b.Have(
							"the vertex cochain of s on the target is a 0-cochain there",
							"(λσ:((num → real) → A). "+
								"    COND(σ ∈ singular_restricted_set(K, f.target).simplices(0), s(σ(basis_vector(0))), &0)) ∈ "+
								"«localCochains»(f.target).terms(0)",
							Simp(Fwd(singular_cohomology.ComplexOfDef)),
							BySets())
						restricted := b.Have(
							"restricted to the source it is the vertex cochain of s restricted to the source",
							"singular_cochain_restriction(singular_restricted_set(K, f.source), "+
								"    0, "+
								"    λσ:((num → real) → A). "+
								"        COND(σ ∈ singular_restricted_set(K, f.target).simplices(0), "+
								"            s(σ(basis_vector(0))), "+
								"            &0)) = "+
								"λσ:((num → real) → A). "+
								"    COND(σ ∈ singular_restricted_set(K, f.source).simplices(0), "+
								"        COND(σ(basis_vector(0)) ∈ f.source, s(σ(basis_vector(0))), &0), "+
								"        &0)",
							Simp(
								Fwd(singular_cohomology.RestrictionDef),
								Fwd(functions.NormalizeOnDef),
								Fwd(singular_set.RestrictedSetDef)),
							Funext(),
							BySets(given[0], euclidean_simplex.SimplexZeroPoint))
						b.Show(
							"restricting the vertex class gives the class of the restricted vertex cochain",
							By(restricted, vertexIn, given[0], quotients[1]))
					}))))
	}),
})}

// ConstantVertexInside — if K holds the constant 0-simplex at every point of
// the space, the constant 0-simplex at a point x of an open set W is a
// 0-simplex of K with image the point x, it lies inside W, and its vertex is
// x: Δ⁰ is the single point e₀ (SimplexZeroPoint).
var ConstantVertexInside = constantVertexInsideThm{family.Add(registry.ProofEntry{
	Name: "ConstantVertexInside",
	Key:  "prop_b9b4a9e80460a85e",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀W:set(A). ∀x:A.",
		Hypotheses: []string{
			"∀y:A. y ∈ ⋃T ⇒ «vertex»(y) ∈ K.simplices(0)",
			"W ∈ T",
			"x ∈ W",
		},
		Conclusion: "«vertex»(x) ∈ K.simplices(0) ∧ " +
			"image(«vertex»(x), euclidean_simplex(0)) = {x} ∧ " +
			"«vertex»(x) ∈ singular_restricted_set(K, W).simplices(0) ∧ " +
			"«vertex»(x)(basis_vector(0)) = x",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		vertices Fact,
		W *Expr[Set[A]],
		open Fact,
		x *Expr[A],
		inW Fact,
	) {
		inSpace := a.Have(
			"x is a point of the space",
			"x ∈ ⋃T",
			BySets(inW, open))
		a.Show(
			"its image is the point x, inside W",
			BySets(
				inW,
				GroupPremises(inSpace, vertices.At(x)),
				euclidean_simplex.SimplexZeroPoint,
				functions.NormalizeOnDef,
				singular_set.RestrictedSetDef))
	}),
})}

// LocalCocycleRepresentative — on a manifold, a cocycle s of the local
// quotient over an open set W is the class of a cochain c inside W which,
// near each point of W, restricts to a cocycle on every open set inside a
// neighbourhood. The coboundary of c has the class of the coboundary of s,
// zero, so it vanishes on the simplices inside a neighbourhood of each point
// (LocalClassEq); restricting to an open B inside that neighbourhood is a
// cochain map (LocalCochainPresheaf), so the coboundary of the restriction of
// c is the restriction of the coboundary of c, zero.
var LocalCocycleRepresentative = localCocycleRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "LocalCocycleRepresentative",
	Key:  "prop_829ceb9c8b74799c",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀j:num. " +
			"∀W:set(A). " +
			"∀s:(num → set(((num → real) → A) → real)).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"W ∈ M.topology",
			"s ∈ cocycles(«localQuotient»(W), j)",
		},
		Conclusion: "∃c:(((num → real) → A) → real). " +
			"    c ∈ «localCochains»(W).terms(j) ∧ " +
			"    s = «localClass»(W, j, c) ∧ " +
			"    (∀x:A. " +
			"        x ∈ W ⇒ " +
			"        ∃V:set(A). " +
			"            V ∈ M.topology ∧ " +
			"            x ∈ V ∧ " +
			"            V ⊆ W ∧ " +
			"            (∀B:set(A). " +
			"                B ∈ M.topology ∧ B ⊆ V ⇒ " +
			"                singular_cochain_restriction(singular_restricted_set(K, B), j, c) ∈ " +
			"                cocycles(«localCochains»(B), j)))",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
		j *Expr[Nat],
		W *Expr[Set[A]],
		open Fact,
		s *Expr[cochainCosets],
		inCocycles Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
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
		next := a.TermAs[Nat]("j + 1")
		onW := a.Conjuncts(
			GroupPremises(open, quotients[0].At(W)),
			"the locally zero cochains over W are a subcomplex",
			"the local quotient over W is a cochain complex",
			"taking classes is a cochain map onto it",
			"every element of it is a class",
			"a cochain map keeping the locally zero cochains passes to it")
		cochainsW := a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(W)")
		quotientW := a.TermAs[chain_complex.ComplexOps[Real, cochainCosets]]("«localQuotient»(W)")
		classW := a.TermAs[Fun2[Nat, singularCochain, cochainCosets]]("«localClass»(W)")
		cocycle := a.Conjuncts(
			a.Simplified(inCocycles, Fwd(cochain_complex.CocyclesDef)),
			"s is an element of the quotient",
			"its coboundary is zero")
		c, represented := a.ObtainAs[singularCochain](
			"s is the class of a cochain c inside W",
			"∃c:(((num → real) → A) → real). c ∈ «localCochains»(W).terms(j) ∧ s = «localClass»(W, j, c)",
			By(a.Simplified(cocycle[0], Rev(onW[3])), set_basic.InImage))
		cIn := a.Conjuncts(
			represented,
			"c is a cochain of degree j inside W",
			"s is its class")
		coboundaryTerms := a.Have(
			"the coboundary of c and zero are cochains of degree j + 1 inside W",
			"«localCochains»(W).d(j, c) ∈ «localCochains»(W).terms(j + 1) ∧ "+
				"(λσ:((num → real) → A). &0) ∈ «localCochains»(W).terms(j + 1)",
			Simp(Fwd(singular_cohomology.ComplexOfDef)),
			BySets())
		coboundaryClass := a.Have(
			"the coboundary of c has the class of zero",
			"«localClass»(W, j + 1, «localCochains»(W).d(j, c)) = "+
				"«localClass»(W, j + 1, λσ:((num → real) → A). &0)",
			By(
				cIn[0],
				cIn[1],
				cocycle[1],
				onW[2],
				cochain_complex.CochainMapSquare.At(realRing, cochainsW, quotientW, classW, j, c),
				cochain_complex.CochainMapHom.At(realRing, cochainsW, quotientW, classW, next),
				module_homomorphism.HomZero,
				singular_cohomology.ComplexOfDef,
				chain_complex.ComplexModuleDef))
		vanishes := a.Have(
			"so near each point of W the coboundary of c vanishes",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ W"},
				Conclusion: "∃V:set(A). " +
					"    V ∈ M.topology ∧ " +
					"    x ∈ V ∧ " +
					"    V ⊆ W ∧ " +
					"    (∀σ:((num → real) → A). " +
					"        σ ∈ K.simplices(j + 1) ∧ image(σ, euclidean_simplex(j + 1)) ⊆ V ⇒ " +
					"        «localCochains»(W).d(j, c, σ) = &0)",
			},
			By(
				manifold,
				inSingular,
				open,
				coboundaryTerms,
				coboundaryClass,
				At(
					LocalClassEq,
					M,
					K,
					W,
					next,
					a.TermAs[singularCochain]("«localCochains»(W).d(j, c)"),
					a.TermAs[singularCochain]("λσ:((num → real) → A). &0"))))
		restricted := a.Have(
			"on an open set inside W where the coboundary of c vanishes, c restricts to a cocycle",
			Statement{
				Binders: "∀B:set(A).",
				Hypotheses: []string{
					"B ∈ M.topology",
					"B ⊆ W",
					"∀σ:((num → real) → A). " +
						"    σ ∈ K.simplices(j + 1) ∧ image(σ, euclidean_simplex(j + 1)) ⊆ B ⇒ " +
						"    «localCochains»(W).d(j, c, σ) = &0",
				},
				Conclusion: "singular_cochain_restriction(singular_restricted_set(K, B), j, c) ∈ " +
					"cocycles(«localCochains»(B), j)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("B")
				given := b.Conjuncts(
					b.Assume(),
					"B is open",
					"B lies in W",
					"the coboundary of c vanishes on the simplices inside B")
				f := b.TermAs[openInclusion]("mk_morphism(B, W, ⊤)")
				inclusion := b.Have(
					"B includes into W",
					"mk_morphism(B, W, ⊤) ∈ open_site(M.topology).morphisms",
					By(
						given[0],
						open,
						given[1],
						parts,
						category.TripleSourceDef,
						category.TripleTargetDef,
						category.TripleMapDef))
				restriction := b.Conjuncts(
					GroupPremises(inclusion, cochains[1].At(f)),
					"restriction to B is a cochain map from the cochains inside W",
					"keeping the locally zero cochains")
				cochainsB := b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(B)")
				restrict := b.TermAs[Fun2[Nat, singularCochain, singularCochain]](
					"«restrictTo»(B)")
				b.Show(
					"its coboundary is the restriction of the coboundary of c, which is zero",
					Simp(Fwd(cochain_complex.CocyclesDef)),
					By(
						cIn[0],
						restriction[0],
						cochain_complex.CochainMapIn.At(realRing, cochainsW, cochainsB, restrict, j, c),
						cochain_complex.CochainMapSquare.At(realRing, cochainsW, cochainsB, restrict, j, c),
						b.Have(
							"the coboundary of c restricted to B is zero",
							"singular_cochain_restriction(singular_restricted_set(K, B), "+
								"    j + 1, "+
								"    «localCochains»(W).d(j, c)) = "+
								"«localCochains»(B).zero",
							Simp(
								Fwd(singular_cohomology.RestrictionDef),
								Fwd(functions.NormalizeOnDef),
								Fwd(singular_cohomology.ComplexOfDef)),
							Funext(),
							BySets(given[2], singular_set.RestrictedSetDef))))
			}))
		near := a.Have(
			"so near each point of W, c restricts to a cocycle on the open sets inside a neighbourhood",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ W"},
				Conclusion: "∃V:set(A). " +
					"    V ∈ M.topology ∧ " +
					"    x ∈ V ∧ " +
					"    V ⊆ W ∧ " +
					"    (∀B:set(A). " +
					"        B ∈ M.topology ∧ B ⊆ V ⇒ " +
					"        singular_cochain_restriction(singular_restricted_set(K, B), j, c) ∈ " +
					"        cocycles(«localCochains»(B), j))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inW := b.Assume()
				V, aroundV := b.UnpackAs[Set[A]](GroupPremises(inW, vanishes.At(x)), "V")
				inV := b.Conjuncts(
					aroundV,
					"V is open",
					"x lies in V",
					"V lies in W",
					"the coboundary of c vanishes on the simplices inside V")
				b.Take(V)
				b.Show(
					"V is such a neighbourhood",
					By(
						inV[0],
						inV[1],
						inV[2],
						b.Have(
							"c restricts to a cocycle on every open set inside V",
							Statement{
								Binders:    "∀B:set(A).",
								Hypotheses: []string{"B ∈ M.topology", "B ⊆ V"},
								Conclusion: "singular_cochain_restriction(singular_restricted_set(K, B), j, c) ∈ " +
									"cocycles(«localCochains»(B), j)",
							},
							Derive(func(d *Argument) {
								B := d.FixAs[Set[A]]("B")
								inside := d.Conjuncts(
									d.Assume(),
									"B is open",
									"B lies in V")
								d.Show(
									"B lies in W, and the coboundary of c vanishes on the simplices inside it",
									By(
										inside[0],
										d.Have(
											"B lies in W",
											"B ⊆ W",
											BySets(inside[1], inV[2])),
										d.Have(
											"the coboundary of c vanishes on the simplices inside B",
											Statement{
												Binders: "∀σ:((num → real) → A).",
												Hypotheses: []string{
													"σ ∈ K.simplices(j + 1)",
													"image(σ, euclidean_simplex(j + 1)) ⊆ B",
												},
												Conclusion: "«localCochains»(W).d(j, c, σ) = &0",
											},
											BySets(inside[1], inV[3])),
										restricted.At(B)))
							}))))
			}))
		a.Take(c)
		a.Show(
			"c is such a cochain",
			By(cIn[0], cIn[1], near))
	}),
})}

// LocalQuotientLocallyExact — on a manifold, if every point of every open set
// W has an open neighbourhood inside W over which the cochains of K have no
// cohomology in positive degree, then every cocycle of positive degree of a
// local quotient is a coboundary on the members of an open cover. A cocycle
// is the class of a cochain c restricting to a cocycle on the open sets inside
// a neighbourhood of each point (LocalCocycleRepresentative); on an acyclic B
// among them that restriction is a coboundary, and the class of a primitive
// is a primitive of the restricted class.
var LocalQuotientLocallyExact = localQuotientLocallyExactThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientLocallyExact",
	Key:  "prop_a06c89f1fdf46dd4",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"∀V:set(A). ∀x:A. " +
				"    V ∈ M.topology ∧ x ∈ V ⇒ " +
				"    ∃B:set(A). " +
				"        B ∈ M.topology ∧ x ∈ B ∧ B ⊆ V ∧ (∀i:num. cochain_exact_at(«localCochains»(B), i + 1))",
		},
		Conclusion: "site_locally_exact(open_site(M.topology), " +
			"    open_site_coverage(M.topology), " +
			"    «localQuotient», " +
			"    «quotientRestrict»)",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular, acyclic Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		parts := open_site.OpenSiteParts.At(T)
		quotients := a.Conjuncts(
			GroupPremises(topology, inSingular, singular_local_cochain.LocalQuotientComplex.At(T, K)),
			"over an open set the local quotient is a cochain complex the classes "+
				"map onto, and maps keeping the locally zero cochains pass to it",
			"restricting a class along an inclusion gives the class of the restriction")
		a.Show(
			"every cocycle of positive degree over an open set W is "+
				"a coboundary on the members of a covering family of W",
			Unfold(site.SiteLocallyExactDef),
			Derive(func(a *Argument) {
				j := a.FixAs[Nat]("j")
				W := a.FixAs[Set[A]]("W")
				s := a.FixAs[cochainCosets]("s")
				given := a.Conjuncts(
					a.Assume(),
					"W is open, an object of the open site",
					"s is a cocycle of degree j + 1 of the local quotient over W")
				open, inCocycles := given[0], given[1]
				next := a.TermAs[Nat]("j + 1")
				_, represented := a.UnpackAs[singularCochain](
					GroupPremises(
						manifold, inSingular, open, inCocycles, LocalCocycleRepresentative.At(M, K, next, W, s)),
					"c")
				cIn := a.Conjuncts(
					represented,
					"c is a cochain of degree j + 1 inside W",
					"s is its class",
					"near each point of W, c restricts to a cocycle on the open sets inside a neighbourhood")
				good := a.TermAs[Fun[Set[A], Bool]](
					"λB:set(A). " +
						"    (∀i:num. cochain_exact_at(«localCochains»(B), i + 1)) ∧ " +
						"    singular_cochain_restriction(singular_restricted_set(K, B), j + 1, c) ∈ " +
						"    cocycles(«localCochains»(B), j + 1)")
				neighbourhoods := a.Have(
					"every point of W has an open neighbourhood inside W "+
						"that is acyclic and on which c restricts to a cocycle",
					Statement{
						Binders:    "∀x:A.",
						Hypotheses: []string{"x ∈ W"},
						Conclusion: "∃B:set(A). " +
							"    B ∈ M.topology ∧ " +
							"    x ∈ B ∧ " +
							"    B ⊆ W ∧ " +
							"    ((∀i:num. cochain_exact_at(«localCochains»(B), i + 1)) ∧ " +
							"        singular_cochain_restriction(singular_restricted_set(K, B), j + 1, c) ∈ " +
							"        cocycles(«localCochains»(B), j + 1))",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						inW := b.Assume()
						V, aroundV := b.UnpackAs[Set[A]](GroupPremises(inW, cIn[2].At(x)), "V")
						inV := b.Conjuncts(
							aroundV,
							"V is open",
							"x lies in V",
							"V lies in W",
							"c restricts to a cocycle on the open sets inside V")
						_, aroundB := b.UnpackAs[Set[A]](GroupPremises(inV[0], inV[1], acyclic.At(V, x)), "B")
						inB := b.Conjuncts(
							aroundB,
							"B is open",
							"x lies in B",
							"B lies in V",
							"B is acyclic")
						b.Show(
							"B is such a neighbourhood",
							By(
								inB[0],
								inB[1],
								inB[3],
								b.Have(
									"B lies in W",
									"B ⊆ W",
									BySets(inB[2], inV[2])),
								GroupPremises(inB[0], inB[2], inV[3].At(b.TermAs[Set[A]]("B")))))
					}))
				_, covering := a.ObtainAs[Set[openInclusion]](
					"those neighbourhoods give a covering family S of W",
					"∃S:set(morphism_triple(set(A), bool)). "+
						"    S ∈ open_site_coverage(M.topology, W) ∧ "+
						"    (∀f:morphism_triple(set(A), bool). "+
						"        f ∈ S ⇒ "+
						"        (∀i:num. cochain_exact_at(«localCochains»(f.source), i + 1)) ∧ "+
						"        singular_cochain_restriction(singular_restricted_set(K, f.source), j + 1, c) ∈ "+
						"        cocycles(«localCochains»(f.source), j + 1))",
					By(GroupPremises(open, neighbourhoods, At(open_site.InclusionsCovering, T, W, good))))
				coverS := a.Conjuncts(
					covering,
					"S is a covering family of W",
					"every source of S is acyclic and c restricts to a cocycle there")
				coverParts := a.Conjuncts(
					a.Unfolded(coverS[0], open_site.OpenSiteCoverageDef),
					"every member of S is an inclusion of open sets into W",
					"and their sources cover W")
				a.Take(a.TermAs[Set[openInclusion]]("S"))
				a.Show(
					"on each of them the restriction of s is a coboundary",
					SplitConj(
						Case(
							"they cover W",
							By(covering)),
						Case(
							"the class of a primitive of the restriction of c is a primitive of the restriction of s",
							Derive(func(b *Argument) {
								f := b.FixAs[openInclusion]("f")
								inCover := b.Assume()
								arrow := b.Conjuncts(
									b.Have(
										"f is an inclusion of an open set into W",
										"f ∈ open_site(M.topology).morphisms ∧ f.target = W",
										By(inCover, coverParts[0].At(f))),
									"f is an inclusion of open sets",
									"its target is W")
								atB := b.Conjuncts(
									GroupPremises(inCover, coverS[1].At(f)),
									"its source B is acyclic",
									"c restricts to a cocycle on B")
								B := b.TermAs[Set[A]]("f.source")
								sourceOpen := b.Have(
									"the source of f is open",
									"f.source ∈ M.topology",
									By(arrow[0], parts))
								onB := b.Conjuncts(
									GroupPremises(sourceOpen, quotients[0].At(B)),
									"the locally zero cochains over B are a subcomplex",
									"the local quotient over B is a cochain complex",
									"taking classes is a cochain map onto it",
									"every element of it is a class",
									"a cochain map keeping the locally zero cochains passes to it")
								cochainsB := b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(f.source)")
								quotientB := b.TermAs[chain_complex.ComplexOps[Real, cochainCosets]]("«localQuotient»(f.source)")
								classB := b.TermAs[Fun2[Nat, singularCochain, cochainCosets]]("«localClass»(f.source)")
								complexB := b.Conjuncts(
									b.Unfolded(onB[0], cochain_complex.CochainSubcomplexDef),
									"the cochains inside B are a cochain complex",
									"the locally zero ones are a submodule in each degree",
									"carried into the next degree by the coboundary")
								w, primitive := b.ObtainAs[singularCochain](
									"the cochains inside B being acyclic, c restricted to B is the coboundary of some w",
									"∃w:(((num → real) → A) → real). "+
										"    w ∈ «localCochains»(f.source).terms(j) ∧ "+
										"    «localCochains»(f.source).d(j, w) = "+
										"    singular_cochain_restriction(singular_restricted_set(K, f.source), j + 1, c)",
									By(
										atB[1],
										b.Unfolded(atB[0], cochain_complex.CochainExactAtDef).At(j),
										complexB[0],
										cochain_complex.CoboundariesSucc.At(realRing, cochainsB, j),
										set_basic.InImage))
								wIn := b.Conjuncts(
									primitive,
									"w is a cochain of degree j inside B",
									"its coboundary is c restricted to B")
								b.Take(b.TermAs[cochainCosets]("«localClass»(f.source, j, w)"))
								b.Show(
									"the class of w is a primitive of the restriction of s",
									SplitConj(
										Case(
											"the class of w lies in the quotient over B",
											By(wIn[0], onB[2], cochain_complex.CochainMapIn.At(realRing, cochainsB, quotientB, classB, j, w))),
										Case(
											"its coboundary is the class of c restricted to B, the restriction of s",
											By(
												wIn[0],
												wIn[1],
												onB[2],
												cochain_complex.CochainMapSquare.At(realRing, cochainsB, quotientB, classB, j, w),
												cIn[0],
												cIn[1],
												arrow[0],
												arrow[1],
												quotients[1]))))
							}))))
			}))
	}),
})}

// VertexAugmentationInjective — on a manifold, if K holds the constant
// 0-simplex at every point, taking a locally constant function's values at
// the vertices and passing to the local quotient is one-to-one over every open
// set: two functions with the same vertex class have vertex cochains agreeing
// near each point (LocalClassEq), and so agree at the constant simplex there.
var VertexAugmentationInjective = vertexAugmentationInjectiveThm{family.Add(registry.ProofEntry{
	Name: "VertexAugmentationInjective",
	Key:  "prop_2801d2eeb60415cf",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A). ∀U:set(A).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"∀x:A. x ∈ ⋃M.topology ⇒ «vertex»(x) ∈ K.simplices(0)",
			"U ∈ M.topology",
		},
		Conclusion: "injective_on(«constants»(U).carrier, «vertexAugmentation»(U))",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular, vertices Fact,
		U *Expr[Set[A]],
		open Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		zero := a.TermAs[Nat]("0")
		a.Show(
			"two locally constant functions with the same vertex class are equal",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[A, Real]]("s")
				b.FixAs[Fun[A, Real]]("t")
				given := b.Conjuncts(
					b.Assume(),
					"s is locally constant on U",
					"t is locally constant on U",
					"their vertex classes agree")
				vs := b.TermAs[singularCochain](
					"λσ:((num → real) → A). " +
						"    COND(σ ∈ singular_restricted_set(K, U).simplices(0), s(σ(basis_vector(0))), &0)")
				vt := b.TermAs[singularCochain](
					"λσ:((num → real) → A). " +
						"    COND(σ ∈ singular_restricted_set(K, U).simplices(0), t(σ(basis_vector(0))), &0)")
				cochainsIn := b.Have(
					"the vertex cochains of s and t are 0-cochains inside U",
					"(λσ:((num → real) → A). "+
						"    COND(σ ∈ singular_restricted_set(K, U).simplices(0), s(σ(basis_vector(0))), &0)) ∈ "+
						"«localCochains»(U).terms(0) ∧ "+
						"(λσ:((num → real) → A). "+
						"    COND(σ ∈ singular_restricted_set(K, U).simplices(0), t(σ(basis_vector(0))), &0)) ∈ "+
						"«localCochains»(U).terms(0)",
					Simp(Fwd(singular_cohomology.ComplexOfDef)),
					BySets())
				agree := b.Have(
					"so near each point of U the two vertex cochains agree",
					Statement{
						Binders:    "∀x:A.",
						Hypotheses: []string{"x ∈ U"},
						Conclusion: "∃V:set(A). " +
							"    V ∈ M.topology ∧ " +
							"    x ∈ V ∧ " +
							"    V ⊆ U ∧ " +
							"    (∀σ:((num → real) → A). " +
							"        σ ∈ K.simplices(0) ∧ image(σ, euclidean_simplex(0)) ⊆ V ⇒ " +
							"        COND(σ ∈ singular_restricted_set(K, U).simplices(0), s(σ(basis_vector(0))), &0) = " +
							"        COND(σ ∈ singular_restricted_set(K, U).simplices(0), t(σ(basis_vector(0))), &0))",
					},
					By(manifold, inSingular, open, cochainsIn, given[2], At(LocalClassEq, M, K, U, zero, vs, vt)))
				b.Show(
					"so s and t agree at every point",
					Funext(),
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						c.Cases(c.Term("x ∈ U"))
						c.When(
							"at a point of U both are read at the constant simplex there",
							func(d *Argument, inU Fact) {
								_, around := d.ObtainAs[Set[A]](
									"an open V around x inside U on whose 0-simplices the vertex cochains agree",
									"∃V:set(A). "+
										"    V ∈ M.topology ∧ "+
										"    x ∈ V ∧ "+
										"    V ⊆ U ∧ "+
										"    (∀σ:((num → real) → A). "+
										"        σ ∈ K.simplices(0) ∧ image(σ, euclidean_simplex(0)) ⊆ V ⇒ "+
										"        COND(σ ∈ singular_restricted_set(K, U).simplices(0), s(σ(basis_vector(0))), &0) = "+
										"        COND(σ ∈ singular_restricted_set(K, U).simplices(0), t(σ(basis_vector(0))), &0))",
									By(inU, agree.At(x)))
								near := d.Conjuncts(
									around,
									"V is open",
									"x lies in V",
									"V lies in U",
									"the vertex cochains agree on the 0-simplices inside V")
								atX := d.Conjuncts(
									GroupPremises(vertices, open, inU, ConstantVertexInside.At(T, K, U, x)),
									"the constant simplex at x is a 0-simplex of K",
									"its image is the point x",
									"it lies inside U",
									"its vertex is x")
								inV := d.Have(
									"the constant simplex at x lies inside V",
									"image(«vertex»(x), euclidean_simplex(0)) ⊆ V",
									BySets(atX[1], near[1]))
								d.Show(
									"s(x) = t(x)",
									By(
										atX[2],
										atX[3],
										GroupPremises(atX[0], inV, near[3].At(d.TermAs[singularSimplex]("«vertex»(x)")))))
							})
						c.Otherwise(
							"off U both vanish",
							func(d *Argument, outU Fact) {
								d.Show(
									"s and t vanish off U",
									BySets(outU, given[0], given[1], indexed_functions.IndexedFunctionsDef))
							})
					}))
			}))
	}),
})}

// VertexAugmentationOnto — on a manifold, if K holds the constant 0-simplex at
// every point and every point of an open set W has an open neighbourhood
// inside W on whose 0-simplices every 0-cocycle of the cochains inside it is
// constant, then every 0-cocycle of a local quotient is the vertex class of a
// locally constant function. A 0-cocycle is the class of a cochain c
// restricting to a 0-cocycle on the open sets inside a neighbourhood of each
// point (LocalCocycleRepresentative); on an open set inside it whose
// 0-cocycles are constant, c takes one value at the constant simplices, and
// the function taking each point to the value of c at its constant simplex has
// c for its vertex cochain, every 0-simplex being constant (SingularVertex).
var VertexAugmentationOnto = vertexAugmentationOntoThm{family.Add(registry.ProofEntry{
	Name: "VertexAugmentationOnto",
	Key:  "prop_9e236e0338fbae4d",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A). ∀U:set(A).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"∀x:A. x ∈ ⋃M.topology ⇒ «vertex»(x) ∈ K.simplices(0)",
			"∀W:set(A). ∀x:A. " +
				"    W ∈ M.topology ∧ x ∈ W ⇒ " +
				"    ∃B:set(A). B ∈ M.topology ∧ x ∈ B ∧ B ⊆ W ∧ «constantCocycles»(singular_restricted_set(K, B))",
			"U ∈ M.topology",
		},
		Conclusion: "cocycles(«localQuotient»(U), 0) ⊆ " +
			"image(«vertexAugmentation»(U), «constants»(U).carrier)",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular, vertices, constantCocycles Fact,
		U *Expr[Set[A]],
		open Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		zero := a.TermAs[Nat]("0")
		everyVertex := a.Have(
			"every 0-simplex of K is the constant simplex at its vertex",
			"∀σ:((num → real) → A). σ ∈ K.simplices(0) ⇒ «vertex»(σ(basis_vector(0))) = σ",
			Derive(func(b *Argument) {
				b.FixAs[singularSimplex]("σ")
				inK := b.Assume()
				isSingular := b.Have(
					"σ is a singular 0-simplex",
					"σ ∈ singular_simplices(M.topology, 0)",
					BySets(
						inK,
						simplicial_set.SimplicialSubsetClosed.Read(inSingular),
						simplicial_set.SubSimplicialSetIn.Inst[singularSimplex](),
						singular_set.SingularSetDef,
						simplicial_set.SimplicialSimplicesDef))
				_, constant := b.ObtainAs[A](
					"Δ⁰ being a point, σ is constant at a point of the manifold",
					"∃x:A. x ∈ ⋃M.topology ∧ σ = «vertex»(x)",
					By(isSingular, singular_set.SingularVertex))
				point := b.Conjuncts(
					constant,
					"x is a point of the manifold",
					"σ is the constant simplex at x")
				b.Show(
					"its vertex is that point",
					point[1].Rw(),
					Simp(Fwd(functions.NormalizeOnDef)),
					By(euclidean_simplex.VertexInSimplex.At(zero, zero)))
			}))
		pointwise := a.Have(
			"every 0-cocycle of the local quotient over U is a vertex class",
			Statement{
				Binders:    "∀γ:(num → set(((num → real) → A) → real)).",
				Hypotheses: []string{"γ ∈ cocycles(«localQuotient»(U), 0)"},
				Conclusion: "γ ∈ image(«vertexAugmentation»(U), «constants»(U).carrier)",
			},
			Derive(func(b *Argument) {
				γ := b.FixAs[cochainCosets]("γ")
				inCocycles := b.Assume()
				cochain, represented := b.UnpackAs[singularCochain](
					GroupPremises(
						manifold, inSingular, open, inCocycles, LocalCocycleRepresentative.At(M, K, zero, U, γ)),
					"c")
				cIn := b.Conjuncts(
					represented,
					"c is a 0-cochain inside U",
					"γ is its class",
					"near each point of U, c restricts to a 0-cocycle on the open sets inside a neighbourhood")
				constantNear := b.Have(
					"near each point of U, c takes one value at the constant simplices",
					Statement{
						Binders:    "∀x:A.",
						Hypotheses: []string{"x ∈ U"},
						Conclusion: "∃B:set(A). " +
							"    B ∈ M.topology ∧ x ∈ B ∧ B ⊆ U ∧ (∀y:A. y ∈ B ⇒ c(«vertex»(y)) = c(«vertex»(x)))",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						inU := c.Assume()
						V, aroundV := c.UnpackAs[Set[A]](GroupPremises(inU, cIn[2].At(x)), "V")
						inV := c.Conjuncts(
							aroundV,
							"V is open",
							"x lies in V",
							"V lies in U",
							"c restricts to a 0-cocycle on the open sets inside V")
						B, aroundB := c.UnpackAs[Set[A]](GroupPremises(inV[0], inV[1], constantCocycles.At(V, x)), "B")
						inB := c.Conjuncts(
							aroundB,
							"B is open",
							"x lies in B",
							"B lies in V",
							"every 0-cocycle inside B is constant on its 0-simplices")
						cB := c.TermAs[singularCochain]("singular_cochain_restriction(singular_restricted_set(K, B), 0, c)")
						c.Take(B)
						c.Show(
							"on B the value of c at a constant simplex is its value at the constant simplex at x",
							SplitConj(
								Case(
									"B is an open neighbourhood of x inside U",
									BySets(inB[0], inB[1], inB[2], inV[2])),
								Case(
									"c restricted to B is constant on the constant simplices there",
									Derive(func(d *Argument) {
										y := d.FixAs[A]("y")
										inBy := d.Assume()
										atY := d.Conjuncts(
											GroupPremises(vertices, inB[0], inBy, ConstantVertexInside.At(T, K, B, y)),
											"the constant simplex at y is a 0-simplex of K",
											"its image is the point y",
											"it lies in B",
											"with vertex y")
										atX := d.Conjuncts(
											GroupPremises(vertices, inB[0], inB[1], ConstantVertexInside.At(T, K, B, x)),
											"the constant simplex at x is a 0-simplex of K",
											"its image is the point x",
											"it lies in B",
											"with vertex x")
										d.Show(
											"c restricted to B takes one value at both, and agrees with c there",
											By(
												atY[2],
												atX[2],
												GroupPremises(
													GroupPremises(inB[0], inB[2], inV[3].At(B)),
													atY[2],
													atX[2],
													inB[3].At(
														cB,
														d.TermAs[singularSimplex]("«vertex»(y)"),
														d.TermAs[singularSimplex]("«vertex»(x)"))),
												singular_cohomology.RestrictionDef,
												functions.NormalizeOnDef))
									}))))
					}))
				locallyConstant := b.Have(
					"the function taking each point of U to the value of c at its "+
						"constant simplex vanishes off U and is locally constant on U",
					"(λx:A. COND(x ∈ U, c(«vertex»(x)), &0)) ∈ indexed_functions(U, λi:A. &0, λi:A. 𝕌) ∧ "+
						"locally_constant_on(M.topology, U, λx:A. COND(x ∈ U, c(«vertex»(x)), &0))",
					SplitConj(
						Case(
							"it vanishes off U",
							BySets(indexed_functions.IndexedFunctionsDef)),
						Case(
							"near each point of U it is constant",
							Unfold(connected.LocallyConstantOnDef),
							Derive(func(c *Argument) {
								x := c.FixAs[A]("x")
								inU := c.Assume()
								_, aroundB := c.UnpackAs[Set[A]](GroupPremises(inU, constantNear.At(x)), "B")
								c.Show(
									"B is such a neighbourhood",
									BySets(inU, aroundB))
							}))))
				inConstants := b.Have(
					"so it is a section of the locally constant functions over U",
					"(λx:A. COND(x ∈ U, c(«vertex»(x)), &0)) ∈ «constants»(U).carrier",
					Simp(Fwd(open_site.LocallyConstantSheafDef)),
					BySets(locallyConstant))
				sameClass := b.Have(
					"its vertex class is the class of c",
					"«localClass»(U, 0, c) = «vertexAugmentation»(U, λx:A. COND(x ∈ U, c(«vertex»(x)), &0))",
					By(
						manifold,
						inSingular,
						open,
						cIn[0],
						b.Have(
							"the vertex cochain of that function is a 0-cochain inside U",
							"(λσ:((num → real) → A). "+
								"    COND(σ ∈ singular_restricted_set(K, U).simplices(0), "+
								"        COND(σ(basis_vector(0)) ∈ U, c(«vertex»(σ(basis_vector(0)))), &0), "+
								"        &0)) ∈ "+
								"«localCochains»(U).terms(0)",
							Simp(Fwd(singular_cohomology.ComplexOfDef)),
							BySets()),
						b.Have(
							"on the 0-simplices inside U it agrees with c, each being the constant simplex at its vertex",
							Statement{
								Binders:    "∀x:A.",
								Hypotheses: []string{"x ∈ U"},
								Conclusion: "∃V:set(A). " +
									"    V ∈ M.topology ∧ " +
									"    x ∈ V ∧ " +
									"    V ⊆ U ∧ " +
									"    (∀σ:((num → real) → A). " +
									"        σ ∈ K.simplices(0) ∧ image(σ, euclidean_simplex(0)) ⊆ V ⇒ " +
									"        c(σ) = " +
									"        COND(σ ∈ singular_restricted_set(K, U).simplices(0), " +
									"            COND(σ(basis_vector(0)) ∈ U, c(«vertex»(σ(basis_vector(0)))), &0), " +
									"            &0))",
							},
							Derive(func(c *Argument) {
								c.FixAs[A]("x")
								inU := c.Assume()
								c.Take(U)
								c.Show(
									"U itself will do",
									SplitConj(
										Case(
											"U is an open neighbourhood of x",
											BySets(open, inU)),
										Case(
											"a 0-simplex inside U is the constant simplex at its vertex, a point of U",
											Derive(func(d *Argument) {
												σ := d.FixAs[singularSimplex]("σ")
												inside := d.Assume()
												d.Show(
													"so c takes at it its value at the constant simplex at its vertex",
													BySets(
														inside,
														GroupPremises(d.Simplified(inside), everyVertex.At(σ)),
														euclidean_simplex.SimplexZeroPoint,
														singular_set.RestrictedSetDef))
											}))))
							})),
						At(
							LocalClassEq,
							M,
							K,
							U,
							zero,
							cochain,
							b.TermAs[singularCochain](
								"λσ:((num → real) → A). "+
									"    COND(σ ∈ singular_restricted_set(K, U).simplices(0), "+
									"        COND(σ(basis_vector(0)) ∈ U, c(«vertex»(σ(basis_vector(0)))), &0), "+
									"        &0)"))))
				isClass := b.Have(
					"γ is the vertex class of that function",
					"γ = «vertexAugmentation»(U, λx:A. COND(x ∈ U, c(«vertex»(x)), &0))",
					cIn[1].Rw(),
					By(sameClass))
				b.Show(
					"so γ is in the image of the vertex augmentation",
					isClass.Rw(),
					By(
						inConstants,
						set_image.FunInImage.At(
							b.TermAs[Fun[Fun[A, Real], cochainCosets]]("«vertexAugmentation»(U)"),
							b.TermAs[Set[Fun[A, Real]]]("«constants»(U).carrier"),
							b.TermAs[Fun[A, Real]]("λx:A. COND(x ∈ U, c(«vertex»(x)), &0)"))))
			}))
		a.Show(
			"so the 0-cocycles lie in the image",
			BySets(pointwise))
	}),
})}

// VertexAugmentationIsomorphism — on a manifold, for K a simplicial subset of
// the singular set holding the constant 0-simplex at every point, if every
// point of every open set W has an open neighbourhood inside W on whose
// 0-simplices every 0-cocycle of the cochains inside it is constant, the
// vertex augmentation is an isomorphism of sheaves from the locally constant
// real functions onto the 0-cocycles of the local quotients. It is a map of
// sheaves into them (VertexAugmentationMap), one-to-one
// (VertexAugmentationInjective) and onto them (VertexAugmentationOnto) over
// each open set, its image lying among the 0-cocycles.
var VertexAugmentationIsomorphism = vertexAugmentationIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "VertexAugmentationIsomorphism",
	Key:  "prop_53c9c58ae8a954b7",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"∀x:A. x ∈ ⋃M.topology ⇒ «vertex»(x) ∈ K.simplices(0)",
			"∀W:set(A). ∀x:A. " +
				"    W ∈ M.topology ∧ x ∈ W ⇒ " +
				"    ∃B:set(A). B ∈ M.topology ∧ x ∈ B ∧ B ⊆ W ∧ «constantCocycles»(singular_restricted_set(K, B))",
		},
		Conclusion: "site_sheaf_isomorphism(real_ring, " +
			"    open_site(M.topology), " +
			"    «constants», " +
			"    «constantRestrict», " +
			"    «cycles», " +
			"    «quotientRestrict»(0), " +
			"    «vertexAugmentation»)",
		Abbrev: Abbrev{
			{Name: "cycles", Text: "λW:set(A). " +
				"    restrict_module(complex_module(«localQuotient»(W), 0), cocycles(«localQuotient»(W), 0))"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular, vertices, constantNear Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		sheafMap := a.Have(
			"the vertex augmentation is a map of sheaves into the 0-cocycles",
			"site_sheaf_map(real_ring, "+
				"    open_site(M.topology), "+
				"    «constants», "+
				"    «constantRestrict», "+
				"    «cycles», "+
				"    «quotientRestrict»(0), "+
				"    «vertexAugmentation»)",
			By(manifold, inSingular, At(VertexAugmentationMap, M, K)))
		linear := a.Conjuncts(
			a.Unfolded(sheafMap, site.SiteSheafMapDef),
			"over each open set it is linear into the 0-cocycles",
			"it commutes with restriction")
		a.Show(
			"it is an isomorphism onto the 0-cocycles",
			site.SiteSheafIsomorphismDef.Intro(
				Case(
					"it is a map of sheaves",
					By(sheafMap)),
				Case(
					"over each open set it is an isomorphism onto the 0-cocycles",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						open := b.Assume()
						augmentationU := b.TermAs[Fun[Fun[A, Real], cochainCosets]]("«vertexAugmentation»(U)")
						constantsU := b.TermAs[Set[Fun[A, Real]]]("«constants»(U).carrier")
						cocyclesU := b.TermAs[Set[cochainCosets]]("cocycles(«localQuotient»(U), 0)")
						hom := b.Have(
							"over U it is linear into the 0-cocycles",
							"module_homomorphism(real_ring, «constants»(U), «cycles»(U), «vertexAugmentation»(U))",
							By(open, linear[0].At(U)))
						b.Show(
							"one-to-one and onto the 0-cocycles",
							Simp(Fwd(module_homomorphism.ModuleIsomorphismDef)),
							SplitConjAll(
								Case(
									"it is linear",
									By(hom)),
								Case(
									"it is one-to-one",
									By(manifold, inSingular, vertices, open, At(VertexAugmentationInjective, M, K, U))),
								Case(
									"its image is the 0-cocycles",
									By(
										manifold,
										inSingular,
										vertices,
										constantNear,
										open,
										At(VertexAugmentationOnto, M, K, U),
										b.Have(
											"every vertex class is a 0-cocycle",
											"image(«vertexAugmentation»(U), «constants»(U).carrier) ⊆ cocycles(«localQuotient»(U), 0)",
											By(
												Read(module_homomorphism.HomIn, hom),
												module_record.RestrictModuleDef,
												set_image.ImageSubsetIff.At(augmentationU, constantsU, cocyclesU))),
										set_order.SubsetAntisym.At(
											b.TermAs[Set[cochainCosets]]("image(«vertexAugmentation»(U), «constants»(U).carrier)"),
											cocyclesU)))))
					}))))
	}),
})}

// LocalQuotientResolution — on a manifold, for K a simplicial subset of the
// singular set holding the constant 0-simplex at every point, if every point
// of every open set W has an open neighbourhood inside W on whose 0-simplices
// every 0-cocycle of the cochains inside it is constant, and one over which
// those cochains have no cohomology in positive degree, then the local quotients
// resolve the locally constant real functions through the vertex
// augmentation. The quotients are a sheaf of complexes (LocalQuotientSheaf);
// the augmentation is an isomorphism of sheaves onto the 0-cocycles
// (VertexAugmentationIsomorphism); and the quotients are locally exact in
// positive degree (LocalQuotientLocallyExact).
var LocalQuotientResolution = localQuotientResolutionThm{family.Add(registry.ProofEntry{
	Name: "LocalQuotientResolution",
	Key:  "prop_c50c03a0c6de6930",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"∀x:A. x ∈ ⋃M.topology ⇒ «vertex»(x) ∈ K.simplices(0)",
			"∀W:set(A). ∀x:A. " +
				"    W ∈ M.topology ∧ x ∈ W ⇒ " +
				"    ∃B:set(A). B ∈ M.topology ∧ x ∈ B ∧ B ⊆ W ∧ «constantCocycles»(singular_restricted_set(K, B))",
			"∀W:set(A). ∀x:A. " +
				"    W ∈ M.topology ∧ x ∈ W ⇒ " +
				"    ∃B:set(A). " +
				"        B ∈ M.topology ∧ x ∈ B ∧ B ⊆ W ∧ (∀j:num. cochain_exact_at(«localCochains»(B), j + 1))",
		},
		Conclusion: "site_resolution(real_ring, " +
			"    open_site(M.topology), " +
			"    open_site_coverage(M.topology), " +
			"    «constants», " +
			"    «constantRestrict», " +
			"    «localQuotient», " +
			"    «quotientRestrict», " +
			"    «vertexAugmentation»)",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular, vertices, constantNear, acyclicNear Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		exact := a.Have(
			"the local quotients are locally exact in positive degree",
			"site_locally_exact(open_site(M.topology), "+
				"    open_site_coverage(M.topology), "+
				"    «localQuotient», "+
				"    «quotientRestrict»)",
			By(manifold, inSingular, acyclicNear, At(LocalQuotientLocallyExact, M, K)))
		a.Show(
			"the local quotients resolve the locally constant functions",
			site.SiteResolutionDef.Intro(
				Case(
					"the local quotients are a sheaf of complexes",
					By(manifold, inSingular, At(LocalQuotientSheaf, M, K))),
				Case(
					"the vertex augmentation is an isomorphism onto the 0-cocycles",
					By(manifold, inSingular, vertices, constantNear, VertexAugmentationIsomorphism.At(M, K))),
				Case(
					"every cocycle of positive degree is a coboundary on the members of a covering family",
					By(a.Unfolded(exact, site.SiteLocallyExactDef)))))
	}),
})}

// LocalCochainResolution — on a manifold, for the continuous and for the
// smooth singular simplices, the local quotients are a resolution of the
// locally constant real functions: a sheaf of cochain complexes, the vertex
// augmentation identifying the locally constant functions with the
// 0-cocycles, and a cocycle of positive degree a coboundary on the members of
// an open cover. Each of the two is a simplicial subset of the singular set
// holding the constant 0-simplex at every point, and every point
// of an open set lies in a ball inside it, open in a compatible chart with
// convex image (ConvexChartNeighbourhood), over which the cochains are those
// of a point: by the cone in the chart for continuous simplices
// (ContinuousBall), by a smooth contraction for smooth ones (SmoothBall). So
// LocalQuotientResolution applies.
var LocalCochainResolution = localCochainResolutionThm{family.Add(registry.ProofEntry{
	Name: "LocalCochainResolution",
	Key:  "prop_c14929f77065bae2",
	Reading: "The conclusion is site_resolution at F = «constants», res = «constantRestrict», " +
		"E = «localQuotient», r = «quotientRestrict» and ε = «vertexAugmentation». The " +
		"augmentation is exactness in degree 0, the vertex augmentation being onto the 0-cocycles " +
		"because every point of a manifold has a neighbourhood joined to it by segments; over ∅ " +
		"both sides are zero. The cover in the local exactness may depend on the cocycle.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{
			"K = singular_set(M.topology) ∨ K = smooth_singular_set(M)",
		},
		Conclusion: "site_resolution(real_ring, " +
			"    open_site(M.topology), " +
			"    open_site_coverage(M.topology), " +
			"    «constants», " +
			"    «constantRestrict», " +
			"    «localQuotient», " +
			"    «quotientRestrict», " +
			"    «vertexAugmentation»)",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		which Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		inSingular := a.Have(
			"K is a simplicial subset of the singular set",
			"simplicial_subset(singular_set(M.topology), K)",
			By(
				Normalized,
				which,
				singular_set.SingularSetSubSimplicial.At(T),
				smooth_singular.SmoothSingularSet.At(M)))
		vertices := a.Have(
			"K holds the constant 0-simplex at every point",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ ⋃M.topology"},
				Conclusion: "normalize_on(euclidean_simplex(0), junk, λt:(num → real). x) ∈ K.simplices(0)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				point := b.Assume()
				vertex := b.TermAs[singularSimplex]("normalize_on(euclidean_simplex(0), junk, λt:(num → real). x)")
				b.Show(
					"the constant map at x is a continuous and a smooth 0-simplex",
					which.SplitDisj(
						LeftHolds(
							"a constant map is continuous",
							Given(func(c *Argument, singular Fact) {
								c.Show(
									"so it is a singular 0-simplex",
									By(singular, point, singular_set.SingularVertex.At(T, vertex), singular_set.SingularSetDef.At(T)))
							})),
						RightHolds(
							"a constant map is smooth",
							Given(func(c *Argument, smooth Fact) {
								c.Show(
									"so it is a smooth 0-simplex",
									By(Normalized, smooth, point, manifold, smooth_singular.SmoothVertex.At(M, x)))
							}))))
			}))
		balls := a.Have(
			"every point of an open set has a neighbourhood "+
				"inside it over which the cochains are those of a point",
			Statement{
				Binders:    "∀W:set(A). ∀x:A.",
				Hypotheses: []string{"W ∈ M.topology", "x ∈ W"},
				Conclusion: "∃B:set(A). " +
					"    B ∈ M.topology ∧ x ∈ B ∧ B ⊆ W ∧ «pointCochains»(singular_restricted_set(K, B))",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Set[A]]("W")
				x := b.FixAs[A]("x")
				inW := b.Assume()
				c, B, ball := b.Unpack2As[Prod[Set[A], Fun2[A, Nat, Real]], Set[A]](
					GroupPremises(manifold, inW, smooth_manifold.ConvexChartNeighbourhood.At(M, W, x)),
					"c",
					"B")
				chart := b.Conjuncts(
					ball,
					"c is a compatible chart",
					"B is open",
					"B holds x",
					"B lies in W",
					"B lies in the domain of c",
					"the image of B in c is open",
					"and convex")
				b.Take(B)
				b.Show(
					"the convex chart ball B has the cochains of a point",
					which.SplitDisj(
						LeftHolds(
							"for continuous simplices by the cone in the chart",
							Given(func(d *Argument, singular Fact) {
								d.Show(
									"the continuous cochains inside B are those of a point",
									singular.Rw(),
									By(chart[0], chart[1], chart[2], chart[3], chart[4], chart[6], ContinuousBall.At(M, c, B)))
							})),
						RightHolds(
							"for smooth simplices by a smooth contraction",
							Given(func(d *Argument, smooth Fact) {
								d.Show(
									"the smooth cochains inside B are those of a point",
									smooth.Rw(),
									By(manifold, chart[0], chart[1], chart[2], chart[3], chart[4], chart[6], SmoothBall.At(M, c, B)))
							}))))
			}))
		a.Show(
			"so the local quotients resolve the locally constant functions",
			By(
				manifold,
				inSingular,
				vertices,
				a.Have(
					"so every point of an open set has a neighbourhood inside "+
						"it on whose 0-simplices the 0-cocycles are constant",
					Statement{
						Binders:    "∀W:set(A). ∀x:A.",
						Hypotheses: []string{"W ∈ M.topology", "x ∈ W"},
						Conclusion: "∃B:set(A). " +
							"    B ∈ M.topology ∧ x ∈ B ∧ B ⊆ W ∧ «constantCocycles»(singular_restricted_set(K, B))",
					},
					By(balls)),
				a.Have(
					"and one over which the cochains are acyclic",
					Statement{
						Binders:    "∀W:set(A). ∀x:A.",
						Hypotheses: []string{"W ∈ M.topology", "x ∈ W"},
						Conclusion: "∃B:set(A). " +
							"    B ∈ M.topology ∧ x ∈ B ∧ B ⊆ W ∧ (∀j:num. cochain_exact_at(«localCochains»(B), j + 1))",
					},
					By(balls)),
				LocalQuotientResolution.At(M, K)))
	}),
})}
