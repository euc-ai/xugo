// comparison.go — the singular-to-sheaf comparison: inside an open set the
// simplices small for a cover are those small for its traces, so the
// continuous and the smooth singular simplices have the small-simplex theorem
// over every open set, and the comparison through the local quotients is an
// isomorphism from singular cohomology to the sheaf cohomology of the locally
// constant real functions, commuting with restriction.

package singular_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_singular"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_local_cochain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SmallSetTrace — a simplex inside U is small for a family of sets exactly
// when it is small for their traces on U: a set inside U that lies in a member
// W lies in W ∩ U, and one that lies in W ∩ U lies in W.
var SmallSetTrace = smallSetTraceThm{family.Add(registry.ProofEntry{
	Name: "SmallSetTrace",
	Key:  "prop_88ed7203c2d616d3",
	Build: family.Theorem(
		"∀K:simplicial_ops((num → real) → A). ∀U:set(A). ∀𝒰:set(set(A)). "+
			"    singular_small_set(singular_restricted_set(K, U), subtopology(𝒰, U)) = "+
			"    singular_small_set(singular_restricted_set(K, U), 𝒰)",
		func(
			a *Argument,
			K *Expr[SimplicialOps[singularSimplex]],
			U *Expr[Set[A]],
			𝒰 *Expr[Set[Set[A]]],
		) {
			trace := a.Have(
				"a set inside U lies in a trace of a member on U exactly when it lies in a member",
				"∀s:set(A). s ⊆ U ⇒ ((∃W:set(A). W ∈ subtopology(𝒰, U) ∧ s ⊆ W) ⇔ (∃W:set(A). W ∈ 𝒰 ∧ s ⊆ W))",
				Derive(func(b *Argument) {
					b.FixAs[Set[A]]("s")
					inside := b.Assume()
					b.Iff()
					b.Forward(
						"a trace W ∩ U of a member W lies in W",
						func(c *Argument, inTrace Fact) {
							W, held := c.UnpackAs[Set[A]](inTrace, "W")
							c.Show(
								"the trace is the intersection of a member with U",
								BySets(held, topological_space.OpenInSubtopology.At(𝒰, U, W)))
						})
					b.Backward(
						"a set inside U and inside a member W lies in the trace W ∩ U",
						func(c *Argument, inMember Fact) {
							W, held := c.UnpackAs[Set[A]](inMember, "W")
							c.Show(
								"W ∩ U is a trace holding the set",
								Witness(c.TermAs[Set[A]]("W ∩ U")),
								BySets(inside, held, topological_space.TraceOpen.At(𝒰, U, W)))
						})
				}))
			levels := a.Have(
				"in each degree a simplex inside U is small for the traces exactly when it is small for 𝒰",
				"∀k:num. "+
					"    {σ:(num → real) → A | "+
					"        σ ∈ singular_restricted_set(K, U).simplices(k) ∧ "+
					"        (∃W:set(A). W ∈ subtopology(𝒰, U) ∧ image(σ, euclidean_simplex(k)) ⊆ W)} = "+
					"    {σ:(num → real) → A | "+
					"        σ ∈ singular_restricted_set(K, U).simplices(k) ∧ "+
					"        (∃W:set(A). W ∈ 𝒰 ∧ image(σ, euclidean_simplex(k)) ⊆ W)}",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					b.Show(
						"a simplex inside U has its image inside U",
						Simp(Fwd(set_basic.Extension)),
						Derive(func(c *Argument) {
							c.FixAs[singularSimplex]("σ")
							c.Show(
								"the image of σ lies in a trace exactly when it lies in a member",
								By(trace.At(c.TermAs[Set[A]]("image(σ, euclidean_simplex(k))"))))
						}))
				}))
			a.Show(
				"the two small sets have the same simplices, faces and degeneracies",
				Simp(Fwd(singular_set.SmallSetDef), Fwd(levels)),
				Basic())
		}),
})}

// SmallCochainsOverOpen — for the continuous and for the smooth singular
// simplices of a manifold, the small-simplex theorem holds over every open
// set U: for every family of open sets covering U, restricting the cochains
// inside U to the simplices small for it is an isomorphism on cohomology. The
// simplices inside U are those of the subspace U, or of the open submanifold
// U (SubspaceSingularSet, OpenSubmanifoldSingularSet), the traces of the
// family on U are an open cover of it, and they leave the small simplices
// unchanged (SmallSetTrace); the small-simplex theorem of the subspace, or of
// the open submanifold, at the traces is the claim.
var SmallCochainsOverOpen = smallCochainsOverOpenThm{family.Add(registry.ProofEntry{
	Name: "SmallCochainsOverOpen",
	Key:  "prop_7c6e4eea6c3deb4f",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀U:set(A). " +
			"∀𝒰:set(set(A)). " +
			"∀j:num.",
		Hypotheses: []string{
			"K = singular_set(M.topology) ∨ K = smooth_singular_set(M)",
			"U ∈ M.topology",
			"𝒰 ⊆ M.topology",
			"U ⊆ ⋃𝒰",
		},
		Conclusion: "module_isomorphism(real_ring, " +
			"    cohomology_module(«localCochains»(U), j), " +
			"    cohomology_module(singular_cochain_complex_of(«small»), j), " +
			"    singular_cohomology_restriction(«small», j))",
		Abbrev: Abbrev{
			{Name: "small", Text: "singular_small_set(singular_restricted_set(K, U), 𝒰)"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		U *Expr[Set[A]],
		kCase, uOpen Fact,
		𝒰 *Expr[Set[Set[A]]],
		j *Expr[Nat],
		open, covers Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		traces := a.TermAs[Set[Set[A]]]("subtopology(𝒰, U)")
		tracesCover := a.Have(
			"the traces of 𝒰 on U are open in U and cover it",
			"subtopology(𝒰, U) ⊆ subtopology(M.topology, U) ∧ ⋃subtopology(M.topology, U) ⊆ ⋃subtopology(𝒰, U)",
			SplitConj(
				Case(
					"a trace of an open set is open in U",
					By(
						Normalized,
						open,
						topological_space.SubtopologyDef.At(𝒰, U),
						topological_space.SubtopologyDef.At(T, U),
						set_image.ImageSubset.At(a.TermAs[Fun[Set[A], Set[A]]]("λu:set(A). u ∩ U"), 𝒰, T))),
				Case(
					"the points of U lie in members of 𝒰",
					BySets(
						uOpen,
						covers,
						topological_space.SubtopologySpaceOfOpen.At(T, U),
						topological_space.SubtopologySpace.At(𝒰, U)))))
		sameSmall := At(SmallSetTrace, K, U, 𝒰)
		a.Cases(a.Term("K = singular_set(M.topology)"))
		a.When(
			"for the continuous simplices the cochains inside U are those of the subspace U",
			func(b *Argument, continuous Fact) {
				subspace := b.TermAs[Set[Set[A]]]("subtopology(M.topology, U)")
				b.Show(
					"the small-simplex theorem of the subspace U at the traces",
					By(
						continuous,
						sameSmall,
						tracesCover,
						singular_set.SubspaceSingularSet.At(T, U),
						singular_cohomology.ComplexDef.At(subspace),
						singular_cohomology.SmallCochainsQuasiIsomorphism.At(subspace, traces, j)))
			})
		a.Otherwise(
			"for the smooth simplices the cochains inside U are those of the open submanifold U",
			func(b *Argument, notContinuous Fact) {
				submanifold := b.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
				b.Show(
					"the small-simplex theorem of the open submanifold U at the traces",
					By(
						manifold,
						kCase,
						notContinuous,
						uOpen,
						sameSmall,
						tracesCover,
						smooth_singular.OpenSubmanifoldSingularSet.At(M, U),
						smooth_manifold.OpenSubmanifoldDef.At(M, U),
						smooth_singular.CohomologyModuleDef.At(submanifold, j),
						smooth_singular.SmoothSmallCochainsQuasiIsomorphism.At(submanifold, traces, j)))
			})
	}),
})}

// SingularSheafComparison — on a manifold, for the continuous and for the
// smooth singular simplices, the comparison through the local quotient is an
// isomorphism from the singular cohomology of every open set to the sheaf
// cohomology there of the locally constant real functions, commuting with
// restriction to a smaller open set. The local quotients are an acyclic
// resolution of the locally constant functions (LocalCochainResolution,
// LocalCochainQuotientSheaf), so the comparison of an acyclic resolution on the
// open site is an isomorphism from their cohomology over U
// (OpenSiteResolutionComparison); taking classes is one from the
// cohomology of the cochains over U (CochainsToLocalQuotient, the small-simplex
// theorem over U being SmallCochainsOverOpen), and the composite is the
// comparison. Taking classes commutes with restriction from U to V on
// cohomology, and the comparison's own restriction clause gives the one
// here.
var SingularSheafComparison = singularSheafComparisonThm{family.Add(registry.ProofEntry{
	Name: "SingularSheafComparison",
	Key:  "prop_8cb5cdd67ac6656e",
	Reading: "For K = singular_set(M.topology), SubspaceSingularSet reads «localCochains»(U) " +
		"as singular_cochain_complex(subtopology(M.topology, U)), the continuous singular cochains " +
		"of the subspace, so the isomorphism runs from the continuous singular cohomology of the " +
		"subspace U; at U = ⋃M.topology the cochains are singular_cochain_complex(M.topology). For " +
		"K = smooth_singular_set(M), OpenSubmanifoldSingularSet reads it as the cochains of " +
		"smooth_singular_set(open_submanifold(M, U)), whose cohomology is " +
		"smooth_singular_cohomology_module of the open submanifold. The square restricts along the " +
		"inclusion of an open V ⊆ U on both sides.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A). ∀U:set(A). ∀k:num.",
		Hypotheses: []string{
			"K = singular_set(M.topology) ∨ K = smooth_singular_set(M)",
			"U ∈ M.topology",
		},
		Conclusion: "module_isomorphism(real_ring, " +
			"    cohomology_module(«localCochains»(U), k), " +
			"    sheaf_cohomology(real_ring, " +
			"        open_site(M.topology), " +
			"        ⋃M.topology, " +
			"        open_site_lifts, " +
			"        «push», " +
			"        «constants», " +
			"        «constantRestrict», " +
			"        U, " +
			"        k), " +
			"    singular_sheaf_comparison(M.topology, K, U, k)) ∧ " +
			"(∀V:set(A). ∀c:set(((num → real) → A) → real). " +
			"    V ∈ M.topology ∧ V ⊆ U ∧ c ∈ cohomology(«localCochains»(U), k) ⇒ " +
			"    singular_sheaf_comparison(M.topology, " +
			"        K, " +
			"        V, " +
			"        k, " +
			"        cohomology_map(«localCochains»(V), «restrictTo»(V), k, c)) = " +
			"    cohomology_map(«godement»(V), " +
			"        «godementRestrict»(V), " +
			"        k, " +
			"        singular_sheaf_comparison(M.topology, K, U, k, c)))",
		Abbrev: Abbrev{
			{Name: "godement", Text: "λW:set(A). " +
				"    godement_complex(real_ring, " +
				"        open_site(M.topology), " +
				"        ⋃M.topology, " +
				"        open_site_lifts, " +
				"        «push», " +
				"        «constants», " +
				"        «constantRestrict», " +
				"        W)"},
			{Name: "godementRestrict", Text: "λV:set(A). " +
				"λm:num. " +
				"λγ:(num → set(prod(num, num → prod(A, bool)) → prod(set(A), prod(bool, A → real)))). " +
				"λq:num. " +
				"    godement_restriction(real_ring, " +
				"        open_site(M.topology), " +
				"        ⋃M.topology, " +
				"        open_site_lifts, " +
				"        «push», " +
				"        «constants», " +
				"        «constantRestrict», " +
				"        q, " +
				"        mk_morphism(V, U, ⊤), " +
				"        γ(q))"},
			{Name: "quotientGodement", Text: "λj:num. " +
				"    godement_complex(real_ring, " +
				"        open_site(M.topology), " +
				"        ⋃M.topology, " +
				"        open_site_lifts, " +
				"        «push», " +
				"        λW:set(A). complex_module(«localQuotient»(W), j), " +
				"        «quotientRestrict»(j), " +
				"        U)"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		U *Expr[Set[A]],
		k *Expr[Nat],
		kCase, uOpen Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		inSingular := a.Have(
			"K is a simplicial subset of the singular set",
			"simplicial_subset(singular_set(M.topology), K)",
			By(
				Normalized,
				kCase,
				singular_set.SingularSetSubSimplicial.At(T),
				smooth_singular.SmoothSingularSet.At(M)))
		resolution := a.Have(
			"the local quotients resolve the locally constant real functions",
			"site_resolution(real_ring, "+
				"    open_site(M.topology), "+
				"    open_site_coverage(M.topology), "+
				"    «constants», "+
				"    «constantRestrict», "+
				"    «localQuotient», "+
				"    «quotientRestrict», "+
				"    «vertexAugmentation»)",
			By(manifold, kCase, LocalCochainResolution.At(M, K)))
		acyclic := a.Have(
			"over U each degree of the local quotients has no sheaf cohomology in positive degrees",
			"∀j m:num. cochain_exact_at(«quotientGodement»(j), m + 1)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.FixAs[Nat]("m")
				positive := b.Have(
					"the successor degree is positive",
					"0 < m + 1",
					ByArith())
				b.Show(
					"each degree is an acyclic sheaf, and U is an object of the open site",
					Simp(Fwd(cochain_complex.CochainExactAtDef)),
					By(
						manifold,
						inSingular,
						positive,
						uOpen,
						open_site.OpenSiteParts.At(T),
						LocalCochainQuotientSheaf.At(M, K, j),
						sheaf_cohomology.SheafAcyclicDef))
			}))
		classes := a.Have(
			"over U taking classes modulo the locally zero cochains is an isomorphism on cohomology",
			"module_isomorphism(real_ring, "+
				"    cohomology_module(«localCochains»(U), k), "+
				"    cohomology_module(«localQuotient»(U), k), "+
				"    cohomology_map(«localQuotient»(U), «localClass»(U), k))",
			By(
				topology,
				inSingular,
				kCase,
				uOpen,
				At(SmallCochainsOverOpen, M, K, U),
				singular_local_cochain.CochainsToLocalQuotient.At(T, K, U, k)))
		comparison := a.Conjuncts(
			GroupPremises(
				topology,
				resolution,
				uOpen,
				acyclic,
				open_site.OpenSiteResolutionComparison.At(
					T,
					a.TermAs[Fun[Set[A], chain_complex.ComplexOps[Real, cochainCosets]]]("«localQuotient»"),
					a.TermAs[Fun3[Nat, openInclusion, cochainCosets, cochainCosets]]("«quotientRestrict»"),
					a.TermAs[Fun2[Set[A], Fun[A, Real], cochainCosets]]("«vertexAugmentation»"),
					U,
					k)),
			"the comparison of the acyclic resolution is an isomorphism from its cohomology over U",
			"and it commutes with restriction to an open V inside U")
		a.Show(
			"the comparison is an isomorphism over U and commutes with restriction to V",
			SplitConj(
				Case(
					"the comparison is taking classes followed by the comparison of the resolution",
					Simp(Fwd(singular_local_cochain.SingularSheafComparisonDef)),
					By(classes, comparison[0], module_homomorphism.IsomorphismCompose)),
				Case(
					"restriction to V commutes with taking classes and with the comparison",
					Derive(func(b *Argument) {
						V := b.FixAs[Set[A]]("V")
						c := b.FixAs[Set[singularCochain]]("c")
						given := b.Conjuncts(
							b.Assume(),
							"V is open",
							"V lies in U",
							"c is a class over U")
						inclusion := b.Have(
							"the inclusion of V in U is a morphism of the open site from V to U",
							"mk_morphism(V, U, ⊤) ∈ open_site(M.topology).morphisms ∧ "+
								"open_site(M.topology).source(mk_morphism(V, U, ⊤)) = V ∧ "+
								"open_site(M.topology).target(mk_morphism(V, U, ⊤)) = U",
							By(uOpen, given[0], given[1], open_site.OpenSiteParts.At(T)))
						quotients := b.Conjuncts(
							GroupPremises(topology, inSingular, singular_local_cochain.LocalQuotientComplex.At(T, K)),
							"over an open set the local quotient is a cochain complex the classes "+
								"map onto, and maps keeping the locally zero cochains pass to it",
							"restricting a class along an inclusion gives the class of the restriction")
						onU := b.Conjuncts(
							GroupPremises(uOpen, quotients[0].At(U)),
							"over U the locally zero cochains are a subcomplex",
							"the local quotient over U is a cochain complex",
							"taking classes over U is a cochain map onto it",
							"every element of it is a class",
							"a cochain map keeping the locally zero cochains passes to it")
						onV := b.Conjuncts(
							GroupPremises(given[0], quotients[0].At(V)),
							"over V the locally zero cochains are a subcomplex",
							"the local quotient over V is a cochain complex",
							"taking classes over V is a cochain map onto it",
							"every element of it is a class",
							"a cochain map keeping the locally zero cochains passes to it")
						restricts := b.Conjuncts(
							b.Have(
								"restriction from U to V is a cochain map keeping the locally zero cochains",
								"cochain_map(«localCochains»(U), «localCochains»(V), «restrictTo»(V)) ∧ "+
									"(∀m:num. ∀u:(((num → real) → A) → real). "+
									"    u ∈ singular_local_zero(M.topology, K, U, m) ⇒ "+
									"    singular_cochain_restriction(singular_restricted_set(K, V), m, u) ∈ "+
									"    singular_local_zero(M.topology, K, V, m))",
								By(topology, inSingular, inclusion, singular_local_cochain.LocalCochainPresheaf.At(T, K))),
							"restriction from U to V is a cochain map",
							"keeping the locally zero cochains")
						cochainsU := b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(U)")
						cochainsV := b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(V)")
						quotientU := b.TermAs[chain_complex.ComplexOps[Real, cochainCosets]]("«localQuotient»(U)")
						quotientV := b.TermAs[chain_complex.ComplexOps[Real, cochainCosets]]("«localQuotient»(V)")
						classU := b.TermAs[Fun2[Nat, singularCochain, cochainCosets]]("«localClass»(U)")
						classV := b.TermAs[Fun2[Nat, singularCochain, cochainCosets]]("«localClass»(V)")
						restrict := b.TermAs[Fun2[Nat, singularCochain, singularCochain]](
							"«restrictTo»(V)")
						restrictClass := b.TermAs[Fun2[Nat, cochainCosets, cochainCosets]](
							"λj:num. «quotientRestrict»(j, mk_morphism(V, U, ⊤))")
						passes := b.Conjuncts(
							GroupPremises(
								onV[0],
								restricts[0],
								restricts[1],
								onU[4].At(
									cochainsV,
									b.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(M.topology, K, V)"),
									restrict)),
							"restriction from U to V passes to the local quotients as a cochain map",
							"taking the class of a cochain to the class of its restriction")
						complexes := b.Have(
							"the cochains of K inside U and inside V are cochain complexes",
							"cochain_complex(real_ring, «localCochains»(U)) ∧ cochain_complex(real_ring, «localCochains»(V))",
							By(onU[0], onV[0], cochain_complex.CochainSubcomplexDef))
						square := b.Have(
							"on cohomology, taking classes commutes with restriction from U to V",
							"cohomology_map(«localQuotient»(V), "+
								"    λj:num. «quotientRestrict»(j, mk_morphism(V, U, ⊤)), "+
								"    k, "+
								"    cohomology_map(«localQuotient»(U), «localClass»(U), k, c)) = "+
								"cohomology_map(«localQuotient»(V), "+
								"    «localClass»(V), "+
								"    k, "+
								"    cohomology_map(«localCochains»(V), «restrictTo»(V), k, c))",
							By(
								complexes,
								onU[1],
								onU[2],
								onV[1],
								onV[2],
								restricts[0],
								passes[0],
								passes[1],
								given[2],
								cochain_complex.CohomologyMapCompose.At(
									realRing, cochainsU, cochainsV, quotientV, restrict, classV, k, c),
								cochain_complex.CohomologyMapCompose.At(
									realRing, cochainsU, quotientU, quotientV, classU, restrictClass, k, c),
								cochain_complex.CohomologyMapCongruence.At(
									realRing,
									cochainsU,
									quotientV,
									b.TermAs[Fun2[Nat, singularCochain, cochainCosets]](
										"λm:num. λx:(((num → real) → A) → real). "+
											"    «quotientRestrict»(m, mk_morphism(V, U, ⊤), «localClass»(U, m, x))"),
									b.TermAs[Fun2[Nat, singularCochain, cochainCosets]](
										"λm:num. λx:(((num → real) → A) → real). "+
											"    «localClass»(V, m, singular_cochain_restriction(singular_restricted_set(K, V), m, x))"),
									k,
									c)))
						class := b.TermAs[Set[cochainCosets]]("cohomology_map(«localQuotient»(U), «localClass»(U), k, c)")
						classIn := b.Have(
							"the class of c modulo the locally zero cochains is a cohomology class of the local quotient",
							"cohomology_map(«localQuotient»(U), «localClass»(U), k, c) ∈ cohomology(«localQuotient»(U), k)",
							By(
								complexes,
								onU[1],
								onU[2],
								given[2],
								cochain_complex.CohomologyMapClass.At(realRing, cochainsU, quotientU, classU, k, c)))
						b.Show(
							"after taking classes, the restriction clause of the naturality at the inclusion of V in U",
							Simp(Fwd(singular_local_cochain.SingularSheafComparisonDef), Fwd(functions.ComposeApply)),
							By(square, given[0], given[1], classIn, comparison[1].At(V, class)))
					}))))
	}),
})}
