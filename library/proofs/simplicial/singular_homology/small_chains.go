// small_chains.go — the chains of simplices small for a cover compute the
// singular homology. Subdivision S and its homotopy H, extended linearly to
// all chains, satisfy ∂S = S∂ and ∂H + H∂ = 1 − S; summed over the first m
// iterates, Dᵐ = Σ_{r<m} H Sʳ satisfies ∂Dᵐ + Dᵐ∂ = 1 − Sᵐ. The small-chain
// homotopy D sums H Sʳ below the depth of each simplex, the least m at which
// Sᵐ of it is small: at a simplex σ of depth m it is Dᵐ, so
// ∂Dσ + D∂σ = σ − Sᵐσ − (Dᵐ − D)(∂σ), where Sᵐσ is small and so is the
// correction, the faces of σ having depth at most m. The retraction
// ρ = 1 − ∂D − D∂ is then a chain map onto the small chains, the identity on
// them, and chain homotopic to the identity by −D: the small chains are a
// chain homotopy equivalent subcomplex, and where K is a simplicial set they
// compute its homology.

package singular_homology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/resolution"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/simplicial/affine_subdivision"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/registry"
)

type (
	simplexMap = Fun[Fun[Nat, Real], D]
	chain      = Fun[simplexMap, A]
	vertexList = Fun[Nat, Fun[Nat, Real]]
)

// SmallChainHomotopyDef — `small_chain_homotopy(R, 𝒰, k, σ)`: the sum of the
// homotopy H after the r-th iterate of the subdivision S, over r below the
// depth of σ, at the generator of the k-simplex σ.
var SmallChainHomotopyDef = smallChainHomotopyDefThm{family.Define(registry.DefEntry{
	Name:  "SmallChainHomotopyDef",
	Key:   "prop_8b360aab8bf946b2",
	Const: "small_chain_homotopy",
	Type:  "ring_ops(A) → set(set(D)) → num → ((num → real) → D) → ((num → real) → D) → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀𝒰:set(set(D)). ∀k:num. ∀σ:((num → real) → D). " +
			"    small_chain_homotopy(R, 𝒰, k, σ) = " +
			"    «homotopy sum»(k, subdivision_depth(𝒰, σ, k), delta_at(R.zero, R.one, σ))",
	},
	Reading: "Defined for every σ; at a singular σ and an open cover 𝒰 the depth is the " +
		"least m at which the m-th subdivision of σ is small, and the sum is the part of the " +
		"homotopy from σ to that subdivision. On a small σ the depth is 0 and the sum is zero.",
	Deps: []registry.EntryLike{
		SubdivisionDepthDef,
		SingularSubdivisionDef,
		SingularSubdivisionHomotopyDef,
	},
})}

// SmallChainRetractionDef — `small_chain_retraction(R, 𝒰, d, n, z)`: the
// identity in degree 0, and z − ∂D(z) − D(∂z) in degree n + 1, D the linear
// extension of small_chain_homotopy and ∂ the boundary of the face maps d.
var SmallChainRetractionDef = smallChainRetractionDefThm{family.Define(registry.DefEntry{
	Name:  "SmallChainRetractionDef",
	Key:   "prop_e861e6c9d45a0e2b",
	Const: "small_chain_retraction",
	Type: "ring_ops(A) → " +
		"set(set(D)) → " +
		"(num → num → ((num → real) → D) → (num → real) → D) → " +
		"num → " +
		"(((num → real) → D) → A) → " +
		"((num → real) → D) → " +
		"A",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀𝒰:set(set(D)). " +
			"∀d:(num → num → ((num → real) → D) → (num → real) → D). " +
			"∀z:(((num → real) → D) → A). " +
			"    small_chain_retraction(R, 𝒰, d, 0, z) = z",
		"∀R:ring_ops(A). " +
			"∀𝒰:set(set(D)). " +
			"∀d:(num → num → ((num → real) → D) → (num → real) → D). " +
			"∀n:num. " +
			"∀z:(((num → real) → D) → A). " +
			"    small_chain_retraction(R, 𝒰, d, suc(n), z) = " +
			"    fun_add(R.add, " +
			"        z, " +
			"        fun_neg(R.neg, " +
			"            fun_add(R.add, " +
			"                simplicial_boundary(R.add, " +
			"                    R.zero, " +
			"                    R.one, " +
			"                    R.neg, " +
			"                    R.mul, " +
			"                    d, " +
			"                    n + 2, " +
			"                    «small homotopy»(n + 1, z)), " +
			"                «small homotopy»(n, " +
			"                    simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, n + 1, z)))))",
	},
	Reading: "Defined on every chain and for every family of face maps d; the retraction " +
		"onto the small chains is this map at the face maps of the singular simplices.",
	Deps: []registry.EntryLike{SmallChainHomotopyDef},
})}

// allSubdivisionHoms — the subdivision and the homotopy of every map of the
// standard simplex are chains, chains of affine simplices pushed forward, so
// their linear extensions are homomorphisms of the chains of all maps.
var allSubdivisionHoms = allSubdivisionHomsThm{family.Add(registry.ProofEntry{
	Name: "allSubdivisionHoms",
	Key:  "prop_15d677c766a29246",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n:num.",
		Conclusion: "(∀τ:((num → real) → D). " +
			"    singular_subdivision(R, n, τ) ∈ finite_supp(R.zero, R.carrier, 𝕌) ∧ " +
			"    singular_subdivision_homotopy(R, n, τ) ∈ finite_supp(R.zero, R.carrier, 𝕌)) ∧ " +
			"module_homomorphism(R, " +
			"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), " +
			"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), " +
			"    «lift»(«subdivision»(n))) ∧ " +
			"module_homomorphism(R, " +
			"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), " +
			"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), " +
			"    «lift»(«homotopy»(n)))",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], n *Expr[Nat]) {
		maps := a.TermAs[Set[simplexMap]]("𝕌")
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		generators := a.Have(
			"every generator is a chain",
			"∀y:((num → real) → D). delta_at(y) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			By(free_module.DeltaAtIn.Read(R), set_basic.InUniv))
		affine := a.Have(
			"the subdivision of Δⁿ is an n-chain of its affine simplices, and its homotopy an (n + 1)-chain",
			"affine_subdivision(R, n, standard_vertices(n)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(n), n)) ∧ "+
				"affine_subdivision_homotopy(R, n, standard_vertices(n)) ∈ "+
				"finite_supp(R.zero, R.carrier, affine_simplices(euclidean_simplex(n), n + 1))",
			By(
				affine_subdivision.StandardVerticesRealize.At(n),
				euclidean_simplex.SimplexConvex,
				affine_subdivision.AffineSubdivisionChains.Read(R).At(
					a.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(n)"),
					n,
					a.TermAs[vertexList]("standard_vertices(n)"))))
		pieces := a.Have(
			"so the subdivision and the homotopy of every map, pushed forward from them, are chains",
			"∀τ:((num → real) → D). "+
				"    singular_subdivision(R, n, τ) ∈ finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
				"    singular_subdivision_homotopy(R, n, τ) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			Derive(func(b *Argument) {
				b.FixAs[simplexMap]("τ")
				b.Show(
					"each is a chain of affine simplices pushed forward along w ↦ τ read through w",
					Simp(
						Fwd(SingularSubdivisionDef),
						Fwd(SingularSubdivisionHomotopyDef),
						Fwd(free_module.FreePushforwardDef)),
					By(
						generators,
						affine,
						free_module.FreeLiftIn.Read(R).At(
							b.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(n), n)"),
							maps,
							b.TermAs[Fun2[vertexList, simplexMap, A]](
								"λw:(num → num → real). delta_at(singular_affine_simplex(τ, n, w))"),
							b.TermAs[Fun[vertexList, A]]("affine_subdivision(R, n, standard_vertices(n))")),
						free_module.FreeLiftIn.Read(R).At(
							b.TermAs[Set[vertexList]]("affine_simplices(euclidean_simplex(n), n + 1)"),
							maps,
							b.TermAs[Fun2[vertexList, simplexMap, A]](
								"λw:(num → num → real). delta_at(singular_affine_simplex(τ, n + 1, w))"),
							b.TermAs[Fun[vertexList, A]]("affine_subdivision_homotopy(R, n, standard_vertices(n))"))))
			}))
		a.Show(
			"each is the linear extension of a map into the chains",
			By(
				pieces,
				free_module.FreeLiftHom.Read(chains).At(
					maps, a.TermAs[Fun2[simplexMap, simplexMap, A]]("«subdivision»(n)")),
				free_module.FreeLiftHom.Read(chains).At(
					maps, a.TermAs[Fun2[simplexMap, simplexMap, A]]("«homotopy»(n)"))))
	}),
})}

// iterateHom — every iterate of the subdivision is a homomorphism of all
// chains: the 0-th is the identity and each next one the subdivision after
// the last.
var iterateHom = iterateHomThm{family.Add(registry.ProofEntry{
	Name: "iterateHom",
	Key:  "prop_5661ce76b7491556",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀k r:num.",
		Conclusion: "module_homomorphism(R, " +
			"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), " +
			"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), " +
			"    «iterate»(k, r))",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], k *Expr[Nat]) {
		ring := a.TermAs[module_record.RingOps[A]]("R")
		all := a.TermAs[module_record.ModuleOps[A, chain]]("free_module_record(R, 𝕌⟨A:(num → real) → D⟩)")
		subdivision := a.TermAs[Fun[chain, chain]]("«lift»(«subdivision»(k))")
		once := a.Have(
			"the subdivision is a homomorphism of all chains",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    «lift»(«subdivision»(k)))",
			By(allSubdivisionHoms.Read(R).At(k)))
		a.Induct("r")
		a.Base(
			"the 0-th iterate is the identity",
			By(
				module_homomorphism.HomSource.Read(once),
				module_homomorphism.HomIdentity,
				functions.IdentityApply,
				nat_arith.FunctionIterateZero))
		a.Step(
			"the next iterate is the subdivision after the last",
			func(b *Argument, ih Fact) {
				last := b.TermAs[Fun[chain, chain]]("«iterate»(k, r)")
				b.Show(
					"a composite of homomorphisms",
					By(
						ih,
						once,
						module_homomorphism.HomCompose.At(ring, all, all, all, last, subdivision),
						module_homomorphism.HomCongruence.At(
							ring,
							all,
							all,
							b.TermAs[Fun[chain, chain]]("«lift»(«subdivision»(k)) ∘ «iterate»(k, r)"),
							b.TermAs[Fun[chain, chain]]("«iterate»(k, suc(r))")),
						functions.ComposeApply,
						nat_arith.FunctionIterateSuc))
			})
	}),
})}

// faceInK — the i-th face of a simplex σ of K, a family of singular simplices
// closed under reading through affine simplices, is a simplex of K whose
// image lies in that of σ: it is σ read through the i-th face of the
// standard vertices, an affine simplex of the standard simplex.
var faceInK = faceInKThm{family.Add(registry.ProofEntry{
	Name: "faceInK",
	Key:  "prop_b274544e72425f65",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀n:num. " +
			"∀σ:((num → real) → D). " +
			"∀i:num.",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"σ ∈ K.simplices(n + 1)",
			"i ≤ n + 1",
		},
		Conclusion: "singular_set(T).d(n + 1, i, σ) ∈ K.simplices(n) ∧ " +
			"image(singular_set(T).d(n + 1, i, σ), euclidean_simplex(n)) ⊆ image(σ, euclidean_simplex(n + 1))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		n *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], D],
		i *Expr[Nat],
		singular, closed, inK, bound Fact,
	) {
		above := a.TermAs[Nat]("n + 1")
		standard := a.TermAs[vertexList]("standard_vertices(n + 1)")
		affineSimplicial := a.Have(
			"the affine simplices of Δⁿ⁺¹ form a simplicial set",
			"simplicial_set(affine_set(euclidean_simplex(n + 1)))",
			By(affine_subdivision.AffineSetSimplicial.At(
				a.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(n + 1)"))))
		vertices := a.TermAs[vertexList]("tuple_delete(i, standard_vertices(n + 1))")
		isSingular := a.Have(
			"σ is a singular simplex",
			"σ ∈ singular_simplices(T, n + 1)",
			BySets(inK, singular.At(above)))
		face := a.Have(
			"its i-th face is σ read through the i-th face of the standard vertices",
			"singular_set(T).d(n + 1, i, σ) = "+
				"singular_affine_simplex(σ, n, tuple_delete(i, standard_vertices(n + 1)))",
			By(
				Normalized,
				a.Simplified(isSingular, Fwd(singular_set.SingularSimplicesMember)),
				bound,
				SingularAffineIdentity.At(above, σ),
				SingularAffineFace.At(T, n, i, σ, standard)))
		a.Show(
			"the i-th face of the standard vertices is an affine n-simplex "+
				"of Δⁿ⁺¹, which keeps σ in K and its image inside that of σ",
			face.Rw(),
			By(
				inK,
				bound,
				affine_subdivision.StandardVerticesRealize.At(above),
				simplicial_set.FaceIn.Read(affineSimplicial).At(n, i, standard),
				closed.At(above, n, σ, vertices),
				SingularAffineImage.At(above, n, σ, vertices)))
	}),
})}

// boundarySupport — for a family K of singular simplices closed under
// reading through affine simplices, the boundary keeps the chains of K among
// the chains of K and the small chains among the small chains: every face of
// a simplex σ of K is a simplex of K with its image inside that of σ
// (faceInK), so inside any member of the cover that holds σ.
var boundarySupport = boundarySupportThm{family.Add(registry.ProofEntry{
	Name: "boundarySupport",
	Key:  "prop_a9f2b0b95bd4e816",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T 𝒰:set(set(D)). ∀K:simplicial_ops((num → real) → D). ∀n:num.",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
		},
		Conclusion: "(∀z:(((num → real) → D) → A). " +
			"    z ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 1)) ⇒ " +
			"    «boundary»(n + 1, z) ∈ finite_supp(R.zero, R.carrier, K.simplices(n))) ∧ " +
			"(∀z:(((num → real) → D) → A). " +
			"    z ∈ finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n + 1)) ⇒ " +
			"    «boundary»(n + 1, z) ∈ finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		n *Expr[Nat],
		singular, closed Fact,
	) {
		above := a.TermAs[Nat]("n + 1")
		faceMaps := a.TermAs[Fun3[Nat, Nat, simplexMap, simplexMap]]("singular_set(T).d")
		inK := a.Have(
			"the faces of a simplex of K form an n-chain of K",
			Statement{
				Binders: "∀σ:((num → real) → D).",
				Hypotheses: []string{
					"σ ∈ K.simplices(n + 1)",
				},
				Conclusion: "face_sum(R.add, R.zero, R.one, R.neg, R.mul, singular_set(T).d, n + 1, σ) ∈ " +
					"finite_supp(R.zero, R.carrier, K.simplices(n))",
			},
			Derive(func(b *Argument) {
				σ := b.FixAs[simplexMap]("σ")
				simplex := b.Assume()
				b.Show(
					"each face lies in K",
					By(
						singular,
						closed,
						simplex,
						At(faceInK, T, K, n, σ),
						simplicial_chain.FaceSumWithin.Read(R).At(
							faceMaps, b.TermAs[Set[simplexMap]]("K.simplices(n)"), above, σ)))
			}))
		inSmall := a.Have(
			"and the faces of a small simplex a small n-chain",
			Statement{
				Binders: "∀σ:((num → real) → D).",
				Hypotheses: []string{
					"σ ∈ singular_small_set(K, 𝒰).simplices(n + 1)",
				},
				Conclusion: "face_sum(R.add, R.zero, R.one, R.neg, R.mul, singular_set(T).d, n + 1, σ) ∈ " +
					"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n))",
			},
			Derive(func(b *Argument) {
				σ := b.FixAs[simplexMap]("σ")
				small := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(singular_set.SmallSetDef)),
					"σ is a simplex of K",
					"inside a member of 𝒰")
				u, inside := b.UnpackAs[Set[D]](small[1], "u")
				smallFaces := b.Have(
					"each face of σ lies in K, with its image in that of σ, so inside u",
					"∀i:num. i ≤ n + 1 ⇒ singular_set(T).d(n + 1, i, σ) ∈ singular_small_set(K, 𝒰).simplices(n)",
					Derive(func(e *Argument) {
						i := e.FixAs[Nat]("i")
						bound := e.Assume()
						face := e.Conjuncts(
							GroupPremises(singular, closed, small[0], bound, faceInK.At(T, K, n, σ, i)),
							"the face lies in K",
							"its image lies in that of σ")
						e.Show(
							"so it is small",
							By(
								face[0],
								inside,
								set_order.SubsetTrans.At(
									e.TermAs[Set[D]]("image(singular_set(T).d(n + 1, i, σ), euclidean_simplex(n))"),
									e.TermAs[Set[D]]("image(σ, euclidean_simplex(n + 1))"),
									u),
								face[1]))
					}))
				b.Show(
					"each face lies among the small simplices",
					By(
						smallFaces,
						simplicial_chain.FaceSumWithin.Read(R).At(
							faceMaps,
							b.TermAs[Set[simplexMap]]("singular_small_set(K, 𝒰).simplices(n)"),
							above,
							σ)))
			}))
		a.Show(
			"the boundary is the face sum extended linearly",
			Simp(Fwd(simplicial_chain.SimplicialBoundaryDef)),
			By(inK, inSmall, free_module.FreeLiftIn.Read(R)))
	}),
})}

// subdivisionSupport — for a family K of simplices closed under reading
// through affine simplices, the subdivision keeps the chains of K among the
// chains of K and the homotopy takes them to chains of K one degree up, as
// they do at every simplex of K.
var subdivisionSupport = subdivisionSupportThm{family.Add(registry.ProofEntry{
	Name: "subdivisionSupport",
	Key:  "prop_664802c46da3f492",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀n:num. " +
			"∀z:(((num → real) → D) → A).",
		Hypotheses: []string{
			"«affine-closed»(K)",
			"z ∈ finite_supp(R.zero, R.carrier, K.simplices(n))",
		},
		Conclusion: "«lift»(«subdivision»(n), z) ∈ finite_supp(R.zero, R.carrier, K.simplices(n)) ∧ " +
			"«lift»(«homotopy»(n), z) ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 1))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		n *Expr[Nat],
		z *Arrow[simplexMap, A],
		closed, zIn Fact,
	) {
		onK := a.Have(
			"the subdivision of a simplex of K is a chain of K, and its homotopy one degree up",
			Statement{
				Binders: "∀σ:((num → real) → D).",
				Hypotheses: []string{
					"σ ∈ K.simplices(n)",
				},
				Conclusion: "singular_subdivision(R, n, σ) ∈ finite_supp(R.zero, R.carrier, K.simplices(n)) ∧ " +
					"singular_subdivision_homotopy(R, n, σ) ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 1))",
			},
			By(closed, SingularSubdivisionChains.Read(R)))
		a.Show(
			"each extends linearly from the simplices",
			By(zIn, onK, free_module.FreeLiftIn.Read(R)))
	}),
})}

// homotopySmall — the homotopy keeps small chains small: the homotopy of a
// small simplex is made of simplices of K inside its image, so inside the
// member of the cover that holds it.
var homotopySmall = homotopySmallThm{family.Add(registry.ProofEntry{
	Name: "homotopySmall",
	Key:  "prop_90e114acf23875ef",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀𝒰:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀n:num. " +
			"∀z:(((num → real) → D) → A).",
		Hypotheses: []string{
			"«affine-closed»(K)",
			"z ∈ finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n))",
		},
		Conclusion: "«lift»(«homotopy»(n), z) ∈ " +
			"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n + 1))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		n *Expr[Nat],
		z *Arrow[simplexMap, A],
		closed, zIn Fact,
	) {
		onSmall := a.Have(
			"the homotopy of a small simplex is a small chain",
			Statement{
				Binders: "∀σ:((num → real) → D).",
				Hypotheses: []string{
					"σ ∈ singular_small_set(K, 𝒰).simplices(n)",
				},
				Conclusion: "singular_subdivision_homotopy(R, n, σ) ∈ " +
					"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n + 1))",
			},
			Derive(func(b *Argument) {
				σ := b.FixAs[simplexMap]("σ")
				small := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(singular_set.SmallSetDef)),
					"σ is a simplex of K",
					"inside a member of 𝒰")
				_, inside := b.UnpackAs[Set[D]](small[1], "u")
				homotopy := b.Conjuncts(
					GroupPremises(closed, small[0], SingularSubdivisionChains.Read(R).At(K, n, σ)),
					"the subdivision of σ is a chain of K",
					"its homotopy is a chain of K",
					"the subdivision is a chain of simplices inside the image of σ",
					"so is the homotopy")
				b.Show(
					"its simplices lie in K, inside the image of σ and so inside u",
					Simp(Fwd(singular_set.SmallSetDef), Fwd(function_module.FiniteSuppMember)),
					BySets(
						b.Simplified(homotopy[1], Fwd(function_module.FiniteSuppMember)),
						b.Simplified(homotopy[3], Fwd(function_module.FiniteSuppMember)),
						inside))
			}))
		a.Show(
			"it extends linearly from the simplices",
			By(
				zIn,
				onSmall,
				free_module.FreeLiftIn.Read(R).At(
					a.TermAs[Set[simplexMap]]("singular_small_set(K, 𝒰).simplices(n)"),
					a.TermAs[Set[simplexMap]]("singular_small_set(K, 𝒰).simplices(n + 1)"),
					a.TermAs[Fun2[simplexMap, simplexMap, A]]("«homotopy»(n)"),
					z)))
	}),
})}

// chainIdentities — the subdivision identities of a singular simplex extend
// to its chains: on a singular (k + 1)-chain z, ∂S(z) = S(∂z) and
// ∂H(z) + H(∂z) = z − S(z). Both sides of each are homomorphisms of the
// singular (k + 1)-chains into all chains, composites of the boundary, the
// subdivision and the homotopy, and they agree on the generators.
var chainIdentities = chainIdentitiesThm{family.Add(registry.ProofEntry{
	Name: "chainIdentities",
	Key:  "prop_649d8c217deac3f8",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T:set(set(D)). ∀k:num. ∀z:(((num → real) → D) → A).",
		Hypotheses: []string{
			"z ∈ finite_supp(R.zero, R.carrier, singular_simplices(T, k + 1))",
		},
		Conclusion: "«boundary»(k + 1, «lift»(«subdivision»(k + 1), z)) = " +
			"«lift»(«subdivision»(k), «boundary»(k + 1, z)) ∧ " +
			"fun_add(«boundary»(k + 2, «lift»(«homotopy»(k + 1), z)), " +
			"    «lift»(«homotopy»(k), «boundary»(k + 1, z))) = " +
			"fun_add(z, fun_neg(«lift»(«subdivision»(k + 1), z)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[Set[Set[D]]],
		k *Expr[Nat],
		z *Arrow[simplexMap, A],
		zIn Fact,
	) {
		type chainMap = Fun[chain, chain]
		above := a.TermAs[Nat]("k + 1")
		ring := a.TermAs[module_record.RingOps[A]]("R")
		all := a.TermAs[module_record.ModuleOps[A, chain]]("free_module_record(R, 𝕌⟨A:(num → real) → D⟩)")
		here := a.TermAs[module_record.ModuleOps[A, chain]](
			"free_module_record(R, singular_simplices(T, k + 1))")
		simplices := a.TermAs[Set[simplexMap]]("singular_simplices(T, k + 1)")
		faceMaps, faces := a.LetAs[Fun3[Nat, Nat, simplexMap, simplexMap]]("d", "singular_set(T).d")
		boundaryUp := a.TermAs[chainMap](
			"simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 2)")
		boundaryHere := a.TermAs[chainMap](
			"simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1)")
		subdivisionHere := a.TermAs[chainMap]("«lift»(«subdivision»(k + 1))")
		subdivisionDown := a.TermAs[chainMap]("«lift»(«subdivision»(k))")
		homotopyHere := a.TermAs[chainMap]("«lift»(«homotopy»(k + 1))")
		homotopyDown := a.TermAs[chainMap]("«lift»(«homotopy»(k))")
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		subdivisions := a.Conjuncts(
			allSubdivisionHoms.Read(R).At(above),
			"the subdivision and the homotopy of every map in degree k + 1 are chains",
			"the subdivision in degree k + 1 is a homomorphism of all chains",
			"and so is the homotopy")
		lower := a.Conjuncts(
			allSubdivisionHoms.Read(R).At(k),
			"the subdivision and the homotopy of every map in degree k are chains",
			"the subdivision in degree k is a homomorphism of all chains",
			"and so is the homotopy")
		boundaryHereHom := simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, above)
		subdivisionFrom := a.Have(
			"the subdivision is a homomorphism out of the singular (k + 1)-chains",
			"module_homomorphism(R, "+
				"    free_module_record(R, singular_simplices(T, k + 1)), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    «lift»(«subdivision»(k + 1)))",
			By(subdivisions[1], free_module.FreeHomFrom.Read(R).At(all, simplices, subdivisionHere)))
		homotopyFrom := a.Have(
			"and so is the homotopy",
			"module_homomorphism(R, "+
				"    free_module_record(R, singular_simplices(T, k + 1)), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    «lift»(«homotopy»(k + 1)))",
			By(subdivisions[2], free_module.FreeHomFrom.Read(R).At(all, simplices, homotopyHere)))
		boundaryFrom := a.Have(
			"and the boundary",
			"module_homomorphism(R, "+
				"    free_module_record(R, singular_simplices(T, k + 1)), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1))",
			By(boundaryHereHom, free_module.FreeHomFrom.Read(R).At(all, simplices, boundaryHere)))
		identityFrom := a.Have(
			"and the inclusion",
			"module_homomorphism(R, "+
				"    free_module_record(R, singular_simplices(T, k + 1)), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    λu:(((num → real) → D) → A). u)",
			By(
				a.Simplified(
					GroupPremises(chains, module_homomorphism.HomIdentity.At(ring, all)),
					Fwd(functions.IdentityApply)),
				free_module.FreeHomFrom.Read(R).At(
					all, simplices, a.TermAs[chainMap]("λu:(((num → real) → D) → A). u"))))
		boundaryOfSubdivision := a.Simplified(
			GroupPremises(
				subdivisionFrom,
				boundaryHereHom,
				module_homomorphism.HomCompose.At(ring, here, all, all, subdivisionHere, boundaryHere)),
			Fwd(functions.ComposeApply))
		subdivisionOfBoundary := a.Simplified(
			GroupPremises(
				boundaryFrom,
				lower[1],
				module_homomorphism.HomCompose.At(ring, here, all, all, boundaryHere, subdivisionDown)),
			Fwd(functions.ComposeApply))
		boundaryOfHomotopy := a.Simplified(
			GroupPremises(
				homotopyFrom,
				simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, a.TermAs[Nat]("k + 2")),
				module_homomorphism.HomCompose.At(ring, here, all, all, homotopyHere, boundaryUp)),
			Fwd(functions.ComposeApply))
		homotopyOfBoundary := a.Simplified(
			GroupPremises(
				boundaryFrom,
				lower[2],
				module_homomorphism.HomCompose.At(ring, here, all, all, boundaryHere, homotopyDown)),
			Fwd(functions.ComposeApply))
		left := a.Simplified(GroupPremises(
			boundaryOfHomotopy,
			homotopyOfBoundary,
			module_homomorphism.HomPointwiseSum.At(ring, here, all,
				a.TermAs[chainMap](
					"λu:(((num → real) → D) → A). "+
						"    simplicial_boundary(R.add, "+
						"        R.zero, "+
						"        R.one, "+
						"        R.neg, "+
						"        R.mul, "+
						"        d, "+
						"        k + 2, "+
						"        «lift»(«homotopy»(k + 1), u))"),
				a.TermAs[chainMap](
					"λu:(((num → real) → D) → A). "+
						"    «lift»(«homotopy»(k), "+
						"        simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, u))"))))
		right := a.Simplified(GroupPremises(
			identityFrom,
			subdivisionFrom,
			module_homomorphism.HomDiff.At(
				ring, here, all, a.TermAs[chainMap]("λu:(((num → real) → D) → A). u"), subdivisionHere)))
		onGenerators := a.Have(
			"on a generator at a singular simplex both identities are those of the simplex",
			Statement{
				Binders: "∀σ:((num → real) → D).",
				Hypotheses: []string{
					"σ ∈ singular_simplices(T, k + 1)",
				},
				Conclusion: "simplicial_boundary(R.add, " +
					"    R.zero, " +
					"    R.one, " +
					"    R.neg, " +
					"    R.mul, " +
					"    d, " +
					"    k + 1, " +
					"    «lift»(«subdivision»(k + 1), delta_at(σ))) = " +
					"«lift»(«subdivision»(k), " +
					"    simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, delta_at(σ))) ∧ " +
					"fun_add(simplicial_boundary(R.add, " +
					"        R.zero, " +
					"        R.one, " +
					"        R.neg, " +
					"        R.mul, " +
					"        d, " +
					"        k + 2, " +
					"        «lift»(«homotopy»(k + 1), delta_at(σ))), " +
					"    «lift»(«homotopy»(k), " +
					"        simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, delta_at(σ)))) = " +
					"fun_add(delta_at(σ), fun_neg(«lift»(«subdivision»(k + 1), delta_at(σ))))",
			},
			Derive(func(b *Argument) {
				σ := b.FixAs[simplexMap]("σ")
				singular := b.Assume()
				maps := b.TermAs[Set[simplexMap]]("𝕌")
				subdivisionAt := b.Have(
					"S takes the generator at σ to the subdivision of σ",
					"«lift»(«subdivision»(k + 1), delta_at(σ)) = singular_subdivision(R, k + 1, σ)",
					By(
						subdivisions[0],
						set_basic.InUniv.At(σ),
						free_module.FreeLiftDelta.Read(chains).At(
							maps,
							b.TermAs[Fun2[simplexMap, simplexMap, A]]("«subdivision»(k + 1)"),
							σ)))
				homotopyAt := b.Have(
					"and H to the homotopy of σ",
					"«lift»(«homotopy»(k + 1), delta_at(σ)) = singular_subdivision_homotopy(R, k + 1, σ)",
					By(
						subdivisions[0],
						set_basic.InUniv.At(σ),
						free_module.FreeLiftDelta.Read(chains).At(
							maps,
							b.TermAs[Fun2[simplexMap, simplexMap, A]]("«homotopy»(k + 1)"),
							σ)))
				b.Show(
					"at σ the boundary commutes with the subdivision, and ∂H + H∂ is the identity less S",
					subdivisionAt.Rw(),
					homotopyAt.Rw(),
					By(
						b.Simplified(singular, Fwd(singular_set.SingularSimplicesMember)),
						faces,
						SingularSubdivisionChainMap.Read(R).At(T, k, σ),
						SingularSubdivisionHomotopy.Read(R).At(T, k, σ)))
			}))
		a.Show(
			"two homomorphisms of the singular (k + 1)-chains that agree on the generators agree on z",
			By(
				zIn,
				boundaryOfSubdivision,
				subdivisionOfBoundary,
				left,
				right,
				onGenerators,
				free_module.FreeLiftUnique.Read(chains).At(
					simplices,
					a.TermAs[chainMap](
						"λu:(((num → real) → D) → A). "+
							"    simplicial_boundary(R.add, "+
							"        R.zero, "+
							"        R.one, "+
							"        R.neg, "+
							"        R.mul, "+
							"        d, "+
							"        k + 1, "+
							"        «lift»(«subdivision»(k + 1), u))"),
					a.TermAs[chainMap](
						"λu:(((num → real) → D) → A). "+
							"    «lift»(«subdivision»(k), "+
							"        simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, u))"),
					z),
				free_module.FreeLiftUnique.Read(chains).At(
					simplices,
					a.TermAs[chainMap]("λu:(((num → real) → D) → A). "+
						"    fun_add(R.add, "+
						"        simplicial_boundary(R.add, "+
						"            R.zero, "+
						"            R.one, "+
						"            R.neg, "+
						"            R.mul, "+
						"            d, "+
						"            k + 2, "+
						"            «lift»(«homotopy»(k + 1), u)), "+
						"        «lift»(«homotopy»(k), "+
						"            simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, u)))"),
					a.TermAs[chainMap](
						"λu:(((num → real) → D) → A). fun_add(R.add, u, fun_neg(R.neg, «lift»(«subdivision»(k + 1), u)))"),
					z)))
	}),
})}

// vertexHomotopy — the homotopy vanishes on singular 0-chains, as it does on
// each singular 0-simplex.
var vertexHomotopy = vertexHomotopyThm{family.Add(registry.ProofEntry{
	Name: "vertexHomotopy",
	Key:  "prop_b1f1dacd1c5ab168",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T:set(set(D)). ∀z:(((num → real) → D) → A).",
		Hypotheses: []string{
			"z ∈ finite_supp(R.zero, R.carrier, singular_simplices(T, 0))",
		},
		Conclusion: "«lift»(«homotopy»(0), z) = fun_zero(R.zero)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[Set[Set[D]]],
		z *Arrow[simplexMap, A],
		zIn Fact,
	) {
		a.Show(
			"the homotopy of a singular vertex is zero",
			By(
				zIn,
				singular_set.SingularSimplicesMember,
				SingularSubdivisionVertex.Read(R),
				At(
					free_module.FreeLiftVanishes.Read(R),
					a.TermAs[Set[simplexMap]]("singular_simplices(T, 0)"),
					a.TermAs[Fun2[simplexMap, simplexMap, A]]("«homotopy»(0)"),
					z)))
	}),
})}

// iterateSupport — every iterate of the subdivision keeps the chains of K
// among the chains of K, K closed under reading through affine simplices.
var iterateSupport = iterateSupportThm{family.Add(registry.ProofEntry{
	Name: "iterateSupport",
	Key:  "prop_655967ce74394bfa",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀n r:num. " +
			"∀z:(((num → real) → D) → A).",
		Hypotheses: []string{
			"«affine-closed»(K)",
			"z ∈ finite_supp(R.zero, R.carrier, K.simplices(n))",
		},
		Conclusion: "«iterate»(n, r, z) ∈ finite_supp(R.zero, R.carrier, K.simplices(n))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		n *Expr[Nat],
		closed Fact,
	) {
		a.Induct("r")
		a.Base(
			"the 0-th iterate is the identity",
			By(nat_arith.FunctionIterateZero))
		a.Step(
			"the next iterate subdivides the last, a chain of K",
			func(b *Argument, ih Fact) {
				z := b.FixAs[chain]("z")
				zIn := b.Assume()
				b.Show(
					"the r-th iterate is a chain of K, and the subdivision keeps chains of K",
					Simp(Fwd(nat_arith.FunctionIterateSuc)),
					By(
						ih.At(z),
						closed,
						zIn,
						subdivisionSupport.Read(R).At(K, n, b.TermAs[chain]("«iterate»(n, r, z)"))))
			})
	}),
})}

// iterateCommutes — every iterate of the subdivision commutes with the
// boundary on the chains of K: the subdivision does on singular chains, and
// the iterates keep the chains of K, which are singular chains.
var iterateCommutes = iterateCommutesThm{family.Add(registry.ProofEntry{
	Name: "iterateCommutes",
	Key:  "prop_b71b13776fab5a37",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀T:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀k r:num. " +
			"∀z:(((num → real) → D) → A).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"z ∈ finite_supp(R.zero, R.carrier, K.simplices(k + 1))",
		},
		Conclusion: "«boundary»(k + 1, «iterate»(k + 1, r, z)) = «iterate»(k, r, «boundary»(k + 1, z))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		k *Expr[Nat],
		singular, closed Fact,
	) {
		above := a.TermAs[Nat]("k + 1")
		a.Induct("r")
		a.Base(
			"the 0-th iterates are identities",
			By(nat_arith.FunctionIterateZero))
		a.Step(
			"the boundary passes the subdivision, then the earlier iterates",
			func(b *Argument, ih Fact) {
				z := b.FixAs[chain]("z")
				zIn := b.Assume()
				y := b.TermAs[chain]("«iterate»(k + 1, r, z)")
				yIn := b.Have(
					"the r-th iterate y of z is a chain of K",
					"«iterate»(k + 1, r, z) ∈ finite_supp(R.zero, R.carrier, K.simplices(k + 1))",
					By(zIn, closed, iterateSupport.Read(R).At(K, above, b.TermAs[Nat]("r"), z)))
				ySingular := b.Have(
					"so a singular chain, its support lying in K",
					"«iterate»(k + 1, r, z) ∈ finite_supp(R.zero, R.carrier, singular_simplices(T, k + 1))",
					By(yIn, singular.At(above), function_module.FiniteSuppMono))
				passes := b.Conjuncts(
					GroupPremises(ySingular, chainIdentities.Read(R).At(T, k, y)),
					"the boundary commutes with the subdivision at y",
					"and ∂H(y) + H(∂y) = y − S(y)")
				b.Show(
					"one more subdivision on each side",
					Simp(Fwd(nat_arith.FunctionIterateSuc)),
					By(passes[0], zIn, ih.At(z)))
			})
	}),
})}

// telescope — summing the homotopy over the first m iterates of the
// subdivision telescopes: on a chain z of K in degree k + 1, with Σ the sum of
// H Sʳ over r < m, ∂Σ(z) + Σ(∂z) = z − Sᵐ(z). By induction on m: the next term
// adds ∂H(y) + H(∂y) = y − S(y) at y = Sᵐ(z), since ∂ commutes with Sᵐ.
var telescope = telescopeThm{family.Add(registry.ProofEntry{
	Name: "telescope",
	Key:  "prop_77232b7bf9915ba8",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀T:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀k m:num. " +
			"∀z:(((num → real) → D) → A).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"z ∈ finite_supp(R.zero, R.carrier, K.simplices(k + 1))",
		},
		Conclusion: "fun_add(«boundary»(k + 2, «homotopy sum»(k + 1, m, z)), " +
			"    «homotopy sum»(k, m, «boundary»(k + 1, z))) = " +
			"fun_add(z, fun_neg(«iterate»(k + 1, m, z)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		k *Expr[Nat],
		singular, closed Fact,
	) {
		above := a.TermAs[Nat]("k + 1")
		faceMaps, faces := a.LetAs[Fun3[Nat, Nat, simplexMap, simplexMap]]("d", "singular_set(T).d")
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		monoid := module.AddMonoidOn.Read(chains)
		boundaryUp := a.Have(
			"the boundary out of degree k + 2 is a homomorphism of all chains",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 2))",
			By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, a.TermAs[Nat]("k + 2"))))
		boundaryHere := a.Have(
			"and so is the boundary out of degree k + 1",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1))",
			By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, above)))
		upper := a.Conjuncts(
			allSubdivisionHoms.Read(R).At(above),
			"the subdivision and the homotopy of every map in degree k + 1 are chains",
			"the subdivision in degree k + 1 is a homomorphism of all chains",
			"and so is the homotopy")
		lower := a.Conjuncts(
			allSubdivisionHoms.Read(R).At(k),
			"the subdivision and the homotopy of every map in degree k are chains",
			"the subdivision in degree k is a homomorphism of all chains",
			"and so is the homotopy")
		intoAll := a.Have(
			"a chain of K is a chain",
			Statement{
				Binders: "∀u:(((num → real) → D) → A).",
				Hypotheses: []string{
					"u ∈ finite_supp(R.zero, R.carrier, K.simplices(k + 1))",
				},
				Conclusion: "u ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			},
			By(set_order.SubsetUniv.Inst[simplexMap](), function_module.FiniteSuppMono))
		intoSingular := a.Have(
			"and a singular chain, its support lying in K",
			Statement{
				Binders: "∀u:(((num → real) → D) → A).",
				Hypotheses: []string{
					"u ∈ finite_supp(R.zero, R.carrier, K.simplices(k + 1))",
				},
				Conclusion: "u ∈ finite_supp(R.zero, R.carrier, singular_simplices(T, k + 1))",
			},
			By(singular.At(above), function_module.FiniteSuppMono))
		a.Induct("m")
		a.Base(
			"with no terms both sums vanish, and z less its 0-th iterate is zero",
			func(b *Argument) {
				b.FixAs[chain]("z")
				zIn := b.Assume()
				zAll := b.Have(
					"z is a chain",
					"z ∈ finite_supp(R.zero, R.carrier, 𝕌)",
					By(zIn, intoAll))
				empty := b.Conjuncts(
					b.Have(
						"a sum with no terms is zero",
						"«homotopy sum»(k + 1, 0, z) = fun_zero(R.zero) ∧ "+
							"«homotopy sum»(k, 0, simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, z)) = "+
							"fun_zero(R.zero)",
						By(finite_sum.ModuleSumBelowClauses.Read(monoid))),
					"the sum in degree k + 1 is zero",
					"and the one in degree k")
				zeroBoundary := b.Have(
					"the boundary of zero is zero",
					"simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 2, fun_zero(R.zero)) = "+
						"fun_zero(R.zero)",
					By(module_homomorphism.HomZero.Read(boundaryUp)))
				b.Show(
					"zero on both sides",
					empty[0].Rw(),
					empty[1].Rw(),
					zeroBoundary.Rw(),
					Simp(Fwd(nat_arith.FunctionIterateZero)),
					ByChase(Depth(0), chains, zAll))
			})
		a.Step(
			"one more term: ∂H(y) + H(∂y) = y − S(y) at the m-th iterate y",
			func(b *Argument, ih Fact) {
				z := b.FixAs[chain]("z")
				zIn := b.Assume()
				m := b.TermAs[Nat]("m")
				zAll := b.Have(
					"z is a chain",
					"z ∈ finite_supp(R.zero, R.carrier, 𝕌)",
					By(zIn, intoAll))
				y := b.TermAs[chain]("«iterate»(k + 1, m, z)")
				yIn := b.Have(
					"its m-th iterate y is a chain of K",
					"«iterate»(k + 1, m, z) ∈ finite_supp(R.zero, R.carrier, K.simplices(k + 1))",
					By(zIn, closed, iterateSupport.Read(R).At(K, above, m, z)))
				ySingular := b.Have(
					"so a singular chain",
					"«iterate»(k + 1, m, z) ∈ finite_supp(R.zero, R.carrier, singular_simplices(T, k + 1))",
					By(yIn, intoSingular))
				atY := b.Have(
					"so ∂H(y) + H(∂y) = y − S(y), read at the face maps d",
					"fun_add(simplicial_boundary(R.add, "+
						"        R.zero, "+
						"        R.one, "+
						"        R.neg, "+
						"        R.mul, "+
						"        d, "+
						"        k + 2, "+
						"        «lift»(«homotopy»(k + 1), «iterate»(k + 1, m, z))), "+
						"    «lift»(«homotopy»(k), "+
						"        simplicial_boundary(R.add, "+
						"            R.zero, "+
						"            R.one, "+
						"            R.neg, "+
						"            R.mul, "+
						"            d, "+
						"            k + 1, "+
						"            «iterate»(k + 1, m, z)))) = "+
						"fun_add(«iterate»(k + 1, m, z), fun_neg(«lift»(«subdivision»(k + 1), «iterate»(k + 1, m, z))))",
					By(faces, ySingular, chainIdentities.Read(R).At(T, k, y)))
				commute := b.Have(
					"the boundary of y is the m-th iterate of the boundary of z",
					"simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, «iterate»(k + 1, m, z)) = "+
						"«iterate»(k, m, simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, z))",
					By(zIn, singular, closed, faces, iterateCommutes.Read(R).At(T, K, k, m, z)))
				terms := b.Have(
					"every term of the two sums is a chain",
					"∀r:num. "+
						"    «lift»(«homotopy»(k + 1), «iterate»(k + 1, r, z)) ∈ finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"    «lift»(«homotopy»(k), "+
						"        «iterate»(k, "+
						"            r, "+
						"            simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, z))) ∈ "+
						"    finite_supp(R.zero, R.carrier, 𝕌)",
					Derive(func(c *Argument) {
						r := c.FixAs[Nat]("r")
						iterateUp := c.Have(
							"the r-th iterate in degree k + 1 is a homomorphism of all chains",
							"module_homomorphism(R, free_module_record(R, 𝕌), free_module_record(R, 𝕌), «iterate»(k + 1, r))",
							By(iterateHom.Read(R).At(above, r)))
						iterateDown := c.Have(
							"and so is the one in degree k",
							"module_homomorphism(R, free_module_record(R, 𝕌), free_module_record(R, 𝕌), «iterate»(k, r))",
							By(iterateHom.Read(R).At(k, r)))
						c.Show(
							"the boundary, the iterates and the homotopy are homomorphisms of all chains",
							By(
								zAll,
								module_homomorphism.HomIn.Read(boundaryHere),
								module_homomorphism.HomIn.Read(upper[2]),
								module_homomorphism.HomIn.Read(lower[2]),
								module_homomorphism.HomIn.Read(iterateUp),
								module_homomorphism.HomIn.Read(iterateDown)))
					}))
				split := b.Conjuncts(
					b.Have(
						"one more term in each sum",
						"«homotopy sum»(k + 1, suc(m), z) = "+
							"fun_add(R.add, "+
							"    «homotopy sum»(k + 1, m, z), "+
							"    «lift»(«homotopy»(k + 1), «iterate»(k + 1, m, z))) ∧ "+
							"«homotopy sum»(k, "+
							"    suc(m), "+
							"    simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, z)) = "+
							"fun_add(R.add, "+
							"    «homotopy sum»(k, m, simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, z)), "+
							"    «lift»(«homotopy»(k), "+
							"        «iterate»(k, m, simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, z))))",
						By(terms, finite_sum.ModuleSumBelowClauses.Read(monoid))),
					"the sum in degree k + 1 gains the term at m",
					"and so does the sum in degree k")
				sums := b.Have(
					"the two sums up to m are chains",
					"«homotopy sum»(k + 1, m, z) ∈ finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"«homotopy sum»(k, m, simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, z)) ∈ "+
						"finite_supp(R.zero, R.carrier, 𝕌)",
					By(terms, num_segment.FiniteBelowStrict, module.ModuleSumIn.Read(chains)))
				meets := b.Have(
					"∂ of the first sum, H(y), ∂H(y), y, ∂y, H(∂y) and S(y) are chains",
					"simplicial_boundary(R.add, "+
						"    R.zero, "+
						"    R.one, "+
						"    R.neg, "+
						"    R.mul, "+
						"    d, "+
						"    k + 2, "+
						"    «homotopy sum»(k + 1, m, z)) ∈ "+
						"finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"«lift»(«homotopy»(k + 1), «iterate»(k + 1, m, z)) ∈ finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"simplicial_boundary(R.add, "+
						"    R.zero, "+
						"    R.one, "+
						"    R.neg, "+
						"    R.mul, "+
						"    d, "+
						"    k + 2, "+
						"    «lift»(«homotopy»(k + 1), «iterate»(k + 1, m, z))) ∈ "+
						"finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"«iterate»(k + 1, m, z) ∈ finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, «iterate»(k + 1, m, z)) ∈ "+
						"finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"«lift»(«homotopy»(k), "+
						"    simplicial_boundary(R.add, "+
						"        R.zero, "+
						"        R.one, "+
						"        R.neg, "+
						"        R.mul, "+
						"        d, "+
						"        k + 1, "+
						"        «iterate»(k + 1, m, z))) ∈ "+
						"finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"«lift»(«subdivision»(k + 1), «iterate»(k + 1, m, z)) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
					By(
						yIn,
						intoAll,
						sums,
						terms,
						module_homomorphism.HomIn.Read(boundaryUp),
						module_homomorphism.HomIn.Read(boundaryHere),
						module_homomorphism.HomIn.Read(upper[1]),
						module_homomorphism.HomIn.Read(lower[2])))
				additive := b.Have(
					"the boundary of the longer sum is the sum of the boundaries",
					"simplicial_boundary(R.add, "+
						"    R.zero, "+
						"    R.one, "+
						"    R.neg, "+
						"    R.mul, "+
						"    d, "+
						"    k + 2, "+
						"    fun_add(R.add, "+
						"        «homotopy sum»(k + 1, m, z), "+
						"        «lift»(«homotopy»(k + 1), «iterate»(k + 1, m, z)))) = "+
						"fun_add(R.add, "+
						"    simplicial_boundary(R.add, "+
						"        R.zero, "+
						"        R.one, "+
						"        R.neg, "+
						"        R.mul, "+
						"        d, "+
						"        k + 2, "+
						"        «homotopy sum»(k + 1, m, z)), "+
						"    simplicial_boundary(R.add, "+
						"        R.zero, "+
						"        R.one, "+
						"        R.neg, "+
						"        R.mul, "+
						"        d, "+
						"        k + 2, "+
						"        «lift»(«homotopy»(k + 1), «iterate»(k + 1, m, z))))",
					By(sums, meets, module_homomorphism.HomAdd.Read(boundaryUp)))
				previous := b.Have(
					"the induction hypothesis at z: ∂Σₘ(z) + Σₘ(∂z) = z − y",
					"fun_add(simplicial_boundary(R.add, "+
						"        R.zero, "+
						"        R.one, "+
						"        R.neg, "+
						"        R.mul, "+
						"        d, "+
						"        k + 2, "+
						"        «homotopy sum»(k + 1, m, z)), "+
						"    «homotopy sum»(k, "+
						"        m, "+
						"        simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, z))) = "+
						"fun_add(z, fun_neg(«iterate»(k + 1, m, z)))",
					By(zIn, ih))
				b.Show(
					"adding the next term moves the telescope from y to S(y)",
					CalcEq(
						Leg(
							b.TermAs[chain]("fun_add(R.add, "+
								"    fun_add(R.add, "+
								"        simplicial_boundary(R.add, "+
								"            R.zero, "+
								"            R.one, "+
								"            R.neg, "+
								"            R.mul, "+
								"            d, "+
								"            k + 2, "+
								"            «homotopy sum»(k + 1, m, z)), "+
								"        simplicial_boundary(R.add, "+
								"            R.zero, "+
								"            R.one, "+
								"            R.neg, "+
								"            R.mul, "+
								"            d, "+
								"            k + 2, "+
								"            «lift»(«homotopy»(k + 1), «iterate»(k + 1, m, z)))), "+
								"    fun_add(R.add, "+
								"        «homotopy sum»(k, "+
								"            m, "+
								"            simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, z)), "+
								"        «lift»(«homotopy»(k), "+
								"            simplicial_boundary(R.add, "+
								"                R.zero, "+
								"                R.one, "+
								"                R.neg, "+
								"                R.mul, "+
								"                d, "+
								"                k + 1, "+
								"                «iterate»(k + 1, m, z)))))"),
							"each sum gains its term at m, the boundary is additive, and ∂ commutes with Sᵐ",
							split[0].Rw(),
							split[1].Rw(),
							commute.RwRev(),
							additive.Rw()),
						Leg(
							b.TermAs[chain]("fun_add(R.add, "+
								"    fun_add(R.add, "+
								"        simplicial_boundary(R.add, "+
								"            R.zero, "+
								"            R.one, "+
								"            R.neg, "+
								"            R.mul, "+
								"            d, "+
								"            k + 2, "+
								"            «homotopy sum»(k + 1, m, z)), "+
								"        «homotopy sum»(k, "+
								"            m, "+
								"            simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, k + 1, z))), "+
								"    fun_add(R.add, "+
								"        simplicial_boundary(R.add, "+
								"            R.zero, "+
								"            R.one, "+
								"            R.neg, "+
								"            R.mul, "+
								"            d, "+
								"            k + 2, "+
								"            «lift»(«homotopy»(k + 1), «iterate»(k + 1, m, z))), "+
								"        «lift»(«homotopy»(k), "+
								"            simplicial_boundary(R.add, "+
								"                R.zero, "+
								"                R.one, "+
								"                R.neg, "+
								"                R.mul, "+
								"                d, "+
								"                k + 1, "+
								"                «iterate»(k + 1, m, z)))))"),
							"regrouped into ∂Σₘ(z) + Σₘ(∂z) and the new pair of terms",
							ByChase(Depth(0), chains, sums, meets)),
						Leg(
							b.TermAs[chain]("fun_add(R.add, "+
								"    fun_add(z, fun_neg(«iterate»(k + 1, m, z))), "+
								"    fun_add(«iterate»(k + 1, m, z), "+
								"        fun_neg(«lift»(«subdivision»(k + 1), «iterate»(k + 1, m, z)))))"),
							"∂Σₘ(z) + Σₘ(∂z) = z − y, and ∂H(y) + H(∂y) = y − S(y)",
							previous.Rw(),
							atY.Rw()),
						Leg(
							b.TermAs[chain]("fun_add(z, fun_neg(«lift»(«subdivision»(k + 1), «iterate»(k + 1, m, z))))"),
							"y cancels",
							ByChase(Depth(0), chains, zAll, meets)),
						FinalLeg(
							"S(y) is the (m + 1)-th iterate of z",
							By(nat_arith.FunctionIterateSuc))))
			})
	}),
})}

// iterateSimplices — the r-th iterated subdivision of a simplex σ of K is a
// chain of the simplices σ read through the simplices of the r-th iterated
// subdivision of the standard simplex. The subdivision of σ read through v is
// σ read through the subdivision of v (SingularSubdivisionNatural), whose
// simplices are those of the next iterate.
var iterateSimplices = iterateSimplicesThm{family.Add(registry.ProofEntry{
	Name: "iterateSimplices",
	Key:  "prop_b94dc8812f63439b",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀T:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀k:num. " +
			"∀σ:((num → real) → D). " +
			"∀r:num.",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"σ ∈ K.simplices(k)",
		},
		Conclusion: "«iterate»(k, r, delta_at(σ)) ∈ finite_supp(R.zero, R.carrier, «read»(r))",
		Abbrev: Abbrev{
			{Name: "read", Text: "λp:num. " +
				"    {τ:((num → real) → D) | " +
				"        τ ∈ K.simplices(k) ∧ " +
				"        (∃v:(num → num → real). " +
				"            v ∈ affine_subdivision_iterate_simplices(p, k, standard_vertices(k)) ∧ " +
				"            τ = singular_affine_simplex(σ, k, v))}"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], D],
		singular, closed, simplex Fact,
	) {
		standard := a.TermAs[vertexList]("standard_vertices(k)")
		face := a.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(k)")
		isSingular := a.Have(
			"σ is a singular simplex",
			"σ ∈ singular_simplices(T, k)",
			BySets(simplex, singular.At(k)))
		inSimplex := a.Have(
			"the standard vertices are a k-simplex of Δᵏ",
			"standard_vertices(k) ∈ affine_simplices(euclidean_simplex(k), k)",
			By(affine_subdivision.StandardVerticesRealize.At(k)))
		inZero := a.Have(
			"σ is σ read through the one simplex of the 0-th iterate, the standard vertices",
			"σ ∈ «read»(0)",
			Simp(Fwd(affine_subdivision.AffineSubdivisionIterateSimplicesDef)),
			BySets(
				simplex,
				a.Simplified(isSingular, Fwd(singular_set.SingularSimplicesMember)),
				SingularAffineIdentity.At(k, σ)))
		a.Induct("r")
		a.Base(
			"the 0-th iterate is the generator at σ",
			Simp(Fwd(nat_arith.FunctionIterateZero)),
			By(inZero, free_module.DeltaAtIn.Read(R)))
		a.Step(
			"the subdivision of σ read through v is σ read through the subdivision of v",
			func(b *Argument, ih Fact) {
				r := b.TermAs[Nat]("r")
				carried := b.Have(
					"the subdivision carries the simplices of the r-th iterate into chains of the next",
					Statement{
						Binders: "∀τ:((num → real) → D).",
						Hypotheses: []string{
							"τ ∈ «read»(r)",
						},
						Conclusion: "singular_subdivision(R, k, τ) ∈ finite_supp(R.zero, R.carrier, «read»(suc(r)))",
					},
					Derive(func(c *Argument) {
						c.FixAs[simplexMap]("τ")
						parts := c.Conjuncts(
							c.Assume(),
							"τ is a simplex of K",
							"read through a simplex of the r-th iterate")
						v, read := c.UnpackAs[vertexList](parts[1], "v")
						vParts := c.Conjuncts(
							read,
							"v is a simplex of the r-th iterate",
							"τ is σ read through v")
						vAffine := c.Have(
							"v is an affine k-simplex of Δᵏ",
							"v ∈ affine_simplices(euclidean_simplex(k), k)",
							BySets(
								vParts[0],
								inSimplex,
								euclidean_simplex.SimplexConvex,
								affine_subdivision.IterateSimplicesIn.At(face, k, standard, r)))
						affine := c.Conjuncts(
							GroupPremises(
								vAffine,
								euclidean_simplex.SimplexConvex.At(k),
								affine_subdivision.AffineSubdivisionChains.Read(R).At(face, k, v)),
							"the subdivision of v is a k-chain of Δᵏ",
							"so is its homotopy",
							"supported on the subdivision of v")
						onSubdivision := c.Have(
							"so it is a chain of the subdivision of v",
							"affine_subdivision(R, k, v) ∈ finite_supp(R.zero, R.carrier, affine_subdivision_simplices(k, v))",
							Simp(Fwd(function_module.FiniteSuppMember)),
							BySets(c.Simplified(affine[0], Fwd(function_module.FiniteSuppMember)), affine[2]))
						generators := c.Have(
							"σ read through a simplex of the subdivision of v is a simplex of the next iterate",
							Statement{
								Binders: "∀w:(num → num → real).",
								Hypotheses: []string{
									"w ∈ affine_subdivision_simplices(k, v)",
								},
								Conclusion: "delta_at(singular_affine_simplex(σ, k, w)) ∈ " +
									"finite_supp(R.zero, R.carrier, «read»(suc(r)))",
							},
							Derive(func(e *Argument) {
								w := e.FixAs[vertexList]("w")
								wIn := e.Assume()
								wAffine := e.Have(
									"w is an affine k-simplex of Δᵏ",
									"w ∈ affine_simplices(euclidean_simplex(k), k)",
									BySets(
										wIn,
										vAffine,
										euclidean_simplex.SimplexConvex,
										affine_subdivision.AffineSubdivisionSimplicesIn.At(face, k, v)))
								e.Show(
									"it lies in K, and w is a simplex of the next iterate",
									Simp(Fwd(affine_subdivision.AffineSubdivisionIterateSimplicesDef)),
									By(wIn, vParts[0], simplex, wAffine, closed.At(k, k, σ, w), free_module.DeltaAtIn.Read(R)))
							}))
						natural := c.Have(
							"the subdivision of σ read through v is σ read through the subdivision of v",
							"singular_subdivision(R, k, singular_affine_simplex(σ, k, v)) = "+
								"free_pushforward(R, «through σ»(k), affine_subdivision(R, k, v))",
							By(vAffine, SingularSubdivisionNatural.Read(R).At(face, k, σ, v)))
						c.Show(
							"σ read through the subdivision of v, pushed forward",
							vParts[1].Rw(),
							natural.Rw(),
							Simp(Fwd(free_module.FreePushforwardDef)),
							By(
								generators,
								onSubdivision,
								free_module.FreeLiftIn.Read(R).At(
									c.TermAs[Set[vertexList]]("affine_subdivision_simplices(k, v)"),
									c.TermAs[Set[simplexMap]]("«read»(suc(r))"),
									c.TermAs[Fun2[vertexList, simplexMap, A]](
										"λw:(num → num → real). delta_at(singular_affine_simplex(σ, k, w))"),
									c.TermAs[Fun[vertexList, A]]("affine_subdivision(R, k, v)"))))
					}))
				b.Show(
					"one more subdivision of the r-th iterate",
					Simp(Fwd(nat_arith.FunctionIterateSuc)),
					By(
						ih,
						carried,
						free_module.FreeLiftIn.Read(R).At(
							b.TermAs[Set[simplexMap]]("«read»(r)"),
							b.TermAs[Set[simplexMap]]("«read»(suc(r))"),
							b.TermAs[Fun2[simplexMap, simplexMap, A]]("«subdivision»(k)"),
							b.TermAs[chain]("«iterate»(k, r, delta_at(σ))"))))
			})
	}),
})}

// iterateSmall — once the r-th iterated subdivision of a simplex σ of K is
// small for 𝒰, the r-th iterate of σ is a small chain: its simplices are σ
// read through the simplices of the r-th iterated subdivision of the
// standard simplex, each landing in a member of 𝒰.
var iterateSmall = iterateSmallThm{family.Add(registry.ProofEntry{
	Name: "iterateSmall",
	Key:  "prop_edf6fb6fa8536079",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀T 𝒰:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀k:num. " +
			"∀σ:((num → real) → D). " +
			"∀r:num.",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"σ ∈ K.simplices(k)",
			"subdivision_small(𝒰, σ, k, r)",
		},
		Conclusion: "«iterate»(k, r, delta_at(σ)) ∈ " +
			"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(k))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		k *Expr[Nat],
		σ *Arrow[Fun[Nat, Real], D],
		r *Expr[Nat],
		singular, closed, simplex, small Fact,
	) {
		carried := a.Simplified(
			GroupPremises(singular, closed, simplex, iterateSimplices.Read(R).At(T, K, k, σ, r)),
			Fwd(function_module.FiniteSuppMember))
		a.Show(
			"each simplex of the iterate is σ read through a "+
				"simplex of the r-th subdivision, inside a member of 𝒰",
			Simp(Fwd(singular_set.SmallSetDef), Fwd(function_module.FiniteSuppMember)),
			BySets(carried, a.Unfolded(small, SubdivisionSmallDef)))
	}),
})}

// allSmallHomotopyHom — the small-chain homotopy D of every map of the
// standard simplex is a chain, a finite sum of homotopies of iterated
// subdivisions of its generator, so its linear extension is a homomorphism of
// the chains of all maps.
var allSmallHomotopyHom = allSmallHomotopyHomThm{family.Add(registry.ProofEntry{
	Name: "allSmallHomotopyHom",
	Key:  "prop_f7ca5312d498cc5b",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀𝒰:set(set(D)). ∀n:num.",
		Conclusion: "(∀σ:((num → real) → D). " +
			"    small_chain_homotopy(R, 𝒰, n, σ) ∈ finite_supp(R.zero, R.carrier, 𝕌)) ∧ " +
			"module_homomorphism(R, " +
			"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), " +
			"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), " +
			"    «small homotopy»(n))",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], 𝒰 *Expr[Set[Set[D]]], n *Expr[Nat]) {
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		homotopyHom := a.Have(
			"the homotopy is a homomorphism of all chains",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    «lift»(«homotopy»(n)))",
			By(allSubdivisionHoms.Read(R).At(n)))
		pieces := a.Have(
			"the homotopy D of every map is a chain",
			"∀σ:((num → real) → D). small_chain_homotopy(R, 𝒰, n, σ) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			Derive(func(b *Argument) {
				b.FixAs[simplexMap]("σ")
				terms := b.Have(
					"each term is the homotopy of an iterate of a generator, a chain",
					"∀r:num. «lift»(«homotopy»(n), «iterate»(n, r, delta_at(σ))) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
					Derive(func(e *Argument) {
						r := e.FixAs[Nat]("r")
						iterate := e.Have(
							"the r-th iterate is a homomorphism of all chains",
							"module_homomorphism(R, "+
								"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
								"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
								"    «iterate»(n, r))",
							By(iterateHom.Read(R).At(n, r)))
						e.Show(
							"so are the iterate and the homotopy, and the generator is a chain",
							By(
								free_module.DeltaAtIn.Read(R),
								set_basic.InUniv,
								module_homomorphism.HomIn.Read(homotopyHom),
								module_homomorphism.HomIn.Read(iterate)))
					}))
				b.Show(
					"a finite sum of chains",
					Simp(Fwd(SmallChainHomotopyDef)),
					By(terms, num_segment.FiniteBelowStrict, module.ModuleSumIn.Read(chains)))
			}))
		a.Show(
			"D is the linear extension of a map into the chains",
			By(
				pieces,
				free_module.FreeLiftHom.Read(chains).At(
					a.TermAs[Set[simplexMap]]("𝕌"),
					a.TermAs[Fun2[simplexMap, simplexMap, A]](
						"λσ:((num → real) → D). small_chain_homotopy(R, 𝒰, n, σ)"))))
	}),
})}

// homotopyChains — the small-chain homotopy D carries the n-chains of K into
// its (n + 1)-chains, K closed under reading through affine simplices: at a
// simplex of K it is a finite sum of homotopies of iterated subdivisions,
// chains of K one degree up.
var homotopyChains = homotopyChainsThm{family.Add(registry.ProofEntry{
	Name: "homotopyChains",
	Key:  "prop_78da7e7ee1070d6e",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀𝒰:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀n:num. " +
			"∀z:(((num → real) → D) → A).",
		Hypotheses: []string{
			"«affine-closed»(K)",
			"z ∈ finite_supp(R.zero, R.carrier, K.simplices(n))",
		},
		Conclusion: "«small homotopy»(n, z) ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 1))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		n *Expr[Nat],
		z *Arrow[simplexMap, A],
		closed, zIn Fact,
	) {
		pieces := a.Have(
			"the homotopy D of a simplex of K is a chain of K one degree up",
			Statement{
				Binders: "∀σ:((num → real) → D).",
				Hypotheses: []string{
					"σ ∈ K.simplices(n)",
				},
				Conclusion: "small_chain_homotopy(R, 𝒰, n, σ) ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 1))",
			},
			Derive(func(b *Argument) {
				b.FixAs[simplexMap]("σ")
				simplex := b.Assume()
				generator := b.Have(
					"its generator is a chain of K",
					"delta_at(σ) ∈ finite_supp(R.zero, R.carrier, K.simplices(n))",
					By(simplex, free_module.DeltaAtIn.Read(R)))
				upper := b.Have(
					"the (n + 1)-chains of K form a module",
					"module_on(R, free_module_record(R, K.simplices(n + 1)))",
					By(free_module.FreeModuleOn.Read(R)))
				terms := b.Have(
					"each term is the homotopy of an iterate of it, a chain of K one degree up",
					"∀r:num. "+
						"    «lift»(«homotopy»(n), «iterate»(n, r, delta_at(σ))) ∈ "+
						"    finite_supp(R.zero, R.carrier, K.simplices(n + 1))",
					Derive(func(e *Argument) {
						r := e.FixAs[Nat]("r")
						e.Show(
							"the iterates keep chains of K, and the homotopy raises them a degree",
							By(
								generator,
								closed,
								iterateSupport.Read(R).At(K, n, r, e.TermAs[chain]("delta_at(σ)")),
								subdivisionSupport.Read(R).At(K, n, e.TermAs[chain]("«iterate»(n, r, delta_at(σ))"))))
					}))
				b.Show(
					"a finite sum of chains of K",
					Simp(Fwd(SmallChainHomotopyDef)),
					By(terms, num_segment.FiniteBelowStrict, module.ModuleSumIn.Read(upper)))
			}))
		a.Show(
			"D extends linearly from the simplices",
			By(zIn, pieces, free_module.FreeLiftIn.Read(R)))
	}),
})}

// homotopyVanishes — D vanishes on the small chains, a small simplex having
// depth 0 and so an empty sum, and on the 0-chains of K, where every
// homotopy of a singular vertex is zero.
var homotopyVanishes = homotopyVanishesThm{family.Add(registry.ProofEntry{
	Name: "homotopyVanishes",
	Key:  "prop_64b4b3d331dc8ac6",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T 𝒰:set(set(D)). ∀K:simplicial_ops((num → real) → D). ∀n:num.",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
		},
		Conclusion: "(∀z:(((num → real) → D) → A). " +
			"    z ∈ finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n)) ⇒ " +
			"    «small homotopy»(n, z) = fun_zero(R.zero)) ∧ " +
			"(∀z:(((num → real) → D) → A). " +
			"    z ∈ finite_supp(R.zero, R.carrier, K.simplices(0)) ⇒ " +
			"    «small homotopy»(0, z) = fun_zero(R.zero))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		n *Expr[Nat],
		singular, closed, open, covers Fact,
	) {
		zero := a.TermAs[Nat]("0")
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		monoid := module.AddMonoidOn.Read(chains)
		onSmall := a.Have(
			"a small simplex has depth 0, so D of it is an empty sum",
			Statement{
				Binders: "∀σ:((num → real) → D).",
				Hypotheses: []string{
					"σ ∈ singular_small_set(K, 𝒰).simplices(n)",
				},
				Conclusion: "small_chain_homotopy(R, 𝒰, n, σ) = fun_zero(R.zero)",
			},
			Derive(func(b *Argument) {
				σ := b.FixAs[simplexMap]("σ")
				small := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(singular_set.SmallSetDef)),
					"σ is a simplex of K",
					"inside a member of 𝒰")
				isSingular := b.Have(
					"σ is singular",
					"σ ∈ singular_simplices(T, n)",
					BySets(small[0], singular.At(n)))
				depth := b.Have(
					"σ has depth 0",
					"subdivision_depth(𝒰, σ, n) = 0",
					By(isSingular, open, covers, small[1], SubdivisionDepthZero.At(T, 𝒰, n, σ)))
				b.Show(
					"the sum below 0 is empty",
					Simp(Fwd(SmallChainHomotopyDef)),
					depth.Rw(),
					By(finite_sum.ModuleSumBelowClauses.Read(monoid)))
			}))
		onVertices := a.Have(
			"on a vertex of K every term of D is the homotopy of a singular 0-chain, zero",
			"∀σ:((num → real) → D). σ ∈ K.simplices(0) ⇒ small_chain_homotopy(R, 𝒰, 0, σ) = fun_zero(R.zero)",
			Derive(func(b *Argument) {
				b.FixAs[simplexMap]("σ")
				vertex := b.Assume()
				generator := b.Have(
					"its generator is a 0-chain of K",
					"delta_at(σ) ∈ finite_supp(R.zero, R.carrier, K.simplices(0))",
					By(vertex, free_module.DeltaAtIn.Read(R)))
				terms := b.Have(
					"each term is the homotopy of a singular 0-chain",
					"∀r:num. «lift»(«homotopy»(0), «iterate»(0, r, delta_at(σ))) = fun_zero(R.zero)",
					Derive(func(e *Argument) {
						r := e.FixAs[Nat]("r")
						inK := e.Have(
							"the r-th iterate of the generator is a 0-chain of K",
							"«iterate»(0, r, delta_at(σ)) ∈ finite_supp(R.zero, R.carrier, K.simplices(0))",
							By(generator, closed, iterateSupport.Read(R).At(K, zero, r, e.TermAs[chain]("delta_at(σ)"))))
						singularChain := e.Have(
							"and so a singular 0-chain",
							"«iterate»(0, r, delta_at(σ)) ∈ finite_supp(R.zero, R.carrier, singular_simplices(T, 0))",
							By(inK, singular.At(zero), function_module.FiniteSuppMono))
						e.Show(
							"on which the homotopy vanishes",
							By(singularChain, vertexHomotopy.Read(R)))
					}))
				b.Show(
					"a finite sum of zeros",
					Simp(Fwd(SmallChainHomotopyDef)),
					By(terms, num_segment.FiniteBelowStrict, finite_sum.ModuleSumIdentity.Read(monoid)))
			}))
		a.Show(
			"extended linearly from the simplices",
			By(onSmall, onVertices, free_module.FreeLiftVanishes.Read(R)))
	}),
})}

// partialSmall — past the depth p of a simplex τ of K, the terms of D added
// to its sum are small: the sum of the homotopies of the iterates of τ below
// m, less the sum below p, is a small chain whenever τ is small at p ≤ m.
var partialSmall = partialSmallThm{family.Add(registry.ProofEntry{
	Name: "partialSmall",
	Key:  "prop_522522a2efa78213",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀T 𝒰:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀k:num. " +
			"∀τ:((num → real) → D). " +
			"∀p m:num.",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"τ ∈ K.simplices(k)",
			"subdivision_small(𝒰, τ, k, p)",
			"p ≤ m",
		},
		Conclusion: "fun_add(R.add, " +
			"    «homotopy sum»(k, m, delta_at(τ)), " +
			"    fun_neg(R.neg, «homotopy sum»(k, p, delta_at(τ)))) ∈ " +
			"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(k + 1))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		k *Expr[Nat],
		τ *Arrow[Fun[Nat, Real], D],
		p *Expr[Nat],
		singular, closed, simplex, small Fact,
	) {
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		smallChains := a.Have(
			"so do the small chains",
			"module_on(R, free_module_record(R, singular_small_set(K, 𝒰).simplices(k + 1)))",
			By(free_module.FreeModuleOn.Read(R)))
		smallMonoid := module.AddMonoidOn.Read(smallChains)
		monoid := module.AddMonoidOn.Read(chains)
		homotopyHom := a.Have(
			"the homotopy is a homomorphism of all chains",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    «lift»(«homotopy»(k)))",
			By(allSubdivisionHoms.Read(R).At(k)))
		terms := a.Have(
			"every term is a chain",
			"∀r:num. «lift»(«homotopy»(k), «iterate»(k, r, delta_at(τ))) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				iterate := b.Have(
					"the r-th iterate is a homomorphism of all chains",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «iterate»(k, r))",
					By(iterateHom.Read(R).At(k, r)))
				b.Show(
					"so are the iterate and the homotopy, and the generator is a chain",
					By(
						free_module.DeltaAtIn.Read(R),
						set_basic.InUniv,
						module_homomorphism.HomIn.Read(homotopyHom),
						module_homomorphism.HomIn.Read(iterate)))
			}))
		sums := a.Have(
			"every partial sum is a chain",
			"∀q:num. «homotopy sum»(k, q, delta_at(τ)) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			By(terms, num_segment.FiniteBelowStrict, module.ModuleSumIn.Read(chains)))
		a.Induct("m")
		a.Base(
			"p is 0 and the difference is zero",
			func(b *Argument) {
				bound := b.Assume()
				zero := b.Have(
					"p is 0",
					"p = 0",
					ByArith(bound))
				cancel := b.Have(
					"the sum below 0 less itself is zero",
					"fun_add(R.add, "+
						"    «homotopy sum»(k, 0, delta_at(τ)), "+
						"    fun_neg(R.neg, «homotopy sum»(k, 0, delta_at(τ)))) = "+
						"fun_zero(R.zero)",
					ByChase(Depth(0), chains, sums.At(b.TermAs[Nat]("0"))))
				b.Show(
					"zero is a small chain",
					zero.Rw(),
					cancel.Rw(),
					By(comm_monoid.IdentityIn.Read(smallMonoid)))
			})
		a.Step(
			"one more term, small past the depth",
			func(b *Argument, ih Fact) {
				m := b.TermAs[Nat]("m")
				bound := b.Assume()
				split := b.Have(
					"the sum below m + 1 adds the term at m",
					"«homotopy sum»(k, suc(m), delta_at(τ)) = "+
						"fun_add(R.add, "+
						"    «homotopy sum»(k, m, delta_at(τ)), "+
						"    «lift»(«homotopy»(k), «iterate»(k, m, delta_at(τ))))",
					By(terms, finite_sum.ModuleSumBelowClauses.Read(monoid)))
				b.Cases(b.TermAs[Bool]("p ≤ m"))
				b.When(
					"p ≤ m: the earlier difference is small, and so is the new term",
					func(e *Argument, before Fact) {
						iterateIsSmall := e.Have(
							"the m-th iterate of τ is small, τ being small at p ≤ m",
							"«iterate»(k, m, delta_at(τ)) ∈ "+
								"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(k))",
							By(
								singular,
								closed,
								simplex,
								before,
								small,
								SubdivisionSmallAbove.At(𝒰, τ, k, p, m),
								iterateSmall.Read(R).At(T, 𝒰, K, k, τ, m)))
						term := e.Have(
							"so its homotopy is small",
							"«lift»(«homotopy»(k), «iterate»(k, m, delta_at(τ))) ∈ "+
								"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(k + 1))",
							By(
								iterateIsSmall,
								closed,
								homotopySmall.Read(R).At(𝒰, K, k, e.TermAs[chain]("«iterate»(k, m, delta_at(τ))"))))
						regroup := e.Have(
							"the new term regroups past the subtraction",
							"fun_add(R.add, "+
								"    fun_add(R.add, "+
								"        «homotopy sum»(k, m, delta_at(τ)), "+
								"        «lift»(«homotopy»(k), «iterate»(k, m, delta_at(τ)))), "+
								"    fun_neg(R.neg, «homotopy sum»(k, p, delta_at(τ)))) = "+
								"fun_add(R.add, "+
								"    fun_add(R.add, "+
								"        «homotopy sum»(k, m, delta_at(τ)), "+
								"        fun_neg(R.neg, «homotopy sum»(k, p, delta_at(τ)))), "+
								"    «lift»(«homotopy»(k), «iterate»(k, m, delta_at(τ))))",
							ByChase(Depth(0), chains, sums.At(m), sums.At(p), terms.At(m)))
						e.Show(
							"the difference up to m is small, and the new term joins it",
							split.Rw(),
							regroup.Rw(),
							By(before, ih, term, comm_monoid.OpIn.Read(smallMonoid)))
					})
				b.Otherwise(
					"p is m + 1, and the difference is zero",
					func(e *Argument, after Fact) {
						successor := e.Have(
							"p is m + 1",
							"p = suc(m)",
							ByArith(bound, after))
						cancel := e.Have(
							"the sum below m + 1 less itself is zero",
							"fun_add(R.add, "+
								"    «homotopy sum»(k, suc(m), delta_at(τ)), "+
								"    fun_neg(R.neg, «homotopy sum»(k, suc(m), delta_at(τ)))) = "+
								"fun_zero(R.zero)",
							ByChase(Depth(0), chains, sums.At(e.TermAs[Nat]("suc(m)"))))
						e.Show(
							"zero is a small chain",
							successor.Rw(),
							cancel.Rw(),
							By(comm_monoid.IdentityIn.Read(smallMonoid)))
					})
			})
	}),
})}

// retractionClauses — the retraction is the identity in degree 0 and
// z − ∂D(z) − D(∂z) in degree n + 1, the recursion of its definition read at
// n + 1.
var retractionClauses = retractionClausesThm{family.Add(registry.ProofEntry{
	Name: "retractionClauses",
	Key:  "prop_28f062f6e307e28c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀𝒰:set(set(D)). " +
			"∀d:(num → num → ((num → real) → D) → (num → real) → D). " +
			"∀n:num. " +
			"∀z:(((num → real) → D) → A).",
		Conclusion: "small_chain_retraction(R, 𝒰, d, 0, z) = z ∧ " +
			"small_chain_retraction(R, 𝒰, d, n + 1, z) = " +
			"fun_add(R.add, " +
			"    z, " +
			"    fun_neg(R.neg, " +
			"        fun_add(R.add, " +
			"            simplicial_boundary(R.add, " +
			"                R.zero, " +
			"                R.one, " +
			"                R.neg, " +
			"                R.mul, " +
			"                d, " +
			"                n + 2, " +
			"                «small homotopy»(n + 1, z)), " +
			"            «small homotopy»(n, " +
			"                simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, n + 1, z)))))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		𝒰 *Expr[Set[Set[D]]],
		d *Expr[Fun3[Nat, Nat, simplexMap, simplexMap]],
		n *Expr[Nat],
		z *Arrow[simplexMap, A],
	) {
		a.Show(
			"n + 1 is the successor of n, where the definition recurses",
			Simp(Rev(nat_arith.Add1), Fwd(SmallChainRetractionDef)),
			Basic())
	}),
})}

// differenceSmall — on a chain of the simplices of K of depth at most m, the
// sum of the homotopies of the first m iterates less D is small: both are
// linear, and at the generator of such a simplex τ the difference is the
// sum of the terms from the depth of τ to m, each small.
var differenceSmall = differenceSmallThm{family.Add(registry.ProofEntry{
	Name: "differenceSmall",
	Key:  "prop_25d326d5cc7ccf84",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀T 𝒰:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀k m:num. " +
			"∀z:(((num → real) → D) → A).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
			"z ∈ " +
				"finite_supp(R.zero, " +
				"    R.carrier, " +
				"    {τ:((num → real) → D) | τ ∈ K.simplices(k) ∧ subdivision_depth(𝒰, τ, k) ≤ m})",
		},
		Conclusion: "fun_add(R.add, «homotopy sum»(k, m, z), fun_neg(R.neg, «small homotopy»(k, z))) ∈ " +
			"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(k + 1))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		k, m *Expr[Nat],
		z *Arrow[simplexMap, A],
		singular, closed, open, covers, zIn Fact,
	) {
		type chainMap = Fun[chain, chain]
		ring := a.TermAs[module_record.RingOps[A]]("R")
		all := a.TermAs[module_record.ModuleOps[A, chain]]("free_module_record(R, 𝕌)")
		maps := a.TermAs[Set[simplexMap]]("𝕌")
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		homotopyHom := a.Have(
			"the homotopy is a homomorphism of all chains",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    «lift»(«homotopy»(k)))",
			By(allSubdivisionHoms.Read(R).At(k)))
		pieces := a.Conjuncts(
			allSmallHomotopyHom.Read(R).At(𝒰, k),
			"D of every map is a chain",
			"D is a homomorphism of all chains")
		terms := a.Have(
			"each term of the sum is linear",
			"∀r:num. "+
				"    module_homomorphism(R, "+
				"        free_module_record(R, 𝕌), "+
				"        free_module_record(R, 𝕌), "+
				"        λu:(((num → real) → D) → A). «lift»(«homotopy»(k), «iterate»(k, r, u)))",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				iterate := b.TermAs[chainMap]("«iterate»(k, r)")
				iterateHomomorphism := b.Have(
					"the r-th iterate is a homomorphism of all chains",
					"module_homomorphism(R, free_module_record(R, 𝕌), free_module_record(R, 𝕌), «iterate»(k, r))",
					By(iterateHom.Read(R).At(k, r)))
				b.Show(
					"the homotopy after the r-th iterate, a composite of homomorphisms",
					By(
						b.Simplified(
							GroupPremises(
								iterateHomomorphism,
								homotopyHom,
								module_homomorphism.HomCompose.At(
									ring, all, all, all, iterate, b.TermAs[chainMap]("«lift»(«homotopy»(k))"))),
							Fwd(functions.ComposeApply))))
			}))
		sumHom := a.Have(
			"so is the sum",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌), "+
				"    free_module_record(R, 𝕌), "+
				"    λu:(((num → real) → D) → A). «homotopy sum»(k, m, u))",
			By(
				chains,
				terms,
				num_segment.FiniteBelowStrict,
				module_homomorphism.HomFiniteSum.At(
					ring,
					all,
					all,
					a.TermAs[Set[Nat]]("{r:num | r < m}"),
					a.TermAs[Fun[Nat, chainMap]](
						"λr:num. λu:(((num → real) → D) → A). «lift»(«homotopy»(k), «iterate»(k, r, u))"))))
		differenceHom := a.Have(
			"and so is the difference",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌), "+
				"    free_module_record(R, 𝕌), "+
				"    λu:(((num → real) → D) → A). "+
				"        fun_add(R.add, «homotopy sum»(k, m, u), fun_neg(R.neg, «small homotopy»(k, u))))",
			By(
				sumHom,
				pieces[1],
				module_homomorphism.HomDiff.At(
					ring,
					all,
					all,
					a.TermAs[chainMap]("λu:(((num → real) → D) → A). «homotopy sum»(k, m, u)"),
					a.TermAs[chainMap]("«small homotopy»(k)"))))
		generators := a.Have(
			"at a simplex τ of depth at most m the difference is the terms from the depth of τ to m, all small",
			Statement{
				Binders: "∀τ:((num → real) → D).",
				Hypotheses: []string{
					"τ ∈ {τ:((num → real) → D) | τ ∈ K.simplices(k) ∧ subdivision_depth(𝒰, τ, k) ≤ m}",
				},
				Conclusion: "fun_add(R.add, " +
					"    «homotopy sum»(k, m, delta_at(τ)), " +
					"    fun_neg(R.neg, «small homotopy»(k, delta_at(τ)))) ∈ " +
					"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(k + 1))",
			},
			Derive(func(b *Argument) {
				τ := b.FixAs[simplexMap]("τ")
				given := b.Conjuncts(
					b.Assume(),
					"τ is a simplex of K",
					"of depth at most m")
				depth := b.TermAs[Nat]("subdivision_depth(𝒰, τ, k)")
				isSingular := b.Have(
					"τ is singular",
					"τ ∈ singular_simplices(T, k)",
					BySets(given[0], singular.At(k)))
				smallAtDepth := b.Have(
					"τ is small at its depth",
					"subdivision_small(𝒰, τ, k, subdivision_depth(𝒰, τ, k))",
					By(isSingular, open, covers, nat_order.LessEqRefl, SubdivisionSmallIffDepth.At(T, 𝒰, k, depth, τ)))
				atGenerator := b.Have(
					"D at the generator of τ is the sum up to the depth of τ",
					"«small homotopy»(k, delta_at(τ)) = small_chain_homotopy(R, 𝒰, k, τ)",
					By(
						pieces[0],
						set_basic.InUniv.At(τ),
						free_module.FreeLiftDelta.Read(chains).At(
							maps,
							b.TermAs[Fun2[simplexMap, simplexMap, A]](
								"λσ:((num → real) → D). small_chain_homotopy(R, 𝒰, k, σ)"),
							τ)))
				b.Show(
					"the terms from the depth of τ to m are small",
					atGenerator.Rw(),
					Simp(Fwd(SmallChainHomotopyDef)),
					By(
						singular,
						closed,
						given[0],
						smallAtDepth,
						given[1],
						partialSmall.Read(R).At(T, 𝒰, K, k, τ, depth, m)))
			}))
		a.Show(
			"the difference is linear, and small on the generators",
			By(
				zIn,
				differenceHom,
				generators,
				free_module.FreeHomWithin.Read(R).At(
					a.TermAs[Set[simplexMap]](
						"{τ:((num → real) → D) | τ ∈ K.simplices(k) ∧ subdivision_depth(𝒰, τ, k) ≤ m}"),
					a.TermAs[Set[simplexMap]]("singular_small_set(K, 𝒰).simplices(k + 1)"),
					a.TermAs[chainMap](
						"λu:(((num → real) → D) → A). "+
							"    fun_add(R.add, «homotopy sum»(k, m, u), fun_neg(R.neg, «small homotopy»(k, u)))"),
					z)))
	}),
})}

// retractionSmall — the retraction takes the (k + 1)-chains of K to small
// chains. At a simplex σ of depth m, D(σ) is Dᵐ(σ), the sum of H Sʳ over
// r < m, and ∂Dᵐ(σ) + Dᵐ(∂σ) = σ − Sᵐ(σ) by the telescope; so
// ρ(σ) = σ − ∂D(σ) − D(∂σ) is Sᵐ(σ), small, plus Dᵐ(∂σ) − D(∂σ), small since
// the faces of σ have depth at most m; and ρ is linear.
var retractionSmall = retractionSmallThm{family.Add(registry.ProofEntry{
	Name: "retractionSmall",
	Key:  "prop_f82cda74d3395f1",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀T 𝒰:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀k:num. " +
			"∀z:(((num → real) → D) → A).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
			"z ∈ finite_supp(R.zero, R.carrier, K.simplices(k + 1))",
		},
		Conclusion: "small_chain_retraction(R, 𝒰, singular_set(T).d, k + 1, z) ∈ " +
			"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(k + 1))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		k *Expr[Nat],
		z *Arrow[simplexMap, A],
		singular, closed, open, covers, zIn Fact,
	) {
		ring := a.TermAs[module_record.RingOps[A]]("R")
		above := a.TermAs[Nat]("k + 1")
		faceMaps := a.TermAs[Fun3[Nat, Nat, simplexMap, simplexMap]]("singular_set(T).d")
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		smallChains := a.Have(
			"so do the small (k + 1)-chains",
			"module_on(R, free_module_record(R, singular_small_set(K, 𝒰).simplices(k + 1)))",
			By(free_module.FreeModuleOn.Read(R)))
		boundaryUp := a.Have(
			"the boundary out of degree k + 2 is a homomorphism of all chains",
			"module_homomorphism(R, free_module_record(R, 𝕌), free_module_record(R, 𝕌), «boundary»(k + 2))",
			By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, a.TermAs[Nat]("k + 2"))))
		boundaryHere := a.Have(
			"and so is the boundary out of degree k + 1",
			"module_homomorphism(R, free_module_record(R, 𝕌), free_module_record(R, 𝕌), «boundary»(k + 1))",
			By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, above)))
		smallHomotopyUp := a.Conjuncts(
			allSmallHomotopyHom.Read(R).At(𝒰, above),
			"D in degree k + 1 of every map is a chain",
			"and D in degree k + 1 is a homomorphism of all chains")
		smallHomotopyDown := a.Have(
			"so is D in degree k",
			"module_homomorphism(R, free_module_record(R, 𝕌), free_module_record(R, 𝕌), «small homotopy»(k))",
			By(allSmallHomotopyHom.Read(R).At(𝒰, k)))
		subdivisionHomotopyDown := a.Have(
			"and the homotopy H in degree k",
			"module_homomorphism(R, free_module_record(R, 𝕌), free_module_record(R, 𝕌), «lift»(«homotopy»(k)))",
			By(allSubdivisionHoms.Read(R).At(k)))
		generators := a.Have(
			"at a simplex σ of K the retraction is Sᵐ(σ) plus the difference Dᵐ(∂σ) − D(∂σ), both small",
			Statement{
				Binders: "∀σ:((num → real) → D).",
				Hypotheses: []string{
					"σ ∈ K.simplices(k + 1)",
				},
				Conclusion: "small_chain_retraction(R, 𝒰, singular_set(T).d, k + 1, delta_at(σ)) ∈ " +
					"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(k + 1))",
			},
			Derive(func(b *Argument) {
				σ := b.FixAs[simplexMap]("σ")
				simplex := b.Assume()
				m := b.TermAs[Nat]("subdivision_depth(𝒰, σ, k + 1)")
				generator := b.Have(
					"its generator is a (k + 1)-chain of K",
					"delta_at(σ) ∈ finite_supp(R.zero, R.carrier, K.simplices(k + 1))",
					By(simplex, free_module.DeltaAtIn.Read(R)))
				isSingular := b.Have(
					"σ is singular",
					"σ ∈ singular_simplices(T, k + 1)",
					BySets(simplex, singular.At(above)))
				atDepth := b.Have(
					"D at the generator of σ is the small-chain homotopy of σ",
					"«small homotopy»(k + 1, delta_at(σ)) = small_chain_homotopy(R, 𝒰, k + 1, σ)",
					By(
						smallHomotopyUp[0],
						set_basic.InUniv.At(σ),
						free_module.FreeLiftDelta.Read(chains).At(
							b.TermAs[Set[simplexMap]]("𝕌"),
							b.TermAs[Fun2[simplexMap, simplexMap, A]](
								"λσ:((num → real) → D). small_chain_homotopy(R, 𝒰, k + 1, σ)"),
							σ)))
				firstTerms := b.Have(
					"which is Dᵐ(σ), the sum of H Sʳ over r below the depth m of σ",
					"small_chain_homotopy(R, 𝒰, k + 1, σ) = "+
						"«homotopy sum»(k + 1, subdivision_depth(𝒰, σ, k + 1), delta_at(σ))",
					By(SmallChainHomotopyDef.At(ring, 𝒰, above, σ)))
				telescoped := b.Have(
					"the sum telescopes at σ: ∂Dᵐ(σ) + Dᵐ(∂σ) = σ − Sᵐ(σ)",
					"fun_add(«boundary»(k + 2, «homotopy sum»(k + 1, subdivision_depth(𝒰, σ, k + 1), delta_at(σ))), "+
						"    «homotopy sum»(k, subdivision_depth(𝒰, σ, k + 1), «boundary»(k + 1, delta_at(σ)))) = "+
						"fun_add(delta_at(σ), fun_neg(«iterate»(k + 1, subdivision_depth(𝒰, σ, k + 1), delta_at(σ))))",
					By(generator, singular, closed, telescope.Read(R).At(T, K, k, m, b.TermAs[chain]("delta_at(σ)"))))
				faces := b.Have(
					"the faces of σ lie in K, no deeper than σ",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i ≤ k + 1",
						},
						Conclusion: "singular_set(T).d(k + 1, i, σ) ∈ " +
							"{τ:((num → real) → D) | " +
							"    τ ∈ K.simplices(k) ∧ subdivision_depth(𝒰, τ, k) ≤ subdivision_depth(𝒰, σ, k + 1)}",
					},
					Derive(func(e *Argument) {
						i := e.FixAs[Nat]("i")
						bound := e.Assume()
						e.Show(
							"each face is a simplex of K, and a face is no deeper than its simplex",
							By(
								singular,
								closed,
								simplex,
								bound,
								isSingular,
								open,
								covers,
								faceInK.At(T, K, k, σ, i),
								SubdivisionDepthFace.At(T, 𝒰, k, i, σ)))
					}))
				shallow := b.TermAs[Set[simplexMap]](
					"{τ:((num → real) → D) | " +
						"    τ ∈ K.simplices(k) ∧ subdivision_depth(𝒰, τ, k) ≤ subdivision_depth(𝒰, σ, k + 1)}")
				faceChain := b.Have(
					"so the boundary of σ is a chain of them",
					"«boundary»(k + 1, delta_at(σ)) ∈ "+
						"finite_supp(R.zero, "+
						"    R.carrier, "+
						"    {τ:((num → real) → D) | "+
						"        τ ∈ K.simplices(k) ∧ subdivision_depth(𝒰, τ, k) ≤ subdivision_depth(𝒰, σ, k + 1)})",
					By(
						isSingular,
						faces,
						singular_set.SingularSimplicialSet,
						simplicial_chain.BoundaryDelta.Read(R).At(
							b.TermAs[simplicial_set.SimplicialOps[simplexMap]]("singular_set(T)"),
							k,
							σ),
						simplicial_chain.FaceSumWithin.Read(R).At(faceMaps, shallow, above, σ)))
				difference := b.Have(
					"so the difference Dᵐ(∂σ) − D(∂σ) is small",
					"fun_add(R.add, "+
						"    «homotopy sum»(k, subdivision_depth(𝒰, σ, k + 1), «boundary»(k + 1, delta_at(σ))), "+
						"    fun_neg(R.neg, «small homotopy»(k, «boundary»(k + 1, delta_at(σ))))) ∈ "+
						"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(k + 1))",
					By(
						faceChain,
						singular,
						closed,
						open,
						covers,
						differenceSmall.Read(R).At(T, 𝒰, K, k, m, b.TermAs[chain]("«boundary»(k + 1, delta_at(σ))"))))
				smallAtDepth := b.Have(
					"σ is small at its depth",
					"subdivision_small(𝒰, σ, k + 1, subdivision_depth(𝒰, σ, k + 1))",
					By(isSingular, open, covers, nat_order.LessEqRefl, SubdivisionSmallIffDepth.At(T, 𝒰, above, m, σ)))
				subdivided := b.Have(
					"so Sᵐ(σ) is small",
					"«iterate»(k + 1, subdivision_depth(𝒰, σ, k + 1), delta_at(σ)) ∈ "+
						"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(k + 1))",
					By(singular, closed, simplex, smallAtDepth, iterateSmall.Read(R).At(T, 𝒰, K, above, σ, m)))
				boundaryAll := b.Have(
					"the boundary of σ is a chain",
					"«boundary»(k + 1, delta_at(σ)) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
					By(free_module.DeltaAtIn.Read(R), set_basic.InUniv, module_homomorphism.HomIn.Read(boundaryHere)))
				terms := b.Have(
					"every term of Dᵐ(∂σ) is a chain",
					"∀r:num. "+
						"    «lift»(«homotopy»(k), «iterate»(k, r, «boundary»(k + 1, delta_at(σ)))) ∈ "+
						"    finite_supp(R.zero, R.carrier, 𝕌)",
					Derive(func(e *Argument) {
						r := e.FixAs[Nat]("r")
						iterate := e.Have(
							"the r-th iterate in degree k is a homomorphism of all chains",
							"module_homomorphism(R, free_module_record(R, 𝕌), free_module_record(R, 𝕌), «iterate»(k, r))",
							By(iterateHom.Read(R).At(k, r)))
						e.Show(
							"so are the iterate and the homotopy",
							By(
								boundaryAll,
								module_homomorphism.HomIn.Read(subdivisionHomotopyDown),
								module_homomorphism.HomIn.Read(iterate)))
					}))
				iterateUp := b.Have(
					"the m-th iterate in degree k + 1 is a homomorphism of all chains",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌), "+
						"    free_module_record(R, 𝕌), "+
						"    «iterate»(k + 1, subdivision_depth(𝒰, σ, k + 1)))",
					By(iterateHom.Read(R).At(above, m)))
				members := b.Have(
					"σ, Sᵐ(σ), ∂Dᵐ(σ), Dᵐ(∂σ) and D(∂σ) are chains",
					"delta_at(σ) ∈ finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"«iterate»(k + 1, subdivision_depth(𝒰, σ, k + 1), delta_at(σ)) ∈ "+
						"finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"«boundary»(k + 2, «homotopy sum»(k + 1, subdivision_depth(𝒰, σ, k + 1), delta_at(σ))) ∈ "+
						"finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"«homotopy sum»(k, subdivision_depth(𝒰, σ, k + 1), «boundary»(k + 1, delta_at(σ))) ∈ "+
						"finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
						"«small homotopy»(k, «boundary»(k + 1, delta_at(σ))) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
					By(
						free_module.DeltaAtIn.Read(R),
						set_basic.InUniv,
						atDepth,
						firstTerms,
						boundaryAll,
						terms,
						num_segment.FiniteBelowStrict,
						module.ModuleSumIn.Read(chains),
						module_homomorphism.HomIn.Read(smallHomotopyUp[1]),
						module_homomorphism.HomIn.Read(smallHomotopyDown),
						module_homomorphism.HomIn.Read(boundaryUp),
						module_homomorphism.HomIn.Read(iterateUp)))
				regrouped := b.Have(
					"so ρ(σ) is Sᵐ(σ) plus the difference at ∂σ",
					"small_chain_retraction(R, 𝒰, singular_set(T).d, k + 1, delta_at(σ)) = "+
						"fun_add(R.add, "+
						"    «iterate»(k + 1, subdivision_depth(𝒰, σ, k + 1), delta_at(σ)), "+
						"    fun_add(R.add, "+
						"        «homotopy sum»(k, subdivision_depth(𝒰, σ, k + 1), «boundary»(k + 1, delta_at(σ))), "+
						"        fun_neg(R.neg, «small homotopy»(k, «boundary»(k + 1, delta_at(σ))))))",
					CalcEq(
						Leg(
							b.TermAs[chain]("fun_add(R.add, "+
								"    delta_at(σ), "+
								"    fun_neg(R.neg, "+
								"        fun_add(R.add, "+
								"            «boundary»(k + 2, «small homotopy»(k + 1, delta_at(σ))), "+
								"            «small homotopy»(k, «boundary»(k + 1, delta_at(σ))))))"),
							"ρ(σ) is σ less ∂D(σ) + D(∂σ)",
							Simp(Fwd(retractionClauses))),
						Leg(
							b.TermAs[chain]("fun_add(R.add, "+
								"    delta_at(σ), "+
								"    fun_neg(R.neg, "+
								"        fun_add(R.add, "+
								"            «boundary»(k + 2, "+
								"                «homotopy sum»(k + 1, subdivision_depth(𝒰, σ, k + 1), delta_at(σ))), "+
								"            «small homotopy»(k, «boundary»(k + 1, delta_at(σ))))))"),
							"D(σ) is Dᵐ(σ)",
							atDepth.Rw(),
							firstTerms.Rw()),
						FinalLeg(
							"∂Dᵐ(σ) + Dᵐ(∂σ) = σ − Sᵐ(σ)",
							ByChase(Depth(0), chains, members, telescoped))))
				b.Show(
					"a sum of two small chains",
					regrouped.Rw(),
					By(subdivided, difference, comm_monoid.OpIn.Read(module.AddMonoidOn.Read(smallChains))))
			}))
		a.Show(
			"the retraction is linear, and small on the generators",
			By(
				zIn,
				generators,
				retractionLinear.Read(R).At(𝒰, faceMaps, above),
				free_module.FreeHomWithin.Read(R).At(
					a.TermAs[Set[simplexMap]]("K.simplices(k + 1)"),
					a.TermAs[Set[simplexMap]]("singular_small_set(K, 𝒰).simplices(k + 1)"),
					a.TermAs[Fun2[chain, simplexMap, A]]("small_chain_retraction(R, 𝒰, singular_set(T).d, k + 1)"),
					z)))
	}),
})}

// vertexSmall — a vertex of K is small for a cover of the space: Δ⁰ is a
// point, so a singular 0-simplex is constant at a point of the space, and
// that point lies in a member of the cover.
var vertexSmall = vertexSmallThm{family.Add(registry.ProofEntry{
	Name: "vertexSmall",
	Key:  "prop_7995c0592ed58b1a",
	Build: family.Theorem(Statement{
		Binders: "∀T 𝒰:set(set(D)). ∀K:simplicial_ops((num → real) → D). ∀σ:((num → real) → D).",
		Hypotheses: []string{
			"∀k:num. K.simplices(k) ⊆ singular_simplices(T, k)",
			"⋃T ⊆ ⋃𝒰",
			"σ ∈ K.simplices(0)",
		},
		Conclusion: "σ ∈ singular_small_set(K, 𝒰).simplices(0)",
	}, func(
		a *Argument,
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		σ *Arrow[Fun[Nat, Real], D],
		singular, covers, vertex Fact,
	) {
		isSingular := a.Have(
			"σ is a singular 0-simplex",
			"σ ∈ singular_simplices(T, 0)",
			BySets(vertex, singular.At(a.TermAs[Nat]("0"))))
		_, constant := a.ObtainAs[D](
			"Δ⁰ being a point, σ is constant at a point x of the space",
			"∃x:D. x ∈ ⋃T ∧ σ = normalize_on(euclidean_simplex(0), junk, λt:(num → real). x)",
			By(isSingular, singular_set.SingularVertex))
		_, member := a.ObtainAs[Set[D]](
			"x lies in a member u of the cover",
			"∃u:set(D). u ∈ 𝒰 ∧ x ∈ u",
			BySets(constant, covers))
		a.Show(
			"so the image of σ, the point x, lies in u",
			By(
				vertex,
				member,
				constant,
				singular_set.SmallSetDef,
				functions.NormalizeOnIn,
				set_image.ImageSubsetIff))
	}),
})}

// boundaryTwice — the boundary of the boundary of a chain of K vanishes, K a
// family of singular simplices with the faces of the singular set: the chain
// is a chain on the singular simplicial set, where ∂∂ = 0.
var boundaryTwice = boundaryTwiceThm{family.Add(registry.ProofEntry{
	Name: "boundaryTwice",
	Key:  "prop_f201e3ac070c0614",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀T:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀n:num. " +
			"∀u:(((num → real) → D) → A).",
		Hypotheses: []string{
			"K.d = singular_set(T).d",
			"∀k:num. K.simplices(k) ⊆ singular_simplices(T, k)",
			"u ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 2))",
		},
		Conclusion: "«boundary of K»(n + 1, «boundary of K»(n + 2, u)) = fun_zero(R.zero)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		n *Expr[Nat],
		u *Arrow[simplexMap, A],
		faces, singular, uIn Fact,
	) {
		singularChain := a.Have(
			"u is a chain on the singular simplicial set, its simplices being singular",
			"u ∈ simplicial_chains(R.zero, singular_set(T), R.carrier, n + 2)",
			Simp(Fwd(simplicial_chain.SimplicialChainsDef), Fwd(singular_set.SingularSetDef)),
			By(uIn, singular.At(a.TermAs[Nat]("n + 2")), function_module.FiniteSuppMono))
		a.Show(
			"the boundary of a boundary vanishes on the singular simplicial set",
			By(
				faces,
				singularChain,
				singular_set.SingularSimplicialSet,
				simplicial_chain.BoundaryTwice.Read(R).At(
					a.TermAs[simplicial_set.SimplicialOps[simplexMap]]("singular_set(T)"), n, u)))
	}),
})}

// SmallChainsComplex — the chains on the simplices of K small for a family 𝒰
// form a chain complex, for K a family of singular simplices closed under
// reading through affine simplices whose faces are those of the singular
// set: each term is a free module, the boundary carries small chains to
// small chains, and the boundary of a boundary vanishes on them as it does
// on every singular chain.
var SmallChainsComplex = smallChainsComplexThm{family.Add(registry.ProofEntry{
	Name: "SmallChainsComplex",
	Key:  "prop_36005c5b1e1b4d3",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T 𝒰:set(set(D)). ∀K:simplicial_ops((num → real) → D).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"K.d = singular_set(T).d",
		},
		Conclusion: "chain_complex(R, simplicial_chain_complex(R, singular_small_set(K, 𝒰)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		singular, closed, faces Fact,
	) {
		faceMaps := a.TermAs[Fun3[Nat, Nat, simplexMap, simplexMap]]("singular_set(T).d")
		modules := a.Have(
			"each term is the free module on the small simplices",
			"∀n:num. module_on(R, free_module_record(R, singular_small_set(K, 𝒰).simplices(n)))",
			By(free_module.FreeModuleOn.Read(R)))
		boundaries := a.Have(
			"the boundary is a homomorphism of the small chains",
			"∀n:num. "+
				"    module_homomorphism(R, "+
				"        free_module_record(R, singular_small_set(K, 𝒰).simplices(n + 1)), "+
				"        free_module_record(R, singular_small_set(K, 𝒰).simplices(n)), "+
				"        «boundary»(n + 1))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Show(
					"a homomorphism of all chains carrying small chains to small chains",
					By(
						singular,
						closed,
						free_module.FreeHomRestrict.Read(R),
						simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, b.TermAs[Nat]("n + 1")),
						boundarySupport.Read(R).At(T, 𝒰, K, n)))
			}))
		twice := a.Have(
			"the boundary of the boundary of a small chain is zero",
			Statement{
				Binders: "∀n:num. ∀u:(((num → real) → D) → A).",
				Hypotheses: []string{
					"u ∈ finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n + 2))",
				},
				Conclusion: "«boundary»(n + 1, «boundary»(n + 2, u)) = fun_zero(R.zero)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				u := b.FixAs[chain]("u")
				small := b.Assume()
				inK := b.Have(
					"u is a chain of K, a small simplex being a simplex of K",
					"u ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 2))",
					Simp(Fwd(function_module.FiniteSuppMember)),
					BySets(b.Simplified(small, Fwd(function_module.FiniteSuppMember), Fwd(singular_set.SmallSetDef))))
				b.Show(
					"so the boundary of its boundary vanishes",
					By(faces, singular, inK, boundaryTwice.Read(R).At(T, K, n, u)))
			}))
		smallFaces := a.Have(
			"the small simplices have the faces of K, those of the singular set",
			"singular_small_set(K, 𝒰).d = singular_set(T).d",
			By(faces, singular_set.SmallSetDef, simplicial_set.SimplicialFaceDef))
		free := a.Have(
			"the free complex on the small simplices, with their "+
				"boundary, has the three clauses of a chain complex",
			"chain_complex(R, "+
				"    free_complex(R, "+
				"        singular_small_set(K, 𝒰).simplices, "+
				"        simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, singular_small_set(K, 𝒰).d)))",
			smallFaces.Rw(),
			Simp(
				Fwd(chain_complex.ChainComplex),
				Fwd(resolution.FreeComplexModule),
				Fwd(resolution.FreeComplexFields)),
			By(modules, boundaries, twice))
		a.Show(
			"and it is the chains of the small simplices",
			Unfold(simplicial_chain.SimplicialChainComplexDef),
			By(free))
	}),
})}

// boundaryRetraction — the boundary of the retraction of an (n + 1)-chain u
// of K is ∂u less ∂D(∂u): ρ(u) is u less ∂D(u) + D(∂u), the boundary is
// linear, and ∂∂ vanishes on D(u), a singular chain.
var boundaryRetraction = boundaryRetractionThm{family.Add(registry.ProofEntry{
	Name: "boundaryRetraction",
	Key:  "prop_6262ac59fd290fd6",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀T 𝒰:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀n:num. " +
			"∀u:(((num → real) → D) → A).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"K.d = singular_set(T).d",
			"u ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 1))",
		},
		Conclusion: "«boundary of K»(n + 1, small_chain_retraction(R, 𝒰, K.d, n + 1, u)) = " +
			"fun_add(R.add, " +
			"    «boundary of K»(n + 1, u), " +
			"    fun_neg(R.neg, «boundary of K»(n + 1, «small homotopy»(n, «boundary of K»(n + 1, u)))))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		n *Expr[Nat],
		u *Arrow[simplexMap, A],
		singular, closed, faces, uIn Fact,
	) {
		above := a.TermAs[Nat]("n + 1")
		faceMaps := a.TermAs[Fun3[Nat, Nat, simplexMap, simplexMap]]("K.d")
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		boundaryHere := a.Have(
			"the boundary out of degree n + 1 is linear",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    «boundary of K»(n + 1))",
			By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, above)))
		boundaryUp := a.Have(
			"and out of degree n + 2",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    «boundary of K»(n + 2))",
			By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, a.TermAs[Nat]("n + 2"))))
		lower := a.Have(
			"D in degree n is a homomorphism of all chains",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    «small homotopy»(n))",
			By(allSmallHomotopyHom.Read(R).At(𝒰, n)))
		upper := a.Have(
			"and so is D in degree n + 1",
			"module_homomorphism(R, "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
				"    «small homotopy»(n + 1))",
			By(allSmallHomotopyHom.Read(R).At(𝒰, above)))
		raised := a.Have(
			"D(u) is an (n + 2)-chain of K",
			"«small homotopy»(n + 1, u) ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 2))",
			ByArith(uIn, closed, homotopyChains.Read(R).At(𝒰, K, above, u)))
		twice := a.Have(
			"so ∂∂ vanishes on D(u)",
			"«boundary of K»(n + 1, «boundary of K»(n + 2, «small homotopy»(n + 1, u))) = fun_zero(R.zero)",
			By(
				faces,
				singular,
				raised,
				boundaryTwice.Read(R).At(T, K, n, a.TermAs[chain]("«small homotopy»(n + 1, u)"))))
		uAll := a.Have(
			"u is a chain",
			"u ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			By(uIn, set_order.SubsetUniv.Inst[simplexMap](), function_module.FiniteSuppMono))
		terms := a.Conjuncts(
			a.Have(
				"and so are ∂D(u) and D(∂u)",
				"«boundary of K»(n + 2, «small homotopy»(n + 1, u)) ∈ finite_supp(R.zero, R.carrier, 𝕌) ∧ "+
					"«small homotopy»(n, «boundary of K»(n + 1, u)) ∈ finite_supp(R.zero, R.carrier, 𝕌)",
				By(
					uAll,
					module_homomorphism.HomIn.Read(upper),
					module_homomorphism.HomIn.Read(lower),
					module_homomorphism.HomIn.Read(boundaryHere),
					module_homomorphism.HomIn.Read(boundaryUp))),
			"∂D(u) is a chain",
			"D(∂u) is a chain")
		ring := a.TermAs[module_record.RingOps[A]]("R")
		all := a.TermAs[module_record.ModuleOps[A, chain]]("free_module_record(R, 𝕌⟨A:(num → real) → D⟩)")
		monoid := module.AddMonoidOn.Read(chains)
		x := a.MemberOf[on.Any](
			a.TermAs[chain]("«boundary of K»(n + 2, «small homotopy»(n + 1, u))"), terms[0])
		y := a.MemberOf[on.Any](a.TermAs[chain]("«small homotopy»(n, «boundary of K»(n + 1, u))"), terms[1])
		a.Show(
			"the boundary of u less ∂D(u) + D(∂u)",
			CalcEq(
				Leg(
					a.TermAs[chain]("«boundary of K»(n + 1, "+
						"    fun_add(R.add, "+
						"        u, "+
						"        fun_neg(R.neg, "+
						"            fun_add(R.add, "+
						"                «boundary of K»(n + 2, «small homotopy»(n + 1, u)), "+
						"                «small homotopy»(n, «boundary of K»(n + 1, u))))))"),
					"ρ(u) is u less ∂D(u) + D(∂u)",
					Simp(Fwd(retractionClauses))),
				Leg(
					a.TermAs[chain]("fun_add(R.add, "+
						"    «boundary of K»(n + 1, u), "+
						"    fun_neg(R.neg, "+
						"        «boundary of K»(n + 1, "+
						"            fun_add(R.add, "+
						"                «boundary of K»(n + 2, «small homotopy»(n + 1, u)), "+
						"                «small homotopy»(n, «boundary of K»(n + 1, u))))))"),
					"the boundary carries a difference to the difference of the boundaries",
					By(
						boundaryHere,
						uAll,
						comm_monoid.OpIn.Read(monoid).At(x, y),
						module_homomorphism.HomSub.At(
							ring,
							all,
							all,
							a.TermAs[Fun[chain, chain]]("«boundary of K»(n + 1)"),
							u,
							a.TermAs[chain](
								"fun_add(R.add, "+
									"    «boundary of K»(n + 2, «small homotopy»(n + 1, u)), "+
									"    «small homotopy»(n, «boundary of K»(n + 1, u)))")))),
				Leg(
					a.TermAs[chain]("fun_add(R.add, "+
						"    «boundary of K»(n + 1, u), "+
						"    fun_neg(R.neg, "+
						"        fun_add(R.add, "+
						"            «boundary of K»(n + 1, «boundary of K»(n + 2, «small homotopy»(n + 1, u))), "+
						"            «boundary of K»(n + 1, «small homotopy»(n, «boundary of K»(n + 1, u))))))"),
					"and a sum to the sum",
					By(module_homomorphism.HomAdd.Read(boundaryHere).At(x, y))),
				FinalLeg(
					"∂∂D(u) is zero, and zero adds nothing",
					By(
						twice,
						comm_monoid.LeftIdentityOn.Read(monoid).At(
							a.MemberOf[on.Any](
								a.TermAs[chain]("«boundary of K»(n + 1, «small homotopy»(n, «boundary of K»(n + 1, u)))"),
								module_homomorphism.HomIn.Read(boundaryHere).At(y)))))))
	}),
})}

// retractionBoundary — the retraction of the boundary of an (n + 1)-chain u of
// K is ∂u less ∂D(∂u). In degree 0 the retraction is the identity and D
// vanishes on the 0-chains of K, so ∂D(∂u) is zero; in degree m + 1 the
// retraction of ∂u is ∂u less ∂D(∂u) + D(∂∂u), and ∂∂u is zero.
var retractionBoundary = retractionBoundaryThm{family.Add(registry.ProofEntry{
	Name: "retractionBoundary",
	Key:  "prop_cb39b9a7d61bab00",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀T 𝒰:set(set(D)). " +
			"∀K:simplicial_ops((num → real) → D). " +
			"∀n:num. " +
			"∀u:(((num → real) → D) → A).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"K.d = singular_set(T).d",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
			"u ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 1))",
		},
		Conclusion: "small_chain_retraction(R, 𝒰, K.d, n, «boundary of K»(n + 1, u)) = " +
			"fun_add(R.add, " +
			"    «boundary of K»(n + 1, u), " +
			"    fun_neg(R.neg, «boundary of K»(n + 1, «small homotopy»(n, «boundary of K»(n + 1, u)))))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		n *Expr[Nat],
		u *Expr[chain],
		singular, closed, faces, open, covers, uIn Fact,
	) {
		ring := a.TermAs[module_record.RingOps[A]]("R")
		faceMaps := a.TermAs[Fun3[Nat, Nat, simplexMap, simplexMap]]("K.d")
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		monoid := module.AddMonoidOn.Read(chains)
		uAll := a.Have(
			"u is a chain",
			"u ∈ finite_supp(R.zero, R.carrier, 𝕌)",
			By(uIn, set_order.SubsetUniv.Inst[simplexMap](), function_module.FiniteSuppMono))
		a.Cases(a.TermAs[Bool]("n = 0"))
		a.When(
			"in degree 0 the retraction is the identity, and D vanishes on the 0-chains of K",
			func(b *Argument, zero Fact) {
				boundaryHere := b.Have(
					"the boundary out of degree n + 1 is linear",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «boundary of K»(n + 1))",
					By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, b.TermAs[Nat]("n + 1"))))
				boundary := b.TermAs[chain]("«boundary of K»(n + 1, u)")
				vertices := b.Have(
					"∂u is an n-chain of K",
					"«boundary of K»(n + 1, u) ∈ finite_supp(R.zero, R.carrier, K.simplices(n))",
					By(faces, uIn, singular, closed, boundarySupport.Read(R).At(T, 𝒰, K, n)))
				vanishing := b.Conjuncts(
					GroupPremises(singular, closed, open, covers, homotopyVanishes.Read(R).At(T, 𝒰, K, n)),
					"D vanishes on the small chains",
					"and on the 0-chains of K")
				b.Show(
					"ρ is the identity in degree 0, and ∂D(∂u) is the boundary of zero",
					By(
						zero,
						retractionClauses.At(ring, 𝒰, faceMaps, n, boundary),
						b.Have(
							"D vanishes on ∂u, n being 0",
							"«small homotopy»(n, «boundary of K»(n + 1, u)) = fun_zero(R.zero)",
							By(vertices, b.Simplified(vanishing[1], Rev(zero)))),
						module_homomorphism.HomZero.Read(boundaryHere),
						group.InvOneOn.Read(module.AddGroupOn.Read(chains)),
						comm_monoid.RightIdentityOn.Read(monoid).At(
							b.MemberOf[on.Any](boundary, module_homomorphism.HomIn.Read(boundaryHere).At(
								b.MemberOf[on.Any](u, uAll))))))
			})
		a.Otherwise(
			"in degree m + 1 the boundary of the boundary vanishes",
			func(b *Argument, positive Fact) {
				m, predecessor := b.ObtainAs[Nat](
					"n is the successor of some m",
					"∃m:num. n = m + 1",
					By(positive, nat_arith.NonzeroIsSucc))
				above := b.TermAs[Nat]("m + 1")
				top := b.TermAs[Nat]("m + 2")
				uTop := b.Have(
					"u is an (m + 2)-chain of K",
					"u ∈ finite_supp(R.zero, R.carrier, K.simplices(m + 2))",
					ByArith(predecessor, uIn))
				twice := b.Have(
					"so ∂∂u vanishes",
					"«boundary of K»(m + 1, «boundary of K»(m + 2, u)) = fun_zero(R.zero)",
					By(faces, singular, uTop, boundaryTwice.Read(R).At(T, K, m, u)))
				lower := b.Have(
					"D in degree m is a homomorphism of all chains",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «small homotopy»(m))",
					By(allSmallHomotopyHom.Read(R).At(𝒰, m)))
				upper := b.Have(
					"and so is D in degree m + 1",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «small homotopy»(m + 1))",
					By(allSmallHomotopyHom.Read(R).At(𝒰, above)))
				boundaryTop := b.Have(
					"the boundary out of degree m + 2 is linear",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «boundary of K»(m + 2))",
					By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, top)))
				boundary := b.MemberOf[on.Any](
					b.TermAs[chain]("«boundary of K»(m + 2, u)"),
					module_homomorphism.HomIn.Read(boundaryTop).At(b.MemberOf[on.Any](u, uAll)))
				correction := b.MemberOf[on.Any](
					b.TermAs[chain]("«boundary of K»(m + 2, «small homotopy»(m + 1, «boundary of K»(m + 2, u)))"),
					module_homomorphism.HomIn.Read(boundaryTop).At(
						b.MemberOf[on.Any](
							b.TermAs[chain]("«small homotopy»(m + 1, «boundary of K»(m + 2, u))"),
							module_homomorphism.HomIn.Read(upper).At(boundary))))
				successor := b.Have(
					"at m + 1 the retraction of ∂u is ∂u less ∂D(∂u)",
					"small_chain_retraction(R, 𝒰, K.d, m + 1, «boundary of K»(m + 2, u)) = "+
						"fun_add(R.add, "+
						"    «boundary of K»(m + 2, u), "+
						"    fun_neg(R.neg, «boundary of K»(m + 2, «small homotopy»(m + 1, «boundary of K»(m + 2, u)))))",
					CalcEq(
						Leg(
							b.TermAs[chain]("fun_add(R.add, "+
								"    «boundary of K»(m + 2, u), "+
								"    fun_neg(R.neg, "+
								"        fun_add(R.add, "+
								"            «boundary of K»(m + 2, «small homotopy»(m + 1, «boundary of K»(m + 2, u))), "+
								"            «small homotopy»(m, «boundary of K»(m + 1, «boundary of K»(m + 2, u))))))"),
							"the retraction at m + 1 is ∂u less ∂D(∂u) + D(∂∂u)",
							Simp(Fwd(retractionClauses))),
						FinalLeg(
							"∂∂u is zero, D carries zero to zero, and zero adds nothing",
							By(
								twice,
								module_homomorphism.HomZero.Read(lower),
								comm_monoid.RightIdentityOn.Read(monoid).At(correction)))))
				b.Show(
					"n is m + 1",
					ByArith(predecessor, successor))
			})
	}),
})}

// retractionLinear — the retraction along any face maps d is linear in every
// degree: in degree 0 it is the identity, and in degree m + 1 the identity
// less ∂D + D∂, built from the boundary and D, both linear, by composites, a
// sum and a difference.
var retractionLinear = retractionLinearThm{family.Add(registry.ProofEntry{
	Name: "retractionLinear",
	Key:  "prop_956ad460437f8623",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀𝒰:set(set(D)). " +
			"∀d:(num → num → ((num → real) → D) → (num → real) → D). " +
			"∀n:num.",
		Conclusion: "module_homomorphism(R, " +
			"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), " +
			"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), " +
			"    small_chain_retraction(R, 𝒰, d, n))",
		Abbrev: Abbrev{
			{Name: "boundary along d", Text: "simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		𝒰 *Expr[Set[Set[D]]],
		d *Expr[Fun3[Nat, Nat, simplexMap, simplexMap]],
		n *Expr[Nat],
	) {
		type chainMap = Fun[chain, chain]
		ring := a.TermAs[module_record.RingOps[A]]("R")
		all := a.TermAs[module_record.ModuleOps[A, chain]]("free_module_record(R, 𝕌⟨A:(num → real) → D⟩)")
		identityMap := a.TermAs[chainMap]("λu:(((num → real) → D) → A). u")
		identity := a.Simplified(
			GroupPremises(
				a.Have(
					"all chains form a module",
					"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
					By(free_module.FreeModuleOn.Read(R))),
				module_homomorphism.HomIdentity.At(ring, all)),
			Fwd(functions.IdentityApply))
		a.Cases(a.TermAs[Bool]("n = 0"))
		a.When(
			"in degree 0 the retraction is the identity",
			func(b *Argument, zero Fact) {
				b.Show(
					"the identity is linear",
					By(
						zero,
						identity,
						retractionClauses,
						module_homomorphism.HomCongruence.At(
							ring,
							all,
							all,
							identityMap,
							b.TermAs[chainMap]("small_chain_retraction(R, 𝒰, d, n)"))))
			})
		a.Otherwise(
			"in degree m + 1 it is the identity less ∂D + D∂",
			func(b *Argument, positive Fact) {
				m, predecessor := b.ObtainAs[Nat](
					"n is the successor of some m",
					"∃m:num. n = m + 1",
					By(positive, nat_arith.NonzeroIsSucc))
				above := b.TermAs[Nat]("m + 1")
				boundaryHere := b.Have(
					"the boundary out of degree m + 1 is a homomorphism of all chains",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «boundary along d»(m + 1))",
					By(simplicial_chain.BoundaryLinear.Read(R).At(d, above)))
				boundaryUp := b.Have(
					"and out of degree m + 2",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «boundary along d»(m + 2))",
					By(simplicial_chain.BoundaryLinear.Read(R).At(d, b.TermAs[Nat]("m + 2"))))
				lower := b.Have(
					"D in degree m is a homomorphism of all chains",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «small homotopy»(m))",
					By(allSmallHomotopyHom.Read(R).At(𝒰, m)))
				upper := b.Have(
					"and so is D in degree m + 1",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «small homotopy»(m + 1))",
					By(allSmallHomotopyHom.Read(R).At(𝒰, above)))
				boundaryOfD := b.Have(
					"so is ∂D, a composite",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    λu:(((num → real) → D) → A). «boundary along d»(m + 2, «small homotopy»(m + 1, u)))",
					By(
						upper,
						boundaryUp,
						functions.ComposeApply.At(
							b.TermAs[chainMap]("«boundary along d»(m + 2)"), b.TermAs[chainMap]("«small homotopy»(m + 1)")),
						module_homomorphism.HomCompose.At(
							ring,
							all,
							all,
							all,
							b.TermAs[chainMap]("«small homotopy»(m + 1)"),
							b.TermAs[chainMap]("«boundary along d»(m + 2)"))))
				dOfBoundary := b.Have(
					"and so is D∂",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    λu:(((num → real) → D) → A). «small homotopy»(m, «boundary along d»(m + 1, u)))",
					By(
						lower,
						boundaryHere,
						functions.ComposeApply.At(
							b.TermAs[chainMap]("«small homotopy»(m)"), b.TermAs[chainMap]("«boundary along d»(m + 1)")),
						module_homomorphism.HomCompose.At(
							ring,
							all,
							all,
							all,
							b.TermAs[chainMap]("«boundary along d»(m + 1)"),
							b.TermAs[chainMap]("«small homotopy»(m)"))))
				correction := b.Have(
					"and so is their sum",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    λu:(((num → real) → D) → A). "+
						"        fun_add(R.add, "+
						"            «boundary along d»(m + 2, «small homotopy»(m + 1, u)), "+
						"            «small homotopy»(m, «boundary along d»(m + 1, u))))",
					By(
						boundaryOfD,
						dOfBoundary,
						module_homomorphism.HomPointwiseSum.At(
							ring,
							all,
							all,
							b.TermAs[chainMap](
								"λu:(((num → real) → D) → A). «boundary along d»(m + 2, «small homotopy»(m + 1, u))"),
							b.TermAs[chainMap](
								"λu:(((num → real) → D) → A). «small homotopy»(m, «boundary along d»(m + 1, u))"))))
				difference := b.Have(
					"and the identity less it",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    λu:(((num → real) → D) → A). "+
						"        fun_add(R.add, "+
						"            u, "+
						"            fun_neg(R.neg, "+
						"                fun_add(R.add, "+
						"                    «boundary along d»(m + 2, «small homotopy»(m + 1, u)), "+
						"                    «small homotopy»(m, «boundary along d»(m + 1, u))))))",
					By(
						identity,
						correction,
						module_homomorphism.HomDiff.At(
							ring,
							all,
							all,
							identityMap,
							b.TermAs[chainMap]("λu:(((num → real) → D) → A). "+
								"    fun_add(R.add, "+
								"        «boundary along d»(m + 2, «small homotopy»(m + 1, u)), "+
								"        «small homotopy»(m, «boundary along d»(m + 1, u)))"))))
				b.Show(
					"which is the retraction at m + 1",
					predecessor.Rw(),
					By(
						difference,
						retractionClauses,
						module_homomorphism.HomCongruence.At(
							ring,
							all,
							all,
							b.TermAs[chainMap]("λu:(((num → real) → D) → A). "+
								"    fun_add(R.add, "+
								"        u, "+
								"        fun_neg(R.neg, "+
								"            fun_add(R.add, "+
								"                «boundary along d»(m + 2, «small homotopy»(m + 1, u)), "+
								"                «small homotopy»(m, «boundary along d»(m + 1, u)))))"),
							b.TermAs[chainMap]("small_chain_retraction(R, 𝒰, d, m + 1)"))))
			})
	}),
})}

// inclusionChainMap — the small chains include into the chains of K as a
// chain map: a small simplex is a simplex of K, so the inclusion is the
// identity of all chains restricted, and the small simplices carry the faces
// of K.
var inclusionChainMap = inclusionChainMapThm{family.Add(registry.ProofEntry{
	Name: "inclusionChainMap",
	Key:  "prop_18203abd860177b6",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀𝒰:set(set(D)). ∀K:simplicial_ops((num → real) → D).",
		Conclusion: "chain_map(R, " +
			"    simplicial_chain_complex(R, singular_small_set(K, 𝒰)), " +
			"    simplicial_chain_complex(R, K), " +
			"    λn:num. λz:(((num → real) → D) → A). z)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
	) {
		ring := a.TermAs[module_record.RingOps[A]]("R")
		all := a.TermAs[module_record.ModuleOps[A, chain]]("free_module_record(R, 𝕌⟨A:(num → real) → D⟩)")
		identity := a.Simplified(
			GroupPremises(
				a.Have(
					"all chains form a module",
					"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
					By(free_module.FreeModuleOn.Read(R))),
				module_homomorphism.HomIdentity.At(ring, all)),
			Fwd(functions.IdentityApply))
		inclusions := a.Have(
			"in each degree the inclusion is linear",
			"∀n:num. "+
				"    module_homomorphism(R, "+
				"        free_module_record(R, singular_small_set(K, 𝒰).simplices(n)), "+
				"        free_module_record(R, K.simplices(n)), "+
				"        λz:(((num → real) → D) → A). z)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				b.Show(
					"the identity of all chains carries small chains to chains of K",
					By(
						identity,
						free_module.FreeHomRestrict.Read(R),
						b.Have(
							"a small n-chain is an n-chain of K",
							Statement{
								Binders: "∀z:(((num → real) → D) → A).",
								Hypotheses: []string{
									"z ∈ finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n))",
								},
								Conclusion: "z ∈ finite_supp(R.zero, R.carrier, K.simplices(n))",
							},
							Simp(Fwd(function_module.FiniteSuppMember), Fwd(singular_set.SmallSetDef)),
							BySets())))
			}))
		a.Show(
			"the inclusion is linear and commutes with the boundary of K",
			Simp(
				Fwd(simplicial_chain.SimplicialChainComplexDef),
				Fwd(chain_complex.ChainMapDef),
				Fwd(resolution.FreeComplexModule),
				Fwd(resolution.FreeComplexFields)),
			By(inclusions))
	}),
})}

// retractionChainMap — the retraction is a chain map from the chains of K to
// the small chains: in degree 0 it is the identity and every vertex of K is
// small, in degree m + 1 it takes chains of K to small chains, it is linear,
// and the boundary of ρ(u) and ρ of ∂u are both ∂u less ∂D(∂u).
var retractionChainMap = retractionChainMapThm{family.Add(registry.ProofEntry{
	Name: "retractionChainMap",
	Key:  "prop_fcd56f3cef6af775",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T 𝒰:set(set(D)). ∀K:simplicial_ops((num → real) → D).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"K.d = singular_set(T).d",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
		},
		Conclusion: "chain_map(R, " +
			"    simplicial_chain_complex(R, K), " +
			"    simplicial_chain_complex(R, singular_small_set(K, 𝒰)), " +
			"    small_chain_retraction(R, 𝒰, K.d))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		singular, closed, faces, open, covers Fact,
	) {
		values := a.Have(
			"ρ carries the chains of K to small chains",
			Statement{
				Binders: "∀n:num. ∀z:(((num → real) → D) → A).",
				Hypotheses: []string{
					"z ∈ finite_supp(R.zero, R.carrier, K.simplices(n))",
				},
				Conclusion: "small_chain_retraction(R, 𝒰, K.d, n, z) ∈ " +
					"finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				z := b.FixAs[chain]("z")
				zIn := b.Assume()
				b.Cases(b.TermAs[Bool]("n = 0"))
				b.When(
					"in degree 0 ρ is the identity, and every vertex of K is small",
					func(e *Argument, zero Fact) {
						vertices := e.Have(
							"every vertex of K is small",
							"∀σ:((num → real) → D). σ ∈ K.simplices(0) ⇒ σ ∈ singular_small_set(K, 𝒰).simplices(0)",
							By(singular, covers, vertexSmall))
						e.Show(
							"so a 0-chain of K is a small chain",
							zero.Rw(),
							Simp(Fwd(retractionClauses), Fwd(function_module.FiniteSuppMember)),
							BySets(e.Simplified(zIn, Fwd(zero), Fwd(function_module.FiniteSuppMember)), vertices))
					})
				b.Otherwise(
					"in degree m + 1 the retraction lands in the small chains",
					func(e *Argument, positive Fact) {
						m, predecessor := e.ObtainAs[Nat](
							"n is the successor of some m",
							"∃m:num. n = m + 1",
							By(positive, nat_arith.NonzeroIsSucc))
						e.Show(
							"the retraction takes the (m + 1)-chains of K to small chains",
							predecessor.Rw(),
							By(
								faces,
								singular,
								closed,
								open,
								covers,
								e.Simplified(zIn, Fwd(predecessor)),
								retractionSmall.Read(R).At(T, 𝒰, K, m, z)))
					})
			}))
		homs := a.Have(
			"in each degree ρ is linear from the chains of K to the small chains",
			"∀n:num. "+
				"    module_homomorphism(R, "+
				"        free_module_record(R, K.simplices(n)), "+
				"        free_module_record(R, singular_small_set(K, 𝒰).simplices(n)), "+
				"        small_chain_retraction(R, 𝒰, K.d, n))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Show(
					"a linear map of all chains carrying chains of K to small chains",
					By(
						values,
						free_module.FreeHomRestrict.Read(R),
						retractionLinear.Read(R).At(𝒰, b.TermAs[Fun3[Nat, Nat, simplexMap, simplexMap]]("K.d"), n)))
			}))
		commutes := a.Have(
			"ρ commutes with the boundary: both ways round give ∂u less ∂D(∂u)",
			Statement{
				Binders: "∀n:num. ∀u:(((num → real) → D) → A).",
				Hypotheses: []string{
					"u ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 1))",
				},
				Conclusion: "small_chain_retraction(R, 𝒰, K.d, n, «boundary of K»(n + 1, u)) = " +
					"«boundary of K»(n + 1, small_chain_retraction(R, 𝒰, K.d, n + 1, u))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				u := b.FixAs[chain]("u")
				uIn := b.Assume()
				b.Show(
					"both ways round give ∂u less ∂D(∂u)",
					By(
						faces,
						singular,
						closed,
						open,
						covers,
						uIn,
						retractionBoundary.Read(R).At(T, 𝒰, K, n, u),
						boundaryRetraction.Read(R).At(T, 𝒰, K, n, u)))
			}))
		a.Show(
			"ρ is linear in each degree and commutes with the boundary",
			Simp(
				Fwd(simplicial_chain.SimplicialChainComplexDef),
				Fwd(chain_complex.ChainMapDef),
				Fwd(resolution.FreeComplexModule),
				Fwd(resolution.FreeComplexFields)),
			By(homs, commutes))
	}),
})}

// retractionFixesSmall — the retraction fixes the small chains, so on them it
// is chain homotopic to the identity by the zero homotopy: on a small chain z
// D(z) vanishes and so does D(∂z), ∂z being small, so ρ(z) = z.
var retractionFixesSmall = retractionFixesSmallThm{family.Add(registry.ProofEntry{
	Name: "retractionFixesSmall",
	Key:  "prop_baf30eef48e39141",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T 𝒰:set(set(D)). ∀K:simplicial_ops((num → real) → D).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"K.d = singular_set(T).d",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
		},
		Conclusion: "chain_homotopy(R, " +
			"    simplicial_chain_complex(R, singular_small_set(K, 𝒰)), " +
			"    simplicial_chain_complex(R, singular_small_set(K, 𝒰)), " +
			"    λn:num. λz:(((num → real) → D) → A). small_chain_retraction(R, 𝒰, K.d, n, z), " +
			"    λn:num. λz:(((num → real) → D) → A). z, " +
			"    λn:num. λz:(((num → real) → D) → A). fun_zero(R.zero))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		singular, closed, faces, open, covers Fact,
	) {
		faceMaps := a.TermAs[Fun3[Nat, Nat, simplexMap, simplexMap]]("K.d")
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		monoid := module.AddMonoidOn.Read(chains)
		additive := module.AddGroupOn.Read(chains)
		zero := a.MemberOf[on.Any](a.TermAs[chain]("fun_zero(R.zero)"), comm_monoid.IdentityIn.Read(monoid))
		smallChain := func(b *Argument, z *Expr[chain], zIn Fact) *Member[chain, on.Any] {
			return b.MemberOf[on.Any](z, b.Have(
				"a small chain is a chain",
				"z ∈ finite_supp(R.zero, R.carrier, 𝕌)",
				By(zIn, set_order.SubsetUniv.Inst[simplexMap](), function_module.FiniteSuppMono)))
		}
		fixes := a.Have(
			"ρ fixes the small chains above degree 0",
			Statement{
				Binders: "∀n:num. ∀z:(((num → real) → D) → A).",
				Hypotheses: []string{
					"z ∈ finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n + 1))",
				},
				Conclusion: "small_chain_retraction(R, 𝒰, K.d, n + 1, z) = z",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				z := b.FixAs[chain]("z")
				zIn := b.Assume()
				above := b.TermAs[Nat]("n + 1")
				upper := b.Conjuncts(
					GroupPremises(singular, closed, open, covers, homotopyVanishes.Read(R).At(T, 𝒰, K, above)),
					"D vanishes on the small (n + 1)-chains",
					"and on the 0-chains of K")
				lower := b.Conjuncts(
					GroupPremises(singular, closed, open, covers, homotopyVanishes.Read(R).At(T, 𝒰, K, n)),
					"D vanishes on the small n-chains",
					"and on the 0-chains of K")
				supports := b.Conjuncts(
					GroupPremises(singular, closed, boundarySupport.Read(R).At(T, 𝒰, K, n)),
					"the boundary keeps the chains of K among the chains of K",
					"and the small chains among the small chains")
				faceSmall := b.Have(
					"∂z is small",
					"«boundary of K»(n + 1, z) ∈ finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n))",
					By(faces, GroupPremises(zIn, supports[1].At(z))))
				boundaryUp := b.Have(
					"the boundary out of degree n + 2 is linear",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «boundary of K»(n + 2))",
					By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, b.TermAs[Nat]("n + 2"))))
				b.Show(
					"ρ(z) is z less ∂D(z) + D(∂z), and both corrections vanish",
					CalcEq(
						Leg(
							b.TermAs[chain]("fun_add(R.add, "+
								"    z, "+
								"    fun_neg(R.neg, "+
								"        fun_add(R.add, "+
								"            «boundary of K»(n + 2, «small homotopy»(n + 1, z)), "+
								"            «small homotopy»(n, «boundary of K»(n + 1, z)))))"),
							"the retraction at n + 1",
							Simp(Fwd(retractionClauses))),
						FinalLeg(
							"D(z) and D(∂z) vanish, the boundary keeps zero, and zero adds nothing",
							By(
								upper[0].At(z),
								zIn,
								lower[0].At(b.TermAs[chain]("«boundary of K»(n + 1, z)")),
								faceSmall,
								module_homomorphism.HomZero.Read(boundaryUp),
								comm_monoid.LeftIdentityOn.Read(monoid).At(zero),
								group.InvOneOn.Read(additive),
								comm_monoid.RightIdentityOn.Read(monoid).At(smallChain(b, z, zIn))))))
			}))
		zeroMaps := a.Have(
			"the zero map is linear in each degree",
			"∀n:num. "+
				"    module_homomorphism(R, "+
				"        free_module_record(R, singular_small_set(K, 𝒰).simplices(n)), "+
				"        free_module_record(R, singular_small_set(K, 𝒰).simplices(n + 1)), "+
				"        λz:(((num → real) → D) → A). fun_zero(R.zero))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				b.Show(
					"the zero map of the free modules",
					By(
						free_module.FreeModuleOn.Read(R),
						module_homomorphism.ZeroMapHom.At(
							b.TermAs[module_record.RingOps[A]]("R"),
							b.TermAs[module_record.ModuleOps[A, chain]](
								"free_module_record(R, singular_small_set(K, 𝒰).simplices(n))"),
							b.TermAs[module_record.ModuleOps[A, chain]](
								"free_module_record(R, singular_small_set(K, 𝒰).simplices(n + 1))"))))
			}))
		upper := a.Have(
			"above degree 0, ρ(z) less z is zero, the boundary of zero plus zero",
			Statement{
				Binders: "∀n:num. ∀z:(((num → real) → D) → A).",
				Hypotheses: []string{
					"z ∈ finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(n + 1))",
				},
				Conclusion: "fun_add(R.add, small_chain_retraction(R, 𝒰, K.d, n + 1, z), fun_neg(R.neg, z)) = " +
					"fun_add(R.add, «boundary of K»(n + 2, fun_zero(R.zero)), fun_zero(R.zero))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				z := b.FixAs[chain]("z")
				zIn := b.Assume()
				b.Show(
					"ρ fixes z, and the boundary keeps zero",
					By(
						fixes.At(n, z),
						zIn,
						group.RightInverseOn.Read(additive).At(smallChain(b, z, zIn)),
						module_homomorphism.HomZero.Read(b.Have(
							"the boundary out of degree n + 2 is linear",
							"module_homomorphism(R, "+
								"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
								"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
								"    «boundary of K»(n + 2))",
							By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, b.TermAs[Nat]("n + 2"))))),
						comm_monoid.LeftIdentityOn.Read(monoid).At(zero)))
			}))
		bottom := a.Have(
			"in degree 0, ρ(z) less z is zero, the boundary of zero",
			Statement{
				Binders: "∀z:(((num → real) → D) → A).",
				Hypotheses: []string{
					"z ∈ finite_supp(R.zero, R.carrier, singular_small_set(K, 𝒰).simplices(0))",
				},
				Conclusion: "fun_add(R.add, small_chain_retraction(R, 𝒰, K.d, 0, z), fun_neg(R.neg, z)) = " +
					"«boundary of K»(1, fun_zero(R.zero))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[chain]("z")
				zIn := b.Assume()
				b.Show(
					"ρ is the identity in degree 0, and the boundary keeps zero",
					By(
						retractionClauses.At(b.TermAs[module_record.RingOps[A]]("R"), 𝒰, faceMaps, b.TermAs[Nat]("0"), z),
						group.RightInverseOn.Read(additive).At(smallChain(b, z, zIn)),
						module_homomorphism.HomZero.Read(b.Have(
							"the boundary out of degree 1 is linear",
							"module_homomorphism(R, "+
								"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
								"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
								"    «boundary of K»(1))",
							By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, b.TermAs[Nat]("1")))))))
			}))
		a.Show(
			"the zero homotopy, ρ fixing the small chains",
			Simp(
				Fwd(simplicial_chain.SimplicialChainComplexDef),
				Fwd(chain_complex.ChainHomotopyDef),
				Fwd(resolution.FreeComplexModule),
				Fwd(resolution.FreeComplexFields)),
			By(zeroMaps, upper, bottom))
	}),
})}

// retractionHomotopy — the retraction, read back in the chains of K, is chain
// homotopic to the identity by −D: above degree 0, ρ(u) less u is −∂D(u) less
// D(∂u) by the definition of ρ, the boundary carrying −D(u) to −∂D(u); in
// degree 0 ρ is the identity and D vanishes on the 0-chains of K.
var retractionHomotopy = retractionHomotopyThm{family.Add(registry.ProofEntry{
	Name: "retractionHomotopy",
	Key:  "prop_35d11734f07ec23f",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T 𝒰:set(set(D)). ∀K:simplicial_ops((num → real) → D).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
		},
		Conclusion: "chain_homotopy(R, " +
			"    simplicial_chain_complex(R, K), " +
			"    simplicial_chain_complex(R, K), " +
			"    λn:num. λz:(((num → real) → D) → A). small_chain_retraction(R, 𝒰, K.d, n, z), " +
			"    λn:num. λz:(((num → real) → D) → A). z, " +
			"    λn:num. λz:(((num → real) → D) → A). fun_neg(R.neg, «small homotopy»(n, z)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		singular, closed, open, covers Fact,
	) {
		ring := a.TermAs[module_record.RingOps[A]]("R")
		all := a.TermAs[module_record.ModuleOps[A, chain]]("free_module_record(R, 𝕌⟨A:(num → real) → D⟩)")
		faceMaps := a.TermAs[Fun3[Nat, Nat, simplexMap, simplexMap]]("K.d")
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:(num → real) → D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		additive := module.AddGroupOn.Read(chains)
		chainOfK := func(b *Argument, u *Expr[chain], uIn Fact) *Member[chain, on.Any] {
			return b.MemberOf[on.Any](u, b.Have(
				"a chain of K is a chain",
				"u ∈ finite_supp(R.zero, R.carrier, 𝕌)",
				By(uIn, set_order.SubsetUniv.Inst[simplexMap](), function_module.FiniteSuppMono)))
		}
		homotopies := a.Have(
			"in each degree −D is linear from the chains of K to the chains of K one degree up",
			"∀n:num. "+
				"    module_homomorphism(R, "+
				"        free_module_record(R, K.simplices(n)), "+
				"        free_module_record(R, K.simplices(n + 1)), "+
				"        λz:(((num → real) → D) → A). fun_neg(R.neg, «small homotopy»(n, z)))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				homotopyHom := b.Have(
					"D in degree n is a homomorphism of all chains",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «small homotopy»(n))",
					By(allSmallHomotopyHom.Read(R).At(𝒰, n)))
				raised := b.Have(
					"−D raises chains of K a degree, the chains of K being a module",
					Statement{
						Binders: "∀z:(((num → real) → D) → A).",
						Hypotheses: []string{
							"z ∈ finite_supp(R.zero, R.carrier, K.simplices(n))",
						},
						Conclusion: "fun_neg(R.neg, «small homotopy»(n, z)) ∈ " +
							"finite_supp(R.zero, R.carrier, K.simplices(n + 1))",
					},
					Derive(func(e *Argument) {
						z := e.FixAs[chain]("z")
						zIn := e.Assume()
						upper := e.Have(
							"the (n + 1)-chains of K form a module",
							"module_on(R, free_module_record(R, K.simplices(n + 1)))",
							By(free_module.FreeModuleOn.Read(R)))
						e.Show(
							"the negative of a chain of K",
							By(group.InvIn.Read(module.AddGroupOn.Read(upper)).At(
								e.MemberOf[on.Any](
									e.TermAs[chain]("«small homotopy»(n, z)"),
									GroupPremises(closed, zIn, homotopyChains.Read(R).At(𝒰, K, n, z))))))
					}))
				b.Show(
					"the negative of a linear map of all chains, carrying chains of K a degree up",
					By(
						raised,
						free_module.FreeHomRestrict.Read(R),
						module_homomorphism.HomPointwiseNeg.Read(homotopyHom)))
			}))
		upper := a.Have(
			"above degree 0, ρ(u) less u is ∂(−D(u)) − D(∂u)",
			Statement{
				Binders: "∀n:num. ∀u:(((num → real) → D) → A).",
				Hypotheses: []string{
					"u ∈ finite_supp(R.zero, R.carrier, K.simplices(n + 1))",
				},
				Conclusion: "fun_add(R.add, small_chain_retraction(R, 𝒰, K.d, n + 1, u), fun_neg(R.neg, u)) = " +
					"fun_add(R.add, " +
					"    «boundary of K»(n + 2, fun_neg(R.neg, «small homotopy»(n + 1, u))), " +
					"    fun_neg(R.neg, «small homotopy»(n, «boundary of K»(n + 1, u))))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				u := b.FixAs[chain]("u")
				uIn := b.Assume()
				above := b.TermAs[Nat]("n + 1")
				boundaryHere := b.Have(
					"the boundary out of degree n + 1 is linear",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «boundary of K»(n + 1))",
					By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, above)))
				boundaryUp := b.Have(
					"and out of degree n + 2",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «boundary of K»(n + 2))",
					By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, b.TermAs[Nat]("n + 2"))))
				lower := b.Have(
					"D in degree n is a homomorphism of all chains",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «small homotopy»(n))",
					By(allSmallHomotopyHom.Read(R).At(𝒰, n)))
				upper := b.Have(
					"and so is D in degree n + 1",
					"module_homomorphism(R, "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
						"    «small homotopy»(n + 1))",
					By(allSmallHomotopyHom.Read(R).At(𝒰, above)))
				um := chainOfK(b, u, uIn)
				du := b.MemberOf[on.Any](
					b.TermAs[chain]("«small homotopy»(n + 1, u)"),
					module_homomorphism.HomIn.Read(upper).At(um))
				x := b.MemberOf[on.Any](
					b.TermAs[chain]("«boundary of K»(n + 2, «small homotopy»(n + 1, u))"),
					module_homomorphism.HomIn.Read(boundaryUp).At(du))
				y := b.MemberOf[on.Any](
					b.TermAs[chain]("«small homotopy»(n, «boundary of K»(n + 1, u))"),
					module_homomorphism.HomIn.Read(lower).At(
						b.MemberOf[on.Any](
							b.TermAs[chain]("«boundary of K»(n + 1, u)"),
							module_homomorphism.HomIn.Read(boundaryHere).At(um))))
				b.Show(
					"u less ∂D(u) + D(∂u), less u",
					CalcEq(
						Leg(
							b.TermAs[chain]("fun_add(R.add, "+
								"    fun_add(R.add, "+
								"        u, "+
								"        fun_neg(R.neg, "+
								"            fun_add(R.add, "+
								"                «boundary of K»(n + 2, «small homotopy»(n + 1, u)), "+
								"                «small homotopy»(n, «boundary of K»(n + 1, u))))), "+
								"    fun_neg(R.neg, u))"),
							"the retraction at n + 1",
							Simp(Fwd(retractionClauses))),
						Leg(
							b.TermAs[chain]("fun_add(R.add, "+
								"    fun_neg(R.neg, «boundary of K»(n + 2, «small homotopy»(n + 1, u))), "+
								"    fun_neg(R.neg, «small homotopy»(n, «boundary of K»(n + 1, u))))"),
							"u cancels, and the negative of a sum is the sum of the negatives",
							ByChase(Depth(0), chains, um, x, y)),
						FinalLeg(
							"the boundary carries −D(u) to −∂D(u)",
							By(
								boundaryUp,
								du,
								module_homomorphism.HomNeg.At(
									ring,
									all,
									all,
									b.TermAs[Fun[chain, chain]]("«boundary of K»(n + 2)"),
									b.TermAs[chain]("«small homotopy»(n + 1, u)"))))))
			}))
		bottom := a.Have(
			"in degree 0, ρ(u) less u is zero, the boundary of −D(u)",
			Statement{
				Binders: "∀u:(((num → real) → D) → A).",
				Hypotheses: []string{
					"u ∈ finite_supp(R.zero, R.carrier, K.simplices(0))",
				},
				Conclusion: "fun_add(R.add, small_chain_retraction(R, 𝒰, K.d, 0, u), fun_neg(R.neg, u)) = " +
					"«boundary of K»(1, fun_neg(R.neg, «small homotopy»(0, u)))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[chain]("u")
				uIn := b.Assume()
				origin := b.TermAs[Nat]("0")
				vanishing := b.Conjuncts(
					GroupPremises(singular, closed, open, covers, homotopyVanishes.Read(R).At(T, 𝒰, K, origin)),
					"D vanishes on the small chains",
					"and on the 0-chains of K")
				b.Show(
					"ρ is the identity in degree 0, D(u) vanishes, and the boundary keeps zero",
					By(
						retractionClauses.At(ring, 𝒰, faceMaps, origin, u),
						group.RightInverseOn.Read(additive).At(chainOfK(b, u, uIn)),
						GroupPremises(uIn, vanishing[1].At(u)),
						group.InvOneOn.Read(additive),
						module_homomorphism.HomZero.Read(b.Have(
							"the boundary out of degree 1 is linear",
							"module_homomorphism(R, "+
								"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
								"    free_module_record(R, 𝕌⟨A:(num → real) → D⟩), "+
								"    «boundary of K»(1))",
							By(simplicial_chain.BoundaryLinear.Read(R).At(faceMaps, b.TermAs[Nat]("1")))))))
			}))
		a.Show(
			"the homotopy −D",
			Unfold(simplicial_chain.SimplicialChainComplexDef),
			Simp(
				Fwd(chain_complex.ChainHomotopyDef),
				Fwd(resolution.FreeComplexModule),
				Fwd(resolution.FreeComplexFields)),
			By(homotopies, upper, bottom))
	}),
})}

// SmallChainsHomotopyEquivalence — the chains on the simplices of K small for
// a cover 𝒰 of the space are a chain homotopy equivalent subcomplex of the
// chains of K, for K a family of singular simplices closed under reading
// through affine simplices whose faces are those of the singular set: the
// inclusion and the retraction ρ are chain maps, ρ fixes the small chains, and
// −D is a chain homotopy from ρ, read back in the chains of K, to the
// identity.
var SmallChainsHomotopyEquivalence = smallChainsHomotopyEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "SmallChainsHomotopyEquivalence",
	Key:  "prop_a952a7eec744efd5",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T 𝒰:set(set(D)). ∀K:simplicial_ops((num → real) → D).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"K.d = singular_set(T).d",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
		},
		Conclusion: "chain_homotopy_equivalence(R, " +
			"    simplicial_chain_complex(R, singular_small_set(K, 𝒰)), " +
			"    simplicial_chain_complex(R, K), " +
			"    λn:num. λz:(((num → real) → D) → A). z, " +
			"    small_chain_retraction(R, 𝒰, K.d))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		singular, closed, faces, open, covers Fact,
	) {
		a.Show(
			"the inclusion and ρ are chain maps, ρ fixes the small chains, and −D takes ρ to the identity",
			By(
				chain_complex.ChainHomotopyEquivalenceDef,
				inclusionChainMap.Read(R).At(𝒰, K),
				GroupPremises(faces, singular, closed, open, covers, retractionChainMap.Read(R).At(T, 𝒰, K)),
				GroupPremises(faces, singular, closed, open, covers, retractionFixesSmall.Read(R).At(T, 𝒰, K)),
				GroupPremises(singular, closed, open, covers, retractionHomotopy.Read(R).At(T, 𝒰, K))))
	}),
})}

// SmallChainsQuasiIsomorphismOf — the chains on the simplices of a simplicial
// set K small for a cover 𝒰 of the space compute the homology of K, for K a
// family of singular simplices closed under reading through affine simplices
// whose faces are those of the singular set: the small chains include into the
// chains of K by a chain homotopy equivalence, both are chain complexes, and a
// chain homotopy equivalence of chain complexes is a quasi-isomorphism.
var SmallChainsQuasiIsomorphismOf = smallChainsQuasiIsomorphismOfThm{family.Add(registry.ProofEntry{
	Name: "SmallChainsQuasiIsomorphismOf",
	Key:  "prop_64972820f306b93d",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T 𝒰:set(set(D)). ∀K:simplicial_ops((num → real) → D).",
		Hypotheses: []string{
			"«singular and affine-closed»(T, K)",
			"K.d = singular_set(T).d",
			"simplicial_set(K)",
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
		},
		Conclusion: "quasi_isomorphism(R, " +
			"    simplicial_chain_complex(R, singular_small_set(K, 𝒰)), " +
			"    simplicial_chain_complex(R, K), " +
			"    λn:num. λz:(((num → real) → D) → A). z)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		K *Expr[simplicial_set.SimplicialOps[simplexMap]],
		singular, closed, faces, simplicial, open, covers Fact,
	) {
		small := a.Have(
			"the small chains of K form a chain complex",
			"chain_complex(R, simplicial_chain_complex(R, singular_small_set(K, 𝒰)))",
			By(singular, closed, faces, SmallChainsComplex.Read(R).At(T, 𝒰, K)))
		a.Show(
			"the inclusion is a chain homotopy equivalence onto the "+
				"chains of K, a chain complex, so a quasi-isomorphism",
			By(
				singular,
				closed,
				faces,
				open,
				covers,
				SmallChainsHomotopyEquivalence.Read(R).At(T, 𝒰, K),
				simplicial,
				simplicial_chain.ChainComplex.Read(R).At(K),
				chain_complex.ChainHomotopyEquivalenceQuasiIsomorphism.Read(small)))
	}),
})}

// SmallChainsHomotopyEquivalenceSingular — the singular chains of simplices
// small for an open cover 𝒰 of the space are a chain homotopy equivalent
// subcomplex of the singular chains, the inclusion inverted up to homotopy by
// the retraction: SmallChainsHomotopyEquivalence at the singular set, which
// is closed under reading through affine simplices.
var SmallChainsHomotopyEquivalenceSingular = smallChainsHomotopyEquivalenceSingularThm{family.Add(registry.ProofEntry{
	Name: "SmallChainsHomotopyEquivalenceSingular",
	Key:  "prop_c3919cb93f8ea0d7",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T 𝒰:set(set(D)).",
		Hypotheses: []string{
			"𝒰 ⊆ T",
			"⋃T ⊆ ⋃𝒰",
		},
		Conclusion: "chain_homotopy_equivalence(R, " +
			"    simplicial_chain_complex(R, singular_small_set(singular_set(T), 𝒰)), " +
			"    singular_complex(R, T), " +
			"    λn:num. λz:(((num → real) → D) → A). z, " +
			"    small_chain_retraction(R, 𝒰, singular_set(T).d))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, 𝒰 *Expr[Set[Set[D]]],
		open, covers Fact,
	) {
		singularSet := a.Conjuncts(
			SingularSetAffineClosed.At(T),
			"the simplices of the singular set are the singular simplices",
			"and they are closed under reading through affine simplices")
		a.Show(
			"the singular chains are the chains of the singular set",
			Simp(Fwd(SingularComplexDef)),
			By(
				singularSet[0],
				singularSet[1],
				open,
				covers,
				SmallChainsHomotopyEquivalence.Read(R).At(T,
					𝒰,
					a.TermAs[simplicial_set.SimplicialOps[simplexMap]]("singular_set(T)"))))
	}),
})}
