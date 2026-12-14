// cut_off.go — the local cochain quotients of a manifold are fine: a
// covering family of an open set has a partition of unity on the open set
// indexed by its sources; a cochain over the part of an open set inside a
// source is multiplied at each simplex by the weight of the source read at its
// first vertex and extended by zero; these cut-offs are partition operators of
// the local cochain quotients; and so each degree is an acyclic sheaf.

package singular_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_local_cochain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// WeightedCochains — multiplying a cochain over W ∩ V by ψ at the first
// vertex of each simplex and extending it by zero to W is linear in each
// degree, and it keeps the locally zero cochains locally zero when ψ vanishes
// on an open set O with W ⊆ V ∪ O: a cover of W ∩ V on whose small simplices
// a cochain vanishes, with O added, covers W, and on a simplex small for it
// the weighted cochain vanishes, the simplex lying in a member of the cover
// or its first vertex in O.
var WeightedCochains = weightedCochainsThm{family.Add(registry.ProofEntry{
	Name: "WeightedCochains",
	Key:  "prop_6ee8f0f0e6d3d8c",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀V W O:set(A). ∀ψ:(A → real).",
		Hypotheses: []string{
			"O ∈ T",
			"W ⊆ V ∪ O",
			"∀x:A. x ∈ O ⇒ ψ(x) = &0",
		},
		Conclusion: "(∀m:num. " +
			"    module_homomorphism(real_ring, " +
			"        complex_module(«localCochains»(W ∩ V), m), " +
			"        complex_module(«localCochains»(W), m), " +
			"        «scaledBy»(m))) ∧ " +
			"(∀m:num. ∀c:(((num → real) → A) → real). " +
			"    c ∈ singular_local_zero(T, K, W ∩ V, m) ⇒ «scaledBy»(m, c) ∈ singular_local_zero(T, K, W, m))",
		Abbrev: Abbrev{
			{Name: "multiple", Text: "λm:num. λc:(((num → real) → A) → real). λσ:((num → real) → A). " +
				"    COND(σ ∈ singular_restricted_set(K, W).simplices(m), " +
				"        regular_module(real_ring).smul(COND(σ ∈ singular_restricted_set(K, W ∩ V).simplices(m), " +
				"                ψ(σ(basis_vector(0))), " +
				"                &0), " +
				"            identity_map(c(σ))), " +
				"        regular_module(real_ring).zero)"},
		},
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		V, W, O *Expr[Set[A]],
		ψ *Arrow[A, Real],
		open, covered, vanishes Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Real]]("real_ring")
		reals := a.TermAs[module_record.ModuleOps[Real, Real]]("regular_module(real_ring)")
		inside := a.Have(
			"a simplex of K inside W ∩ V is one inside W",
			"∀m:num. "+
				"    singular_restricted_set(K, W ∩ V).simplices(m) ⊆ singular_restricted_set(K, W).simplices(m)",
			Simp(Fwd(singular_set.RestrictedSetDef)),
			BySets())
		linear := a.Have(
			"in each degree the weighting is linear",
			"∀m:num. "+
				"    module_homomorphism(real_ring, "+
				"        complex_module(«localCochains»(W ∩ V), m), "+
				"        complex_module(«localCochains»(W), m), "+
				"        «scaledBy»(m))",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				source := b.TermAs[Set[singularSimplex]]("singular_restricted_set(K, W ∩ V).simplices(m)")
				target := b.TermAs[Set[singularSimplex]]("singular_restricted_set(K, W).simplices(m)")
				scaling := b.Have(
					"at each simplex, multiplying by its weight is linear on the reals",
					"∀t:((num → real) → A). "+
						"    module_homomorphism(real_ring, "+
						"        regular_module(real_ring), "+
						"        regular_module(real_ring), "+
						"        λu:real. "+
						"            regular_module(real_ring).smul(COND( "+
						"                    t ∈ singular_restricted_set(K, W ∩ V).simplices(m), "+
						"                    ψ(t(basis_vector(0))), "+
						"                    &0), "+
						"                identity_map(u)))",
					Derive(func(c *Argument) {
						c.FixAs[singularSimplex]("t")
						weightAt := c.TermAs[Real](
							"COND(t ∈ singular_restricted_set(K, W ∩ V).simplices(m), ψ(t(basis_vector(0))), &0)")
						c.Show(
							"a multiple of the identity is linear",
							By(
								module.RegularModuleOn.Read(real_ring.CommRingOn),
								module_homomorphism.HomIdentity.At(ring, reals),
								real_ring.RealRingDef,
								set_basic.InUniv.At(weightAt),
								module_homomorphism.HomScalarMultiple.At(
									ring,
									reals,
									reals,
									c.TermAs[Fun[Real, Real]]("identity_map"),
									weightAt)))
					}))
				agree := b.Have(
					"the weighting is the pointwise multiple by the weights, read on the simplices inside W",
					"∀c:(((num → real) → A) → real). «scaledBy»(m, c) = «multiple»(m, c)",
					Derive(func(c *Argument) {
						c.FixAs[singularCochain]("c")
						c.Do(Funext())
						c.FixAs[singularSimplex]("σ")
						c.Cases(c.TermAs[Bool]("σ ∈ singular_restricted_set(K, W ∩ V).simplices(m)"))
						c.When(
							"inside W ∩ V both multiply by the weight, σ lying inside W too",
							func(d *Argument, in Fact) {
								d.Show(
									"both are ψ at the first vertex times c(σ)",
									By(
										in,
										inside.At(m),
										set_basic.SubsetDef,
										module_record.RegularModuleDef,
										real_ring.RealRingDef,
										functions.IdentityApply))
							})
						c.Otherwise(
							"off W ∩ V both vanish",
							func(d *Argument, off Fact) {
								d.Show(
									"the weight is zero there",
									By(off, module_record.RegularModuleDef, real_ring.RealRingDef, real_ring.MulLeftZero))
							})
					}))
				b.Do(Simp(Fwd(singular_cohomology.CochainFunctionModule)))
				b.Show(
					"a pointwise multiple is linear on the function modules the cochains are",
					By(
						agree,
						scaling,
						inside.At(m),
						module.RegularModuleOn.Read(real_ring.CommRingOn),
						function_module.PointwiseMapHom.At(
							ring,
							reals,
							reals,
							source,
							target,
							b.TermAs[Fun[singularSimplex, singularSimplex]]("λt:((num → real) → A). t"),
							b.TermAs[Fun2[singularSimplex, Real, Real]](
								"λt:((num → real) → A). λu:real. "+
									"    regular_module(real_ring).smul( "+
									"        COND(t ∈ singular_restricted_set(K, W ∩ V).simplices(m), ψ(t(basis_vector(0))), &0), "+
									"        identity_map(u))")),
						module_homomorphism.HomCongruence.At(
							ring,
							b.TermAs[module_record.ModuleOps[Real, singularCochain]](
								"function_module(regular_module(real_ring), singular_restricted_set(K, W ∩ V).simplices(m))"),
							b.TermAs[module_record.ModuleOps[Real, singularCochain]](
								"function_module(regular_module(real_ring), singular_restricted_set(K, W).simplices(m))"),
							b.TermAs[Fun[singularCochain, singularCochain]]("«multiple»(m)"),
							b.TermAs[Fun[singularCochain, singularCochain]]("«scaledBy»(m)"))))
			}))
		keepsZero := a.Have(
			"the weighting keeps the locally zero cochains locally zero",
			Statement{
				Binders: "∀m:num. ∀c:(((num → real) → A) → real).",
				Hypotheses: []string{
					"c ∈ singular_local_zero(T, K, W ∩ V, m)",
				},
				Conclusion: "«scaledBy»(m, c) ∈ singular_local_zero(T, K, W, m)",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.FixAs[singularCochain]("c")
				opened := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(singular_local_cochain.LocallyZeroIff)),
					"c is a cochain inside W ∩ V",
					"c vanishes on the simplices small for some open cover of W ∩ V")
				_, cover := b.UnpackAs[Set[Set[A]]](opened[1], "𝒰")
				parts := b.Conjuncts(
					cover,
					"𝒰 is open",
					"𝒰 covers W ∩ V",
					"c vanishes on the 𝒰-small simplices")
				weighted := b.TermAs[singularCochain]("«scaledBy»(m, c)")
				weightedIn := b.Have(
					"the weighted cochain vanishes off the simplices inside W",
					"«scaledBy»(m, c) ∈ «localCochains»(W).terms(m)",
					Simp(Fwd(singular_cohomology.ComplexOfDef)),
					BySets(inside.At(m)))
				enlarged := b.Have(
					"with O added, 𝒰 is an open cover of W",
					"𝒰 ∪ {O} ⊆ T ∧ W ⊆ ⋃(𝒰 ∪ {O})",
					BySets(open, covered, parts[0], parts[1]))
				small := b.Have(
					"the weighted cochain vanishes on the simplices small for 𝒰 ∪ {O}",
					Statement{
						Binders: "∀σ:((num → real) → A).",
						Hypotheses: []string{
							"σ ∈ singular_small_set(singular_restricted_set(K, W), 𝒰 ∪ {O}).simplices(m)",
						},
						Conclusion: "«scaledBy»(m, c, σ) = &0",
					},
					Derive(func(c *Argument) {
						σ := c.FixAs[singularSimplex]("σ")
						isSmall := c.Assume()
						_, member := c.ObtainAs[Set[A]](
							"σ is a simplex of K inside W, its image inside a member N of 𝒰 ∪ {O}",
							"∃N:set(A). "+
								"    N ∈ 𝒰 ∪ {O} ∧ "+
								"    σ ∈ K.simplices(m) ∧ "+
								"    image(σ, euclidean_simplex(m)) ⊆ W ∧ "+
								"    image(σ, euclidean_simplex(m)) ⊆ N",
							By(isSmall, singular_set.SmallSetDef, singular_set.RestrictedSetDef))
						where := c.Conjuncts(
							member,
							"N is a member of 𝒰 ∪ {O}",
							"σ is a simplex of K",
							"σ lies inside W",
							"σ lies inside N")
						c.Cases(c.TermAs[Bool]("σ ∈ singular_restricted_set(K, W ∩ V).simplices(m)"))
						c.Otherwise(
							"off W ∩ V the weighted cochain is zero",
							func(d *Argument, off Fact) {
								d.Show(
									"by its definition",
									By(off))
							})
						c.When(
							"inside W ∩ V the simplex lies in a member of 𝒰, where c vanishes, or its first vertex lies in O",
							func(d *Argument, in Fact) {
								d.Cases(d.TermAs[Bool]("N ∈ 𝒰"))
								d.When(
									"σ is 𝒰-small inside W ∩ V, so c(σ) = 0",
									func(e *Argument, inCover Fact) {
										smallInside := e.Have(
											"σ is small for 𝒰 among the simplices inside W ∩ V",
											"σ ∈ singular_small_set(singular_restricted_set(K, W ∩ V), 𝒰).simplices(m)",
											By(in, inCover, where[3], singular_set.SmallSetDef, singular_set.RestrictedSetDef))
										e.Show(
											"the weight times zero is zero",
											By(
												in,
												parts[2].At(σ),
												smallInside,
												real_ring.MulRightZero.At(e.TermAs[Real]("ψ(σ(basis_vector(0)))"))))
									})
								d.Otherwise(
									"then N is O, which holds the first vertex of σ, where ψ vanishes",
									func(e *Argument, notInCover Fact) {
										isO := e.Have(
											"N is O",
											"N = O",
											BySets(notInCover, where[0]))
										first := e.Have(
											"so it lies in O",
											"σ(basis_vector(0)) ∈ O",
											BySets(isO, where[3], FirstVertexInImage.At(m, σ)))
										e.Show(
											"its weight is zero",
											By(
												in,
												vanishes.At(e.TermAs[A]("σ(basis_vector(0))")),
												first,
												real_ring.MulLeftZero.At(e.TermAs[Real]("c(σ)"))))
									})
							})
					}))
				b.Show(
					"so the weighted cochain is locally zero for the cover 𝒰 ∪ {O}",
					By(weightedIn, enlarged, small, At(singular_local_cochain.LocallyZeroIff, T, K, W, m, weighted)))
			}))
		a.Show(
			"the weighting is linear and keeps the locally zero cochains",
			By(linear, keepsZero))
	}),
})}

// ConstantSimplices — a simplicial subset K of the singular simplices holds,
// in every degree, the constant simplex at the first vertex of each of its
// simplices: the last face keeps the first vertex, so by induction on the
// degree the first vertex is a 0-simplex of K, a constant map; and the first
// degeneracy of a constant simplex is the constant one degree up, the
// codegeneracy carrying each simplex into the one below.
var ConstantSimplices = constantSimplicesThm{family.Add(registry.ProofEntry{
	Name: "ConstantSimplices",
	Key:  "prop_2e03007e302fb122",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀n m:num. ∀σ:((num → real) → A).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(T), K)",
			"σ ∈ K.simplices(n)",
		},
		Conclusion: "normalize_on(euclidean_simplex(m), junk, λt:(num → real). σ(basis_vector(0))) ∈ " +
			"K.simplices(m)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
		n, m *Expr[Nat],
		σ *Expr[singularSimplex],
		in Fact,
	) {
		closed := a.Conjuncts(
			a.Unfolded(
				simplicial_set.SimplicialSubsetClosed.Read(inSingular), simplicial_set.SubSimplicialSetDef),
			"every simplex of K is a singular simplex",
			"K holds the faces of its simplices",
			"and their degeneracies")
		firstVertex := a.Have(
			"the last coface keeps the first vertex e₀",
			"∀k:num. euclidean_coface(k + 1, basis_vector(0)) = basis_vector(0)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.Do(Funext())
				b.FixAs[Nat]("j")
				b.Show(
					"below k + 1 the coface copies e₀, at k + 1 it is zero, and above it shifts the zeros of e₀",
					Simp(Fwd(euclidean_simplex.EuclideanCofaceDef), Fwd(vec_space.BasisVectorDef)),
					ByArith())
			}))
		pointSimplex := a.Have(
			"the first vertex of each simplex of K is a 0-simplex of K",
			Statement{
				Binders: "∀j:num. ∀τ:((num → real) → A).",
				Hypotheses: []string{
					"τ ∈ K.simplices(j)",
				},
				Conclusion: "normalize_on(euclidean_simplex(0), junk, λt:(num → real). τ(basis_vector(0))) ∈ " +
					"K.simplices(0)",
			},
			Derive(func(b *Argument) {
				b.Induct("j")
				b.Base(
					"a 0-simplex of K is the constant at its value at e₀",
					func(c *Argument) {
						τ := c.FixAs[singularSimplex]("τ")
						in := c.Assume()
						singular := c.Have(
							"τ is a singular 0-simplex",
							"τ ∈ singular_simplices(T, 0)",
							By(in, closed[0], singular_set.SingularSetDef, set_basic.SubsetDef))
						_, constant := c.ObtainAs[A](
							"τ is the constant at a point x",
							"∃x:A. τ = normalize_on(euclidean_simplex(0), junk, λt:(num → real). x)",
							By(singular, singular_set.SingularVertex.At(T, τ)))
						c.Show(
							"its value at e₀ is x, so the constant at that value is τ",
							By(
								in,
								constant,
								At(euclidean_simplex.VertexInSimplex, c.TermAs[Nat]("0"), c.TermAs[Nat]("0")),
								functions.NormalizeOnIn))
					})
				b.Step(
					"the last face of a (j + 1)-simplex keeps its first vertex",
					func(c *Argument, ih Fact) {
						τ := c.FixAs[singularSimplex]("τ")
						in := c.Have(
							"τ is a (j + 1)-simplex of K",
							"τ ∈ K.simplices(j + 1)",
							By(c.Assume(), nat_arith.Add1))
						j := c.TermAs[Nat]("j")
						last := c.TermAs[Nat]("j + 1")
						face := c.TermAs[singularSimplex]("singular_set(T).d(j + 1, j + 1, τ)")
						faceIn := c.Have(
							"the last face of τ is a j-simplex of K",
							"singular_set(T).d(j + 1, j + 1, τ) ∈ K.simplices(j)",
							By(GroupPremises(in, nat_order.LessEqRefl.At(last), closed[1].At(j, last, τ))))
						kept := c.Have(
							"it is τ after the last coface, which keeps e₀",
							"singular_set(T).d(j + 1, j + 1, τ, basis_vector(0)) = τ(basis_vector(0))",
							Simp(
								Fwd(singular_set.SingularSetDef),
								Fwd(c.Have(
									"the face of a (j + 1)-simplex is one of degree j",
									"j + 1 - 1 = j",
									ByArith())),
								Fwd(functions.ComposeApply)),
							By(
								euclidean_simplex.VertexInSimplex.At(j, c.TermAs[Nat]("0")),
								nat_order.ZeroLessEq.At(j),
								firstVertex.At(j),
								functions.NormalizeOnIn))
						c.Show(
							"so its constant 0-simplex at the first vertex is that of τ",
							By(kept, GroupPremises(faceIn, ih.At(face))))
					})
			}))
		degeneracies := a.Have(
			"the first degeneracy of a constant simplex is the constant one degree up",
			Statement{
				Binders: "∀i:num. ∀y:A.",
				Hypotheses: []string{
					"normalize_on(euclidean_simplex(i), junk, λt:(num → real). y) ∈ K.simplices(i)",
				},
				Conclusion: "normalize_on(euclidean_simplex(i + 1), junk, λt:(num → real). y) ∈ K.simplices(i + 1)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.FixAs[A]("y")
				in := b.Assume()
				degenerate := b.Have(
					"its first degeneracy is a simplex of K",
					"singular_set(T).s(i, 0, normalize_on(euclidean_simplex(i), junk, λt:(num → real). y)) ∈ "+
						"K.simplices(i + 1)",
					By(in, nat_order.ZeroLessEq.At(i), closed[2]))
				singularDegeneracy := b.Have(
					"it is the constant simplex after the first codegeneracy, normalized off Δⁱ⁺¹",
					"singular_set(T).s(i, 0, normalize_on(euclidean_simplex(i), junk, λt:(num → real). y)) = "+
						"normalize_on(euclidean_simplex(i + 1), "+
						"    junk, "+
						"    normalize_on(euclidean_simplex(i), junk, λt:(num → real). y) ∘ euclidean_codegeneracy(0))",
					Simp(Fwd(singular_set.SingularSetDef)),
					Basic())
				collapse := b.Have(
					"the first codegeneracy carries Δⁱ⁺¹ into Δⁱ, where the constant simplex is y",
					Statement{
						Binders: "∀t:(num → real).",
						Hypotheses: []string{
							"t ∈ euclidean_simplex(i + 1)",
						},
						Conclusion: "(normalize_on(euclidean_simplex(i), junk, λt:(num → real). y) ∘ " +
							"    euclidean_codegeneracy(0))(t) = " +
							"y",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Fun[Nat, Real]]("t")
						inside := c.Assume()
						c.Show(
							"the codegeneracy of t lies in Δⁱ",
							Simp(Fwd(functions.ComposeApply)),
							By(
								functions.NormalizeOnIn,
								GroupPremises(
									nat_order.ZeroLessEq.At(i),
									inside,
									euclidean_simplex.CodegeneracySimplex.At(i, c.TermAs[Nat]("0"), t))))
					}))
				same := b.Have(
					"normalized off Δⁱ⁺¹, the composite is the constant at y",
					"normalize_on(euclidean_simplex(i + 1), "+
						"    junk, "+
						"    normalize_on(euclidean_simplex(i), junk, λt:(num → real). y) ∘ euclidean_codegeneracy(0)) = "+
						"normalize_on(euclidean_simplex(i + 1), junk, λt:(num → real). y)",
					By(
						collapse,
						functions.NormalizeOnEqIff.At(
							b.TermAs[Set[Fun[Nat, Real]]]("euclidean_simplex(i + 1)"),
							b.TermAs[A]("junk"),
							b.TermAs[singularSimplex](
								"normalize_on(euclidean_simplex(i), junk, λt:(num → real). y) ∘ euclidean_codegeneracy(0)"),
							b.TermAs[singularSimplex]("λt:(num → real). y"))))
				b.Show(
					"so the degeneracy is the constant simplex at y one degree up",
					same.RwRev(),
					singularDegeneracy.RwRev(),
					By(degenerate))
			}))
		everyDegree := a.Have(
			"by induction on the degree, the constant simplex "+
				"at the first vertex of σ lies in K in every degree",
			"∀k:num. "+
				"    normalize_on(euclidean_simplex(k), junk, λt:(num → real). σ(basis_vector(0))) ∈ "+
				"    K.simplices(k)",
			Derive(func(b *Argument) {
				b.Induct("k")
				b.Base(
					"in degree 0 it is the first vertex",
					By(in, pointSimplex.At(n, σ)))
				b.Step(
					"one degree up it is the first degeneracy",
					func(c *Argument, ih Fact) {
						c.Show(
							"of the constant simplex below",
							By(ih, degeneracies, nat_arith.Add1))
					})
			}))
		a.Show(
			"in degree m in particular",
			By(everyDegree.At(m)))
	}),
})}

// FirstVertexInImage — a singular simplex carries the first vertex e₀ of its
// standard simplex into its image: e₀ is a vertex of the simplex.
var FirstVertexInImage = firstVertexInImageThm{family.Add(registry.ProofEntry{
	Name: "FirstVertexInImage",
	Key:  "prop_13aa35b14591be37",
	Build: family.Theorem("∀m:num. ∀σ:((num → real) → A). "+
		"    σ(basis_vector(0)) ∈ image(σ, euclidean_simplex(m))", func(
		a *Argument,
		m *Expr[Nat],
		σ *Expr[singularSimplex],
	) {
		a.Show(
			"e₀ is the 0-th vertex of the simplex, and σ takes it into its image",
			By(
				At(euclidean_simplex.VertexInSimplex, m, a.TermAs[Nat]("0")),
				nat_order.ZeroLessEq.At(m),
				set_basic.InImage))
	}),
})}

// SubordinatePartition — for a covering family S of an open set U and a
// locally finite partition of unity φ on the open submanifold U indexed by
// the sources of S, each member of S is the inclusion of its open source into
// U, and its weight is supported, within U, by a set closed in U inside the
// source, off which the weight vanishes: the support is the closure in U of
// the points where the weight is not zero. The source is a member of the
// cover, and the weight's support is read in the manifold there
// (smooth_manifold.OpenSubmanifoldPartitionSupport).
var SubordinatePartition = subordinatePartitionThm{family.Add(registry.ProofEntry{
	Name: "SubordinatePartition",
	Key:  "prop_852ba9e3c46c1b64",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀U:set(A). " +
			"∀S:set(morphism_triple(set(A), bool)). " +
			"∀φ:(set(A) → A → real). " +
			"∀f:morphism_triple(set(A), bool).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"S ∈ open_site_coverage(M.topology, U)",
			"manifold_locally_finite_partition(open_submanifold(M, U), " +
				"    image(λf:morphism_triple(set(A), bool). f.source, S), " +
				"    φ)",
			"f ∈ S",
		},
		Conclusion: "f = mk_morphism(f.source, U, ⊤) ∧ " +
			"f.source ∈ M.topology ∧ " +
			"f.source ⊆ U ∧ " +
			"U ∖ «support»(f) ∈ M.topology ∧ " +
			"«support»(f) ⊆ f.source ∧ " +
			"(∀x:A. x ∈ U ∧ φ(f.source, x) ≠ &0 ⇒ x ∈ «support»(f))",
	}, func(
		a *Argument,
		manifold Fact,
		U *Expr[Set[A]],
		open Fact,
		S *Expr[Set[openInclusion]],
		covering Fact,
		φ *Expr[Fun2[Set[A], A, Real]],
		partition Fact,
		f *Expr[openInclusion],
		inS Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		members := a.Conjuncts(
			a.Simplified(covering, Fwd(open_site.OpenSiteCoverageDef)),
			"each member of S is an inclusion of open sets",
			"each member of S ends at U",
			"the sources of S cover U")
		inclusion := a.Have(
			"f is the inclusion of its open source into U",
			"f = mk_morphism(f.source, U, ⊤) ∧ f.source ∈ M.topology ∧ f.source ⊆ U",
			By(Normalized, inS, members[0], members[1], category.MorphismTripleData.Ext))
		sourced := a.Have(
			"its source is a member of the cover",
			"f.source ∈ image(λf:morphism_triple(set(A), bool). f.source, S)",
			By(inS, set_basic.InImage))
		a.Show(
			"the weight of its source is supported, closed in U, inside the source",
			By(
				inclusion,
				GroupPremises(
					manifold,
					open,
					partition,
					sourced,
					smooth_manifold.OpenSubmanifoldPartitionSupport.At(
						M,
						U,
						a.TermAs[Set[Set[A]]]("image(λf:morphism_triple(set(A), bool). f.source, S)"),
						φ,
						a.TermAs[Set[A]]("f.source")))))
	}),
})}

// PartitionCochainSum — for a covering family S of an open U with a
// subordinate locally finite partition of unity φ, an open W ⊆ U and a finite
// J ⊆ S outside which the weights vanish at the points of W carrying a
// constant simplex of K, the weighted cochains c over W, summed over J, differ
// from c by a locally zero cochain. A point x of W lies in the open set cut
// out of W by the sources of the members of J holding x and the complements
// of the supports of the others; on a simplex small for these, the weighted
// cochain of each member of J is c weighted at the first vertex y, and the
// sources of J hold every source whose weight is not zero at y, so the weights
// of J sum to one there (smooth_manifold.OpenSubmanifoldPartitionSum).
var PartitionCochainSum = partitionCochainSumThm{family.Add(registry.ProofEntry{
	Name: "PartitionCochainSum",
	Key:  "prop_6895bcc0681cfb0",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀U:set(A). " +
			"∀S:set(morphism_triple(set(A), bool)). " +
			"∀φ:(set(A) → A → real). " +
			"∀q:num. " +
			"∀W:set(A). " +
			"∀J:set(morphism_triple(set(A), bool)). " +
			"∀c:(((num → real) → A) → real).",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"U ∈ M.topology",
			"S ∈ open_site_coverage(M.topology, U)",
			"manifold_locally_finite_partition(open_submanifold(M, U), " +
				"    image(λf:morphism_triple(set(A), bool). f.source, S), " +
				"    φ)",
			"W ∈ M.topology",
			"W ⊆ U",
			"finite(J)",
			"J ⊆ S",
			"∀f:morphism_triple(set(A), bool). ∀y:A. " +
				"    f ∈ S ∧ " +
				"    ¬(f ∈ J) ∧ " +
				"    y ∈ W ∩ f.source ∧ " +
				"    normalize_on(euclidean_simplex(q), junk, λt:(num → real). y) ∈ K.simplices(q) ⇒ " +
				"    φ(f.source, y) = &0",
			"c ∈ «localCochains»(W).terms(q)",
		},
		Conclusion: "«degree»(W).add(module_sum(«degree»(W).add, " +
			"        «degree»(W).zero, " +
			"        J, " +
			"        λf:morphism_triple(set(A), bool). «weight»(f, W, c)), " +
			"    «degree»(W).neg(c)) ∈ " +
			"singular_local_zero(M.topology, K, W, q)",
		Abbrev: Abbrev{
			{Name: "degree", Text: "λW:set(A). complex_module(«localCochains»(W), q)"},
			{Name: "difference", Text: "«degree»(W).add(module_sum(«degree»(W).add, " +
				"        «degree»(W).zero, " +
				"        J, " +
				"        λf:morphism_triple(set(A), bool). «weight»(f, W, c)), " +
				"    «degree»(W).neg(c))"},
			{Name: "near", Text: "λx:A. " +
				"    insert(W, " +
				"        image(λf:morphism_triple(set(A), bool). COND(x ∈ f.source, f.source, U ∖ «support»(f)), " +
				"            J))"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
		U *Expr[Set[A]],
		open Fact,
		S *Expr[Set[openInclusion]],
		covering Fact,
		φ *Expr[Fun2[Set[A], A, Real]],
		partition Fact,
		q *Expr[Nat],
		W *Expr[Set[A]],
		wOpen, wInside Fact,
		J *Expr[Set[openInclusion]],
		finite, jInS, vanishes Fact,
		c *Expr[singularCochain],
		cIn Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		// SubordinatePartition read at a member f of S, one fact per part.
		subordinate := func(b *Argument, f *Expr[openInclusion], inS Fact) []Fact {
			return b.Conjuncts(
				GroupPremises(manifold, open, covering, partition, inS, SubordinatePartition.At(M, U, S, φ, f)),
				"f is the inclusion of its source into U",
				"its source is open",
				"its source lies in U",
				"U off its support is open",
				"its support lies in its source",
				"a point of U where its weight is not zero lies in its support")
		}
		bySource := a.Have(
			"a member of S is determined by its source",
			"injective_on(S, λf:morphism_triple(set(A), bool). f.source)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				f := b.FixAs[openInclusion]("f")
				g := b.FixAs[openInclusion]("g")
				given := b.Conjuncts(
					b.Assume(),
					"f is a member of S",
					"g is a member of S",
					"f and g have one source")
				b.Show(
					"both are the inclusion of that source into U",
					By(given[2], subordinate(b, f, given[0])[0], subordinate(b, g, given[1])[0]))
			}))
		inside := a.Have(
			"a simplex of K inside W ∩ f.source is one inside W",
			"∀f:morphism_triple(set(A), bool). "+
				"    singular_restricted_set(K, W ∩ f.source).simplices(q) ⊆ "+
				"    singular_restricted_set(K, W).simplices(q)",
			Simp(Fwd(singular_set.RestrictedSetDef)),
			BySets())
		value := a.Have(
			"at a simplex the difference is the sum over J of the weighted values, less the value of c",
			"∀σ:((num → real) → A). «difference»(σ) = Σ_{f∈J} «weight»(f, W, c, σ) + -c(σ)",
			Derive(func(b *Argument) {
				b.FixAs[singularSimplex]("σ")
				reals := b.TermAs[module_record.ModuleOps[Real, Real]]("regular_module(real_ring)")
				b.Do(Simp(Fwd(singular_cohomology.CochainFunctionModule), Fwd(function_module.FunctionModuleDef)))
				b.Show(
					"the sum of functions is read pointwise, a finite sum of reals",
					By(
						function_module.FunAddDef,
						function_module.FunNegDef,
						finite,
						module.RegularModuleOn.Read(real_ring.CommRingOn),
						module_record.RegularModuleDef,
						real_ring.RealRingDef,
						set_basic.InUniv.Inst[Real](),
						function_module.ModuleSumApply.At(
							b.TermAs[module_record.RingOps[Real]]("real_ring"),
							reals,
							J,
							b.TermAs[Fun2[openInclusion, singularSimplex, Real]](
								"λf:morphism_triple(set(A), bool). «weight»(f, W, c)"),
							b.TermAs[singularSimplex]("σ")),
						real_sum.RealModuleSum))
			}))
		offW := a.Have(
			"the difference vanishes off the simplices of K inside W",
			"∀σ:((num → real) → A). σ ∉ singular_restricted_set(K, W).simplices(q) ⇒ «difference»(σ) = &0",
			Derive(func(b *Argument) {
				σ := b.FixAs[singularSimplex]("σ")
				off := b.Assume()
				zeros := b.Have(
					"each weighted value vanishes off W",
					"∀f:morphism_triple(set(A), bool). f ∈ J ⇒ «weight»(f, W, c, σ) = &0",
					Derive(func(c *Argument) {
						f := c.FixAs[openInclusion]("f")
						c.Assume()
						notInside := c.Have(
							"σ is no simplex inside W ∩ f.source",
							"¬(σ ∈ singular_restricted_set(K, W ∩ f.source).simplices(q))",
							BySets(off, inside.At(f)))
						c.Show(
							"so the weighted value is zero",
							By(notInside))
					}))
				sumZero := b.Have(
					"so does their sum",
					"Σ_{f∈J} «weight»(f, W, c, σ) = &0",
					By(zeros, real_sum.EqZero))
				cZero := b.Have(
					"and so does c, a cochain of the simplices inside W",
					"c(σ) = &0",
					By(off, cIn, singular_cohomology.ComplexOfDef))
				b.Show(
					"so the difference vanishes there",
					ByArith(value.At(σ), sumZero, cZero))
			}))
		differenceIn := a.Have(
			"so it is a cochain of the simplices inside W",
			"«difference» ∈ «localCochains»(W).terms(q)",
			By(offW, singular_cohomology.ComplexOfDef))
		_, coverDef := a.LetAs[Set[Set[A]]](
			"𝒲",
			"{N:set(A) | "+
				"    N ∈ M.topology ∧ "+
				"    N ⊆ W ∧ "+
				"    (∀f:morphism_triple(set(A), bool). f ∈ J ⇒ N ⊆ f.source ∨ N ∩ «support»(f) = ∅)}")
		coverOpen := a.Have(
			"the members of 𝒲 are open",
			"𝒲 ⊆ M.topology",
			BySets(coverDef))
		coverW := a.Have(
			"every point x of W lies in a member of 𝒲: W cut by the "+
				"sources holding x and the complements of the other supports",
			"W ⊆ ⋃𝒲",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				xIn := b.Assume()
				pieces := b.Have(
					"for each member of J, its source if it holds x, else U off its support, is an open set holding x",
					Statement{
						Binders: "∀f:morphism_triple(set(A), bool).",
						Hypotheses: []string{
							"f ∈ J",
						},
						Conclusion: "COND(x ∈ f.source, f.source, U ∖ «support»(f)) ∈ M.topology ∧ " +
							"x ∈ COND(x ∈ f.source, f.source, U ∖ «support»(f))",
					},
					Derive(func(c *Argument) {
						f := c.FixAs[openInclusion]("f")
						inJ := c.Assume()
						facts := subordinate(c, f, c.Have(
							"f is a member of S",
							"f ∈ S",
							BySets(jInS, inJ)))
						c.Cases(c.TermAs[Bool]("x ∈ f.source"))
						c.When(
							"x lies in the open source",
							func(d *Argument, held Fact) {
								d.Show(
									"the source itself",
									By(held, facts[1]))
							})
						c.Otherwise(
							"x lies in U off the support, which lies in the source",
							func(d *Argument, notHeld Fact) {
								d.Show(
									"U off the support",
									BySets(notHeld, xIn, wInside, facts[3], facts[4]))
							})
					}))
				near := b.TermAs[Set[Set[A]]]("«near»(x)")
				nearFinite := b.Have(
					"the sets cutting out the neighbourhood are finitely many",
					"finite(«near»(x))",
					By(finite, finite_set.FiniteImage, finite_set.FiniteInsert))
				nearSome := b.Have(
					"W is one of them",
					"¬(«near»(x) = ∅)",
					BySets())
				nearMembers := b.Have(
					"each of them is open and holds x",
					"∀V:set(A). V ∈ «near»(x) ⇒ V ∈ M.topology ∧ x ∈ V",
					Derive(func(c *Argument) {
						c.FixAs[Set[A]]("V")
						inNear := c.Assume()
						either := c.Have(
							"V is W or the piece of a member of J",
							"V = W ∨ "+
								"(∃f:morphism_triple(set(A), bool). V = COND(x ∈ f.source, f.source, U ∖ «support»(f)) ∧ f ∈ J)",
							By(inNear, set_basic.InInsert, set_basic.InImage))
						c.Do(either.SplitDisj(
							LeftHolds(
								"V is W",
								Given(func(d *Argument, isW Fact) {
									d.Show(
										"which is open and holds x",
										isW.Rw(),
										By(wOpen, xIn))
								})),
							RightHolds(
								"V is the piece of a member of J",
								Given(func(d *Argument, isPiece Fact) {
									f, at := d.UnpackAs[openInclusion](isPiece, "f")
									facts := d.Conjuncts(
										at,
										"V is the piece of f",
										"f is a member of J")
									d.Show(
										"which is open and holds x",
										facts[0].Rw(),
										By(GroupPremises(facts[1], pieces.At(f))))
								}))))
					}))
				nearSubset := b.Have(
					"they are open",
					"«near»(x) ⊆ M.topology",
					By(nearMembers, set_basic.SubsetDef))
				nearOpen := b.Have(
					"so the neighbourhood they cut out is open",
					"⋂«near»(x) ∈ M.topology",
					By(nearFinite, nearSome, nearSubset, topological_space.IntersOpen.Read(topology).At(near)))
				xInNear := b.Have(
					"and holds x",
					"x ∈ ⋂«near»(x)",
					By(nearMembers, set_basic.InInters))
				nearInside := b.Have(
					"it lies inside W, one of the sets cutting it out",
					"⋂«near»(x) ⊆ W",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						c.FixAs[A]("y")
						everywhere := c.Simplified(c.Assume(), Fwd(set_basic.InInters))
						wIn := c.Have(
							"W is one of the sets cutting out the neighbourhood",
							"W ∈ «near»(x)",
							By(set_basic.InInsert.At(
								c.TermAs[Set[Set[A]]](
									"image(λg:morphism_triple(set(A), bool). COND(x ∈ g.source, g.source, U ∖ «support»(g)), J)"),
								W,
								W)))
						c.Show(
							"so y lies in W",
							By(GroupPremises(wIn, everywhere.At(W))))
					}))
				separated := b.Have(
					"for each member of J it lies inside the source or misses the support",
					"∀f:morphism_triple(set(A), bool). f ∈ J ⇒ ⋂«near»(x) ⊆ f.source ∨ ⋂«near»(x) ∩ «support»(f) = ∅",
					Derive(func(c *Argument) {
						c.FixAs[openInclusion]("f")
						inJ := c.Assume()
						piece := c.TermAs[Set[A]]("COND(x ∈ f.source, f.source, U ∖ «support»(f))")
						isPiece := c.Have(
							"the piece of f is one of the sets cutting out the neighbourhood",
							"COND(x ∈ f.source, f.source, U ∖ «support»(f)) ∈ «near»(x)",
							By(
								inJ,
								set_basic.InInsert.At(
									c.TermAs[Set[Set[A]]](
										"image(λg:morphism_triple(set(A), bool). COND(x ∈ g.source, g.source, U ∖ «support»(g)), J)"),
									W,
									piece),
								set_basic.InImage.At(
									c.TermAs[Fun[openInclusion, Set[A]]](
										"λg:morphism_triple(set(A), bool). COND(x ∈ g.source, g.source, U ∖ «support»(g))"),
									J,
									piece)))
						within := c.Have(
							"so the neighbourhood lies inside it",
							"⋂«near»(x) ⊆ COND(x ∈ f.source, f.source, U ∖ «support»(f))",
							By(isPiece, set_basic.InInters, set_basic.SubsetDef))
						c.Cases(c.TermAs[Bool]("x ∈ f.source"))
						c.When(
							"the piece is the source",
							func(d *Argument, held Fact) {
								d.Show(
									"the neighbourhood lies inside the source",
									By(within, held))
							})
						c.Otherwise(
							"the piece is U off the support",
							func(d *Argument, notHeld Fact) {
								off := d.Have(
									"the neighbourhood lies in U off the support",
									"⋂«near»(x) ⊆ U ∖ «support»(f)",
									By(within, notHeld))
								disjoint := d.Have(
									"a set inside U off the support misses the support",
									"∀X:set(A). X ⊆ U ∖ «support»(f) ⇒ X ∩ «support»(f) = ∅",
									BySets())
								d.Show(
									"so it misses the support",
									By(GroupPremises(off, disjoint.At(d.TermAs[Set[A]]("⋂«near»(x)")))))
							})
					}))
				inCover := b.Have(
					"so it is a member of 𝒲",
					"⋂«near»(x) ∈ 𝒲",
					coverDef.Rw(),
					By(nearOpen, nearInside, separated))
				b.Show(
					"x lies in a member of 𝒲",
					By(xInNear, inCover, set_basic.InUnions))
			}))
		smallZero := a.Have(
			"the difference vanishes on the simplices small for 𝒲",
			Statement{
				Binders: "∀σ:((num → real) → A).",
				Hypotheses: []string{
					"σ ∈ singular_small_set(singular_restricted_set(K, W), 𝒲).simplices(q)",
				},
				Conclusion: "«difference»(σ) = &0",
			},
			Derive(func(b *Argument) {
				σ := b.FixAs[singularSimplex]("σ")
				small := b.Assume()
				_, located := b.ObtainAs[Set[A]](
					"σ is a simplex of K inside W and inside a member N of 𝒲",
					"∃N:set(A). "+
						"    N ∈ 𝒲 ∧ "+
						"    σ ∈ K.simplices(q) ∧ "+
						"    image(σ, euclidean_simplex(q)) ⊆ W ∧ "+
						"    image(σ, euclidean_simplex(q)) ⊆ N",
					By(small, singular_set.SmallSetDef, singular_set.RestrictedSetDef))
				where := b.Conjuncts(
					located,
					"N is a member of 𝒲",
					"σ is a q-simplex of K",
					"σ lies inside W",
					"σ lies inside N")
				member := b.Conjuncts(
					b.Simplified(where[0], Fwd(coverDef)),
					"N is open",
					"N lies inside W",
					"for each member of J, N lies inside its source or misses its support")
				y := b.TermAs[A]("σ(basis_vector(0))")
				vertex := b.Have(
					"so it lies in N and in U",
					"σ(basis_vector(0)) ∈ N ∧ σ(basis_vector(0)) ∈ U",
					BySets(FirstVertexInImage.At(b.TermAs[Nat]("q"), σ), where[2], where[3], wInside))
				termwise := b.Have(
					"each member of J weights c at σ by its weight at the first vertex",
					Statement{
						Binders: "∀f:morphism_triple(set(A), bool).",
						Hypotheses: []string{
							"f ∈ J",
						},
						Conclusion: "«weight»(f, W, c, σ) = c(σ) * φ(f.source, σ(basis_vector(0)))",
					},
					Derive(func(c *Argument) {
						f := c.FixAs[openInclusion]("f")
						inJ := c.Assume()
						c.Cases(c.TermAs[Bool]("N ⊆ f.source"))
						c.When(
							"N lies inside the source, so σ lies inside W ∩ f.source",
							func(d *Argument, within Fact) {
								inside := d.Have(
									"σ is a simplex of K inside W ∩ f.source",
									"σ ∈ singular_restricted_set(K, W ∩ f.source).simplices(q)",
									Simp(Fwd(singular_set.RestrictedSetDef)),
									BySets(where[1], where[2], where[3], within))
								weighted := d.Have(
									"there the weighted cochain is the weight times c",
									"«weight»(f, W, c, σ) = φ(f.source, σ(basis_vector(0))) * c(σ)",
									By(inside))
								d.Show(
									"which is c times the weight",
									ByArith(weighted))
							})
						c.Otherwise(
							"N misses the support, which holds the first vertex wherever the weight is not zero",
							func(d *Argument, outside Fact) {
								facts := subordinate(d, f, d.Have(
									"f is a member of S",
									"f ∈ S",
									BySets(jInS, inJ)))
								apart := d.Have(
									"N misses the support of f",
									"N ∩ «support»(f) = ∅",
									By(GroupPremises(inJ, member[2].At(f)), outside))
								outsideSupport := d.Have(
									"the first vertex lies in N, so off the support",
									"¬(σ(basis_vector(0)) ∈ «support»(f))",
									BySets(vertex, apart))
								zeroWeight := d.Have(
									"so the weight of f vanishes at the first vertex",
									"φ(f.source, σ(basis_vector(0))) = &0",
									By(vertex, outsideSupport, facts[5].At(y)))
								weighted := d.Have(
									"and the weighted cochain vanishes at σ",
									"«weight»(f, W, c, σ) = &0",
									By(zeroWeight, real_ring.MulLeftZero))
								d.Show(
									"both sides are zero",
									ByArith(weighted, zeroWeight))
							})
					}))
				constant := b.Have(
					"K holds the constant q-simplex at the first vertex of σ",
					"normalize_on(euclidean_simplex(q), junk, λt:(num → real). σ(basis_vector(0))) ∈ K.simplices(q)",
					By(GroupPremises(inSingular, where[1], At(ConstantSimplices, T, K, q, q, σ))))
				nonzeroInJ := b.Have(
					"a member of S whose weight is not zero at the first vertex lies in J",
					"∀f:morphism_triple(set(A), bool). f ∈ S ∧ φ(f.source, σ(basis_vector(0))) ≠ &0 ⇒ f ∈ J",
					Derive(func(c *Argument) {
						f := c.FixAs[openInclusion]("f")
						given := c.Conjuncts(
							c.Assume(),
							"f is a member of S",
							"its weight is not zero at the first vertex")
						facts := subordinate(c, f, given[0])
						inSupport := c.Have(
							"the first vertex lies in the support of f",
							"σ(basis_vector(0)) ∈ «support»(f)",
							By(vertex, given[1], facts[5].At(y)))
						inSource := c.Have(
							"so in its source, and in W, as N does",
							"σ(basis_vector(0)) ∈ W ∩ f.source",
							BySets(vertex, member[1], facts[4], inSupport))
						c.Show(
							"off J the weight would vanish at the constant simplex there",
							By(given[0], given[1], inSource, constant, vanishes))
					}))
				sources := b.TermAs[Fun[openInclusion, Set[A]]]("λf:morphism_triple(set(A), bool). f.source")
				weightAt := b.TermAs[Fun[Set[A], Real]]("λV:set(A). φ(V, σ(basis_vector(0)))")
				inU := b.Conjuncts(
					vertex,
					"the first vertex lies in N",
					"it lies in U")
				sourcesOfJ := b.Have(
					"the sources of J are sources of S",
					"image(λf:morphism_triple(set(A), bool). f.source, J) ⊆ "+
						"image(λf:morphism_triple(set(A), bool). f.source, S)",
					BySets(jInS))
				nonzeroSources := b.Have(
					"a source of S whose weight is not zero at the first vertex is the source of a member of J",
					Statement{
						Binders: "∀V:set(A).",
						Hypotheses: []string{
							"V ∈ image(λf:morphism_triple(set(A), bool). f.source, S)",
							"φ(V, σ(basis_vector(0))) ≠ &0",
						},
						Conclusion: "V ∈ image(λf:morphism_triple(set(A), bool). f.source, J)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Set[A]]("V")
						parts := c.Conjuncts(
							c.Assume(),
							"V is the source of a member of S",
							"its weight is not zero at the first vertex")
						g, source := c.UnpackAs[openInclusion](c.Simplified(parts[0], Fwd(set_basic.InImage)), "g")
						sourceParts := c.Conjuncts(
							source,
							"V is the source of g",
							"g is a member of S")
						notZero := c.Have(
							"the weight of g is not zero at the first vertex",
							"φ(g.source, σ(basis_vector(0))) ≠ &0",
							By(sourceParts[0], parts[1]))
						c.Show(
							"g lies in J",
							By(sourceParts[0], GroupPremises(sourceParts[1], notZero, nonzeroInJ.At(g)), set_basic.InImage))
					}))
				injective := b.Have(
					"a member of J is determined by its source, as one of S",
					"injective_on(J, λf:morphism_triple(set(A), bool). f.source)",
					By(GroupPremises(bySource, jInS, functions.InjectiveOnSubset.At(sources, J, S))))
				oneSum := b.Have(
					"the weights of the members of J sum to one at the first vertex",
					"sum(J, λf:morphism_triple(set(A), bool). φ(f.source, σ(basis_vector(0)))) = &1",
					CalcEq(
						Leg(
							b.Term("Σ_{V∈image(λf:morphism_triple(set(A), bool). f.source, J)} φ(V, σ(basis_vector(0)))"),
							"distinct members have distinct sources",
							By(GroupPremises(injective, real_sum.Image.At(J, sources, weightAt)), functions.ComposeApply)),
						FinalLeg(
							"the sources of J hold every source whose weight is "+
								"not zero there, so the partition sums to one over them",
							By(GroupPremises(
								manifold,
								open,
								partition,
								sourcesOfJ,
								inU[1],
								nonzeroSources,
								smooth_manifold.OpenSubmanifoldPartitionSum.At(
									M,
									U,
									b.TermAs[Set[Set[A]]]("image(λf:morphism_triple(set(A), bool). f.source, S)"),
									φ,
									b.TermAs[Set[Set[A]]]("image(λf:morphism_triple(set(A), bool). f.source, J)"),
									y))))))
				sumOfWeighted := b.Have(
					"so the weighted values over J add up to c(σ) times one",
					"Σ_{f∈J} «weight»(f, W, c, σ) = "+
						"sum(J, λf:morphism_triple(set(A), bool). c(σ) * φ(f.source, σ(basis_vector(0))))",
					By(termwise, real_sum.Congruence))
				b.Show(
					"and the difference vanishes at σ",
					ByArith(
						value.At(σ),
						sumOfWeighted,
						oneSum,
						real_sum.ScalarLeft.At(
							b.TermAs[Real]("c(σ)"),
							b.TermAs[Fun[openInclusion, Real]](
								"λf:morphism_triple(set(A), bool). φ(f.source, σ(basis_vector(0)))"),
							J)))
			}))
		a.Show(
			"so the difference is locally zero, for the cover 𝒲",
			By(
				differenceIn,
				coverOpen,
				coverW,
				smallZero,
				At(singular_local_cochain.LocallyZeroIff, T, K, W, q, a.TermAs[singularCochain]("«difference»"))))
	}),
})}

// WeightVanishesAtConstantSimplex — on a manifold, if weighting by ψ at the
// first vertex sends every cochain of K inside W ∩ V to a cochain whose class
// over the open set W is zero, then ψ vanishes at each point y of W ∩ V
// carrying a constant q-simplex of K. The indicator trick: the indicator
// cochain of the constant simplex at y is a cochain inside W ∩ V, so its
// weighting is locally zero over W and vanishes on the simplices small for an
// open cover of W; the constant simplex is one of them, its image the point y,
// and there the weighted indicator is ψ(y).
var WeightVanishesAtConstantSimplex = weightVanishesAtConstantSimplexThm{family.Add(registry.ProofEntry{
	Name: "WeightVanishesAtConstantSimplex",
	Key:  "prop_346b07e97bd243ff",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀W V:set(A). " +
			"∀ψ:(A → real). " +
			"∀q:num. " +
			"∀y:A.",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"W ∈ M.topology",
			"∀c:(((num → real) → A) → real). " +
				"    c ∈ «localCochains»(W ∩ V).terms(q) ⇒ " +
				"    «localClass»(W, q, «scaledBy»(q, c)) = «localQuotient»(W).zero",
			"y ∈ W ∩ V",
			"normalize_on(euclidean_simplex(q), junk, λt:(num → real). y) ∈ K.simplices(q)",
		},
		Conclusion: "ψ(y) = &0",
		Abbrev: Abbrev{
			{Name: "indicator", Text: "λτ:((num → real) → A). " +
				"    COND(τ = normalize_on(euclidean_simplex(q), junk, λt:(num → real). y), &1, &0)"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
		W *Expr[Set[A]],
		open Fact,
		V *Expr[Set[A]],
		ψ *Arrow[A, Real],
		q *Expr[Nat],
		zero Fact,
		y *Expr[A],
		inMeet, constantIn Fact,
	) {
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		constant := a.TermAs[singularSimplex](
			"normalize_on(euclidean_simplex(q), junk, λt:(num → real). y)")
		value := a.Have(
			"the constant simplex takes the value y on Δ^q",
			Statement{
				Binders:    "∀t:(num → real).",
				Hypotheses: []string{"t ∈ euclidean_simplex(q)"},
				Conclusion: "normalize_on(euclidean_simplex(q), junk, λt:(num → real). y, t) = y",
			},
			By(functions.NormalizeOnIn))
		atVertex := a.Have(
			"in particular at e₀",
			"normalize_on(euclidean_simplex(q), junk, λt:(num → real). y, basis_vector(0)) = y",
			By(value, euclidean_simplex.VertexInSimplex.At(q, a.TermAs[Nat]("0")), nat_order.ZeroLessEq.At(q)))
		image := a.Have(
			"its image is y alone",
			"image(normalize_on(euclidean_simplex(q), junk, λt:(num → real). y), euclidean_simplex(q)) ⊆ {y}",
			Simp(Fwd(set_basic.SubsetDef), Fwd(set_basic.InImage), Fwd(set_basic.InSing)),
			By(value))
		inside := a.Have(
			"so it is a simplex of K inside W ∩ V",
			"normalize_on(euclidean_simplex(q), junk, λt:(num → real). y) ∈ "+
				"singular_restricted_set(K, W ∩ V).simplices(q)",
			Simp(Fwd(singular_set.RestrictedSetDef)),
			BySets(inMeet, constantIn, image))
		indicator := a.TermAs[singularCochain]("«indicator»")
		indicatorIn := a.Have(
			"the indicator of the constant simplex is a cochain over W ∩ V",
			"«indicator» ∈ «localCochains»(W ∩ V).terms(q)",
			Simp(Fwd(singular_cohomology.ComplexOfDef)),
			By(inside))
		weightedIn := a.Have(
			"weighted, it is a cochain over W, zero off the simplices inside W ∩ V",
			"«scaledBy»(q, «indicator») ∈ «localCochains»(W).terms(q)",
			Simp(Fwd(singular_cohomology.ComplexOfDef), Fwd(singular_set.RestrictedSetDef)),
			BySets())
		kernel := a.Conjuncts(
			GroupPremises(
				a.Simplified(GroupPremises(
					topology, inSingular, open, singular_local_cochain.LocallyZeroSubcomplex.At(T, K, W))),
				cochain_complex.QuotientCochainComplex.At[Real, singularCochain, singularCochain](
					a.TermAs[module_record.RingOps[Real]]("real_ring"),
					a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(W)"),
					a.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(M.topology, K, W)"))),
			"the quotient over W is a complex",
			"taking classes is a cochain map",
			"every element is a class",
			"the cochains whose class is zero are the locally zero ones",
			"cochain maps pass to the quotients")
		inKernel := a.Have(
			"so the weighted indicator lies in the kernel of taking classes over W",
			"«scaledBy»(q, «indicator») ∈ "+
				"group_kernel(«localQuotient»(W).zero, «localCochains»(W).terms(q), «localClass»(W, q))",
			Simp(Fwd(group_homomorphism.GroupKernelDef)),
			By(weightedIn, GroupPremises(indicatorIn, zero.At(indicator))))
		locally := a.Have(
			"which is the locally zero cochains over W",
			"«scaledBy»(q, «indicator») ∈ singular_local_zero(M.topology, K, W, q)",
			By(inKernel, kernel[3].At(q)))
		opened := a.Conjuncts(
			a.Simplified(locally, Fwd(singular_local_cochain.LocallyZeroIff)),
			"it is a cochain over W",
			"it vanishes on the simplices small for an open cover of W")
		_, cover := a.UnpackAs[Set[Set[A]]](opened[1], "𝒰")
		coverParts := a.Conjuncts(
			cover,
			"𝒰 is open",
			"𝒰 covers W",
			"the weighted indicator vanishes on the 𝒰-small simplices")
		small := a.Have(
			"the constant simplex is small for 𝒰, its image y lying in a member of 𝒰",
			"normalize_on(euclidean_simplex(q), junk, λt:(num → real). y) ∈ "+
				"singular_small_set(singular_restricted_set(K, W), 𝒰).simplices(q)",
			Simp(Fwd(singular_set.SmallSetDef), Fwd(singular_set.RestrictedSetDef)),
			BySets(inMeet, constantIn, image, coverParts[1]))
		a.Show(
			"at the constant simplex the weighted indicator is ψ(y)",
			By(inside, atVertex, small, coverParts[2].At(constant), real_ring.MulRightId))
	}),
})}

// CutOffPartitionOperators — on a manifold, for K a simplicial subset of the
// singular set, a covering family S of an open set U and a locally finite
// partition of unity φ on the open submanifold U indexed by its sources,
// weighting the classes of the local cochain quotients by φ at the first
// vertex of each simplex gives partition operators for S. Each cut-off is the
// class of a weighted cochain (WeightedCochains, QuotientDegreeMap), so it is
// linear and commutes with restriction; near a point only the finitely many
// members whose support meets a neighbourhood weigh anything; and an operator
// vanishing over W makes its weight vanish at the constant simplices of K in
// W, so the cut-offs of the members of a finite J sum to the class
// (PartitionCochainSum).
var CutOffPartitionOperators = cutOffPartitionOperatorsThm{family.Add(registry.ProofEntry{
	Name: "CutOffPartitionOperators",
	Key:  "prop_c52f519a4901b559",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀U:set(A). " +
			"∀S:set(morphism_triple(set(A), bool)). " +
			"∀φ:(set(A) → A → real). " +
			"∀q:num.",
		Hypotheses: []string{
			"simplicial_subset(singular_set(M.topology), K)",
			"U ∈ M.topology",
			"S ∈ open_site_coverage(M.topology, U)",
			"manifold_locally_finite_partition(open_submanifold(M, U), " +
				"    image(λf:morphism_triple(set(A), bool). f.source, S), " +
				"    φ)",
		},
		Conclusion: "open_partition_operators(real_ring, " +
			"    M.topology, " +
			"    «quotientTerm»(q), " +
			"    «quotientRestrict»(q), " +
			"    U, " +
			"    S, " +
			"    «cutOff»(φ, q))",
		Abbrev: Abbrev{
			{Name: "cutOff", Text: "λφ:(set(A) → A → real). " +
				"λq:num. " +
				"λf:morphism_triple(set(A), bool). " +
				"λW:set(A). " +
				"    quotient_complex_map(«localCochains»(W), " +
				"        singular_local_zero(M.topology, K, W), " +
				"        λm:num. λc:(((num → real) → A) → real). λσ:((num → real) → A). " +
				"            COND(σ ∈ singular_restricted_set(K, W ∩ f.source).simplices(m), " +
				"                φ(f.source, σ(basis_vector(0))) * c(σ), " +
				"                &0), " +
				"        q)"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
		U *Expr[Set[A]],
		open Fact,
		S *Expr[Set[openInclusion]],
		covering Fact,
		φ *Expr[Fun2[Set[A], A, Real]],
		partition Fact,
		q *Expr[Nat],
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		parts := a.Conjuncts(
			open_site.OpenSiteParts.At(T),
			"the objects of the open site are the open sets",
			"a morphism runs from its source to its target",
			"the morphisms are the inclusions of open sets")
		nested := a.Have(
			"an inclusion of open sets is a morphism of the open site",
			Statement{
				Binders:    "∀V W:set(A).",
				Hypotheses: []string{"V ∈ M.topology", "W ∈ M.topology", "V ⊆ W"},
				Conclusion: "mk_morphism(V, W, ⊤) ∈ open_site(M.topology).morphisms",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("V")
				b.FixAs[Set[A]]("W")
				given := b.Conjuncts(
					b.Assume(),
					"V is open",
					"W is open",
					"V lies inside W")
				b.Show(
					"its ends are open and nested, and it is the inclusion of its source in its target",
					By(given[0], given[1], given[2], parts[2].At(b.TermAs[openInclusion]("mk_morphism(V, W, ⊤)"))))
			}))
		quotients := a.Conjuncts(
			GroupPremises(topology, inSingular, singular_local_cochain.LocalQuotientComplex.At(T, K)),
			"over an open set the local quotient is a cochain complex the classes "+
				"map onto, and maps keeping the locally zero cochains pass to it",
			"restricting a class along an inclusion gives the class of the restriction")
		cochains := a.Conjuncts(
			GroupPremises(inSingular, singular_local_cochain.LocalCochainPresheaf.At(T, K)),
			"in each degree the local cochains are a presheaf of modules",
			"restriction along an inclusion is a cochain map keeping the locally zero cochains")
		// SubordinatePartition read at a member f of S, one fact per part.
		subordinate := func(b *Argument, f *Expr[openInclusion], inS Fact) []Fact {
			return b.Conjuncts(
				GroupPremises(manifold, open, covering, partition, inS, SubordinatePartition.At(M, U, S, φ, f)),
				"f is the inclusion of its source into U",
				"its source is open",
				"its source lies in U",
				"U off its support is open",
				"its support lies in its source",
				"a point of U where its weight is not zero lies in its support")
		}
		cutting := a.Have(
			"the cut-off of a member f over W is linear, and takes the class of c to the class of c weighted",
			Statement{
				Binders: "∀f:morphism_triple(set(A), bool). ∀W:set(A).",
				Hypotheses: []string{
					"f ∈ S",
					"W ∈ M.topology",
					"W ⊆ U",
				},
				Conclusion: "W ∩ f.source ∈ M.topology ∧ " +
					"module_homomorphism(real_ring, " +
					"    «quotientTerm»(q, W ∩ f.source), " +
					"    «quotientTerm»(q, W), " +
					"    «cutOff»(φ, q, f, W)) ∧ " +
					"(∀c:(((num → real) → A) → real). " +
					"    c ∈ «localCochains»(W ∩ f.source).terms(q) ⇒ " +
					"    «weight»(f, W, c) ∈ «localCochains»(W).terms(q) ∧ " +
					"    «cutOff»(φ, q, f, W, «localClass»(W ∩ f.source, q, c)) = " +
					"    «localClass»(W, q, «weight»(f, W, c)))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[openInclusion]("f")
				W := b.FixAs[Set[A]]("W")
				given := b.Conjuncts(
					b.Assume(),
					"f is a member of S",
					"W is open",
					"W lies inside U")
				facts := subordinate(b, f, given[0])
				source := b.TermAs[Set[A]]("f.source")
				meet := b.TermAs[Set[A]]("W ∩ f.source")
				meetOpen := b.Have(
					"W ∩ f.source is open",
					"W ∩ f.source ∈ M.topology",
					By(given[1], facts[1], topological_space.InterOpen.Read(topology)))
				outside := b.TermAs[Set[A]]("U ∖ «support»(f)")
				covered := b.Have(
					"W lies in the source together with U off the support",
					"W ⊆ f.source ∪ (U ∖ «support»(f))",
					BySets(given[2], facts[4]))
				zeroOff := b.Have(
					"off the support the weight of f vanishes",
					"∀x:A. x ∈ U ∖ «support»(f) ⇒ φ(f.source, x) = &0",
					By(facts[5], set_basic.InDiff))
				weighted := b.Conjuncts(
					GroupPremises(
						facts[3],
						covered,
						zeroOff,
						At(WeightedCochains, T, K, source, W, outside, b.TermAs[Fun[A, Real]]("φ(f.source)"))),
					"in each degree the weighting is linear",
					"it keeps the locally zero cochains")
				subSource := b.Conjuncts(
					b.Unfolded(
						GroupPremises(
							topology, inSingular, meetOpen, singular_local_cochain.LocallyZeroSubcomplex.At(T, K, meet)),
						cochain_complex.CochainSubcomplexDef),
					"cochains on W ∩ f.source form a complex",
					"the locally zero cochains there form submodules",
					"the coboundary preserves them")
				subTarget := b.Conjuncts(
					b.Unfolded(
						GroupPremises(
							topology, inSingular, given[1], singular_local_cochain.LocallyZeroSubcomplex.At(T, K, W)),
						cochain_complex.CochainSubcomplexDef),
					"cochains on W form a complex",
					"the locally zero cochains there form submodules",
					"the coboundary preserves them")
				induced := b.Conjuncts(
					GroupPremises(
						subSource[1],
						subTarget[1],
						weighted[0],
						weighted[1],
						cochain_complex.QuotientDegreeMap.At(
							realRing,
							b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(W ∩ f.source)"),
							b.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(M.topology, K, W ∩ f.source)"),
							b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«localCochains»(W)"),
							b.TermAs[Fun2[Nat, singularCochain, Bool]]("singular_local_zero(M.topology, K, W)"),
							b.TermAs[Fun2[Nat, singularCochain, singularCochain]](
								"λm:num. λc:(((num → real) → A) → real). λσ:((num → real) → A). "+
									"    COND(σ ∈ singular_restricted_set(K, W ∩ f.source).simplices(m), "+
									"        φ(f.source, σ(basis_vector(0))) * c(σ), "+
									"        &0)"),
							q)),
					"the cut-off is linear in degree q",
					"it takes the class of c to the class of c weighted")
				b.Show(
					"the weighting passes to the classes",
					By(
						meetOpen,
						induced[0],
						induced[1],
						chain_complex.ComplexModuleDef,
						module_homomorphism.HomIn.Read(b.Simplified(weighted[0].At(q)))))
			}))
		natural := a.Have(
			"restricting a cut-off class is cutting off its restriction",
			Statement{
				Binders: "∀f:morphism_triple(set(A), bool). " +
					"∀W W':set(A). " +
					"∀s:(num → set(((num → real) → A) → real)).",
				Hypotheses: []string{
					"f ∈ S",
					"W ∈ M.topology",
					"W' ∈ M.topology",
					"W' ⊆ W",
					"W ⊆ U",
					"s ∈ «quotientTerm»(q, W ∩ f.source).carrier",
				},
				Conclusion: "«quotientRestrict»(q, mk_morphism(W', W, ⊤), «cutOff»(φ, q, f, W, s)) = " +
					"«cutOff»(φ, q, f, W', «quotientRestrict»(q, mk_morphism(W' ∩ f.source, W ∩ f.source, ⊤), s))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[openInclusion]("f")
				W := b.FixAs[Set[A]]("W")
				WPrime := b.FixAs[Set[A]]("W'")
				s := b.FixAs[cochainCosets]("s")
				given := b.Conjuncts(
					b.Assume(),
					"f is a member of S",
					"W is open",
					"W' is open",
					"W' lies inside W",
					"W lies inside U",
					"s is an element of the quotient over W ∩ f.source")
				insideU := b.Have(
					"W' lies inside U",
					"W' ⊆ U",
					BySets(given[3], given[4]))
				onW := b.Conjuncts(
					GroupPremises(given[0], given[1], given[4], cutting.At(f, W)),
					"W ∩ f.source is open",
					"the cut-off over W is linear",
					"it takes classes to classes of weighted cochains")
				onWPrime := b.Conjuncts(
					GroupPremises(given[0], given[2], insideU, cutting.At(f, WPrime)),
					"W' ∩ f.source is open",
					"the cut-off over W' is linear",
					"it takes classes to classes of weighted cochains")
				cochain, represented := b.ObtainAs[singularCochain](
					"s is the class of a cochain c over W ∩ f.source",
					"∃c:(((num → real) → A) → real). "+
						"    c ∈ «localCochains»(W ∩ f.source).terms(q) ∧ s = «localClass»(W ∩ f.source, q, c)",
					By(GroupPremises(
						manifold,
						inSingular,
						onW[0],
						b.Simplified(given[5], Fwd(chain_complex.ComplexModuleDef)),
						At(LocalQuotientClass, M, K, b.TermAs[Set[A]]("W ∩ f.source"), q, s))))
				inMeet := b.Conjuncts(
					represented,
					"c is a cochain over W ∩ f.source",
					"s is its class")
				outer := b.TermAs[openInclusion]("mk_morphism(W', W, ⊤)")
				inner := b.TermAs[openInclusion]("mk_morphism(W' ∩ f.source, W ∩ f.source, ⊤)")
				inclusions := b.Have(
					"W' sits inside W, and W' ∩ f.source inside W ∩ f.source, as open sets",
					"mk_morphism(W', W, ⊤) ∈ open_site(M.topology).morphisms ∧ "+
						"mk_morphism(W' ∩ f.source, W ∩ f.source, ⊤) ∈ open_site(M.topology).morphisms",
					By(
						nested.At(WPrime, W),
						nested.At(b.TermAs[Set[A]]("W' ∩ f.source"), b.TermAs[Set[A]]("W ∩ f.source")),
						given[1],
						given[2],
						given[3],
						onW[0],
						onWPrime[0],
						b.Have(
							"W' ∩ f.source lies inside W ∩ f.source",
							"W' ∩ f.source ⊆ W ∩ f.source",
							BySets(given[3]))))
				restricted := b.Have(
					"c restricted to W' ∩ f.source is a cochain there",
					"singular_cochain_restriction(singular_restricted_set(K, W' ∩ f.source), q, c) ∈ "+
						"«localCochains»(W' ∩ f.source).terms(q)",
					By(
						inMeet[0],
						cochain_complex.CochainMapIn.Read(
							b.Conjuncts(
								GroupPremises(inclusions, cochains[1].At(inner)),
								"restriction along the inclusion is a cochain map",
								"keeping the locally zero cochains")[0]).At(q, cochain)))
				weightedIn := b.Conjuncts(
					GroupPremises(inMeet[0], onW[2].At(cochain)),
					"c weighted over W is a cochain over W",
					"the cut-off of its class is the class of c weighted")
				restrictedTerm := b.TermAs[singularCochain](
					"singular_cochain_restriction(singular_restricted_set(K, W' ∩ f.source), q, c)")
				weightedPrime := b.Conjuncts(
					GroupPremises(restricted, onWPrime[2].At(restrictedTerm)),
					"the restriction weighted over W' is a cochain over W'",
					"the cut-off of its class is the class of the restriction weighted")
				pointwise := b.Have(
					"restricting c weighted over W to W' is weighting its restriction over W'",
					"singular_cochain_restriction(singular_restricted_set(K, W'), q, «weight»(f, W, c)) = "+
						"«weight»(f, W', singular_cochain_restriction(singular_restricted_set(K, W' ∩ f.source), q, c))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[singularSimplex]("σ")
						c.Do(Simp(Fwd(singular_cohomology.RestrictionDef), Fwd(functions.NormalizeOnDef)))
						c.Cases(c.TermAs[Bool]("σ ∈ singular_restricted_set(K, W' ∩ f.source).simplices(q)"))
						c.When(
							"a simplex inside W' ∩ f.source lies inside W' and inside W ∩ f.source",
							func(d *Argument, in Fact) {
								both := d.Have(
									"σ lies inside W' and inside W ∩ f.source",
									"σ ∈ singular_restricted_set(K, W').simplices(q) ∧ "+
										"σ ∈ singular_restricted_set(K, W ∩ f.source).simplices(q)",
									Simp(Fwd(singular_set.RestrictedSetDef)),
									BySets(in, given[3]))
								d.Show(
									"both sides are the weight times c(σ)",
									By(in, both))
							})
						c.Otherwise(
							"a simplex not inside W' ∩ f.source is not inside both W' and W ∩ f.source",
							func(d *Argument, off Fact) {
								notBoth := d.Have(
									"σ does not lie inside both",
									"¬(σ ∈ singular_restricted_set(K, W').simplices(q) ∧ "+
										"    σ ∈ singular_restricted_set(K, W ∩ f.source).simplices(q))",
									Simp(Fwd(singular_set.RestrictedSetDef)),
									BySets(off))
								d.Show(
									"both sides are zero",
									By(off, notBoth))
							})
					}))
				weightedTerm := b.TermAs[singularCochain]("«weight»(f, W, c)")
				b.Show(
					"both ways round s goes to the class over W' of c restricted and weighted",
					CalcEq(
						Leg(
							b.Term("«quotientRestrict»(q, mk_morphism(W', W, ⊤), «localClass»(W, q, «weight»(f, W, c)))"),
							"s is the class of c, cut off to the class of c weighted",
							By(inMeet[1], weightedIn[1])),
						Leg(
							b.Term(
								"«localClass»(W', "+
									"    q, "+
									"    singular_cochain_restriction(singular_restricted_set(K, W'), q, «weight»(f, W, c)))"),
							"restricting a class is the class of the restriction",
							By(inclusions, weightedIn[0], quotients[1].At(outer, q, weightedTerm))),
						Leg(
							b.Term("«localClass»(W', "+
								"    q, "+
								"    «weight»(f, "+
								"        W', "+
								"        singular_cochain_restriction(singular_restricted_set(K, W' ∩ f.source), q, c)))"),
							"restricting c weighted is weighting c restricted",
							By(pointwise)),
						Leg(
							b.Term("«cutOff»(φ, "+
								"    q, "+
								"    f, "+
								"    W', "+
								"    «localClass»(W' ∩ f.source, "+
								"        q, "+
								"        singular_cochain_restriction(singular_restricted_set(K, W' ∩ f.source), q, c)))"),
							"the cut-off over W' of the class of the restriction",
							By(weightedPrime[1])),
						FinalLeg(
							"is that of the restriction of s",
							By(inclusions, inMeet[0], inMeet[1], quotients[1].At(inner, q, cochain)))))
			}))
		localFinite := a.Have(
			"near each point of U only the members whose support meets a neighbourhood cut off anything",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ U"},
				Conclusion: "∃W:set(A). ∃J:set(morphism_triple(set(A), bool)). " +
					"    W ∈ M.topology ∧ " +
					"    x ∈ W ∧ " +
					"    W ⊆ U ∧ " +
					"    finite(J) ∧ " +
					"    J ⊆ S ∧ " +
					"    (∀f:morphism_triple(set(A), bool). ∀W':set(A). ∀s:(num → set(((num → real) → A) → real)). " +
					"        f ∈ S ∧ " +
					"        ¬(f ∈ J) ∧ " +
					"        W' ∈ M.topology ∧ " +
					"        W' ⊆ W ∧ " +
					"        s ∈ «quotientTerm»(q, W' ∩ f.source).carrier ⇒ " +
					"        «cutOff»(φ, q, f, W', s) = «quotientTerm»(q, W').zero)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inU := b.Assume()
				weights := b.Conjuncts(
					b.Simplified(
						b.Unfolded(partition, smooth_manifold.LocallyFinitePartitionDef),
						Fwd(smooth_manifold.OpenSubmanifoldDef)),
					"the open submanifold U is a smooth manifold",
					"the sources of S are open in U",
					"each weight is smooth, nonnegative and supported in its source",
					"the supports are locally finite",
					"the weights sum to one")
				point := b.Have(
					"x is a point of the subspace U",
					"x ∈ ⋃subtopology(M.topology, U)",
					By(Normalized, inU, open, topological_space.SubtopologySpaceOfOpen.At(T, U)))
				_, around := b.ObtainAs[Set[A]](
					"x has a neighbourhood O, open in U, that meets the supports of finitely many sources",
					"∃O:set(A). "+
						"    O ∈ subtopology(M.topology, U) ∧ "+
						"    x ∈ O ∧ "+
						"    finite({V:set(A) | "+
						"            V ∈ image(λf:morphism_triple(set(A), bool). f.source, S) ∧ "+
						"            ¬(function_support(subtopology(M.topology, U), &0, φ(V)) ∩ O = ∅)})",
					By(GroupPremises(point, weights[3].At(x))))
				near := b.Conjuncts(
					around,
					"O is open in U",
					"O holds x",
					"O meets the supports of finitely many sources")
				openO := b.Have(
					"O is open, U being open, and lies inside U",
					"O ∈ M.topology ∧ O ⊆ U",
					By(open, near[0], topological_space.OpenInOpenSubtopology.Read(topology)))
				meeting := b.TermAs[Set[openInclusion]](
					"{f:morphism_triple(set(A), bool) | f ∈ S ∧ ¬(«support»(f) ∩ O = ∅)}")
				byInclusions := b.Have(
					"the members whose support meets O are the inclusions into U of those sources",
					"{f:morphism_triple(set(A), bool) | f ∈ S ∧ ¬(«support»(f) ∩ O = ∅)} ⊆ "+
						"image(λV:set(A). mk_morphism(V, U, ⊤), "+
						"    {V:set(A) | "+
						"        V ∈ image(λf:morphism_triple(set(A), bool). f.source, S) ∧ "+
						"        ¬(function_support(subtopology(M.topology, U), &0, φ(V)) ∩ O = ∅)})",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						f := c.FixAs[openInclusion]("f")
						given := c.Conjuncts(
							c.Assume(),
							"f is a member of S",
							"its support meets O")
						facts := subordinate(c, f, given[0])
						source := c.TermAs[Set[A]]("f.source")
						sourceIn := c.Have(
							"its source is a source of S",
							"f.source ∈ image(λf:morphism_triple(set(A), bool). f.source, S)",
							By(
								given[0],
								set_basic.InImage.At(
									c.TermAs[Fun[openInclusion, Set[A]]]("λf:morphism_triple(set(A), bool). f.source"), S, source)))
						c.Show(
							"f is the inclusion of its source, a source of S whose support meets O",
							By(
								given[1],
								facts[0],
								sourceIn,
								set_basic.InImage.At(
									c.TermAs[Fun[Set[A], openInclusion]]("λV:set(A). mk_morphism(V, U, ⊤)"),
									c.TermAs[Set[Set[A]]]("{V:set(A) | "+
										"    V ∈ image(λf:morphism_triple(set(A), bool). f.source, S) ∧ "+
										"    ¬(function_support(subtopology(M.topology, U), &0, φ(V)) ∩ O = ∅)}"),
									f)))
					}))
				finiteMeeting := b.Have(
					"so they are finitely many",
					"finite({f:morphism_triple(set(A), bool) | f ∈ S ∧ ¬(«support»(f) ∩ O = ∅)})",
					By(near[2], byInclusions, finite_set.FiniteImage, finite_set.FiniteSubset))
				b.Take(b.TermAs[Set[A]]("O"))
				b.Take(meeting)
				vanish := b.Have(
					"off them the cut-offs over open sets inside O vanish",
					Statement{
						Binders: "∀f:morphism_triple(set(A), bool). " +
							"∀W':set(A). " +
							"∀s:(num → set(((num → real) → A) → real)).",
						Hypotheses: []string{
							"f ∈ S",
							"¬(f ∈ {f:morphism_triple(set(A), bool) | f ∈ S ∧ ¬(«support»(f) ∩ O = ∅)})",
							"W' ∈ M.topology",
							"W' ⊆ O",
							"s ∈ «quotientTerm»(q, W' ∩ f.source).carrier",
						},
						Conclusion: "«cutOff»(φ, q, f, W', s) = «quotientTerm»(q, W').zero",
					},
					Derive(func(c *Argument) {
						f := c.FixAs[openInclusion]("f")
						WPrime := c.FixAs[Set[A]]("W'")
						s := c.FixAs[cochainCosets]("s")
						given := c.Conjuncts(
							c.Assume(),
							"f is a member of S",
							"its support misses O",
							"W' is open",
							"W' lies inside O",
							"s is an element of the quotient over W' ∩ f.source")
						facts := subordinate(c, f, given[0])
						insideU := c.Have(
							"W' lies inside U",
							"W' ⊆ U",
							BySets(given[3], openO))
						onWPrime := c.Conjuncts(
							GroupPremises(given[0], given[2], insideU, cutting.At(f, WPrime)),
							"W' ∩ f.source is open",
							"the cut-off over W' is linear",
							"it takes classes to classes of weighted cochains")
						cochain, represented := c.ObtainAs[singularCochain](
							"s is the class of a cochain c over W' ∩ f.source",
							"∃c:(((num → real) → A) → real). "+
								"    c ∈ «localCochains»(W' ∩ f.source).terms(q) ∧ s = «localClass»(W' ∩ f.source, q, c)",
							By(GroupPremises(
								manifold,
								inSingular,
								onWPrime[0],
								c.Simplified(given[4], Fwd(chain_complex.ComplexModuleDef)),
								At(LocalQuotientClass, M, K, c.TermAs[Set[A]]("W' ∩ f.source"), q, s))))
						inMeet := c.Conjuncts(
							represented,
							"c is a cochain over W' ∩ f.source",
							"s is its class")
						apart := c.Have(
							"the support of f misses O",
							"«support»(f) ∩ O = ∅",
							By(given[0], given[1]))
						weightedZero := c.Have(
							"c weighted over W' is zero, the first vertex of "+
								"each simplex inside W' lying in O, off the support",
							"«weight»(f, W', c) = (λσ:((num → real) → A). &0)",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[singularSimplex]("σ")
								d.Cases(d.TermAs[Bool]("σ ∈ singular_restricted_set(K, W' ∩ f.source).simplices(q)"))
								d.Otherwise(
									"off W' ∩ f.source the weighted cochain is zero",
									func(e *Argument, off Fact) {
										e.Show(
											"by its definition",
											By(off))
									})
								d.When(
									"inside W' ∩ f.source the first vertex lies in O, where the weight vanishes",
									func(e *Argument, in Fact) {
										within := e.Have(
											"σ lies inside W' ∩ f.source",
											"image(σ, euclidean_simplex(q)) ⊆ W' ∩ f.source",
											By(in, singular_set.RestrictedSetDef))
										imaged := e.Have(
											"so its first vertex lies in W' ∩ f.source",
											"σ(basis_vector(0)) ∈ W' ∩ f.source",
											BySets(within, FirstVertexInImage.At(e.TermAs[Nat]("q"), e.TermAs[singularSimplex]("σ"))))
										outside := e.Have(
											"so it lies in O and in U, off the support",
											"σ(basis_vector(0)) ∈ U ∧ ¬(σ(basis_vector(0)) ∈ «support»(f))",
											BySets(imaged, given[3], openO, apart))
										zeroWeight := e.Have(
											"the weight of f vanishes there",
											"φ(f.source, σ(basis_vector(0))) = &0",
											By(outside, facts[5].At(e.TermAs[A]("σ(basis_vector(0))"))))
										e.Show(
											"so the weighted cochain vanishes at σ",
											By(in, zeroWeight, real_ring.MulLeftZero))
									})
							}))
						c.Show(
							"the cut-off of s is the class of the zero cochain",
							By(
								inMeet[1],
								GroupPremises(inMeet[0], onWPrime[2].At(cochain)),
								weightedZero,
								chain_complex.ComplexModuleDef,
								GroupPremises(manifold, inSingular, given[2], At(LocalZeroClass, M, K, WPrime, q))))
					}))
				amongS := b.Have(
					"they are members of S",
					"{f:morphism_triple(set(A), bool) | f ∈ S ∧ ¬(«support»(f) ∩ O = ∅)} ⊆ S",
					BySets())
				b.Show(
					"O and the members whose support meets it",
					By(openO, near[1], finiteMeeting, amongS, vanish))
			}))
		sums := a.Have(
			"over a finite J off which the cut-offs vanish, the cut-off restrictions of a class sum to it",
			Statement{
				Binders: "∀W:set(A). " +
					"∀J:set(morphism_triple(set(A), bool)). " +
					"∀s:(num → set(((num → real) → A) → real)).",
				Hypotheses: []string{
					"W ∈ M.topology",
					"W ⊆ U",
					"finite(J)",
					"J ⊆ S",
					"∀f:morphism_triple(set(A), bool). ∀W':set(A). ∀t:(num → set(((num → real) → A) → real)). " +
						"    f ∈ S ∧ " +
						"    ¬(f ∈ J) ∧ " +
						"    W' ∈ M.topology ∧ " +
						"    W' ⊆ W ∧ " +
						"    t ∈ «quotientTerm»(q, W' ∩ f.source).carrier ⇒ " +
						"    «cutOff»(φ, q, f, W', t) = «quotientTerm»(q, W').zero",
					"s ∈ «quotientTerm»(q, W).carrier",
				},
				Conclusion: "module_sum(«quotientTerm»(q, W).add, " +
					"    «quotientTerm»(q, W).zero, " +
					"    J, " +
					"    λf:morphism_triple(set(A), bool). " +
					"        «cutOff»(φ, q, f, W, «quotientRestrict»(q, mk_morphism(W ∩ f.source, W, ⊤), s))) = " +
					"s",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Set[A]]("W")
				J := b.FixAs[Set[openInclusion]]("J")
				s := b.FixAs[cochainCosets]("s")
				given := b.Conjuncts(
					b.Assume(),
					"W is open",
					"W lies inside U",
					"J is finite",
					"J lies in S",
					"off J the cut-offs over open sets inside W vanish",
					"s is an element of the quotient over W")
				onW := b.Conjuncts(
					GroupPremises(
						topology, inSingular, given[0], singular_local_cochain.LocalQuotientCochainComplex.At(T, K, W)),
					"the local quotient over W is a cochain complex",
					"taking classes is a cochain map onto it")
				cochain, represented := b.ObtainAs[singularCochain](
					"s is the class of a cochain c over W",
					"∃c:(((num → real) → A) → real). c ∈ «localCochains»(W).terms(q) ∧ s = «localClass»(W, q, c)",
					By(GroupPremises(
						manifold,
						inSingular,
						given[0],
						b.Simplified(given[5], Fwd(chain_complex.ComplexModuleDef)),
						At(LocalQuotientClass, M, K, W, q, s))))
				inW := b.Conjuncts(
					represented,
					"c is a cochain over W",
					"s is its class")
				termwise := b.Have(
					"each cut-off restriction of s is the class of c weighted",
					Statement{
						Binders: "∀f:morphism_triple(set(A), bool).",
						Hypotheses: []string{
							"f ∈ J",
						},
						Conclusion: "«weight»(f, W, c) ∈ «localCochains»(W).terms(q) ∧ " +
							"«cutOff»(φ, q, f, W, «quotientRestrict»(q, mk_morphism(W ∩ f.source, W, ⊤), s)) = " +
							"«localClass»(W, q, «weight»(f, W, c))",
					},
					Derive(func(c *Argument) {
						f := c.FixAs[openInclusion]("f")
						inJ := c.Assume()
						inS := c.Have(
							"f is a member of S",
							"f ∈ S",
							BySets(given[3], inJ))
						onMeet := c.Conjuncts(
							GroupPremises(inS, given[0], given[1], cutting.At(f, W)),
							"W ∩ f.source is open",
							"the cut-off over W is linear",
							"it takes classes to classes of weighted cochains")
						inclusion := c.TermAs[openInclusion]("mk_morphism(W ∩ f.source, W, ⊤)")
						included := c.Have(
							"W ∩ f.source sits inside W as an open set",
							"mk_morphism(W ∩ f.source, W, ⊤) ∈ open_site(M.topology).morphisms",
							By(
								given[0],
								onMeet[0],
								c.Have(
									"W ∩ f.source lies inside W",
									"W ∩ f.source ⊆ W",
									BySets()),
								nested.At(c.TermAs[Set[A]]("W ∩ f.source"), W)))
						restricted := c.Have(
							"c restricted to W ∩ f.source is a cochain there",
							"singular_cochain_restriction(singular_restricted_set(K, W ∩ f.source), q, c) ∈ "+
								"«localCochains»(W ∩ f.source).terms(q)",
							By(
								inW[0],
								cochain_complex.CochainMapIn.Read(
									c.Conjuncts(
										GroupPremises(included, cochains[1].At(inclusion)),
										"restriction along the inclusion is a cochain map",
										"keeping the locally zero cochains")[0]).At(q, cochain)))
						restrictedTerm := c.TermAs[singularCochain](
							"singular_cochain_restriction(singular_restricted_set(K, W ∩ f.source), q, c)")
						weighted := c.Conjuncts(
							GroupPremises(restricted, onMeet[2].At(restrictedTerm)),
							"c restricted and weighted is a cochain over W",
							"the cut-off of the class of the restriction is the class of that cochain")
						same := c.Have(
							"weighting reads c only inside W ∩ f.source, where the restriction is c",
							"«weight»(f, W, singular_cochain_restriction(singular_restricted_set(K, W ∩ f.source), q, c)) = "+
								"«weight»(f, W, c)",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[singularSimplex]("σ")
								d.Show(
									"inside W ∩ f.source the restriction is c, and outside both are zero",
									Simp(Fwd(singular_cohomology.RestrictionDef), Fwd(functions.NormalizeOnDef)),
									Basic())
							}))
						c.Show(
							"the restriction of s is the class of c restricted, cut off to the class of c weighted",
							By(
								inW[1],
								weighted[0],
								weighted[1],
								same,
								included,
								inW[0],
								quotients[1].At(inclusion, q, cochain)))
					}))
				weightedSum := b.TermAs[singularCochain](
					"module_sum(complex_module(«localCochains»(W), q).add, " +
						"    complex_module(«localCochains»(W), q).zero, " +
						"    J, " +
						"    λf:morphism_triple(set(A), bool). «weight»(f, W, c))")
				classMap := b.Have(
					"in degree q taking classes is linear",
					"module_homomorphism(real_ring, "+
						"    complex_module(«localCochains»(W), q), "+
						"    «quotientTerm»(q, W), "+
						"    «localClass»(W, q))",
					By(cochain_complex.CochainMapHom.Read(onW[1]).At(q)))
				cochainModule := b.Have(
					"the cochains of degree q over W are a module, the locally zero ones a submodule",
					"module_on(real_ring, complex_module(«localCochains»(W), q)) ∧ "+
						"submodule(real_ring, "+
						"    complex_module(«localCochains»(W), q), "+
						"    singular_local_zero(M.topology, K, W, q))",
					By(
						GroupPremises(
							topology, inSingular, given[0], singular_local_cochain.LocallyZeroSubcomplex.At(T, K, W)),
						cochain_complex.CochainSubcomplexDef,
						cochain_complex.CochainModules))
				weightsIn := b.Have(
					"the weighted cochains are cochains of degree q over W",
					Statement{
						Binders: "∀f:morphism_triple(set(A), bool).",
						Hypotheses: []string{
							"f ∈ J",
						},
						Conclusion: "«weight»(f, W, c) ∈ complex_module(«localCochains»(W), q).carrier",
					},
					By(termwise, chain_complex.ComplexModuleDef))
				sumIn := b.Have(
					"so is their sum",
					"module_sum(complex_module(«localCochains»(W), q).add, "+
						"    complex_module(«localCochains»(W), q).zero, "+
						"    J, "+
						"    λf:morphism_triple(set(A), bool). «weight»(f, W, c)) ∈ "+
						"complex_module(«localCochains»(W), q).carrier",
					By(cochainModule, given[2], weightsIn, submodule.CarrierSubmodule, submodule.SubmoduleModuleSum))
				vanishAt := b.Have(
					"off J the weights vanish at the points of W ∩ f.source carrying a constant simplex of K",
					Statement{
						Binders: "∀f:morphism_triple(set(A), bool). ∀y:A.",
						Hypotheses: []string{
							"f ∈ S",
							"¬(f ∈ J)",
							"y ∈ W ∩ f.source",
							"normalize_on(euclidean_simplex(q), junk, λt:(num → real). y) ∈ K.simplices(q)",
						},
						Conclusion: "φ(f.source, y) = &0",
					},
					Derive(func(c *Argument) {
						f := c.FixAs[openInclusion]("f")
						y := c.FixAs[A]("y")
						hyps := c.Conjuncts(
							c.Assume(),
							"f is a member of S",
							"f lies off J",
							"y lies in W ∩ f.source",
							"K holds the constant q-simplex at y")
						onMeet := c.Conjuncts(
							GroupPremises(hyps[0], given[0], given[1], cutting.At(f, W)),
							"W ∩ f.source is open",
							"the cut-off over W is linear",
							"it takes classes to classes of weighted cochains")
						onMeetQuotient := c.Conjuncts(
							GroupPremises(
								topology,
								inSingular,
								onMeet[0],
								singular_local_cochain.LocalQuotientCochainComplex.At(T, K, c.TermAs[Set[A]]("W ∩ f.source"))),
							"the local quotient over W ∩ f.source is a cochain complex",
							"taking classes is a cochain map onto it")
						classesZero := c.Have(
							"off J the cut-off over W is zero, so a cochain over W ∩ f.source weighted has class zero over W",
							Statement{
								Binders:    "∀e:(((num → real) → A) → real).",
								Hypotheses: []string{"e ∈ «localCochains»(W ∩ f.source).terms(q)"},
								Conclusion: "«localClass»(W, q, «weight»(f, W, e)) = «localQuotient»(W).zero",
							},
							Derive(func(d *Argument) {
								e := d.FixAs[singularCochain]("e")
								eIn := d.Assume()
								classIn := d.Have(
									"its class is an element of the quotient over W ∩ f.source",
									"«localClass»(W ∩ f.source, q, e) ∈ «quotientTerm»(q, W ∩ f.source).carrier",
									By(eIn, chain_complex.ComplexModuleDef, cochain_complex.CochainMapIn.Read(onMeetQuotient[1])))
								d.Show(
									"the cut-off of its class is the class of e weighted, and zero",
									By(
										GroupPremises(eIn, onMeet[2].At(e)),
										hyps[0],
										hyps[1],
										given[0],
										set_order.SubsetRefl.At(W),
										classIn,
										given[4],
										chain_complex.ComplexModuleDef))
							}))
						c.Show(
							"so the weight of f vanishes at y, by the indicator of the constant simplex there",
							By(GroupPremises(
								manifold,
								inSingular,
								given[0],
								classesZero,
								hyps[2],
								hyps[3],
								At(
									WeightVanishesAtConstantSimplex,
									M,
									K,
									W,
									c.TermAs[Set[A]]("f.source"),
									c.TermAs[Fun[A, Real]]("φ(f.source)"),
									q,
									y))))
					}))
				locallyZero := b.Have(
					"the weighted cochains over J differ from c by a locally zero cochain",
					"complex_module(«localCochains»(W), q).add(module_sum(complex_module(«localCochains»(W), q).add, "+
						"        complex_module(«localCochains»(W), q).zero, "+
						"        J, "+
						"        λf:morphism_triple(set(A), bool). «weight»(f, W, c)), "+
						"    complex_module(«localCochains»(W), q).neg(c)) ∈ "+
						"singular_local_zero(M.topology, K, W, q)",
					By(GroupPremises(
						manifold,
						inSingular,
						open,
						covering,
						partition,
						given[0],
						given[1],
						given[2],
						given[3],
						vanishAt,
						inW[0],
						At(PartitionCochainSum, M, K, U, S, φ, q, W, J, cochain))))
				degree := b.TermAs[module_record.ModuleOps[Real, singularCochain]](
					"complex_module(«localCochains»(W), q)")
				cosets := b.Have(
					"so their sum and c have one coset of the locally zero cochains",
					"left_coset(«localCochains»(W).add, "+
						"    module_sum(complex_module(«localCochains»(W), q).add, "+
						"        complex_module(«localCochains»(W), q).zero, "+
						"        J, "+
						"        λf:morphism_triple(set(A), bool). «weight»(f, W, c)), "+
						"    singular_local_zero(M.topology, K, W, q)) = "+
						"left_coset(«localCochains»(W).add, c, singular_local_zero(M.topology, K, W, q))",
					By(
						locallyZero,
						cochainModule,
						sumIn,
						inW[0],
						chain_complex.ComplexModuleDef,
						submodule.SubmoduleCosetEq.At(
							realRing,
							degree,
							b.TermAs[Set[singularCochain]]("singular_local_zero(M.topology, K, W, q)"),
							weightedSum,
							cochain)))
				sameClass := b.Have(
					"so their sum has the class of c",
					"«localClass»(W, "+
						"    q, "+
						"    module_sum(complex_module(«localCochains»(W), q).add, "+
						"        complex_module(«localCochains»(W), q).zero, "+
						"        J, "+
						"        λf:morphism_triple(set(A), bool). «weight»(f, W, c))) = "+
						"«localClass»(W, q, c)",
					Simp(Fwd(cochain_complex.QuotientComplexClassDef)),
					cosets.Rw(),
					Basic())
				b.Show(
					"the sum of the classes of the weighted cochains is the class of their sum, which is s",
					CalcEq(
						Leg(
							b.Term("module_sum(«quotientTerm»(q, W).add, "+
								"    «quotientTerm»(q, W).zero, "+
								"    J, "+
								"    λf:morphism_triple(set(A), bool). «localClass»(W, q, «weight»(f, W, c)))"),
							"each cut-off restriction is the class of c weighted",
							By(termwise, finite_sum.ModuleSumCongruence)),
						Leg(
							b.Term("«localClass»(W, "+
								"    q, "+
								"    module_sum(complex_module(«localCochains»(W), q).add, "+
								"        complex_module(«localCochains»(W), q).zero, "+
								"        J, "+
								"        λf:morphism_triple(set(A), bool). «weight»(f, W, c)))"),
							"taking classes is linear",
							By(given[2], weightsIn, module_homomorphism.HomSum.Read(classMap))),
						Leg(
							b.Term("«localClass»(W, q, c)"),
							"the sum differs from c by a locally zero cochain",
							By(sameClass)),
						FinalLeg(
							"which is s",
							By(inW[1]))))
			}))
		a.Show(
			"the cut-offs are linear, natural, locally finitely many and sum to the class",
			Simp(Fwd(open_site.OpenPartitionOperatorsDef)),
			SplitConjAll(
				Case(
					"each cut-off is linear",
					By(cutting)),
				Case(
					"cutting off commutes with restriction",
					By(natural)),
				Case(
					"near each point only finitely many cut-offs are not zero",
					By(localFinite)),
				Case(
					"the cut-off restrictions of a class sum to it",
					By(sums))))
	}),
})}

// LocalCochainQuotientSheaf — on a manifold each degree of the singular
// cochains modulo the locally zero ones is an acyclic sheaf on the open sets:
// it has no sheaf cohomology in positive degrees. The local quotients are a
// sheaf of cochain complexes (LocalQuotientSheaf), so each degree is a sheaf
// of modules; every covering family of an open set has a partition of unity
// indexed by its sources (smooth_manifold.OpenSubmanifoldPartition), whose cut-offs are
// partition operators (CutOffPartitionOperators); and a sheaf with partition
// operators on every covering family is acyclic (open_site.FineSheafAcyclic).
var LocalCochainQuotientSheaf = localCochainQuotientSheafThm{family.Add(registry.ProofEntry{
	Name: "LocalCochainQuotientSheaf",
	Key:  "prop_15c93dc1420632fc",
	Reading: "K is any simplicial subset of the singular set with its faces and degeneracies; " +
		"the chapter reads it at the continuous and at the smooth singular simplices. The conclusion " +
		"is the acyclicity AcyclicResolutionComparison asks of each degree, at every open set.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀K:simplicial_ops((num → real) → A). ∀q:num.",
		Hypotheses: []string{"simplicial_subset(singular_set(M.topology), K)"},
		Conclusion: "sheaf_acyclic(real_ring, " +
			"    open_site(M.topology), " +
			"    ⋃M.topology, " +
			"    open_site_lifts, " +
			"    «push», " +
			"    «quotientTerm»(q), " +
			"    «quotientRestrict»(q))",
	}, func(
		a *Argument,
		manifold Fact,
		K *Expr[SimplicialOps[singularSimplex]],
		inSingular Fact,
		q *Expr[Nat],
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
		sheaf := a.Have(
			"the local quotients are a sheaf of cochain complexes",
			"site_sheaf_complex(real_ring, "+
				"    open_site(M.topology), "+
				"    open_site_coverage(M.topology), "+
				"    «localQuotient», "+
				"    «quotientRestrict»)",
			By(manifold, inSingular, LocalQuotientSheaf.At(M, K)))
		operators := a.Have(
			"every covering family of an open set has partition operators",
			Statement{
				Binders:    "∀U:set(A). ∀S:set(morphism_triple(set(A), bool)).",
				Hypotheses: []string{"U ∈ M.topology", "S ∈ open_site_coverage(M.topology, U)"},
				Conclusion: "∃e:(morphism_triple(set(A), bool) → " +
					"        set(A) → " +
					"        (num → (((num → real) → A) → real) → bool) → " +
					"        num → " +
					"        (((num → real) → A) → real) → " +
					"        bool). " +
					"    open_partition_operators(real_ring, " +
					"        M.topology, " +
					"        «quotientTerm»(q), " +
					"        «quotientRestrict»(q), " +
					"        U, " +
					"        S, " +
					"        e)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				S := b.FixAs[Set[openInclusion]]("S")
				given := b.Assume()
				covering := b.Conjuncts(
					given,
					"U is open",
					"S is a covering family of U")
				sources := b.Conjuncts(
					b.Have(
						"the sources of S are open sets covering U",
						"image(λf:morphism_triple(set(A), bool). f.source, S) ⊆ M.topology ∧ "+
							"⋃image(λf:morphism_triple(set(A), bool). f.source, S) = U",
						BySets(b.Simplified(covering[1], Fwd(open_site.OpenSiteCoverageDef)))),
					"the sources are open",
					"they cover U")
				φ, partition := b.ObtainAs[Fun2[Set[A], A, Real]](
					"a locally finite partition of unity on the open submanifold U, indexed by the sources of S",
					"∃φ:(set(A) → A → real). "+
						"    manifold_locally_finite_partition(open_submanifold(M, U), "+
						"        image(λf:morphism_triple(set(A), bool). f.source, S), "+
						"        φ)",
					By(GroupPremises(
						manifold,
						covering[0],
						sources[0],
						sources[1],
						smooth_manifold.OpenSubmanifoldPartition.At(
							M,
							U,
							b.TermAs[Set[Set[A]]]("image(λf:morphism_triple(set(A), bool). f.source, S)")))))
				b.Take(b.Term("λf:morphism_triple(set(A), bool). λW:set(A). " +
					"    quotient_complex_map(«localCochains»(W), " +
					"        singular_local_zero(M.topology, K, W), " +
					"        λm:num. λc:(((num → real) → A) → real). λσ:((num → real) → A). " +
					"            COND(σ ∈ singular_restricted_set(K, W ∩ f.source).simplices(m), " +
					"                φ(f.source, σ(basis_vector(0))) * c(σ), " +
					"                &0), " +
					"        q)"))
				b.Show(
					"the cut-offs of that partition",
					By(manifold, inSingular, given, partition, CutOffPartitionOperators.At(M, K, U, S, φ, q)))
			}))
		a.Show(
			"a sheaf of modules with partition operators on every covering family is acyclic",
			By(
				topology,
				site.SheafComplexTermSheaf.Read(sheaf).At(q),
				operators,
				At(open_site.FineSheafAcyclic,
					a.Term("real_ring"),
					T,
					a.Term("«quotientTerm»(q)"),
					a.Term("«quotientRestrict»(q)"))))
	}),
})}
