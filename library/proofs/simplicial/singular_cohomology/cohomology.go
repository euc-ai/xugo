// cohomology.go — the real chains of a simplicial set form a chain complex
// based by its simplices, and the real singular cochains of K are the dual,
// with real coefficients, of that free chain complex. So they form a cochain
// complex; restricting cochains to the simplices of K is the dual of the
// inclusion of chains; pulling back along a map of spaces is the dual of
// its chain map, a cochain map; and maps whose chain maps are chain
// homotopic pull cohomology back alike.
//
// A cochain c and a chain z pair by ⟨c, z⟩, the free lift of c at z, the
// sum Σ_σ z(σ) c(σ) over the finite support of z. The pairing is linear in
// the chain and in the cochain, and for every K, simplicial or not, the
// coboundary is the transpose of the boundary under it, the dual's
// coboundary being the transpose of the boundary.

package singular_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_complex_duality"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/resolution"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/registry"
)

// realChainsBased — the real chains of a simplicial set are a chain complex
// based by the identity on its simplices, as every free complex is.
var realChainsBased = realChainsBasedThm{family.Add(registry.ProofEntry{
	Name: "realChainsBased",
	Key:  "prop_595fe14820c662c0",
	Build: family.Theorem(
		Statement{
			Binders:    "∀K:simplicial_ops((num → real) → A).",
			Hypotheses: []string{"simplicial_set(K)"},
			Conclusion: "based_chain_complex(real_ring, " +
				"    simplicial_chain_complex(real_ring, K), " +
				"    K.simplices, " +
				"    λn:num. λa:(((num → real) → A) → real). a, " +
				"    λn:num. λa:(((num → real) → A) → real). a)",
		},
		func(a *Argument, K *Expr[SimplicialOps[singularSimplex]], simplicial Fact) {
			chains := a.Unfolded(
				GroupPremises(simplicial, simplicial_chain.ChainComplex.Read(real_ring.CommRingOn).At(K)),
				simplicial_chain.SimplicialChainComplexDef)
			a.Show(
				"the real chains of K, a chain complex, are a free complex, based by the identity",
				Unfold(simplicial_chain.SimplicialChainComplexDef),
				By(chains, free_complex_duality.FreeComplexBased))
		}),
})}

// chainMapPushforward — the real chain map of a simplicial map F pushes
// chains forward along each F(n).
var chainMapPushforward = chainMapPushforwardThm{family.Add(registry.ProofEntry{
	Name: "chainMapPushforward",
	Key:  "prop_164daa518463afaf",
	Build: family.Theorem(
		"∀F:(num → ((num → real) → A) → (num → real) → B). "+
			"    simplicial_chain_map(real_ring.zero, real_ring.one, real_ring.add, real_ring.mul, F) = "+
			"    (λn:num. free_pushforward(real_ring, F(n)))",
		func(a *Argument, F *Expr[Fun2[Nat, singularSimplex, Fun[Fun[Nat, Real], B]]]) {
			a.Show(
				"both extend F(n) linearly from the generators",
				By(simplicial_chain.SimplicialChainMapDef, free_module.FreePushforwardDef))
		}),
})}

// pairingAtGenerator — the pairing of a real cochain c with the generator at
// σ is c(σ): the pairing is the free lift of c, its linear extension from the
// generators into ℝ, every singular simplex is a generator of the free module
// on all of them, and every real lies in the regular module of real_ring.
var pairingAtGenerator = pairingAtGeneratorThm{family.Add(registry.ProofEntry{
	Name: "pairingAtGenerator",
	Key:  "prop_6892433181c83dee",
	Build: family.Theorem("∀c:(((num → real) → A) → real). ∀σ:((num → real) → A). "+
		"    «pairing»(c, delta_at(σ)) = c(σ)",
		func(a *Argument, c *Arrow[singularSimplex, Real], σ *Expr[singularSimplex]) {
			a.Show(
				"the free lift of c takes each generator to the value of c there",
				By(
					set_basic.InUniv.Inst[Real](),
					set_basic.InUniv.At(σ),
					free_module.FreeLiftDelta.Read(module.RegularModuleOn.Read(real_ring.CommRingOn)).At(
						a.TermAs[Set[singularSimplex]]("𝕌"), c, σ)))
		}),
})}

// boundaryExtendsFaceSums — for every K, simplicial or not, the boundary out
// of degree n is linear from the free module on any set of simplices into the
// free module on all of them, and takes the generator at each simplex to its
// face sum. A sign times a generator lies in the free module on all the
// simplices, so does a face sum, a finite sum of such; and the boundary
// extends the face sums linearly from the generators.
var boundaryExtendsFaceSums = boundaryExtendsFaceSumsThm{family.Add(registry.ProofEntry{
	Name: "boundaryExtendsFaceSums",
	Key:  "prop_97eba50cf844b02c",
	Build: family.Theorem(Statement{
		Binders: "∀K:simplicial_ops((num → real) → A). ∀S:set((num → real) → A). ∀n:num.",
		Conclusion: "module_homomorphism(real_ring, " +
			"    free_module_record(real_ring, S), " +
			"    free_module_record(real_ring, 𝕌), " +
			"    «boundary»(n)) ∧ " +
			"(∀y:((num → real) → A). «boundary»(n, delta_at(y)) = «face sum»(n, y))",
	}, func(
		a *Argument,
		K *Expr[SimplicialOps[singularSimplex]],
		S *Expr[Set[singularSimplex]],
		n *Expr[Nat],
	) {
		ring := real_ring.CommRingOn
		univ := a.TermAs[Set[singularSimplex]]("𝕌")
		free := a.Simplified(GroupPremises(
			ring, free_module.FreeModuleOn.At(a.TermAs[module_record.RingOps[Real]]("real_ring"), univ)))
		signed := a.Have(
			"a sign times a generator lies in the free module on all the simplices",
			"∀i:num. ∀y:((num → real) → A). "+
				"    fun_smul(alternating_sign(i), delta_at(y)) ∈ "+
				"    finite_supp(real_ring.zero, real_ring.carrier, 𝕌)",
			Derive(func(b *Argument) {
				i, y := b.FixAs[Nat]("i"), b.FixAs[singularSimplex]("y")
				b.Show(
					"the free module is closed under scaling, and the generator at y lies in it",
					By(
						module.SmulIn.Read(free),
						free_module.DeltaAtIn.Read(ring).At(univ, y),
						set_basic.InUniv,
						comm_ring.AlternatingSignIn.Read(ring).At(i)))
			}))
		faceSums := a.Have(
			"so does every face sum, a finite sum of signs times generators",
			"∀y:((num → real) → A). «face sum»(n, y) ∈ finite_supp(real_ring.zero, real_ring.carrier, 𝕌)",
			Derive(func(b *Argument) {
				b.FixAs[singularSimplex]("y")
				b.Show(
					"the free module is closed under finite sums",
					Simp(Fwd(simplicial_chain.FaceSumDef)),
					By(
						num_segment.Finite.At(b.TermAs[Nat]("0"), n),
						signed,
						module.ModuleSumIn.Read(free).At(
							b.TermAs[Set[Nat]]("0 .. n"),
							b.TermAs[Fun[Nat, realChain]]("λi:num. fun_smul(alternating_sign(i), delta_at(K.d(n, i, y)))"))))
			}))
		faceSum := a.TermAs[Fun[singularSimplex, realChain]]("λx:((num → real) → A). «face sum»(n, x)")
		a.Show(
			"the boundary extends the face sums linearly from the generators",
			Simp(Fwd(simplicial_chain.SimplicialBoundaryDef)),
			SplitConjAll(
				Case(
					"so it is linear from the free module on S",
					By(faceSums, free_module.FreeLiftHom.Read(free).At(S, faceSum))),
				Case(
					"and takes the generator at each simplex to its face sum",
					Derive(func(b *Argument) {
						y := b.FixAs[singularSimplex]("y")
						b.Show(
							"every simplex is a generator of the free module on all of them",
							By(faceSums, set_basic.InUniv, free_module.FreeLiftDelta.Read(free).At(univ, faceSum, y)))
					}))))
	}),
})}

// CochainsFreeDual — for every K, simplicial or not, the real singular
// cochains of K are the dual, with real coefficients, of its free chain
// complex based by the identity on the simplices. The two records agree
// field by field: both take the pointwise operations, and in degree k the
// real functions that vanish off the k-simplices. Their coboundaries agree:
// at a (k + 1)-simplex σ the transpose of the boundary extends a cochain c
// linearly and reads it at the boundary of the generator at σ, the face sum
// Σ_i (−1)^i δ(d_i σ), so it takes the value Σ_i (−1)^i c(d_i σ); off the
// (k + 1)-simplices both are zero. The boundary is read on the free module
// on all the simplices of the type, where every face sum lies, so no face
// need be a simplex of K.
var CochainsFreeDual = cochainsFreeDualThm{family.Add(registry.ProofEntry{
	Name: "CochainsFreeDual",
	Key:  "prop_75a41b94b6af8bd9",
	Build: family.Theorem(Statement{
		Binders: "∀K:simplicial_ops((num → real) → A).",
		Conclusion: "singular_cochain_complex_of(K) = " +
			"free_dual_complex(real_ring, " +
			"    regular_module(real_ring), " +
			"    simplicial_chain_complex(real_ring, K), " +
			"    K.simplices, " +
			"    λn:num. λa:(((num → real) → A) → real). a, " +
			"    λn:num. λa:(((num → real) → A) → real). a)",
	}, func(a *Argument, K *Expr[SimplicialOps[singularSimplex]]) {
		ring := real_ring.CommRingOn
		line := module.RegularModuleOn.Read(ring)
		univ := a.TermAs[Set[singularSimplex]]("𝕌")
		free := a.Simplified(GroupPremises(
			ring, free_module.FreeModuleOn.At(a.TermAs[module_record.RingOps[Real]]("real_ring"), univ)))
		signed := a.Have(
			"a sign times a generator lies in the free module on all the simplices",
			"∀i:num. ∀y:((num → real) → A). "+
				"    fun_smul(alternating_sign(i), delta_at(y)) ∈ "+
				"    finite_supp(real_ring.zero, real_ring.carrier, 𝕌)",
			Derive(func(b *Argument) {
				i, y := b.FixAs[Nat]("i"), b.FixAs[singularSimplex]("y")
				b.Show(
					"the free module is closed under scaling, and the generator at y lies in it",
					By(
						module.SmulIn.Read(free),
						free_module.DeltaAtIn.Read(ring).At(univ, y),
						set_basic.InUniv,
						comm_ring.AlternatingSignIn.Read(ring).At(i)))
			}))
		transpose := a.Have(
			"the transpose of the boundary out of k + 1 is the alternating coface sum",
			"∀k:num. ∀c:(((num → real) → A) → real). ∀σ:((num → real) → A). "+
				"    hom_precompose(real_ring, "+
				"        regular_module(real_ring), "+
				"        K.simplices(k + 1), "+
				"        «boundary»(k + 1), "+
				"        c, "+
				"        σ) = "+
				"    COND(σ ∈ K.simplices(k + 1), Σ_{i∈{i:num | i ≤ k + 1}} (-&1)^i * c(K.d(k + 1, i, σ)), &0)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				c := b.FixAs[realCochain]("c")
				b.FixAs[singularSimplex]("σ")
				liftLinear := b.Have(
					"the free lift of c is linear on the free module on all the simplices",
					"module_homomorphism(real_ring, "+
						"    free_module_record(real_ring, 𝕌), "+
						"    regular_module(real_ring), "+
						"    «pairing»(c))",
					By(free_module.FreeLiftHom.Read(line).At(univ, c), set_basic.InUniv))
				values := b.Have(
					"at a sign times a generator the free lift of c is the sign times the value of c",
					"∀i:num. ∀y:((num → real) → A). "+
						"    «pairing»(c, fun_smul(alternating_sign(i), delta_at(y))) = alternating_sign(i) * c(y)",
					Derive(func(d *Argument) {
						i, y := d.FixAs[Nat]("i"), d.FixAs[singularSimplex]("y")
						d.Show(
							"the free lift is linear and takes the generator at y to c(y), "+
								"the regular module of real_ring having all of ℝ for its carrier",
							By(
								set_basic.InUniv.At(y),
								module_homomorphism.HomSmul.Read(liftLinear).AsFact().At(
									d.TermAs[Real]("alternating_sign(i)"), d.TermAs[realCochain]("delta_at(y)")),
								comm_ring.AlternatingSignIn.Read(ring).At(i),
								free_module.DeltaAtIn.Read(ring).At(univ, y),
								pairingAtGenerator.At(c, y)))
					}))
				b.Cases(b.TermAs[Bool]("σ ∈ K.simplices(k + 1)"))
				b.When(
					"at a (k + 1)-simplex σ the transpose reads the "+
						"free lift of c at the boundary of the generator at σ",
					func(e *Argument, σIn Fact) {
						segment := e.TermAs[Set[Nat]]("0 .. k + 1")
						terms := e.TermAs[Fun[Nat, realCochain]](
							"λi:num. fun_smul(alternating_sign(i), delta_at(K.d(k + 1, i, σ)))")
						e.Show(
							"the transpose at σ is the alternating sum of c over the faces of σ",
							CalcEq(
								Leg(
									e.TermAs[Real]("«pairing»(c, «face sum»(k + 1, σ))"),
									"at σ it is the free lift of c at the boundary of the generator at σ, which is the face sum of σ",
									Simp(Fwd(free_module.HomPrecomposeDef), Fwd(σIn)),
									By(boundaryExtendsFaceSums.At(K, univ, e.TermAs[Nat]("k + 1")))),
								Leg(
									e.TermAs[Real]("module_sum(real_ring.add, "+
										"    real_ring.zero, "+
										"    0 .. k + 1, "+
										"    λi:num. «pairing»(c, fun_smul(alternating_sign(i), delta_at(K.d(k + 1, i, σ)))))"),
									"the face sum is a finite sum of signs times generators, over which the lift is additive",
									Simp(Fwd(simplicial_chain.FaceSumDef)),
									By(
										num_segment.Finite.At(e.TermAs[Nat]("0"), e.TermAs[Nat]("k + 1")),
										signed,
										module_homomorphism.HomSum.Read(liftLinear).At(segment, terms))),
								Leg(
									e.TermAs[Real]("module_sum(real_ring.add, "+
										"    real_ring.zero, "+
										"    0 .. k + 1, "+
										"    λi:num. alternating_sign(i) * c(K.d(k + 1, i, σ)))"),
									"at each term the free lift is the sign times the value of c at the face",
									Simp(Fwd(values))),
								FinalLeg(
									"a finite sum in ℝ is the real sum, and the signs are the powers of −1",
									Simp(
										Fwd(σIn),
										Fwd(real_sum.RealModuleSum),
										Fwd(num_segment.Finite),
										Fwd(num_segment.Below),
										Rev(real_pow.NegOnePowAlternatingSign))),
							))
					})
				b.Otherwise(
					"off the (k + 1)-simplices both sides are zero",
					func(e *Argument, σOut Fact) {
						e.Show(
							"the transpose vanishes off the (k + 1)-simplices",
							Simp(Fwd(free_module.HomPrecomposeDef)),
							By(σOut))
					})
			}))
		a.Show(
			"the records agree field by field: pointwise operations, "+
				"functions vanishing off the simplices of each degree, coboundaries",
			Simp(
				Fwd(ComplexOfDef),
				Fwd(free_complex_duality.FreeDualComplexDef),
				Fwd(simplicial_chain.SimplicialChainComplexDef),
				Fwd(resolution.FreeComplexOf),
				Fwd(transpose),
				Fwd(function_module.FunAddDef),
				Fwd(function_module.FunZeroDef),
				Fwd(function_module.FunNegDef),
				Fwd(function_module.FunSmulDef),
				Fwd(function_module.FunModuleDef),
				Fwd(set_basic.InUniv)),
			Basic())
	}),
})}

// CochainComplex — the real singular cochains of a simplicial set form a
// cochain complex: they are the dual, with real coefficients, of its free
// chain complex based by the identity on the simplices, and the dual of a
// based chain complex is a cochain complex.
var CochainComplex = cochainComplexThm{family.Add(registry.ProofEntry{
	Name: "CochainComplex",
	Key:  "prop_5db9ebbb1ecbe222",
	Build: family.Theorem(
		Statement{
			Binders:    "∀K:simplicial_ops((num → real) → A).",
			Hypotheses: []string{"simplicial_set(K)"},
			Conclusion: "cochain_complex(real_ring, singular_cochain_complex_of(K))",
		},
		func(a *Argument, K *Expr[SimplicialOps[singularSimplex]], simplicial Fact) {
			based := a.Have(
				"the singular chains are a chain complex, based by the identity on the simplices",
				"based_chain_complex(real_ring, "+
					"    simplicial_chain_complex(real_ring, K), "+
					"    K.simplices, "+
					"    λn:num. λa:(((num → real) → A) → real). a, "+
					"    λn:num. λa:(((num → real) → A) → real). a)",
				By(simplicial, realChainsBased.At(K)))
			a.Show(
				"the singular cochains are the dual of those chains with real coefficients, so a cochain complex",
				Simp(Fwd(CochainsFreeDual)),
				By(
					free_complex_duality.FreeDualCochainComplex.Read(based),
					module.RegularModuleOn.Read(real_ring.CommRingOn)))
		}),
})}

// CochainFunctionModule — in each degree k the singular cochains of K are
// the module of real functions on the k-simplices of K, extended by zero off
// them; no simplicial identity of K enters.
var CochainFunctionModule = cochainFunctionModuleThm{family.Add(registry.ProofEntry{
	Name: "CochainFunctionModule",
	Key:  "prop_cba6ad137f50d99",
	Build: family.Theorem(
		"∀K:simplicial_ops((num → real) → A). ∀k:num. "+
			"    complex_module(singular_cochain_complex_of(K), k) = "+
			"    function_module(regular_module(real_ring), K.simplices(k))",
		func(a *Argument, K *Expr[SimplicialOps[Fun[Fun[Nat, Real], A]]], k *Expr[Nat]) {
			a.Show(
				"both records add, negate and scale values pointwise in the reals, "+
					"and both carriers are the real functions vanishing off the k-simplices",
				Simp(
					Fwd(chain_complex.ComplexModuleDef),
					Fwd(ComplexOfDef),
					Fwd(function_module.FunctionModuleDef),
					Fwd(module_record.RegularModuleDef),
					Fwd(real_ring.RealRingDef),
					Fwd(function_module.FunModuleDef),
					Fwd(module_record.ModuleOpsData.Inj)),
				Funext(),
				Simp(
					Fwd(function_module.FunAddDef),
					Fwd(function_module.FunZeroDef),
					Fwd(function_module.FunNegDef),
					Fwd(function_module.FunSmulDef)),
				BySets())
		}),
})}

// RestrictionCochainMap — restricting the real singular cochains of K to a
// simplicial subset K' — simplices of K closed under faces and degeneracies,
// with the faces and degeneracies of K — is a cochain map, with no simplicial
// identity asked of either: in each degree it keeps the value at a simplex of
// K' and puts zero elsewhere, a pointwise map of the function modules the
// cochains are, and it commutes with the coboundaries because a simplex of K'
// is one of K whose faces, the same in both, lie in K'.
var RestrictionCochainMap = restrictionCochainMapThm{family.Add(registry.ProofEntry{
	Name: "RestrictionCochainMap",
	Key:  "prop_3183d449c0cd0d7b",
	Build: family.Theorem(
		Statement{
			Binders:    "∀K K':simplicial_ops((num → real) → A).",
			Hypotheses: []string{"simplicial_subset(K, K')"},
			Conclusion: "cochain_map(real_ring, " +
				"    singular_cochain_complex_of(K), " +
				"    singular_cochain_complex_of(K'), " +
				"    singular_cochain_restriction(K'))",
		},
		func(
			a *Argument,
			K, KPrime *Expr[SimplicialOps[Fun[Fun[Nat, Real], A]]],
			simplicialSubset Fact,
		) {
			subset := a.Conjuncts(
				a.Unfolded(
					simplicial_set.SimplicialSubsetClosed.Read(simplicialSubset), simplicial_set.SubSimplicialSetDef),
				"every simplex of K' is one of K",
				"a face in K of a simplex of K' lies in K'",
				"and so does a degeneracy")
			inside, faceIn := subset[0], subset[1]
			faces := a.Conjuncts(
				simplicial_set.SimplicialSubsetFacesDegeneracies.Read(simplicialSubset),
				"K' carries the faces of K",
				"and its degeneracies")[0]
			linear := a.Have(
				"in each degree restriction is a homomorphism of the cochain modules",
				"∀m:num. "+
					"    module_homomorphism(real_ring, "+
					"        complex_module(singular_cochain_complex_of(K), m), "+
					"        complex_module(singular_cochain_complex_of(K'), m), "+
					"        singular_cochain_restriction(K', m))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					ring := b.TermAs[module_record.RingOps[Real]]("real_ring")
					reals := b.TermAs[module_record.ModuleOps[Real, Real]]("regular_module(real_ring)")
					b.Show(
						"on the function modules the cochains are, restriction is the pointwise "+
							"map reading c at σ itself through the identity of ℝ, and zero off K'",
						Simp(Fwd(CochainFunctionModule), Fwd(RestrictionDef), Fwd(functions.NormalizeOnDef)),
						By(
							Normalized,
							module.RegularModuleOn.Read(real_ring.CommRingOn),
							module_homomorphism.HomIdentity.At(ring, reals),
							functions.IdentityApply,
							function_module.PointwiseMapHom.At(
								ring,
								reals,
								reals,
								b.TermAs[Set[Fun[Fun[Nat, Real], A]]]("K.simplices(m)"),
								b.TermAs[Set[Fun[Fun[Nat, Real], A]]]("K'.simplices(m)"),
								b.TermAs[Fun[Fun[Fun[Nat, Real], A], Fun[Fun[Nat, Real], A]]](
									"λσ:((num → real) → A). σ"),
								b.TermAs[Fun2[Fun[Fun[Nat, Real], A], Real, Real]](
									"λσ:((num → real) → A). identity_map"))))
				}))
			square := a.Have(
				"restriction commutes with the coboundaries",
				"∀m:num. ∀u:(((num → real) → A) → real). "+
					"    singular_cochain_restriction(K', m + 1, singular_cochain_complex_of(K).d(m, u)) = "+
					"    singular_cochain_complex_of(K').d(m, singular_cochain_restriction(K', m, u))",
				Funext(),
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					b.FixAs[Fun[Fun[Fun[Nat, Real], A], Real]]("u")
					σ := b.FixAs[Fun[Fun[Nat, Real], A]]("σ")
					inK := b.Assuming(
						b.TermAs[Bool]("σ ∈ K'.simplices(m + 1)"),
						"off K' both sides vanish",
						Given(func(c *Argument, off Fact) {
							c.Show(
								"restriction and the coboundary of K' are both zero at σ",
								Simp(Fwd(RestrictionDef), Fwd(functions.NormalizeOnDef), Fwd(ComplexOfDef)),
								By(off))
						}))
					signed := b.Have(
						"each face of σ in K is its face in K', where restriction keeps each signed value of u",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ≤ m + 1"},
							Conclusion: "(-&1) ^ i * u(K.d(m + 1, i, σ)) = " +
								"(-&1) ^ i * singular_cochain_restriction(K', m, u, K'.d(m + 1, i, σ))",
						},
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							inRange := d.Assume()
							d.Show(
								"the face lies among the m-simplices of K', where restriction keeps u",
								Simp(Fwd(RestrictionDef), Fwd(faces)),
								By(inRange, inK, faceIn.At(m, i, σ), functions.NormalizeOnIn))
						}))
					b.Show(
						"both sides are the alternating sum of u over the faces of σ",
						CalcEq(
							Leg(
								b.TermAs[Real]("singular_cochain_complex_of(K).d(m, u, σ)"),
								"σ is a simplex of K', so restriction keeps the coboundary of u there",
								Simp(Fwd(RestrictionDef)),
								By(inK, functions.NormalizeOnIn)),
							Leg(
								b.TermAs[Real]("Σ_{i∈{i:num | i ≤ m + 1}} (-&1) ^ i * u(K.d(m + 1, i, σ))"),
								"σ is a simplex of K too, where the coboundary is the alternating sum over its faces",
								Simp(Fwd(ComplexOfDef)),
								BySets(inK, inside.At(b.TermAs[Nat]("m + 1")))),
							Leg(
								b.TermAs[Real](
									"Σ_{i∈{i:num | i ≤ m + 1}} (-&1) ^ i * singular_cochain_restriction(K', m, u, K'.d(m + 1, i, σ))"),
								"the two sums agree term by term",
								By(signed, real_sum.Congruence)),
							FinalLeg(
								"σ is a simplex of K', where its coboundary is that alternating sum",
								Simp(Fwd(ComplexOfDef)),
								By(inK))))
				}))
			a.Show(
				"so restriction is a cochain map",
				By(linear, square, cochain_complex.CochainMapDef))
		}),
})}

// RestrictionFreeDual — restricting a real cochain to the simplices of K is
// the dual, with real coefficients, of the identity on chains, read out of
// the chains of K based by the identity on its simplices into any target
// whose coordinates are the identity too: at a simplex σ of K the transpose
// reads a cochain c at the generator at σ, which the free lift of c takes to
// c(σ), and off the simplices of K it is zero, as the restriction is.
var RestrictionFreeDual = restrictionFreeDualThm{family.Add(registry.ProofEntry{
	Name: "RestrictionFreeDual",
	Key:  "prop_e42d0d816c44ab8c",
	Build: family.Theorem(
		"∀K:simplicial_ops((num → real) → A). "+
			"    free_dual_map(real_ring, "+
			"        regular_module(real_ring), "+
			"        K.simplices, "+
			"        λn:num. λa:(((num → real) → A) → real). a, "+
			"        λn:num. λz:(((num → real) → A) → real). z, "+
			"        λn:num. λz:(((num → real) → A) → real). z) = "+
			"    singular_cochain_restriction(K)",
		func(a *Argument, K *Expr[SimplicialOps[singularSimplex]]) {
			a.Show(
				"both read c at the simplices of K and vanish off them",
				Simp(
					Fwd(free_complex_duality.FreeDualMapDef),
					Fwd(RestrictionDef),
					Fwd(free_module.HomPrecomposeDef),
					Fwd(functions.NormalizeOnDef),
					Fwd(pairingAtGenerator)),
				Refl())
		}),
})}

// PullbackCochain — postcomposition with a map f of spaces carries the
// singular cochains of L back to those of K as a cochain map, whenever
// singular_map(f) is a simplicial map from K to L. The pushforward of chains
// along f, the chain map of singular_map(f), is a chain map between the free
// complexes, both based by the identity on their simplices; the dual of a
// chain map between based complexes is a cochain map between the duals, which
// are the singular cochains, and the dual of the pushforward is the pullback
// (PullbackFreeDual).
var PullbackCochain = pullbackCochainThm{family.Add(registry.ProofEntry{
	Name: "PullbackCochain",
	Key:  "prop_241aa9cfd00b19da",
	Build: family.Theorem(
		Statement{
			Binders:    "∀K:simplicial_ops((num → real) → A). ∀L:simplicial_ops((num → real) → B). ∀f:(A → B).",
			Hypotheses: []string{"simplicial_map(K, L, singular_map(f))"},
			Conclusion: "cochain_map(real_ring, " +
				"    singular_cochain_complex_of(L), " +
				"    singular_cochain_complex_of(K), " +
				"    singular_cochain_pullback_of(K, f))",
		},
		func(
			a *Argument,
			K *Expr[SimplicialOps[singularSimplex]],
			L *Expr[SimplicialOps[Fun[Fun[Nat, Real], B]]],
			f *Arrow[A, B],
			simplicialMap Fact,
		) {
			ring := real_ring.CommRingOn
			basedK := a.Simplified(
				GroupPremises(simplicial_set.MapSource.Read(simplicialMap), realChainsBased.At(K)))
			basedL := a.Simplified(
				GroupPremises(simplicial_set.MapTarget.Read(simplicialMap), realChainsBased.At(L)))
			singularMap := a.TermAs[Fun2[Nat, singularSimplex, Fun[Fun[Nat, Real], B]]]("singular_map(f)")
			chainMap := a.Have(
				"the pushforward along f carries the singular chains of K to those of L",
				"chain_map(real_ring, "+
					"    simplicial_chain_complex(real_ring, K), "+
					"    simplicial_chain_complex(real_ring, L), "+
					"    λn:num. free_pushforward(real_ring, singular_map(f, n)))",
				By(
					simplicialMap,
					chainMapPushforward.At(singularMap),
					simplicial_chain.ChainMapOfSimplicialMap.Read(ring).At(K, L, singularMap)))
			a.Show(
				"so the pullback, the dual of a chain map between "+
					"based complexes, is a cochain map between the duals",
				Simp(Fwd(CochainsFreeDual), Rev(PullbackFreeDual)),
				By(
					basedL,
					chainMap,
					module.RegularModuleOn.Read(ring),
					free_complex_duality.FreeDualCochainMap.Read(basedK)))
		}),
})}

// PullbackFreeDual — the pullback along f is the transpose of the
// pushforward of chains along f: the pushforward takes the generator at a
// simplex σ to the generator at its image, so its transpose reads a cochain
// c at that image on the simplices of K and is zero off them.
var PullbackFreeDual = pullbackFreeDualThm{family.Add(registry.ProofEntry{
	Name: "PullbackFreeDual",
	Key:  "prop_8e27e0a407c65eda",
	Build: family.Theorem(
		"∀K:simplicial_ops((num → real) → A). ∀f:(A → B). "+
			"    free_dual_map(real_ring, "+
			"        regular_module(real_ring), "+
			"        K.simplices, "+
			"        λn:num. λa:(((num → real) → A) → real). a, "+
			"        λn:num. λz:(((num → real) → B) → real). z, "+
			"        λn:num. free_pushforward(real_ring, singular_map(f, n))) = "+
			"    singular_cochain_pullback_of(K, f)",
		func(a *Argument, K *Expr[SimplicialOps[singularSimplex]], f *Arrow[A, B]) {
			images := a.Have(
				"the pushforward takes the generator at σ to the generator at its image",
				"∀n:num. ∀σ:((num → real) → A). "+
					"    free_pushforward(real_ring, singular_map(f, n), delta_at(σ)) = "+
					"    delta_at(singular_map(f, n, σ))",
				By(free_module.FreePushforwardDelta.Read(real_ring.CommRingOn)))
			a.Show(
				"so its transpose pairs a cochain with the generator at the image of each simplex of K",
				Simp(
					Fwd(PullbackOfDef),
					Fwd(free_complex_duality.FreeDualMapDef),
					Fwd(free_module.HomPrecomposeDef),
					Fwd(images),
					Fwd(pairingAtGenerator)),
				Refl())
		}),
})}

// ChainHomotopicPullback — maps f and g whose singular maps are simplicial
// from K to L pull the cohomology of L back alike when their pushforwards
// of real chains are chain homotopic. The pushforwards are chain maps, so
// linear in each degree, and the chains are based by the simplices; the
// transpose of the chain homotopy is then a cochain homotopy between the
// transposes of the pushforwards, which are the pullbacks; and
// cochain-homotopic cochain maps induce the same map on cohomology.
var ChainHomotopicPullback = chainHomotopicPullbackThm{family.Add(registry.ProofEntry{
	Name: "ChainHomotopicPullback",
	Key:  "prop_d7271dbdb9d0ece6",
	Build: family.Theorem(Statement{
		Binders: "∀K:simplicial_ops((num → real) → A). " +
			"∀L:simplicial_ops((num → real) → B). " +
			"∀f g:(A → B). " +
			"∀h:(num → (((num → real) → A) → real) → ((num → real) → B) → real). " +
			"∀k:num. " +
			"∀s:set(((num → real) → B) → real).",
		Hypotheses: []string{
			"simplicial_map(K, L, singular_map(f))",
			"simplicial_map(K, L, singular_map(g))",
			"chain_homotopy(real_ring, " +
				"    simplicial_chain_complex(real_ring, K), " +
				"    simplicial_chain_complex(real_ring, L), " +
				"    λn:num. free_pushforward(real_ring, singular_map(f, n)), " +
				"    λn:num. free_pushforward(real_ring, singular_map(g, n)), " +
				"    h)",
			"s ∈ cohomology(singular_cochain_complex_of(L), k)",
		},
		Conclusion: "cohomology_map(singular_cochain_complex_of(K), " +
			"    singular_cochain_pullback_of(K, f), " +
			"    k, " +
			"    s) = " +
			"cohomology_map(singular_cochain_complex_of(K), singular_cochain_pullback_of(K, g), k, s)",
	},
		func(
			a *Argument,
			K *Expr[SimplicialOps[singularSimplex]],
			L *Expr[SimplicialOps[Fun[Fun[Nat, Real], B]]],
			f, g *Arrow[A, B],
			h *Expr[Fun3[Nat, realChain, Fun[Fun[Nat, Real], B], Real]],
			k *Expr[Nat],
			s *Expr[Set[Fun[Fun[Fun[Nat, Real], B], Real]]],
			simplicialF, simplicialG, homotopy, class Fact,
		) {
			ring := real_ring.CommRingOn
			basedK := a.Simplified(
				GroupPremises(simplicial_set.MapSource.Read(simplicialF), realChainsBased.At(K)))
			basedL := a.Simplified(
				GroupPremises(simplicial_set.MapTarget.Read(simplicialF), realChainsBased.At(L)))
			chainMapF := a.Have(
				"the pushforward along f is a chain map from the chains of K to those of L",
				"chain_map(real_ring, "+
					"    simplicial_chain_complex(real_ring, K), "+
					"    simplicial_chain_complex(real_ring, L), "+
					"    λn:num. free_pushforward(real_ring, singular_map(f, n)))",
				By(chainMapPushforward, simplicialF, simplicial_chain.ChainMapOfSimplicialMap.Read(ring)))
			chainMapG := a.Have(
				"and so is the pushforward along g",
				"chain_map(real_ring, "+
					"    simplicial_chain_complex(real_ring, K), "+
					"    simplicial_chain_complex(real_ring, L), "+
					"    λn:num. free_pushforward(real_ring, singular_map(g, n)))",
				By(chainMapPushforward, simplicialG, simplicial_chain.ChainMapOfSimplicialMap.Read(ring)))
			transposed := a.Have(
				"the transpose of h is a cochain homotopy between the "+
					"pullbacks along f and g, the transposes of the two pushforwards",
				"cochain_homotopy(real_ring, "+
					"    singular_cochain_complex_of(L), "+
					"    singular_cochain_complex_of(K), "+
					"    singular_cochain_pullback_of(K, f), "+
					"    singular_cochain_pullback_of(K, g), "+
					"    free_dual_homotopy(real_ring, "+
					"        regular_module(real_ring), "+
					"        K.simplices, "+
					"        λn:num. λa:(((num → real) → A) → real). a, "+
					"        λn:num. λz:(((num → real) → B) → real). z, "+
					"        h))",
				Simp(Fwd(CochainsFreeDual), Rev(PullbackFreeDual)),
				By(
					basedL,
					chainMapF,
					chainMapG,
					homotopy,
					chain_complex.ChainMapHom,
					module.RegularModuleOn.Read(ring),
					free_complex_duality.FreeDualHomotopy.Read(basedK)))
			cochainsL := a.Have(
				"the cochains of L form a cochain complex",
				"cochain_complex(real_ring, singular_cochain_complex_of(L))",
				By(simplicial_set.MapTarget.Read(simplicialF), CochainComplex.At(L)))
			a.Show(
				"cochain-homotopic cochain maps induce the same map on cohomology",
				By(
					simplicial_set.MapSource.Read(simplicialF),
					CochainComplex.At(K),
					class,
					simplicialF,
					simplicialG,
					transposed,
					PullbackCochain,
					cochain_complex.HomotopicSameCohomologyMap.Read(cochainsL)))
		}),
})}

// PairingExtendsCochain — pairing with a cochain c is the linear functional
// on the k-chains of K that takes the value c(σ) at the generator of each
// simplex σ: it is the free lift of c into the reals, linear on the free
// module on the k-simplices, which the k-chains are.
var PairingExtendsCochain = pairingExtendsCochainThm{family.Add(registry.ProofEntry{
	Name: "PairingExtendsCochain",
	Key:  "prop_ebafe3f5dfe4ff47",
	Build: family.Theorem(Statement{
		Binders: "∀K:simplicial_ops((num → real) → A). ∀k:num. ∀c:(((num → real) → A) → real).",
		Conclusion: "module_homomorphism(real_ring, " +
			"    complex_module(simplicial_chain_complex(real_ring, K), k), " +
			"    regular_module(real_ring), " +
			"    «pairing»(c)) ∧ " +
			"(∀σ:((num → real) → A). «pairing»(c, delta_at(σ)) = c(σ))",
	}, func(
		a *Argument,
		K *Expr[SimplicialOps[singularSimplex]],
		k *Expr[Nat],
		c *Arrow[singularSimplex, Real],
	) {
		line := module.RegularModuleOn.Read(real_ring.CommRingOn)
		a.Show(
			"the k-chains are the free module on the k-simplices, on which the free lift of c is linear",
			Unfold(simplicial_chain.SimplicialChainComplexDef),
			By(
				set_basic.InUniv.Inst[Real](),
				resolution.FreeComplexModule,
				free_module.FreeLiftHom.Read(line).At(a.TermAs[Set[singularSimplex]]("K.simplices(k)"), c),
				pairingAtGenerator))
	}),
})}

// PairingCochainLinear — pairing with a k-chain z is linear in the cochain:
// it carries the sum and the scalar multiple of cochains, taken pointwise, to
// the sum and the multiple of the pairings. The pairing is the free lift,
// the finite sum over the support of z of the values of the cochain scaled by
// those of z, which is linear in the cochain.
var PairingCochainLinear = pairingCochainLinearThm{family.Add(registry.ProofEntry{
	Name: "PairingCochainLinear",
	Key:  "prop_d7e4a0e5befade50",
	Build: family.Theorem(Statement{
		Binders: "∀K:simplicial_ops((num → real) → A). " +
			"∀k:num. " +
			"∀z c d:(((num → real) → A) → real). " +
			"∀r:real.",
		Hypotheses: []string{"z ∈ simplicial_chain_complex(real_ring, K).terms(k)"},
		Conclusion: "«pairing»(singular_cochain_complex_of(K).add(c, d), z) = " +
			"«pairing»(c, z) + «pairing»(d, z) ∧ " +
			"«pairing»(singular_cochain_complex_of(K).smul(r, c), z) = r * «pairing»(c, z)",
	}, func(
		a *Argument,
		K *Expr[SimplicialOps[singularSimplex]],
		k *Expr[Nat],
		z, c, d *Arrow[singularSimplex, Real],
		_ *Expr[Real],
		chain Fact,
	) {
		a.Show(
			"the cochain operations are pointwise, and the free lift at a member of "+
				"the free module on the k-simplices is linear in the function it lifts",
			Simp(Fwd(ComplexOfDef)),
			By(
				a.Unfolded(chain, simplicial_chain.SimplicialChainComplexDef),
				set_basic.InUniv.Inst[Real](),
				resolution.FreeComplexFields,
				free_module.FreeLiftMapLinear.Read(module.RegularModuleOn.Read(real_ring.CommRingOn)).At(
					a.TermAs[Set[singularSimplex]]("K.simplices(k)"), z, c, d)))
	}),
})}

// CoboundaryPairing — for every K the coboundary is the transpose of the
// boundary under the pairing: ⟨δc, y⟩ = ⟨c, ∂y⟩ for every cochain c and
// every (k + 1)-chain y. The cochains are the dual of the chains, so δ is the
// transpose of ∂, which is linear from the (k + 1)-chains into the free
// module on all the simplices, where c is a real function; and a transpose is
// adjoint to its map under the pairing.
var CoboundaryPairing = coboundaryPairingThm{family.Add(registry.ProofEntry{
	Name: "CoboundaryPairing",
	Key:  "prop_e588510fca2dde18",
	Build: family.Theorem(Statement{
		Binders:    "∀K:simplicial_ops((num → real) → A). ∀k:num. ∀c y:(((num → real) → A) → real).",
		Hypotheses: []string{"y ∈ simplicial_chain_complex(real_ring, K).terms(k + 1)"},
		Conclusion: "«pairing»(singular_cochain_complex_of(K).d(k, c), y) = " +
			"«pairing»(c, simplicial_chain_complex(real_ring, K).d(k + 1, y))",
	}, func(
		a *Argument,
		K *Expr[SimplicialOps[singularSimplex]],
		k *Expr[Nat],
		c, y *Arrow[singularSimplex, Real],
		chain Fact,
	) {
		simplices := a.TermAs[Set[singularSimplex]]("K.simplices(k + 1)")
		everyFunction := a.Have(
			"c is a real function on all the simplices",
			"c ∈ fun_module(regular_module(real_ring).zero, regular_module(real_ring).carrier, 𝕌)",
			Simp(
				Fwd(function_module.FunModuleDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(real_ring.RealRingDef)),
			BySets())
		a.Show(
			"⟨δc, y⟩ = ⟨c, ∂y⟩",
			CalcEq(
				Leg(
					a.TermAs[Real]("«pairing»(hom_precompose(real_ring, "+
						"        regular_module(real_ring), "+
						"        K.simplices(k + 1), "+
						"        «boundary»(k + 1), "+
						"        c), "+
						"    y)"),
					"the cochains are the dual of the chains, whose coboundary is the transpose of the boundary",
					Simp(Fwd(CochainsFreeDual), Fwd(free_complex_duality.FreeDualComplexDef)),
					Basic()),
				FinalLeg(
					"the transpose is adjoint to the boundary under the pairing, the "+
						"boundary being linear into the free module on all the simplices",
					Unfold(simplicial_chain.SimplicialChainComplexDef),
					By(
						a.Unfolded(chain, simplicial_chain.SimplicialChainComplexDef),
						everyFunction,
						resolution.FreeComplexFields,
						module.RegularModuleOn.Read(real_ring.CommRingOn),
						boundaryExtendsFaceSums.At(K, simplices, a.TermAs[Nat]("k + 1")),
						free_module.HomPrecomposePairing.At(
							a.TermAs[module_record.RingOps[Real]]("real_ring"),
							a.TermAs[module_record.ModuleOps[Real, Real]]("regular_module(real_ring)"),
							simplices,
							a.TermAs[Set[singularSimplex]]("𝕌"),
							a.TermAs[Fun2[realChain, singularSimplex, Real]]("«boundary»(k + 1)"),
							y,
							c))),
			))
	}),
})}

// EdgeCoboundary — the coboundary of a 0-cochain at an edge of K is its value
// at the face opposite the first vertex minus its value at the face opposite
// the second: the alternating sum over the two faces of an edge.
var EdgeCoboundary = edgeCoboundaryThm{family.Add(registry.ProofEntry{
	Name: "EdgeCoboundary",
	Key:  "prop_9338ea92be2d6f25",
	Build: family.Theorem(Statement{
		Binders: "∀K:simplicial_ops((num → real) → A). " +
			"∀c:(((num → real) → A) → real). " +
			"∀σ:((num → real) → A).",
		Hypotheses: []string{"σ ∈ K.simplices(1)"},
		Conclusion: "singular_cochain_complex_of(K).d(0, c, σ) = c(K.d(1, 0, σ)) - c(K.d(1, 1, σ))",
	}, func(
		a *Argument,
		K *Expr[SimplicialOps[singularSimplex]],
		c *Expr[realCochain],
		σ *Expr[singularSimplex],
		edge Fact,
	) {
		indices := a.Have(
			"the faces of an edge are indexed by 0 and 1",
			"{i:num | i ≤ 0 + 1} = {0, 1}",
			BySets(a.Have(
				"the indices up to one are zero and one",
				"∀i:num. i ≤ 0 + 1 ⇔ i = 0 ∨ i = 1",
				ByArith())))
		a.Show(
			"the alternating sum over the two faces",
			Simp(Fwd(ComplexOfDef)),
			indices.Rw(),
			Simp(
				Fwd(real_sum.Clauses.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindC[Nat]())),
				Fwd(finite_set.FiniteRules.Inst[Nat]()),
				Fwd(set_basic.NotInEmpty.Inst[Nat]()),
				Fwd(set_basic.InSing.Inst[Nat]())),
			ByArith(edge))
	}),
})}

// RestrictedSetWhole — restricting a set of singular simplices of T to the
// whole space keeps it: a singular simplex of T is a continuous map of the
// standard simplex into T, so it carries the simplex into ⋃T; the restriction
// then keeps the simplices of K in each degree, and it keeps K's faces and
// degeneracies.
var RestrictedSetWhole = restrictedSetWholeThm{family.Add(registry.ProofEntry{
	Name: "RestrictedSetWhole",
	Key:  "prop_26903ea3838fa8bc",
	Build: family.Theorem(
		Statement{
			Binders:    "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A).",
			Hypotheses: []string{"∀k:num. K.simplices(k) ⊆ singular_simplices(T, k)"},
			Conclusion: "singular_restricted_set(K, ⋃T) = K",
		},
		func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			K *Expr[SimplicialOps[Fun[Fun[Nat, Real], A]]],
			singular Fact,
		) {
			inside := a.Have(
				"every singular simplex of T carries the standard simplex into the whole space",
				"∀k:num. ∀σ:((num → real) → A). σ ∈ singular_simplices(T, k) ⇒ image(σ, euclidean_simplex(k)) ⊆ ⋃T",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					b.FixAs[Fun[Fun[Nat, Real], A]]("σ")
					simplex := b.Assume()
					continuity := b.Conjuncts(
						b.Simplified(simplex, Fwd(singular_set.SingularSimplicesDef), Fwd(continuous.ContinuousHomSetDef)),
						"σ is a continuous map of the simplex, a subspace of ℝᵏ⁺¹, into T",
						"σ takes the junk value off the simplex")[0]
					b.Show(
						"so σ, carrying the points of its space, those of the "+
							"simplex, into those of T, carries the simplex into ⋃T",
						BySets(euclidean_simplex.SimplexSpace.At(k), continuous.MapsInto.Read(continuity)))
				}))
			kept := a.Have(
				"so restricting to it keeps the simplices of K in each degree",
				"∀k:num. "+
					"    {σ:(num → real) → A | σ ∈ K.simplices(k) ∧ image(σ, euclidean_simplex(k)) ⊆ ⋃T} = "+
					"    K.simplices(k)",
				BySets(inside, singular))
			a.Show(
				"and the faces and degeneracies are K's own",
				By(kept, singular_set.RestrictedSetDef, simplicial_set.SimplicialOpsData.Ext))
		}),
})}
