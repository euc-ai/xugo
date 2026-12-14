// universal_coefficient.go — over the reals, evaluating cocycles on cycles
// identifies the cohomology of a simplicial set's singular cochains with the
// full algebraic dual of the homology of its chains.
//
// The singular cochains are the dual, with real coefficients, of the real
// chains based by the identity on the simplices, and the singular
// evaluation is that dual's: so the class of a cocycle c evaluates on the
// class of a cycle z to ⟨c, z⟩, and the universal coefficient theorem over
// the field ℝ is the theorem for the dual of a based complex.

package singular_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_complex_duality"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_homology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/registry"
)

// EvaluationRepresentatives — the evaluation of a cohomology class s on a
// homology class t is the pairing of any cocycle c in s with any cycle z
// in t: s is the class of the cocycle c, t the class of the cycle z, and
// the class of a cocycle evaluates on the class of a cycle to their
// pairing.
var EvaluationRepresentatives = evaluationRepresentativesThm{family.Add(registry.ProofEntry{
	Name: "EvaluationRepresentatives",
	Key:  "prop_35e034c3c5721bd",
	Build: family.Theorem(Statement{
		Binders: "∀K:simplicial_ops((num → real) → A). " +
			"∀k:num. " +
			"∀s t:set(((num → real) → A) → real). " +
			"∀c z:(((num → real) → A) → real).",
		Hypotheses: []string{
			"simplicial_set(K)",
			"s ∈ cohomology_module(singular_cochain_complex_of(K), k).carrier",
			"t ∈ homology_module(simplicial_chain_complex(real_ring, K), k).carrier",
			"c ∈ s",
			"z ∈ t",
		},
		Conclusion: "singular_cohomology_evaluation(K, k, s, t) = «pairing»(c, z)",
	}, func(
		a *Argument,
		K *Expr[SimplicialOps[singularSimplex]],
		k *Expr[Nat],
		s, t *Expr[Set[realCochain]],
		c, z *Arrow[singularSimplex, Real],
		simplicial, sIn, tIn, cIn, zIn Fact,
	) {
		chains := a.TermAs[chain_complex.ComplexOps[Real, realChain]](
			"simplicial_chain_complex(real_ring, K)")
		cochains := a.TermAs[chain_complex.ComplexOps[Real, realCochain]]("singular_cochain_complex_of(K)")
		cochainComplex := a.Have(
			"the cochains of K form a cochain complex",
			"cochain_complex(real_ring, singular_cochain_complex_of(K))",
			By(simplicial, CochainComplex))
		chainComplex := a.Have(
			"and its chains a chain complex",
			"chain_complex(real_ring, simplicial_chain_complex(real_ring, K))",
			By(simplicial, simplicial_chain.ChainComplex.Read(real_ring.CommRingOn).At(K)))
		cocycle := a.Have(
			"c is a cocycle and s is its class",
			"c ∈ cocycles(singular_cochain_complex_of(K), k) ∧ "+
				"s = "+
				"left_coset(singular_cochain_complex_of(K).add, "+
				"    c, "+
				"    coboundaries(singular_cochain_complex_of(K), k))",
			By(
				sIn,
				cIn,
				cochain_complex.CohomologyClassOfMember.Read(cochainComplex).At(k, s, c),
				cochain_complex.CohomologyClassCarrier.At(cochains, k)))
		cycle := a.Have(
			"z is a cycle and t is its class",
			"z ∈ cycles(simplicial_chain_complex(real_ring, K), k) ∧ "+
				"t = "+
				"left_coset(simplicial_chain_complex(real_ring, K).add, "+
				"    z, "+
				"    boundaries(simplicial_chain_complex(real_ring, K), k))",
			By(
				tIn,
				zIn,
				chain_complex.HomologyClassOfMember.Read(chainComplex).At(k, t, z),
				chain_complex.HomologyClassCarrier.At(chains, k)))
		a.Show(
			"so the evaluation of s on t is that of the class of c on the class of z, their pairing",
			By(Normalized, simplicial, cocycle, cycle, EvaluationOfClasses.At(K, k, c, z)))
	}),
})}

// EvaluationOfClasses — the class of a cocycle c evaluates on the class of a
// cycle z to their pairing ⟨c, z⟩: the cochains are the dual of the real
// chains based by the simplices, the singular evaluation is the dual's, and
// that evaluation reads the pairing at representatives.
var EvaluationOfClasses = evaluationOfClassesThm{family.Add(registry.ProofEntry{
	Name: "EvaluationOfClasses",
	Key:  "prop_8873e8e3a3bc3c31",
	Build: family.Theorem(Statement{
		Binders: "∀K:simplicial_ops((num → real) → A). ∀k:num. ∀c z:(((num → real) → A) → real).",
		Hypotheses: []string{
			"simplicial_set(K)",
			"c ∈ cocycles(singular_cochain_complex_of(K), k)",
			"z ∈ cycles(simplicial_chain_complex(real_ring, K), k)",
		},
		Conclusion: "singular_cohomology_evaluation(K, k, «class of c», «class of z») = «pairing»(c, z)",
		Abbrev: Abbrev{
			{Name: "class of c", Text: "left_coset(singular_cochain_complex_of(K).add, " +
				"    c, " +
				"    coboundaries(singular_cochain_complex_of(K), k))"},
			{Name: "class of z", Text: "left_coset(simplicial_chain_complex(real_ring, K).add, " +
				"    z, " +
				"    boundaries(simplicial_chain_complex(real_ring, K), k))"},
		},
	}, func(
		a *Argument,
		K *Expr[SimplicialOps[singularSimplex]],
		k *Expr[Nat],
		c, z *Arrow[singularSimplex, Real],
		simplicial, cocycle, cycle Fact,
	) {
		based := a.Have(
			"the real chains of K are based by the identity on its simplices",
			"based_chain_complex(real_ring, "+
				"    simplicial_chain_complex(real_ring, K), "+
				"    K.simplices, "+
				"    λn:num. λa:(((num → real) → A) → real). a, "+
				"    λn:num. λa:(((num → real) → A) → real). a)",
			By(simplicial, realChainsBased.At(K)))
		a.Show(
			"the evaluation of the dual reads the pairing at representatives",
			Simp(Fwd(EvaluationDef), Fwd(CochainsFreeDual)),
			By(
				module.RegularModuleOn.Read(real_ring.CommRingOn),
				a.Simplified(cocycle, Fwd(CochainsFreeDual)),
				cycle,
				free_complex_duality.FreeDualEvaluationOfClasses.Read(based).At(
					a.TermAs[module_record.ModuleOps[Real, Real]]("regular_module(real_ring)"), k, c, z),
				module_record.RegularModuleDef))
	}),
})}

// UniversalCoefficient — over the reals, evaluating cocycles on cycles
// identifies the cohomology of a simplicial set's singular cochains with the
// full algebraic dual of the homology of its chains: the cochains are the
// dual of the real chains based by the simplices, the singular evaluation is
// the dual's, and over a field the evaluation of the dual of a based
// complex is an isomorphism onto the dual of its homology.
var UniversalCoefficient = universalCoefficientThm{family.Add(registry.ProofEntry{
	Name: "UniversalCoefficient",
	Key:  "prop_e57f206f95584e72",
	Reading: "No finite-dimensionality assumption is needed for real " +
		"coefficients. Surjectivity uses algebraic extension of linear functionals, " +
		"not a topological dual or a finite-dimensional duality theorem.",
	Build: family.Theorem(
		Statement{
			Binders:    "∀K:simplicial_ops((num → real) → A). ∀k:num.",
			Hypotheses: []string{"simplicial_set(K)"},
			Conclusion: "module_isomorphism(real_ring, " +
				"    cohomology_module(singular_cochain_complex_of(K), k), " +
				"    hom_module(real_ring, " +
				"        homology_module(simplicial_chain_complex(real_ring, K), k), " +
				"        regular_module(real_ring)), " +
				"    singular_cohomology_evaluation(K, k))",
		},
		func(a *Argument, K *Expr[SimplicialOps[singularSimplex]], k *Expr[Nat], simplicial Fact) {
			based := a.Have(
				"the real chains of K are based by the identity on its simplices",
				"based_chain_complex(real_ring, "+
					"    simplicial_chain_complex(real_ring, K), "+
					"    K.simplices, "+
					"    λn:num. λa:(((num → real) → A) → real). a, "+
					"    λn:num. λa:(((num → real) → A) → real). a)",
				By(simplicial, realChainsBased.At(K)))
			realField := a.Have(
				"the reals are a field",
				"ring_subfield(real_ring, real_field_ops.inv, real_ring.carrier)",
				By(Normalized, field.FieldRingSubfield.Read(real_field.FieldOn), real_field.RealFieldRing))
			a.Show(
				"the universal coefficient theorem for the dual of the based real chains, over the field ℝ",
				Simp(Fwd(CochainsFreeDual), Fwd(EvaluationDef)),
				By(
					realField,
					module.RegularModuleOn.Read(real_ring.CommRingOn),
					free_complex_duality.FreeDualUniversalCoefficient.Read(based).At(
						a.TermAs[module_record.ModuleOps[Real, Real]]("regular_module(real_ring)"),
						a.TermAs[Fun[Real, Real]]("real_field_ops.inv"),
						k)))
		}),
})}

// TopologicalUniversalCoefficient — evaluation identifies the real singular
// cohomology of a space with the full algebraic dual of its real singular
// homology by applying UniversalCoefficient to its singular simplicial set.
var TopologicalUniversalCoefficient = topologicalUniversalCoefficientThm{family.Add(registry.ProofEntry{
	Name: "TopologicalUniversalCoefficient",
	Key:  "prop_6c70462f88874024",
	Build: family.Theorem(
		"∀T:set(set(A)). ∀k:num. "+
			"    module_isomorphism(real_ring, "+
			"        cohomology_module(singular_cochain_complex(T), k), "+
			"        hom_module(real_ring, "+
			"            homology_module(singular_complex(real_ring, T), k), "+
			"            regular_module(real_ring)), "+
			"        singular_cohomology_evaluation(singular_set(T), k))",
		func(a *Argument, T *Expr[Set[Set[A]]], k *Expr[Nat]) {
			K := a.TermAs[SimplicialOps[singularSimplex]]("singular_set(T)")
			a.Show(
				"the singular chains and cochains are those of the singular simplicial set",
				Simp(Fwd(ComplexDef), Fwd(singular_homology.SingularComplexDef)),
				By(singular_set.SingularSimplicialSet.At(T), UniversalCoefficient.At(K, k)))
		}),
})}
