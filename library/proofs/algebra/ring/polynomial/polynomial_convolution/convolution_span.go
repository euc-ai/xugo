package polynomial_convolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvolutionHomogeneousSpan tests whether L times every polynomial of a
// given bidegree lies in an integer submodule. Pull the submodule back along
// multiplication by L. It suffices to check the monomials of that bidegree
// since every such polynomial is a finite integer combination of them.
var ConvolutionHomogeneousSpan = convolutionHomogeneousSpanThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionHomogeneousSpan",
	Key:  "prop_8adf76848ca02cbe",
	Build: family.Theorem(Statement{
		Binders: "∀k a b:num. ∀N:set((num → num) → int). ∀L P:((num → num) → int).",
		Hypotheses: []string{
			"submodule(int_ring, «convModule», N)",
			"L ∈ «convRing».carrier",
			"P ∈ «convRing».carrier",
			"«biPart»(a, b, P) = P",
			"∀μ:(num → num). " +
				"    μ ∈ monomials(«convVars») ∧ Σ_{i<k} μ(i) = a ∧ Σ_{i<k} μ(k + i) = b ⇒ " +
				"    «convRing».mul(L, «convBasis»(μ)) ∈ N",
		},
		Conclusion: "«convRing».mul(L, P) ∈ N",
		Abbrev: Abbrev{
			{Name: "T", Text: "preimage_on(«convModule».carrier, " +
				"    λQ:((num → num) → int). «convRing».mul(L, Q), " +
				"    N)"},
			{Name: "term", Text: "λμ:(num → num). fun_smul(int_ring.mul, P(μ), «convBasis»(μ))"},
		},
	},
		func(
			arg *Argument,
			k, a, b *Expr[Nat],
			N *Expr[Set[Fun[Fun[Nat, Nat], Int]]],
			L, P *Arrow[Fun[Nat, Nat], Int],
			sub, inL, inP, homogeneous, test Fact,
		) {
			type exponent = Fun[Nat, Nat]
			type polynomial = Fun[exponent, Int]
			Z := arg.TermAs[RingOps[Int]]("int_ring")
			vars := arg.TermAs[Set[Nat]]("«convVars»")
			monomials := arg.TermAs[Set[exponent]]("monomials(«convVars»)")
			R := arg.TermAs[RingOps[polynomial]]("«convRing»")
			constants := arg.TermAs[Fun[Int, polynomial]]("polynomial_algebra_const(int_ring)")
			linear := arg.Have(
				"Multiplication by L is linear over the integers",
				"module_homomorphism(int_ring, "+
					"    «convModule», "+
					"    «convModule», "+
					"    λQ:((num → num) → int). «convRing».mul(L, Q))",
				By(
					inL,
					hom_module.ScalarRestrictedProductLinear.At(Z, R, constants, L),
					polynomial_algebra.PolynomialAlgebraConstHom.At(Z, vars),
					int_ring.CommRingOn))
			preimage := arg.Have(
				"The polynomials whose products with L lie in N form a submodule",
				"submodule(int_ring, «convModule», «T»)",
				By(sub, module_homomorphism.HomPreimageSubmodule.Read(linear).At(N)))
			member := arg.Have(
				"P is a finitely supported polynomial in the two blocks of variables",
				"P ∈ polynomial_algebra(int_ring, «convVars»)",
				By(inP, polynomial_algebra.PolynomialAlgebraRingDef))
			expansion := arg.Have(
				"Expand P as a sum of its coefficients times the basis monomials",
				"P = module_sum(«convModule».add, «convModule».zero, fun_support(int_ring.zero, P), «term»)",
				Simp(
					Fwd(module_record.ScalarRestrictionDef),
					Fwd(module_record.RegularModuleDef),
					Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
				By(
					arg.Unfolded(member, polynomial_algebra.PolynomialAlgebraDef),
					free_module.FreeModuleExpand.Read(int_ring.CommRingOn).At(monomials, P)))
			parts := arg.Conjuncts(
				arg.Simplified(member, Fwd(polynomial_algebra.PolynomialAlgebraMember)),
				"The support of P is finite",
				"The support consists of monomials in the given variables",
				"Each coefficient belongs to the base ring")
			terms := arg.Have(
				"Every term of P belongs to the preimage",
				"∀μ:(num → num). μ ∈ fun_support(int_ring.zero, P) ⇒ «term»(μ) ∈ «T»",
				Derive(func(c *Argument) {
					μ := c.FixAs[exponent]("μ")
					nonzero := c.Assume()
					monomial := c.Have(
						"Only exponents of the given variables occur",
						"μ ∈ monomials(«convVars»)",
						BySets(nonzero, parts[1]))
					degree := c.Have(
						"The projection preserves this nonzero coefficient, so its monomial has bidegree (a, b)",
						"Σ_{i<k} μ(i) = a ∧ Σ_{i<k} μ(k + i) = b",
						By(homogeneous, nonzero, functions.InFunSupport.At(c.TermAs[Int]("int_ring.zero"), P, μ)))
					basis := c.Have(
						"The unit vector at μ is a polynomial",
						"«convBasis»(μ) ∈ polynomial_algebra(int_ring, «convVars»)",
						Simp(Fwd(polynomial_algebra.PolynomialAlgebraDef)),
						By(monomial, free_module.DeltaAtIn.Read(int_ring.CommRingOn).At(monomials, μ)))
					accepted := c.Have(
						"The monomial test puts this basis vector in the preimage",
						"«convBasis»(μ) ∈ «T»",
						Simp(Fwd(functions.PreimageOnDef)),
						BySets(basis, monomial, degree, test.At(μ)))
					coefficient := P.Apply(μ)
					delta := c.TermAs[polynomial]("«convBasis»(μ)")
					scale := c.Have(
						"Multiplication by a constant polynomial scales every coefficient",
						"«convModule».smul(P(μ), «convBasis»(μ)) = «term»(μ)",
						Simp(
							Fwd(module_record.ScalarRestrictionDef),
							Fwd(module_record.RegularModuleDef),
							Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
						By(
							basis,
							parts[2].At(μ),
							int_ring.CommRingOn,
							polynomial_algebra.PolynomialAlgebraConstMul.At(Z, vars, coefficient, delta),
							function_module.FunSmulDef))
					c.Show(
						"Scale the basis vector by its coefficient in P",
						scale.RwRev(),
						By(
							accepted,
							parts[2].At(μ),
							submodule.SubmoduleSmul.Read(preimage).AsFact().At(coefficient, delta)))
				}))
			sum := arg.Have(
				"The preimage contains the finite sum of the terms",
				"P ∈ «T»",
				By(
					parts[0],
					terms,
					expansion,
					preimage,
					submodule.SubmoduleModuleSum.Read(module_homomorphism.HomSource.Read(linear)).At(
						arg.TermAs[Set[polynomial]]("«T»"),
						arg.TermAs[Set[exponent]]("fun_support(int_ring.zero, P)"),
						arg.TermAs[Fun[exponent, polynomial]]("«term»"))))
			arg.Show(
				"Thus the product of L and P lies in N",
				BySets(sum))
		}),
})}
