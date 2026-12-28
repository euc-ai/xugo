package polynomial_convolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/weak_compositions"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvolutionPolynomialCoefficients places both blocks of variables,
// their diagonal products and the convolution coefficients in the
// integer polynomial ring. Each diagonal is finite since its first
// index lies in the first block.
var ConvolutionPolynomialCoefficients = convolutionPolynomialCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionPolynomialCoefficients",
	Key:  "prop_5b2b9fee15818749",
	Build: family.Theorem(Statement{
		Binders: "∀k:num.",
		Conclusion: "(∀n:num. " +
			"    n < k ⇒ «convX»(n) ∈ «convRing».carrier ∧ «convY»(n) ∈ «convRing».carrier) ∧ " +
			"(∀m:num. finite(«convDiag»(m))) ∧ " +
			"(∀m i:num. i ∈ «convDiag»(m) ⇒ «convTerm»(m, i) ∈ «convRing».carrier) ∧ " +
			"(∀m:num. «convCoeff»(m) ∈ «convRing».carrier)",
	},
		func(a *Argument, k *Expr[Nat]) {
			algebra := a.Have(
				"Polynomials over the integers form a commutative ring",
				"comm_ring_on(«convRing»)",
				By(polynomial_algebra.PolynomialAlgebraCommRingOn.Read(int_ring.CommRingOn)))
			inputs := a.Have(
				"Both input blocks consist of indeterminates of this ring",
				"∀n:num. n < k ⇒ «convX»(n) ∈ «convRing».carrier ∧ «convY»(n) ∈ «convRing».carrier",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					below := b.Assume()
					indices := b.Have(
						"The indices n and k + n are both below 2k",
						"n ∈ «convVars» ∧ k + n ∈ «convVars»",
						ByArith(below))
					b.Show(
						"Take the variables at these two indices",
						Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
						By(indices, polynomial_algebra.PolynomialAlgebraVarIn.Read(int_ring.CommRingOn)))
				}))
			finite := a.Have(
				"Each diagonal has finitely many first indices",
				"∀m:num. finite(«convDiag»(m))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					b.Show(
						"Restrict the first block to the diagonal",
						BySets(
							num_segment.FiniteBelowStrict.At(k),
							finite_set.FiniteSubset.At(
								b.TermAs[Set[Nat]]("«convDiag»(m)"), b.TermAs[Set[Nat]]("{i:num | i < k}"))))
				}))
			terms := a.Have(
				"The complementary indices select a variable from each block",
				"∀m i:num. i ∈ «convDiag»(m) ⇒ «convTerm»(m, i) ∈ «convRing».carrier",
				BySets(inputs, comm_ring.MulIn.Read(algebra)))
			a.Show(
				"Each coefficient is a finite sum of products in the same ring",
				SplitConj(
					Case(
						"The inputs and diagonal products are polynomials on the stated ranges",
						By(inputs, finite, terms)),
					Case(
						"Sum the products along each diagonal",
						a.ForEach(func(m *Expr[Nat]) Action {
							return ByModuleSum(comm_ring.AddMonoidOn.Read(algebra), finite.At(m), terms.At(m))
						}))))
		}),
})}

// ConvolutionIntegerModule lets the integers act on the polynomial ring
// by multiplication by constant polynomials.
var ConvolutionIntegerModule = convolutionIntegerModuleThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionIntegerModule",
	Key:  "prop_ca6ab29037fba280",
	Build: family.Theorem(Statement{
		Binders:    "∀k:num.",
		Conclusion: "module_on(int_ring, «convModule»)",
	}, func(d *Argument, k *Expr[Nat]) {
		type polynomial = IntegerPolynomial
		algebra := d.Have(
			"The integer polynomial ring is commutative",
			"comm_ring_on(«convRing»)",
			By(polynomial_algebra.PolynomialAlgebraCommRingOn.Read(int_ring.CommRingOn)))
		Z := d.TermAs[RingOps[Int]]("int_ring")
		R := d.TermAs[RingOps[polynomial]]("«convRing»")
		constants := d.TermAs[Fun[Int, polynomial]]("polynomial_algebra_const(int_ring)")
		d.Show(
			"Restrict the regular module along the inclusion of constants",
			By(
				algebra,
				hom_module.RestrictScalarsModuleOn.At(
					Z,
					R,
					constants,
					d.TermAs[module_record.ModuleOps[polynomial, polynomial]]("regular_module(«convRing»)")),
				module.RegularModuleOn.At(R),
				polynomial_algebra.PolynomialAlgebraConstHom.At(Z, d.TermAs[Set[Nat]]("«convVars»")),
				int_ring.CommRingOn))
	}),
})}

// WeakCompositionMonomial reads a weak composition as a finitely
// supported exponent vector on the first n indices.
var WeakCompositionMonomial = weakCompositionMonomialThm{family.Add(registry.ProofEntry{
	Name: "WeakCompositionMonomial",
	Key:  "prop_e104b5aba4339764",
	Build: family.Theorem(Statement{
		Binders:    "∀n q:num. ∀w:(num → num).",
		Hypotheses: []string{"w ∈ weak_compositions(n, q)"},
		Conclusion: "w ∈ monomials({j:num | j < n})",
	}, func(e *Argument, n, q *Expr[Nat], w *Arrow[Nat, Nat], composition Fact) {
		indices := e.TermAs[Set[Nat]]("{j:num | j < n}")
		support := e.Have(
			"The exponents vanish outside the first n positions",
			"fun_support(0, w) ⊆ {j:num | j < n}",
			Simp(Fwd(functions.FunSupportDef)),
			BySets(e.Unfolded(composition, weak_compositions.WeakCompositionsDef), nat_order.NotLessThan))
		e.Show(
			"The supporting interval is finite",
			By(
				support,
				num_segment.FiniteBelowStrict.At(n),
				finite_set.FiniteSubset.At(e.TermAs[Set[Nat]]("fun_support(0, w)"), indices),
				polynomial_algebra.MonomialsMember.At(indices, w)))
	}),
})}
