package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchProductFilteredCongruence — knowing each factor to k further
// levels determines the product to k further levels beyond the sum of
// their orders. Change one factor at a time and use multiplicativity
// of the filtration on each difference.
var BatchProductFilteredCongruence = batchProductFilteredCongruenceThm{family.Add(registry.ProofEntry{
	Name: "BatchProductFilteredCongruence",
	Key:  "prop_1923df5148e70220",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N a b k:num. " +
			"∀δ:complex. " +
			"∀v v' w w':(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"δ ∈ nf_integers(E).carrier",
			"δ = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, δ))",
			"v' ∈ «I»(a)",
			"w ∈ «I»(b)",
			"«diff»(v, v') ∈ «I»(a + k)",
			"«diff»(w, w') ∈ «I»(b + k)",
		},
		Conclusion: "«diff»(«mul»(v, w), «mul»(v', w')) ∈ «I»(a + b + k)",
		Abbrev: Abbrev{
			{Name: "I", Text: "λm:num. batch_digit_ideal(E, P, N, m)"},
			{Name: "diff", Text: "λu z:(num → complex). λi:num. u(i) - z(i)"},
			{Name: "sum", Text: "λu z:(num → complex). λi:num. u(i) + z(i)"},
			{Name: "mul", Text: "λu z:(num → complex). batch_product(N, δ, u, z)"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, a, b, k *Expr[Nat],
		δ *Expr[Complex],
		v, vPrime, w, wPrime *Arrow[Nat, Complex],
		host, integral, shift, vPrimeIn, wIn, vDiffIn, wDiffIn Fact,
	) {
		dv := arg.TermAs[Fun[Nat, Complex]]("«diff»(v, v')")
		dw := arg.TermAs[Fun[Nat, Complex]]("«diff»(w, w')")
		change := arg.Have(
			"split the change at the intermediate product of v' and w",
			"«diff»(«mul»(v, w), «mul»(v', w')) = «sum»(«mul»(«diff»(v, v'), w), «mul»(v', «diff»(w, w')))",
			Derive(func(arg *Argument) {
				cancel := arg.Have(
					"adding back a subtracted coefficient recovers the original",
					"∀x y:complex. x - y + y = x",
					ByArith())
				first := arg.Simplified(BatchProductAdditive.At(N, δ, dv, vPrime, w))
				second := arg.Simplified(BatchProductAdditive.At(N, δ, vPrime, dw, wPrime))
				arg.Show(
					"expand both sums and cancel the common product",
					Simp(Fwd(first), Fwd(second), Fwd(cancel)),
					ByArith())
			}))

		weight := arg.Have(
			"reduction of degree N preserves the required weight",
			"δ ∈ "+
				"{z:complex | "+
				"    z ∈ nf_integers(E).carrier ∧ (z = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, z)) + &0)}",
			ByArith(integral, shift))
		firstChange := arg.Have(
			"the change in the first factor gains b levels from w",
			"«mul»(«diff»(v, v'), w) ∈ «I»(a + b + k)",
			ByArith(
				host,
				weight,
				vDiffIn,
				wIn,
				BatchDigitFiltration.At(E, P, N, arg.TermAs[Nat]("a + k"), b, δ, dv, w)))
		secondChange := arg.Have(
			"the change in the second factor gains a levels from v'",
			"«mul»(v', «diff»(w, w')) ∈ «I»(a + b + k)",
			ByArith(
				host,
				weight,
				vPrimeIn,
				wDiffIn,
				BatchDigitFiltration.At(E, P, N, a, arg.TermAs[Nat]("b + k"), δ, vPrime, dw)))
		arg.Show(
			"add both changes at the same level",
			change.Rw(),
			By(host, firstChange, secondChange, BatchDigitIdealAdditive))
	}),
})}

// BatchProductCongruence — the digit class of a product is independent
// of the representatives. The integral batches form level zero.
var BatchProductCongruence = batchProductCongruenceThm{family.Add(registry.ProofEntry{
	Name: "BatchProductCongruence",
	Key:  "prop_f34f6f2660680260",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N j:num. " +
			"∀δ:complex. " +
			"∀v v' w w':(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",

			"δ ∈ nf_integers(E).carrier",
			"δ = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, δ))",
			"v' ∈ batch_vectors(E, N)",
			"w ∈ batch_vectors(E, N)",
			"«diff»(v, v') ∈ «ideal»",
			"«diff»(w, w') ∈ «ideal»",
		},
		Conclusion: "«diff»(«mul»(v, w), «mul»(v', w')) ∈ «ideal»",
		Abbrev: Abbrev{
			{Name: "ideal", Text: "batch_digit_ideal(E, P, N, j)"},
			{Name: "diff", Text: "λu z:(num → complex). λi:num. u(i) - z(i)"},
			{Name: "mul", Text: "λu z:(num → complex). batch_product(N, δ, u, z)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, j *Expr[Nat],
		δ *Expr[Complex],
		v, vPrime, w, wPrime *Arrow[Nat, Complex],
		host, integral, shift, vPrimeIn, wIn, vDiffIn, wDiffIn Fact,
	) {
		zero := a.TermAs[Nat]("0")
		a.Show(
			"apply the filtered product bound at level zero in both factors",
			ByArith(
				host,
				integral,
				shift,
				vPrimeIn,
				wIn,
				vDiffIn,
				wDiffIn,
				BatchDigitIdealZero.At(E, P, N),
				BatchProductFilteredCongruence.At(E, P, N, zero, zero, j, δ, v, vPrime, w, wPrime)))
	}),
})}
