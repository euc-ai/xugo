package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitFiltration — when the constant shift has digit weight at least N,
// multiplying two vectors with a and b initial zero digits at P gives a
// vector with at least a + b initial zero digits there.
var BatchDigitFiltration = batchDigitFiltrationThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitFiltration",
	Key:  "prop_765945dad7b380ff",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N a b:num. ∀δ:complex. ∀v w:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"δ ∈ «digitLevel»(N, 0)",
			"v ∈ batch_digit_ideal(E, P, N, a)",
			"w ∈ batch_digit_ideal(E, P, N, b)",
		},
		Conclusion: "batch_product(N, δ, v, w) ∈ batch_digit_ideal(E, P, N, a + b)",
		Abbrev: Abbrev{
			{Name: "digitLevel", Text: "λk t:num. " +
				"    {z:complex | " +
				"        z ∈ nf_integers(E).carrier ∧ (z = &0 ∨ &k ≤ &N * real_of_int(nf_order(E, P, z)) + &t)}"},
			{Name: "pair", Text: "λi j r:num. λx y:complex. " +
				"    COND(i + j = r, x * y, COND(i + j = r + N, δ * (x * y), &0))"},
			{Name: "row", Text: "λr i:num. " +
				"    module_sum(complex_add, &0, {j:num | j < N}, λj:num. «pair»(i, j, r, v(i), w(j)))"},
			{Name: "coefficient", Text: "λr:num. module_sum(complex_add, &0, {i:num | i < N}, «row»(r))"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, a, b *Expr[Nat],
		δ *Expr[Complex],
		v, w *Arrow[Nat, Complex],
		host, shift, vIn, wIn Fact,
	) {
		vectors := BatchVectorsDef.At(E, N)
		first := arg.Have(
			"read the digit bound on each integral coefficient of v",
			"∀i:num. i < N ⇒ v(i) ∈ «digitLevel»(a, i)",
			BySets(arg.Unfolded(vIn, BatchDigitIdealDef), vectors))
		second := arg.Have(
			"read the digit bound on each integral coefficient of w",
			"∀j:num. j < N ⇒ w(j) ∈ «digitLevel»(b, j)",
			BySets(arg.Unfolded(wIn, BatchDigitIdealDef), vectors))
		sums := arg.Have(
			"the convolution sums meet the combined digit bound",
			"∀r:num. «coefficient»(r) ∈ «digitLevel»(a + b, r)",
			By(
				host,
				first,
				second,
				shift,
				At(number_field_places.OrderLevelConvolution, E, P, N, a, b, δ, v, w)))
		active := arg.Have(
			"the product keeps these sums below degree N",
			"∀r:num. r < N ⇒ batch_product(N, δ, v, w, r) ∈ «digitLevel»(a + b, r)",
			Derive(func(c *Argument) {
				r := c.FixAs[Nat]("r")
				below := c.Assume()
				c.Show(
					"use the coefficient sum in degree r",
					Simp(Fwd(BatchProductDef)),
					By(sums.At(r), below))
			}))
		tail := arg.Have(
			"the remaining coordinates vanish",
			"∀r:num. N ≤ r ⇒ batch_product(N, δ, v, w, r) = &0",
			Simp(Fwd(BatchProductDef)),
			ByArith())
		arg.Show(
			"the product is a batch vector at the required level",
			Simp(Fwd(BatchDigitIdealDef)),
			BySets(active, tail, vectors))
	}),
})}
