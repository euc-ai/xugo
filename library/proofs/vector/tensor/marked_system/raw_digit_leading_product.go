package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitLeadingProduct — the product of classes at levels a and b lies
// at level a + b. Multiplying their monomial representatives modulo the
// next level shows that the leading coefficient maps preserve this product.
var BatchDigitLeadingProduct = batchDigitLeadingProductThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitLeadingProduct",
	Key:  "prop_2544258563d5223e",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N a b:num. " +
			"∀δ:complex. " +
			"∀F:field_ops(num). " +
			"∀ρ:(complex → num). " +
			"∀f:((num → complex) → num). " +
			"∀β π:(num → num → num). " +
			"∀x y:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"N ≠ 0",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"∀c d:complex. " +
				"    c ∈ nf_integers(E).carrier ∧ d ∈ nf_integers(E).carrier ⇒ ρ(c * d) = F.mul(ρ(c), ρ(d))",
			"∀v w:(num → complex). v ∈ «I»(a) ∧ w ∈ «I»(b) ⇒ f(«product»(v, w)) = β(f(v), f(w))",
			"∀j:num. ∀v:(num → complex). ∀c:complex. " +
				"    (j = a ∨ j = b ∨ j = a + b) ∧ " +
				"    v ∈ «I»(j) ∧ " +
				"    c ∈ nf_integers(E).carrier ∧ " +
				"    «diff»(v, «digit»(j, c)) ∈ «I»(j + 1) ⇒ " +
				"    π(j, f(v)) = ρ(c)",
			"x ∈ image(f, «I»(a))",
			"y ∈ image(f, «I»(b))",
		},
		Conclusion: "β(x, y) ∈ image(f, «I»(a + b)) ∧ π(a + b, β(x, y)) = F.mul(π(a, x), π(b, y))",
		Abbrev: Abbrev{
			{Name: "I", Text: "λk:num. batch_digit_ideal(E, P, N, k)"},
			{Name: "digit", Text: "λj:num. λz:complex. λi:num. " +
				"    COND(i = rem(j, N), z * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
			{Name: "diff", Text: "λu t:(num → complex). λi:num. u(i) - t(i)"},
			{Name: "product", Text: "λv w:(num → complex). batch_product(N, δ, v, w)"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, a, b *Expr[Nat],
		δ *Expr[Complex],
		F *Expr[FieldOps[Nat]],
		ρ *Arrow[Complex, Nat],
		f *Arrow[Fun[Nat, Complex], Nat],
		β, π *Arrow2[Nat, Nat, Nat],
		x, y *Expr[Nat],
		host, prime, positive, integral, nonzero, uniformizer Fact,
		residueProduct, quotientProduct, leading, xIn, yIn Fact,
	) {
		v, representsX := arg.ObtainAs[Fun[Nat, Complex]](
			"Choose a representative of x at level a",
			"∃v:(num → complex). x = f(v) ∧ v ∈ «I»(a)",
			By(xIn, set_basic.InImage.At(f, arg.TermAs[Set[Fun[Nat, Complex]]]("«I»(a)"), x)))
		w, representsY := arg.ObtainAs[Fun[Nat, Complex]](
			"Choose a representative of y at level b",
			"∃w:(num → complex). y = f(w) ∧ w ∈ «I»(b)",
			By(yIn, set_basic.InImage.At(f, arg.TermAs[Set[Fun[Nat, Complex]]]("«I»(b)"), y)))
		weight := arg.Have(
			"The shift has enough weight for reduction at degree N",
			"δ = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, δ)) + &0",
			ByArith(uniformizer, real_int.OfNumBridge.At(arg.Ctx().Nat(1))))
		product := arg.TermAs[Fun[Nat, Complex]]("«product»(v, w)")
		productIn := arg.Have(
			"The filtration puts the product of the representatives at level a + b",
			"«product»(v, w) ∈ «I»(a + b)",
			By(
				host,
				integral,
				weight,
				representsX,
				representsY,
				BatchDigitFiltration.At(E, P, N, a, b, δ, v, w)))
		representsProduct := arg.Have(
			"This vector represents the product class",
			"β(x, y) = f(«product»(v, w))",
			By(Normalized, representsX, representsY, quotientProduct.At(v, w)))
		level := arg.TermAs[Set[Fun[Nat, Complex]]]("«I»(a + b)")
		arg.Show(
			"Pass the product and its leading coefficient to the classes",
			SplitConj(
				Case(
					"The product class belongs to the image of level a + b",
					By(representsProduct, productIn, set_image.FunInImage.At(f, level, product))),
				Case(
					"The leading coefficient at level a + b is the product of the two residues",
					Derive(func(p *Argument) {
						c, digitV := p.ObtainAs[Complex](
							"Lift the leading digit of v in degree rem(a, N)",
							"∃c:complex. c ∈ nf_integers(E).carrier ∧ «diff»(v, «digit»(a, c)) ∈ «I»(a + 1)",
							By(
								host,
								prime,
								positive,
								integral,
								nonzero,
								uniformizer,
								representsX,
								nat_div_mod.Division.At(a, N),
								BatchDigitLayerRepresentatives.At(
									E, P, N, p.TermAs[Nat]("div(a, N)"), p.TermAs[Nat]("rem(a, N)"), a, δ, v)))
						d, digitW := p.ObtainAs[Complex](
							"Lift the leading digit of w in degree rem(b, N)",
							"∃d:complex. d ∈ nf_integers(E).carrier ∧ «diff»(w, «digit»(b, d)) ∈ «I»(b + 1)",
							By(
								host,
								prime,
								positive,
								integral,
								nonzero,
								uniformizer,
								representsY,
								nat_div_mod.Division.At(b, N),
								BatchDigitLayerRepresentatives.At(
									E, P, N, p.TermAs[Nat]("div(b, N)"), p.TermAs[Nat]("rem(b, N)"), b, δ, w)))
						inputs := p.Have(
							"Read the residues of the two lifts on the input classes",
							"π(a, x) = ρ(c) ∧ π(b, y) = ρ(d)",
							By(representsX, representsY, digitV, digitW, leading.At(a, v, c), leading.At(b, w, d)))
						digitProduct := p.Have(
							"The product agrees with the lift of cd modulo the next level",
							"«diff»(«product»(v, w), «digit»(a + b, c * d)) ∈ «I»(a + b + 1)",
							By(
								host,
								prime,
								positive,
								integral,
								nonzero,
								uniformizer,
								digitV,
								digitW,
								BatchDigitGradedProduct.At(E, P, N, a, b, δ, c, d, v, w)))
						integers := p.Have(
							"The integers of E form a ring",
							"comm_ring_on(nf_integers(E))",
							By(host, number_field_places.IntegersCommRing))
						cdIn := p.Have(
							"The coefficient cd is integral",
							"c * d ∈ nf_integers(E).carrier",
							By(
								Normalized,
								host,
								digitV,
								digitW,
								number_field_places.HostComplexArithmetic.At(E),
								comm_ring.MulIn.Read(integers).AsFact().At(c, d)))
						output := p.Have(
							"Read the residue of cd on the product class",
							"π(a + b, β(x, y)) = ρ(c * d)",
							By(
								representsProduct,
								productIn,
								cdIn,
								digitProduct,
								leading.At(p.TermAs[Nat]("a + b"), product, p.TermAs[Complex]("c * d"))))
						p.Show(
							"Reduction preserves multiplication of integral coefficients",
							By(Normalized, output, inputs, digitV, digitW, residueProduct.At(c, d)))
					}))))
	}),
})}
