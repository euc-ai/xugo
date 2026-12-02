// rational_inverse.go — Fourier coefficients as rational polynomials, inverted on a kernel class.

package group_cm_type

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/cyclotomic"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_gcd"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// complexRationalImage — the rational numbers of ℂ, the image of ℚ under ℂ's
// rational map, are exactly the rational reals: an integer k goes to the real
// k, since k ↦ &k is additive and takes 1 to 1 as the integer map is, so a
// fraction m/d goes to the quotient of the reals m and d.
var complexRationalImage = complexRationalImageThm{family.Add(registry.ProofEntry{
	Name: "complexRationalImage",
	Key:  "prop_5bcfb4ffb425771f",
	Build: family.Theorem(
		"∀z:complex. z ∈ rational_image(complex_field_ops) ⇔ (∃r:real. rational(r) ∧ z = &r)",
		func(a *Argument, z *Expr[Complex]) {
			fieldOps := a.TermAs[field.FieldOps[Complex]]("complex_field_ops")
			integerMap := a.Conjuncts(
				characteristic_zero.IntegerMapHom.Read(complex_field.CommRingOn),
				"the integer map takes ℤ into ℂ",
				"it takes 0 to 0",
				"it takes 1 to 1",
				"it keeps sums and products",
				"it keeps negatives",
				"and it is the only additive map taking 1 to 1")
			integers := a.Have(
				"an integer k goes to the real k: k ↦ &k is additive and takes 1 to 1",
				"∀k:int. integer_map(complex_ring, k) = &(real_of_int(k))",
				By(
					integerMap[5].At(a.TermAs[Fun[Int, Complex]]("λk:int. &(real_of_int(k))")),
					int_construction.AddBridge,
					int_construction.OfNumBridge.At(a.TermAs[Nat]("1")),
					complex_field.OfRealAdd,
					set_order.SubsetUniv))
			fractions := a.Have(
				"a rational r goes to the real r",
				"∀r:real. rational(r) ⇒ rational_map(complex_field_ops, r) = &r",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					isRational := b.Assume()
					m, d, fraction := b.Obtain2As[Int, Nat](
						"write r as an integer m over a positive natural d",
						"∃m:int. ∃d:num. 0 < d ∧ r = real_of_int(m) / &d",
						By(isRational, characteristic_zero.RationalIntegerFraction.At(r)))
					b.Show(
						"m/d goes to the image of m over the image of d, the reals m and d",
						By(
							fraction,
							complex_field.ComplexFieldRing,
							complex_field.ComplexCharacteristicZero,
							characteristic_zero.RationalMapFraction.Read(complex_field.FieldOn).At(m, d),
							integers.At(m),
							integers.At(b.TermAs[Int]("int_of_num(d)")),
							int_construction.OfNumBridge.At(d),
							complex_field.OfRealDiv.At(b.TermAs[Real]("real_of_int(m)"), b.TermAs[Real]("&d")),
							complex_field.ComplexDivDef))
				}))
			a.Show(
				"so the image of the rationals is the set of rational reals",
				By(
					fractions,
					characteristic_zero.RationalImageDef.At(fieldOps),
					set_basic.InImage.At(
						a.TermAs[Fun[Real, Complex]]("rational_map(complex_field_ops)"),
						a.TermAs[Set[Real]]("{r:real | rational(r)}"),
						z)))
		}),
})}

// complexEvalBelow — a complex polynomial P with no coefficient from n on takes
// at z the value Σ_{i<n} P(i)·zⁱ.
var complexEvalBelow = complexEvalBelowThm{family.Add(registry.ProofEntry{
	Name: "complexEvalBelow",
	Key:  "prop_ca6ee83b7c02b7b2",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀P:(num → complex). ∀z:complex.",
		Hypotheses: []string{"vec⟨n⟩(&0, P)"},
		Conclusion: "polynomial_eval(complex_add, &0, complex_mul, &1, P, z) = Σ_{i<n} P(i) * z ^ i",
	}, func(arg *Argument, n *Expr[Nat], P *Vec[Complex, DimN], z *Expr[Complex], length Fact) {
		arg.Show(
			"P is a complex polynomial, and below n its evaluation is the sum of its terms",
			By(
				length,
				polynomial.PolynomialOverDef.At(arg.TermAs[Complex]("&0"), arg.TermAs[Set[Complex]]("𝕌"), P),
				set_basic.InUniv,
				polynomial_evaluation.EvalBelow.Read(complex_field.CommRingOn).AsFact().At(n, P, z),
				num_segment.FiniteBelowStrict.At(n),
				module.ModuleSumIteratedOp.Read(comm_ring.AddMonoid.Read(complex_field.CommRing))))
	}),
})}

// fourierCoefficientPolynomial — when the values of χ on a finite group are
// powers of χ(g), the coefficients of a rational-valued function f at all
// the powers χʲ are the values of one rational polynomial P at the powers
// χ(g)ʲ: choose exponents a(t) with χ(t) = χ(g)^a(t), and let P(i) be the sum
// of f over the points with exponent i; gathering the coefficient by
// exponents gives P at χ(g)ʲ, since χ(t)ʲ = (χ(g)ʲ)^a(t).
var fourierCoefficientPolynomial = fourierCoefficientPolynomialThm{family.Add(registry.ProofEntry{
	Name: "fourierCoefficientPolynomial",
	Key:  "prop_5128e6e3f55e3465",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀f:(A → real). ∀χ:(A → complex). ∀g:A.",
		Hypotheses: []string{
			"finite(G.carrier)",
			"∀t:A. t ∈ G.carrier ⇒ rational(f(t))",
			"∀t:A. t ∈ G.carrier ⇒ ∃a:num. χ(t) = χ(g) ^ a",
		},
		Conclusion: "∃P:(num → complex). " +
			"    polynomial_over(&0, rational_image(complex_field_ops), P) ∧ " +
			"    (∀j:num. " +
			"        Σ_{t∈G.carrier} &(f(t)) * χ(t) ^ j = " +
			"        polynomial_eval(complex_add, &0, complex_mul, &1, P, χ(g) ^ j))",
	}, func(
		arg *Argument,
		G *Expr[GroupOps[A]],
		f *Arrow[A, Real],
		χ *Arrow[A, Complex],
		g *Expr[A],
		finite, rationalValues, powers Fact,
	) {
		carrier := arg.TermAs[Set[A]]("G.carrier")
		complexAdd := arg.TermAs[Op[Complex]]("complex_add")
		rationals := arg.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		zero := arg.TermAs[Complex]("&0")
		ring := complex_field.CommRing
		addition := comm_ring.MonoidalAdd.Read(ring)
		exponent, exponents := arg.ObtainAs[Fun[A, Nat]](
			"choose for each t in G an exponent a(t) with χ(t) = χ(g)^a(t)",
			"∃a:(A → num). ∀t:A. t ∈ G.carrier ⇒ χ(t) = χ(g) ^ a(t)",
			By(powers))
		_, bounded := arg.ObtainAs[Nat](
			"G is finite, so its exponents lie in an interval 0 .. m",
			"∃m:num. image(a, G.carrier) ⊆ 0 .. m",
			By(
				finite,
				finite_set.FiniteImage.At(exponent, carrier),
				num_segment.FiniteIffBounded.At(arg.TermAs[Set[Nat]]("image(a, G.carrier)"))))
		below := arg.Have(
			"every exponent is below m + 1",
			"∀t:A. t ∈ G.carrier ⇒ a(t) < m + 1",
			ByArith(
				bounded,
				set_image.ImageSubsetIff.At(exponent, carrier, arg.TermAs[Set[Nat]]("0 .. m")),
				num_segment.Membership))
		P, PDef := arg.LetAs[Fun[Nat, Complex]](
			"P",
			"λi:num. Σ_{t∈{t:A | t ∈ G.carrier ∧ a(t) = i}} &(f(t))")
		length := arg.Have(
			"P vanishes from m + 1 on, where the fibres of a are empty",
			"vec⟨m + 1⟩(&0, P)",
			Unfold(vec_space.VecDef),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				large := b.Assume()
				missed := b.Have(
					"no point of G has exponent i",
					"∀t:A. t ∈ G.carrier ⇒ a(t) ≠ i",
					ByArith(below, large))
				b.Show(
					"a sum over the empty fibre is 0",
					PDef.Rw(),
					By(
						missed,
						addition,
						comm_ring.NeutralAdd.Read(ring),
						monoidal.EqNeutral.At(
							complexAdd,
							b.TermAs[Set[A]]("{t:A | t ∈ G.carrier ∧ a(t) = i}"),
							b.TermAs[Fun[A, Complex]]("λt:A. &(f(t))"))))
			}))
		coefficients := arg.Have(
			"each P(i) is a sum of rationals carried into ℂ",
			"∀i:num. P(i) ∈ rational_image(complex_field_ops)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				fibre := b.TermAs[Set[A]]("{t:A | t ∈ G.carrier ∧ a(t) = i}")
				b.Show(
					"the real sum of f over the fibre is rational, and ℂ's rationals are the rational reals",
					PDef.Rw(),
					By(
						finite,
						rationalValues,
						finite_set.FiniteRestrict.At(carrier, b.TermAs[Set[A]]("λt:A. a(t) = i")),
						complex_field.OfRealSum.At(fibre, f),
						rational.RationalSum.At(fibre, f),
						complexRationalImage.At(
							b.TermAs[Complex]("&(Σ_{t∈{t:A | t ∈ G.carrier ∧ a(t) = i}} f(t))"))))
			}))
		over := arg.Have(
			"so P is a polynomial with rational coefficients",
			"polynomial_over(&0, rational_image(complex_field_ops), P)",
			By(Normalized, length, coefficients, polynomial.PolynomialOverDef.At(zero, rationals, P)))
		values := arg.Have(
			"at χ(g)ʲ the polynomial P takes the coefficient of f at χʲ",
			"∀j:num. "+
				"    Σ_{t∈G.carrier} &(f(t)) * χ(t) ^ j = "+
				"    polynomial_eval(complex_add, &0, complex_mul, &1, P, χ(g) ^ j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				z := b.TermAs[Complex]("χ(g) ^ j")
				raised := b.Have(
					"χ(t)ʲ is (χ(g)ʲ)^a(t), both being χ(g)^(a(t)·j)",
					"∀t:A. t ∈ G.carrier ⇒ &(f(t)) * (χ(g) ^ j) ^ a(t) = &(f(t)) * χ(t) ^ j",
					Derive(func(c *Argument) {
						t := c.FixAs[A]("t")
						tIn := c.Assume()
						e := c.TermAs[Nat]("a(t)")
						c.Show(
							"(χ(g)ʲ)^a(t) and (χ(g)^a(t))ʲ are both χ(g)^(a(t)·j)",
							By(
								tIn,
								exponents.At(t),
								comm_monoid.PowPow.Read(complex_field.MulMonoid).At(χ.Apply(g), j, e),
								comm_monoid.PowPow.Read(complex_field.MulMonoid).At(χ.Apply(g), e, j),
								nat_arith.MulSym.At(j, e)))
					}))
				b.Show(
					"gather the coefficient by exponents",
					CalcEq(
						Leg(
							b.TermAs[Complex]("Σ_{t∈G.carrier} &(f(t)) * (χ(g) ^ j) ^ a(t)"),
							"χ(t)ʲ is (χ(g)ʲ)^a(t)",
							By(
								raised,
								addition,
								monoidal.Congruence.At(
									complexAdd,
									carrier,
									b.TermAs[Fun[A, Complex]]("λt:A. &(f(t)) * χ(t) ^ j"),
									b.TermAs[Fun[A, Complex]]("λt:A. &(f(t)) * (χ(g) ^ j) ^ a(t)")))),
						Leg(
							b.TermAs[Complex]("Σ_{i<m + 1} P(i) * (χ(g) ^ j) ^ i"),
							"the points of G with exponent i make up P(i)",
							PDef.Rw(),
							By(
								finite,
								below,
								complex_field.ComplexFibreRegroup.At(
									carrier,
									b.TermAs[Set[Nat]]("{i:num | i < m + 1}"),
									exponent,
									b.TermAs[Fun[A, Complex]]("λt:A. &(f(t))"),
									b.TermAs[Fun[Nat, Complex]]("λi:num. (χ(g) ^ j) ^ i")))),
						FinalLeg(
							"P has no coefficient from m + 1 on, so the sum below m + 1 is P(χ(g)ʲ)",
							By(complexEvalBelow.At(proof.InhabitFrom(P, length), z)))))
			}))
		arg.Take(P)
		arg.Show(
			"P is the polynomial",
			By(over, values))
	}),
})}

// polynomialFourierPreimage — a rational polynomial Q evaluated at ψ(g) is,
// for every character ψ of a group, the coefficient at ψ of one
// rational-valued function u: u(s) is the sum of the (real, rational)
// coefficients Q(i) over the exponents i with gⁱ = s, and gathering the
// coefficient of u by exponents gives Σ_i Q(i)·ψ(gⁱ) = Σ_i Q(i)·ψ(g)ⁱ =
// Q(ψ(g)).
var polynomialFourierPreimage = polynomialFourierPreimageThm{family.Add(registry.ProofEntry{
	Name: "polynomialFourierPreimage",
	Key:  "prop_aece508366e38bc6",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀Q:(num → complex). ∀g:A.",
		Hypotheses: []string{
			"group_on(G)",
			"g ∈ G.carrier",
			"polynomial_over(&0, rational_image(complex_field_ops), Q)",
		},
		Conclusion: "∃u:(A → real). " +
			"    (∀t:A. t ∈ G.carrier ⇒ rational(u(t))) ∧ " +
			"    (∀ψ:(A → complex). " +
			"        group_character(G, ψ) ⇒ " +
			"        Σ_{s∈G.carrier} &(u(s)) * ψ(s) = " +
			"        polynomial_eval(complex_add, &0, complex_mul, &1, Q, ψ(g)))",
	}, func(
		arg *Argument,
		G *Expr[GroupOps[A]],
		Q *Arrow[Nat, Complex],
		g *Expr[A],
		grp group.GroupFact[on.G],
		gIn, rationalCoefficients Fact,
	) {
		rationals := arg.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		zero := arg.TermAs[Complex]("&0")
		d, length := arg.ObtainAs[Nat](
			"Q has no coefficient from some d on",
			"∃d:num. vec⟨d⟩(&0, Q)",
			By(rationalCoefficients, polynomial.PolynomialOverDef.At(zero, rationals, Q)))
		realCoefficients := arg.Have(
			"each coefficient of Q is a rational real",
			"∀i:num. rational(re(Q(i))) ∧ Q(i) = &(re(Q(i)))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"Q(i) lies in ℂ's rationals, the rational reals, and re reads the real back",
					By(
						rationalCoefficients,
						polynomial.CoefficientIn.At(zero, rationals, Q, i),
						complexRationalImage.At(Q.Apply(i)),
						complex_field.PartsOfReal))
			}))
		u, uDef := arg.LetAs[Fun[A, Real]](
			"u",
			"λs:A. Σ_{i∈{i:num | i < d ∧ monoid_pow(G.mul, G.one, g, i) = s}} re(Q(i))")
		rationalValues := arg.Have(
			"each u(t) is a sum of rationals",
			"∀t:A. t ∈ G.carrier ⇒ rational(u(t))",
			Derive(func(b *Argument) {
				b.FixAs[A]("t")
				b.Show(
					"u(t) sums rational coefficients",
					uDef.Rw(),
					By(
						realCoefficients,
						rational.RationalSum.At(
							b.TermAs[Set[Nat]]("{i:num | i < d ∧ monoid_pow(G.mul, G.one, g, i) = t}"),
							b.TermAs[Fun[Nat, Real]]("λi:num. re(Q(i))"))))
			}))
		fibres := arg.Have(
			"&u(s) is the sum of the coefficients Q(i) over the exponents i with gⁱ = s",
			"∀s:A. &(u(s)) = Σ_{i∈{i:num | i < d ∧ monoid_pow(G.mul, G.one, g, i) = s}} Q(i)",
			Derive(func(b *Argument) {
				b.FixAs[A]("s")
				fibre := b.TermAs[Set[Nat]]("{i:num | i < d ∧ monoid_pow(G.mul, G.one, g, i) = s}")
				b.Show(
					"& carries the finite real sum to the sum of the coefficients",
					uDef.Rw(),
					By(
						realCoefficients,
						num_segment.FiniteBelowStrict.At(d),
						finite_set.FiniteRestrict.At(
							b.TermAs[Set[Nat]]("{i:num | i < d}"),
							b.TermAs[Set[Nat]]("λi:num. monoid_pow(G.mul, G.one, g, i) = s")),
						complex_field.OfRealSum.At(fibre, b.TermAs[Fun[Nat, Real]]("λi:num. re(Q(i))"))))
			}))
		values := arg.Have(
			"for every character ψ the coefficient of u at ψ is Q(ψ(g))",
			Statement{
				Binders:    "∀ψ:(A → complex).",
				Hypotheses: []string{"group_character(G, ψ)"},
				Conclusion: "Σ_{s∈G.carrier} &(u(s)) * ψ(s) = " +
					"polynomial_eval(complex_add, &0, complex_mul, &1, Q, ψ(g))",
			},
			Derive(func(b *Argument) {
				ψ := b.FixAs[Fun[A, Complex]]("ψ")
				character := b.Assume()
				value := b.TermAs[Complex]("ψ(g)")
				powers := b.Have(
					"ψ takes gⁱ to ψ(g)ⁱ",
					"∀i:num. ψ(monoid_pow(G.mul, G.one, g, i)) = ψ(g) ^ i",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Show(
							"a character is a homomorphism into the nonzero complex numbers",
							By(
								character,
								gIn,
								group_character.GroupCharacterDef.At(G, ψ),
								group_homomorphism.MapPow.At(
									G,
									c.TermAs[GroupOps[Complex]]("field_units(complex_field_ops)"),
									ψ,
									g,
									i),
								roots_of_unity.FieldUnitsDef))
					}))
				b.Show(
					"gather the coefficient of u by exponents",
					CalcEq(
						Leg(
							b.TermAs[Complex](
								"Σ_{s∈G.carrier} (Σ_{i∈{i:num | i < d ∧ monoid_pow(G.mul, G.one, g, i) = s}} Q(i)) * ψ(s)"),
							"&u(s) is the fibre total of Q over s",
							By(fibres)),
						Leg(
							b.TermAs[Complex]("Σ_{i<d} Q(i) * ψ(monoid_pow(G.mul, G.one, g, i))"),
							"the fibres of i ↦ gⁱ over the points of G partition the exponents below d",
							By(
								gIn,
								num_segment.FiniteBelowStrict.At(d),
								group.PowIn.Read(grp),
								complex_field.ComplexFibreRegroup.At(
									b.TermAs[Set[Nat]]("{i:num | i < d}"),
									b.TermAs[Set[A]]("G.carrier"),
									b.TermAs[Fun[Nat, A]]("λi:num. monoid_pow(G.mul, G.one, g, i)"),
									Q,
									ψ))),
						Leg(
							b.TermAs[Complex]("Σ_{i<d} Q(i) * ψ(g) ^ i"),
							"ψ(gⁱ) is ψ(g)ⁱ",
							By(powers)),
						FinalLeg(
							"Q has no coefficient from d on, so the sum below d is Q(ψ(g))",
							By(complexEvalBelow.At(proof.InhabitFrom(Q, length), value)))))
			}))
		arg.Take(u)
		arg.Show(
			"u is the function",
			By(rationalValues, values))
	}),
})}

// kernelConjugate — homomorphisms into the nonzero complex numbers with one
// kernel take conjugate values: ψ(g) has the minimal polynomial of χ(g) over
// ℚ. Each is trivial where the other is, so ψ = χʲ and χ = ψⁱ; then
// χ(g) = χ(g)^(j·i), and χ(g), not zero, is a (j·i − 1)-th root of unity, j
// being prime to j·i − 1. By the cyclotomic theorem its j-th power, which is
// ψ(g), is conjugate to it.
var kernelConjugate = kernelConjugateThm{family.Add(registry.ProofEntry{
	Name: "kernelConjugate",
	Key:  "prop_d7ea0edc02119eec",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀χ ψ:(A → complex). ∀g:A.",
		Hypotheses: []string{
			"finite(G.carrier)",
			"group_homomorphism(G, field_units(complex_field_ops), χ)",
			"group_homomorphism(G, field_units(complex_field_ops), ψ)",
			"∀t:A. t ∈ G.carrier ⇒ (ψ(t) = &1 ⇔ χ(t) = &1)",
			"g ∈ G.carrier",
		},
		Conclusion: "minimal_polynomial(complex_field_ops, rational_image(complex_field_ops), ψ(g)) = " +
			"minimal_polynomial(complex_field_ops, rational_image(complex_field_ops), χ(g))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		χ, ψ *Arrow[A, Complex],
		g *Expr[A],
		finite, homχ, homψ, sameKernel, gIn Fact,
	) {
		multiplication := complex_field.MulMonoid
		ω := χ.Apply(g)
		j, power := a.ObtainAs[Nat](
			"ψ is trivial where χ is, so ψ = χʲ for some j > 0",
			"∃j:num. 0 < j ∧ (∀t:A. t ∈ G.carrier ⇒ ψ(t) = χ(t) ^ j)",
			By(finite, homχ, homψ, sameKernel, group_character.CharacterKernelPower.At(G, χ, ψ)))
		i, inverse := a.ObtainAs[Nat](
			"χ is trivial where ψ is, so χ = ψⁱ for some i > 0",
			"∃i:num. 0 < i ∧ (∀t:A. t ∈ G.carrier ⇒ χ(t) = ψ(t) ^ i)",
			By(finite, homχ, homψ, sameKernel, group_character.CharacterKernelPower.At(G, ψ, χ)))
		jParts := a.Conjuncts(
			power,
			"j is positive",
			"ψ is χʲ on G")
		iParts := a.Conjuncts(
			inverse,
			"i is positive",
			"χ is ψⁱ on G")
		n := a.TermAs[Nat]("j * i - 1")
		one := a.TermAs[Nat]("1")
		exponent := a.Have(
			"j·i is positive, so j·i − 1 + 1 = j·i",
			"j * i - 1 + 1 = j * i",
			ByArith(jParts[0], iParts[0]))
		modulus := a.Have(
			"χ(g) has modulus 1",
			"|χ(g)| = &1",
			By(finite, homχ, gIn, group_character.CharacterUnitModulus.At(G, χ, g)))
		root := a.Have(
			"χ(g) = ψ(g)ⁱ = χ(g)^(j·i), and χ(g) is not zero, so χ(g)^(j·i − 1) = 1",
			"χ(g) ^ (j * i - 1) = &1",
			ByArith(
				modulus,
				gIn,
				iParts[1].At(g),
				jParts[1].At(g),
				exponent,
				comm_monoid.PowPow.Read(multiplication).At(ω, j, i),
				comm_monoid.PowAdd.Read(multiplication).At(ω, n, one),
				comm_monoid.PowOne.Read(multiplication).At(ω)))
		coprime := a.Have(
			"j is prime to j·i − 1: a common divisor of the two divides j·i, so it divides 1",
			"nat_coprime(j, j * i - 1)",
			Simp(Fwd(nat_gcd.Coprime)),
			Derive(func(b *Argument) {
				d := b.FixAs[Nat]("d")
				common := b.Assume()
				b.Show(
					"d divides j·i = (j·i − 1) + 1 and j·i − 1, hence 1",
					By(
						exponent,
						common,
						nat_divides.DividesMul.At(d, j, i),
						nat_divides.DividesAddCancel.At(d, n, one),
						nat_divides.DividesOne.At(d)))
			}))
		a.Show(
			"ψ(g) = χ(g)ʲ, the j-th power of a (j·i − 1)-th root "+
				"of unity with j prime to j·i − 1, is conjugate to χ(g)",
			By(
				complex_field.ComplexFieldCharacteristicZero,
				gIn,
				jParts[1].At(g),
				root,
				coprime,
				set_basic.InUniv.At(ω),
				cyclotomic.RootOfUnityCoprimeConjugate.Read(complex_field.FieldOn).AsFact().At(ω, n, j)))
	}),
})}

// rationalKernelInverse — for a rational function f on a finite
// group whose Fourier coefficient at a character χ is not zero, one rational
// function u has coefficient times f's equal to 1 at every character with the
// kernel of χ. The values of χ are powers of ω = χ(g), and f's coefficient at
// χʲ is P(ωʲ) for one rational polynomial P. As P(ω) ≠ 0, P has an inverse
// polynomial Q over ℚ, inverting it at ω and at every conjugate of ω. A
// character ψ with the kernel of χ is a power χʲ, so f's coefficient at ψ is
// P(ψ(g)), with ψ(g) conjugate to ω; u is the rational function whose
// coefficient at each character ψ is Q(ψ(g)).
var rationalKernelInverse = rationalKernelInverseThm{family.Add(registry.ProofEntry{
	Name: "rationalKernelInverse",
	Key:  "prop_6a138c4629594b67",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀f:(A → real). ∀χ:(A → complex).",
		Hypotheses: []string{
			"finite(G.carrier)",
			"∀t:A. t ∈ G.carrier ⇒ rational(f(t))",
			"group_character(G, χ)",
			"Σ_{t∈G.carrier} &(f(t)) * χ(t) ≠ &0",
		},
		Conclusion: "∃u:(A → real). " +
			"    (∀t:A. t ∈ G.carrier ⇒ rational(u(t))) ∧ " +
			"    (∀ψ:(A → complex). " +
			"        group_character(G, ψ) ∧ (∀t:A. t ∈ G.carrier ⇒ (ψ(t) = &1 ⇔ χ(t) = &1)) ⇒ " +
			"        (Σ_{s∈G.carrier} &(u(s)) * ψ(s)) * Σ_{t∈G.carrier} &(f(t)) * ψ(t) = &1)",
	}, func(
		arg *Argument,
		G *Expr[GroupOps[A]],
		f *Arrow[A, Real],
		χ *Arrow[A, Complex],
		finite, rationalValues, character, nonzero Fact,
	) {
		carrier := arg.TermAs[Set[A]]("G.carrier")
		rationals := arg.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		complexAdd := arg.TermAs[Op[Complex]]("complex_add")
		addition := comm_ring.MonoidalAdd.Read(complex_field.CommRing)
		multiplication := complex_field.MulMonoid
		homχ := arg.Have(
			"χ is a homomorphism into the nonzero complex numbers",
			"group_homomorphism(G, field_units(complex_field_ops), χ)",
			By(character, group_character.GroupCharacterDef.At(G, χ)))
		g, generator := arg.UnpackAs[A](
			GroupPremises(finite, homχ, group_character.CharacterValuePowers.At(G, χ)),
			"g")
		generatorParts := arg.Conjuncts(
			generator,
			"g lies in G",
			"every value of χ is a power of χ(g)")
		gIn := generatorParts[0]
		ω := χ.Apply(g)
		P, coefficients := arg.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(
				finite, rationalValues, generatorParts[1], fourierCoefficientPolynomial.At(G, f, χ, g)),
			"P")
		coefficientParts := arg.Conjuncts(
			coefficients,
			"P has rational coefficients",
			"f's coefficient at χʲ is P(χ(g)ʲ)")
		pOver, values := coefficientParts[0], coefficientParts[1]
		atχ := arg.Simplified(values.At(arg.TermAs[Nat]("1")), Fwd(comm_monoid.PowOne.Read(multiplication)))
		nonzeroAtω := arg.Have(
			"P(χ(g)) is f's coefficient at χ, which is not zero",
			"polynomial_eval(complex_add, &0, complex_mul, &1, P, χ(g)) ≠ &0",
			By(nonzero, atχ))
		rationalField := arg.Have(
			"ℚ is a subfield of ℂ",
			"subfield(complex_field_ops, rational_image(complex_field_ops))",
			By(
				complex_field.ComplexFieldCharacteristicZero,
				characteristic_zero.RationalEmbedding.Read(complex_field.FieldOn)))
		algebraic := arg.Have(
			"χ(g), a character value, is algebraic over ℚ",
			"algebraic_over(complex_field_ops, rational_image(complex_field_ops), χ(g))",
			By(finite, homχ, gIn, group_character.CharacterValueAlgebraic.At(G, χ, g)))
		Q, inverse := arg.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(
				rationalField,
				algebraic,
				pOver,
				nonzeroAtω,
				algebraic_element.AdjoinPolynomialInverse.Read(complex_field.FieldOn).At(
					rationals,
					arg.MemberOf[on.Any](ω, set_basic.InUniv.At(ω)),
					P)),
			"Q")
		inverseParts := arg.Conjuncts(
			inverse,
			"Q has rational coefficients",
			"Q inverts P at every conjugate of χ(g)")
		u, preimage := arg.UnpackAs[Fun[A, Real]](
			GroupPremises(
				inverseParts[0],
				polynomialFourierPreimage.Read(group_homomorphism.Source.Read(homχ)).At(
					Q, arg.MemberOf[on.Any](g, gIn))),
			"u")
		preimageParts := arg.Conjuncts(
			preimage,
			"u is rational-valued",
			"u's coefficient at a character ψ is Q(ψ(g))")
		kernelClass := arg.Have(
			"at a character ψ with the kernel of χ, u's coefficient times f's is 1",
			Statement{
				Binders: "∀ψ:(A → complex).",
				Hypotheses: []string{
					"group_character(G, ψ)",
					"∀t:A. t ∈ G.carrier ⇒ (ψ(t) = &1 ⇔ χ(t) = &1)",
				},
				Conclusion: "(Σ_{s∈G.carrier} &(u(s)) * ψ(s)) * Σ_{t∈G.carrier} &(f(t)) * ψ(t) = &1",
			},
			Derive(func(b *Argument) {
				ψ := b.FixAs[Fun[A, Complex]]("ψ")
				assumed := b.Conjuncts(
					b.Assume(),
					"ψ is a character",
					"ψ has the kernel of χ")
				ψCharacter, sameKernel := assumed[0], assumed[1]
				ψω := b.TermAs[Complex]("ψ(g)")
				homψ := b.Have(
					"ψ is a homomorphism into the nonzero complex numbers",
					"group_homomorphism(G, field_units(complex_field_ops), ψ)",
					By(ψCharacter, group_character.GroupCharacterDef.At(G, ψ)))
				_, power := b.ObtainAs[Nat](
					"ψ is trivial where χ is, so ψ is a power χʲ",
					"∃j:num. ∀t:A. t ∈ G.carrier ⇒ ψ(t) = χ(t) ^ j",
					By(finite, homχ, homψ, sameKernel, group_character.CharacterKernelPower.At(G, χ, ψ)))
				coefficient := b.Have(
					"f's coefficient at ψ = χʲ is P(χ(g)ʲ) = P(ψ(g))",
					"Σ_{t∈G.carrier} &(f(t)) * ψ(t) = polynomial_eval(complex_add, &0, complex_mul, &1, P, ψ(g))",
					CalcEq(
						Leg(
							b.TermAs[Complex]("Σ_{t∈G.carrier} &(f(t)) * χ(t) ^ j"),
							"ψ is χʲ on G",
							By(
								power,
								addition,
								monoidal.Congruence.At(
									complexAdd,
									carrier,
									b.TermAs[Fun[A, Complex]]("λt:A. &(f(t)) * ψ(t)"),
									b.TermAs[Fun[A, Complex]]("λt:A. &(f(t)) * χ(t) ^ j")))),
						Leg(
							b.TermAs[Complex]("polynomial_eval(complex_add, &0, complex_mul, &1, P, χ(g) ^ j)"),
							"f's coefficient at χʲ is P(χ(g)ʲ)",
							By(values)),
						FinalLeg(
							"χ(g)ʲ is ψ(g)",
							By(gIn, power.At(g)))))
				inverseAtψ := b.Have(
					"ψ(g) is conjugate to χ(g), so Q inverts P at ψ(g) too",
					"polynomial_eval(complex_add, &0, complex_mul, &1, P, ψ(g)) * "+
						"polynomial_eval(complex_add, &0, complex_mul, &1, Q, ψ(g)) = "+
						"&1",
					By(
						finite,
						homχ,
						homψ,
						sameKernel,
						gIn,
						inverseParts[1].At(ψω),
						set_basic.InUniv.At(ψω),
						group_character.CharacterValueAlgebraic.At(G, ψ, g),
						kernelConjugate.At(G, χ, ψ, g)))
				b.Show(
					"u's coefficient at ψ is Q(ψ(g)) and f's is P(ψ(g)), whose product is 1",
					By(
						ψCharacter,
						preimageParts[1].At(ψ),
						coefficient,
						inverseAtψ,
						comm_monoid.Comm.Read(multiplication).At(
							b.TermAs[Complex]("polynomial_eval(complex_add, &0, complex_mul, &1, Q, ψ(g))"),
							b.TermAs[Complex]("polynomial_eval(complex_add, &0, complex_mul, &1, P, ψ(g))"))))
			}))
		arg.Take(u)
		arg.Show(
			"u is the function",
			By(preimageParts[0], kernelClass))
	}),
})}
