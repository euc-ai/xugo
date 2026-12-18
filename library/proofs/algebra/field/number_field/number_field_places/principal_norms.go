// principal_norms.go — the norm of a principal ideal across an extension of
// hosts: the two hosts share their rationals, the absolute norm of an element of
// F computed in E is its norm in F raised to [E : F], and the multiplicity of a
// rational prime p in the norm of x𝒪_K is the sum of f(Q)·ord_Q(x) over the
// primes Q of K above p.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// MapPowOn — a map that keeps the identity and is multiplicative on a set closed
// under the operation keeps the powers of the set's elements: by induction on
// the exponent, each power stays in the set and maps to the power of the image.
var MapPowOn = mapPowOnThm{family.Add(registry.ProofEntry{
	Name: "MapPowOn",
	Key:  "prop_1db7bc03adbbbc03",
	Build: family.Theorem(Statement{
		Binders: "∀op:(A → A → A). ∀e:A. ∀op₂:(B → B → B). ∀e₂:B. ∀h:(A → B). ∀c:set(A). ∀x:A. ∀n:num.",
		Hypotheses: []string{
			"e ∈ c",
			"∀u v:A. u ∈ c ∧ v ∈ c ⇒ op(u, v) ∈ c",
			"x ∈ c",
			"h(e) = e₂",
			"∀u v:A. u ∈ c ∧ v ∈ c ⇒ h(op(u, v)) = op₂(h(u), h(v))",
		},
		Conclusion: "monoid_pow(op, e, x, n) ∈ c ∧ " +
			"h(monoid_pow(op, e, x, n)) = monoid_pow(op₂, e₂, h(x), n)",
	}, func(
		a *Argument,
		op *Arrow2[A, A, A],
		e *Expr[A],
		op2 *Arrow2[B, B, B],
		e2 *Expr[B],
		h *Arrow[A, B],
		c *Expr[Set[A]],
		x *Expr[A],
		identityIn, closed, xIn, keepsIdentity, multiplicative Fact,
	) {
		a.Induct("n")
		a.Base(
			"the zeroth powers are the identities",
			By(
				Normalized,
				identityIn,
				keepsIdentity,
				comm_monoid.MonoidPowDef.Inst[A](),
				comm_monoid.MonoidPowDef.Inst[B]()))
		a.Step(
			"one more factor x stays in c and maps to one more factor h(x)",
			func(b *Argument, ih Fact) {
				b.Show(
					"multiply the power by x on both sides",
					By(
						ih,
						closed,
						xIn,
						multiplicative,
						comm_monoid.MonoidPowDef.Inst[A](),
						comm_monoid.MonoidPowDef.Inst[B]()))
			})
	}),
})}

// ExtensionRationals — an extension of hosts F ⊆ E has one field of rationals:
// the rational maps of F and E agree on every rational, n/d being the same
// quotient of integers in both, so their images agree.
var ExtensionRationals = extensionRationalsThm{family.Add(registry.ProofEntry{
	Name: "ExtensionRationals",
	Key:  "prop_a4e73b14c9b9ee28",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
		},
		Conclusion: "rational_image(F) = rational_image(E) ∧ " +
			"(∀r:real. rational(r) ⇒ rational_map(F, r) = rational_map(E, r))",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], extension Fact) {
		ringE := a.TermAs[RingOps[Complex]]("field_ring(E)")
		carrierF := a.TermAs[Set[Complex]]("F.carrier")
		rationals := a.TermAs[Set[Real]]("{r:real | rational(r)}")
		subfield := a.Have(
			"F and E are hosts, the ring of F that of E restricted to F",
			"nf_host(F) ∧ nf_host(E) ∧ field_ring(F) = restrict_ring(field_ring(E), F.carrier)",
			By(extension, ExtensionSubfield.At(F, E)))
		fieldF := a.Have(
			"F is a field of characteristic zero with ℂ's product and inverse",
			"field_on(F) ∧ characteristic_zero(field_ring(F)) ∧ F.mul = complex_mul ∧ F.inv = complex_inv",
			By(
				subfield,
				NfHostDef.At(F),
				HostRationalExtension.At(F),
				HostComplexOperations.At(F),
				HostRestriction.At(F)))
		fieldE := a.Have(
			"so is E",
			"field_on(E) ∧ characteristic_zero(field_ring(E)) ∧ E.mul = complex_mul ∧ E.inv = complex_inv",
			By(
				subfield,
				NfHostDef.At(E),
				HostRationalExtension.At(E),
				HostComplexOperations.At(E),
				HostRestriction.At(E)))
		maps := a.Have(
			"the rational maps of F and E agree on the rationals",
			"∀r:real. r ∈ {r:real | rational(r)} ⇒ rational_map(F, r) = rational_map(E, r)",
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				isRational := b.Have(
					"r is rational",
					"rational(r)",
					BySets(b.Assume()))
				n, d, fraction := b.Obtain2As[Int, Nat](
					"write r = n/d with d positive",
					"∃n:int. ∃d:num. 0 < d ∧ r = real_of_int(n) / &d",
					By(isRational, rational.RationalIntegerFraction.At(r)),
					Named("n", "d"))
				valueF := b.Have(
					"in F, r is n times the inverse of d",
					"rational_map(F, r) = "+
						"F.mul(integer_map(field_ring(F), n), F.inv(integer_map(field_ring(F), int_of_num(d))))",
					By(fieldF, fraction, rational_image.RationalMapFraction.At(F, n, d)))
				valueE := b.Have(
					"and so in E",
					"rational_map(E, r) = "+
						"E.mul(integer_map(field_ring(E), n), E.inv(integer_map(field_ring(E), int_of_num(d))))",
					By(fieldE, fraction, rational_image.RationalMapFraction.At(E, n, d)))
				integers := b.Have(
					"restriction keeps the integers n and d",
					"integer_map(field_ring(F), n) = integer_map(field_ring(E), n) ∧ "+
						"integer_map(field_ring(F), int_of_num(d)) = integer_map(field_ring(E), int_of_num(d))",
					By(
						Normalized,
						subfield,
						characteristic_zero.IntegerMapRestriction.At(ringE, carrierF, n),
						characteristic_zero.IntegerMapRestriction.At(ringE, carrierF, b.TermAs[Int]("int_of_num(d)"))))
				b.Show(
					"so n/d has one value in F and in E",
					By(Normalized, fieldF, fieldE, valueF, valueE, integers))
			}))
		images := a.Have(
			"so the rational images agree",
			"rational_image(F) = rational_image(E)",
			By(
				maps,
				rational_image.RationalImageDef.At(F),
				rational_image.RationalImageDef.At(E),
				set_image.ImageCongruence.At(
					a.TermAs[Fun[Real, Complex]]("rational_map(F)"),
					a.TermAs[Fun[Real, Complex]]("rational_map(E)"),
					rationals)))
		a.Show(
			"the rationals of F and E agree",
			By(images, maps))
	}),
})}

// MultiplicityPow — the multiplicity of a prime p in mⁿ is n times its
// multiplicity in m, for m nonzero: by induction on n, mⁿ⁺¹ = m·mⁿ adds the
// multiplicity of m once more.
var MultiplicityPow = multiplicityPowThm{family.Add(registry.ProofEntry{
	Name: "MultiplicityPow",
	Key:  "prop_5bef5e9380c04254",
	Build: family.Theorem(Statement{
		Binders: "∀p m n:num.",
		Hypotheses: []string{
			"nat_prime(p)",
			"m ≠ 0",
		},
		Conclusion: "nat_multiplicity(p, m ^ n) = n * nat_multiplicity(p, m)",
	}, func(a *Argument, p, m *Expr[Nat], prime, nonzero Fact) {
		multiplicity := a.TermAs[Nat]("nat_multiplicity(p, m)")
		a.Induct("n")
		a.Base(
			"p does not divide m⁰ = 1",
			func(b *Argument) {
				one := b.TermAs[Nat]("1")
				notDividing := b.Have(
					"p ≥ 2 does not divide 1",
					"¬(p ∣ 1)",
					ByArith(prime, nat_prime.PrimeAtLeastTwo.At(p), nat_divides.DividesOne.At(p)))
				b.Show(
					"so its multiplicity there is 0",
					By(
						Normalized,
						notDividing,
						nat_arith.NatPow,
						nat_multiplicity.MultiplicityOfNonDivisor.At(p, one),
						nat_arith.MulSym.At(b.TermAs[Nat]("0"), multiplicity),
						nat_arith.MulZero.At(multiplicity)))
			})
		a.Step(
			"mⁿ⁺¹ = m·mⁿ adds the multiplicity of m once more",
			func(b *Argument, ih Fact) {
				n := b.TermAs[Nat]("n")
				power := b.TermAs[Nat]("m ^ n")
				powerNonzero := b.Have(
					"mⁿ is not zero",
					"m ^ n ≠ 0",
					By(nonzero, nat_arith.PowEqZero.At(m, n)))
				product := b.Have(
					"the multiplicity of m·mⁿ is the sum of the two",
					"nat_multiplicity(p, m ^ suc(n)) = nat_multiplicity(p, m) + nat_multiplicity(p, m ^ n)",
					By(
						prime,
						nonzero,
						powerNonzero,
						nat_arith.NatPow,
						nat_multiplicity.MultiplicityMul.At(p, m, power)))
				b.Show(
					"add the induction hypothesis",
					ByArith(product, ih))
			})
	}),
})}

// PrincipalNormTower — the principal ideal of a nonzero integer x of F has, in an
// extension E, the norm of its principal ideal in F raised to [E : F]. Each norm
// is the absolute value of the rational number N(x) of its host, and the absolute
// norm of x computed in E is its norm in F raised to [E : F], since the norm
// from E to F of an element of F is its [E : F]-th power.
var PrincipalNormTower = principalNormTowerThm{family.Add(registry.ProofEntry{
	Name: "PrincipalNormTower",
	Key:  "prop_511e20bbc6754cb9",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"x ∈ nf_integers(F).carrier",
			"x ≠ &0",
		},
		Conclusion: "number_ideal_norm(field_ring(E), image(E.mul(x), nf_integers(E).carrier)) = " +
			"number_ideal_norm(field_ring(F), image(F.mul(x), nf_integers(F).carrier)) ^ " +
			"extension_degree(E, F.carrier, E.carrier)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		rationalNorm := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀x:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"x ∈ K.carrier",
			},
			Conclusion: "field_norm(field_ring(K), rational_image(K), x) ∈ rational_image(K)",
		}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, inK Fact) {
			q := a.TermAs[Set[Complex]]("rational_image(K)")
			carrier := a.TermAs[Set[Complex]]("K.carrier")
			degree := a.TermAs[Nat]("extension_degree(K, rational_image(K), K.carrier)")
			finite := a.Have(
				"K is a finite extension of its rationals",
				"field_on(K) ∧ subfield(K, rational_image(K)) ∧ finite_extension(K, rational_image(K), K.carrier)",
				By(host, NfHostDef.At(K), HostRationalExtension.At(K)))
			whole := a.Have(
				"K is a subfield of itself containing its rationals",
				"subfield(K, K.carrier) ∧ rational_image(K) ⊆ K.carrier",
				By(finite, field.CarrierSubfield.At(K), field.SubfieldSubset.At(K, q)))
			regular := a.Have(
				"the regular module of K is carried by K",
				"regular_module(field_ring(K)).carrier = K.carrier",
				Simp(
					Fwd(module_record.RegularModuleDef),
					Fwd(module_record.ModCarrierDef),
					Fwd(field.FieldRingDef)),
				Basic())
			e, basis := a.ObtainAs[Fun[Nat, Complex]](
				"take a basis of K over its rationals",
				"∃e:(num → complex). "+
					"    indexed_module_basis(restrict_ring(field_ring(K), rational_image(K)), "+
					"        regular_module(field_ring(K)), "+
					"        extension_degree(K, rational_image(K), K.carrier), "+
					"        e)",
				By(
					Normalized,
					finite,
					whole,
					regular,
					field_extension.DegreeIndexedBasis.At(K, q, carrier),
					module_record.RestrictModuleCarrier.At(
						a.TermAs[module_record.ModuleOps[Complex, Complex]]("regular_module(field_ring(K))"))),
				Named("e"))
			a.Show(
				"the norm is a determinant over the rationals",
				By(finite, inK, basis, field_norm.FieldNormFromBasis.At(K, q, x, degree, e)))
		})
		normTower := ctx.Lemma(Statement{
			Binders: "∀F E:field_ops(complex). ∀x:complex.",
			Hypotheses: []string{
				"nf_extension(F, E)",
				"x ∈ F.carrier",
			},
			Conclusion: "field_norm(field_ring(E), rational_image(E), x) = " +
				"monoid_pow(F.mul, " +
				"    F.one, " +
				"    field_norm(field_ring(F), rational_image(F), x), " +
				"    extension_degree(E, F.carrier, E.carrier))",
		}, func(a *Argument, F, E *Expr[FieldOps[Complex]], x *Expr[Complex], extension, inF Fact) {
			qF := a.TermAs[Set[Complex]]("rational_image(F)")
			qE := a.TermAs[Set[Complex]]("rational_image(E)")
			carrierF := a.TermAs[Set[Complex]]("F.carrier")
			mulF := a.TermAs[Op[Complex]]("F.mul")
			oneF := a.TermAs[Complex]("F.one")
			subfield := a.Have(
				"F is a subfield of E, the ring of F that of E restricted to F",
				"nf_host(F) ∧ "+
					"nf_host(E) ∧ "+
					"F.carrier ⊆ E.carrier ∧ "+
					"subfield(E, F.carrier) ∧ "+
					"field_ring(F) = restrict_ring(field_ring(E), F.carrier)",
				By(extension, ExtensionSubfield.At(F, E)))
			finiteF := a.Have(
				"F is a finite extension of its rationals",
				"field_on(F) ∧ "+
					"characteristic_zero(field_ring(F)) ∧ "+
					"subfield(F, rational_image(F)) ∧ "+
					"finite_extension(F, rational_image(F), F.carrier)",
				By(subfield, NfHostDef.At(F), HostRationalExtension.At(F)))
			finiteE := a.Have(
				"so is E",
				"field_on(E) ∧ "+
					"characteristic_zero(field_ring(E)) ∧ "+
					"subfield(E, rational_image(E)) ∧ "+
					"finite_extension(E, rational_image(E), E.carrier)",
				By(subfield, NfHostDef.At(E), HostRationalExtension.At(E)))
			products := a.Have(
				"F and E multiply as ℂ does, with ℂ's one",
				"F.mul = complex_mul ∧ "+
					"F.one = complex_of_real(&1) ∧ "+
					"E.mul = complex_mul ∧ "+
					"E.one = complex_of_real(&1)",
				By(subfield, HostComplexOperations.At(F), HostComplexOperations.At(E)))
			rationals := a.Have(
				"F and E have the same rationals, which lie in F",
				"rational_image(E) = rational_image(F) ∧ rational_image(E) ⊆ F.carrier",
				By(Normalized, extension, finiteF, ExtensionRationals.At(F, E), field.SubfieldSubset.At(F, qF)))
			inE := a.Have(
				"x lies in E",
				"x ∈ E.carrier",
				BySets(inF, subfield))
			transitive := a.Have(
				"the norm from E to the rationals passes through F, where x has norm x^[E : F]",
				"field_norm(field_ring(E), rational_image(E), x) = "+
					"field_norm(field_ring(F), rational_image(F), field_norm(field_ring(E), F.carrier, x)) ∧ "+
					"field_norm(field_ring(E), F.carrier, x) = "+
					"monoid_pow(F.mul, F.one, x, extension_degree(E, F.carrier, E.carrier))",
				By(
					Normalized,
					finiteE,
					rationals,
					inE,
					inF,
					subfield,
					products,
					separable_trace_norm.TraceNormTower.At(E, qE, carrierF, x)))
			closed := a.Have(
				"F holds its one and its products",
				"F.one ∈ F.carrier ∧ (∀u v:complex. u ∈ F.carrier ∧ v ∈ F.carrier ⇒ F.mul(u, v) ∈ F.carrier)",
				By(
					finiteF,
					field.CarrierSubfield.At(F),
					field.SubfieldOne.At(F, carrierF),
					At(field.SubfieldMul.Inst[Complex](), F, carrierF)))
			keepsOne := a.Have(
				"the norm of F keeps 1",
				"field_norm(field_ring(F), rational_image(F), F.one) = F.one",
				By(finiteF, closed, field_norm.FieldNormMultiplicative.At(F, qF, oneF, oneF)))
			multiplicative := a.Have(
				"and is multiplicative on F",
				Statement{
					Binders: "∀u v:complex.",
					Hypotheses: []string{
						"u ∈ F.carrier",
						"v ∈ F.carrier",
					},
					Conclusion: "field_norm(field_ring(F), rational_image(F), F.mul(u, v)) = " +
						"F.mul(field_norm(field_ring(F), rational_image(F), u), " +
						"    field_norm(field_ring(F), rational_image(F), v))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Complex]("u")
					v := b.FixAs[Complex]("v")
					inside := b.Assume()
					b.Show(
						"by the multiplicativity of the norm",
						By(finiteF, inside, field_norm.FieldNormMultiplicative.At(F, qF, u, v)))
				}))
			a.Show(
				"so the norm of x^[E : F] is the [E : F]-th power of the norm of x",
				By(
					transitive,
					closed,
					keepsOne,
					multiplicative,
					inF,
					MapPowOn.At(
						mulF,
						oneF,
						mulF,
						oneF,
						a.TermAs[Fun[Complex, Complex]]("λz:complex. field_norm(field_ring(F), rational_image(F), z)"),
						carrierF,
						x,
						a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			x *Expr[Complex],
			extension, integral, nonzero Fact,
		) {
			normF := a.TermAs[Complex]("field_norm(field_ring(F), rational_image(F), x)")
			valueF := a.TermAs[Real]("rational_value(F, field_norm(field_ring(F), rational_image(F), x))")
			degree := a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)")
			qE := a.TermAs[Set[Complex]]("rational_image(E)")
			subfield := a.Have(
				"F and E are hosts, F inside E with its integers inside those of E",
				"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier ∧ nf_integers(F).carrier ⊆ nf_integers(E).carrier",
				By(extension, ExtensionSubfield.At(F, E)))
			numberFieldF := a.Have(
				"F is a number field of characteristic zero",
				"number_field(F) ∧ "+
					"field_on(F) ∧ "+
					"characteristic_zero(field_ring(F)) ∧ "+
					"subfield(F, rational_image(F))",
				By(subfield, IntegersSubring.At(F), HostRationalExtension.At(F)))
			numberFieldE := a.Have(
				"so is E",
				"number_field(E) ∧ "+
					"field_on(E) ∧ "+
					"characteristic_zero(field_ring(E)) ∧ "+
					"subfield(E, rational_image(E))",
				By(subfield, IntegersSubring.At(E), HostRationalExtension.At(E)))
			opsF := a.Have(
				"F has ℂ's zero, product and one",
				"F.zero = complex_of_real(&0) ∧ F.mul = complex_mul ∧ F.one = complex_of_real(&1)",
				By(subfield, HostComplexOperations.At(F)))
			opsE := a.Have(
				"so has E",
				"E.zero = complex_of_real(&0) ∧ E.mul = complex_mul ∧ E.one = complex_of_real(&1)",
				By(subfield, HostComplexOperations.At(E)))
			inFields := a.Have(
				"x lies in F and is an integer of E",
				"x ∈ F.carrier ∧ x ∈ nf_integers(E).carrier",
				BySets(integral, subfield, FieldRingProjections.At(F)))
			normInE := a.Have(
				"the absolute norm of x in E is its norm in F raised to [E : F]",
				"field_norm(field_ring(E), rational_image(E), x) = "+
					"monoid_pow(E.mul, "+
					"    E.one, "+
					"    field_norm(field_ring(F), rational_image(F), x), "+
					"    extension_degree(E, F.carrier, E.carrier))",
				By(Normalized, extension, inFields, opsF, opsE, At(normTower, F, E, x)))
			rationals := a.Have(
				"F and E have the same rationals, and one rational map on them",
				"rational_image(E) = rational_image(F) ∧ "+
					"(∀r:real. rational(r) ⇒ rational_map(F, r) = rational_map(E, r))",
				By(extension, ExtensionRationals.At(F, E)))
			normRational := a.Have(
				"the norm of x in F is rational, in F and in E",
				"field_norm(field_ring(F), rational_image(F), x) ∈ rational_image(F) ∧ "+
					"field_norm(field_ring(F), rational_image(F), x) ∈ rational_image(E)",
				By(Normalized, rationals, inFields, subfield, At(rationalNorm, F, x)))
			valueInF := a.Have(
				"take its rational value in F",
				"rational(rational_value(F, field_norm(field_ring(F), rational_image(F), x))) ∧ "+
					"rational_map(F, rational_value(F, field_norm(field_ring(F), rational_image(F), x))) = "+
					"field_norm(field_ring(F), rational_image(F), x)",
				By(
					normRational,
					numberFieldF,
					rational_image.RationalValueRational.At(F, normF),
					rational_image.RationalEmbedding.At(F)))
			valueInE := a.Have(
				"which is its rational value in E too",
				"rational_value(E, field_norm(field_ring(F), rational_image(F), x)) = "+
					"rational_value(F, field_norm(field_ring(F), rational_image(F), x))",
				By(valueInF, rationals, numberFieldE, rational_image.RationalEmbedding.At(E)))
			closed := a.Have(
				"the rationals of E hold one and their products",
				"E.one ∈ rational_image(E) ∧ "+
					"(∀u v:complex. u ∈ rational_image(E) ∧ v ∈ rational_image(E) ⇒ E.mul(u, v) ∈ rational_image(E))",
				By(numberFieldE, field.SubfieldOne.At(E, qE), At(field.SubfieldMul.Inst[Complex](), E, qE)))
			valueLaws := a.Have(
				"the rational value keeps one and products",
				"rational_value(E, E.one) = &1 ∧ "+
					"(∀u v:complex. "+
					"    u ∈ rational_image(E) ∧ v ∈ rational_image(E) ⇒ "+
					"    rational_value(E, E.mul(u, v)) = rational_value(E, u) * rational_value(E, v))",
				By(
					numberFieldE,
					rational_image.RationalValueZeroOneNegOne.At(E),
					At(rational_image.RationalValueAddMul.Inst[Complex](), E)))
			powerValue := a.Have(
				"so the rational value of the norm in E is the [E : F]-th power of that in F",
				"rational_value(E, field_norm(field_ring(E), rational_image(E), x)) = "+
					"rational_value(F, field_norm(field_ring(F), rational_image(F), x)) ^ "+
					"extension_degree(E, F.carrier, E.carrier)",
				By(
					closed,
					valueLaws,
					normInE,
					valueInE,
					normRational,
					MapPowOn.At(
						a.TermAs[Op[Complex]]("E.mul"),
						a.TermAs[Complex]("E.one"),
						a.TermAs[Op[Real]]("real_mul"),
						a.TermAs[Real]("&1"),
						a.TermAs[Fun[Complex, Real]]("rational_value(E)"),
						qE,
						normF,
						degree),
					real_pow.MonoidPow.At(valueF, degree)))
			ringF := a.TermAs[RingOps[Complex]]("field_ring(F)")
			ringE := a.TermAs[RingOps[Complex]]("field_ring(E)")
			principalF := a.Have(
				"the norm of x𝒪_F is the absolute value of the norm of x in F",
				"&number_ideal_norm(field_ring(F), image(F.mul(x), nf_integers(F).carrier)) = "+
					"|rational_value(F, field_norm(field_ring(F), rational_image(F), x))|",
				By(
					integral,
					nonzero,
					opsF,
					numberFieldF,
					inFields,
					ideal_norm.PrincipalIdealIndexAbsNorm.At(F, x),
					NfIntegersDef.At(F),
					module_record.RestrictRingDef.At(ringF, a.TermAs[Set[Complex]]("ring_of_integers(field_ring(F))")),
					module_record.RingCarrierDef))
			principalE := a.Have(
				"and that of x𝒪_E the absolute value of its norm in E",
				"&number_ideal_norm(field_ring(E), image(E.mul(x), nf_integers(E).carrier)) = "+
					"|rational_value(E, field_norm(field_ring(E), rational_image(E), x))|",
				By(
					nonzero,
					opsE,
					numberFieldE,
					inFields,
					ideal_norm.PrincipalIdealIndexAbsNorm.At(E, x),
					NfIntegersDef.At(E),
					module_record.RestrictRingDef.At(ringE, a.TermAs[Set[Complex]]("ring_of_integers(field_ring(E))")),
					module_record.RingCarrierDef))
			normF2 := a.TermAs[Nat]("number_ideal_norm(field_ring(F), image(F.mul(x), nf_integers(F).carrier))")
			a.Show(
				"take absolute values and compare the natural numbers",
				By(
					principalF,
					principalE,
					powerValue,
					real_pow.AbsPow.At(valueF, degree),
					real_pow.OfNumPow.At(normF2, degree),
					real_construction.OfNumEq.At(
						a.TermAs[Nat]("number_ideal_norm(field_ring(E), image(E.mul(x), nf_integers(E).carrier))"),
						a.TermAs[Nat](
							"number_ideal_norm(field_ring(F), image(F.mul(x), nf_integers(F).carrier)) ^ "+
								"extension_degree(E, F.carrier, E.carrier)"))))
		})
	}),
})}

// PrincipalNormMultiplicity — the multiplicity of a rational prime p in the norm
// of the principal ideal of a nonzero integer x is Σ f(Q)·ord_Q(x) over the
// primes Q above p. Factor x𝒪_K into primes, the exponent at Q being ord_Q(x):
// its norm is the product of the norms N(Q)^ord_Q(x) = q^(f(Q)·ord_Q(x)) for the
// rational prime q below Q, and p divides only the factors with q = p.
var PrincipalNormMultiplicity = principalNormMultiplicityThm{family.Add(registry.ProofEntry{
	Name: "PrincipalNormMultiplicity",
	Key:  "prop_c9bf14ad30dff72c",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"x ∈ nf_integers(K).carrier",
			"x ≠ K.zero",
		},
		Conclusion: "nat_multiplicity(p, " +
			"    number_ideal_norm(field_ring(K), image(K.mul(x), nf_integers(K).carrier))) = " +
			"Σ_{Q∈nf_above(K, p)} nf_f(K, Q) * num_of_int(nf_order(K, Q, x))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		positiveNaturals := ctx.Lemma("comm_monoid_on({a:num | a ≠ 0}, λa:num. λb:num. a * b, 1)",
			func(a *Argument) {
				a.Show(
					"the nonzero naturals hold 1 and their products",
					By(
						comm_monoid.CommMonoidOn.Inst[Nat](),
						nat_arith.MulSym,
						nat_arith.MulAssoc,
						nat_arith.MulOne,
						nat_arith.MulEqZero,
						nat_arith.OneNotZero))
			})
		productMultiplicity := ctx.Lemma(Statement{
			Binders: "∀p:num. ∀s:set(set(complex)). ∀f:(set(complex) → num).",
			Hypotheses: []string{
				"nat_prime(p)",
				"finite(s)",
				"∀Q:set(complex). Q ∈ s ⇒ f(Q) ≠ 0",
			},
			Conclusion: "nat_multiplicity(p, module_sum(λa:num. λb:num. a * b, 1, s, f)) = " +
				"Σ_{Q∈s} nat_multiplicity(p, f(Q))",
		}, func(
			a *Argument,
			p *Expr[Nat],
			s *Expr[Set[Set[Complex]]],
			f *Arrow[Set[Complex], Nat],
			prime, finite, nonzero Fact,
		) {
			multiplicity := a.TermAs[Fun[Nat, Nat]]("λa:num. nat_multiplicity(p, a)")
			multiplicities := a.TermAs[Fun[Set[Complex], Nat]]("λQ:set(complex). nat_multiplicity(p, f(Q))")
			atOne := a.Have(
				"p ≥ 2 does not divide 1",
				"nat_multiplicity(p, 1) = 0",
				ByArith(
					prime,
					nat_prime.PrimeAtLeastTwo.At(p),
					nat_divides.DividesOne.At(p),
					nat_multiplicity.MultiplicityOfNonDivisor.At(p, a.TermAs[Nat]("1"))))
			additive := a.Have(
				"the multiplicity of a product of nonzero naturals is the sum",
				Statement{
					Binders: "∀a b:num.",
					Hypotheses: []string{
						"a ∈ {a:num | a ≠ 0}",
						"b ∈ {a:num | a ≠ 0}",
					},
					Conclusion: "nat_multiplicity(p, a * b) = nat_multiplicity(p, a) + nat_multiplicity(p, b)",
				},
				BySets(prime, At(nat_multiplicity.MultiplicityMul, p)))
			values := a.Have(
				"f takes nonzero values on s",
				"∀Q:set(complex). Q ∈ s ⇒ f(Q) ∈ {a:num | a ≠ 0}",
				BySets(nonzero))
			homomorphism := a.Have(
				"so the multiplicity carries the product over s to a sum",
				"nat_multiplicity(p, module_sum(λa:num. λb:num. a * b, 1, s, f)) = "+
					"module_sum(λa:num. λb:num. a + b, 0, s, λQ:set(complex). nat_multiplicity(p, f(Q)))",
				By(
					values,
					additive,
					atOne,
					finite,
					positiveNaturals,
					finite_sum.ModuleSumMonoidHomomorphism.At(
						a.TermAs[Set[Nat]]("{a:num | a ≠ 0}"),
						a.TermAs[Op[Nat]]("λa:num. λb:num. a * b"),
						a.TermAs[Nat]("1"),
						a.TermAs[Op[Nat]]("λa:num. λb:num. a + b"),
						a.TermAs[Nat]("0"),
						multiplicity,
						s,
						f)))
			a.Show(
				"which is the sum over s",
				By(
					finite,
					homomorphism,
					finite_sum.ModuleSumIteratedOp.Read(nat_sum.CommMonoidNatAdd).At(s, multiplicities),
					nat_sum.NatSumDef))
		})
		primePower := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀p n:num. ∀Q:set(complex).",
			Hypotheses: []string{
				"nf_host(K)",
				"nat_prime(p)",
				"nf_prime(K, Q)",
			},
			Conclusion: "number_ideal_norm(field_ring(K), Q) ^ n ≠ 0 ∧ " +
				"nat_multiplicity(p, number_ideal_norm(field_ring(K), Q) ^ n) = " +
				"COND(nf_below(K, Q) = p, nf_f(K, Q) * n, 0)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			p, n *Expr[Nat],
			Q *Expr[Set[Complex]],
			host, prime, primeQ Fact,
		) {
			q := a.TermAs[Nat]("nf_below(K, Q)")
			exponent := a.TermAs[Nat]("nf_f(K, Q) * n")
			norm := a.TermAs[Nat]("number_ideal_norm(field_ring(K), Q) ^ n")
			place := a.Have(
				"Q lies over a rational prime q, with N(Q) = q^f(Q)",
				"nat_prime(nf_below(K, Q)) ∧ number_ideal_norm(field_ring(K), Q) = nf_below(K, Q) ^ nf_f(K, Q)",
				By(host, primeQ, FinitePlaceData.At(K, Q)))
			power := a.Have(
				"so N(Q)ⁿ = q^(f(Q)·n)",
				"number_ideal_norm(field_ring(K), Q) ^ n = nf_below(K, Q) ^ (nf_f(K, Q) * n)",
				By(place, nat_arith.PowPow.At(q, a.TermAs[Nat]("nf_f(K, Q)"), n)))
			nonzero := a.Have(
				"which is not zero",
				"number_ideal_norm(field_ring(K), Q) ^ n ≠ 0",
				ByArith(power, place, nat_prime.PrimeAtLeastTwo.At(q), nat_arith.PowEqZero.At(q, exponent)))
			a.Cases(a.TermAs[Bool]("nf_below(K, Q) = p"))
			a.When(
				"over p, the multiplicity of p in p^(f(Q)·n) is f(Q)·n",
				func(b *Argument, overP Fact) {
					b.Show(
						"by the multiplicity of a prime power",
						By(
							Normalized,
							power,
							nonzero,
							prime,
							overP,
							nat_multiplicity.MultiplicityPrimePower.At(p, exponent)))
				})
			a.Otherwise(
				"over another prime q, p does not divide a power of q",
				func(b *Argument, otherPrime Fact) {
					notDividingQ := b.Have(
						"p does not divide the prime q ≠ p",
						"¬(p ∣ nf_below(K, Q))",
						By(prime, place, otherPrime, nat_prime.PrimeDividesPrime.At(p, q)))
					notDividingPower := b.Have(
						"so it does not divide N(Q)ⁿ",
						"¬(p ∣ number_ideal_norm(field_ring(K), Q) ^ n)",
						By(prime, power, notDividingQ, nat_prime.PrimeDividesPower.At(p, q, exponent)))
					b.Show(
						"and has multiplicity 0 there",
						By(nonzero, notDividingPower, otherPrime, nat_multiplicity.MultiplicityOfNonDivisor.At(p, norm)))
				})
		})
		fromFactors := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀p:num. ∀x:complex. ∀v:(set(complex) → num).",
			Hypotheses: []string{
				"nf_host(K)",
				"nat_prime(p)",
				"finite(fun_support(0, v))",
				"∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)",
				"∀Q:set(complex). nf_order(K, Q, x) = v(Q)",
				"number_ideal_norm(field_ring(K), image(K.mul(x), nf_integers(K).carrier)) = " +
					"module_sum(λa:num. λb:num. a * b, " +
					"    1, " +
					"    fun_support(0, v), " +
					"    λQ:set(complex). number_ideal_norm(field_ring(K), Q) ^ v(Q))",
			},
			Conclusion: "nat_multiplicity(p, " +
				"    number_ideal_norm(field_ring(K), image(K.mul(x), nf_integers(K).carrier))) = " +
				"Σ_{Q∈nf_above(K, p)} nf_f(K, Q) * num_of_int(nf_order(K, Q, x))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			p *Expr[Nat],
			x *Expr[Complex],
			v *Arrow[Set[Complex], Nat],
			host, prime, finiteSupport, primeSupport, orders, normProduct Fact,
		) {
			zero := a.TermAs[Nat]("0")
			support := a.TermAs[Set[Set[Complex]]]("fun_support(0, v)")
			above := a.TermAs[Set[Set[Complex]]]("nf_above(K, p)")
			supportAbove := a.TermAs[Set[Set[Complex]]](
				"{Q:set(complex) | Q ∈ fun_support(0, v) ∧ Q ∈ nf_above(K, p)}")
			weighted := a.TermAs[Fun[Set[Complex], Nat]]("λQ:set(complex). nf_f(K, Q) * v(Q)")
			nonzeroPowers := a.Have(
				"the prime-power norms over the support are nonzero",
				"∀Q:set(complex). Q ∈ fun_support(0, v) ⇒ number_ideal_norm(field_ring(K), Q) ^ v(Q) ≠ 0",
				Derive(func(b *Argument) {
					Q := b.FixAs[Set[Complex]]("Q")
					inSupport := b.Assume()
					primeQ := b.Have(
						"Q is a nonzero prime",
						"nf_prime(K, Q)",
						By(primeSupport, inSupport, functions.InFunSupport.At(zero, v, Q)))
					b.Show(
						"so its norm powers are nonzero",
						By(host, prime, primeQ, At(primePower, K, p, b.TermAs[Nat]("v(Q)"), Q)))
				}))
			termwise := a.Have(
				"each factor contributes f(Q)·v(Q) when Q lies above p and nothing otherwise",
				Statement{
					Binders: "∀Q:set(complex).",
					Hypotheses: []string{
						"Q ∈ fun_support(0, v)",
					},
					Conclusion: "nat_multiplicity(p, number_ideal_norm(field_ring(K), Q) ^ v(Q)) = " +
						"COND(Q ∈ nf_above(K, p), nf_f(K, Q) * v(Q), 0)",
				},
				Derive(func(b *Argument) {
					Q := b.FixAs[Set[Complex]]("Q")
					inSupport := b.Assume()
					primeQ := b.Have(
						"Q is a nonzero prime",
						"nf_prime(K, Q)",
						By(primeSupport, inSupport, functions.InFunSupport.At(zero, v, Q)))
					overP := b.Have(
						"Q lies above p exactly when p is the rational prime below Q",
						"Q ∈ nf_above(K, p) ⇔ nf_below(K, Q) = p",
						By(Normalized, host, prime, primeQ, ResidueDegree.At(K, Q)))
					b.Show(
						"by the multiplicity of p in a prime-power norm",
						By(host, prime, primeQ, overP, At(primePower, K, p, b.TermAs[Nat]("v(Q)"), Q)))
				}))
			inside := a.Have(
				"those primes lie above p",
				"{Q:set(complex) | Q ∈ fun_support(0, v) ∧ Q ∈ nf_above(K, p)} ⊆ nf_above(K, p)",
				BySets())
			outside := a.Have(
				"a prime above p outside the support has v(Q) = 0",
				Statement{
					Binders: "∀Q:set(complex).",
					Hypotheses: []string{
						"Q ∈ nf_above(K, p)",
						"Q ∉ {Q:set(complex) | Q ∈ fun_support(0, v) ∧ Q ∈ nf_above(K, p)}",
					},
					Conclusion: "nf_f(K, Q) * v(Q) = 0",
				},
				Derive(func(b *Argument) {
					Q := b.FixAs[Set[Complex]]("Q")
					aboveOutside := b.Assume()
					notSupport := b.Have(
						"Q is outside the support of v",
						"Q ∉ fun_support(0, v)",
						BySets(aboveOutside))
					b.Show(
						"so its term vanishes",
						By(
							Normalized,
							notSupport,
							functions.InFunSupport.At(zero, v, Q),
							nat_arith.MulZero.At(b.TermAs[Nat]("nf_f(K, Q)"))))
				}))
			orderTerms := a.Have(
				"v(Q) is the order of x at Q",
				Statement{
					Binders: "∀Q:set(complex).",
					Hypotheses: []string{
						"Q ∈ nf_above(K, p)",
					},
					Conclusion: "nf_f(K, Q) * v(Q) = nf_f(K, Q) * num_of_int(nf_order(K, Q, x))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Set[Complex]]("Q")
					b.Assume()
					b.Show(
						"by the factorization's exponents",
						By(Normalized, orders, int_embed.OfNumRetract.At(b.TermAs[Nat]("v(Q)"))))
				}))
			a.Show(
				"sum the multiplicities of p over the factors, where only the primes above p count",
				CalcEq(
					Leg(
						a.TermAs[Nat](
							"Σ_{Q∈fun_support(0, v)} nat_multiplicity(p, number_ideal_norm(field_ring(K), Q) ^ v(Q))"),
						"the multiplicity of p in the norm is the sum of its multiplicities in the factors",
						By(
							prime,
							finiteSupport,
							normProduct,
							nonzeroPowers,
							At(
								productMultiplicity,
								p,
								support,
								a.TermAs[Fun[Set[Complex], Nat]](
									"λQ:set(complex). number_ideal_norm(field_ring(K), Q) ^ v(Q)")))),
					Leg(
						a.TermAs[Nat]("Σ_{Q∈fun_support(0, v)} COND(Q ∈ nf_above(K, p), nf_f(K, Q) * v(Q), 0)"),
						"each factor contributes f(Q)·v(Q) when Q lies above p and nothing otherwise",
						By(
							termwise,
							nat_sum.Congruence.At(
								support,
								a.TermAs[Fun[Set[Complex], Nat]](
									"λQ:set(complex). nat_multiplicity(p, number_ideal_norm(field_ring(K), Q) ^ v(Q))"),
								a.TermAs[Fun[Set[Complex], Nat]](
									"λQ:set(complex). COND(Q ∈ nf_above(K, p), nf_f(K, Q) * v(Q), 0)")))),
					Leg(
						a.TermAs[Nat](
							"Σ_{Q∈{Q:set(complex) | Q ∈ fun_support(0, v) ∧ Q ∈ nf_above(K, p)}} nf_f(K, Q) * v(Q)"),
						"which is the sum of f(Q)·v(Q) over the support primes above p",
						By(nat_sum.Restrict.At(
							support,
							a.TermAs[Set[Set[Complex]]]("λQ:set(complex). Q ∈ nf_above(K, p)"),
							weighted))),
					Leg(
						a.TermAs[Nat]("Σ_{Q∈nf_above(K, p)} nf_f(K, Q) * v(Q)"),
						"the primes above p outside the support add nothing",
						By(inside, outside, nat_sum.Superset.At(supportAbove, above, weighted))),
					FinalLeg(
						"and v(Q) is the order of x at Q",
						By(
							orderTerms,
							nat_sum.Congruence.At(
								above,
								weighted,
								a.TermAs[Fun[Set[Complex], Nat]](
									"λQ:set(complex). nf_f(K, Q) * num_of_int(nf_order(K, Q, x))")))),
				))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			p *Expr[Nat],
			x *Expr[Complex],
			host, prime, integral, nonzero Fact,
		) {
			v, factorization := a.ObtainAs[Fun[Set[Complex], Nat]](
				"factor x𝒪_K into nonzero primes, the exponent at Q being ord_Q(x)",
				"∃v:(set(complex) → num). "+
					"    finite(fun_support(0, v)) ∧ "+
					"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)) ∧ "+
					"    image(K.mul(x), nf_integers(K).carrier) = ideal_exponent_product(nf_integers(K), v) ∧ "+
					"    (∀Q:set(complex). nf_order(K, Q, x) = v(Q))",
				By(host, integral, nonzero, IntegralPrincipalFactorization.At(K, x)),
				Named("v"))
			factors := a.Conjuncts(
				factorization,
				"v has finite support",
				"the primes with positive exponent are nonzero primes",
				"x𝒪_K is the product of those primes to the powers v",
				"v(Q) is the order of x at Q")
			nonzeroIdeals := a.Have(
				"each factor is a nonzero ideal",
				"∀Q:set(complex). v(Q) ≠ 0 ⇒ ring_ideal(nf_integers(K), Q) ∧ Q ≠ {nf_integers(K).zero}",
				Derive(func(b *Argument) {
					Q := b.FixAs[Set[Complex]]("Q")
					positive := b.Assume()
					primeQ := b.Have(
						"Q is a nonzero prime",
						"nf_prime(K, Q)",
						By(factors[1], positive))
					b.Show(
						"so a nonzero ideal",
						By(host, primeQ, IntegerRingProjections.At(K), NonzeroPrimeIdeal.At(K, Q)))
				}))
			norm := a.Have(
				"the norm of x𝒪_K is the product of the prime-power norms",
				"number_ideal_norm(field_ring(K), image(K.mul(x), nf_integers(K).carrier)) = "+
					"module_sum(λa:num. λb:num. a * b, "+
					"    1, "+
					"    fun_support(0, v), "+
					"    λQ:set(complex). number_ideal_norm(field_ring(K), Q) ^ v(Q))",
				By(host, factors[0], factors[2], nonzeroIdeals, IdealFactorizationNorm.At(K, v)))
			a.Show(
				"sum the multiplicities of p in the prime-power norms",
				By(host, prime, factors[0], factors[1], factors[3], norm, At(fromFactors, K, p, x, v)))
		})
	}),
})}
