package valuation_tilt

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/norm_index_bounds"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_polynomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AlgebraicNumbersGaloisHost — the number fields inside the complex numbers
// consist of algebraic numbers, and every finite set of algebraic numbers lies
// in one of them that is Galois over the rationals. A host number field is
// finite over ℚ, so its elements are algebraic. An algebraic number is
// separable over ℚ, its minimal polynomial being irreducible in characteristic
// zero, so finitely many of them lie in a finite Galois extension of ℚ inside
// the algebraically closed ℂ, which with the operations of ℂ is a Galois host
// number field.
var AlgebraicNumbersGaloisHost = algebraicNumbersGaloisHostThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicNumbersGaloisHost",
	Key:  "prop_1e887d4ceec2df56",
	Reading: "Every number field inside the complex numbers consists of algebraic numbers, and " +
		"every finite set of algebraic numbers lies in one such field that is Galois over the rationals.",
	Build: family.Theorem(
		"(∀K:field_ops(complex). nf_host(K) ⇒ K.carrier ⊆ algebraic_numbers) ∧ "+
			"(∀S:set(complex). "+
			"    finite(S) ∧ S ⊆ algebraic_numbers ⇒ ∃K:field_ops(complex). nf_galois(K) ∧ S ⊆ K.carrier)",
		func(a *Argument) {
			Q := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
			subfieldQ := a.Have(
				"ℚ is a subfield of ℂ",
				"subfield(complex_field_ops, rational_image(complex_field_ops))",
				By(
					complex_field.ComplexFieldCharacteristicZero,
					rational_image.RationalEmbedding.Read(complex_field.FieldOn)))
			hosted := a.Have(
				"the elements of a number field inside ℂ are algebraic numbers",
				"∀K:field_ops(complex). nf_host(K) ⇒ K.carrier ⊆ algebraic_numbers",
				By(number_field_places.HostElementsAlgebraic, AlgebraicNumbersDef))
			separable := a.Have(
				"every algebraic number is separable over ℚ",
				Statement{
					Binders:    "∀x:complex.",
					Hypotheses: []string{"x ∈ algebraic_numbers"},
					Conclusion: "separable_over(complex_field_ops, rational_image(complex_field_ops), x)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					algebraicX := b.Assume()
					minimal := b.TermAs[Fun[Nat, Complex]](
						"minimal_polynomial(complex_field_ops, rational_image(complex_field_ops), x)")
					parts := b.Conjuncts(
						b.Unfolded(b.Unfolded(algebraicX, AlgebraicNumbersDef), algebraic_element.AlgebraicElementsDef),
						"x is a complex number",
						"x is algebraic over ℚ")
					b.Show(
						"in characteristic zero the irreducible minimal polynomial of x is separable",
						By(
							parts[0],
							parts[1],
							subfieldQ,
							complex_field.ComplexFieldCharacteristicZero,
							algebraic_element.MinimalPolynomialIrreducible.Read(complex_field.FieldOn).AsFact().At(Q, x),
							separable_polynomial.CharZeroIrreducibleSeparable.Read(complex_field.FieldOn).At(Q, minimal),
							galois_correspondence.SeparableOverDef))
				}))
			galois := a.Have(
				"finitely many algebraic numbers lie in a host number field Galois over ℚ",
				Statement{
					Binders:    "∀S:set(complex).",
					Hypotheses: []string{"finite(S) ∧ S ⊆ algebraic_numbers"},
					Conclusion: "∃K:field_ops(complex). nf_galois(K) ∧ S ⊆ K.carrier",
				},
				Derive(func(b *Argument) {
					S := b.FixAs[Set[Complex]]("S")
					given := b.Assume()
					separableS := b.Have(
						"the elements of S are separable over ℚ",
						"S ⊆ separable_closure(complex_field_ops, rational_image(complex_field_ops))",
						BySets(
							separable,
							given,
							separable_closure.SeparableClosureDef,
							complex_field.ComplexFieldOpsDef,
							set_basic.InUniv))
					P, level := b.ObtainAs[Set[Complex]](
						"so they lie in a finite Galois extension P of ℚ inside the algebraically closed ℂ",
						"∃P:set(complex). "+
							"    subfield(complex_field_ops, P) ∧ "+
							"    rational_image(complex_field_ops) ⊆ P ∧ "+
							"    S ⊆ P ∧ "+
							"    galois_over(complex_field_ops, rational_image(complex_field_ops), P)",
						By(
							subfieldQ,
							given,
							separableS,
							complex_polynomial.AlgebraicallyClosed,
							separable_closure.SeparableFiniteGalois.Read(complex_field.FieldOn).At(Q, S)))
					b.Take(b.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, P)"))
					b.Show(
						"P with the operations of ℂ is a Galois host number field holding S",
						By(level, norm_index_bounds.GaloisLevelHost.At(P), field.RestrictFieldDef))
				}))
			a.Show(
				"number fields inside ℂ consist of algebraic numbers, and "+
					"finitely many algebraic numbers lie in one Galois over ℚ",
				By(hosted, galois))
		}),
})}

// AlgebraicValuationPthRoot — every element of a valuation ring of the
// algebraic numbers above p is the p-th power of an element of the ring.
// Zero is the p-th power of zero. A nonzero y has a p-th root w among the
// algebraic numbers, which form an algebraically closed field. Either w lies
// in O, or its inverse does, and then w = y · (w⁻¹)^(p−1) is a product of
// members of O.
var AlgebraicValuationPthRoot = algebraicValuationPthRootThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationPthRoot",
	Key:  "prop_92a40a69340b9a4a",
	Reading: "Every element of a valuation ring O of the algebraic " +
		"numbers above p is the p-th power, in the multiplicative monoid of " +
		"ℂ, of an element of O itself; of p's primality only 0 < p is used.",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀y:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"y ∈ O",
		},
		Conclusion: "∃z:complex. z ∈ O ∧ monoid_pow(complex_mul, &1, z, p) = y",
	},
		func(a *Argument, p *Expr[Nat], O *Expr[Set[Complex]], y *Expr[Complex], valuation, member Fact) {
			ring := a.Conjuncts(
				a.Unfolded(valuation, AlgebraicValuationRingDef),
				"p is prime",
				"O is a subring of the algebraic numbers",
				"O holds every nonzero algebraic number or its inverse",
				"p is not a unit of O")
			prime, subring, dichotomy := ring[0], ring[1], ring[2]
			positive := a.Have(
				"a prime is positive",
				"0 < p",
				ByArith(prime, nat_prime.PrimeAtLeastTwo.At(p)))
			nonzero := a.Unless(
				a.TermAs[Bool]("y = &0"),
				"zero is the p-th power of zero",
				Given(func(b *Argument, isZero Fact) {
					b.Take(b.TermAs[Complex]("&0"))
					b.Show(
						"zero lies in O, and a positive power of zero is zero",
						By(
							isZero,
							member,
							positive,
							At(comm_ring.ZeroPowOn.Read(complex_field.CommRingOn), p),
							complex_field.ComplexRingDef))
				}))
			within := a.Have(
				"O lies in the algebraic numbers",
				"O ⊆ algebraic_numbers",
				By(
					subring,
					At(
						comm_ring.SubringSubset.Inst[Complex](),
						a.Term("restrict_ring(complex_ring, algebraic_numbers)"),
						O)))
			closed := a.Have(
				"the algebraic numbers with the operations of ℂ form an algebraically closed field",
				"field_on(restrict_field(complex_field_ops, algebraic_numbers)) ∧ "+
					"algebraically_closed_field(restrict_field(complex_field_ops, algebraic_numbers))",
				By(
					At(
						algebraic_closure.AlgebraicElementsAlgebraicallyClosed.Inst[Complex](),
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")),
					At(
						algebraic_closure.AlgebraicallyClosedFieldOnIff.Inst[Complex](),
						a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, algebraic_numbers)")),
					complex_field.FieldOn,
					complex_polynomial.AlgebraicallyClosed,
					complex_field.ComplexFieldCharacteristicZero,
					rational_image.RationalEmbedding.Read(complex_field.FieldOn),
					AlgebraicNumbersDef))
			w, root := a.ObtainAs[Complex](
				"so y, a nonzero algebraic number, has a p-th root w among the algebraic numbers",
				"∃w:complex. w ∈ algebraic_numbers ∧ w ≠ &0 ∧ monoid_pow(complex_mul, &1, w, p) = y",
				By(
					closed,
					nonzero,
					positive,
					a.Have(
						"y is an algebraic number",
						"y ∈ algebraic_numbers",
						BySets(member, within)),
					At(
						algebraic_closure.NthRootInClosedField.Inst[Complex](),
						a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, algebraic_numbers)"),
						y,
						p),
					field.RestrictFieldDef))
			parts := a.Conjuncts(
				root,
				"w is an algebraic number",
				"w is not zero",
				"w is a p-th root of y")
			ringO := a.Have(
				"O is a ring under the operations of ℂ",
				"comm_ring_on(restrict_ring(complex_ring, O))",
				By(
					subring,
					a.Have(
						"the algebraic numbers lie in ℂ",
						"algebraic_numbers ⊆ complex_ring.carrier",
						BySets()),
					At(
						comm_ring.SubringOfRestrict.Inst[Complex](),
						a.Term("complex_ring"),
						a.TermAs[Set[Complex]]("algebraic_numbers"),
						O),
					At(comm_ring.SubringRingOn.Read(complex_field.CommRingOn), O)))
			inO := a.Have(
				"w lies in O",
				"w ∈ O",
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("complex_inv(w) ∈ O"))
					b.When(
						"w⁻¹ lies in O: then w = y · (w⁻¹)^(p−1) is a product of members of O",
						func(c *Argument, inverseIn Fact) {
							inversePower := c.TermAs[Complex]("monoid_pow(complex_mul, &1, complex_inv(w), p - 1)")
							inverse := c.Have(
								"the (p − 1)-th powers of w and w⁻¹ are inverse",
								"monoid_pow(complex_mul, &1, w, p - 1) * monoid_pow(complex_mul, &1, complex_inv(w), p - 1) = &1",
								By(
									parts[1],
									At(
										comm_monoid.PowInverse.Read(complex_field.MulMonoid),
										w,
										c.TermAs[Complex]("complex_inv(w)"),
										c.TermAs[Nat]("p - 1")),
									field.MulRightInverse.Read(complex_field.Field)))
							peeled := c.Have(
								"so w^p is w times w^(p−1)",
								"monoid_pow(complex_mul, &1, w, p) = w * monoid_pow(complex_mul, &1, w, p - 1)",
								By(
									c.Have(
										"p is 1 + (p − 1)",
										"1 + (p - 1) = p",
										ByArith(positive)),
									At(
										comm_monoid.PowAdd.Read(complex_field.MulMonoid),
										w,
										c.TermAs[Nat]("1"),
										c.TermAs[Nat]("p - 1")),
									At(comm_monoid.PowOne.Read(complex_field.MulMonoid), w)))
							product := c.Have(
								"so w = w · w^(p−1) · (w⁻¹)^(p−1) = y · (w⁻¹)^(p−1)",
								"w = y * monoid_pow(complex_mul, &1, complex_inv(w), p - 1)",
								ByArith(Scaled(w, inverse), parts[2], Scaled(inversePower, peeled)))
							c.Show(
								"y and w⁻¹ lie in O, and O is closed under products and powers",
								By(
									comm_ring.MulIn.Read(ringO),
									comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ringO)),
									product,
									member,
									inverseIn))
						})
					b.Otherwise(
						"w⁻¹ is not in O: then w is, being a nonzero algebraic number",
						func(c *Argument, outside Fact) {
							c.Show(
								"O holds w or w⁻¹",
								By(At(dichotomy, w), parts[0], parts[1], outside))
						})
				}))
			a.Take(w)
			a.Show(
				"w is a p-th root of y in O",
				By(parts[2], inO))
		}),
})}

// AlgebraicValuationRoots — every element x of a valuation ring O of the
// algebraic numbers above p is the first term of a sequence in O each term
// of which is the p-th power of the next. Every element of O has a p-th root
// in O (AlgebraicValuationPthRoot), so the roots are chosen one after the
// other by dependent choice.
var AlgebraicValuationRoots = algebraicValuationRootsThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationRoots",
	Key:  "prop_8f9b6187d56e2c1e",
	Reading: "Every element of a valuation ring of the algebraic numbers has a compatible sequence " +
		"of p-power roots in the ring: r(0) is the element and each term is the p-th power of the next.",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"x ∈ O",
		},
		Conclusion: "∃r:(num → complex). " +
			"    r(0) = x ∧ (∀k:num. r(k) ∈ O ∧ monoid_pow(complex_mul, &1, r(k + 1), p) = r(k))",
	},
		func(a *Argument, p *Expr[Nat], O *Expr[Set[Complex]], x *Expr[Complex], valuation, member Fact) {
			a.Show(
				"starting at x, choose each term a p-th root in O of the one before",
				By(
					valuation,
					member,
					At(AlgebraicValuationPthRoot, p, O),
					nat_arith.DependentChoice.Inst[Complex]().At(
						a.TermAs[Fun2[Nat, Complex, Bool]]("λn:num. λy:complex. y ∈ O"),
						a.TermAs[Fun3[Nat, Complex, Complex, Bool]](
							"λn:num. λy:complex. λz:complex. monoid_pow(complex_mul, &1, z, p) = y"),
						x)))
		}),
})}
