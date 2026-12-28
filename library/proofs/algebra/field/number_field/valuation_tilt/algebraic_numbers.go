package valuation_tilt

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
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
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// AlgebraicNumbersGaloisHost — the number fields inside the complex numbers
// consist of algebraic numbers, and every finite set of algebraic numbers lies
// in one of them that is Galois over the rationals. A host number field is
// finite over ℚ, so its elements are algebraic
// (number_field_places.HostElementsAlgebraic). An algebraic number is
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
						b.Unfolded(
							b.Simplified(algebraicX, Fwd(number_field_places.AlgebraicNumbersDef)),
							algebraic_element.AlgebraicElementsDef),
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
						By(level, number_field_places.GaloisLevelHost.At(P), field.RestrictFieldDef))
				}))
			a.Show(
				"number fields inside ℂ consist of algebraic numbers, and "+
					"finitely many algebraic numbers lie in one Galois over ℚ",
				By(number_field_places.HostElementsAlgebraic, galois))
		}),
})}

// AlgebraicNumbersGaloisTower — over a number field E inside ℂ, the algebraic
// numbers are the union of an increasing tower of number fields K(n), each
// Galois over ℚ and containing E. The algebraic numbers form a countable set
// (number_field_places.AlgebraicNumbersCountable), enumerated by some e; each
// lies in a number field (AlgebraicNumbersGaloisHost). Starting from E, each
// field g(n) of a sequence and the number e(n) lie in a common Galois number
// field, the next one, and every algebraic number is some e(n) and lies in
// g(n + 1). The tower is K(n) = g(n + 1).
var AlgebraicNumbersGaloisTower = algebraicNumbersGaloisTowerThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicNumbersGaloisTower",
	Key:  "prop_f1c3094dcc3b219d",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(E)",
		},
		Conclusion: "∃K:num → field_ops(complex). " +
			"    (∀n:num. nf_galois(K(n)) ∧ E.carrier ⊆ K(n).carrier ∧ K(n).carrier ⊆ K(n + 1).carrier) ∧ " +
			"    (∀x:complex. x ∈ algebraic_numbers ⇒ ∃n:num. x ∈ K(n).carrier)",
	}, func(a *Argument, E *Expr[FieldOps[Complex]], host Fact) {
		galois := a.Conjuncts(
			AlgebraicNumbersGaloisHost,
			"every number field inside ℂ consists of algebraic numbers",
			"finitely many algebraic numbers lie in a number field Galois over ℚ")[1]
		inField := a.Have(
			"an algebraic number lies in a number field inside ℂ",
			"∀x:complex. x ∈ algebraic_numbers ⇒ ∃L:field_ops(complex). nf_host(L) ∧ x ∈ L.carrier",
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				algebraic := b.Assume()
				M, inM := b.ObtainAs[FieldOps[Complex]](
					"x lies in a Galois number field M",
					"∃M:field_ops(complex). nf_galois(M) ∧ {x} ⊆ M.carrier",
					By(
						algebraic,
						finite_set.FiniteSing.At(x),
						set_order.SingSubset.At(b.TermAs[Set[Complex]]("algebraic_numbers"), x),
						galois.At(b.TermAs[Set[Complex]]("{x}"))))
				b.Take(M)
				b.Show(
					"a number field holding x",
					BySets(inM, number_field_places.NfGaloisDef.At(M)))
			}))
		zeroIn := a.Have(
			"E holds the zero of ℂ",
			"complex_field_ops.zero ∈ E.carrier",
			By(host, number_field_places.HostAlgebraic.At(E), field.SubfieldDef))
		nonempty := a.Have(
			"the algebraic numbers are not empty: E, a number field, consists of them",
			"algebraic_numbers ≠ ∅",
			BySets(host, zeroIn, number_field_places.HostElementsAlgebraic.At(E)))
		_, enumerated := a.ObtainAs[Fun[Nat, Complex]](
			"a countable set, not empty, they are enumerated by some e",
			"∃e:num → complex. algebraic_numbers = image(e, 𝕌)",
			By(
				nonempty,
				number_field_places.AlgebraicNumbersCountable,
				cardinal.CountableEnumeration.At(a.TermAs[Set[Complex]]("algebraic_numbers"))))
		step := a.Have(
			"a number field H containing E and the number e(n) lie in a Galois number field G",
			Statement{
				Binders:    "∀n:num. ∀H:field_ops(complex).",
				Hypotheses: []string{"nf_host(H) ∧ E.carrier ⊆ H.carrier"},
				Conclusion: "∃G:field_ops(complex). " +
					"    (nf_host(G) ∧ E.carrier ⊆ G.carrier) ∧ " +
					"    (nf_galois(G) ∧ H.carrier ⊆ G.carrier ∧ e(n) ∈ G.carrier)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				H := b.FixAs[FieldOps[Complex]]("H")
				given := b.Assume()
				M, inM := b.ObtainAs[FieldOps[Complex]](
					"e(n), an algebraic number, lies in a number field M",
					"∃M:field_ops(complex). nf_host(M) ∧ e(n) ∈ M.carrier",
					BySets(enumerated, inField.At(b.TermAs[Complex]("e(n)"))))
				hosts := b.Have(
					"the one field of {M} is a number field",
					"∀L:field_ops(complex). L ∈ {M} ⇒ nf_host(L)",
					BySets(inM))
				G, common := b.ObtainAs[FieldOps[Complex]](
					"H and M lie in one Galois number field G",
					"∃G:field_ops(complex). "+
						"    nf_galois(G) ∧ "+
						"    H.carrier ⊆ G.carrier ∧ "+
						"    (∀L:field_ops(complex). L ∈ {M} ⇒ L.carrier ⊆ G.carrier)",
					By(
						hosts,
						given,
						finite_set.FiniteSing.At(M),
						number_field_places.CommonGaloisLevel.At(H, b.TermAs[Set[FieldOps[Complex]]]("{M}"))))
				b.Take(G)
				b.Show(
					"G contains E, H and e(n)",
					BySets(given, inM, common, number_field_places.NfGaloisDef))
			}))
		_, chosen := a.ObtainAs[Fun[Nat, FieldOps[Complex]]](
			"dependent choice from E gives a sequence g of such fields",
			"∃g:num → field_ops(complex). "+
				"    g(0) = E ∧ "+
				"    (∀n:num. "+
				"        (nf_host(g(n)) ∧ E.carrier ⊆ g(n).carrier) ∧ "+
				"        (nf_galois(g(n + 1)) ∧ g(n).carrier ⊆ g(n + 1).carrier ∧ e(n) ∈ g(n + 1).carrier))",
			By(
				host,
				step,
				set_order.SubsetRefl.At(a.TermAs[Set[Complex]]("E.carrier")),
				nat_arith.DependentChoice.At(
					a.TermAs[Fun2[Nat, FieldOps[Complex], Bool]](
						"λn:num. λH:field_ops(complex). nf_host(H) ∧ E.carrier ⊆ H.carrier"),
					a.TermAs[Fun3[Nat, FieldOps[Complex], FieldOps[Complex], Bool]](
						"λn:num. λH:field_ops(complex). λG:field_ops(complex). "+
							"    nf_galois(G) ∧ H.carrier ⊆ G.carrier ∧ e(n) ∈ G.carrier"),
					E)))
		K, tower := a.LetAs[Fun[Nat, FieldOps[Complex]]]("K", "λn:num. g(n + 1)")
		a.Take(K)
		levels := a.Have(
			"the fields K(n) = g(n + 1) are Galois, contain E and increase",
			"∀n:num. nf_galois(K(n)) ∧ E.carrier ⊆ K(n).carrier ∧ K(n).carrier ⊆ K(n + 1).carrier",
			tower.Rw(),
			By(chosen))
		covering := a.Have(
			"every algebraic number lies in one of them",
			"∀x:complex. x ∈ algebraic_numbers ⇒ ∃n:num. x ∈ K(n).carrier",
			tower.Rw(),
			Derive(func(b *Argument) {
				b.FixAs[Complex]("x")
				algebraic := b.Assume()
				i, listed := b.ObtainAs[Nat](
					"x is a number e(i) of the enumeration",
					"∃i:num. x = e(i)",
					BySets(enumerated, algebraic))
				b.Take(i)
				b.Show(
					"and lies in g(i + 1)",
					By(listed, chosen))
			}))
		a.Show(
			"the fields K(n) form the tower",
			By(levels, covering))
	}),
})}

// AlgebraicNumbersAlgebraicallyClosed — the algebraic numbers form an
// algebraically closed field under the operations of ℂ: they are the elements
// of the algebraically closed ℂ algebraic over its subfield ℚ.
var AlgebraicNumbersAlgebraicallyClosed = algebraicNumbersAlgebraicallyClosedThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicNumbersAlgebraicallyClosed",
	Key:  "prop_8b45e743e50c7b8",
	Build: family.Theorem(
		"algebraically_closed_field(restrict_field(complex_field_ops, algebraic_numbers))",
		func(a *Argument) {
			a.Show(
				"the elements of the algebraically closed ℂ algebraic over ℚ form an algebraically closed field",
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
					number_field_places.AlgebraicNumbersDef))
		}),
})}

// AlgebraicValuationPthRoot — every element of a valuation ring of the
// algebraic numbers above p is the p-th power of an element of the ring.
// Zero is the p-th power of zero. A nonzero y has a p-th root w among the
// algebraic numbers, which form an algebraically closed field
// (AlgebraicNumbersAlgebraicallyClosed). Either w lies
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
			clauses := readValuationRingDef(a, valuation)
			positive := a.Have(
				"a prime is positive",
				"0 < p",
				ByArith(clauses.prime, nat_prime.PrimeAtLeastTwo.At(p)))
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
			within := a.Conjuncts(
				GroupPremises(clauses.subring, clauses.total, At(AlgebraicValuationIntegrallyClosed, O)),
				"O lies in the algebraic numbers",
				"and is integrally closed in them")[0]
			w, root := a.ObtainAs[Complex](
				"so y, a nonzero algebraic number, has a p-th root w among the algebraic numbers",
				"∃w:complex. w ∈ algebraic_numbers ∧ w ≠ &0 ∧ monoid_pow(complex_mul, &1, w, p) = y",
				By(
					AlgebraicNumbersField,
					AlgebraicNumbersAlgebraicallyClosed,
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
					clauses.subring,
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
								By(At(clauses.total, w), parts[0], parts[1], outside))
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

// AlgebraicNumbersField — the algebraic numbers form a field under the
// operations of ℂ, whose ring is the ring of ℂ restricted to them: they are
// the elements of ℂ algebraic over its subfield ℚ, which form a subfield.
var AlgebraicNumbersField = algebraicNumbersFieldThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicNumbersField",
	Key:  "prop_8fdc8668da005bf3",
	Build: family.Theorem(
		"field_on(restrict_field(complex_field_ops, algebraic_numbers)) ∧ "+
			"field_ring(restrict_field(complex_field_ops, algebraic_numbers)) = "+
			"restrict_ring(complex_ring, algebraic_numbers)",
		func(a *Argument) {
			complexField := a.TermAs[FieldOps[Complex]]("complex_field_ops")
			numbers := a.TermAs[Set[Complex]]("algebraic_numbers")
			a.Show(
				"the elements of ℂ algebraic over its subfield ℚ "+
					"form a subfield, whose ring is the restriction of ℂ's",
				By(
					complex_field.ComplexFieldCharacteristicZero,
					rational_image.RationalEmbedding.Read(complex_field.FieldOn),
					complex_field.FieldOn,
					algebraic_element.AlgebraicElementsSubfield.At(
						complexField,
						a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")),
					field.SubfieldFieldOn.At(complexField, numbers),
					number_field_places.AlgebraicNumbersDef,
					field.RestrictFieldRing.At(complexField, numbers),
					complex_field.ComplexFieldOpsDef,
					complex_field.ComplexRingDef,
					field.FieldRingDef))
		}),
})}

// AlgebraicNumbersRing — the algebraic numbers form a commutative ring under
// the operations of ℂ: they form a field whose ring is the ring of ℂ
// restricted to them (AlgebraicNumbersField), and the ring of a field is a
// commutative ring.
var AlgebraicNumbersRing = algebraicNumbersRingThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicNumbersRing",
	Key:  "prop_e14afedda6f89535",
	Build: family.Theorem("comm_ring_on(restrict_ring(complex_ring, algebraic_numbers))",
		func(a *Argument) {
			a.Show(
				"the ring of the field of algebraic numbers",
				By(
					Normalized,
					AlgebraicNumbersField,
					field.RingOn.At(
						a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, algebraic_numbers)"))))
		}),
})}
