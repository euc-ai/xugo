// galois_levels.go — the finite Galois levels of the fixed host ℂ: a host
// number field is a finite extension of ℚ inside the algebraic numbers, it
// lies in a finite Galois extension of ℚ, such an extension is itself a
// Galois host, and finitely many hosts lie in one.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_polynomial"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// HostAlgebraic — a host number field K has the rationals of ℂ, is a
// subfield of ℂ of finite degree over ℚ, and lies in the algebraic numbers:
// each of its elements is algebraic over ℚ, and in characteristic zero its
// irreducible minimal polynomial is separable.
var HostAlgebraic = hostAlgebraicThm{family.Add(registry.ProofEntry{
	Name: "HostAlgebraic",
	Key:  "prop_a5999dce52c82831",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "rational_image(K) = rational_image(complex_field_ops) ∧ " +
			"subfield(complex_field_ops, K.carrier) ∧ " +
			"rational_image(complex_field_ops) ⊆ K.carrier ∧ " +
			"finite_extension(complex_field_ops, rational_image(complex_field_ops), K.carrier) ∧ " +
			"K.carrier ⊆ «algebraic»",
		Abbrev: Abbrev{
			{Name: "algebraic", Text: "separable_closure(complex_field_ops, " +
				"    rational_image(complex_field_ops))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		carrierK := a.TermAs[Set[Complex]]("K.carrier")
		Q := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		ownQ := a.TermAs[Set[Complex]]("rational_image(K)")
		hostParts := a.Conjuncts(
			a.Unfolded(host, NfHostDef),
			"K is a number field",
			"K is ℂ restricted to its carrier")
		numberField, inside := hostParts[0], hostParts[1]
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		subfieldK := a.Have(
			"K is a subfield of ℂ",
			"subfield(complex_field_ops, K.carrier)",
			By(
				Normalized,
				inside,
				fieldK,
				field.SubfieldFieldOn.Read(complex_field.FieldOn).At(carrierK),
				set_order.SubsetUniv.At(carrierK)))
		rationals := a.Have(
			"K and ℂ have the same rationals",
			"rational_image(K) = rational_image(complex_field_ops)",
			By(
				Normalized,
				inside,
				subfieldK,
				complex_field.ComplexFieldCharacteristicZero,
				rational_image.RationalImageRestrict.Read(complex_field.FieldOn).At(carrierK)))
		finiteOverOwn := a.Have(
			"K is a finite extension of its rationals",
			"finite_extension(K, rational_image(K), K.carrier)",
			By(
				Normalized,
				numberField,
				number_field.NumberFieldDef,
				field_extension.FiniteExtensionDef.At(K, ownQ, carrierK),
				module_record.RestrictModuleCarrier,
				module_record.RegularModuleDef))
		finite := a.Have(
			"so K is a finite extension of ℚ inside ℂ",
			"finite_extension(complex_field_ops, rational_image(complex_field_ops), K.carrier)",
			By(
				Normalized,
				finiteOverOwn,
				inside,
				rationals,
				field_extension.FiniteExtensionDef,
				field.RestrictFieldRecords))
		rationalParts := a.Conjuncts(
			a.Have(
				"ℚ is a subfield of ℂ, and it lies in K",
				"subfield(complex_field_ops, rational_image(complex_field_ops)) ∧ "+
					"rational_image(complex_field_ops) ⊆ K.carrier",
				By(
					numberField,
					rationals,
					complex_field.ComplexFieldCharacteristicZero,
					rational_image.RationalEmbedding.Read(complex_field.FieldOn),
					number_field.NumberFieldScalars.Read(fieldK),
					field.SubfieldDef)),
			"ℚ is a subfield of ℂ",
			"ℚ lies in K")
		separable := a.Have(
			"every element of K is separable over ℚ",
			Statement{
				Binders:    "∀x:complex.",
				Hypotheses: []string{"x ∈ K.carrier"},
				Conclusion: "separable_over(complex_field_ops, rational_image(complex_field_ops), x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				xInK := b.Assume()
				minimal := b.TermAs[Fun[Nat, Complex]](
					"minimal_polynomial(complex_field_ops, rational_image(complex_field_ops), x)")
				b.Show(
					"x is algebraic over ℚ, and in characteristic zero its irreducible minimal polynomial is separable",
					By(
						xInK,
						subfieldK,
						rationalParts[0],
						rationalParts[1],
						finite,
						complex_field.ComplexFieldCharacteristicZero,
						complex_field.ComplexFieldOpsDef,
						set_basic.InUniv,
						algebraic_element.FiniteExtensionAlgebraic.Read(complex_field.FieldOn).At(Q, carrierK, x),
						algebraic_element.MinimalPolynomialIrreducible.Read(complex_field.FieldOn).AsFact().At(Q, x),
						separable_polynomial.CharZeroIrreducibleSeparable.Read(complex_field.FieldOn).At(Q, minimal),
						galois_correspondence.SeparableOverDef))
			}))
		algebraic := a.Have(
			"so K lies in the algebraic numbers",
			"K.carrier ⊆ «algebraic»",
			BySets(
				separable,
				separable_closure.SeparableClosureDef,
				complex_field.ComplexFieldOpsDef,
				set_basic.InUniv))
		a.Show(
			"the five facts together",
			By(rationals, subfieldK, rationalParts[1], finite, algebraic))
	}),
})}

// HostGaloisClosure — a host number field L lies in a finite Galois
// extension P of ℚ inside ℂ: L is generated over ℚ by finitely many
// algebraic numbers, which lie in such a P, and P then holds the field they
// generate.
var HostGaloisClosure = hostGaloisClosureThm{family.Add(registry.ProofEntry{
	Name: "HostGaloisClosure",
	Key:  "prop_b1cf841218ba3d68",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(L)",
		},
		Conclusion: "∃P:set(complex). " +
			"    subfield(complex_field_ops, P) ∧ " +
			"    rational_image(complex_field_ops) ⊆ P ∧ " +
			"    galois_over(complex_field_ops, rational_image(complex_field_ops), P) ∧ " +
			"    L.carrier ⊆ P",
	}, func(a *Argument, L *Expr[FieldOps[Complex]], host Fact) {
		carrierL := a.TermAs[Set[Complex]]("L.carrier")
		Q := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		algebraic := a.TermAs[Set[Complex]](
			"separable_closure(complex_field_ops, rational_image(complex_field_ops))")
		parts := a.Conjuncts(
			GroupPremises(host, HostAlgebraic.At(L)),
			"L has the rationals of ℂ",
			"L is a subfield of ℂ",
			"ℚ lies in L",
			"L is finite over ℚ",
			"L lies in the algebraic numbers")
		subfieldQ := a.Have(
			"ℚ is a subfield of ℂ",
			"subfield(complex_field_ops, rational_image(complex_field_ops))",
			By(
				complex_field.ComplexFieldCharacteristicZero,
				rational_image.RationalEmbedding.Read(complex_field.FieldOn)))
		S, generators := a.ObtainAs[Set[Complex]](
			"L is generated over ℚ by a finite set S of its elements",
			"∃S:set(complex). "+
				"    finite(S) ∧ "+
				"    S ⊆ L.carrier ∧ "+
				"    field_adjoin(complex_field_ops, rational_image(complex_field_ops), S) = L.carrier",
			By(
				parts[1],
				subfieldQ,
				parts[2],
				parts[3],
				algebraic_element.FiniteExtensionFinitelyGenerated.Read(complex_field.FieldOn).At(Q, carrierL)))
		P, level := a.ObtainAs[Set[Complex]](
			"the algebraic numbers S lie in a finite Galois extension P of ℚ",
			"∃P:set(complex). "+
				"    subfield(complex_field_ops, P) ∧ "+
				"    rational_image(complex_field_ops) ⊆ P ∧ "+
				"    S ⊆ P ∧ "+
				"    galois_over(complex_field_ops, rational_image(complex_field_ops), P)",
			By(
				subfieldQ,
				parts[4],
				generators,
				complex_polynomial.AlgebraicallyClosed,
				set_order.SubsetTrans.At(S, carrierL, algebraic),
				separable_closure.SeparableFiniteGalois.Read(complex_field.FieldOn).At(Q, S)))
		a.Take(P)
		a.Show(
			"P holds the field S generates over ℚ, which is L",
			By(
				Normalized,
				generators,
				level,
				algebraic_element.AdjoinLeast.Read(complex_field.FieldOn).At(Q, S, P)))
	}),
})}

// GaloisLevelHost — a finite Galois extension P of ℚ inside ℂ, read with
// the operations of ℂ, is a Galois host number field: it is a field of
// characteristic zero with the rationals of ℂ, finite over them, and Galois
// over them in its own operations as in those of ℂ.
var GaloisLevelHost = galoisLevelHostThm{family.Add(registry.ProofEntry{
	Name: "GaloisLevelHost",
	Key:  "prop_d2490c4520c212ca",
	Build: family.Theorem(Statement{
		Binders: "∀P:set(complex).",
		Hypotheses: []string{
			"subfield(complex_field_ops, P)",
			"rational_image(complex_field_ops) ⊆ P",
			"galois_over(complex_field_ops, rational_image(complex_field_ops), P)",
		},
		Conclusion: "nf_galois(restrict_field(complex_field_ops, P))",
	}, func(a *Argument, P *Expr[Set[Complex]], subfieldP, rationalsInP, galois Fact) {
		C := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		Q := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		fieldP := a.Have(
			"P with the operations of ℂ is a field of characteristic zero",
			"field_on(restrict_field(complex_field_ops, P)) ∧ "+
				"characteristic_zero(field_ring(restrict_field(complex_field_ops, P)))",
			By(
				subfieldP,
				complex_field.ComplexFieldCharacteristicZero,
				field.SubfieldFieldOn.Read(complex_field.FieldOn),
				ring.CharacteristicZeroDef,
				field.FieldRingDef,
				field.RestrictFieldDef))
		rationals := a.Have(
			"with the rationals of ℂ",
			"rational_image(restrict_field(complex_field_ops, P)) = rational_image(complex_field_ops)",
			By(
				subfieldP,
				complex_field.ComplexFieldCharacteristicZero,
				rational_image.RationalImageRestrict.Read(complex_field.FieldOn).At(P)))
		vectors := a.Have(
			"its vectors are the elements of P inside ℂ",
			"regular_module(field_ring(restrict_field(complex_field_ops, P))) = "+
				"restrict_module(regular_module(field_ring(complex_field_ops)), P)",
			Simp(
				Fwd(module_record.RegularModuleDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(field.FieldRingDef),
				Fwd(field.RestrictFieldDef)),
			Refl())
		numberField := a.Have(
			"so P is a number field",
			"number_field(restrict_field(complex_field_ops, P))",
			By(
				rationals,
				vectors,
				fieldP,
				galois,
				galois_correspondence.GaloisOverDef.At(C, Q, P),
				number_field.NumberFieldDef,
				field_extension.FiniteExtensionDef,
				field.RestrictFieldRecords))
		a.Show(
			"a host, Galois over its rationals as P is over ℚ in ℂ",
			By(
				Normalized,
				numberField,
				rationals,
				galois,
				NfGaloisDef,
				NfHostDef,
				galois_correspondence.RestrictFieldGalois.At(C, P, Q, P)))
	}),
})}

// CommonGaloisLevel — a host number field E and finitely many host number
// fields T lie in one Galois host number field K. By induction on T: a
// Galois closure of E starts it, and a Galois closure of each further field
// joins the level reached so far inside a larger finite Galois extension of
// ℚ, the finite Galois extensions of ℚ being directed.
var CommonGaloisLevel = commonGaloisLevelThm{family.Add(registry.ProofEntry{
	Name: "CommonGaloisLevel",
	Key:  "prop_37362f2a6d6d7114",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀T:set(field_ops(complex)).",
		Hypotheses: []string{
			"nf_host(E)",
			"finite(T)",
			"∀L:field_ops(complex). L ∈ T ⇒ nf_host(L)",
		},
		Conclusion: "∃K:field_ops(complex). " +
			"    nf_galois(K) ∧ E.carrier ⊆ K.carrier ∧ (∀L:field_ops(complex). L ∈ T ⇒ L.carrier ⊆ K.carrier)",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		T *Expr[Set[FieldOps[Complex]]],
		hostE, finiteT, hostsT Fact,
	) {
		Q := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		P, level := a.ObtainAs[Set[Complex]](
			"E and the fields of T lie in one finite Galois extension P of ℚ",
			"∃P:set(complex). "+
				"    subfield(complex_field_ops, P) ∧ "+
				"    rational_image(complex_field_ops) ⊆ P ∧ "+
				"    galois_over(complex_field_ops, rational_image(complex_field_ops), P) ∧ "+
				"    E.carrier ⊆ P ∧ "+
				"    (∀L:field_ops(complex). L ∈ T ⇒ L.carrier ⊆ P)",
			ByInduction(finite_set.FiniteInduct, finiteT, Generalizing(hostsT),
				Case(
					"with no field besides E, a Galois closure of E",
					Derive(func(b *Argument) {
						b.Assume()
						b.Show(
							"a Galois closure of E holds E, and nothing else is asked",
							By(hostE, set_basic.NotInEmpty, HostGaloisClosure.At(E)))
					})),
				Case(
					"one more field x joins the level reached for s",
					Derive(func(b *Argument) {
						x := b.FixAs[FieldOps[Complex]]("x")
						b.FixAs[Set[FieldOps[Complex]]]("s")
						ih := b.Assume()
						hosts := b.Assume()
						P0, before := b.ObtainAs[Set[Complex]](
							"E and the fields of s lie in a finite Galois extension P₀ of ℚ",
							"∃P₀:set(complex). "+
								"    subfield(complex_field_ops, P₀) ∧ "+
								"    rational_image(complex_field_ops) ⊆ P₀ ∧ "+
								"    galois_over(complex_field_ops, rational_image(complex_field_ops), P₀) ∧ "+
								"    E.carrier ⊆ P₀ ∧ "+
								"    (∀L:field_ops(complex). L ∈ s ⇒ L.carrier ⊆ P₀)",
							By(hosts, set_basic.InInsert, ih))
						P1, closure := b.ObtainAs[Set[Complex]](
							"x lies in a finite Galois extension P₁ of ℚ",
							"∃P₁:set(complex). "+
								"    subfield(complex_field_ops, P₁) ∧ "+
								"    rational_image(complex_field_ops) ⊆ P₁ ∧ "+
								"    galois_over(complex_field_ops, rational_image(complex_field_ops), P₁) ∧ "+
								"    x.carrier ⊆ P₁",
							By(hosts, set_basic.InInsert, HostGaloisClosure.At(x)))
						P2, joined := b.ObtainAs[Set[Complex]](
							"the two lie in one finite Galois extension P₂ of ℚ",
							"∃P₂:set(complex). "+
								"    subfield(complex_field_ops, P₂) ∧ "+
								"    rational_image(complex_field_ops) ⊆ P₂ ∧ "+
								"    galois_over(complex_field_ops, rational_image(complex_field_ops), P₂) ∧ "+
								"    P₀ ⊆ P₂ ∧ "+
								"    P₁ ⊆ P₂",
							By(
								complex_field.ComplexFieldCharacteristicZero,
								rational_image.RationalEmbedding.Read(complex_field.FieldOn),
								before,
								closure,
								complex_polynomial.AlgebraicallyClosed,
								separable_closure.FiniteLevelsDirected.Read(complex_field.FieldOn).At(Q, P0, P1)))
						b.Take(P2)
						b.Show(
							"P₂ holds E, x and the fields of s",
							BySets(before, closure, joined, set_basic.InInsert))
					}))))
		a.Take(a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, P)"))
		a.Show(
			"P read as a field of ℂ is a Galois host holding E and the fields of T",
			By(level, field.RestrictFieldDef, field.FieldCarrierDef, GaloisLevelHost.At(P)))
	}),
})}
