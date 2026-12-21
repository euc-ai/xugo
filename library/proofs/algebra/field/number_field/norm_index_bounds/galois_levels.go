// galois_levels.go — the finite Galois levels of the fixed host ℂ: a host
// number field is a finite extension of ℚ inside the algebraic numbers,
// finitely many of them lie in one finite Galois extension of ℚ, and the
// absolute Galois group restricts onto the Galois group of each level.

package norm_index_bounds

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_polynomial"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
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
			a.Unfolded(host, number_field_places.NfHostDef),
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
				number_field_places.NfGaloisDef,
				number_field_places.NfHostDef,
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

// AbsoluteGroupAntitone — a larger host field has a smaller absolute Galois
// group: an automorphism fixing M pointwise fixes its part L.
var AbsoluteGroupAntitone = absoluteGroupAntitoneThm{family.Add(registry.ProofEntry{
	Name: "AbsoluteGroupAntitone",
	Key:  "prop_e7cb756f0a135b2a",
	Build: family.Theorem(Statement{
		Binders: "∀L M:field_ops(complex).",
		Hypotheses: []string{
			"L.carrier ⊆ M.carrier",
		},
		Conclusion: "nf_absolute(M).carrier ⊆ nf_absolute(L).carrier",
	}, func(a *Argument, L, M *Expr[FieldOps[Complex]], inclusion Fact) {
		a.Show(
			"an automorphism fixing M pointwise fixes L",
			Simp(
				Fwd(NfAbsoluteDef),
				Fwd(field_automorphism.GaloisGroupDef),
				Fwd(field_automorphism.FieldAutomorphismsDef)),
			BySets(inclusion))
	}),
})}

// AbsoluteRestriction — for a finite Galois extension E of F among the host
// number fields, restriction to E is a homomorphism of the absolute Galois
// group of F onto the Galois group of E over F, and the restriction of an
// element agrees with it on E: the algebraic numbers are the separable
// closure of F as of ℚ, and the automorphisms of E over F are those of ℂ.
var AbsoluteRestriction = absoluteRestrictionThm{family.Add(registry.ProofEntry{
	Name: "AbsoluteRestriction",
	Key:  "prop_997be7b8d6822502",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"galois_over(E, F.carrier, E.carrier)",
		},
		Conclusion: "group_homomorphism(nf_absolute(F), " +
			"    nf_relative_group(F, E), " +
			"    permutation_restrict(E.carrier)) ∧ " +
			"image(permutation_restrict(E.carrier), nf_absolute(F).carrier) = " +
			"nf_relative_group(F, E).carrier ∧ " +
			"(∀p:permutation(complex). " +
			"    p ∈ nf_absolute(F).carrier ⇒ " +
			"    ∀x:complex. " +
			"        x ∈ E.carrier ⇒ " +
			"        permutation_map(permutation_restrict(E.carrier, p), x) = permutation_map(p, x))",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], extension, galois Fact) {
		C := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		Q := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		carrierF := a.TermAs[Set[Complex]]("F.carrier")
		carrierE := a.TermAs[Set[Complex]]("E.carrier")
		hosts := a.Conjuncts(
			a.Unfolded(extension, number_field_places.NfExtensionDef),
			"F is a host",
			"E is a host",
			"F lies in E")
		atF := a.Conjuncts(
			GroupPremises(hosts[0], HostAlgebraic.At(F)),
			"F has the rationals of ℂ",
			"F is a subfield of ℂ",
			"ℚ lies in F",
			"F is finite over ℚ",
			"F lies in the algebraic numbers")
		subfieldE := a.Have(
			"E is a subfield of ℂ",
			"subfield(complex_field_ops, E.carrier)",
			By(hosts[1], HostAlgebraic.At(E)))
		inside := a.Conjuncts(
			a.Unfolded(hosts[1], number_field_places.NfHostDef),
			"E is a number field",
			"E is ℂ restricted to its carrier")[1]
		galoisC := a.Have(
			"E is Galois over F inside ℂ",
			"galois_over(complex_field_ops, F.carrier, E.carrier)",
			By(
				Normalized,
				inside,
				galois,
				galois_correspondence.RestrictFieldGalois.At(C, carrierE, carrierF, carrierE)))
		automorphisms := a.Have(
			"and its automorphisms over F are those of ℂ",
			"field_automorphisms(E, F.carrier, E.carrier) = "+
				"field_automorphisms(complex_field_ops, F.carrier, E.carrier)",
			By(
				Normalized,
				inside,
				galois_correspondence.RestrictFieldGalois.At(C, carrierE, carrierF, carrierE)))
		closure := a.Have(
			"the separable closure of F in ℂ is that of ℚ, the algebraic numbers",
			"separable_closure(complex_field_ops, F.carrier) = "+
				"separable_closure(complex_field_ops, rational_image(complex_field_ops))",
			By(
				complex_field.ComplexFieldCharacteristicZero,
				rational_image.RationalEmbedding.Read(complex_field.FieldOn),
				atF[1],
				atF[2],
				atF[4],
				complex_polynomial.AlgebraicallyClosed,
				separable_closure.SeparableClosureIntermediate.Read(complex_field.FieldOn).At(Q, carrierF)))
		restriction := a.Conjuncts(
			GroupPremises(
				atF[1],
				subfieldE,
				hosts[2],
				galoisC,
				complex_polynomial.AlgebraicallyClosed,
				separable_closure.AbsoluteGaloisRestriction.Read(complex_field.FieldOn).At(carrierF, carrierE)),
			"restriction to E is a homomorphism from the automorphisms of the separable closure of F",
			"onto the Galois group of E over F",
			"agreeing on E with the automorphism restricted")
		a.Show(
			"read at the absolute group of F and the Galois group of E over F",
			By(
				closure,
				automorphisms,
				restriction[0],
				restriction[1],
				restriction[2],
				NfAbsoluteDef,
				number_field_places.NfRelativeGroupDef,
				field_automorphism.GaloisGroupDef))
	}),
})}

// CharacterThroughLevel — a character of the absolute Galois group of F
// that kills the absolute group of a Galois host M over F factors through
// restriction to M: M is Galois over F, restriction maps the absolute group
// of F onto the Galois group of M over F, and an element restricting to the
// identity fixes M, so lies in the absolute group of M and in the kernel.
var CharacterThroughLevel = characterThroughLevelThm{family.Add(registry.ProofEntry{
	Name: "CharacterThroughLevel",
	Key:  "prop_db117ec85a301eff",
	Build: family.Theorem(Statement{
		Binders: "∀F M:field_ops(complex). ∀ρ:(permutation(complex) → complex).",
		Hypotheses: []string{
			"nf_extension(F, M)",
			"nf_galois(M)",
			"group_character(nf_absolute(F), ρ)",
			"nf_absolute(M).carrier ⊆ group_kernel(&1, nf_absolute(F).carrier, ρ)",
		},
		Conclusion: "∃χ:(permutation(complex) → complex). " +
			"    group_character(nf_relative_group(F, M), χ) ∧ " +
			"    (∀g:permutation(complex). " +
			"        g ∈ nf_absolute(F).carrier ⇒ ρ(g) = χ(permutation_restrict(M.carrier, g)))",
	}, func(
		a *Argument,
		F, M *Expr[FieldOps[Complex]],
		ρ *Arrow[Permutation[Complex], Complex],
		extension, galoisM, character, trivial Fact,
	) {
		C := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		Q := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		algebraic := a.TermAs[Set[Complex]](
			"separable_closure(complex_field_ops, rational_image(complex_field_ops))")
		carrierF := a.TermAs[Set[Complex]]("F.carrier")
		carrierM := a.TermAs[Set[Complex]]("M.carrier")
		hosts := a.Conjuncts(
			a.Unfolded(extension, number_field_places.NfExtensionDef),
			"F is a host",
			"M is a host",
			"F lies in M")
		overQ := a.Conjuncts(
			a.Unfolded(galoisM, number_field_places.NfGaloisDef),
			"M is a host",
			"M is Galois over its rationals")[1]
		atF := a.Conjuncts(
			GroupPremises(hosts[0], HostAlgebraic.At(F)),
			"F has the rationals of ℂ",
			"F is a subfield of ℂ",
			"ℚ lies in F",
			"F is finite over ℚ",
			"F lies in the algebraic numbers")
		atM := a.Conjuncts(
			GroupPremises(hosts[1], HostAlgebraic.At(M)),
			"M has the rationals of ℂ",
			"M is a subfield of ℂ",
			"ℚ lies in M",
			"M is finite over ℚ",
			"M lies in the algebraic numbers")
		inside := a.Conjuncts(
			a.Unfolded(hosts[1], number_field_places.NfHostDef),
			"M is a number field",
			"M is ℂ restricted to its carrier")[1]
		galoisQ := a.Have(
			"M is Galois over ℚ inside ℂ",
			"galois_over(complex_field_ops, rational_image(complex_field_ops), M.carrier)",
			By(
				Normalized,
				inside,
				atM[0],
				overQ,
				galois_correspondence.RestrictFieldGalois.At(C, carrierM, Q, carrierM)))
		galoisF := a.Have(
			"so M is Galois over F, in its own operations as in those of ℂ",
			"galois_over(M, F.carrier, M.carrier)",
			By(
				complex_field.ComplexFieldCharacteristicZero,
				rational_image.RationalEmbedding.Read(complex_field.FieldOn),
				atF[1],
				atM[1],
				atF[2],
				hosts[2],
				galoisQ,
				inside,
				galois_correspondence.GaloisTower.Read(complex_field.FieldOn).At(Q, carrierF, carrierM),
				galois_correspondence.RestrictFieldGalois.At(C, carrierM, carrierF, carrierM)))
		restriction := a.Conjuncts(
			GroupPremises(extension, galoisF, AbsoluteRestriction.At(F, M)),
			"restriction to M is a homomorphism",
			"onto the Galois group of M over F",
			"agreeing on M with the automorphism restricted")
		fixes := a.Have(
			"an automorphism over F restricting to the identity "+
				"on M fixes M, so lies in the absolute group of M",
			Statement{
				Binders: "∀k:permutation(complex).",
				Hypotheses: []string{
					"k ∈ nf_absolute(F).carrier",
					"permutation_restrict(M.carrier, k) = nf_relative_group(F, M).one",
				},
				Conclusion: "k ∈ nf_absolute(M).carrier",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Permutation[Complex]]("k")
				parts := b.Conjuncts(
					b.Assume(),
					"k lies in the absolute group of F",
					"it restricts to the identity on M")
				fixed := b.Have(
					"k fixes M pointwise",
					"∀x:complex. x ∈ M.carrier ⇒ permutation_map(k, x) = x",
					By(
						restriction[2].At(k),
						parts[1],
						parts[0],
						number_field_places.NfRelativeGroupDef,
						field_automorphism.GaloisGroupDef,
						group.RestrictGroupDef,
						symmetric_group.PermutationGroupDef,
						symmetric_group.MapIdentity))
				b.Show(
					"an automorphism over F fixing M is one over M",
					BySets(
						fixed,
						parts[0],
						field_automorphism.FieldAutomorphismsDef.At(C, carrierF, algebraic),
						field_automorphism.FieldAutomorphismsDef.At(C, carrierM, algebraic)))
			}))
		kernel := a.Have(
			"the kernel of restriction to M lies in the kernel of ρ",
			"group_kernel(nf_relative_group(F, M).one, "+
				"    nf_absolute(F).carrier, "+
				"    permutation_restrict(M.carrier)) ⊆ "+
				"group_kernel(&1, nf_absolute(F).carrier, ρ)",
			BySets(fixes, trivial, group_homomorphism.GroupKernelDef))
		a.Show(
			"so ρ descends to the Galois group of M over F",
			By(
				restriction[0],
				restriction[1],
				character,
				kernel,
				group_character.CharacterDescends.At(
					a.TermAs[group.GroupOps[Permutation[Complex]]]("nf_absolute(F)"),
					a.TermAs[group.GroupOps[Permutation[Complex]]]("nf_relative_group(F, M)"),
					a.TermAs[Fun[Permutation[Complex], Permutation[Complex]]]("permutation_restrict(M.carrier)"),
					ρ)))
	}),
})}

// FiniteGaloisLevels — restriction maps the absolute Galois group of F onto
// the Galois group of each finite Galois extension E of F; E and finitely
// many host fields lie in one Galois host; and finitely many characters of
// finite order of the absolute group of F all factor through the Galois
// group over F of one Galois host M holding E and those fields. Each
// character ρ is trivial on the absolute group of an extension lev(ρ) of F;
// a common Galois level M of E, the fields of T and the lev(ρ) has an
// absolute group inside every one of those kernels, so each ρ descends
// through restriction to M.
var FiniteGaloisLevels = finiteGaloisLevelsThm{family.Add(registry.ProofEntry{
	Name: "FiniteGaloisLevels",
	Key:  "prop_3bf52047ccfb77eb",
	Reading: "Absolute Galois restriction surjects onto every finite Galois level. Finitely " +
		"many fields and finite characters admit a common finite normal level in the fixed host.",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀T:set(field_ops(complex)).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"galois_over(E, F.carrier, E.carrier)",
			"finite(T)",
			"∀L:field_ops(complex). L ∈ T ⇒ nf_host(L)",
		},
		Conclusion: "image(permutation_restrict(E.carrier), nf_absolute(F).carrier) = " +
			"nf_relative_group(F, E).carrier ∧ " +
			"(∃K:field_ops(complex). " +
			"    nf_galois(K) ∧ " +
			"    E.carrier ⊆ K.carrier ∧ " +
			"    (∀L:field_ops(complex). L ∈ T ⇒ L.carrier ⊆ K.carrier)) ∧ " +
			"(∀X:set(permutation(complex) → complex). " +
			"    finite(X) ∧ (∀ρ:(permutation(complex) → complex). ρ ∈ X ⇒ nf_character(F, ρ)) ⇒ " +
			"    ∃M:field_ops(complex). " +
			"        nf_galois(M) ∧ " +
			"        E.carrier ⊆ M.carrier ∧ " +
			"        (∀L:field_ops(complex). L ∈ T ⇒ L.carrier ⊆ M.carrier) ∧ " +
			"        (∀ρ:(permutation(complex) → complex). " +
			"            ρ ∈ X ⇒ " +
			"            ∃χ:(permutation(complex) → complex). " +
			"                group_character(nf_relative_group(F, M), χ) ∧ " +
			"                (∀g:permutation(complex). " +
			"                    g ∈ nf_absolute(F).carrier ⇒ ρ(g) = χ(permutation_restrict(M.carrier, g)))))",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		T *Expr[Set[FieldOps[Complex]]],
		extension, galois, finiteT, hostsT Fact,
	) {
		carrierF := a.TermAs[Set[Complex]]("F.carrier")
		carrierE := a.TermAs[Set[Complex]]("E.carrier")
		hosts := a.Conjuncts(
			a.Unfolded(extension, number_field_places.NfExtensionDef),
			"F is a host",
			"E is a host",
			"F lies in E")
		a.Show(
			"the three statements in turn",
			SplitConjAll(
				Case(
					"restriction maps the absolute group of F onto the Galois group of E over F",
					By(extension, galois, AbsoluteRestriction.At(F, E))),
				Case(
					"E and the fields of T lie in one Galois host",
					By(hosts[1], finiteT, hostsT, CommonGaloisLevel.At(E, T))),
				Case(
					"finitely many characters of finite order factor through one common Galois level",
					Derive(func(b *Argument) {
						X := b.FixAs[Set[Fun[Permutation[Complex], Complex]]]("X")
						given := b.Conjuncts(
							b.Assume(),
							"X is finite",
							"each member of X is a character of finite order")
						lev, levDef := b.LetAs[Fun[Fun[Permutation[Complex], Complex], FieldOps[Complex]]](
							"lev",
							"λρ:(permutation(complex) → complex). εL:field_ops(complex). "+
								"    nf_extension(F, L) ∧ nf_absolute(L).carrier ⊆ group_kernel(&1, nf_absolute(F).carrier, ρ)")
						levels := b.Have(
							"each ρ in X is a character killing the absolute group of the extension lev(ρ) of F",
							Statement{
								Binders:    "∀ρ:(permutation(complex) → complex).",
								Hypotheses: []string{"ρ ∈ X"},
								Conclusion: "group_character(nf_absolute(F), ρ) ∧ " +
									"nf_extension(F, lev(ρ)) ∧ " +
									"nf_absolute(lev(ρ)).carrier ⊆ group_kernel(&1, nf_absolute(F).carrier, ρ)",
							},
							Derive(func(c *Argument) {
								ρ := c.FixAs[Fun[Permutation[Complex], Complex]]("ρ")
								inX := c.Assume()
								c.Show(
									"ρ has such an extension, and lev(ρ) chooses one",
									By(HilbertDenoted, given[1].At(ρ), inX, levDef, NfCharacterDef))
							}))
						fields := b.TermAs[Set[FieldOps[Complex]]]("T ∪ image(lev, X)")
						finiteFields := b.Have(
							"T with the fields lev(ρ) is finite",
							"finite(T ∪ image(lev, X))",
							By(finiteT, given[0], finite_set.FiniteUnion, finite_set.FiniteImage))
						hostFields := b.Have(
							"and consists of hosts",
							"∀L:field_ops(complex). L ∈ T ∪ image(lev, X) ⇒ nf_host(L)",
							By(hostsT, levels, set_basic.InUnion, set_basic.InImage, number_field_places.NfExtensionDef))
						M, common := b.ObtainAs[FieldOps[Complex]](
							"a Galois host M holding E, the fields of T and each lev(ρ)",
							"∃M:field_ops(complex). "+
								"    nf_galois(M) ∧ "+
								"    E.carrier ⊆ M.carrier ∧ "+
								"    (∀L:field_ops(complex). L ∈ T ∪ image(lev, X) ⇒ L.carrier ⊆ M.carrier)",
							By(hosts[1], finiteFields, hostFields, CommonGaloisLevel.At(E, fields)))
						level := b.Conjuncts(
							common,
							"M is a Galois host",
							"E lies in M",
							"so do the fields of T and each lev(ρ)")
						carrierM := b.TermAs[Set[Complex]]("M.carrier")
						extensionM := b.Have(
							"M is an extension of F",
							"nf_extension(F, M)",
							By(
								level[0],
								hosts[0],
								level[1],
								hosts[2],
								number_field_places.NfGaloisDef,
								number_field_places.NfExtensionDef,
								set_order.SubsetTrans.At(carrierF, carrierE, carrierM)))
						factors := b.Have(
							"each ρ in X factors through the Galois group of M over F",
							Statement{
								Binders:    "∀ρ:(permutation(complex) → complex).",
								Hypotheses: []string{"ρ ∈ X"},
								Conclusion: "∃χ:(permutation(complex) → complex). " +
									"    group_character(nf_relative_group(F, M), χ) ∧ " +
									"    (∀g:permutation(complex). " +
									"        g ∈ nf_absolute(F).carrier ⇒ ρ(g) = χ(permutation_restrict(M.carrier, g)))",
							},
							Derive(func(c *Argument) {
								ρ := c.FixAs[Fun[Permutation[Complex], Complex]]("ρ")
								inX := c.Assume()
								levρ := c.TermAs[FieldOps[Complex]]("lev(ρ)")
								inside := c.Have(
									"lev(ρ) lies in M",
									"lev(ρ).carrier ⊆ M.carrier",
									By(level[2].At(levρ), inX, set_basic.InUnion, set_image.FunInImage.At(lev, X, ρ)))
								c.Show(
									"the absolute group of M lies in that of lev(ρ), which ρ kills, so ρ descends through M",
									By(
										level[0],
										levels.At(ρ),
										inX,
										extensionM,
										inside,
										AbsoluteGroupAntitone.At(levρ, M),
										set_order.SubsetTrans.At(
											c.TermAs[Set[Permutation[Complex]]]("nf_absolute(M).carrier"),
											c.TermAs[Set[Permutation[Complex]]]("nf_absolute(lev(ρ)).carrier"),
											c.TermAs[Set[Permutation[Complex]]]("group_kernel(&1, nf_absolute(F).carrier, ρ)")),
										CharacterThroughLevel.At(F, M, ρ)))
							}))
						b.Take(M)
						b.Show(
							"M is the common level",
							By(level[0], level[1], level[2], factors, set_basic.InUnion))
					}))))
	}),
})}
