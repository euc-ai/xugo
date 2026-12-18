package different

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_ideals"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/trace_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// TraceDualInclusionAndBidual — in a number field, trace duality reverses
// inclusion and is an involution on full integer lattices: an element whose
// traces against a set are integers has integer traces against any smaller
// full lattice, and the trace dual of a full lattice is a full lattice whose
// trace dual is the original (TraceDualFull).
var TraceDualInclusionAndBidual = traceDualInclusionAndBidualThm{family.Add(registry.ProofEntry{
	Name: "TraceDualInclusionAndBidual",
	Key:  "prop_dcb4f501310128c1",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀M N:set(A).",
		Hypotheses: []string{
			"number_field(L)",
			"full_integer_lattice(L, M)",
			"M ⊆ N",
		},
		Conclusion: "trace_dual(L, rational_image(L), N, integer_image(field_ring(L))) ⊆ " +
			"trace_dual(L, rational_image(L), M, integer_image(field_ring(L))) ∧ " +
			"trace_dual(L, " +
			"    rational_image(L), " +
			"    trace_dual(L, rational_image(L), M, integer_image(field_ring(L))), " +
			"    integer_image(field_ring(L))) = " +
			"M",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		M, N *Expr[Set[A]],
		numberField, fullM, inclusion Fact,
	) {
		reverse := a.Have(
			"testing the trace against N tests it against the smaller M",
			"trace_dual(L, rational_image(L), N, integer_image(field_ring(L))) ⊆ "+
				"trace_dual(L, rational_image(L), M, integer_image(field_ring(L)))",
			Simp(Fwd(trace_dual.TraceDualDef)),
			BySets(inclusion))
		a.Show(
			"and the trace dual of the full lattice M dualizes back to M",
			By(reverse, numberField, fullM, ring_of_integers.TraceDualFull.Read(L).At(M)))
	}),
})}

// CodifferentStructure — the codifferent is a bounded invertible fractional
// ideal containing the algebraic integers, and the different is its nonzero
// integral inverse. An integral basis serves over both scalar rings.
var CodifferentStructure = codifferentStructureThm{family.Add(registry.ProofEntry{
	Name: "CodifferentStructure",
	Key:  "prop_689c36e8b003459",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A).",
		Hypotheses: []string{"number_field(L)"},
		Conclusion: "bounded_fractional(field_ring(L), «O», «Codifferent») ∧ " +
			"«O» ⊆ «Codifferent» ∧ " +
			"invertible_fractional(field_ring(L), «O», «Codifferent») ∧ " +
			"ring_ideal(«R», number_different(L)) ∧ " +
			"number_different(L) ≠ {L.zero}",
		Abbrev: Abbrev{
			{Name: "Z", Text: "integer_image(field_ring(L))"},
			{Name: "O", Text: "ring_of_integers(field_ring(L))"},
			{Name: "R", Text: "restrict_ring(field_ring(L), «O»)"},
			{Name: "Regular", Text: "regular_module(field_ring(L))"},
			{Name: "Codifferent", Text: "trace_dual(L, rational_image(L), «O», «Z»)"},
			{Name: "InverseCodifferent", Text: "fractional_inverse(field_ring(L), «O», «Codifferent»)"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], numberField Fact) {
		fieldL := a.TermAs[FieldOps[A]]("L")
		rationals := a.TermAs[Set[A]]("rational_image(L)")
		integers := a.TermAs[Set[A]]("«Z»")
		integerRing := a.TermAs[Set[A]]("«O»")
		fieldData := a.Conjuncts(
			a.Unfolded(numberField, number_field.NumberFieldDef),
			"L is a field",
			"L has characteristic zero",
			"L is finite-dimensional over its rational image")
		characteristicZero, finiteDimension := fieldData[1], fieldData[2]
		rationalSubfield := a.Have(
			"the rational image is a subfield in characteristic zero",
			"subfield(L, rational_image(L))",
			By(characteristicZero, rational_image.RationalEmbedding.Read(L)))
		finiteExtension := a.Have(
			"L is a finite extension of the rational image",
			"finite_extension(L, rational_image(L), L.carrier)",
			Derive(func(a *Argument) {
				carrier := a.Have(
					"the regular module has the field carrier",
					"«Regular».carrier = L.carrier",
					Simp(Fwd(module_record.RegularModuleDef), Fwd(field.FieldRingDef)),
					Basic())
				restriction := a.Have(
					"restriction to the whole field preserves the regular module",
					"restrict_module(«Regular», L.carrier) = «Regular»",
					By(
						carrier,
						module_record.RestrictModuleCarrier.At(a.TermAs[module_record.ModuleOps[A, A]]("«Regular»"))))
				a.Show(
					"the regular module is finite-dimensional on this carrier",
					By(
						Normalized,
						finiteDimension,
						restriction,
						field_extension.FiniteExtensionDef.At(fieldL, rationals, a.TermAs[Set[A]]("L.carrier"))))
			}))
		integerScalars := a.Have(
			"the integer image is a subring inside its rational fraction field",
			"«Z» ⊆ rational_image(L) ∧ "+
				"subring(field_ring(L), «Z») ∧ "+
				"fraction_field_carrier(restrict_ring(field_ring(L), rational_image(L)), «Z»)",
			By(characteristicZero, int_lattice.IntegerRationalImagesStructure.Read(L)))
		integerSubring := a.Have(
			"the algebraic integers form a subring containing the integer image",
			"subring(field_ring(L), «O») ∧ «Z» ⊆ «O»",
			By(numberField, integral_closure.IntegralClosureSubring.Read(L)))
		fractionField := a.Have(
			"L is the fraction field of its ring of integers",
			"fraction_field_carrier(field_ring(L), «O»)",
			By(numberField, ring_of_integers.RingOfIntegersFractionField.Read(L)))
		freeRank := a.Conjuncts(
			GroupPremises(L, numberField, ring_of_integers.RingOfIntegersFreeRankN.At(fieldL)),
			"the ring of integers is a full integer lattice",
			"one finite basis serves for the integer ring and for L over the rationals")
		E, basis := a.UnpackAs[Set[A]](freeRank[1], "E")
		nondegenerate := a.Have(
			"the trace pairing of the characteristic-zero extension is nondegenerate",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ L.carrier", "x ≠ L.zero"},
				Conclusion: "∃y:A. y ∈ L.carrier ∧ field_trace(L, rational_image(L), x * y) ≠ L.zero",
			},
			By(
				characteristicZero,
				rationalSubfield,
				finiteExtension,
				field_trace.CharZeroTraceNondegenerate.Read(L).At(rationals)))
		integralInvertibility := a.Have(
			"every nonzero ideal of the ring of integers is invertible",
			"∀I:set(A). ring_ideal(«R», I) ∧ I ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), «O», I)",
			Derive(func(a *Argument) {
				I := a.FixAs[Set[A]]("I")
				nonzeroIdeal := a.Assume()
				a.Show(
					"number-ring ideal factorization gives invertibility",
					By(numberField, nonzeroIdeal, number_ideals.NumberRingFactorization.Read(L).At(I)))
			}))
		codifferentData := GroupPremises(
			rationalSubfield,
			finiteExtension,
			integerScalars,
			integerSubring,
			basis,
			nondegenerate,
			fractionField)
		bounded := a.Have(
			"the codifferent is bounded and contains the ring of integers",
			"bounded_fractional(field_ring(L), «O», «Codifferent») ∧ «O» ⊆ «Codifferent»",
			By(
				codifferentData,
				trace_dual.CodifferentBoundedFractionalIdeal.Read(L).At(rationals, integers, integerRing, E)))
		inverse := a.Have(
			"the codifferent is invertible with a nonzero integral inverse",
			"invertible_fractional(field_ring(L), «O», «Codifferent») ∧ "+
				"ring_ideal(«R», «InverseCodifferent») ∧ "+
				"«InverseCodifferent» ≠ {L.zero}",
			By(
				codifferentData,
				integralInvertibility,
				trace_dual.CodifferentInvertible.Read(L).At(rationals, integers, integerRing, E)))
		a.Show(
			"the different is the integral inverse of the codifferent",
			Simp(Fwd(DifferentDef)),
			By(bounded, inverse))
	}),
})}
