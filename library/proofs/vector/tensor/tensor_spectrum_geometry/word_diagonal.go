package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/registry"
)

// NonzeroTensorPriceBounds — over a field, on a nonempty set of sites, a point of the normalized
// spectrum prices a nonzero tensor on the sites between one and the number of its words: the unit
// tensor, priced one, is a restriction of the nonzero tensor, and a spectral point is at most the
// number of words.
var NonzeroTensorPriceBounds = nonzeroTensorPriceBoundsThm{family.Add(registry.ProofEntry{
	Name: "NonzeroTensorPriceBounds",
	Key:  "prop_c6f8b44fc53bbf2d",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀f:(site_tensor(A, B) → real).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(field_ring(F), J, T)",
			"site_nonzero(field_ring(F), T)",
			"f ∈ compact_spectrum(field_ring(F), J)",
		},
		Conclusion: "&1 ≤ f(T) ∧ f(T) ≤ &card(indexed_functions(J, λs:B. λk:num. 0, T.labels))",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		nonempty, onT, nonzero Fact,
		f *Arrow[SiteTensor[A, B], Real],
		inSpectrum Fact,
	) {
		ops := a.TermAs[RingOps[A]]("field_ring(F)")
		ring := a.Have(
			"the field operations give a commutative ring",
			"comm_ring_on(field_ring(F))",
			By(F, At(field.RingOn.Inst[A](), a.TermAs[FieldOps[A]]("F"))))
		unitBelow := a.Have(
			"the unit tensor restricts to the nonzero tensor",
			"site_restriction(field_ring(F), J, site_unit(field_ring(F)), T)",
			By(F, nonempty, onT, nonzero, UnitRestrictsFromNonzero.At(a.TermAs[FieldOps[A]]("F"), J, T)))
		spectral := a.Have(
			"a normalized spectral point is an asymptotic spectral point",
			"asymptotic_spectrum(field_ring(F), J, f)",
			BySets(inSpectrum, CompactSpectrumDef.At(ops, J)))
		a.Show(
			"the unit bounds the price below and the words bound it above",
			SplitConj(
				Case(
					"the price of the unit tensor is one, and prices are monotone",
					By(
						Normalized,
						asymptotic_spectrum.SpectralUnit.Read(spectral),
						unitBelow,
						At(
							asymptotic_spectrum.SpectralMonotone.Read(spectral),
							a.TermAs[SiteTensor[A, B]]("site_unit(field_ring(F))"),
							T))),
				Case(
					"a normalized price is at most the number of words",
					By(ring, nonempty, onT, spectral, asymptotic_spectrum.SpectralPriceBounds.At(ops, J, f, T)))))
	}),
})}
