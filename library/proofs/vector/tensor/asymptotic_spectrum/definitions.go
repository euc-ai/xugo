// definitions.go — the asymptotic spectrum: the functions on tensors
// that respect restriction, the tensor product and the direct sum; the
// conditions on a spectral point read one by one, and its value at a
// tensor whose coefficients all vanish.

package asymptotic_spectrum

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	// The equation below spells real_order_ring's constants: the import
	// initializes its mints before the equation is read.
	_ "github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// AsymptoticSpectrumDef — φ is a spectral point on the finite set of
// sites J, in Strassen's sense: a nonnegative value on the tensors on J,
// one at the unit, monotone under restriction, multiplicative on tensor
// products and additive on direct sums. The class
// `asymptotic_spectrum(R, J)` is the asymptotic spectrum of tensors on J
// over R. A spectral point is meaningful on a nonempty set of sites.
var AsymptoticSpectrumDef = asymptoticSpectrumDefThm{family.Define(registry.DefEntry{
	Name:  "AsymptoticSpectrumDef",
	Key:   "prop_219faa3938280c5e",
	Const: "asymptotic_spectrum",
	Type:  "ring_ops(A) → set(B) → (site_tensor(A, B) → real) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀J:set(B). ∀φ:(site_tensor(A, B) → real). " +
			"    asymptotic_spectrum(R, J, φ) ⇔ " +
			"    (∀T:site_tensor(A, B). site_tensor_on(R, J, T) ⇒ &0 ≤ φ(T)) ∧ " +
			"    φ(site_unit(R)) = &1 ∧ " +
			"    (∀T U:site_tensor(A, B). site_restriction(R, J, T, U) ⇒ φ(T) ≤ φ(U)) ∧ " +
			"    (∀T U:site_tensor(A, B). " +
			"        site_tensor_on(R, J, T) ∧ site_tensor_on(R, J, U) ⇒ " +
			"        φ(site_product(R, T, U)) = φ(T) * φ(U)) ∧ " +
			"    (∀T U:site_tensor(A, B). " +
			"        site_tensor_on(R, J, T) ∧ site_tensor_on(R, J, U) ⇒ " +
			"        φ(site_direct_sum(R, J, T, U)) = φ(T) + φ(U))",
	},
})}

// SpectralNonneg — a spectral point is nonnegative on the tensors on J.
var SpectralNonneg = spectralNonnegThm{family.Add(registry.ProofEntry{
	Name: "SpectralNonneg",
	Key:  "prop_1a13c69901fd309e",
	Build: AsymptoticSpectrumDef.Entry().Conjunct(Statement{
		Binders:    "∀T:site_tensor(A, B).",
		Hypotheses: []string{"site_tensor_on(R, J, T)"},
		Conclusion: "&0 ≤ φ(T)",
	}),
})}

// SpectralUnit — a spectral point is one at the unit tensor.
var SpectralUnit = spectralUnitThm{family.Add(registry.ProofEntry{
	Name:  "SpectralUnit",
	Key:   "prop_9e67ecae0839a52b",
	Build: AsymptoticSpectrumDef.Entry().Conjunct("φ(site_unit(R)) = &1"),
})}

// SpectralMonotone — a spectral point can only decrease under restriction.
var SpectralMonotone = spectralMonotoneThm{family.Add(registry.ProofEntry{
	Name: "SpectralMonotone",
	Key:  "prop_59ed640abe0a5bf9",
	Build: AsymptoticSpectrumDef.Entry().Conjunct(Statement{
		Binders:    "∀T U:site_tensor(A, B).",
		Hypotheses: []string{"site_restriction(R, J, T, U)"},
		Conclusion: "φ(T) ≤ φ(U)",
	}),
})}

// SpectralProduct — a spectral point multiplies over tensor products.
var SpectralProduct = spectralProductThm{family.Add(registry.ProofEntry{
	Name: "SpectralProduct",
	Key:  "prop_dda9f319d85d2658",
	Build: AsymptoticSpectrumDef.Entry().Conjunct(Statement{
		Binders: "∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
		},
		Conclusion: "φ(site_product(R, T, U)) = φ(T) * φ(U)",
	}),
})}

// SpectralDirectSum — a spectral point adds over direct sums.
var SpectralDirectSum = spectralDirectSumThm{family.Add(registry.ProofEntry{
	Name: "SpectralDirectSum",
	Key:  "prop_7ac6804139ac4373",
	Build: AsymptoticSpectrumDef.Entry().Conjunct(Statement{
		Binders: "∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
		},
		Conclusion: "φ(site_direct_sum(R, J, T, U)) = φ(T) + φ(U)",
	}),
})}

// SpectralZero — over a commutative ring, a spectral point is zero at a
// tensor on J whose coefficients all vanish. Such a tensor T and its direct
// sum with itself, a tensor on J whose coefficients are T's or zero, are
// restrictions of each other (site_tensor.ZeroRestriction), so the point,
// monotone under restriction, takes one value at both; it adds over the
// direct sum, so that value is twice itself, and zero.
var SpectralZero = spectralZeroThm{family.Add(registry.ProofEntry{
	Name: "SpectralZero",
	Key:  "prop_111c0328d53c295d",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀φ:(site_tensor(A, B) → real). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"asymptotic_spectrum(R, J, φ)",
			"site_tensor_on(R, J, T)",
			"∀y:(B → num → num). T.coeff(y) = R.zero",
		},
		Conclusion: "φ(T) = &0",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		φ *Arrow[SiteTensor[A, B], Real],
		T *Expr[SiteTensor[A, B]],
		spectrum, onT, vanish Fact,
	) {
		doubled := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, T)")
		doubledOn := a.Have(
			"T ⊕ T is a tensor on J",
			"site_tensor_on(R, J, site_direct_sum(R, J, T, T))",
			By(onT, Read(site_tensor.DirectSumOn, R).At(J, T, T)))
		doubledVanishes := a.Have(
			"its coefficients are T's or zero, so they all vanish",
			"∀y:(B → num → num). site_direct_sum(R, J, T, T).coeff(y) = R.zero",
			Simp(Fwd(site_tensor.SiteDirectSumDef), Fwd(site_tensor.SiteCoeffDef), Fwd(vanish)),
			Basic())
		both := a.Conjuncts(
			GroupPremises(
				onT,
				doubledOn,
				vanish,
				doubledVanishes,
				Read(site_tensor.ZeroRestriction, R).At(J, T, doubled)),
			"T is a restriction of T ⊕ T",
			"and T ⊕ T of T")
		monotone := SpectralMonotone.Read(spectrum)
		a.Show(
			"φ(T) = φ(T ⊕ T) = φ(T) + φ(T)",
			ByArith(
				monotone.At(T, doubled),
				monotone.At(doubled, T),
				both[0],
				both[1],
				onT,
				SpectralDirectSum.Read(spectrum).At(T, T)))
	}),
})}
