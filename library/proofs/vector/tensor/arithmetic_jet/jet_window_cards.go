// jet_window_cards.go — two statements about jet windows read in the limit:
// a rectangle over a band is an admissible jet window, and integers with one
// code have conjugates with one residue class.

package arithmetic_jet

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// RectangleJetWindow — for p ≥ 2, a scale κ > 0 and a sector I of positive
// length, the rectangle of height ζ ≥ 0 over the floor a on the band (l, h) of
// I, 0 < l < h, is a window admissible for jets of order j with n ≥ 1 layers
// at the length L and the root index m whenever the energy h · ζ is at most
// n · κ · log p, j + n ≤ L + 1, 0 < L < m and n ≤ p^(m − L); so is the
// rectangle read at frequencies p times higher. A rectangle is a
// momentum window: it is measurable, bounded by a + ζ, equal to its floor
// below the frequency l and above h, and it depends on the frequency alone;
// its energy at the frequency ξ(1) is ξ(1) · ζ when l ≤ ξ(1) ≤ h and zero
// otherwise, at most h · ζ, and the dilation by p divides the frequencies
// in the band by p.
var RectangleJetWindow = rectangleJetWindowThm{family.Add(registry.ProofEntry{
	Name: "RectangleJetWindow",
	Key:  "prop_20ed8f438d9b3c05",
	Reading: "The admissibility ArithmeticJetProbe and JetWindowFromConjugateJet ask of the window " +
		"of an auxiliary band of a difference test, whose top is a constant ζ over its floor a on its " +
		"band: the window and its dilation by the prime are admissible at once, the dilation having " +
		"its band, and so its energy, divided by p. The hypothesis h · ζ ≤ n · κ · log p bounds the " +
		"energy ξ(1) · ζ of the window at the top of the band by that of n layers, and n ≤ p^(m − L) " +
		"turns it into the bound of the frame; the order j enters through j + n ≤ L + 1 alone. At ζ = " +
		"0 the window is its floor, and the floor a and the bounds of the sector I may be negative.",
	Deps: []registry.EntryLike{
		tensor_window.MomentumWindowRectangle,
		tensor_window.MomentumConeBandBorel,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀κ:real. ∀L m j n:num. ∀I:prod(real, real). ∀a ζ l h:real.",
		Hypotheses: []string{
			"2 ≤ p",
			"&0 < κ",
			"fst(I) < snd(I)",
			"&0 ≤ ζ",
			"&0 < l",
			"l < h",
			"h * ζ ≤ &n * (κ * log(&p))",
			"0 < n",
			"j + n ≤ L + 1",
			"0 < L",
			"L < m",
			"n ≤ p ^ (m - L)",
		},
		Conclusion: "arithmetic_jet_window(p, κ, L, m, j, n, I, a, «window») ∧ " +
			"arithmetic_jet_window(p, κ, L, m, j, n, I, a, λξ:(num → real). «window»(λi:num. &p * ξ(i)))",
		Abbrev: Abbrev{
			{Name: "window", Text: "window_rectangle(a, " +
				"    a + ζ, " +
				"    {ξ:num → real | ξ ∈ momentum_cone(I) ∧ l ≤ ξ(1) ∧ ξ(1) ≤ h})"},
		},
	},
		"Unfold ArithmeticJetWindowDef and WittFrameBoundDef. The rectangle is a momentum window "+
			"by MomentumWindowRectangle: a ≤ a + ζ, and its set, the band of the cone between the "+
			"frequencies l and h, is a Borel set (MomentumConeBandBorel) inside the cone whose "+
			"frequencies lie between l > 0 and h. The dilation is the rectangle of the same floor and "+
			"top on the band between l / p and h / p (WindowRectangleDef): a momentum lies in the cone "+
			"exactly when its multiple by p does (MomentumConeDef), and the frequency of the multiple "+
			"is p times the frequency. So MomentumWindowRectangle gives it as well. Two momenta of the "+
			"cone with one frequency lie together in or out of a band, so each window reads the "+
			"frequency alone. The energy of the rectangle at a momentum of frequency ξ(1) > 0 is ξ(1) "+
			"· ζ on the band, at most h · ζ, and zero off it; for the dilation the band ends at h / p, "+
			"so the energy is at most h · ζ / p ≤ h · ζ. Both are at most n · κ · log p, which is not "+
			"negative, 0 < log p from 2 ≤ p and 0 < κ, and n ≤ p^(m − L) gives the frame's bound."),
})}

// ResidueClassQuotient — in a jet frame with the integers of its field modulo
// p^L coded by ρ, and σ an automorphism of the field: on a large set of
// indices, two integers with one code have conjugates under σ whose residues
// in the ring of the index agree modulo p^L, that is, have one image under the
// quotient map of the system at the length L. Two integers with one code
// differ by p^L times an integer, σ carries that to p^L times the conjugate of
// the integer, on a large set chosen before the integers the constants of the
// integers reduce into the ring of the index, the residue is a homomorphism of
// rings on the scalars that reduce, and the quotient map gives one image to
// two residues whose difference is p^L times a residue.
var ResidueClassQuotient = residueClassQuotientThm{family.Add(registry.ProofEntry{
	Name: "ResidueClassQuotient",
	Key:  "prop_2784c6c1f2cc53a4",
	Reading: "This is the compatibility JetWindowFromConjugateJet and ArithmeticJetFirstLayer ask " +
		"of the residue argument of a window read at the label σ: the quotient map of the residue of " +
		"σ(t) is a function of the code ρ(z, t) alone, so the window on the residues reads the " +
		"arithmetic value. It holds on a large set of indices, one set for all integers t and t': " +
		"where the coding is a homomorphism of rings with the multiples of p^L for kernel, the number " +
		"field of the index holds the field of the frame, and the residue is a homomorphism of rings " +
		"on the constants of its integers. Of the frame it reads that the field is a number field " +
		"inside ℂ and that the system is a rescaled limit system at the prime; the reference place, " +
		"the scale and the conjugations of the frame are not read, nor that the prime is unramified. " +
		"At L = 0 the two sides are the one image of the trivial quotient.",
	Deps: []registry.EntryLike{
		galois_primes.AutomorphismRestrictsToIntegers,
		tensor_window.RescaledSystemOn,
		tensor_window.WindowResidueRing,
		tensor_window.LocalSystemPlace,
		valuation_tilt.AlgebraicValuationIntegers,
		valuation_tilt.AlgebraicValuationLaws,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀σ:permutation(complex).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"σ ∈ nf_group(𝒥.field).carrier",
		},
		Conclusion: "{z:prod(num, D) | " +
			"    ∀t t':complex. " +
			"        t ∈ nf_integers(𝒥.field).carrier ∧ " +
			"        t' ∈ nf_integers(𝒥.field).carrier ∧ " +
			"        ρ(z, t) = ρ(z, t') ⇒ " +
			"        window_quotient_map(jet_system(𝒥), " +
			"            𝒥.prime, " +
			"            L, " +
			"            z, " +
			"            window_residue(jet_system(𝒥), " +
			"                z, " +
			"                window_constant(jet_system(𝒥), z, permutation_map(σ, t)))) = " +
			"        window_quotient_map(jet_system(𝒥), " +
			"            𝒥.prime, " +
			"            L, " +
			"            z, " +
			"            window_residue(jet_system(𝒥), " +
			"                z, " +
			"                window_constant(jet_system(𝒥), z, permutation_map(σ, t'))))} ∈ " +
			"jet_system(𝒥).filter",
	},
		"On the large set where ρ(z) is a homomorphism of rings from the integers of the field onto "+
			"Q(z) vanishing exactly on the multiples of p^L (ArithmeticQuotientDef), two integers t and t' "+
			"with one code differ by p^L · s with s an integer. The field is a number field inside ℂ "+
			"(nf_host(𝒥.field), a clause of JetFrameOnDef) and σ an automorphism of it over the rationals "+
			"(NfGroupDef), so σ restricts to an automorphism of the ring of its integers "+
			"(AutomorphismRestrictsToIntegers): σ(t), σ(t') and σ(s) are integers and σ(t) − σ(t') = p^L · "+
			"σ(s). The system is a window system (RescaledSystemOn through JetSystemDef), so at almost "+
			"every index the ring of the index is a ring of residues (WindowSystemOnDef, WindowRingOnDef), "+
			"and on a large set the residue is a homomorphism of rings on the scalars congruent to lifts "+
			"(WindowResidueRing). That the constants of the integers are among those scalars takes a "+
			"fourth large set, chosen before the integers: the indices whose number field holds the field "+
			"of the frame — the exhaustion clause of the local limit systems (LocalLimitSystemDef), lifted "+
			"to the pairs of the rescaled system (RescaledLimitSystemDef, RescaledSystemDef) — and at "+
			"which the valuation of the constant of a nonzero x of that field is minus the positive scale "+
			"of the local system times the value of x at the place of the system (LocalSystemPlace, lifted "+
			"the same way). An integer of the field lies in the valuation ring of the place "+
			"(AlgebraicValuationIntegers), so its value there is not negative (AlgebraicValuationLaws) and "+
			"its constant is zero or of valuation at most zero, hence congruent to the lift of a letter of "+
			"the ring of residues. The set is the same for every integer, as the claim, about all t and t' "+
			"at one index, needs. At an index of the four sets the constants of σ(t), σ(t'), σ(s) and p^L "+
			"are congruent to lifts, and the constant of a sum or of a product is the sum or the product "+
			"of the constants (WindowConstantDef), so the residue of the constant of σ(t) is that of σ(t') "+
			"plus the residue of the constant of p^L, which is the image of p^L in the ring, times the "+
			"residue of the constant of σ(s). Two elements of the ring that differ by p^L times an element "+
			"have one image under the quotient map, which chooses in the class of its argument modulo p^L "+
			"(WindowQuotientMapDef). Meet the four large sets."),
})}
