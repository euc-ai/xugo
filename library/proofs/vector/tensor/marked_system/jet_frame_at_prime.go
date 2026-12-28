// jet_frame_at_prime.go — a rescaled limit system of
// positive scale that induces W on a Galois number field E unramified at the
// prime p is read from a reference place that cuts the integers of E in W,
// and the Frobenius element of that place in E is the Frobenius modulo W.

package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/price_average"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// JetFrameAtPrime — let a rescaled limit system of positive scale κ induce W
// on a Galois number field E unramified at the prime p, and let φ be an
// element of the Galois group that raises the integers of E to the p-th power
// modulo W. Then some valuation ring O of the algebraic numbers above p cuts
// the integers of E in W, has φ for its Frobenius element in E, and carries a
// frame of conjugations onto the places of the system. The place of an index
// is the place of its point, and a valuation ring O above p is below the
// system over E when, at almost every index, the place of the index and O cut
// the integers of E in one ideal. RescaledConjugateSystemExists gives a ring
// below the system and a frame on every such ring; that ring cuts the
// integers of E in W because, at almost every index, the place cuts them in
// the prime its point names, which is W; and PlaceFrobeniusAtPrime names φ.
var JetFrameAtPrime = jetFrameAtPrimeThm{family.Add(registry.ProofEntry{
	Name: "JetFrameAtPrime",
	Key:  "prop_4acfde19017c22b8",
	Reading: "The frame MarkedLeavesSupply reads jets in, at a prime W of the number field: " +
		"the Frobenius of the reference place is the Frobenius element of W, so one Frobenius " +
		"step carries a jet at a label g to the label φ · g. The hypothesis that the rescaled " +
		"system induces W is read at the points of the system and fixes the cut of O; without " +
		"it RescaledConjugateSystemExists gives a reference place above p and nothing more.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀κ:real. " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀E:field_ops(complex). " +
			"∀W:set(complex). " +
			"∀φ:permutation(complex).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"&0 < κ",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"window_system_induces(E, W, rescaled_system(V, Z))",
			"φ ∈ nf_group(E).carrier",
			"∀x:complex. " +
				"    x ∈ nf_integers(E).carrier ⇒ " +
				"    permutation_map(φ, x) - monoid_pow(complex_mul, complex_of_real(&1), x, p) ∈ W",
		},
		Conclusion: "∃O:set(complex). ∃σ:(prod(num, D) → permutation(complex)). " +
			"    algebraic_valuation_ring(p, O) ∧ " +
			"    place_ideal(O) ∩ nf_integers(E).carrier = W ∧ " +
			"    place_frobenius(p, O, E) = φ ∧ " +
			"    jet_frame_on(H, jet_frame_of(Z, V, κ, p, O, E, σ))",
		Abbrev: Abbrev{
			{Name: "place", Text: "λz:prod(num, D). window_place(p, rescaled_system(V, Z).point(z))"},
			{Name: "agreeing", Text: "λO:set(complex). " +
				"    {z:prod(num, D) | " +
				"        place_ideal(«place»(z)) ∩ nf_integers(E).carrier = " +
				"        place_ideal(O) ∩ nf_integers(E).carrier}"},
			{Name: "placed indices", Text: "{z:prod(num, D) | " +
				"    algebraic_valuation_ring(p, «place»(z)) ∧ " +
				"    (∀K:field_ops(complex). " +
				"        nf_host(K) ⇒ " +
				"        place_ideal(«place»(z)) ∩ nf_integers(K).carrier = " +
				"        fst(rescaled_system(V, Z).point(z)) ∩ K.carrier)}"},
			{Name: "induced", Text: "{z:prod(num, D) | " +
				"    rescaled_system(V, Z).point(z) ∈ price_place_event(E, W)}"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		κ *Expr[Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		E *Expr[FieldOps[Complex]],
		W *Expr[Set[Complex]],
		φ *Expr[Permutation[Complex]],
		rescaled, positive, scales, galois, unramified, induces, inGroup, congruence Fact,
	) {
		numberField := a.Have(
			"E is a number field inside ℂ",
			"nf_host(E)",
			By(galois, number_field_places.NfGaloisDef))
		conjugate := a.Conjuncts(
			GroupPremises(
				rescaled,
				positive,
				scales,
				numberField,
				arithmetic_jet.RescaledConjugateSystemExists.At(H, p, t, κ, V, Z, E)),
			"some valuation ring above p is below the system over E",
			"every such ring carries a frame of conjugations onto the places of the system")
		someBelow, frames := conjugate[0], conjugate[1]
		O, reference := a.UnpackAs[Set[Complex]](someBelow, "O")
		referenceParts := a.Conjuncts(
			reference,
			"O is a valuation ring above p",
			"O is below the system over E")
		ring, agrees := referenceParts[0], referenceParts[1]
		ultra := a.Have(
			"the filter of the system is an ultrafilter",
			"ultra_on(rescaled_system(V, Z).filter)",
			By(rescaled, tensor_window.RescaledSystemOn, tensor_window.WindowSystemOnDef))
		twoMeet := a.Have(
			"the indices whose point induces W and whose place cuts the integers of E as O does are large",
			"«induced» ∩ «agreeing»(O) ∈ rescaled_system(V, Z).filter",
			By(ultra, induces, agrees, ultrafilter.UltraOnDef, window_product_formula.WindowSystemInducesDef))
		placed := a.Have(
			"at almost every index the place is a valuation ring above "+
				"p that cuts each number field in the prime its point names",
			"«placed indices» ∈ rescaled_system(V, Z).filter",
			By(rescaled, tensor_window.RescaledSystemPlace.At(H, p, t, V, Z)))
		meet := a.Have(
			"so the indices with all three properties are large",
			"«induced» ∩ «agreeing»(O) ∩ «placed indices» ∈ rescaled_system(V, Z).filter",
			By(ultra, twoMeet, placed, ultrafilter.UltraOnDef))
		_, inMeet := a.Obtain(
			"a large set is not empty: some index i lies in all three",
			"∃i:prod(num, D). i ∈ «induced» ∩ «agreeing»(O) ∩ «placed indices»",
			By(
				ultra,
				meet,
				ultrafilter.UltraOnDef,
				set_basic.MemberNotEmpty.At(
					a.TermAs[Set[Prod[Nat, D]]]("«induced» ∩ «agreeing»(O) ∩ «placed indices»"))),
			Named("i"))
		atIndex := a.Conjuncts(
			a.Have(
				"at i the point induces W, and the place cuts the integers of "+
					"E as O does and each number field in the prime its point names",
				"i ∈ «induced» ∧ i ∈ «agreeing»(O) ∧ i ∈ «placed indices»",
				By(a.Simplified(inMeet, Fwd(set_basic.InInter)))),
			"the point of i induces W",
			"the place of i cuts the integers of E as O does",
			"the place of i is a valuation ring above p that "+
				"cuts each number field in the prime its point names")
		inducesAt, agreesAt, placedAt := atIndex[0], atIndex[1], atIndex[2]
		pointCut := a.Have(
			"the point of i meets E in W",
			"fst(rescaled_system(V, Z).point(i)) ∩ E.carrier = W",
			By(a.Simplified(inducesAt, Fwd(price_average.PricePlaceEventDef))))
		cuts := a.Have(
			"so O cuts the integers of E in W",
			"place_ideal(O) ∩ nf_integers(E).carrier = W",
			By(numberField, placedAt, pointCut, agreesAt))
		frobenius := a.Have(
			"the Frobenius element of O in E is φ",
			"place_frobenius(p, O, E) = φ",
			By(
				ring,
				galois,
				unramified,
				cuts,
				inGroup,
				congruence,
				valuation_tilt.PlaceFrobeniusAtPrime.At(p, O, W, E, φ)))
		σ, frame := a.Unpack(GroupPremises(ring, agrees, frames.At(O)), "σ")
		a.Take(O)
		a.Take(σ)
		a.Show(
			"O with its conjugations is the frame sought",
			By(ring, cuts, frobenius, frame))
	}),
})}
