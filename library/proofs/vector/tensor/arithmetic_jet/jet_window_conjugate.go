// jet_window_conjugate.go — a window read off a jet at the
// Frobenius-conjugate label: it is supplied on residues when the jet of the
// window dilated by the prime is supplied on the integers they come from.

package arithmetic_jet

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// JetWindowFromConjugateJet — in a jet frame, let the Frobenius of the
// reference place carry the label g to σ, and let a window f at the floor a
// on the sector I be admissible, as is its reading at frequencies p times
// higher, for jets of order j + 1 with the energy bound j. Let x be an
// arithmetic value tapped at the floor, and y a value of the rings of the
// system, tapped at the floor, that at almost every index agrees modulo p^L
// with the residue of the σ-image of each integer whose code x holds. If the
// jet of order j at the label g of the dilated window is supplied on x, then
// the window itself is supplied on y: one Frobenius step puts the jet of
// order one at σ below the dilated jet (ArithmeticJetFrobenius), and its
// first layer is the window on y (ArithmeticJetFirstLayer).
var JetWindowFromConjugateJet = jetWindowFromConjugateJetThm{family.Add(registry.ProofEntry{
	Name: "JetWindowFromConjugateJet",
	Key:  "prop_13649faea6073a2c",
	Reading: "The step from a jet to a window in one Frobenius transfer. The window and its " +
		"dilation are asked at the order j + 1 because ArithmeticJetProbe makes a jet a probe of " +
		"the limit from the admissibility of its window one order higher: the dilated jet has " +
		"the order j, the jet at σ the order one. The energy bound j is the one " +
		"ArithmeticJetFrobenius asks for one Frobenius step, r = 1, from the order j to the " +
		"order k = 1: j + 1 − k times κ · log p. The set in the filter says that y is, modulo " +
		"p^L, the residue of the σ-image of each integer x codes, as ArithmeticJetFirstLayer asks.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m j:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g σ:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x y:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"σ ∈ nf_group(𝒥.field).carrier",
			"place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field) * g = σ",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j + 1, j, I, a, f)",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j + 1, j, I, a, «dilation»)",
			"window_context(jet_system(𝒥), C)",
			"«value»(x)",
			"window_supplied(jet_system(𝒥), C, «tap»(a), x)",
			"window_value(jet_system(𝒥), C, I, y)",
			"window_supplied(jet_system(𝒥), C, window_tap(jet_system(𝒥), I, depth_site(a)), y)",
			"{z:prod(num, D) | " +
				"    ∀e:(num → num). ∀t:complex. " +
				"        e ∈ cone_assignments(C(z)) ∧ t ∈ nf_integers(𝒥.field).carrier ∧ ρ(z, t) = x(z, e) ⇒ " +
				"        window_quotient_map(jet_system(𝒥), 𝒥.prime, L, z, y(z, e)) = " +
				"        window_quotient_map(jet_system(𝒥), " +
				"            𝒥.prime, " +
				"            L, " +
				"            z, " +
				"            window_residue(jet_system(𝒥), " +
				"                z, " +
				"                window_constant(jet_system(𝒥), z, permutation_map(σ, t))))} ∈ " +
				"jet_system(𝒥).filter",
			"window_supplied(jet_system(𝒥), C, «dilated jet», x)",
		},
		Conclusion: "window_supplied(jet_system(𝒥), C, window_probe(𝒥.system, I, a, f), y)",
		Abbrev: Abbrev{
			{Name: "dilation", Text: "λξ:(num → real). f(λi:num. &𝒥.prime * ξ(i))"},
			{Name: "value", Text: "λv:(prod(num, D) → (num → num) → num). " +
				"    probe_limit_argument(jet_system(𝒥).filter, " +
				"        C, " +
				"        λz:prod(num, D). additive_group(Q(z)), " +
				"        λz:prod(num, D). I, " +
				"        v)"},
			{Name: "on", Text: "λF:(prod(num, D) → " +
				"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"    probe_limit_on(jet_system(𝒥).filter, " +
				"        window_field(jet_system(𝒥)), " +
				"        window_valuation(jet_system(𝒥)), " +
				"        λz:prod(num, D). additive_group(Q(z)), " +
				"        λz:prod(num, D). I, " +
				"        F)"},
			{Name: "tap", Text: "λs:real. λz:prod(num, D). " +
				"    probe_tap(window_field(jet_system(𝒥), z), additive_group(Q(z)), I, depth_site(s))"},
			{Name: "window jet", Text: "arithmetic_jet(𝒥, L, m, Q, ρ, σ, 0, 1, I, a, f)"},
			{Name: "dilated jet", Text: "arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, «dilation»)"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		L, m, j *Expr[Nat],
		Q *Arrow[Prod[Nat, D], RingOps[Nat]],
		ρ *Arrow2[Prod[Nat, D], Complex, Nat],
		g, σ *Expr[Permutation[Complex]],
		I *Expr[Prod[Real, Real]],
		a *Expr[Real],
		f *Arrow[Fun[Nat, Real], Real],
		C *Arrow[Prod[Nat, D], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		x, y *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		frame, quotient, gIn, σIn, label, admissible, dilatedAdmissible, context,
		valueX, tapX, valueY, tapY, reduces, suppliedDilated Fact,
	) {
		one := arg.TermAs[Nat]("1")
		dilation := arg.TermAs[Fun[Fun[Nat, Real], Real]]("«dilation»")
		atLeastOne := arg.Have(
			"the energy bound is at least one",
			"1 ≤ j",
			ByArith(admissible, ArithmeticJetWindowDef))
		energy := arg.Have(
			"the energy is at most j + 1 − k units of κ · log p at k = 1",
			Statement{
				Binders:    "∀ξ:(num → real).",
				Hypotheses: []string{"ξ ∈ momentum_cone(I)", "&0 < ξ(1)"},
				Conclusion: "ξ(1) * (f(ξ) - a) ≤ &(j + 1 - 1) * (𝒥.scale * log(&𝒥.prime))",
			},
			ByArith(admissible, ArithmeticJetWindowDef))
		orders := arg.Conjuncts(
			arg.Have(
				"a window admissible at the order j + 1 is admissible "+
					"at the orders j, two and one, none above j + 1",
				"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j, j, I, a, f) ∧ "+
					"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, 1 + 1, j, I, a, f) ∧ "+
					"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, 1, j, I, a, f)",
				ByArith(admissible, ArithmeticJetWindowDef)),
			"the window is admissible at the order j",
			"the window is admissible at the order two",
			"the window is admissible at the order one")
		atOrder, atTwo, atOne := orders[0], orders[1], orders[2]
		below := arg.Have(
			"one Frobenius step puts the window jet at σ below the dilated jet at g",
			"window_below(jet_system(𝒥), «window jet», «dilated jet»)",
			By(
				frame,
				quotient,
				gIn,
				atLeastOne,
				atOrder,
				energy,
				ArithmeticJetFrobenius.At(H, 𝒥, L, m, j, one, j, one, Q, ρ, g, I, a, f),
				label,
				symmetric_group.PermutationPowerOne,
				real_pow.PowOne))
		onDilated := arg.Have(
			"the dilated jet at g is a probe of the limit on the quotient groups",
			"«on»(«dilated jet»)",
			By(
				frame,
				quotient,
				gIn,
				dilatedAdmissible,
				ArithmeticJetProbe.At(H, 𝒥, L, m, j, j, Q, ρ, g, I, a, dilation, dilation)))
		onWindow := arg.Have(
			"and so is the window jet at σ",
			"«on»(«window jet»)",
			By(frame, quotient, σIn, atTwo, ArithmeticJetProbe.At(H, 𝒥, L, m, j, one, Q, ρ, σ, I, a, f, f)))
		windowJet := arg.Have(
			"a probe below a supplied probe is supplied: the window jet at σ is supplied on x",
			"window_supplied(jet_system(𝒥), C, «window jet», x)",
			By(
				frame,
				JetFrameLimitSystem.At(H, 𝒥),
				onDilated,
				onWindow,
				At(
					probe_limit.ProbeLimitOrderSupply,
					arg.Term("jet_system(𝒥).filter"),
					arg.Term("window_field(jet_system(𝒥))"),
					arg.Term("window_valuation(jet_system(𝒥))"),
					arg.Term("window_price(jet_system(𝒥))"),
					arg.Term("λz:prod(num, D). additive_group(Q(z))"),
					arg.Term("λz:prod(num, D). I"),
					arg.Term("«dilated jet»"),
					arg.Term("«window jet»")),
				below,
				context,
				valueX,
				suppliedDilated,
				tensor_window.WindowBelowDef,
				tensor_window.WindowSuppliedDef,
				tensor_window.WindowContextDef))
		arg.Show(
			"the first layer of the window jet at σ is the window read on y",
			By(
				frame,
				quotient,
				σIn,
				atOne,
				context,
				valueX,
				tapX,
				valueY,
				tapY,
				reduces,
				windowJet,
				ArithmeticJetFirstLayer.At(H, 𝒥, L, m, j, Q, ρ, σ, I, a, f, C, x, y)))
	}),
})}
