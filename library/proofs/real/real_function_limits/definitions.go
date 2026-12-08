// definitions.go — the chapter's definitional layer: what it means for
// a function to tend to a number at a point, at a point within a set,
// and at +∞ and −∞. Each definition is the ε-δ (or ε-M) one and nothing
// more; README.md says why the relation is minted and no value operator
// beside it.
//
// Two engine facts shape every ε-δ body in the chapter. Unfolding the
// goal's `real_limit_at` (or `real_converges_to`) also unfolds every
// resident hypothesis that mentions it; a handle taken before the step
// follows its hypothesis, except a handle into a conjunction the step's
// tidy pass splits, which fails at its next use (the manual's `Unfold`,
// "The goal and every hypothesis"). So the chapter's proofs state what
// they need from a hypothesis — its ε-δ statement,
// `a.Unfolded(h, RealLimitAtDef)`, a fact cited from it — before the goal
// is unfolded, and the page follows the argument. And a witness
// Obtained from an ∃w. A ∧ B — a radius with its positivity, an ε with
// the balls that fail it — arrives as one conjunction, so its ∀ half
// is restated on its own before it is applied at a point.

package real_function_limits

import (
	"github.com/euc-ai/xugo/library/registry"
)

// RealLimitAtDef — `f ⟶ l (at c)`: every positive distance around l is met
// by the values on some punctured ball around c.
var RealLimitAtDef = realLimitAtDefThm{family.Define(registry.DefEntry{
	Name:     "RealLimitAtDef",
	Key:      "prop_1d13849f6468653e",
	Const:    "real_limit_at",
	Type:     "(real → real) → real → real → bool",
	Notation: "f ⟶ l (at c)",
	Equations: []string{
		"∀f:(real → real). ∀c l:real. " +
			"    real_limit_at(f, c, l) ⇔ " +
			"    ∀ε:real. &0 < ε ⇒ ∃δ:real. &0 < δ ∧ ∀x:real. &0 < |x - c| ∧ |x - c| < δ ⇒ |f(x) - l| < ε",
	},
	// The mints of the four constants the definiens spells: `<`,
	// real_abs, `-` and the embedding `&`.
})}

// RealLimitWithinDef — `f ⟶ l (at c within s)`: every positive distance
// around l is met by the values at the points of s on some punctured
// ball around c.
var RealLimitWithinDef = realLimitWithinDefThm{family.Define(registry.DefEntry{
	Name:     "RealLimitWithinDef",
	Key:      "prop_595cad1fdba26581",
	Const:    "real_limit_within",
	Type:     "(real → real) → real → set(real) → real → bool",
	Notation: "f ⟶ l (at c within s)",
	Equations: []string{
		"∀f:(real → real). ∀c:real. ∀s:set(real). ∀l:real. " +
			"    real_limit_within(f, c, s, l) ⇔ " +
			"    ∀ε:real. " +
			"        &0 < ε ⇒ ∃δ:real. &0 < δ ∧ ∀x:real. x ∈ s ∧ &0 < |x - c| ∧ |x - c| < δ ⇒ |f(x) - l| < ε",
	},
	Reading: "Only the points of s are tested, so where some punctured ball around c holds " +
		"no point of s — c is not a limit point of s — that ball answers every ε and every l is a " +
		"limit within s. A limit within s is therefore one number only where c is a limit point " +
		"of s, the hypothesis a statement that needs one limit asks. A one-sided limit is the " +
		"limit within a half-line, {x | c < x} or {x | x < c}, of which c is always a limit point.",
})}

// RealLimitAtPosInfinityDef — `f ⟶ l (at +∞)`: every positive distance
// around l is met by the values past some bound.
var RealLimitAtPosInfinityDef = realLimitAtPosInfinityDefThm{family.Define(registry.DefEntry{
	Name:     "RealLimitAtPosInfinityDef",
	Key:      "prop_fed5508368c0efe4",
	Const:    "real_limit_at_pos_infinity",
	Type:     "(real → real) → real → bool",
	Notation: "f ⟶ l (at +∞)",
	Equations: []string{
		"∀f:(real → real). ∀l:real. " +
			"    real_limit_at_pos_infinity(f, l) ⇔ ∀ε:real. &0 < ε ⇒ ∃M:real. ∀x:real. M < x ⇒ |f(x) - l| < ε",
	},
})}

// RealLimitAtNegInfinityDef — `f ⟶ l (at -∞)`: every positive distance
// around l is met by the values below some bound.
var RealLimitAtNegInfinityDef = realLimitAtNegInfinityDefThm{family.Define(registry.DefEntry{
	Name:     "RealLimitAtNegInfinityDef",
	Key:      "prop_930a856f4524e2ec",
	Const:    "real_limit_at_neg_infinity",
	Type:     "(real → real) → real → bool",
	Notation: "f ⟶ l (at -∞)",
	Equations: []string{
		"∀f:(real → real). ∀l:real. " +
			"    real_limit_at_neg_infinity(f, l) ⇔ ∀ε:real. &0 < ε ⇒ ∃M:real. ∀x:real. x < M ⇒ |f(x) - l| < ε",
	},
})}
