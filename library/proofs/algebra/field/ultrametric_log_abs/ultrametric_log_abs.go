// ultrametric_log_abs.go — the logarithm of a non-archimedean absolute
// value on a field, as a structure on the field record and the function,
// its three axioms, and its values at one and at an inverse.

package ultrametric_log_abs

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// The structure and its axioms
// ---------------------------------------------------------------------------

// UltrametricLogAbs — ν is the logarithm of a non-archimedean absolute
// value on the field K: on the nonzero elements it turns products into
// sums, and the value at a nonzero sum is at most the larger of the
// summands' values.
var UltrametricLogAbs = ultrametricLogAbsThm{family.DefineStructure(registry.DefEntry{
	Name:    "UltrametricLogAbs",
	Key:     "prop_9d4023035c59fe94",
	Const:   "ultrametric_log_abs",
	Subject: "ν",
	Type:    "field_ops(A) → (A → real) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). " +
			"    ultrametric_log_abs(K, ν) ⇔ " +
			"    field_on(K) ∧ " +
			"    (∀a b:A. " +
			"        a ∈ K.carrier ∧ b ∈ K.carrier ∧ a ≠ K.zero ∧ b ≠ K.zero ⇒ ν(a * b) = ν(a) + ν(b)) ∧ " +
			"    (∀a b:A. " +
			"        a ∈ K.carrier ∧ b ∈ K.carrier ∧ a ≠ K.zero ∧ b ≠ K.zero ∧ a + b ≠ K.zero ⇒ " +
			"        ν(a + b) ≤ max(ν(a), ν(b)))",
	},
	Reading: "ν is the negative of a valuation: an absolute value |·| on K with |a + b| ≤ max(|a|, " +
		"|b|) has ν = log |·| off zero, and an element is integral where ν is at most zero. Zero is " +
		"outside every clause: ν(K.zero) is not read. The trivial valuation is ν identically zero.",
})}

// LogAbsField — the structure is carried by a field.
var LogAbsField = logAbsFieldThm{family.Add(registry.ProofEntry{
	Name:  "LogAbsField",
	Key:   "prop_f2f3faeba641107b",
	Build: UltrametricLogAbs.Axiom("field_on(K)"),
})}

// LogAbsProduct — on nonzero elements, the value of a product is the sum
// of the values.
var LogAbsProduct = logAbsProductThm{family.Add(registry.ProofEntry{
	Name: "LogAbsProduct",
	Key:  "prop_b38844dd9b7eb531",
	Build: UltrametricLogAbs.Axiom(Statement{
		Binders: "∀a b:A.",
		Hypotheses: []string{
			"a ∈ K.carrier",
			"b ∈ K.carrier",
			"a ≠ K.zero",
			"b ≠ K.zero",
		},
		Conclusion: "ν(a * b) = ν(a) + ν(b)",
	}),
})}

// LogAbsUltrametric — the value at a nonzero sum of nonzero elements is at
// most the larger of their values.
var LogAbsUltrametric = logAbsUltrametricThm{family.Add(registry.ProofEntry{
	Name: "LogAbsUltrametric",
	Key:  "prop_21aa160064744aed",
	Build: UltrametricLogAbs.Axiom(Statement{
		Binders: "∀a b:A.",
		Hypotheses: []string{
			"a ∈ K.carrier",
			"b ∈ K.carrier",
			"a ≠ K.zero",
			"b ≠ K.zero",
			"a + b ≠ K.zero",
		},
		Conclusion: "ν(a + b) ≤ max(ν(a), ν(b))",
	}),
})}

// ---------------------------------------------------------------------------
// One and inverses
// ---------------------------------------------------------------------------

// LogAbsOne — ν vanishes at one: one is a nonzero element of the field and
// its own square, so ν(1) = ν(1 · 1) = ν(1) + ν(1).
var LogAbsOne = logAbsOneThm{family.Add(registry.ProofEntry{
	Name: "LogAbsOne",
	Key:  "prop_68b7a1a2a14f6876",
	Build: UltrametricLogAbs.Law("ν(K.one) = &0",
		func(a *Argument, logAbs UltrametricLogAbsFact[on.K]) {
			isField := LogAbsField.Read(logAbs)
			one := a.MemberOf[on.K](a.TermAs[A]("K.one"), comm_ring.OneIn.Read(field.RingOn.Read(isField)))
			a.Show(
				"one is a nonzero element and its own square, so ν(1) = ν(1) + ν(1)",
				ByArith(isField, field.OneNotZeroOn.Read(isField), LogAbsProduct.Read(logAbs).At(one, one)))
		}),
})}

// LogAbsInverse — ν at the inverse of a nonzero element is minus its value
// there: the inverse is a nonzero element too, ν adds on its product with
// the element, and the product is one, where ν vanishes.
var LogAbsInverse = logAbsInverseThm{family.Add(registry.ProofEntry{
	Name: "LogAbsInverse",
	Key:  "prop_a8c4264e2c9404fd",
	Build: UltrametricLogAbs.Law(Statement{
		Binders: "∀a:A.",
		Hypotheses: []string{
			"a ∈ K.carrier",
			"a ≠ K.zero",
		},
		Conclusion: "ν(K.inv(a)) = -ν(a)",
	},
		func(a *Argument, logAbs UltrametricLogAbsFact[on.K], x *Member[A, on.K], nonzero Fact) {
			isField := LogAbsField.Read(logAbs)
			inverse := field.InvIn.Read(isField).At(x)
			a.Show(
				"ν(1 / a) + ν(a) = ν(1) = 0",
				ByArith(
					isField,
					nonzero,
					LogAbsOne.Read(logAbs),
					LogAbsProduct.Read(logAbs).At(inverse, x),
					field.InvEqZeroOn.Read(isField).At(x),
					field.MulLeftInverseOn.Read(isField).At(x)))
		}),
})}
