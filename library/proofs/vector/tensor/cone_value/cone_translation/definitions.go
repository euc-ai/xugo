// definitions.go — the definitions the translation of a context is read with: the context of one
// label, `cone_label`; the context with its legs translated, `cone_translate`; the width of a set
// weighed by the variables of a context, `cone_width`; the reference context of n variables,
// `cone_reference`; and the summed bodies of a context, `cone_sum`.

package cone_translation

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeLabelDef — the context of one variable with the alphabet Q and the
// sector I whose body is k taps of the variable, at the sites a(j), j < k.
var ConeLabelDef = coneLabelDefThm{family.Define(registry.DefEntry{
	Name:  "ConeLabelDef",
	Key:   "prop_9281bb192bd47f72",
	Const: "cone_label",
	Type: "field_ops(A) → " +
		"set(num) → " +
		"prod(real, real) → " +
		"num → " +
		"(num → num → real) → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀Q:set(num). ∀I:prod(real, real). ∀k:num. ∀a:(num → num → real). " +
			"    cone_label(K, Q, I, k, a) = " +
			"    cone_context_of(1, " +
			"        λi:num. Q, " +
			"        λi:num. I, " +
			"        k, " +
			"        a, " +
			"        λx:(num → num). " +
			"            site_word(field_ring(K), " +
			"                λj:num. COND(j < k, {number_label(c) | c | c ∈ Q}, {λn:num. 0}), " +
			"                λj:num. COND(j < k, number_label(x(0)), λn:num. 0)))",
	},
})}

// ConeTranslateDef — a context with every leg of its body translated by
// the vector v.
var ConeTranslateDef = coneTranslateDefThm{family.Define(registry.DefEntry{
	Name:  "ConeTranslateDef",
	Key:   "prop_b6f93dc721e3eb30",
	Const: "cone_translate",
	Type:  "cone_context(A) → (num → real) → cone_context(A)",
	Equations: []string{
		"∀C:cone_context(A). ∀v:(num → real). " +
			"    cone_translate(C, v) = cone_place(C, λj:num. λk:num. C.site(j, k) + v(k))",
	},
})}

// ConeWidthDef — the width of a set S of the plane weighed by the variables of a context C: the
// sum over the variables of the logarithm of the alphabet's size times the width of S in the
// variable's sector.
var ConeWidthDef = coneWidthDefThm{family.Define(registry.DefEntry{
	Name:  "ConeWidthDef",
	Key:   "prop_7915928943b4fbe",
	Const: "cone_width",
	Type:  "cone_context(A) → set(num → real) → real",
	Equations: []string{
		"∀C:cone_context(A). ∀S:set(num → real). " +
			"    cone_width(C, S) = Σ_{i<C.arity} log(&card(C.alphabet(i))) * sector_width(C.sector(i), S)",
	},
})}

// ConeReferenceDef — the reference context of n variables with the alphabets X(i) and the sectors
// I(i): one leg for each variable, every leg at the point u, the leg j carrying the letter of the
// variable j, and for body at an assignment the word of its letters on the legs.
var ConeReferenceDef = coneReferenceDefThm{family.Define(registry.DefEntry{
	Name:  "ConeReferenceDef",
	Key:   "prop_9d0728f5b23abdbd",
	Const: "cone_reference",
	Type: "field_ops(A) → " +
		"(num → set(num)) → " +
		"(num → prod(real, real)) → " +
		"num → " +
		"(num → real) → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀X:(num → set(num)). ∀I:(num → prod(real, real)). ∀n:num. ∀u:(num → real). " +
			"    cone_reference(K, X, I, n, u) = " +
			"    cone_context_of(n, " +
			"        X, " +
			"        I, " +
			"        n, " +
			"        λj:num. u, " +
			"        λx:(num → num). " +
			"            site_word(field_ring(K), " +
			"                λj:num. COND(j < n, {number_label(c) | c | c ∈ X(j)}, {λk:num. 0}), " +
			"                λj:num. COND(j < n, number_label(x(j)), λk:num. 0)))",
	},
})}

// ConeSumDef — the summed bodies of a context C with every leg at the point z: the context with no
// variable, the legs and the alphabets and sectors of C, whose body is the sum of the bodies of C
// over its assignments.
var ConeSumDef = coneSumDefThm{family.Define(registry.DefEntry{
	Name:  "ConeSumDef",
	Key:   "prop_eb53a0b27660fef3",
	Const: "cone_sum",
	Type:  "field_ops(A) → cone_context(A) → (num → real) → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀z:(num → real). " +
			"    cone_sum(K, C, z) = " +
			"    cone_context_of(0, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        C.legs, " +
			"        λj:num. z, " +
			"        λx:(num → num). " +
			"            site_family_sum(field_ring(K), cone_assignments(C), λy:(num → num). C.body(y)))",
	},
})}
