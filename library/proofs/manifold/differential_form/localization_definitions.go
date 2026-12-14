// Base support, scalar weights, extension by zero and two-open gluing.

package differential_form

import (
	_ "github.com/euc-ai/xugo/library/proofs/topology/function_support"
	"github.com/euc-ai/xugo/library/registry"
)

var SupportDef = supportDefThm{family.Define(registry.DefEntry{
	Name:  "SupportDef",
	Key:   "prop_1ebae843859f97c9",
	Const: "manifold_form_support",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(A)",
	Reading: "The support lives on the base manifold. Its nonzero predicate " +
		"asks whether some active compatible chart and some matrix give a nonzero " +
		"value. For a form, invertible transition pullbacks make vanishing " +
		"independent of the active chart. No degree parameter is needed for this set.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    manifold_form_support(M, ω) = " +
			"    function_support(M.topology, " +
			"        ⊥, " +
			"        λx:A. ∃c:prod(set(A), A → num → real). " +
			"            compatible_chart(M, c) ∧ " +
			"            x ∈ fst(c) ∧ " +
			"            (∃P:(num → num → real). ω(c, snd(c, x), P) ≠ &0))",
	},
})}

var FunctionFormDef = functionFormDefThm{family.Define(registry.DefEntry{
	Name:  "FunctionFormDef",
	Key:   "prop_aaa686e2f6e1f419",
	Const: "manifold_function_form",
	Type: "manifold_ops(A) → " +
		"(A → real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀f:(A → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀P:(num → num → real). " +
			"    manifold_function_form(M, f, c, y, P) = " +
			"    COND(compatible_chart(M, c) ∧ y ∈ «chart image»(c), f(inverse_on(fst(c), snd(c), y)), &0)",
	},
})}

var WeightDef = weightDefThm{family.Define(registry.DefEntry{
	Name:  "WeightDef",
	Key:   "prop_a460d581feab4bf0",
	Const: "manifold_form_weight",
	Type: "manifold_ops(A) → " +
		"(A → real) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Reading: "The multiplier is a scalar function of the base point, " +
		"distinct from multiplication by one constant real scalar. The " +
		"output is normalized at both the chart and coordinate-image levels.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀f:(A → real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀P:(num → num → real). " +
			"    manifold_form_weight(M, f, ω, c, y, P) = " +
			"    COND(compatible_chart(M, c) ∧ y ∈ «chart image»(c), " +
			"        f(inverse_on(fst(c), snd(c), y)) * ω(c, y, P), " +
			"        &0)",
	},
})}

var ExtendZeroDef = extendZeroDefThm{family.Define(registry.DefEntry{
	Name:  "ExtendZeroDef",
	Key:   "prop_fcc081bc2bdd08bc",
	Const: "manifold_form_extend_zero",
	Type: "manifold_ops(A) → " +
		"set(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Reading: "For an ambient chart c, read the component at its restriction " +
		"(domain(c) intersect U, coordinate(c)); the coordinate map is unchanged. " +
		"This defines a total family even when it is not smooth. Smooth extension is " +
		"asserted only when the submanifold support is closed in the ambient manifold.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀P:(num → num → real). " +
			"    manifold_form_extend_zero(M, U, ω, c, y, P) = " +
			"    COND(compatible_chart(M, c) ∧ y ∈ image(snd(c), fst(c) ∩ U), " +
			"        ω((fst(c) ∩ U, snd(c)), y, P), " +
			"        &0)",
	},
})}

var FormGlueDef = formGlueDefThm{family.Define(registry.DefEntry{
	Name:  "FormGlueDef",
	Key:   "prop_ac8c238ac058d09",
	Const: "manifold_form_glue",
	Type: "manifold_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Reading: "For an ambient chart c, read ω on the part of c in U and η on the " +
		"remaining part in V, returning zero elsewhere. When U and V cover M and ω, η agree " +
		"on U ∩ V, FormGlue identifies this explicit family as the unique glued k-form on M.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀U V:set(A). " +
			"∀ω η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀P:(num → num → real). " +
			"    manifold_form_glue(M, U, V, ω, η, c, y, P) = " +
			"    COND(compatible_chart(M, c) ∧ y ∈ image(snd(c), fst(c) ∩ U), " +
			"        ω((fst(c) ∩ U, snd(c)), y, P), " +
			"        COND(compatible_chart(M, c) ∧ y ∈ image(snd(c), fst(c) ∩ V), " +
			"            η((fst(c) ∩ V, snd(c)), y, P), " +
			"            &0))",
	},
})}
