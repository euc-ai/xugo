package finite_polyhedra

import (
	"github.com/euc-ai/xugo/library/registry"
)

var PlaneSupportDef = planeSupportDefThm{family.Define(registry.DefEntry{
	Name:  "PlaneSupportDef",
	Key:   "prop_eddc401ed2a7984e",
	Deps:  []registry.EntryLike{},
	Const: "plane_support",
	Type:  "set(num → real) → (num → real) → real",
	Equations: []string{
		"∀S:set(num → real). ∀x:(num → real). " +
			"    plane_support(S, x) = sup({dot⟨2⟩(real_add, real_mul, v, x):real | v:num → real | v ∈ S})",
	},
})}

var PlaneHullDef = planeHullDefThm{family.Define(registry.DefEntry{
	Name: "PlaneHullDef",
	Key:  "prop_9bb4584e4b665172",
	Deps: []registry.EntryLike{
		PlaneSupportDef,
	},
	Const: "plane_hull",
	Type:  "set(num → real) → set(num → real)",
	Equations: []string{
		"∀S:set(num → real). " +
			"    plane_hull(S) = " +
			"    {x:num → real | " +
			"        vec⟨2⟩(real_of_num(0), x) ∧ " +
			"        (∀u:(num → real). " +
			"            vec⟨2⟩(real_of_num(0), u) ⇒ dot⟨2⟩(real_add, real_mul, x, u) ≤ plane_support(S, u))}",
	},
})}

// PlaneTapDef — a tap is an affine function on the plane stored as a
// vector: its first two coordinates are the slope and its third the
// intercept, and its value at x is the slope's dot product with x plus
// the intercept.
var PlaneTapDef = planeTapDefThm{family.Define(registry.DefEntry{
	Name:  "PlaneTapDef",
	Key:   "prop_55a946a744967d81",
	Const: "plane_tap",
	Type:  "(num → real) → (num → real) → real",
	Equations: []string{
		"∀u x:(num → real). plane_tap(u, x) = dot⟨2⟩(real_add, real_mul, u, x) + u(2)",
	},
})}

var PlaneCutsDef = planeCutsDefThm{family.Define(registry.DefEntry{
	Name: "PlaneCutsDef",
	Key:  "prop_4743062f98a115be",
	Deps: []registry.EntryLike{
		PlaneTapDef,
	},
	Const: "plane_cuts",
	Type:  "set(num → real) → set(num → real)",
	Equations: []string{
		"∀S:set(num → real). " +
			"    plane_cuts(S) = " +
			"    {x:num → real | vec⟨2⟩(real_of_num(0), x) ∧ (∀u:(num → real). u ∈ S ⇒ plane_tap(u, x) ≤ &0)}",
	},
})}

var PlaneConvolutionDef = planeConvolutionDefThm{family.Define(registry.DefEntry{
	Name:  "PlaneConvolutionDef",
	Key:   "prop_4d51d57cab682bd9",
	Deps:  []registry.EntryLike{},
	Const: "plane_convolution",
	Type:  "((num → real) → real) → ((num → real) → real) → (num → real) → real",
	Equations: []string{
		"∀f g:((num → real) → real). ∀x:(num → real). " +
			"    plane_convolution(f, g, x) = " +
			"    inf({f(y) + g(vec_add(real_sub, x, y)):real | y:num → real | vec⟨2⟩(real_of_num(0), y)})",
	},
})}
