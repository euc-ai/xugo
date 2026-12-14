package galois_good_open

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

var GeometricEvaluationPointsDef = geometricEvaluationPointsDefThm{family.Define(registry.DefEntry{
	Name: "GeometricEvaluationPointsDef",
	Key:  "prop_2e93e6ddfb9c2149",
	Reading: "The geometric points of the chart C over k: the k-algebra " +
		"maps from C to the algebraic closure of k in M, each the identity on k.",
	Deps:  []registry.EntryLike{},
	Const: "geometric_evaluation_points",
	Type:  "field_ops(A) → set(A) → set(A) → (set(A → A))",
	Equations: []string{
		"∀R:field_ops(A). ∀k:set(A). ∀C:set(A). " +
			"    geometric_evaluation_points(R, k, C) = " +
			"    algebra_points(restrict_ring(field_ring(R), C), " +
			"        restrict_ring(field_ring(R), algebraic_elements(R, k)), " +
			"        k, " +
			"        (λx:A. x))",
	},
})}

var GeometricFibreDef = geometricFibreDefThm{family.Define(registry.DefEntry{
	Name:    "GeometricFibreDef",
	Key:     "prop_360dd867e0199a2d",
	Reading: "The geometric points of the chart C lying over the point x of the t-line.",
	Deps:    []registry.EntryLike{GeometricEvaluationPointsDef},
	Const:   "geometric_fibre",
	Type:    "field_ops(A) → set(A) → set(A) → A → A → (set(A → A))",
	Equations: []string{
		"∀R:field_ops(A). ∀k:set(A). ∀C:set(A). ∀t:A. ∀x:A. " +
			"    geometric_fibre(R, k, C, t, x) = " +
			"    {ev:(A → A) | ev ∈ geometric_evaluation_points(R, k, C) ∧ ev(t) = x}",
	},
})}

var EvaluationActionDef = evaluationActionDefThm{family.Define(registry.DefEntry{
	Name:  "EvaluationActionDef",
	Key:   "prop_491b310a4f321bdd",
	Deps:  []registry.EntryLike{},
	Const: "evaluation_action",
	Type:  "ring_ops(A) → set(A) → permutation(A) → (A → A) → A → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀C:set(A). ∀s:permutation(A). ∀ev:(A → A). ∀x:A. " +
			"    evaluation_action(R, C, s, ev, x) = " +
			"    COND(x ∈ C, ev(permutation_map(permutation_inverse(s), x)), R.zero)",
	},
})}

var InvariantChartDef = invariantChartDefThm{family.Define(registry.DefEntry{
	Name:  "InvariantChartDef",
	Key:   "prop_27e045e4766dda98",
	Deps:  []registry.EntryLike{},
	Const: "invariant_chart",
	Type:  "set(A) → set(permutation(A)) → set(A)",
	Equations: []string{
		"∀C:set(A). ∀H:set(permutation(A)). " +
			"    invariant_chart(C, H) = " +
			"    {x:A | x ∈ C ∧ (∀s:permutation(A). s ∈ H ⇒ permutation_map(s, x) = x)}",
	},
})}

// GoodOpenData — the record `good_open(A)`: `mk_good_chart(M, k, L, t, C,
// a)` packs a good open of a Galois cover of the line — the ambient field M,
// the constants k, the function field L, the parameter t, the chart C and the
// denominator a, the polynomial whose value at t the chart inverts. Under a
// binder U of the type, `U.ambient` is M and `U.chart` is C.
var GoodOpenData = family.DefineData(registry.DataEntry{
	Name:   "GoodOpen",
	Type:   "good_open",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "mk_good_chart",
			Args: []string{"field_ops(A)", "set(A)", "set(A)", "A", "set(A)", "num → A"},
		},
	},
	Fields: []registry.DataField{
		{Name: "GoodOpenAmbientDef", Const: "good_open_ambient", Field: "ambient"},
		{Name: "GoodOpenConstantsDef", Const: "good_open_constants", Field: "constants"},
		{Name: "GoodOpenFunctionsDef", Const: "good_open_functions", Field: "functions"},
		{Name: "GoodOpenParameterDef", Const: "good_open_parameter", Field: "parameter"},
		{Name: "GoodOpenChartDef", Const: "good_open_chart", Field: "chart"},
		{Name: "GoodOpenDenominatorDef", Const: "good_open_denominator", Field: "denominator"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "GoodOpenInduction",
		Recursion:      "GoodOpenRecursion",
		Injective:      "MkGoodChartInjective",
		Extensionality: "GoodOpenEq",
	},
	Deps: []registry.EntryLike{
		datatype_universe.Recursion,
		datatype_universe.FamilyCons,
		datatype_universe.NodeInjective,
		pairs.PairEq,
		pairs.Fst,
		pairs.Snd,
	},
})

// GaloisGoodOpen — `galois_good_open(U)`: U is a good open of the Galois cover
// L/k(t). The ambient field is a field; L is a regular function field over the
// finite field k, t in L is transcendental over k, and L is Galois over k(t).
// The chart C is a ring inside L holding k[t] with a(t) inverted, for a nonzero
// polynomial a over k, and inverting a(t); L is its fraction field, it is a
// finite module over k[t] with a(t) inverted, and every automorphism of L over
// k(t) keeps it. Over each algebraic point x with a(x) ≠ 0 the geometric fibre
// of C is a torsor of the Galois group of L over k(t), and each subgroup's
// invariant chart reads its quotient off the same points.
var GaloisGoodOpen = galoisGoodOpenThm{family.DefineStructure(registry.DefEntry{
	Name:    "GaloisGoodOpen",
	Key:     "prop_3aac18bda32a461c",
	Const:   "galois_good_open",
	Subject: "U",
	Type:    "good_open(A) → bool",
	Reading: "The ambient field being a field is a clause of its own: every statement over a " +
		"good open reads its operations, and binds no field beside it. Over each good base point " +
		"the geometric fibre of C is a torsor of the Galois group of L over k(t): the group acts " +
		"freely on it, it has as many points as the group, any two of its points are translates, " +
		"and for each subgroup H its restrictions to the invariant chart of H are the fibre of " +
		"that chart, two points agreeing there exactly when an element of H moves one to the other.",
	Equations: []string{
		"∀U:good_open(A). " +
			"    galois_good_open(U) ⇔ " +
			"    field_on(U.ambient) ∧ " +
			"    regular_function_field(U.ambient, U.constants, U.functions) ∧ " +
			"    finite(U.constants) ∧ " +
			"    U.parameter ∈ U.functions ∧ " +
			"    ¬algebraic_over(U.ambient, U.constants, U.parameter) ∧ " +
			"    galois_over(U.ambient, field_adjoin(U.ambient, U.constants, {U.parameter}), U.functions) ∧ " +
			"    U.chart ⊆ U.functions ∧ " +
			"    comm_ring_on(restrict_ring(field_ring(U.ambient), U.chart)) ∧ " +
			"    polynomial_over(U.ambient.zero, U.constants, U.denominator) ∧ " +
			"    U.denominator ≠ vec_zero(U.ambient.zero) ∧ " +
			"    ring_away(field_ring(U.ambient), " +
			"        polynomial_image(field_ring(U.ambient), U.constants, U.parameter), " +
			"        polynomial_eval(U.ambient.add, " +
			"            U.ambient.zero, " +
			"            U.ambient.mul, " +
			"            U.ambient.one, " +
			"            U.denominator, " +
			"            U.parameter)) ⊆ " +
			"    U.chart ∧ " +
			"    U.chart = " +
			"    ring_away(field_ring(U.ambient), " +
			"        U.chart, " +
			"        polynomial_eval(U.ambient.add, " +
			"            U.ambient.zero, " +
			"            U.ambient.mul, " +
			"            U.ambient.one, " +
			"            U.denominator, " +
			"            U.parameter)) ∧ " +
			"    fraction_field_carrier(restrict_ring(field_ring(U.ambient), U.functions), U.chart) ∧ " +
			"    module_finitely_generated(restrict_ring(field_ring(U.ambient), " +
			"            ring_away(field_ring(U.ambient), " +
			"                polynomial_image(field_ring(U.ambient), U.constants, U.parameter), " +
			"                polynomial_eval(U.ambient.add, " +
			"                    U.ambient.zero, " +
			"                    U.ambient.mul, " +
			"                    U.ambient.one, " +
			"                    U.denominator, " +
			"                    U.parameter))), " +
			"        restrict_module(regular_module(field_ring(U.ambient)), U.chart)) ∧ " +
			"    (∀s:permutation(A). " +
			"        s ∈ " +
			"        field_automorphisms(U.ambient, " +
			"            field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"            U.functions) ⇒ " +
			"        image(permutation_map(s), U.chart) = U.chart) ∧ " +
			"    (∀x:A. " +
			"        x ∈ algebraic_elements(U.ambient, U.constants) ∧ " +
			"        polynomial_eval(U.ambient.add, " +
			"            U.ambient.zero, " +
			"            U.ambient.mul, " +
			"            U.ambient.one, " +
			"            U.denominator, " +
			"            x) ≠ " +
			"        U.ambient.zero ⇒ " +
			"        free_finite_action(galois_group(U.ambient, " +
			"                field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"                U.functions), " +
			"            geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x), " +
			"            evaluation_action(field_ring(U.ambient), U.chart)) ∧ " +
			"        card(geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x)) = " +
			"        card(field_automorphisms(U.ambient, " +
			"                field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"                U.functions)) ∧ " +
			"        (∀ev ew:(A → A). " +
			"            ev ∈ geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x) ∧ " +
			"            ew ∈ geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x) ⇒ " +
			"            ∃s:permutation(A). " +
			"                s ∈ " +
			"                field_automorphisms(U.ambient, " +
			"                    field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"                    U.functions) ∧ " +
			"                evaluation_action(field_ring(U.ambient), U.chart, s, ev) = ew) ∧ " +
			"        (∀H:set(permutation(A)). " +
			"            subgroup(galois_group(U.ambient, " +
			"                    field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"                    U.functions), " +
			"                H) ⇒ " +
			"            image((λev:(A → A). " +
			"                    (λy:A. COND(y ∈ invariant_chart(U.chart, H), ev(y), U.ambient.zero))), " +
			"                geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x)) = " +
			"            geometric_fibre(U.ambient, " +
			"                U.constants, " +
			"                invariant_chart(U.chart, H), " +
			"                U.parameter, " +
			"                x) ∧ " +
			"            (∀ev ew:(A → A). " +
			"                ev ∈ geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x) ∧ " +
			"                ew ∈ geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x) ⇒ " +
			"                ((∀y:A. y ∈ invariant_chart(U.chart, H) ⇒ ev(y) = ew(y)) ⇔ " +
			"                    ∃s:permutation(A). " +
			"                        s ∈ H ∧ evaluation_action(field_ring(U.ambient), U.chart, s, ev) = ew))))",
	},
	Deps: []registry.EntryLike{
		GoodOpenData.Fields[0],
		GoodOpenData.Fields[1],
		GoodOpenData.Fields[2],
		GoodOpenData.Fields[3],
		GoodOpenData.Fields[4],
		GoodOpenData.Fields[5],
		GeometricEvaluationPointsDef,
		GeometricFibreDef,
		EvaluationActionDef,
		InvariantChartDef,
	},
})}
