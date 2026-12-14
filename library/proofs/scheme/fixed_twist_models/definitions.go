package fixed_twist_models

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// TwistMapsData — the record `twist_maps(A)`: `mk_twists(z, F, b)` packs, for
// each element s of the group, the generator z(s), the equation F(s) and the
// weight b(s) of a plane model of the twist field at s. Under a binder T of
// the type, `T.generator(s)` is z(s).
var TwistMapsData = family.DefineData(registry.DataEntry{
	Name:   "TwistMaps",
	Type:   "twist_maps",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "mk_twists",
			Args: []string{"permutation(A) → A", "permutation(A) → num → A", "permutation(A) → num"},
		},
	},
	Fields: []registry.DataField{
		{Name: "TwistMapsGeneratorDef", Const: "twist_maps_generator", Field: "generator"},
		{Name: "TwistMapsEquationDef", Const: "twist_maps_equation", Field: "equation"},
		{Name: "TwistMapsWeightDef", Const: "twist_maps_weight", Field: "weight"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "TwistMapsInduction",
		Recursion:      "TwistMapsRecursion",
		Injective:      "MkTwistsInjective",
		Extensionality: "TwistMapsEq",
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

// FixedTwistModels — `fixed_twist_models(U, T)`: U is a good open, and every s
// in the group has an integral plane model (T.generator(s), T.equation(s),
// T.weight(s)) of its twist field over k(t) whose affine chart, with a(t)
// inverted, has over the constants of degree the order of s the same chart
// as U's.
var FixedTwistModels = fixedTwistModelsThm{family.DefineStructure(registry.DefEntry{
	Name:    "FixedTwistModels",
	Key:     "prop_de98736e3d482c89",
	Const:   "fixed_twist_models",
	Subject: "T",
	Type:    "good_open(A) → twist_maps(A) → bool",
	Equations: []string{
		"∀U:good_open(A). ∀T:twist_maps(A). " +
			"    fixed_twist_models(U, T) ⇔ " +
			"    galois_good_open(U) ∧ " +
			"    (∀s:permutation(A). " +
			"        s ∈ " +
			"        field_automorphisms(U.ambient, " +
			"            field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"            U.functions) ⇒ " +
			"        integral_plane_model(mk_plane(U.ambient, " +
			"                constant_twist_field(U.ambient, U.constants, U.functions, s), " +
			"                U.constants, " +
			"                U.parameter, " +
			"                T.generator(s), " +
			"                T.equation(s), " +
			"                T.weight(s))) ∧ " +
			"        constant_chart(field_ring(U.ambient), " +
			"            finite_constants(field_ring(U.ambient), card(U.constants), permutation_order(s)), " +
			"            U.chart) = " +
			"        constant_chart(field_ring(U.ambient), " +
			"            finite_constants(field_ring(U.ambient), card(U.constants), permutation_order(s)), " +
			"            ring_away(field_ring(U.ambient), " +
			"                plane_chart_zero(restrict_ring(field_ring(U.ambient), " +
			"                        constant_twist_field(U.ambient, U.constants, U.functions, s)), " +
			"                    U.constants, " +
			"                    U.parameter, " +
			"                    T.generator(s)), " +
			"                polynomial_eval(U.ambient.add, " +
			"                    U.ambient.zero, " +
			"                    U.ambient.mul, " +
			"                    U.ambient.one, " +
			"                    U.denominator, " +
			"                    U.parameter))))",
	},
	Deps: []registry.EntryLike{
		TwistMapsData.Fields[0],
		TwistMapsData.Fields[1],
		TwistMapsData.Fields[2],
	},
})}

// FixedTwistModelsGoodOpen — the good open of fixed twist models is a good
// open: the projection at which the good open's laws read it.
var FixedTwistModelsGoodOpen = fixedTwistModelsGoodOpenThm{family.Add(registry.ProofEntry{
	Name:  "FixedTwistModelsGoodOpen",
	Key:   "prop_4a23a3fd72af2c43",
	Build: FixedTwistModels.Axiom("galois_good_open(U)"),
})}

// FixedTwistModelsAt — every s in the group has an integral plane model of
// its twist field, whose affine chart with a(t) inverted has U's chart over
// the constants of degree the order of s.
var FixedTwistModelsAt = fixedTwistModelsAtThm{family.Add(registry.ProofEntry{
	Name: "FixedTwistModelsAt",
	Key:  "prop_ed2a075099867466",
	Build: FixedTwistModels.Axiom(Statement{
		Binders: "∀s:permutation(A).",
		Hypotheses: []string{
			"s ∈ " +
				"field_automorphisms(U.ambient, field_adjoin(U.ambient, U.constants, {U.parameter}), U.functions)",
		},
		Conclusion: "integral_plane_model(mk_plane(U.ambient, " +
			"        constant_twist_field(U.ambient, U.constants, U.functions, s), " +
			"        U.constants, " +
			"        U.parameter, " +
			"        T.generator(s), " +
			"        T.equation(s), " +
			"        T.weight(s))) ∧ " +
			"constant_chart(field_ring(U.ambient), " +
			"    finite_constants(field_ring(U.ambient), card(U.constants), permutation_order(s)), " +
			"    U.chart) = " +
			"constant_chart(field_ring(U.ambient), " +
			"    finite_constants(field_ring(U.ambient), card(U.constants), permutation_order(s)), " +
			"    ring_away(field_ring(U.ambient), " +
			"        plane_chart_zero(restrict_ring(field_ring(U.ambient), " +
			"                constant_twist_field(U.ambient, U.constants, U.functions, s)), " +
			"            U.constants, " +
			"            U.parameter, " +
			"            T.generator(s)), " +
			"        polynomial_eval(U.denominator, U.parameter)))",
	}),
})}
