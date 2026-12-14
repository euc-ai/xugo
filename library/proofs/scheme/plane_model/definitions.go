package plane_model

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// PlaneModelData — the record `plane_model(A)`: `mk_plane(M, K, k, t, z, F,
// b)` packs an integral plane model of a function field inside an ambient
// field: the ambient field M, the carrier K of the function field, the
// constants k, the parameter t, the generator z, its equation F over k(t) and
// the weight b bounding the degrees of F's coefficients in k[t]. Under a
// binder P of the type, `P.ambient` is M and `P.equation` is F.
var PlaneModelData = family.DefineData(registry.DataEntry{
	Name:   "PlaneModel",
	Type:   "plane_model",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "mk_plane",
			Args: []string{"field_ops(A)", "set(A)", "set(A)", "A", "A", "num → A", "num"},
		},
	},
	Fields: []registry.DataField{
		{Name: "PlaneModelAmbientDef", Const: "plane_model_ambient", Field: "ambient"},
		{Name: "PlaneModelFunctionsDef", Const: "plane_model_functions", Field: "functions"},
		{Name: "PlaneModelConstantsDef", Const: "plane_model_constants", Field: "constants"},
		{Name: "PlaneModelParameterDef", Const: "plane_model_parameter", Field: "parameter"},
		{Name: "PlaneModelGeneratorDef", Const: "plane_model_generator", Field: "generator"},
		{Name: "PlaneModelEquationDef", Const: "plane_model_equation", Field: "equation"},
		{Name: "PlaneModelWeightDef", Const: "plane_model_weight", Field: "weight"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "PlaneModelInduction",
		Recursion:      "PlaneModelRecursion",
		Injective:      "MkPlaneInjective",
		Extensionality: "PlaneModelEq",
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

// IntegralPlaneModel — `integral_plane_model(P)`: P is an integral plane model
// of its function field. The ambient field is a field and the function field's
// carrier K a subfield of it; read as a field, K is a regular function field
// over k, t in it is transcendental over k, z in it generates it over k(t), F
// is the minimal polynomial of z over k(t), separable and of positive degree,
// and each coefficient of F is the value at t of a polynomial over k of degree
// at most b times its codegree.
var IntegralPlaneModel = integralPlaneModelThm{family.DefineStructure(registry.DefEntry{
	Name:    "IntegralPlaneModel",
	Key:     "prop_e65e19bd3d9a3fd2",
	Const:   "integral_plane_model",
	Subject: "P",
	Type:    "plane_model(A) → bool",
	Reading: "The equation is represented at a generic root in its regular " +
		"function field. Its coefficients remain actual k[t] elements; separability " +
		"and the weight bound are explicit. The function field is read as the " +
		"ambient field restricted to K, the clauses after the first two stated there.",
	Equations: []string{
		"∀P:plane_model(A). " +
			"    integral_plane_model(P) ⇔ " +
			"    field_on(P.ambient) ∧ " +
			"    subfield(P.ambient, P.functions) ∧ " +
			"    regular_function_field(restrict_field(P.ambient, P.functions), " +
			"        P.constants, " +
			"        restrict_field(P.ambient, P.functions).carrier) ∧ " +
			"    P.parameter ∈ restrict_field(P.ambient, P.functions).carrier ∧ " +
			"    ¬algebraic_over(restrict_field(P.ambient, P.functions), P.constants, P.parameter) ∧ " +
			"    P.generator ∈ restrict_field(P.ambient, P.functions).carrier ∧ " +
			"    field_adjoin(restrict_field(P.ambient, P.functions), " +
			"        field_adjoin(restrict_field(P.ambient, P.functions), P.constants, {P.parameter}), " +
			"        {P.generator}) = " +
			"    restrict_field(P.ambient, P.functions).carrier ∧ " +
			"    P.equation = " +
			"    minimal_polynomial(restrict_field(P.ambient, P.functions), " +
			"        field_adjoin(restrict_field(P.ambient, P.functions), P.constants, {P.parameter}), " +
			"        P.generator) ∧ " +
			"    polynomial_separable(restrict_ring(field_ring(restrict_field(P.ambient, P.functions)), " +
			"            field_adjoin(restrict_field(P.ambient, P.functions), P.constants, {P.parameter})), " +
			"        P.equation) ∧ " +
			"    0 < polynomial_degree(restrict_field(P.ambient, P.functions).zero, P.equation) ∧ " +
			"    0 < P.weight ∧ " +
			"    (∀i:num. " +
			"        i < polynomial_degree(restrict_field(P.ambient, P.functions).zero, P.equation) ⇒ " +
			"        ∃a:(num → A). " +
			"            polynomial_over(restrict_field(P.ambient, P.functions).zero, P.constants, a) ∧ " +
			"            polynomial_degree(restrict_field(P.ambient, P.functions).zero, a) ≤ " +
			"            P.weight * " +
			"            (polynomial_degree(restrict_field(P.ambient, P.functions).zero, P.equation) - i) ∧ " +
			"            polynomial_eval(restrict_field(P.ambient, P.functions).add, " +
			"                restrict_field(P.ambient, P.functions).zero, " +
			"                restrict_field(P.ambient, P.functions).mul, " +
			"                restrict_field(P.ambient, P.functions).one, " +
			"                a, " +
			"                P.parameter) = " +
			"            P.equation(i))",
	},
	Deps: []registry.EntryLike{
		PlaneModelData.Fields[0],
		PlaneModelData.Fields[1],
		PlaneModelData.Fields[2],
		PlaneModelData.Fields[3],
		PlaneModelData.Fields[4],
		PlaneModelData.Fields[5],
		PlaneModelData.Fields[6],
	},
})}

// PlaneModelAmbientField — the ambient field of a plane model is a field: the
// projection at which the field chapter's laws read it.
var PlaneModelAmbientField = planeModelAmbientFieldThm{family.Add(registry.ProofEntry{
	Name:  "PlaneModelAmbientField",
	Key:   "prop_64dcbb8d6f51336b",
	Build: IntegralPlaneModel.Axiom("field_on(P.ambient)"),
})}

// PlaneModelFunctionsSubfield — the function field's carrier is a subfield of
// the ambient field.
var PlaneModelFunctionsSubfield = planeModelFunctionsSubfieldThm{family.Add(registry.ProofEntry{
	Name:  "PlaneModelFunctionsSubfield",
	Key:   "prop_72f6dcf9b161e1a2",
	Build: IntegralPlaneModel.Axiom("subfield(P.ambient, P.functions)"),
})}

var PlaneChartZeroDef = planeChartZeroDefThm{family.Define(registry.DefEntry{
	Name:  "PlaneChartZeroDef",
	Key:   "prop_611315f8d502250c",
	Deps:  []registry.EntryLike{},
	Const: "plane_chart_zero",
	Type:  "ring_ops(A) → set(A) → A → A → set(A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀k:set(A). ∀t z:A. " +
			"    plane_chart_zero(R, k, t, z) = polynomial_image(R, polynomial_image(R, k, t), z)",
	},
})}

var PlaneChartOneDef = planeChartOneDefThm{family.Define(registry.DefEntry{
	Name:  "PlaneChartOneDef",
	Key:   "prop_c5e53258bccb97de",
	Deps:  []registry.EntryLike{PlaneChartZeroDef},
	Const: "plane_chart_one",
	Type:  "field_ops(A) → set(A) → A → A → num → set(A)",
	Equations: []string{
		"∀R:field_ops(A). ∀k:set(A). ∀t:A. ∀z:A. ∀b:num. " +
			"    plane_chart_one(R, k, t, z, b) = " +
			"    plane_chart_zero(field_ring(R), k, R.inv(t), R.mul(monoid_pow(R.mul, R.one, R.inv(t), b), z))",
	},
})}

var AbsolutePlaneEquationDef = absolutePlaneEquationDefThm{family.Define(registry.DefEntry{
	Name:  "AbsolutePlaneEquationDef",
	Key:   "prop_d74a6d9189964397",
	Deps:  []registry.EntryLike{},
	Const: "absolute_plane_equation",
	Type:  "field_ops(A) → set(A) → (num → num → A) → bool",
	Equations: []string{
		"∀R:field_ops(A). ∀k:set(A). ∀F:(num → num → A). " +
			"    absolute_plane_equation(R, k, F) ⇔ " +
			"    polynomial_over(polynomial_ring(restrict_ring(field_ring(R), k)).zero, " +
			"        polynomial_ring(restrict_ring(field_ring(R), k)).carrier, " +
			"        F) ∧ " +
			"    polynomial_monic(polynomial_ring(restrict_ring(field_ring(R), k)).zero, " +
			"        polynomial_ring(restrict_ring(field_ring(R), k)).one, " +
			"        F) ∧ " +
			"    0 < polynomial_degree(polynomial_ring(restrict_ring(field_ring(R), k)).zero, F) ∧ " +
			"    polynomial_irreducible(polynomial_ring( " +
			"            restrict_ring(field_ring(R), {x:A | x ∈ R.carrier ∧ algebraic_over(R, k, x)})), " +
			"        F) ∧ " +
			"    polynomial_derivative(polynomial_ring(restrict_ring(field_ring(R), k)).add, " +
			"        polynomial_ring(restrict_ring(field_ring(R), k)).zero, " +
			"        polynomial_ring(restrict_ring(field_ring(R), k)).mul, " +
			"        polynomial_ring(restrict_ring(field_ring(R), k)).one, " +
			"        F) ≠ " +
			"    (λi:num. polynomial_ring(restrict_ring(field_ring(R), k)).zero)",
	},
})}

var PlaneEquationCountDef = planeEquationCountDefThm{family.Define(registry.DefEntry{
	Name:  "PlaneEquationCountDef",
	Key:   "prop_5c064f199ad8d440",
	Deps:  []registry.EntryLike{},
	Const: "plane_equation_count",
	Type:  "ring_ops(A) → set(A) → (num → num → A) → num",
	Equations: []string{
		"∀R:ring_ops(A). ∀l:set(A). ∀F:(num → num → A). " +
			"    plane_equation_count(R, l, F) = " +
			"    card({p:prod(A, A) | " +
			"            fst(p) ∈ l ∧ " +
			"            snd(p) ∈ l ∧ " +
			"            polynomial_eval(R.add, " +
			"                R.zero, " +
			"                R.mul, " +
			"                R.one, " +
			"                (λi:num. polynomial_eval(R.add, R.zero, R.mul, R.one, F(i), fst(p))), " +
			"                snd(p)) = " +
			"            R.zero})",
	},
})}

var PlaneGoodCertificateDef = planeGoodCertificateDefThm{family.Define(registry.DefEntry{
	Name:  "PlaneGoodCertificateDef",
	Key:   "prop_610190f70d3bcdc0",
	Deps:  []registry.EntryLike{},
	Const: "plane_good_certificate",
	Type:  "ring_ops(A) → set(A) → A → (num → A) → (num → A) → (num → A) → (num → A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀k:set(A). ∀t:A. ∀F a U V:(num → A). " +
			"    plane_good_certificate(R, k, t, F, a, U, V) ⇔ " +
			"    polynomial_over(R.zero, k, a) ∧ " +
			"    a ≠ vec_zero(R.zero) ∧ " +
			"    polynomial_over(R.zero, polynomial_image(R, k, t), U) ∧ " +
			"    polynomial_over(R.zero, polynomial_image(R, k, t), V) ∧ " +
			"    vec_add(R.add, " +
			"        polynomial_mul(R.add, R.zero, R.mul, U, F), " +
			"        polynomial_mul(R.add, " +
			"            R.zero, " +
			"            R.mul, " +
			"            V, " +
			"            polynomial_derivative(R.add, R.zero, R.mul, R.one, F))) = " +
			"    vec_scalar_mul(R.mul, " +
			"        polynomial_eval(R.add, R.zero, R.mul, R.one, a, t), " +
			"        basis_vector(R.zero, R.one, 0))",
	},
})}

// PlaneModelParts is a plane model P read off its structure fact
// `integral_plane_model(P)`: the fact that its ambient field is a field, and
// its parts as terms. The clauses are read by unfolding the structure, or
// through the axioms for the first two.
type PlaneModelParts struct {
	// Ambient: P.ambient is a field, the fact the field chapter's laws read,
	// its carrier letter M standing for P.ambient (Argument.Carrier), so a
	// law read here takes its points as members of on.M.
	Ambient field.FieldFact[on.M]
	// Functions, Constants: the function field's carrier K and the constants k.
	Functions, Constants *Expr[Set[A]]
	// Parameter, Generator: t and z.
	Parameter, Generator *Expr[A]
	// Equation: F. Weight: b.
	Equation *Expr[Fun[Nat, A]]
	Weight   *Expr[Nat]
}

// ReadPlaneModel reads the plane model, bound as P, off its structure fact,
// declaring the carrier letter M for P.ambient.
func ReadPlaneModel(a *Argument, model Fact) PlaneModelParts {
	a.Carrier[on.M]("P.ambient")
	return PlaneModelParts{
		Ambient: proof.ReadAs(
			field.FieldFact[on.M]{},
			PlaneModelAmbientField.Entry(),
			PlaneModelAmbientField.Entry().StatementProp(),
			model),
		Functions: a.TermAs[Set[A]]("P.functions"),
		Constants: a.TermAs[Set[A]]("P.constants"),
		Parameter: a.TermAs[A]("P.parameter"),
		Generator: a.TermAs[A]("P.generator"),
		Equation:  a.TermAs[Fun[Nat, A]]("P.equation"),
		Weight:    a.TermAs[Nat]("P.weight"),
	}
}
