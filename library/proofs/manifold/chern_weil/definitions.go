package chern_weil

import (
	"github.com/euc-ai/xugo/library/registry"
)

var realPartDef = realPartDefThm{family.Define(registry.DefEntry{
	Name:  "realPartDef",
	Key:   "prop_cfb2d69aeb74428f",
	Const: "complex_form_real",
	Type: "(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Equations: []string{
		"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real). " +
			"    complex_form_real(ω, c, y, V) = re(ω(c, y, V))",
	},
})}

var imaginaryPartDef = imaginaryPartDefThm{family.Define(registry.DefEntry{
	Name:  "imaginaryPartDef",
	Key:   "prop_48acf01dcae1ced9",
	Const: "complex_form_imag",
	Type: "(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Equations: []string{
		"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real). " +
			"    complex_form_imag(ω, c, y, V) = im(ω(c, y, V))",
	},
})}

var complexFormDef = complexFormDefThm{family.Define(registry.DefEntry{
	Name:  "complexFormDef",
	Key:   "prop_dd41671bb4ceb079",
	Deps:  []registry.EntryLike{realPartDef, imaginaryPartDef},
	Const: "complex_form_on",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"    complex_form_on(M, k, ω) ⇔ " +
			"    manifold_form_on(M, k, complex_form_real(ω)) ∧ manifold_form_on(M, k, complex_form_imag(ω))",
	},
})}

var ComplexWedgeDef = complexWedgeDefThm{family.Define(registry.DefEntry{
	Name:  "ComplexWedgeDef",
	Key:   "prop_dce38d48d7f31ab0",
	Deps:  []registry.EntryLike{realPartDef, imaginaryPartDef},
	Const: "complex_form_wedge",
	Type: "manifold_ops(A) → " +
		"num → " +
		"num → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real). " +
			"    complex_form_wedge(M, p, q, α, β, c, y, V) = " +
			"    complex_of_real( " +
			"        manifold_form_wedge(M, p, q, complex_form_real(α), complex_form_real(β))(c, y, V) - " +
			"        manifold_form_wedge(M, p, q, complex_form_imag(α), complex_form_imag(β))(c, y, V)) + " +
			"    complex_i * " +
			"    complex_of_real( " +
			"        manifold_form_wedge(M, p, q, complex_form_real(α), complex_form_imag(β))(c, y, V) + " +
			"        manifold_form_wedge(M, p, q, complex_form_imag(α), complex_form_real(β))(c, y, V))",
	},
})}

var ComplexDerivativeDef = complexDerivativeDefThm{family.Define(registry.DefEntry{
	Name:  "ComplexDerivativeDef",
	Key:   "prop_6d606e2a7d7bfbb",
	Deps:  []registry.EntryLike{realPartDef, imaginaryPartDef},
	Const: "complex_form_derivative",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real). " +
			"    complex_form_derivative(M, k, ω, c, y, V) = " +
			"    complex_of_real(manifold_exterior_derivative(M, k, complex_form_real(ω))(c, y, V)) + " +
			"    complex_i * " +
			"    complex_of_real(manifold_exterior_derivative(M, k, complex_form_imag(ω))(c, y, V))",
	},
})}

var MatrixFunctionDef = matrixFunctionDefThm{family.Define(registry.DefEntry{
	Name:  "MatrixFunctionDef",
	Key:   "prop_6541b4fe7ef2d08b",
	Const: "chern_matrix_function",
	Type: "manifold_ops(A) → " +
		"(A → num → num → complex) → " +
		"num → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀U:(A → num → num → complex). " +
			"∀i j:num. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real). " +
			"    chern_matrix_function(M, U, i, j, c, y, V) = " +
			"    complex_of_real(manifold_function_form(M, λx:A. re(U(x, i, j)), c, y, V)) + " +
			"    complex_i * complex_of_real(manifold_function_form(M, λx:A. im(U(x, i, j)), c, y, V))",
	},
})}

var matrixProductDef = matrixProductDefThm{family.Define(registry.DefEntry{
	Name:  "matrixProductDef",
	Key:   "prop_25dfc7c4558701b6",
	Deps:  []registry.EntryLike{ComplexWedgeDef},
	Const: "chern_matrix_product",
	Type: "manifold_ops(A) → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"num → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀r p q:num. " +
			"∀U W:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀i j:num. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real). " +
			"    chern_matrix_product(M, r, p, q, U, W, i, j, c, y, V) = " +
			"    COND(i < r ∧ j < r, " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {l:num | l < r}, " +
			"            λl:num. complex_form_wedge(M, p, q, U(i, l), W(l, j))(c, y, V)), " +
			"        complex_of_real(&0))",
	},
})}

var ConnectionDef = connectionDefThm{family.Define(registry.DefEntry{
	Name:  "ConnectionDef",
	Key:   "prop_dd0a78f31c6672a6",
	Deps:  []registry.EntryLike{complexFormDef, MatrixFunctionDef, matrixProductDef},
	Const: "projection_connection",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"    projection_connection(M, E, Γ) ⇔ " +
			"    smooth_projection_bundle(M, E) ∧ " +
			"    (∀i j:num. complex_form_on(M, 1, Γ(i, j))) ∧ " +
			"    Γ = " +
			"    chern_matrix_product(M, " +
			"        E.size, " +
			"        0, " +
			"        1, " +
			"        chern_matrix_function(M, E.projection), " +
			"        chern_matrix_product(M, E.size, 1, 0, Γ, chern_matrix_function(M, E.projection)))",
	},
})}

var curvatureDef = curvatureDefThm{family.Define(registry.DefEntry{
	Name:  "curvatureDef",
	Key:   "prop_9cba82ccab18ff27",
	Deps:  []registry.EntryLike{ComplexDerivativeDef, MatrixFunctionDef, matrixProductDef},
	Const: "projection_curvature",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"num → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀i j:num. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real). " +
			"    projection_curvature(M, E, Γ, i, j, c, y, V) = " +
			"    chern_matrix_product(M, " +
			"        E.size, " +
			"        0, " +
			"        2, " +
			"        chern_matrix_function(M, E.projection), " +
			"        chern_matrix_product(M, " +
			"            E.size, " +
			"            2, " +
			"            0, " +
			"            chern_matrix_product(M, " +
			"                E.size, " +
			"                1, " +
			"                1, " +
			"                (λi:num. λj:num. " +
			"                    complex_form_derivative(M, " +
			"                        0, " +
			"                        chern_matrix_function(M, E.projection)(i, j))), " +
			"                (λi:num. λj:num. " +
			"                    complex_form_derivative(M, " +
			"                        0, " +
			"                        chern_matrix_function(M, E.projection)(i, j)))), " +
			"            chern_matrix_function(M, E.projection)))(i, j, c, y, V) + " +
			"    chern_matrix_product(M, " +
			"        E.size, " +
			"        0, " +
			"        2, " +
			"        chern_matrix_function(M, E.projection), " +
			"        chern_matrix_product(M, " +
			"            E.size, " +
			"            2, " +
			"            0, " +
			"            (λi:num. λj:num. complex_form_derivative(M, 1, Γ(i, j))), " +
			"            chern_matrix_function(M, E.projection)))(i, j, c, y, V) + " +
			"    chern_matrix_product(M, E.size, 1, 1, Γ, Γ)(i, j, c, y, V)",
	},
})}

var curvaturePowerDef = curvaturePowerDefThm{family.Define(registry.DefEntry{
	Name:  "curvaturePowerDef",
	Key:   "prop_47a891a301a6f130",
	Deps:  []registry.EntryLike{MatrixFunctionDef, matrixProductDef, curvatureDef},
	Const: "chern_curvature_power",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"num → " +
		"num → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"    chern_curvature_power(M, E, Γ, 0) = chern_matrix_function(M, E.projection)",
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀k:num. " +
			"    chern_curvature_power(M, E, Γ, suc(k)) = " +
			"    chern_matrix_product(M, " +
			"        E.size, " +
			"        2 * k, " +
			"        2, " +
			"        chern_curvature_power(M, E, Γ, k), " +
			"        (λi:num. " +
			"        λj:num. " +
			"        λc:prod(set(A), A → num → real). " +
			"        λy:(num → real). " +
			"        λV:(num → num → real). " +
			"            (-projection_curvature(M, E, Γ, i, j, c, y, V)) / " +
			"            (complex_of_real(&2 * pi) * complex_i)))",
	},
})}

var ChernCharacterFormDef = chernCharacterFormDefThm{family.Define(registry.DefEntry{
	Name:  "ChernCharacterFormDef",
	Key:   "prop_a7410dfb44ec79ce",
	Deps:  []registry.EntryLike{curvaturePowerDef},
	Const: "chern_character_form",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀k:num. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real). " +
			"    chern_character_form(M, E, Γ, k, c, y, V) = " +
			"    re(module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {i:num | i < E.size}, " +
			"            λi:num. chern_curvature_power(M, E, Γ, k, i, i, c, y, V))) / " +
			"    real_of_num(factorial(k))",
	},
})}

var ChernCharacterDef = chernCharacterDefThm{family.Define(registry.DefEntry{
	Name:  "ChernCharacterDef",
	Key:   "prop_ac32508a7d79d9e8",
	Deps:  []registry.EntryLike{ChernCharacterFormDef},
	Const: "chern_character",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀k:num. " +
			"    chern_character(M, E, k) = " +
			"    de_rham_class(M, " +
			"        2 * k, " +
			"        chern_character_form(M, " +
			"            E, " +
			"            (λi:num. " +
			"            λj:num. " +
			"            λc:prod(set(A), A → num → real). " +
			"            λy:(num → real). " +
			"            λV:(num → num → real). " +
			"                complex_of_real(&0)), " +
			"            k))",
	},
})}

var ToddCoefficientsDef = toddCoefficientsDefThm{family.Define(registry.DefEntry{
	Name:  "ToddCoefficientsDef",
	Key:   "prop_d9095b214bb251e4",
	Const: "todd_coefficient",
	Type:  "num → real",
	Equations: []string{
		"todd_coefficient = " +
			"εb:(num → real). ∀k:num. " +
			"    real_sum({j:num | j ≤ k}, " +
			"        λj:num. b(j) * real_pow(-&1, k - j) / real_of_num(factorial(suc(k - j)))) = " +
			"    COND(k = 0, &1, &0)",
	},
})}

var toddLogarithmDef = toddLogarithmDefThm{family.Define(registry.DefEntry{
	Name:  "toddLogarithmDef",
	Key:   "prop_c19f1f982f9aa3a5",
	Deps:  []registry.EntryLike{ToddCoefficientsDef},
	Const: "todd_log_coefficient",
	Type:  "num → real",
	Equations: []string{
		"todd_log_coefficient = " +
			"εl:(num → real). l(0) = &0 ∧ formal_exp_zero(real_ring, l) = todd_coefficient",
	},
})}

var ToddFormDef = toddFormDefThm{family.Define(registry.DefEntry{
	Name:  "ToddFormDef",
	Key:   "prop_d943e73860ddf126",
	Deps:  []registry.EntryLike{ChernCharacterFormDef, toddLogarithmDef},
	Const: "todd_form",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"    todd_form(M, E, Γ) = " +
			"    ετ:(num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        τ(0) = manifold_form_unit(M) ∧ " +
			"        (∀k:num. " +
			"            τ(suc(k)) = " +
			"            manifold_form_module(M, 0).smul(&1 / real_of_num(suc(k)), " +
			"                module_sum(manifold_form_module(M, 0).add, " +
			"                    manifold_form_module(M, 0).zero, " +
			"                    {j:num | j ≤ k}, " +
			"                    λj:num. " +
			"                        manifold_form_module(M, 0).smul(real_of_num(suc(j)) * " +
			"                            todd_log_coefficient(suc(j)) * " +
			"                            real_of_num(factorial(suc(j))), " +
			"                            manifold_form_wedge(M, " +
			"                                2 * suc(j), " +
			"                                2 * (k - j), " +
			"                                chern_character_form(M, E, Γ, suc(j)), " +
			"                                τ(k - j))))))",
	},
})}

var ToddClassDef = toddClassDefThm{family.Define(registry.DefEntry{
	Name:  "ToddClassDef",
	Key:   "prop_db2981ddab0e23bd",
	Deps:  []registry.EntryLike{ToddFormDef},
	Const: "todd_class",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀k:num. " +
			"    todd_class(M, E, k) = " +
			"    de_rham_class(M, " +
			"        2 * k, " +
			"        todd_form(M, " +
			"            E, " +
			"            (λi:num. " +
			"            λj:num. " +
			"            λc:prod(set(A), A → num → real). " +
			"            λy:(num → real). " +
			"            λV:(num → num → real). " +
			"                complex_of_real(&0)), " +
			"            k))",
	},
})}
