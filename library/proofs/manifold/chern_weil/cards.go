package chern_weil

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_projection_bundle"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/relations/well_founded"
	"github.com/euc-ai/xugo/library/registry"
)

var ToddRecurrence = toddRecurrenceThm{family.Add(registry.ProofEntry{
	Name: "ToddRecurrence",
	Key:  "prop_3323565443cf8fde",
	Deps: []registry.EntryLike{well_founded.NatRecursion},
	Build: family.Card(
		"∀M:manifold_ops(A). "+
			"∀E:projection_bundle_ops(A). "+
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). "+
			"    todd_form(M, E, Γ, 0) = manifold_form_unit(M) ∧ "+
			"    (∀k:num. "+
			"        todd_form(M, E, Γ, suc(k)) = "+
			"        manifold_form_module(M, 0).smul(&1 / real_of_num(suc(k)), "+
			"            module_sum(manifold_form_module(M, 0).add, "+
			"                manifold_form_module(M, 0).zero, "+
			"                {j:num | j ≤ k}, "+
			"                λj:num. "+
			"                    manifold_form_module(M, 0).smul(real_of_num(suc(j)) * "+
			"                        todd_log_coefficient(suc(j)) * "+
			"                        real_of_num(factorial(suc(j))), "+
			"                        manifold_form_wedge(M, "+
			"                            2 * suc(j), "+
			"                            2 * (k - j), "+
			"                            chern_character_form(M, E, Γ, suc(j)), "+
			"                            todd_form(M, E, Γ, k - j))))))",
		"NatRecursion constructs a sequence of forms whose value at suc(k) is the "+
			"displayed sum, which reads the sequence only at the earlier degrees k − j with "+
			"j ≤ k; the epsilon-selected sequence therefore satisfies the finite recurrence."),
})}

var GrassmannConnection = grassmannConnectionThm{family.Add(registry.ProofEntry{
	Name: "GrassmannConnection",
	Key:  "prop_19e47417c5d7add",
	Deps: []registry.EntryLike{
		differential_form.FunctionForm,
		differential_form.WedgeZeroRight,
		differential_form.WedgeGradedCommutative,
		differential_form.FormModule,
		differential_form.FormModulePointwise,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A).",
		Hypotheses: []string{"smooth_projection_bundle(M, E)"},
		Conclusion: "projection_connection(M, " +
			"    E, " +
			"    (λi:num. λj:num. λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). " +
			"        complex_of_real(&0)))",
	}, "The zero matrix is a matrix of zero one-forms (FormModule, FormModulePointwise). "+
		"In E.projection·(0·E.projection) every term is a complex wedge with a zero factor "+
		"and a matrix entry of E.projection, a zero-form by FunctionForm; WedgeZeroRight "+
		"kills it, and WedgeGradedCommutative turns a zero left factor into a zero right one."),
})}

// MatrixProductForm — the product of a matrix of complex p-forms and a matrix of complex
// q-forms is a matrix of complex (p + q)-forms.
var MatrixProductForm = matrixProductFormThm{family.Add(registry.ProofEntry{
	Name: "MatrixProductForm",
	Key:  "prop_7c9c01ff83f24239",
	Deps: []registry.EntryLike{
		differential_form.WedgeForm,
		differential_form.FormAdd,
		differential_form.FormModule,
		differential_form.FormModulePointwise,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀r p q:num. " +
			"∀U W:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀i j:num.",
		Hypotheses: []string{
			"∀k l:num. k < r ∧ l < r ⇒ complex_form_on(M, p, U(k, l))",
			"∀k l:num. k < r ∧ l < r ⇒ complex_form_on(M, q, W(k, l))",
		},
		Conclusion: "complex_form_on(M, p + q, chern_matrix_product(M, r, p, q, U, W, i, j))",
	},
		"Below r the entry is a finite complex sum of complex wedges, whose real and "+
			"imaginary parts are sums and differences of real wedges of a p-form and a "+
			"q-form (WedgeForm, FormAdd); finite sums and negatives stay in the form module "+
			"(FormModule, FormModulePointwise). At or beyond r the entry is the zero form."),
	Reading: "smooth_manifold_on(M) is load-bearing: at r = 0, or at an index " +
		"at or beyond r, the entry is the zero family and the form hypotheses are " +
		"vacuous, and only the manifold makes the zero family a (p+q)-form.",
})}

var CurvatureForm = curvatureFormThm{family.Add(registry.ProofEntry{
	Name: "CurvatureForm",
	Key:  "prop_d127ca86c3745a5b",
	Deps: []registry.EntryLike{
		MatrixProductForm,
		differential_form.FunctionForm,
		differential_form.ExteriorDerivativeForm,
		differential_form.FormAdd,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀i j:num.",
		Hypotheses: []string{"projection_connection(M, E, Γ)"},
		Conclusion: "complex_form_on(M, 2, projection_curvature(M, E, Γ, i, j))",
	},
		"Degree bookkeeping on the three terms of the curvature. The matrix entries of E.projection are "+
			"complex zero-forms (FunctionForm on their smooth real and imaginary parts), their differentials "+
			"and those of Γ raise the degree by one (ExteriorDerivativeForm), and MatrixProductForm gives "+
			"degree 0 + 2, 2 + 0 and 1 + 1 to the products; FormAdd sums the three complex two-forms."),
})}

var ChernClosed = chernClosedThm{family.Add(registry.ProofEntry{
	Name: "ChernClosed",
	Key:  "prop_5f2fc35371cd596b",
	Deps: []registry.EntryLike{CurvatureForm, MatrixProductForm},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀k:num.",
		Hypotheses: []string{"projection_connection(M, E, Γ)"},
		Conclusion: "manifold_form_on(M, 2 * k, chern_character_form(M, E, Γ, k)) ∧ " +
			"manifold_exterior_derivative(M, 2 * k, chern_character_form(M, E, Γ, k)) = " +
			"(λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). &0)",
	},
		"By induction on k, MatrixProductForm applied to the normalized curvature (CurvatureForm) "+
			"makes every curvature power a matrix of complex 2k-forms, so the real part of its trace "+
			"over k! is a 2k-form. The Bianchi identity and the graded cyclic trace close it."),
})}

var ChernCharacterIn = chernCharacterInThm{family.Add(registry.ProofEntry{
	Name: "ChernCharacterIn",
	Key:  "prop_15522a0f03522627",
	Deps: []registry.EntryLike{
		ChernCharacterDef,
		GrassmannConnection,
		ChernClosed,
		de_rham.Complex,
		de_rham.CocycleClosedForm,
		cochain_complex.CocycleOwnClass,
		cochain_complex.CohomologyClassCarrier,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀k:num.",
		Hypotheses: []string{"smooth_projection_bundle(M, E)"},
		Conclusion: "chern_character(M, E, k) ∈ de_rham_cohomology_module(M, 2 * k).carrier",
	},
		"Apply ChernClosed to the Grassmann connection used in ChernCharacterDef. The resulting "+
			"closed form is a degree-2k cocycle, so its coset belongs to the cohomology module."),
})}

var ChernConnectionIndependent = chernConnectionIndependentThm{family.Add(registry.ProofEntry{
	Name: "ChernConnectionIndependent",
	Key:  "prop_b29286ae6853ace7",
	Deps: []registry.EntryLike{ChernClosed, GrassmannConnection},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀k:num.",
		Hypotheses: []string{"projection_connection(M, E, Γ)"},
		Conclusion: "de_rham_class(M, 2 * k, chern_character_form(M, E, Γ, k)) = chern_character(M, E, k)",
	},
		"Interpolate connections linearly on the interval and integrate the transgression "+
			"form. The resulting exact difference identifies the component classes."),
})}

var ToddClosed = toddClosedThm{family.Add(registry.ProofEntry{
	Name: "ToddClosed",
	Key:  "prop_5a99bfcfcc1d49d9",
	Deps: []registry.EntryLike{CurvatureForm, ChernClosed, ToddRecurrence},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀k:num.",
		Hypotheses: []string{"projection_connection(M, E, Γ)"},
		Conclusion: "manifold_form_on(M, 2 * k, todd_form(M, E, Γ, k)) ∧ " +
			"manifold_exterior_derivative(M, 2 * k, todd_form(M, E, Γ, k)) = " +
			"(λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). &0)",
	},
		"The Bianchi identity and graded cyclic trace close every Chern "+
			"component; finite sums and wedges close every Todd component."),
})}

var ToddConnectionIndependent = toddConnectionIndependentThm{family.Add(registry.ProofEntry{
	Name: "ToddConnectionIndependent",
	Key:  "prop_2fc53c3da4aa86",
	Deps: []registry.EntryLike{ToddClosed, GrassmannConnection},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀k:num.",
		Hypotheses: []string{"projection_connection(M, E, Γ)"},
		Conclusion: "de_rham_class(M, 2 * k, todd_form(M, E, Γ, k)) = todd_class(M, E, k)",
	},
		"Interpolate connections linearly on the interval and integrate the transgression "+
			"form. The resulting exact difference identifies the component classes."),
})}

var ToddSeries = toddSeriesThm{family.Add(registry.ProofEntry{
	Name: "ToddSeries",
	Key:  "prop_c30aa02a4d26ab17",
	Deps: []registry.EntryLike{
		well_founded.NatRecursion,
		formal_series.FormalExpOfCounts,
		real_field.FieldOn,
		real_field.RealCharacteristicZero,
	},
	Build: family.Card(
		"∀k:num. "+
			"    real_sum({j:num | j ≤ k}, "+
			"        λj:num. "+
			"            todd_coefficient(j) * real_pow(-&1, k - j) / real_of_num(factorial(suc(k - j)))) = "+
			"    COND(k = 0, &1, &0) ∧ "+
			"    todd_log_coefficient(0) = &0 ∧ "+
			"    formal_exp_zero(real_ring, todd_log_coefficient) = todd_coefficient",
		"The denominator series has constant coefficient one, so NatRecursion solves each coefficient "+
			"of its inverse from the earlier ones. With a = todd_coefficient, NatRecursion also solves "+
			"m(n) = n·a(n) − Σ_{0<i<n} m(i)·a(n − i), which gives series_recurrence(real_ring, a, m); the "+
			"filler may promote this existence of counts for a series with constant coefficient one to "+
			"formal_series. FormalExpOfCounts, read at real_field.FieldOn with RealCharacteristicZero, "+
			"then makes λn. COND(n = 0, 0, m(n)/n) a zero-constant exponent of a."),
})}

var ChernIsomorphism = chernIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "ChernIsomorphism",
	Key:  "prop_f082d0970270dde3",
	Deps: []registry.EntryLike{
		ChernConnectionIndependent,
		MatrixProductForm,
		smooth_projection_bundle.SmoothNormalizedInverse,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E F:projection_bundle_ops(A). ∀k:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"smooth_projection_bundle(M, F)",
			"projection_isomorphic(M.topology, E, F)",
		},
		Conclusion: "chern_character(M, E, k) = chern_character(M, F, k)",
	},
		"Smooth the continuous isomorphism u from E to F into a smooth invertible one; its "+
			"normalized inverse v is smooth by SmoothNormalizedInverse in each chart. The Grassmann "+
			"connection of E carried through u and v is a projected connection on F (MatrixProductForm) "+
			"whose curvature is u Ω v for E's curvature Ω, so the graded cyclic trace gives it E's "+
			"Chern character forms, and ChernConnectionIndependent identifies the classes."),
})}

var ChernDirectSum = chernDirectSumThm{family.Add(registry.ProofEntry{
	Name: "ChernDirectSum",
	Key:  "prop_73ff24400c98baf6",
	Deps: []registry.EntryLike{ChernCharacterIn, ChernConnectionIndependent},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E F:projection_bundle_ops(A). ∀k:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"smooth_projection_bundle(M, F)",
		},
		Conclusion: "chern_character(M, projection_sum(E, F), k) = " +
			"de_rham_cohomology_module(M, 2 * k).add(chern_character(M, E, k), chern_character(M, F, k))",
	},
		"Block diagonal connections split the trace, making the "+
			"Chern-character components additive under direct sum."),
})}

var ToddDirectSum = toddDirectSumThm{family.Add(registry.ProofEntry{
	Name: "ToddDirectSum",
	Key:  "prop_42a1619e9ce5f5ea",
	Deps: []registry.EntryLike{ToddConnectionIndependent},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E F:projection_bundle_ops(A). ∀k:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"smooth_projection_bundle(M, F)",
		},
		Conclusion: "todd_class(M, projection_sum(E, F), k) = " +
			"de_rham_class(M, " +
			"    2 * k, " +
			"    module_sum(manifold_form_module(M, 0).add, " +
			"        manifold_form_module(M, 0).zero, " +
			"        {j:num | j ≤ k}, " +
			"        λj:num. " +
			"            manifold_form_wedge(M, " +
			"                2 * j, " +
			"                2 * (k - j), " +
			"                todd_form(M, " +
			"                    E, " +
			"                    (λi:num. " +
			"                    λj:num. " +
			"                    λc:prod(set(A), A → num → real). " +
			"                    λy:(num → real). " +
			"                    λV:(num → num → real). " +
			"                        complex_of_real(&0)), " +
			"                    j), " +
			"                todd_form(M, " +
			"                    F, " +
			"                    (λi:num. " +
			"                    λj:num. " +
			"                    λc:prod(set(A), A → num → real). " +
			"                    λy:(num → real). " +
			"                    λV:(num → num → real). " +
			"                        complex_of_real(&0)), " +
			"                    k - j))))",
	},
		"Block diagonal connections split the trace. Exponentiating the "+
			"additive logarithmic characteristic form makes Todd multiplicative."),
})}

var ChernNaturality = chernNaturalityThm{family.Add(registry.ProofEntry{
	Name: "ChernNaturality",
	Key:  "prop_41b817bc4288e323",
	Deps: []registry.EntryLike{ChernCharacterIn, ChernConnectionIndependent},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀E:projection_bundle_ops(B). " +
			"∀k:num.",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"smooth_projection_bundle(N, E)",
		},
		Conclusion: "chern_character(M, projection_pullback(M.topology, f, E), k) = " +
			"de_rham_pullback(M, N, 2 * k, f)(chern_character(N, E, k))",
	},
		"Pull back a projected connection and its curvature. Exterior pullback commutes "+
			"with finite matrix products, traces and the characteristic recurrence; "+
			"connection independence removes the selected Grassmann representatives."),
})}

var ToddNaturality = toddNaturalityThm{family.Add(registry.ProofEntry{
	Name: "ToddNaturality",
	Key:  "prop_a4e3a43fee605645",
	Deps: []registry.EntryLike{ToddConnectionIndependent},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀E:projection_bundle_ops(B). " +
			"∀k:num.",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"smooth_projection_bundle(N, E)",
		},
		Conclusion: "todd_class(M, projection_pullback(M.topology, f, E), k) = " +
			"de_rham_pullback(M, N, 2 * k, f)(todd_class(N, E, k))",
	},
		"Pull back a projected connection and its curvature. Exterior pullback commutes "+
			"with finite matrix products, traces and the characteristic recurrence; "+
			"connection independence removes the selected Grassmann representatives."),
})}

var ToddIsomorphism = toddIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "ToddIsomorphism",
	Key:  "prop_198b802b6c446fa8",
	Deps: []registry.EntryLike{
		ToddConnectionIndependent,
		ToddRecurrence,
		MatrixProductForm,
		smooth_projection_bundle.SmoothNormalizedInverse,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E F:projection_bundle_ops(A). ∀k:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"smooth_projection_bundle(M, F)",
			"projection_isomorphic(M.topology, E, F)",
		},
		Conclusion: "todd_class(M, E, k) = todd_class(M, F, k)",
	},
		"Smooth the continuous isomorphism u from E to F into a smooth invertible one; its "+
			"normalized inverse v is smooth by SmoothNormalizedInverse in each chart. The Grassmann "+
			"connection of E carried through u and v is a projected connection on F "+
			"(MatrixProductForm) with E's Chern character forms, so the recurrence (ToddRecurrence) "+
			"gives it E's Todd forms, and ToddConnectionIndependent identifies the classes."),
})}

var ToddTrivial = toddTrivialThm{family.Add(registry.ProofEntry{
	Name: "ToddTrivial",
	Key:  "prop_4601e2de480b6495",
	Deps: []registry.EntryLike{ToddRecurrence},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀r k:num.",
		Conclusion: "todd_class(M, projection_trivial(M.topology, r), k) = " +
			"COND(k = 0, de_rham_class(M, 0, manifold_form_unit(M)), de_rham_cohomology_module(M, 2 * k).zero)",
	},
		"The trivial projection is constant on the carrier, so the Grassmann curvature "+
			"vanishes and every positive-degree Chern character form is zero. The recurrence "+
			"then makes every positive Todd form zero, and the degree-zero Todd form is the unit."),
})}

var ChernTensor = chernTensorThm{family.Add(registry.ProofEntry{
	Name: "ChernTensor",
	Key:  "prop_827c03345c5e76fc",
	Reading: "The identity is in cohomology. For arbitrary complex " +
		"connections the real parts of their Chern character forms need not " +
		"multiply pointwise; unitary representatives give the class identity.",
	Deps: []registry.EntryLike{ChernCharacterIn, ChernConnectionIndependent},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E F:projection_bundle_ops(A). ∀k:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"smooth_projection_bundle(M, F)",
		},
		Conclusion: "chern_character(M, projection_tensor(E, F), k) = " +
			"module_sum(de_rham_cohomology_module(M, 2 * k).add, " +
			"    de_rham_cohomology_module(M, 2 * k).zero, " +
			"    {j:num | j ≤ k}, " +
			"    λj:num. " +
			"        de_rham_wedge(M, " +
			"            2 * j, " +
			"            2 * (k - j), " +
			"            chern_character(M, E, j), " +
			"            chern_character(M, F, k - j)))",
	},
		"Use unitary tensor-product connections, whose commuting curvature factors "+
			"exponentiate separately. Their real characteristic classes multiply; "+
			"connection independence permits the displayed Grassmann choices."),
})}
