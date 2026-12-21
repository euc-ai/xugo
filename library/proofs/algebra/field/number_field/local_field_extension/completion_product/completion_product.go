// completion_product.go — the product of the completions above P as a module over the
// completion at P. The completion at a prime W above P has dimension e·f over it through the
// lift; their product has dimension [E:F] by the degree sum; and the images of a basis of E
// over F, padded by zero off the primes above P, form a basis of that product. Beside them, an
// extension of number fields F ⊆ E is an extension of fields with a basis of [E:F] elements,
// and the local trace and norm of an element of a completion at W are the trace and the
// determinant of multiplication by it over the completion at P.

package completion_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/indexed_product_map"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// CompletionFactorDim — the completion at a prime W above P, a module over the completion at P
// through the lift, is finite-dimensional of dimension e(W/P)·f(W/P): it has that degree over
// the image of the lift, and the lift, a homomorphism of fields, is one to one.
var CompletionFactorDim = completionFactorDimThm{family.Add(registry.ProofEntry{
	Name: "CompletionFactorDim",
	Key:  "prop_7edcceb43e80e732",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "finite_dimensional(field_ring(adic_field(F, P)), «factor») ∧ " +
			"module_dim(field_ring(adic_field(F, P)), «factor») = nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)",
		Abbrev: Abbrev{
			{Name: "factor", Text: "scalar_restriction(adic_lift(F, E, P, W), " +
				"    regular_module(field_ring(adic_field(E, W))))"},
		},
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			extension, prime, above Fact,
		) {
			lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			lift := a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")
			lowerRing := a.Term("field_ring(adic_field(F, P))")
			upperRing := a.Term("field_ring(adic_field(E, W))")
			regular := a.Term("regular_module(field_ring(adic_field(E, W)))")
			extensionMap := a.Have(
				"the lift makes the completion at W a finite extension of the completion at P",
				"trace_base_map(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W))",
				By(extension, prime, above, At(local_field_extension.CompletionDegree, F, E, P, W)),
			)
			fields := a.Have(
				"both completions are fields and the lift is a ring homomorphism",
				"field_on(adic_field(F, P)) ∧ "+
					"field_on(adic_field(E, W)) ∧ "+
					"ring_homomorphism(field_ring(adic_field(F, P)), "+
					"    field_ring(adic_field(E, W)), "+
					"    adic_lift(F, E, P, W))",
				By(
					extensionMap,
					At(
						separable_trace_norm.TraceBaseMapDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lower,
						upper,
						lift)),
			)
			lowerCarrier := a.Have(
				"the ring of the completion at P has the field's carrier",
				"field_ring(adic_field(F, P)).carrier = adic_field(F, P).carrier",
				Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef)),
				Basic(),
			)
			injective := a.Have(
				"a homomorphism of fields is one to one",
				"injective_on(field_ring(adic_field(F, P)).carrier, adic_lift(F, E, P, W))",
				By(
					lowerCarrier,
					fields,
					At(
						ring_homomorphism.FieldHomomorphismInjective.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lower,
						upper,
						lift)),
			)
			wholeRegular := a.Have(
				"the completion at W restricted to its own carrier is its regular module",
				"restrict_module(regular_module(field_ring(adic_field(E, W))), adic_field(E, W).carrier) = "+
					"regular_module(field_ring(adic_field(E, W)))",
				Simp(
					Fwd(module_record.RestrictModuleDef),
					Fwd(module_record.RegularModuleDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingCarrierDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModNegDef),
					Fwd(module_record.ModSmulDef)),
				Basic(),
			)
			liftedBase := a.Have(
				"the lifted base is the image of the lift",
				"adic_base(F, E, P, W) = image(adic_lift(F, E, P, W), field_ring(adic_field(F, P)).carrier)",
				By(lowerCarrier, At(local_field_extension.AdicBaseDef, F, E, P, W)),
			)
			degree := a.Have(
				"the completion at W has degree e·f over the lifted base",
				"finite_extension(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier) ∧ "+
					"extension_degree(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier) = "+
					"nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)",
				By(extension, prime, above, At(local_field_extension.AdicExtensionDegree, F, E, P, W)),
			)
			overImage := a.Have(
				"so it is a module of dimension e·f over the image of the lift",
				"finite_dimensional(restrict_ring(field_ring(adic_field(E, W)), "+
					"        image(adic_lift(F, E, P, W), field_ring(adic_field(F, P)).carrier)), "+
					"    regular_module(field_ring(adic_field(E, W)))) ∧ "+
					"module_dim(restrict_ring(field_ring(adic_field(E, W)), "+
					"        image(adic_lift(F, E, P, W), field_ring(adic_field(F, P)).carrier)), "+
					"    regular_module(field_ring(adic_field(E, W)))) = "+
					"nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)",
				By(
					liftedBase,
					wholeRegular,
					degree,
					At(
						field_extension.FiniteExtensionDef.Inst[Complex](),
						upper,
						a.TermAs[Set[Complex]]("adic_base(F, E, P, W)"),
						a.TermAs[Set[Complex]]("adic_field(E, W).carrier")),
					At(
						field_extension.ExtensionDegreeDef.Inst[Complex](),
						upper,
						a.TermAs[Set[Complex]]("adic_base(F, E, P, W)"),
						a.TermAs[Set[Complex]]("adic_field(E, W).carrier"))),
			)
			a.Show(
				"restricting scalars along the one-to-one lift keeps finite dimension and the dimension",
				SplitConj(
					Case(
						"finite dimension passes from the image of the lift to the completion at P",
						By(
							injective,
							overImage,
							fields,
							At(
								a.Ctx().AtTypeVars(
									a.Ctx().Dep(indexed_product_map.ScalarRestrictionFiniteDimensional),
									TypeBinder.BindA[Complex](),
									TypeBinder.BindC[Complex](),
									TypeBinder.BindD[Complex]()),
								lowerRing,
								upperRing,
								lift,
								regular)),
					),
					Case(
						"and so does the dimension",
						By(
							injective,
							overImage,
							fields,
							At(
								module_dimension.ScalarRestrictionDim.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindC[Complex](), TypeBinder.BindD[Complex]()),
								lowerRing,
								upperRing,
								lift,
								regular)),
					),
				),
			)
		}),
})}

// CompletionProductDim — the product of the completions above P is a module over the
// completion at P of dimension [E:F]: there are finitely many primes above P, the completion
// at each has dimension e·f, and these add up to [E:F].
var CompletionProductDim = completionProductDimThm{family.Add(registry.ProofEntry{
	Name: "CompletionProductDim",
	Key:  "prop_cec26f4575e42297",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
		},
		Conclusion: "finite(nf_fibre(F, E, P)) ∧ " +
			"module_on(field_ring(adic_field(F, P)), «product») ∧ " +
			"finite_dimensional(field_ring(adic_field(F, P)), «product») ∧ " +
			"module_dim(field_ring(adic_field(F, P)), «product») = extension_degree(E, F.carrier, E.carrier)",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λW:set(complex). " +
				"    scalar_restriction(adic_lift(F, E, P, W), regular_module(field_ring(adic_field(E, W))))"},
			{Name: "product", Text: "indexed_product_module(nf_fibre(F, E, P), «factors»)"},
		},
	},
		func(a *Argument, F, E *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], extension, prime Fact) {
			lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			lowerRing := a.Term("field_ring(adic_field(F, P))")
			fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
			degreeSum := a.Have(
				"finitely many primes lie above P, and their e·f add up to [E:F]",
				"finite(nf_fibre(F, E, P)) ∧ "+
					"Σ_{W∈nf_fibre(F, E, P)} nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W) = "+
					"extension_degree(E, F.carrier, E.carrier)",
				By(extension, prime, relative_primes.RelativeDegreeSum.At(F, E, P)),
			)
			host := a.Have(
				"F is a number field",
				"nf_host(F)",
				By(extension, At(number_field_places.NfExtensionDef, F, E)),
			)
			lowerField := a.Have(
				"the completion at P is a field",
				"field_on(adic_field(F, P))",
				By(
					host,
					prime,
					At(local_fields.AdicModelChosen, F, P),
					At(
						local_fields.AdicModelDef,
						F,
						P,
						lower,
						a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
						a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"))),
			)
			lowerScalars := a.Have(
				"so its ring is commutative and inverts its nonzero elements",
				"comm_ring_on(field_ring(adic_field(F, P))) ∧ "+
					"ring_subfield(field_ring(adic_field(F, P)), "+
					"    adic_field(F, P).inv, "+
					"    field_ring(adic_field(F, P)).carrier)",
				By(
					lowerField,
					At(field.RingOn.Inst[Complex](), lower),
					At(field.FieldRingSubfield.Inst[Complex](), lower)),
			)
			factors := a.Have(
				"the completion at each prime above P is a module over the completion at P, of dimension e·f",
				Statement{
					Binders: "∀W:set(complex).",
					Hypotheses: []string{
						"W ∈ nf_fibre(F, E, P)",
					},
					Conclusion: "module_on(field_ring(adic_field(F, P)), «factors»(W)) ∧ " +
						"finite_dimensional(field_ring(adic_field(F, P)), «factors»(W)) ∧ " +
						"module_dim(field_ring(adic_field(F, P)), «factors»(W)) = " +
						"nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)",
				},
				Derive(func(b *Argument) {
					W := b.FixAs[Set[Complex]]("W")
					above := b.Assume()
					upper := b.TermAs[FieldOps[Complex]]("adic_field(E, W)")
					lift := b.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")
					extensionMap := b.Have(
						"the lift makes the completion at W an extension of the completion at P",
						"trace_base_map(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W))",
						By(above, extension, prime, At(local_field_extension.CompletionDegree, F, E, P, W)),
					)
					upperField := b.Have(
						"the completion at W is a field and the lift a ring homomorphism",
						"field_on(adic_field(E, W)) ∧ "+
							"ring_homomorphism(field_ring(adic_field(F, P)), "+
							"    field_ring(adic_field(E, W)), "+
							"    adic_lift(F, E, P, W))",
						By(
							extensionMap,
							At(
								separable_trace_norm.TraceBaseMapDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								lower,
								upper,
								lift)),
					)
					regular := b.Have(
						"the completion at W is a module over itself",
						"module_on(field_ring(adic_field(E, W)), regular_module(field_ring(adic_field(E, W))))",
						By(
							upperField,
							At(field.RingOn.Inst[Complex](), upper),
							At(module.RegularModuleOn.Inst[Complex](), b.Term("field_ring(adic_field(E, W))"))),
					)
					restricted := b.Have(
						"so it is a module over the completion at P through the lift",
						"module_on(field_ring(adic_field(F, P)), «factors»(W))",
						By(
							regular,
							upperField,
							At(
								hom_module.RestrictScalarsModuleOn.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindC[Complex](), TypeBinder.BindD[Complex]()),
								lowerRing,
								b.Term("field_ring(adic_field(E, W))"),
								lift,
								b.Term("regular_module(field_ring(adic_field(E, W)))"))),
					)
					b.Show(
						"its dimension is e·f",
						By(restricted, above, extension, prime, At(CompletionFactorDim, F, E, P, W)),
					)
				}),
			)
			productModule := a.Have(
				"so the product over the primes above P is a module over the completion at P",
				"module_on(field_ring(adic_field(F, P)), «product»)",
				By(
					factors,
					lowerScalars,
					At(
						function_module.IndexedProductModule.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindI[Set[Complex]]()),
						lowerRing,
						fibre,
						a.Term("«factors»"))),
			)
			productDim := a.Have(
				"of finite dimension, the sum of the dimensions of its factors",
				"finite_dimensional(field_ring(adic_field(F, P)), «product») ∧ "+
					"module_dim(field_ring(adic_field(F, P)), «product») = "+
					"Σ_{W∈nf_fibre(F, E, P)} module_dim(field_ring(adic_field(F, P)), «factors»(W))",
				By(
					degreeSum,
					factors,
					lowerScalars,
					At(
						a.Ctx().AtTypeVars(
							a.Ctx().Dep(indexed_product_map.DimIndexedProduct),
							TypeBinder.BindA[Complex](),
							TypeBinder.BindB[Complex](),
							TypeBinder.BindI[Set[Complex]]()),
						lowerRing,
						a.TermAs[Fun[Complex, Complex]]("adic_field(F, P).inv"),
						a.Term("«factors»"),
						fibre)),
			)
			sameSums := a.Have(
				"which is the sum of the e·f",
				"Σ_{W∈nf_fibre(F, E, P)} module_dim(field_ring(adic_field(F, P)), «factors»(W)) = "+
					"Σ_{W∈nf_fibre(F, E, P)} nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)",
				By(
					factors,
					At(
						nat_sum.Congruence.Inst[Set[Complex]](),
						fibre,
						a.TermAs[Fun[Set[Complex], Nat]](
							"λW:set(complex). module_dim(field_ring(adic_field(F, P)), «factors»(W))"),
						a.TermAs[Fun[Set[Complex], Nat]]("λW:set(complex). nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)"))),
			)
			a.Show(
				"that is, [E:F]",
				By(degreeSum, sameSums, productModule, productDim),
			)
		}),
})}

// CompletionProductBasis — the images of a basis e of E over F in the completions above P,
// padded by zero off the primes above P, form a basis of the product of those completions over
// the completion at P: every tuple of the product has simultaneous coordinates in the padded
// images, so they span it, and there are [E:F] of them, its dimension.
var CompletionProductBasis = completionProductBasisThm{family.Add(registry.ProofEntry{
	Name: "CompletionProductBasis",
	Key:  "prop_33772e1c00621329",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀e:(num → complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"indexed_module_basis(restrict_ring(field_ring(E), F.carrier), " +
				"    regular_module(field_ring(E)), " +
				"    extension_degree(E, F.carrier, E.carrier), " +
				"    e)",
		},
		Conclusion: "indexed_module_basis(field_ring(adic_field(F, P)), " +
			"    «product», " +
			"    extension_degree(E, F.carrier, E.carrier), " +
			"    «padded»)",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λW:set(complex). " +
				"    scalar_restriction(adic_lift(F, E, P, W), regular_module(field_ring(adic_field(E, W))))"},
			{Name: "product", Text: "indexed_product_module(nf_fibre(F, E, P), «factors»)"},
			{Name: "padded", Text: "λi:num. λW:set(complex). " +
				"    COND(W ∈ nf_fibre(F, E, P), adic_map(E, W, e(i)), adic_field(E, W).zero)"},
		},
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			e *Arrow[Nat, Complex],
			extension, prime, basis Fact,
		) {
			lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			lowerRing := a.Term("field_ring(adic_field(F, P))")
			fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
			degree := a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)")
			product := a.Term("«product»")
			padded := a.TermAs[Fun2[Nat, Set[Complex], Complex]]("«padded»")
			paddedSet := a.TermAs[Set[Fun[Set[Complex], Complex]]](
				"image(«padded», {i:num | i < extension_degree(E, F.carrier, E.carrier)})")
			zeros := a.TermAs[Fun[Set[Complex], Complex]]("λW:set(complex). adic_field(E, W).zero")
			carriers := a.TermAs[Fun2[Set[Complex], Complex, Bool]]("λW:set(complex). adic_field(E, W).carrier")
			productCarrier := a.Have(
				"the product is the set of tuples in the completions above P that vanish off them",
				"«product».carrier = "+
					"indexed_functions(nf_fibre(F, E, P), "+
					"    λW:set(complex). adic_field(E, W).zero, "+
					"    λW:set(complex). adic_field(E, W).carrier)",
				Simp(
					Fwd(function_module.IndexedProductModuleDef),
					Fwd(module_record.ScalarRestrictionDef),
					Fwd(module_record.RegularModuleDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.ModCarrierDef)),
				Basic(),
			)
			fieldCarriers := a.Have(
				"the rings of the completion at P and of E have the fields' carriers",
				"field_ring(adic_field(F, P)).carrier = adic_field(F, P).carrier ∧ "+
					"regular_module(field_ring(E)).carrier = E.carrier",
				Simp(
					Fwd(module_record.RegularModuleDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.ModCarrierDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]())),
					Fwd(module_record.RingCarrierDef)),
				Basic(),
			)
			hosts := a.Have(
				"F and E are number fields",
				"nf_host(F) ∧ nf_host(E)",
				By(extension, At(number_field_places.NfExtensionDef, F, E)),
			)
			lowerScalars := a.Have(
				"the completion at P is a field, the scalars of the product",
				"comm_ring_on(field_ring(adic_field(F, P))) ∧ "+
					"ring_subfield(field_ring(adic_field(F, P)), "+
					"    adic_field(F, P).inv, "+
					"    field_ring(adic_field(F, P)).carrier)",
				By(
					hosts,
					prime,
					At(local_fields.AdicModelChosen, F, P),
					At(
						local_fields.AdicModelDef,
						F,
						P,
						lower,
						a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
						a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)")),
					At(field.RingOn.Inst[Complex](), lower),
					At(field.FieldRingSubfield.Inst[Complex](), lower)),
			)
			productModule := a.Have(
				"the product is a module of dimension [E:F] over the completion at P",
				"module_on(field_ring(adic_field(F, P)), «product») ∧ "+
					"module_dim(field_ring(adic_field(F, P)), «product») = extension_degree(E, F.carrier, E.carrier)",
				By(extension, prime, At(CompletionProductDim, F, E, P)),
			)
			embeddings := a.Have(
				"at each prime W above P the lift and the completion map of E are ring homomorphisms",
				Statement{
					Binders: "∀W:set(complex).",
					Hypotheses: []string{
						"W ∈ nf_fibre(F, E, P)",
					},
					Conclusion: "ring_homomorphism(field_ring(adic_field(F, P)), " +
						"    field_ring(adic_field(E, W)), " +
						"    adic_lift(F, E, P, W)) ∧ " +
						"ring_homomorphism(field_ring(E), field_ring(adic_field(E, W)), adic_map(E, W))",
				},
				Derive(func(b *Argument) {
					W := b.FixAs[Set[Complex]]("W")
					above := b.Assume()
					upperPrime := b.Have(
						"W is a prime of E",
						"nf_prime(E, W)",
						BySets(above, At(number_field_places.NfFibreDef, F, E, P)),
					)
					b.Show(
						"the completion map of the chosen model and the chosen lift are ring homomorphisms",
						By(
							upperPrime,
							above,
							hosts,
							extension,
							prime,
							At(local_fields.AdicModelChosen, E, W),
							At(
								local_fields.AdicModelDef,
								E,
								W,
								b.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
								b.TermAs[Fun[Complex, Int]]("adic_order(E, W)"),
								b.TermAs[Fun[Complex, Complex]]("adic_map(E, W)")),
							At(local_field_extension.AdicLiftChosen, F, E, P, W)),
					)
				}),
			)
			imageInCompletion := a.Have(
				"the image of a basis vector lies in each completion above P",
				Statement{
					Binders: "∀i:num. ∀W:set(complex).",
					Hypotheses: []string{
						"i < extension_degree(E, F.carrier, E.carrier)",
						"W ∈ nf_fibre(F, E, P)",
					},
					Conclusion: "adic_map(E, W, e(i)) ∈ adic_field(E, W).carrier",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.FixAs[Set[Complex]]("W")
					indexAndPrime := b.Assume()
					inE := b.Have(
						"e(i) lies in E",
						"e(i) ∈ regular_module(field_ring(E)).carrier",
						By(
							indexAndPrime,
							basis,
							At(
								linear_independence.IndexedBasisInCarrier.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								b.Term("restrict_ring(field_ring(E), F.carrier)"),
								b.Term("regular_module(field_ring(E))"),
								degree,
								e,
								i)),
					)
					upperCarriers := b.Have(
						"the rings of the completion at W and of E have the fields' carriers",
						"field_ring(adic_field(E, W)).carrier = adic_field(E, W).carrier ∧ "+
							"field_ring(E).carrier = E.carrier",
						Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef)),
						Basic(),
					)
					embedding := b.Have(
						"the completion map of E at W is a ring homomorphism",
						"ring_homomorphism(field_ring(E), field_ring(adic_field(E, W)), adic_map(E, W))",
						By(embeddings, indexAndPrime),
					)
					b.Show(
						"a ring homomorphism maps E into the completion",
						By(
							inE,
							upperCarriers,
							fieldCarriers,
							At(ring_homomorphism.MapIn.Read(embedding), b.TermAs[Complex]("e(i)"))),
					)
				}),
			)
			paddedInProduct := a.Have(
				"each padded image lies in the product",
				"∀i:num. i < extension_degree(E, F.carrier, E.carrier) ⇒ «padded»(i) ∈ «product».carrier",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					index := b.Assume()
					images := b.TermAs[Fun[Set[Complex], Complex]]("λW:set(complex). adic_map(E, W, e(i))")
					b.Show(
						"it is the tuple of images of e(i) overridden by zero off the primes above P",
						By(
							imageInCompletion,
							index,
							productCarrier,
							At(
								indexed_functions.OverrideIndexedFunctions.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindI[Set[Complex]]()),
								fibre,
								images,
								zeros,
								carriers),
							At(
								functions.OverrideOnDef.Inst(TypeBinder.BindA[Set[Complex]](), TypeBinder.BindB[Complex]()),
								fibre,
								images,
								zeros)),
					)
				}),
			)
			unpadded := a.Have(
				"at a prime above P a combination of the padded images is that of the images of the basis",
				Statement{
					Binders: "∀c:(num → complex). ∀W:set(complex).",
					Hypotheses: []string{
						"W ∈ nf_fibre(F, E, P)",
					},
					Conclusion: "module_sum(adic_field(E, W).add, " +
						"    adic_field(E, W).zero, " +
						"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
						"    λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, e(i)))) = " +
						"module_sum(adic_field(E, W).add, " +
						"    adic_field(E, W).zero, " +
						"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
						"    λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), «padded»(i, W)))",
				},
				Derive(func(b *Argument) {
					b.Fix("c")
					b.FixAs[Set[Complex]]("W")
					above := b.Assume()
					b.Show(
						"the padding is the image of the basis vector at a prime above P",
						Simp(Fwd(above)),
						Basic(),
					)
				}),
			)
			everyTupleInSpan := a.Have(
				"every tuple of the product lies in the span of the padded images",
				Statement{
					Binders: "∀y:(set(complex) → complex).",
					Hypotheses: []string{
						"y ∈ «product».carrier",
					},
					Conclusion: "y ∈ " +
						"module_span(field_ring(adic_field(F, P)), " +
						"    «product», " +
						"    image(«padded», {i:num | i < extension_degree(E, F.carrier, E.carrier)}))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Set[Complex], Complex]]("y")
					tuple := b.Assume()
					coordinates := b.Have(
						"each coordinate y(W) lies in the completion at W",
						"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ y(W) ∈ adic_field(E, W).carrier",
						By(
							productCarrier,
							tuple,
							Where(indexed_functions.IndexedFunctionsCoordinate, "J", fibre).
								Where("z", zeros).
								Where("X", carriers).
								Where("f", y)),
					)
					c, expansion := b.ObtainAs[Fun[Nat, Complex]](
						"the tuple has simultaneous coordinates c in the completion at P",
						"∃c:(num → complex). "+
							"    (∀i:num. i < extension_degree(E, F.carrier, E.carrier) ⇒ c(i) ∈ adic_field(F, P).carrier) ∧ "+
							"    (∀W:set(complex). "+
							"        W ∈ nf_fibre(F, E, P) ⇒ "+
							"        y(W) = "+
							"        module_sum(adic_field(E, W).add, "+
							"            adic_field(E, W).zero, "+
							"            {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
							"            λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, e(i)))))",
						By(coordinates, extension, prime, basis, At(SimultaneousCompletionCoordinates, F, E, P, e, y)),
					)
					paddedExpansion := b.Have(
						"so at each prime above P, y is the combination of the padded images with coefficients c",
						Statement{
							Binders: "∀W:set(complex).",
							Hypotheses: []string{
								"W ∈ nf_fibre(F, E, P)",
							},
							Conclusion: "y(W) = " +
								"module_sum(adic_field(E, W).add, " +
								"    adic_field(E, W).zero, " +
								"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
								"    λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), «padded»(i, W)))",
						},
						Derive(func(d *Argument) {
							d.FixAs[Set[Complex]]("W")
							above := d.Assume()
							d.Show(
								"the padding changes no term at W",
								By(unpadded, above, expansion))
						}),
					)
					coefficients := b.Have(
						"some coefficients in the completion at P give y from the padded images",
						"∃c:(num → complex). "+
							"    (∀i:num. "+
							"        i < extension_degree(E, F.carrier, E.carrier) ⇒ "+
							"        c(i) ∈ field_ring(adic_field(F, P)).carrier) ∧ "+
							"    (∀W:set(complex). "+
							"        W ∈ nf_fibre(F, E, P) ⇒ "+
							"        y(W) = "+
							"        module_sum(adic_field(E, W).add, "+
							"            adic_field(E, W).zero, "+
							"            {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
							"            λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), «padded»(i, W))))",
						Witness(c),
						By(paddedExpansion, expansion, fieldCarriers),
					)
					inRingOperations := b.Have(
						"the same coefficients, read in the rings of the completions",
						"∃c:(num → complex). "+
							"    (∀i:num. "+
							"        i < extension_degree(E, F.carrier, E.carrier) ⇒ "+
							"        c(i) ∈ field_ring(adic_field(F, P)).carrier) ∧ "+
							"    (∀W:set(complex). "+
							"        W ∈ nf_fibre(F, E, P) ⇒ "+
							"        y(W) = "+
							"        module_sum(field_ring(adic_field(E, W)).add, "+
							"            field_ring(adic_field(E, W)).zero, "+
							"            {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
							"            λi:num. "+
							"                field_ring(adic_field(E, W)).mul(adic_lift(F, E, P, W, c(i)), «padded»(i, W))))",
						Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef)),
						By(coefficients),
					)
					b.Show(
						"coefficients in the completion at P that reproduce y put it in the span of the padded images",
						By(
							embeddings,
							paddedInProduct,
							inRingOperations,
							coefficients,
							tuple,
							lowerScalars,
							At(
								indexed_product_map.IndexedProductSpanCoordinates.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindI[Set[Complex]](), TypeBinder.BindB[Complex]()),
								lowerRing,
								fibre,
								b.Term("λW:set(complex). field_ring(adic_field(E, W))"),
								b.TermAs[Fun2[Set[Complex], Complex, Complex]]("λW:set(complex). adic_lift(F, E, P, W)"),
								degree,
								padded,
								y)),
					)
				}),
			)
			paddedSetInProduct := a.Have(
				"the padded images lie in the product",
				"image(«padded», {i:num | i < extension_degree(E, F.carrier, E.carrier)}) ⊆ «product».carrier",
				Simp(Fwd(set_image.ImageSubsetIff)),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					index := b.Assume()
					b.Show(
						"each padded image lies in the product",
						BySets(paddedInProduct, index))
				}),
			)
			spanInProduct := a.Have(
				"their span lies in the product, a submodule of itself",
				"module_span(field_ring(adic_field(F, P)), "+
					"    «product», "+
					"    image(«padded», {i:num | i < extension_degree(E, F.carrier, E.carrier)})) ⊆ "+
					"«product».carrier",
				By(
					paddedSetInProduct,
					productModule,
					At(
						submodule.SpanLeast.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Set[Complex], Complex]]()),
						lowerRing,
						product,
						paddedSet,
						a.TermAs[Set[Fun[Set[Complex], Complex]]]("«product».carrier")),
					submodule.CarrierSubmodule),
			)
			spans := a.Have(
				"so the padded images span the product",
				"module_span(field_ring(adic_field(F, P)), "+
					"    «product», "+
					"    image(«padded», {i:num | i < extension_degree(E, F.carrier, E.carrier)})) = "+
					"«product».carrier",
				BySets(everyTupleInSpan, spanInProduct),
			)
			a.Show(
				"[E:F] vectors spanning a module of dimension [E:F] form a basis",
				By(
					spans,
					lowerScalars,
					productModule,
					At(
						a.Ctx().AtTypeVars(
							a.Ctx().Dep(indexed_product_map.SpanningFullIndexedBasis),
							TypeBinder.BindA[Complex](),
							TypeBinder.BindB[Fun[Set[Complex], Complex]]()),
						lowerRing,
						product,
						a.TermAs[Fun[Complex, Complex]]("adic_field(F, P).inv"),
						degree,
						padded)),
			)
		}),
})}

// GlobalExtensionBasis — for number fields F ⊆ E, both are fields, F is a subfield of E whose
// ring is the ring of E restricted to F, and E has a basis of [E:F] elements over F: E is finite
// over the rationals, which lie in F, so finite over F.
var GlobalExtensionBasis = globalExtensionBasisThm{family.Add(registry.ProofEntry{
	Name: "GlobalExtensionBasis",
	Key:  "prop_198bc12ad6a3a14a",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
		},
		Conclusion: "nf_host(F) ∧ " +
			"nf_host(E) ∧ " +
			"F.carrier ⊆ E.carrier ∧ " +
			"field_on(F) ∧ " +
			"field_on(E) ∧ " +
			"subfield(E, F.carrier) ∧ " +
			"restrict_ring(field_ring(E), F.carrier) = field_ring(F) ∧ " +
			"(∃b:(num → complex). " +
			"    indexed_module_basis(restrict_ring(field_ring(E), F.carrier), " +
			"        regular_module(field_ring(E)), " +
			"        extension_degree(E, F.carrier, E.carrier), " +
			"        b))",
	},
		func(a *Argument, F, E *Expr[FieldOps[Complex]], extension Fact) {
			complexes := a.TermAs[FieldOps[Complex]]("complex_field_ops")
			carrierF := a.TermAs[Set[Complex]]("F.carrier")
			carrierE := a.TermAs[Set[Complex]]("E.carrier")
			hosts := a.Have(
				"F and E are number fields, F inside E",
				"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier",
				By(extension, At(number_field_places.NfExtensionDef, F, E)),
			)
			restrictions := a.Have(
				"each is ℂ restricted to its carrier",
				"F = restrict_field(complex_field_ops, F.carrier) ∧ "+
					"E = restrict_field(complex_field_ops, E.carrier)",
				By(hosts, At(number_field_places.NfHostDef, F), At(number_field_places.NfHostDef, E)),
			)
			overRationals := a.Have(
				"each is a field holding its rationals, and E is finite over its rationals",
				"field_on(F) ∧ "+
					"field_on(E) ∧ "+
					"subfield(F, rational_image(F)) ∧ "+
					"subfield(E, rational_image(E)) ∧ "+
					"finite_extension(E, rational_image(E), E.carrier)",
				By(
					hosts,
					At(number_field_places.NfHostDef, F),
					At(number_field_places.NfHostDef, E),
					At(number_field.NumberFieldFiniteOverRationals, F),
					At(number_field.NumberFieldFiniteOverRationals, E)),
			)
			inComplexes := a.Have(
				"so both carriers are subfields of ℂ",
				"subfield(complex_field_ops, F.carrier) ∧ subfield(complex_field_ops, E.carrier)",
				BySets(
					restrictions,
					overRationals,
					complex_field.FieldOn,
					At(field.SubfieldFieldOn.Inst[Complex](), complexes, carrierF),
					At(field.SubfieldFieldOn.Inst[Complex](), complexes, carrierE)),
			)
			subfields := a.Have(
				"F and E itself are subfields of E",
				"subfield(E, F.carrier) ∧ subfield(E, E.carrier)",
				By(
					Normalized,
					restrictions,
					inComplexes,
					hosts,
					complex_field.FieldOn,
					At(field.SubfieldRestrict.Inst[Complex](), complexes, carrierE, carrierF),
					At(field.SubfieldRestrict.Inst[Complex](), complexes, carrierE, carrierE),
					At(set_order.SubsetRefl.Inst[Complex](), carrierE),
				),
			)
			restrictedRing := a.Have(
				"the ring of E restricted to F is the ring of F",
				"restrict_ring(field_ring(E), F.carrier) = field_ring(F)",
				By(
					Normalized,
					restrictions,
					At(field.RestrictFieldRing.Inst[Complex](), complexes, carrierF),
					At(field.RestrictFieldRing.Inst[Complex](), complexes, carrierE),
					At(
						module_record.RestrictRingTwice.Inst[Complex](),
						a.Term("field_ring(complex_field_ops)"),
						carrierE,
						carrierF),
				),
			)
			wholeRegular := a.Have(
				"E restricted to its own carrier is its regular module",
				"restrict_module(regular_module(field_ring(E)), E.carrier) = regular_module(field_ring(E))",
				Simp(
					Fwd(module_record.RestrictModuleDef),
					Fwd(module_record.RegularModuleDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModNegDef),
					Fwd(module_record.ModSmulDef)),
				Basic(),
			)
			basisExists := a.Have(
				"a finite extension has a basis of as many elements as its degree",
				"∃b:(num → complex). "+
					"    indexed_module_basis(restrict_ring(field_ring(E), F.carrier), "+
					"        regular_module(field_ring(E)), "+
					"        extension_degree(E, F.carrier, E.carrier), "+
					"        b)",
				By(
					Normalized,
					wholeRegular,
					subfields,
					hosts,
					overRationals,
					extension,
					relative_primes.ExtensionFinite.At(F, E),
					At(field_extension.DegreeIndexedBasis.Inst[Complex](), E, carrierF, carrierE),
				),
			)
			a.Show(
				"so F ⊆ E are fields, the ring of E restricted to F is that of F, and E has a basis over F",
				By(basisExists, restrictedRing, subfields, hosts, overRationals),
			)
		}),
})}

// AdicTraceModuleTrace — the local trace of z at W is the trace of multiplication by z on the
// completion at W, as a module over the completion at P through the lift: a basis of it over
// the completion at P is one over the image of the lift, the lift being one to one, so the
// trace over the completion at P is carried by the lift to the field trace over that image.
var AdicTraceModuleTrace = adicTraceModuleTraceThm{family.Add(registry.ProofEntry{
	Name: "AdicTraceModuleTrace",
	Key:  "prop_e851e02af6dcbb9f",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀z:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"z ∈ adic_field(E, W).carrier",
		},
		Conclusion: "module_trace(field_ring(adic_field(F, P)), «factor», adic_field(E, W).mul(z)) = " +
			"adic_trace(F, E, P, W, z)",
		Abbrev: Abbrev{
			{Name: "factor", Text: "scalar_restriction(adic_lift(F, E, P, W), " +
				"    regular_module(field_ring(adic_field(E, W))))"},
			{Name: "imageRing", Text: "restrict_ring(field_ring(adic_field(E, W)), " +
				"    image(adic_lift(F, E, P, W), field_ring(adic_field(F, P)).carrier))"},
		},
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			z *Expr[Complex],
			extension, prime, above, zIn Fact,
		) {
			lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			lift := a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")
			lowerRing := a.Term("field_ring(adic_field(F, P))")
			upperRing := a.Term("field_ring(adic_field(E, W))")
			regular := a.Term("regular_module(field_ring(adic_field(E, W)))")
			factor := a.Term("«factor»")
			imageRing := a.Term("«imageRing»")
			liftImage := a.TermAs[Set[Complex]]("image(adic_lift(F, E, P, W), adic_field(F, P).carrier)")
			multiplication := a.TermAs[Fun[Complex, Complex]]("adic_field(E, W).mul(z)")
			extensionMap := a.Have(
				"the lift makes the completion at W a finite extension of the completion at P",
				"trace_base_map(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W))",
				By(extension, prime, above, At(local_field_extension.CompletionDegree, F, E, P, W)),
			)
			fields := a.Have(
				"both completions are fields, the lift a ring "+
					"homomorphism, and the completion at W finite over its image",
				"field_on(adic_field(F, P)) ∧ "+
					"field_on(adic_field(E, W)) ∧ "+
					"ring_homomorphism(field_ring(adic_field(F, P)), "+
					"    field_ring(adic_field(E, W)), "+
					"    adic_lift(F, E, P, W)) ∧ "+
					"finite_extension(adic_field(E, W), "+
					"    image(adic_lift(F, E, P, W), adic_field(F, P).carrier), "+
					"    adic_field(E, W).carrier)",
				By(
					extensionMap,
					At(
						separable_trace_norm.TraceBaseMapDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lower,
						upper,
						lift)),
			)
			imageSubfield := a.Have(
				"the image of the lift is a subfield, and the lift is one to one",
				"subfield(adic_field(E, W), image(adic_lift(F, E, P, W), adic_field(F, P).carrier)) ∧ "+
					"injective_on(adic_field(F, P).carrier, adic_lift(F, E, P, W))",
				By(
					fields,
					At(
						ring_homomorphism.ImageSubfield.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lower,
						upper,
						lift),
					At(
						ring_homomorphism.FieldHomomorphismInjective.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lower,
						upper,
						lift)),
			)
			ringParts := a.Have(
				"the rings of the completions have the fields' carriers and multiplication",
				"field_ring(adic_field(F, P)).carrier = adic_field(F, P).carrier ∧ "+
					"field_ring(adic_field(E, W)).carrier = adic_field(E, W).carrier ∧ "+
					"field_ring(adic_field(E, W)).mul = adic_field(E, W).mul",
				Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef), Fwd(module_record.RingMulDef)),
				Basic(),
			)
			multiplicationLinear := a.Have(
				"multiplication by z is linear over the completion at P and over the image of the lift",
				"module_homomorphism(field_ring(adic_field(F, P)), "+
					"    «factor», "+
					"    «factor», "+
					"    adic_field(E, W).mul(z)) ∧ "+
					"module_homomorphism(«imageRing», "+
					"    regular_module(field_ring(adic_field(E, W))), "+
					"    regular_module(field_ring(adic_field(E, W))), "+
					"    adic_field(E, W).mul(z))",
				By(
					imageSubfield,
					ringParts,
					fields,
					zIn,
					At(
						hom_module.ScalarRestrictedProductLinear.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lowerRing,
						upperRing,
						lift,
						z),
					At(field_extension.MultiplicationLinear.Inst[Complex](), upper, liftImage, z)),
			)
			modules := a.Have(
				"so the completion at W is a module over both",
				"module_on(field_ring(adic_field(F, P)), «factor») ∧ "+
					"module_on(«imageRing», regular_module(field_ring(adic_field(E, W))))",
				By(
					multiplicationLinear,
					At(
						module_homomorphism.ModuleHomomorphismDef.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindC[Complex]()),
						lowerRing,
						factor,
						factor,
						multiplication),
					At(
						module_homomorphism.ModuleHomomorphismDef.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindC[Complex]()),
						imageRing,
						regular,
						regular,
						multiplication)),
			)
			basis, lowerBasis := a.ObtainAs[Set[Complex]](
				"the completion at W has a finite basis B over the completion at P",
				"∃B:set(complex). finite(B) ∧ module_basis(field_ring(adic_field(F, P)), «factor», B)",
				By(
					extension,
					prime,
					above,
					At(CompletionFactorDim, F, E, P, W),
					At(
						module_dimension.FiniteDimensionalDef.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lowerRing,
						factor)),
			)
			imageBasis := a.Have(
				"B is a basis over the image of the lift too, the lift being one to one",
				"module_basis(«imageRing», regular_module(field_ring(adic_field(E, W))), B)",
				By(
					lowerBasis,
					fields,
					imageSubfield,
					ringParts,
					At(indexed_product_map.ScalarRestrictionBasis, lowerRing, upperRing, lift, regular, basis)),
			)
			transported := a.Have(
				"the lift carries the trace over the completion at P to the field trace over the image",
				"module_trace(field_ring(adic_field(F, P)), «factor», adic_field(E, W).mul(z)) ∈ "+
					"adic_field(F, P).carrier ∧ "+
					"adic_lift(F, "+
					"    E, "+
					"    P, "+
					"    W, "+
					"    module_trace(field_ring(adic_field(F, P)), «factor», adic_field(E, W).mul(z))) = "+
					"field_trace(adic_field(E, W), image(adic_lift(F, E, P, W), adic_field(F, P).carrier), z)",
				By(
					lowerBasis,
					modules,
					ringParts,
					fields,
					multiplicationLinear,
					imageBasis,
					At(
						a.Ctx().AtTypeVars(
							a.Ctx().Dep(indexed_product_map.ScalarRestrictionTrace),
							TypeBinder.BindA[Complex](),
							TypeBinder.BindB[Complex](),
							TypeBinder.BindC[Complex]()),
						lowerRing,
						upperRing,
						lift,
						regular,
						basis,
						multiplication),
					At(field_trace.FieldTraceDef.Inst[Complex](), upper, liftImage, z)),
			)
			a.Show(
				"the local trace reads the field trace back through the one-to-one lift",
				By(
					transported,
					imageSubfield,
					At(
						functions.InverseOnLeft.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.TermAs[Set[Complex]]("adic_field(F, P).carrier"),
						lift,
						a.TermAs[Complex]("module_trace(field_ring(adic_field(F, P)), «factor», adic_field(E, W).mul(z))")),
					At(
						separable_trace_norm.RelativeTraceDef.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lower,
						upper,
						lift,
						z),
					At(local_field_extension.AdicTraceDef, F, E, P, W, z)),
			)
		}),
})}

// AdicNormModuleDeterminant — the local norm of z at W is the determinant of multiplication by
// z on the completion at W, as a module over the completion at P through the lift: an indexed
// basis of it over the completion at P is one over the image of the lift, the lift being one to
// one, and the matrix of multiplication by z in it is the lift of its matrix over the completion
// at P; so the lift carries the determinant over the completion at P to the field norm over
// that image.
var AdicNormModuleDeterminant = adicNormModuleDeterminantThm{family.Add(registry.ProofEntry{
	Name: "AdicNormModuleDeterminant",
	Key:  "prop_35ea35d53f8edf81",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀z:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"z ∈ adic_field(E, W).carrier",
		},
		Conclusion: "module_determinant(field_ring(adic_field(F, P)), " +
			"    «factor», " +
			"    adic_field(E, W).mul(z)) = " +
			"adic_norm(F, E, P, W, z)",
		Abbrev: Abbrev{
			{Name: "factor", Text: "scalar_restriction(adic_lift(F, E, P, W), " +
				"    regular_module(field_ring(adic_field(E, W))))"},
			{Name: "imageRing", Text: "restrict_ring(field_ring(adic_field(E, W)), " +
				"    image(adic_lift(F, E, P, W), field_ring(adic_field(F, P)).carrier))"},
		},
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			z *Expr[Complex],
			extension, prime, above, zIn Fact,
		) {
			lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			lift := a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")
			lowerRing := a.Term("field_ring(adic_field(F, P))")
			upperRing := a.Term("field_ring(adic_field(E, W))")
			regular := a.Term("regular_module(field_ring(adic_field(E, W)))")
			factor := a.Term("«factor»")
			imageRing := a.Term("«imageRing»")
			liftImage := a.TermAs[Set[Complex]]("image(adic_lift(F, E, P, W), adic_field(F, P).carrier)")
			multiplication := a.TermAs[Fun[Complex, Complex]]("adic_field(E, W).mul(z)")
			extensionMap := a.Have(
				"the lift makes the completion at W a finite extension of the completion at P",
				"trace_base_map(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W))",
				By(extension, prime, above, At(local_field_extension.CompletionDegree, F, E, P, W)),
			)
			fields := a.Have(
				"both completions are fields, the lift a ring "+
					"homomorphism, and the completion at W finite over its image",
				"field_on(adic_field(F, P)) ∧ "+
					"field_on(adic_field(E, W)) ∧ "+
					"ring_homomorphism(field_ring(adic_field(F, P)), "+
					"    field_ring(adic_field(E, W)), "+
					"    adic_lift(F, E, P, W)) ∧ "+
					"finite_extension(adic_field(E, W), "+
					"    image(adic_lift(F, E, P, W), adic_field(F, P).carrier), "+
					"    adic_field(E, W).carrier)",
				By(
					extensionMap,
					At(
						separable_trace_norm.TraceBaseMapDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lower,
						upper,
						lift)),
			)
			imageSubfield := a.Have(
				"the image of the lift is a subfield, and the lift is one to one",
				"subfield(adic_field(E, W), image(adic_lift(F, E, P, W), adic_field(F, P).carrier)) ∧ "+
					"injective_on(adic_field(F, P).carrier, adic_lift(F, E, P, W))",
				By(
					fields,
					At(
						ring_homomorphism.ImageSubfield.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lower,
						upper,
						lift),
					At(
						ring_homomorphism.FieldHomomorphismInjective.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lower,
						upper,
						lift)),
			)
			ringParts := a.Have(
				"the rings of the completions have the fields' carriers and multiplication",
				"field_ring(adic_field(F, P)).carrier = adic_field(F, P).carrier ∧ "+
					"field_ring(adic_field(E, W)).carrier = adic_field(E, W).carrier ∧ "+
					"field_ring(adic_field(E, W)).mul = adic_field(E, W).mul",
				Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef), Fwd(module_record.RingMulDef)),
				Basic(),
			)
			multiplicationLinear := a.Have(
				"multiplication by z is linear over the completion at P and over the image of the lift",
				"module_homomorphism(field_ring(adic_field(F, P)), "+
					"    «factor», "+
					"    «factor», "+
					"    adic_field(E, W).mul(z)) ∧ "+
					"module_homomorphism(«imageRing», "+
					"    regular_module(field_ring(adic_field(E, W))), "+
					"    regular_module(field_ring(adic_field(E, W))), "+
					"    adic_field(E, W).mul(z))",
				By(
					imageSubfield,
					ringParts,
					fields,
					zIn,
					At(
						hom_module.ScalarRestrictedProductLinear.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lowerRing,
						upperRing,
						lift,
						z),
					At(field_extension.MultiplicationLinear.Inst[Complex](), upper, liftImage, z)),
			)
			modules := a.Have(
				"so the completion at W is a module over both",
				"module_on(field_ring(adic_field(F, P)), «factor») ∧ "+
					"module_on(«imageRing», regular_module(field_ring(adic_field(E, W))))",
				By(
					multiplicationLinear,
					At(
						module_homomorphism.ModuleHomomorphismDef.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindC[Complex]()),
						lowerRing,
						factor,
						factor,
						multiplication),
					At(
						module_homomorphism.ModuleHomomorphismDef.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindC[Complex]()),
						imageRing,
						regular,
						regular,
						multiplication)),
			)
			basisSet, lowerBasis := a.ObtainAs[Set[Complex]](
				"the completion at W has a finite basis B over the completion at P",
				"∃B:set(complex). finite(B) ∧ module_basis(field_ring(adic_field(F, P)), «factor», B)",
				By(
					extension,
					prime,
					above,
					At(CompletionFactorDim, F, E, P, W),
					At(
						module_dimension.FiniteDimensionalDef.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lowerRing,
						factor)),
				Named("B"),
			)
			size := a.TermAs[Nat]("card(B)")
			b, lowerIndexed := a.ObtainAs[Fun[Nat, Complex]](
				"which lists as an indexed basis b of card(B) vectors",
				"∃b:(num → complex). indexed_module_basis(field_ring(adic_field(F, P)), «factor», card(B), b)",
				By(
					lowerBasis,
					At(
						linear_independence.FiniteBasisIndexed.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lowerRing,
						factor,
						basisSet)),
				Named("b"),
			)
			listedSet := a.TermAs[Set[Complex]]("{b(i):complex | i:num | i < card(B)}")
			imageIndexed := a.Have(
				"so b is an indexed basis over the image of the lift too, the lift being one to one",
				"indexed_module_basis(«imageRing», regular_module(field_ring(adic_field(E, W))), card(B), b)",
				By(
					lowerIndexed,
					fields,
					imageSubfield,
					ringParts,
					At(
						linear_independence.IndexedModuleBasisDef.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lowerRing,
						factor,
						size,
						b),
					At(
						linear_independence.IndexedModuleBasisDef.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						imageRing,
						regular,
						size,
						b),
					At(indexed_product_map.ScalarRestrictionBasis, lowerRing, upperRing, lift, regular, listedSet)),
			)
			sameImageRing := a.Have(
				"the image ring is the ring of the completion at W restricted to the image of the lift",
				"«imageRing» = "+
					"restrict_ring(field_ring(adic_field(E, W)), "+
					"    image(adic_lift(F, E, P, W), adic_field(F, P).carrier))",
				By(ringParts),
			)
			upperMatrix := a.TermAs[Fun2[Nat, Nat, Complex]](
				"module_basis_matrix(«imageRing», " +
					"    regular_module(field_ring(adic_field(E, W))), " +
					"    card(B), " +
					"    b, " +
					"    adic_field(E, W).mul(z))")
			lowerMatrix := a.TermAs[Fun2[Nat, Nat, Complex]](
				"module_basis_matrix(field_ring(adic_field(F, P)), «factor», card(B), b, adic_field(E, W).mul(z))")
			fieldNorm := a.Have(
				"the field norm over the image of the lift is the "+
					"determinant of the matrix of multiplication by z in b",
				"field_norm(field_ring(adic_field(E, W)), "+
					"    image(adic_lift(F, E, P, W), adic_field(F, P).carrier), "+
					"    z) = "+
					"determinant(«imageRing», "+
					"    card(B), "+
					"    module_basis_matrix(«imageRing», "+
					"        regular_module(field_ring(adic_field(E, W))), "+
					"        card(B), "+
					"        b, "+
					"        adic_field(E, W).mul(z)))",
				By(
					sameImageRing,
					imageSubfield,
					fields,
					zIn,
					lowerIndexed,
					imageIndexed,
					At(field_norm.FieldNormFromBasis.Inst[Complex](), upper, liftImage, z, size, b)),
			)
			lowerDeterminant := a.Have(
				"the determinant over the completion at P is that of the matrix "+
					"of multiplication by z in b, a member of the completion at P",
				"module_determinant(field_ring(adic_field(F, P)), «factor», adic_field(E, W).mul(z)) = "+
					"determinant(field_ring(adic_field(F, P)), "+
					"    card(B), "+
					"    module_basis_matrix(field_ring(adic_field(F, P)), "+
					"        «factor», "+
					"        card(B), "+
					"        b, "+
					"        adic_field(E, W).mul(z))) ∧ "+
					"module_determinant(field_ring(adic_field(F, P)), «factor», adic_field(E, W).mul(z)) ∈ "+
					"adic_field(F, P).carrier",
				By(
					modules,
					fields,
					multiplicationLinear,
					lowerIndexed,
					imageIndexed,
					At(
						linear_determinant.LinearDeterminantFromBasis.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lower,
						factor,
						multiplication,
						size,
						b)),
			)
			lowerMatrixOver := a.Have(
				"that matrix has its entries in the completion at P",
				"matrix_over(field_ring(adic_field(F, P)), "+
					"    card(B), "+
					"    module_basis_matrix(field_ring(adic_field(F, P)), "+
					"        «factor», "+
					"        card(B), "+
					"        b, "+
					"        adic_field(E, W).mul(z)))",
				By(
					modules,
					multiplicationLinear,
					lowerIndexed,
					imageIndexed,
					At(
						linear_determinant.ModuleBasisMatrixOver.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lowerRing,
						factor,
						size,
						b,
						multiplication)),
			)
			matrixLifted := a.Have(
				"and the lift carries it to the matrix over the image of the lift",
				"module_basis_matrix(«imageRing», "+
					"    regular_module(field_ring(adic_field(E, W))), "+
					"    card(B), "+
					"    b, "+
					"    adic_field(E, W).mul(z)) = "+
					"λi:num. λj:num. "+
					"    adic_lift(F, "+
					"        E, "+
					"        P, "+
					"        W, "+
					"        module_basis_matrix(field_ring(adic_field(F, P)), "+
					"            «factor», "+
					"            card(B), "+
					"            b, "+
					"            adic_field(E, W).mul(z), "+
					"            i, "+
					"            j))",
				By(
					modules,
					fields,
					multiplicationLinear,
					lowerIndexed,
					imageIndexed,
					At(
						a.Ctx().AtTypeVars(
							indexed_product_map.BasisMatrixScalarRestriction,
							TypeBinder.BindA[Complex](),
							TypeBinder.BindB[Complex](),
							TypeBinder.BindC[Complex]()),
						lowerRing,
						upperRing,
						lift,
						regular,
						size,
						b,
						multiplication)),
			)
			liftedDeterminant := a.Have(
				"so the lift carries the determinant over the "+
					"completion at P to the determinant of the lifted matrix",
				"adic_lift(F, "+
					"    E, "+
					"    P, "+
					"    W, "+
					"    determinant(field_ring(adic_field(F, P)), "+
					"        card(B), "+
					"        module_basis_matrix(field_ring(adic_field(F, P)), "+
					"            «factor», "+
					"            card(B), "+
					"            b, "+
					"            adic_field(E, W).mul(z)))) = "+
					"determinant(field_ring(adic_field(E, W)), "+
					"    card(B), "+
					"    module_basis_matrix(«imageRing», "+
					"        regular_module(field_ring(adic_field(E, W))), "+
					"        card(B), "+
					"        b, "+
					"        adic_field(E, W).mul(z)))",
				By(
					matrixLifted,
					fields,
					lowerMatrixOver,
					At(
						determinant.DeterminantRingMap.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lowerRing,
						upperRing,
						lift,
						size,
						lowerMatrix)),
			)
			normLifted := a.Have(
				"which is the field norm over the image of the lift, a "+
					"determinant over a restricted ring being the determinant",
				"adic_lift(F, "+
					"    E, "+
					"    P, "+
					"    W, "+
					"    module_determinant(field_ring(adic_field(F, P)), «factor», adic_field(E, W).mul(z))) = "+
					"field_norm(field_ring(adic_field(E, W)), "+
					"    image(adic_lift(F, E, P, W), adic_field(F, P).carrier), "+
					"    z)",
				By(
					fieldNorm,
					liftedDeterminant,
					lowerDeterminant,
					At(
						determinant.DeterminantRestrictRing.Inst[Complex](),
						upperRing,
						a.TermAs[Set[Complex]]("image(adic_lift(F, E, P, W), field_ring(adic_field(F, P)).carrier)"),
						size,
						upperMatrix)),
			)
			a.Show(
				"the local norm reads the field norm back through the one-to-one lift",
				By(
					liftedDeterminant,
					normLifted,
					lowerDeterminant,
					imageSubfield,
					At(
						functions.InverseOnLeft.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.TermAs[Set[Complex]]("adic_field(F, P).carrier"),
						lift,
						a.TermAs[Complex](
							"module_determinant(field_ring(adic_field(F, P)), «factor», adic_field(E, W).mul(z))")),
					At(
						separable_trace_norm.RelativeNormDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						lower,
						upper,
						lift,
						z),
					At(local_field_extension.AdicNormDef, F, E, P, W, z)),
			)
		}),
})}
