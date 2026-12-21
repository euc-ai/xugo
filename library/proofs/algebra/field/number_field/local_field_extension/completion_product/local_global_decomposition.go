// local_global_decomposition.go — the global norm and trace of E over F read at a prime P as
// the product and the sum of the local ones at the primes above P, with simultaneous
// coordinates in the completions above P.

package completion_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/indexed_product_map"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// LocalGlobalDecomposition — for a global element x of E and a prime P of F, the image at P of
// the norm of x from E to F is the product of its local norms at the primes W above P, and the
// image of its trace the sum of its local traces; and in any basis of E over F every tuple of
// the completions above P has simultaneous coordinates in the completion at P. Multiplication
// by x on the product of the completions has the image of the global trace as its trace and the
// image of the global norm as its determinant; it acts factor by factor, so its trace is the sum
// of the traces on the completions and its determinant the product of the determinants, which
// are the local traces and norms.
var LocalGlobalDecomposition = localGlobalDecompositionThm{family.Add(registry.ProofEntry{
	Name: "LocalGlobalDecomposition",
	Key:  "prop_c511d292071f22f8",
	Reading: "For any global basis, every tuple in the completions above v has " +
		"simultaneous coefficients in Fᵥ. The image of the global norm is the product of " +
		"the local norms, and the image of the global trace is the sum of the local traces.",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"x ∈ E.carrier",
		},
		Conclusion: "adic_map(F, P, field_norm(field_ring(E), F.carrier, x)) = " +
			"module_sum(adic_field(F, P).mul, " +
			"    adic_field(F, P).one, " +
			"    nf_fibre(F, E, P), " +
			"    λW:set(complex). adic_norm(F, E, P, W, adic_map(E, W, x))) ∧ " +
			"adic_map(F, P, field_trace(E, F.carrier, x)) = " +
			"module_sum(adic_field(F, P).add, " +
			"    adic_field(F, P).zero, " +
			"    nf_fibre(F, E, P), " +
			"    λW:set(complex). adic_trace(F, E, P, W, adic_map(E, W, x))) ∧ " +
			"(∀b:(num → complex). ∀y:(set(complex) → complex). " +
			"    indexed_module_basis(restrict_ring(field_ring(E), F.carrier), " +
			"        regular_module(field_ring(E)), " +
			"        extension_degree(E, F.carrier, E.carrier), " +
			"        b) ∧ " +
			"    (∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ y(W) ∈ adic_field(E, W).carrier) ⇒ " +
			"    ∃c:(num → complex). " +
			"        (∀i:num. " +
			"            i < extension_degree(E, F.carrier, E.carrier) ⇒ c(i) ∈ adic_field(F, P).carrier) ∧ " +
			"        (∀W:set(complex). " +
			"            W ∈ nf_fibre(F, E, P) ⇒ " +
			"            y(W) = " +
			"            module_sum(adic_field(E, W).add, " +
			"                adic_field(E, W).zero, " +
			"                {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
			"                λi:num. " +
			"                    adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, b(i))))))",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λW:set(complex). " +
				"    scalar_restriction(adic_lift(F, E, P, W), regular_module(field_ring(adic_field(E, W))))"},
			{Name: "product", Text: "indexed_product_module(nf_fibre(F, E, P), «factors»)"},
			{Name: "multipliers", Text: "λW:set(complex). adic_field(E, W).mul(adic_map(E, W, x))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The trace of multiplication by x on the product of the completions above P is the sum of
			// the local traces: the multiplication acts factor by factor.
			traceAsSumOfLocals := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀x:complex.",
				Hypotheses: []string{
					"nf_extension(F, E)",
					"nf_prime(F, P)",
					"x ∈ E.carrier",
				},
				Conclusion: "module_trace(field_ring(adic_field(F, P)), " +
					"    «product», " +
					"    indexed_module_map(nf_fibre(F, E, P), «factors», «multipliers»)) = " +
					"module_sum(adic_field(F, P).add, " +
					"    adic_field(F, P).zero, " +
					"    nf_fibre(F, E, P), " +
					"    λW:set(complex). adic_trace(F, E, P, W, adic_map(E, W, x)))",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P *Expr[Set[Complex]],
					x *Expr[Complex],
					extension, prime, xIn Fact,
				) {
					lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
					lowerRing := a.TermAs[RingOps[Complex]]("field_ring(adic_field(F, P))")
					fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
					hosts := a.Have(
						"F and E are number fields",
						"nf_host(F) ∧ nf_host(E)",
						By(extension, number_field_places.NfExtensionDef.At(F, E)),
					)
					lowerScalars := a.Have(
						"the completion at P is a field, so its ring is commutative",
						"comm_ring_on(field_ring(adic_field(F, P)))",
						By(
							hosts,
							prime,
							local_fields.AdicModelChosen.At(F, P),
							local_fields.AdicModelDef.At(
								F,
								P,
								lower,
								a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
								a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)")),
							At(field.RingOn.Inst[Complex](), lower)),
					)
					productFinite := a.Have(
						"finitely many primes lie above P, and the product is finite-dimensional",
						"finite(nf_fibre(F, E, P)) ∧ finite_dimensional(field_ring(adic_field(F, P)), «product»)",
						By(extension, prime, CompletionProductDim.At(F, E, P)),
					)
					localMultipliers := a.Have(
						"at each prime above P, multiplication by the image of x is linear, with the local trace as trace",
						Statement{
							Binders: "∀W:set(complex).",
							Hypotheses: []string{
								"W ∈ nf_fibre(F, E, P)",
							},
							Conclusion: "finite_dimensional(field_ring(adic_field(F, P)), «factors»(W)) ∧ " +
								"module_homomorphism(field_ring(adic_field(F, P)), " +
								"    «factors»(W), " +
								"    «factors»(W), " +
								"    «multipliers»(W)) ∧ " +
								"module_trace(field_ring(adic_field(F, P)), «factors»(W), «multipliers»(W)) = " +
								"adic_trace(F, E, P, W, adic_map(E, W, x))",
						},
						Derive(func(b *Argument) {
							W := b.FixAs[Set[Complex]]("W")
							above := b.Assume()
							b.Show(
								"the image of x lies in the completion at W, of dimension e·f, on "+
									"which multiplying by it is linear with the local trace as trace",
								By(
									above,
									extension,
									prime,
									xIn,
									At(CompletionProductMultiplication, F, E, P, x),
									CompletionFactorDim.At(F, E, P, W),
									AdicTraceModuleTrace.At(F, E, P, W, b.TermAs[Complex]("adic_map(E, W, x)"))),
							)
						}),
					)
					sumOfFactorTraces := a.Have(
						"the trace on the product is the sum of the traces on the completions",
						"module_trace(field_ring(adic_field(F, P)), "+
							"    «product», "+
							"    indexed_module_map(nf_fibre(F, E, P), «factors», «multipliers»)) = "+
							"module_sum(field_ring(adic_field(F, P)).add, "+
							"    field_ring(adic_field(F, P)).zero, "+
							"    nf_fibre(F, E, P), "+
							"    λW:set(complex). module_trace(field_ring(adic_field(F, P)), «factors»(W), «multipliers»(W)))",
						By(
							lowerScalars,
							localMultipliers,
							productFinite,
							indexed_product_map.TraceIndexedMap.At(
								lowerRing,
								fibre,
								a.TermAs[Fun[Set[Complex], ModuleOps[Complex, Complex]]]("«factors»"),
								a.TermAs[Fun2[Set[Complex], Complex, Complex]]("«multipliers»"))),
					)
					localTraces := a.Have(
						"which are the local traces",
						"module_sum(field_ring(adic_field(F, P)).add, "+
							"    field_ring(adic_field(F, P)).zero, "+
							"    nf_fibre(F, E, P), "+
							"    λW:set(complex). "+
							"        module_trace(field_ring(adic_field(F, P)), «factors»(W), «multipliers»(W))) = "+
							"module_sum(field_ring(adic_field(F, P)).add, "+
							"    field_ring(adic_field(F, P)).zero, "+
							"    nf_fibre(F, E, P), "+
							"    λW:set(complex). adic_trace(F, E, P, W, adic_map(E, W, x)))",
						By(
							localMultipliers,
							finite_sum.ModuleSumCongruence.At(
								a.TermAs[Op[Complex]]("field_ring(adic_field(F, P)).add"),
								a.TermAs[Complex]("field_ring(adic_field(F, P)).zero"),
								fibre,
								a.TermAs[Fun[Set[Complex], Complex]](
									"λW:set(complex). module_trace(field_ring(adic_field(F, P)), «factors»(W), «multipliers»(W))"),
								a.TermAs[Fun[Set[Complex], Complex]](
									"λW:set(complex). adic_trace(F, E, P, W, adic_map(E, W, x))"))),
					)
					additiveParts := a.Have(
						"the ring of the completion at P adds as the field does",
						"field_ring(adic_field(F, P)).add = adic_field(F, P).add ∧ "+
							"field_ring(adic_field(F, P)).zero = adic_field(F, P).zero",
						By(
							At(field.FieldRingDef.Inst[Complex](), lower),
							module_record.RingAddDef,
							module_record.RingZeroDef),
					)
					a.Show(
						"so the trace on the product is the sum of the local traces",
						By(sumOfFactorTraces, localTraces, additiveParts),
					)
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				F, E *Expr[FieldOps[Complex]],
				P *Expr[Set[Complex]],
				x *Expr[Complex],
				extension, prime, xIn Fact,
			) {
				lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
				fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
				a.Show(
					"the norm, the trace and the coordinates in turn",
					SplitConjAll(
						Case(
							"the image of the norm of x is the product of the local norms",
							Derive(func(b *Argument) {
								hosts := b.Have(
									"F and E are number fields",
									"nf_host(F) ∧ nf_host(E)",
									By(extension, number_field_places.NfExtensionDef.At(F, E)),
								)
								lowerEmbedding := b.Have(
									"F is a field of characteristic zero, embedded in its completion at P, a field",
									"field_on(F) ∧ "+
										"field_on(adic_field(F, P)) ∧ "+
										"characteristic_zero(field_ring(F)) ∧ "+
										"ring_homomorphism(field_ring(F), field_ring(adic_field(F, P)), adic_map(F, P))",
									By(
										hosts,
										prime,
										number_field_places.NfHostDef.At(F),
										number_field.NumberFieldFiniteOverRationals.At(F),
										local_fields.AdicModelChosen.At(F, P),
										local_fields.AdicModelDef.At(
											F,
											P,
											lower,
											b.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
											b.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"))),
								)
								lowerCharacteristic := b.Have(
									"so the completion at P has characteristic zero",
									"characteristic_zero(field_ring(adic_field(F, P)))",
									By(
										lowerEmbedding,
										At(
											ctx.AtTypeVars(
												separable_trace_norm.CharacteristicZeroAlongEmbedding,
												TypeBinder.BindA[Complex](),
												TypeBinder.BindB[Complex]()),
											F,
											lower,
											b.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"))),
								)
								productFinite := b.Have(
									"finitely many primes lie above P, and their product "+
										"is finite-dimensional over the completion at P",
									"finite(nf_fibre(F, E, P)) ∧ finite_dimensional(field_ring(adic_field(F, P)), «product»)",
									By(extension, prime, CompletionProductDim.At(F, E, P)),
								)
								factorMultiplications := b.Have(
									"at each prime W above P multiplication by the image of x is a "+
										"linear endomorphism of the finite-dimensional completion at W",
									Statement{
										Binders: "∀W:set(complex).",
										Hypotheses: []string{
											"W ∈ nf_fibre(F, E, P)",
										},
										Conclusion: "adic_map(E, W, x) ∈ adic_field(E, W).carrier ∧ " +
											"finite_dimensional(field_ring(adic_field(F, P)), «factors»(W)) ∧ " +
											"module_homomorphism(field_ring(adic_field(F, P)), «factors»(W), «factors»(W), «multipliers»(W))",
									},
									Derive(func(c *Argument) {
										W := c.FixAs[Set[Complex]]("W")
										above := c.Assume()
										c.Show(
											"multiplication by the images of x acts factor by factor, on completions of dimension e·f",
											By(
												above,
												extension,
												prime,
												xIn,
												At(CompletionProductMultiplication, F, E, P, x),
												CompletionFactorDim.At(F, E, P, W)),
										)
									}),
								)
								productDeterminant := b.Have(
									"the determinant of multiplication by x on the product "+
										"is the product of its determinants on the completions",
									"module_determinant(field_ring(adic_field(F, P)), "+
										"    «product», "+
										"    indexed_module_map(nf_fibre(F, E, P), «factors», «multipliers»)) = "+
										"module_sum(field_ring(adic_field(F, P)).mul, "+
										"    field_ring(adic_field(F, P)).one, "+
										"    nf_fibre(F, E, P), "+
										"    λW:set(complex). "+
										"        module_determinant(field_ring(adic_field(F, P)), «factors»(W), «multipliers»(W)))",
									By(
										lowerCharacteristic,
										factorMultiplications,
										productFinite,
										lowerEmbedding,
										At(
											ctx.AtTypeVars(
												indexed_product_map.DeterminantIndexedMap,
												TypeBinder.BindA[Complex](),
												TypeBinder.BindB[Complex](),
												TypeBinder.BindI[Set[Complex]]()),
											lower,
											fibre,
											b.Term("«factors»"),
											b.TermAs[Fun2[Set[Complex], Complex, Complex]]("«multipliers»"))),
								)
								factorNorms := b.Have(
									"each of which is the local norm",
									Statement{
										Binders: "∀W:set(complex).",
										Hypotheses: []string{
											"W ∈ nf_fibre(F, E, P)",
										},
										Conclusion: "module_determinant(field_ring(adic_field(F, P)), «factors»(W), «multipliers»(W)) = " +
											"adic_norm(F, E, P, W, adic_map(E, W, x))",
									},
									Derive(func(c *Argument) {
										W := c.FixAs[Set[Complex]]("W")
										above := c.Assume()
										c.Show(
											"the local norm is the determinant of multiplication on the completion at W",
											By(
												factorMultiplications,
												above,
												extension,
												prime,
												At(AdicNormModuleDeterminant, F, E, P, W, c.TermAs[Complex]("adic_map(E, W, x)"))),
										)
									}),
								)
								b.Show(
									"the image of the norm is the determinant on the product, the product of the local norms",
									By(
										factorNorms,
										productDeterminant,
										extension,
										prime,
										xIn,
										At(GlobalNormInProduct, F, E, P, x),
										finite_sum.ModuleSumCongruence.At(
											b.TermAs[Op[Complex]]("field_ring(adic_field(F, P)).mul"),
											b.TermAs[Complex]("field_ring(adic_field(F, P)).one"),
											fibre,
											b.TermAs[Fun[Set[Complex], Complex]](
												"λW:set(complex). "+
													"    module_determinant(field_ring(adic_field(F, P)), «factors»(W), «multipliers»(W))"),
											b.TermAs[Fun[Set[Complex], Complex]]("λW:set(complex). adic_norm(F, E, P, W, adic_map(E, W, x))")),
										At(field.FieldRingDef.Inst[Complex](), lower),
										module_record.RingMulDef.Inst[Complex](),
										module_record.RingOneDef.Inst[Complex]()),
								)
							}),
						),
						Case(
							"the image of the trace of x is the trace on the product, the sum of the local traces",
							By(extension, prime, xIn, At(GlobalTraceInProduct, F, E, P, x), At(traceAsSumOfLocals, F, E, P, x)),
						),
						Case(
							"in any basis of E over F every tuple of the completions above P has simultaneous coordinates",
							By(extension, prime, At(SimultaneousCompletionCoordinates, F, E, P)),
						),
					),
				)
			})
		}),
})}
