// indexed_maps.go — a coordinatewise map on a finite product of modules. Its powers are taken
// coordinate by coordinate, so the trace of each power is the sum of the traces of the powers
// of its coordinates; over a field of characteristic zero these traces determine the
// reciprocal polynomial of 1 − f, and so the determinant of a coordinatewise map is the
// product of the determinants of its coordinates.

package local_field_extension

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedMapPower — the k-th power of a coordinatewise map applies the k-th power of each
// coordinate map at its coordinate: by induction on k, at an index of J each further power
// applies the coordinate map once more, and off J the coordinates of the product are zero.
var IndexedMapPower = indexedMapPowerThm{family.Add(registry.ProofEntry{
	Name: "IndexedMapPower",
	Key:  "prop_e3e3114179b28349",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). ∀M:(I → module_ops(A, B)). ∀f:(I → B → B). ∀k:num. ∀x:(I → B).",
		Hypotheses: []string{
			"x ∈ indexed_product_module(J, M).carrier",
		},
		Conclusion: "monoid_pow(o, identity_map, indexed_module_map(J, M, f), k, x) = " +
			"indexed_module_map(J, M, λi:I. monoid_pow(o, identity_map, f(i), k), x)",
	},
		func(
			a *Argument,
			J *Expr[Set[I]],
			M *Arrow[I, ModuleOps[A, B]],
			f *Arrow2[I, B, B],
			k *Expr[Nat],
			x *Arrow[I, B],
			inProduct Fact,
		) {
			a.Induct(k)
			a.Base(
				"the zeroth powers are the identity, coordinate by coordinate",
				func(b *Argument) {
					b.Do(
						Simp(
							Fwd(comm_monoid.MonoidPowDef),
							Fwd(functions.IdentityApply),
							Fwd(functions.ComposeApply),
							Fwd(function_module.IndexedModuleMapDef)),
						Funext(),
					)
					i := b.FixAs[I]("i")
					b.Cases(b.TermAs[Bool]("i ∈ J"))
					b.When(
						"at an index of J the identity keeps the coordinate",
						func(c *Argument, active Fact) {
							c.Show(
								"both sides are x(i)",
								By(active))
						})
					b.Otherwise(
						"off J the coordinate of x is zero, as x lies in the product",
						func(c *Argument, inactive Fact) {
							c.Show(
								"the product consists of the tuples that vanish off J",
								By(
									inactive,
									inProduct,
									At(
										function_module.IndexedProductModuleDef.Inst(
											TypeBinder.BindI[I](), TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
										J,
										M),
									module_record.ModCarrierDef.Inst(TypeBinder.BindB[Fun[I, B]](), TypeBinder.BindA[A]()),
									At(
										indexed_functions.IndexedFunctionsInactive.Inst(TypeBinder.BindI[I](), TypeBinder.BindA[B]()),
										J,
										c.Term("λi:I. M(i).zero"),
										c.Term("λi:I. M(i).carrier"),
										i,
										x)),
							)
						})
				})
			a.Step(
				"each further power applies the coordinate map once more at every coordinate",
				func(b *Argument, previous Fact) {
					expandedPower := b.Simplified(previous, Fwd(functions.ComposeApply))
					b.Do(
						Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(functions.ComposeApply)),
						expandedPower.Rw(),
						Simp(Fwd(function_module.IndexedModuleMapDef)),
						Funext(),
					)
					b.FixAs[I]("i")
					b.Cases(b.TermAs[Bool]("i ∈ J"))
					b.When(
						"at an index of J both sides apply the coordinate map k + 1 times",
						func(c *Argument, active Fact) {
							c.Show(
								"both apply f(i) to the k-th power at x(i)",
								By(active))
						})
					b.Otherwise(
						"off J both sides are zero",
						func(c *Argument, inactive Fact) {
							c.Show(
								"both are the zero of M(i)",
								By(inactive))
						})
				})
		}),
})}

// IndexedMapPowerTrace — on a finite product of finite-dimensional modules the trace of the k-th
// power of a coordinatewise map h is the sum over j of the traces of the k-th powers of h(j),
// each a scalar: the power is the coordinatewise map of the powers, whose trace is the sum of
// theirs.
var IndexedMapPowerTrace = indexedMapPowerTraceThm{family.Add(registry.ProofEntry{
	Name: "IndexedMapPowerTrace",
	Key:  "prop_df7dd786f4c721cf",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(I). ∀M:(I → module_ops(A, B)). ∀h:(I → B → B). ∀k:num.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(J)",
			"finite_dimensional(R, indexed_product_module(J, M))",
			"∀j:I. j ∈ J ⇒ finite_dimensional(R, M(j)) ∧ module_homomorphism(R, M(j), M(j), h(j))",
		},
		Conclusion: "module_trace(R, " +
			"    indexed_product_module(J, M), " +
			"    monoid_pow(o, identity_map, indexed_module_map(J, M, h), k)) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    J, " +
			"    λj:I. module_trace(R, M(j), monoid_pow(o, identity_map, h(j), k))) ∧ " +
			"(∀j:I. j ∈ J ⇒ module_trace(R, M(j), monoid_pow(o, identity_map, h(j), k)) ∈ R.carrier)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[I]],
			M *Arrow[I, ModuleOps[A, B]],
			h *Arrow2[I, B, B],
			ring, finiteJ, productFinite, factors Fact,
			k *Expr[Nat],
		) {
			product := a.TermAs[ModuleOps[A, Fun[I, B]]]("indexed_product_module(J, M)")
			powers := a.TermAs[Fun2[I, B, B]]("λj:I. monoid_pow(o, identity_map, h(j), k)")
			factorPowers := a.Have(
				"at each j in J the k-th power of h(j) is linear "+
					"on the finite-dimensional M(j), with a scalar trace",
				Statement{
					Binders: "∀j:I.",
					Hypotheses: []string{
						"j ∈ J",
					},
					Conclusion: "finite_dimensional(R, M(j)) ∧ " +
						"module_homomorphism(R, M(j), M(j), monoid_pow(o, identity_map, h(j), k)) ∧ " +
						"module_trace(R, M(j), monoid_pow(o, identity_map, h(j), k)) ∈ R.carrier",
				},
				Derive(func(b *Argument) {
					b.FixAs[I]("j")
					inJ := b.Assume()
					factor := b.TermAs[ModuleOps[A, B]]("M(j)")
					coordinate := b.TermAs[Fun[B, B]]("h(j)")
					b.Show(
						"h(j) is linear on the finite-dimensional module M(j)",
						By(
							inJ,
							factors,
							module_homomorphism.HomSource.At(R, factor, factor, coordinate),
							At(b.Ctx().AtTypeVars(PowerTraceInCarrier, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R, factor, coordinate)),
					)
				}),
			)
			a.Show(
				"the k-th power of the coordinatewise map is the coordinatewise "+
					"map of the k-th powers, whose trace is the sum of theirs",
				By(
					factorPowers,
					ring,
					finiteJ,
					productFinite,
					factors,
					At(
						a.Ctx().AtTypeVars(
							IndexedMapPower, TypeBinder.BindI[I](), TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						J,
						M,
						h,
						k),
					TraceIndexedMap.At(R, J, M, powers),
					module_dimension.TraceCongruence.At(
						R,
						product,
						a.TermAs[Fun[Fun[I, B], Fun[I, B]]]("monoid_pow(o, identity_map, indexed_module_map(J, M, h), k)"),
						a.TermAs[Fun[Fun[I, B], Fun[I, B]]](
							"indexed_module_map(J, M, λj:I. monoid_pow(o, identity_map, h(j), k))"))),
			)
		}),
})}

// DeterminantIndexedMap — over a field of characteristic zero, the determinant of a
// coordinatewise map f on a finite product of finite-dimensional spaces is the product of the
// determinants of its coordinates. The reciprocal polynomial of 1 − f and the product of those
// of the 1 − f(j) satisfy one recurrence, the traces of the powers of 1 − f being the sums of
// those of the 1 − f(j); in characteristic zero the recurrence determines the polynomial, and
// evaluating at 1 gives the determinants.
var DeterminantIndexedMap = determinantIndexedMapThm{family.Add(registry.ProofEntry{
	Name: "DeterminantIndexedMap",
	Key:  "prop_f806d4dced76a899",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). ∀J:set(I). ∀M:(I → module_ops(A, B)). ∀f:(I → B → B).",
		Hypotheses: []string{
			"field_on(K)",
			"characteristic_zero(field_ring(K))",
			"finite(J)",
			"finite_dimensional(field_ring(K), indexed_product_module(J, M))",
			"∀j:I. " +
				"    j ∈ J ⇒ " +
				"    finite_dimensional(field_ring(K), M(j)) ∧ " +
				"    module_homomorphism(field_ring(K), M(j), M(j), f(j))",
		},
		Conclusion: "module_determinant(field_ring(K), " +
			"    indexed_product_module(J, M), " +
			"    indexed_module_map(J, M, f)) = " +
			"module_sum(field_ring(K).mul, " +
			"    field_ring(K).one, " +
			"    J, " +
			"    λj:I. module_determinant(field_ring(K), M(j), f(j)))",
		Abbrev: Abbrev{
			{Name: "factorShifts", Text: "λj:I. λv:B. M(j).add(v, M(j).neg(f(j, v)))"},
			{Name: "productShift", Text: "λv:(I → B). " +
				"    indexed_product_module(J, M).add(v, " +
				"        indexed_product_module(J, M).neg(indexed_module_map(J, M, f, v)))"},
			{Name: "factorReciprocals", Text: "λj:I. " +
				"    module_reciprocal_polynomial(field_ring(K), M(j), «factorShifts»(j))"},
			{Name: "factorCounts", Text: "λj:I. λk:num. " +
				"    COND(k = 0, " +
				"        field_ring(K).zero, " +
				"        field_ring(K).neg(module_trace(field_ring(K), " +
				"                M(j), " +
				"                monoid_pow(o, identity_map, «factorShifts»(j), k))))"},
			{Name: "productCounts", Text: "λk:num. " +
				"    COND(k = 0, " +
				"        field_ring(K).zero, " +
				"        field_ring(K).neg(module_trace(field_ring(K), " +
				"                indexed_product_module(J, M), " +
				"                monoid_pow(o, identity_map, «productShift», k))))"},
			{Name: "atOne", Text: "λp:(num → A). " +
				"    polynomial_eval(field_ring(K).add, " +
				"        field_ring(K).zero, " +
				"        field_ring(K).mul, " +
				"        field_ring(K).one, " +
				"        p, " +
				"        field_ring(K).one)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// 1 − f on the product is the coordinatewise map of the 1 − f(j).
			shiftOfIndexedMap := ctx.Lemma(
				"∀J:set(I). ∀M:(I → module_ops(A, B)). ∀f:(I → B → B). "+
					"    (λx:(I → B). "+
					"        indexed_product_module(J, M).add(x, "+
					"            indexed_product_module(J, M).neg(indexed_module_map(J, M, f, x)))) = "+
					"    indexed_module_map(J, M, λi:I. λv:B. M(i).add(v, M(i).neg(f(i, v))))",
				func(a *Argument, J *Expr[Set[I]], M *Arrow[I, ModuleOps[A, B]], f *Arrow2[I, B, B]) {
					a.Do(Funext())
					a.FixAs[Fun[I, B]]("x")
					a.FixAs[I]("i")
					a.Do(Simp(
						Fwd(function_module.IndexedProductModuleDef),
						Fwd(function_module.IndexedModuleMapDef),
						Fwd(module_record.ModAddDef),
						Fwd(module_record.ModNegDef)))
					a.Cases(a.TermAs[Bool]("i ∈ J"))
					a.When(
						"at an index of J both maps subtract the same coordinate map",
						func(b *Argument, active Fact) {
							b.Show(
								"evaluate the operations of the coordinate module",
								By(active))
						})
					a.Otherwise(
						"off J both maps give the zero of the coordinate module",
						func(b *Argument, inactive Fact) {
							b.Show(
								"evaluate the padded values",
								By(inactive))
						})
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				J *Expr[Set[I]],
				M *Arrow[I, ModuleOps[A, B]],
				f *Arrow2[I, B, B],
				isField, characteristic, finiteJ, productFinite, factors Fact,
			) {
				scalars := a.TermAs[RingOps[A]]("field_ring(K)")
				product := a.TermAs[ModuleOps[A, Fun[I, B]]]("indexed_product_module(J, M)")
				productMap := a.TermAs[Fun[Fun[I, B], Fun[I, B]]]("indexed_module_map(J, M, f)")
				polynomials := a.Term("polynomial_ring(field_ring(K))")
				reciprocals := a.TermAs[Fun[I, Fun[Nat, A]]]("«factorReciprocals»")
				atOne := a.TermAs[Fun[Fun[Nat, A], A]]("«atOne»")
				scalarDomain := a.Have(
					"K is a commutative ring and an integral domain",
					"comm_ring_on(field_ring(K)) ∧ integral_domain_on(field_ring(K))",
					By(isField, At(field.RingOn.Inst[A](), K), At(field.FieldIntegralDomain.Inst[A](), K)),
				)
				productLinear := a.Have(
					"the product is a module over K and f a linear endomorphism of it",
					"module_on(field_ring(K), indexed_product_module(J, M)) ∧ "+
						"module_homomorphism(field_ring(K), "+
						"    indexed_product_module(J, M), "+
						"    indexed_product_module(J, M), "+
						"    indexed_module_map(J, M, f))",
					By(
						scalarDomain,
						factors,
						function_module.IndexedMapHom.At(scalars, J, M, M, f),
						module_homomorphism.HomSource.At(scalars, product, product, productMap)),
				)
				productReciprocal := a.Have(
					"the reciprocal polynomial of 1 − f on the product satisfies "+
						"the recurrence of its traces, and is the determinant of f at 1",
					"polynomial_over(field_ring(K).zero, "+
						"    field_ring(K).carrier, "+
						"    module_reciprocal_polynomial(field_ring(K), "+
						"        indexed_product_module(J, M), "+
						"        «productShift»)) ∧ "+
						"series_recurrence(field_ring(K), "+
						"    module_reciprocal_polynomial(field_ring(K), indexed_product_module(J, M), «productShift»), "+
						"    «productCounts») ∧ "+
						"«atOne»(module_reciprocal_polynomial(field_ring(K), "+
						"        indexed_product_module(J, M), "+
						"        «productShift»)) = "+
						"module_determinant(field_ring(K), indexed_product_module(J, M), indexed_module_map(J, M, f))",
					By(
						productLinear,
						isField,
						productFinite,
						At(
							ctx.AtTypeVars(ReciprocalPolynomialOfShift, TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]]()),
							K,
							product,
							productMap)),
				)
				factorReciprocals := a.Have(
					"so does the reciprocal polynomial of each 1 − f(j)",
					Statement{
						Binders: "∀j:I.",
						Hypotheses: []string{
							"j ∈ J",
						},
						Conclusion: "polynomial_over(field_ring(K).zero, " +
							"    field_ring(K).carrier, " +
							"    «factorReciprocals»(j)) ∧ " +
							"series_recurrence(field_ring(K), «factorReciprocals»(j), «factorCounts»(j)) ∧ " +
							"«atOne»(«factorReciprocals»(j)) = module_determinant(field_ring(K), M(j), f(j))",
					},
					Derive(func(b *Argument) {
						b.FixAs[I]("j")
						inJ := b.Assume()
						factor := b.TermAs[ModuleOps[A, B]]("M(j)")
						coordinate := b.TermAs[Fun[B, B]]("f(j)")
						b.Show(
							"f(j) is a linear endomorphism of the finite-dimensional M(j)",
							By(
								inJ,
								isField,
								factors,
								module_homomorphism.HomSource.At(scalars, factor, factor, coordinate),
								At(b.Ctx().AtTypeVars(ReciprocalPolynomialOfShift, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									K, factor, coordinate)),
						)
					}),
				)
				factorShiftsLinear := a.Have(
					"each 1 − f(j) is a linear endomorphism of the finite-dimensional M(j)",
					Statement{
						Binders: "∀j:I.",
						Hypotheses: []string{
							"j ∈ J",
						},
						Conclusion: "finite_dimensional(field_ring(K), M(j)) ∧ " +
							"module_homomorphism(field_ring(K), M(j), M(j), «factorShifts»(j))",
					},
					Derive(func(b *Argument) {
						b.FixAs[I]("j")
						inJ := b.Assume()
						factor := b.TermAs[ModuleOps[A, B]]("M(j)")
						coordinate := b.TermAs[Fun[B, B]]("f(j)")
						b.Show(
							"the identity and f(j) are linear, and so is their difference",
							By(
								Normalized,
								inJ,
								factors,
								module_homomorphism.HomSource.At(scalars, factor, factor, coordinate),
								module_homomorphism.HomIdentity.At(scalars, factor),
								module_homomorphism.HomDiff.At(
									scalars, factor, factor, b.TermAs[Fun[B, B]]("identity_map"), coordinate),
								functions.IdentityApply.Inst[B](),
							),
						)
					}),
				)
				powerTraces := a.Have(
					"1 − f is the coordinatewise map of the 1 − f(j), "+
						"so the traces of its powers are the sums of theirs",
					"∀k:num. "+
						"    module_trace(field_ring(K), "+
						"        indexed_product_module(J, M), "+
						"        monoid_pow(o, identity_map, «productShift», k)) = "+
						"    module_sum(field_ring(K).add, "+
						"        field_ring(K).zero, "+
						"        J, "+
						"        λj:I. "+
						"            module_trace(field_ring(K), "+
						"                M(j), "+
						"                monoid_pow(o, identity_map, «factorShifts»(j), k))) ∧ "+
						"    (∀j:I. "+
						"        j ∈ J ⇒ "+
						"        module_trace(field_ring(K), M(j), monoid_pow(o, identity_map, «factorShifts»(j), k)) ∈ "+
						"        field_ring(K).carrier)",
					By(
						factorShiftsLinear,
						scalarDomain,
						finiteJ,
						productFinite,
						At(
							ctx.AtTypeVars(
								shiftOfIndexedMap, TypeBinder.BindI[I](), TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							J,
							M,
							f),
						At(
							ctx.AtTypeVars(
								IndexedMapPowerTrace, TypeBinder.BindA[A](), TypeBinder.BindI[I](), TypeBinder.BindB[B]()),
							scalars,
							J,
							M,
							a.TermAs[Fun2[I, B, B]]("«factorShifts»")),
					),
				)
				countsAdd := a.Have(
					"so the counting sequence of the product is the sum of those of the factors",
					"«productCounts» = "+
						"λk:num. module_sum(field_ring(K).add, field_ring(K).zero, J, λj:I. «factorCounts»(j, k))",
					Derive(func(b *Argument) {
						b.Do(Funext())
						k := b.FixAs[Nat]("k")
						carrier := b.TermAs[Set[A]]("field_ring(K).carrier")
						add := b.TermAs[Op[A]]("field_ring(K).add")
						zero := b.TermAs[A]("field_ring(K).zero")
						b.Cases(b.TermAs[Bool]("k = 0"))
						b.When(
							"at degree zero every count is zero, and so is their sum",
							func(c *Argument, degreeZero Fact) {
								c.Show(
									"a sum of zeros is zero",
									By(
										degreeZero,
										scalarDomain,
										finiteJ,
										comm_ring.AddMonoidOn.At(scalars),
										comm_ring.ZeroIn.At(scalars),
										finite_sum.ModuleSumConstant.At(carrier, add, zero, J, zero),
										At(comm_monoid.IdentityPowOn.Inst[A](), carrier, add, zero, c.TermAs[Nat]("card(J)"))),
								)
							})
						b.Otherwise(
							"in positive degree the negated trace of the product is the sum of the negated traces",
							func(c *Argument, positive Fact) {
								c.Show(
									"negation passes through the finite sum",
									By(
										positive,
										scalarDomain,
										finiteJ,
										powerTraces.At(k),
										comm_ring.AddGroupOn.At(scalars),
										At(
											finite_sum.ModuleSumNeg.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[I]()),
											c.Term("additive_group(field_ring(K))"),
											J,
											c.Term(
												"λj:I. module_trace(field_ring(K), M(j), monoid_pow(o, identity_map, «factorShifts»(j), k))")),
										At(module_record.AdditiveGroupDef.Inst[A](), scalars),
										group.GroupMulDef.Inst[A](),
										group.GroupOneDef.Inst[A](),
										group.GroupInvDef.Inst[A](),
										group.GroupCarrierDef.Inst[A]()),
								)
							})
					}),
				)
				factorsRecurrence := a.Have(
					"the product of the reciprocal polynomials of the factors satisfies the summed recurrence",
					"series_recurrence(field_ring(K), "+
						"    module_sum(polynomial_ring(field_ring(K)).mul, "+
						"        polynomial_ring(field_ring(K)).one, "+
						"        J, "+
						"        «factorReciprocals»), "+
						"    λk:num. module_sum(field_ring(K).add, field_ring(K).zero, J, λj:I. «factorCounts»(j, k)))",
					By(
						factorReciprocals,
						scalarDomain,
						finiteJ,
						At(ctx.AtTypeVars(RecurrenceFiniteProduct, TypeBinder.BindA[A](), TypeBinder.BindD[I]()),
							scalars, J, reciprocals, a.TermAs[Fun2[I, Nat, A]]("«factorCounts»"))),
				)
				reciprocalsAgree := a.Have(
					"in characteristic zero one recurrence determines one "+
						"polynomial, so the two reciprocal polynomials agree",
					"module_reciprocal_polynomial(field_ring(K), indexed_product_module(J, M), «productShift») = "+
						"module_sum(polynomial_ring(field_ring(K)).mul, "+
						"    polynomial_ring(field_ring(K)).one, "+
						"    J, "+
						"    «factorReciprocals»)",
					By(
						countsAdd,
						scalarDomain,
						characteristic,
						productReciprocal,
						factorsRecurrence,
						formal_series.RecurrenceDeterminesCoefficients.At(
							scalars,
							a.TermAs[Fun[Nat, A]](
								"module_reciprocal_polynomial(field_ring(K), indexed_product_module(J, M), «productShift»)"),
							a.TermAs[Fun[Nat, A]](
								"module_sum(polynomial_ring(field_ring(K)).mul, "+
									"    polynomial_ring(field_ring(K)).one, "+
									"    J, "+
									"    «factorReciprocals»)"),
							a.TermAs[Fun[Nat, A]]("«productCounts»"))),
				)
				factorsPolynomial := a.Have(
					"each reciprocal polynomial of a factor lies in the polynomial ring",
					"∀j:I. j ∈ J ⇒ «factorReciprocals»(j) ∈ polynomial_ring(field_ring(K)).carrier",
					Derive(func(b *Argument) {
						b.FixAs[I]("j")
						inJ := b.Assume()
						b.Show(
							"a polynomial over K is a member of the polynomial ring",
							BySets(factorReciprocals, inJ))
					}),
				)
				evaluation := a.Have(
					"evaluation at 1 is a ring map from the polynomials over K to K",
					"ring_homomorphism(polynomial_ring(field_ring(K)), field_ring(K), «atOne»)",
					By(
						scalarDomain,
						polynomial_evaluation.EvalHomomorphism.At(scalars, a.TermAs[A]("field_ring(K).one")),
						comm_ring.OneIn.At(scalars)),
				)
				evaluatedProduct := a.Have(
					"so it takes the product of the reciprocal polynomials to the product of their values at 1",
					"«atOne»(module_sum(polynomial_ring(field_ring(K)).mul, "+
						"        polynomial_ring(field_ring(K)).one, "+
						"        J, "+
						"        «factorReciprocals»)) = "+
						"module_sum(field_ring(K).mul, field_ring(K).one, J, λj:I. «atOne»(«factorReciprocals»(j)))",
					By(
						evaluation,
						finiteJ,
						factorsPolynomial,
						At(
							ring_homomorphism.Source.Inst(TypeBinder.BindA[Fun[Nat, A]](), TypeBinder.BindB[A]()),
							polynomials,
							scalars,
							atOne),
						At(
							ring_homomorphism.MapOne.Inst(TypeBinder.BindA[Fun[Nat, A]](), TypeBinder.BindB[A]()),
							polynomials,
							scalars,
							atOne),
						At(
							ring_homomorphism.MapMul.Inst(TypeBinder.BindA[Fun[Nat, A]](), TypeBinder.BindB[A]()),
							polynomials,
							scalars,
							atOne),
						At(comm_ring.MulMonoidOn.Inst[Fun[Nat, A]](), polynomials),
						At(
							finite_sum.ModuleSumMonoidHomomorphism.Inst(
								TypeBinder.BindA[Fun[Nat, A]](), TypeBinder.BindB[A](), TypeBinder.BindD[I]()),
							a.TermAs[Set[Fun[Nat, A]]]("polynomial_ring(field_ring(K)).carrier"),
							a.TermAs[Op[Fun[Nat, A]]]("polynomial_ring(field_ring(K)).mul"),
							a.TermAs[Fun[Nat, A]]("polynomial_ring(field_ring(K)).one"),
							a.TermAs[Op[A]]("field_ring(K).mul"),
							a.TermAs[A]("field_ring(K).one"),
							atOne,
							J,
							reciprocals)),
				)
				a.Show(
					"evaluating at 1 gives the determinant of f on one side and "+
						"the product of the determinants of the f(j) on the other",
					By(
						factorReciprocals,
						reciprocalsAgree,
						productReciprocal,
						evaluatedProduct,
						finite_sum.ModuleSumCongruence.At(
							a.TermAs[Op[A]]("field_ring(K).mul"),
							a.TermAs[A]("field_ring(K).one"),
							J,
							a.TermAs[Fun[I, A]]("λj:I. «atOne»(«factorReciprocals»(j))"),
							a.TermAs[Fun[I, A]]("λj:I. module_determinant(field_ring(K), M(j), f(j))"))),
				)
			})
		}),
})}
