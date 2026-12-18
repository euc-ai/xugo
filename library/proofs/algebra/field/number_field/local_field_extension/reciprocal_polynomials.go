// reciprocal_polynomials.go — the reciprocal polynomial of 1 − f for a linear endomorphism f
// of a finite-dimensional vector space: its coefficients satisfy the recurrence of the traces
// of the powers of 1 − f, and its value at 1 is the determinant of f. Multiplying polynomials
// with such recurrences adds their counting sequences.

package local_field_extension

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/characteristic_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// RecurrenceFiniteProduct — if each of finitely many polynomials P(i) satisfies the recurrence
// with counting sequence C(i), their product satisfies it with the sum of the C(i): by
// induction over the index set, the empty product being the unit with zero counts and each new
// factor adding its counts.
var RecurrenceFiniteProduct = recurrenceFiniteProductThm{family.Add(registry.ProofEntry{
	Name: "RecurrenceFiniteProduct",
	Key:  "prop_6b8b40e56b2f3a44",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(D). ∀P C:(D → num → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(J)",
			"∀i:D. i ∈ J ⇒ polynomial_over(R.zero, R.carrier, P(i)) ∧ series_recurrence(R, P(i), C(i))",
		},
		Conclusion: "series_recurrence(R, " +
			"    module_sum(polynomial_ring(R).mul, polynomial_ring(R).one, J, P), " +
			"    λn:num. module_sum(R.add, R.zero, J, λi:D. C(i, n)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[D]],
		P, C *Arrow2[D, Nat, A],
		ring, finite, factors Fact,
	) {
		multiplicative := comm_ring.MulMonoidOn.Read(polynomial.PolynomialRingOn.Read(ring))
		additive := comm_ring.AddMonoidOn.Read(ring)
		pmul := a.TermAs[Fun2[Fun[Nat, A], Fun[Nat, A], Fun[Nat, A]]]("polynomial_ring(R).mul")
		pone := a.TermAs[Fun[Nat, A]]("polynomial_ring(R).one")
		add := a.TermAs[Fun2[A, A, A]]("R.add")
		zero := a.TermAs[A]("R.zero")
		property := a.TermAs[Set[Set[D]]](
			"λU:set(D). " +
				"    series_recurrence(R, " +
				"        module_sum(polynomial_ring(R).mul, polynomial_ring(R).one, U, P), " +
				"        λn:num. module_sum(R.add, R.zero, U, λi:D. C(i, n)))")
		active := a.TermAs[Set[D]]("λi:D. i ∈ J")
		guard := a.Have(
			"the induction only inserts indices in J",
			"finite(J) ∧ (∀i:D. i ∈ J ⇒ i ∈ J)",
			By(finite))
		a.Show(
			"induct over the finitely many factors",
			ByInduction(At(finite_set.FiniteInductFreshOn, property, active, J), guard,
				Case(
					"the empty product is the unit with zero counting sequence",
					Derive(func(b *Argument) {
						zeroCounts := b.Have(
							"each coefficient of the empty sum is zero",
							"∀n:num. module_sum(R.add, R.zero, ∅, λi:D. C(i, n)) = R.zero",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("n")
								coefficients := c.TermAs[Fun[D, A]]("λi:D. C(i, n)")
								c.Show(
									"evaluate the empty sum",
									By(At(finite_sum.ModuleSumEmpty, add, zero, coefficients)))
							}))
						b.Show(
							"the unit satisfies the zero-count recurrence",
							By(
								ring,
								zeroCounts,
								At(finite_sum.ModuleSumEmpty, pmul, pone, P),
								formal_series.RecurrenceUnit,
								polynomial.PolynomialRingDef.At(R),
								module_record.RingOneDef))
					})),
				Case(
					"adjoining a factor multiplies polynomials and adds counts",
					Derive(func(b *Argument) {
						x := b.FixAs[D]("x")
						t := b.FixAs[Set[D]]("t")
						step := b.Assume()
						inserted := b.Have(
							"the enlarged set lies in the allowed set",
							"insert(x, t) ⊆ J",
							BySets(step))
						carriers := b.Have(
							"each polynomial and count belongs to its respective ring",
							"∀i:D. i ∈ insert(x, t) ⇒ P(i) ∈ polynomial_ring(R).carrier ∧ (∀n:num. C(i, n) ∈ R.carrier)",
							Derive(func(c *Argument) {
								i := c.FixAs[D]("i")
								inInsert := c.Assume()
								inJ := c.Have(
									"the enlarged set only uses active factors",
									"i ∈ J",
									BySets(inserted, inInsert))
								p := c.TermAs[Fun[Nat, A]]("P(i)")
								m := c.TermAs[Fun[Nat, A]]("C(i)")
								c.Show(
									"read membership from the polynomial carrier and the recurrence",
									BySets(
										inJ,
										factors.At(i),
										formal_series.SeriesRecurrenceDef.At(R, p, m),
										polynomial.PolynomialRingDef.At(R),
									))
							}))
						p := b.TermAs[Fun[Nat, A]]("P(x)")
						q := b.TermAs[Fun[Nat, A]]("module_sum(polynomial_ring(R).mul, polynomial_ring(R).one, t, P)")
						m := b.TermAs[Fun[Nat, A]]("C(x)")
						k := b.TermAs[Fun[Nat, A]]("λn:num. module_sum(R.add, R.zero, t, λi:D. C(i, n))")
						product := b.Have(
							"the new factor multiplies the previous polynomial product",
							"module_sum(polynomial_ring(R).mul, polynomial_ring(R).one, insert(x, t), P) = "+
								"polynomial_mul(P(x), module_sum(polynomial_ring(R).mul, polynomial_ring(R).one, t, P))",
							BySets(
								step,
								carriers,
								At(finite_sum.ModuleSumInsert.Read(multiplicative), t, x, P),
								polynomial.PolynomialRingDef.At(R),
								module_record.RingMulDef))
						counts := b.Have(
							"the new count adds to the previous sum at each degree",
							"∀n:num. "+
								"    module_sum(R.add, R.zero, insert(x, t), λi:D. C(i, n)) = "+
								"    R.add(C(x, n), module_sum(R.add, R.zero, t, λi:D. C(i, n)))",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("n")
								coefficients := c.TermAs[Fun[D, A]]("λi:D. C(i, n)")
								c.Show(
									"split off the summand at the new index",
									BySets(step, carriers, At(finite_sum.ModuleSumInsert.Read(additive), t, x, coefficients)))
							}))
						newestFactor := b.Have(
							"the new index contributes its recurrence",
							"series_recurrence(R, P(x), C(x))",
							By(step, factors.At(x)))
						earlierProduct := b.Have(
							"the induction hypothesis gives the recurrence of the previous product",
							"series_recurrence(R, "+
								"    module_sum(polynomial_ring(R).mul, polynomial_ring(R).one, t, P), "+
								"    λn:num. module_sum(R.add, R.zero, t, λi:D. C(i, n)))",
							By(step))
						recurrence := b.Have(
							"the recurrence of a product adds the two counting sequences",
							"series_recurrence(R, "+
								"    polynomial_mul(P(x), module_sum(polynomial_ring(R).mul, polynomial_ring(R).one, t, P)), "+
								"    λn:num. R.add(C(x, n), module_sum(R.add, R.zero, t, λi:D. C(i, n))))",
							By(ring, newestFactor, earlierProduct, At(formal_series.RecurrenceProduct, R, p, q, m, k)))
						b.Show(
							"substitute the enlarged product and sum into the recurrence",
							By(product, counts, recurrence))
					})),
			))
	}),
})}

// ReciprocalPolynomialOfShift — for a linear endomorphism f of a finite-dimensional vector space
// M over a field K, the reciprocal polynomial of 1 − f is a polynomial over K whose
// coefficients satisfy the recurrence of the traces of the powers of 1 − f, and its value at 1
// is the determinant of f. In an indexed basis it is the reciprocal polynomial of the matrix
// of 1 − f, which has these properties, and its value at 1 is the determinant of the matrix of
// 1 − (1 − f) = f.
var ReciprocalPolynomialOfShift = reciprocalPolynomialOfShiftThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalPolynomialOfShift",
	Key:  "prop_8a9a28fb4aaf3828",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀M:module_ops(A, B). ∀f:(B → B).",
		Hypotheses: []string{
			"field_on(K)",
			"module_on(field_ring(K), M)",
			"finite_dimensional(field_ring(K), M)",
			"module_homomorphism(field_ring(K), M, M, f)",
		},
		Conclusion: "polynomial_over(field_ring(K).zero, " +
			"    field_ring(K).carrier, " +
			"    module_reciprocal_polynomial(field_ring(K), M, λv:B. v + -f(v))) ∧ " +
			"series_recurrence(field_ring(K), " +
			"    module_reciprocal_polynomial(field_ring(K), M, λv:B. v + -f(v)), " +
			"    λk:num. " +
			"        COND(k = 0, " +
			"            field_ring(K).zero, " +
			"            field_ring(K).neg(module_trace(field_ring(K), " +
			"                    M, " +
			"                    monoid_pow(o, identity_map, λv:B. v + -f(v), k))))) ∧ " +
			"polynomial_eval(module_reciprocal_polynomial(field_ring(K), M, λv:B. v + -f(v)), " +
			"    field_ring(K).one) = " +
			"module_determinant(field_ring(K), M, f)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			M *Expr[ModuleOps[A, B]],
			f *Arrow[B, B],
			isField, kModule, finiteDimensional, linear Fact,
		) {
			scalars := a.TermAs[RingOps[A]]("field_ring(K)")
			identity := a.TermAs[Fun[B, B]]("identity_map")
			shift := a.TermAs[Fun[B, B]]("λv:B. v + -f(v)")
			shiftLinear := a.Have(
				"the identity, the shift 1 − f and the shift of the shift are linear",
				"module_homomorphism(field_ring(K), M, M, identity_map) ∧ "+
					"module_homomorphism(field_ring(K), M, M, λv:B. v + -f(v)) ∧ "+
					"module_homomorphism(field_ring(K), M, M, λv:B. v + -(v + -f(v)))",
				By(
					kModule,
					linear,
					module_homomorphism.HomIdentity.At(scalars, M),
					module_homomorphism.HomDiff.At(scalars, M, M, identity, f),
					module_homomorphism.HomDiff.At(scalars, M, M, identity, shift),
					functions.IdentityApply.Inst[B]()),
			)
			basisExists := a.Have(
				"M has an indexed basis",
				"∃n:num. ∃e:(num → B). indexed_module_basis(field_ring(K), M, n, e)",
				By(
					Normalized,
					finiteDimensional,
					module_dimension.FiniteDimensionalDef.At(scalars, M),
					At(
						linear_independence.FiniteBasisIndexed.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						scalars,
						M)),
			)
			someReciprocal := a.Have(
				"so some indexed basis gives a reciprocal polynomial of the matrix of 1 − f",
				"∃p:(num → A). ∃n:num. ∃e:(num → B). "+
					"    indexed_module_basis(field_ring(K), M, n, e) ∧ "+
					"    p = "+
					"    matrix_reciprocal_polynomial(field_ring(K), "+
					"        n, "+
					"        module_basis_matrix(field_ring(K), M, n, e, λv:B. v + -f(v)))",
				By(basisExists),
			)
			n, e, basis := a.Obtain2As[Nat, Fun[Nat, B]](
				"take a basis e of length n in which the reciprocal polynomial of 1 − f is that of its matrix",
				"∃n:num. ∃e:(num → B). "+
					"    indexed_module_basis(field_ring(K), M, n, e) ∧ "+
					"    module_reciprocal_polynomial(field_ring(K), M, λv:B. v + -f(v)) = "+
					"    matrix_reciprocal_polynomial(field_ring(K), "+
					"        n, "+
					"        module_basis_matrix(field_ring(K), M, n, e, λv:B. v + -f(v)))",
				By(
					someReciprocal,
					At(
						characteristic_polynomial.ModuleReciprocalPolynomialDef.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						scalars,
						M,
						shift)),
				Named("n", "e"),
			)
			shiftMatrix := a.TermAs[Fun2[Nat, Nat, A]](
				"module_basis_matrix(field_ring(K), M, n, e, λv:B. v + -f(v))")
			matrixOver := a.Have(
				"K is commutative and the matrix of 1 − f has entries in K",
				"comm_ring_on(field_ring(K)) ∧ "+
					"matrix_over(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, λv:B. v + -f(v)))",
				By(
					isField,
					shiftLinear,
					basis,
					At(field.RingOn.Inst[A](), K),
					linear_determinant.ModuleBasisMatrixOver.At(scalars, M, n, e, shift)),
			)
			inPolynomialRing := a.Have(
				"its reciprocal polynomial, the determinant of a "+
					"matrix of polynomials, lies in the polynomial ring",
				"module_reciprocal_polynomial(field_ring(K), M, λv:B. v + -f(v)) ∈ "+
					"polynomial_ring(field_ring(K)).carrier",
				By(
					matrixOver,
					basis,
					At(characteristic_polynomial.MatrixReciprocalPolynomialDef.Inst[A](), scalars, n, shiftMatrix),
					At(characteristic_polynomial.ReciprocalPencilOver.Inst[A](), scalars, n, shiftMatrix),
					At(
						determinant.DeterminantInCarrier.Inst[Fun[Nat, A]](),
						a.Term("polynomial_ring(field_ring(K))"),
						n,
						a.TermAs[Fun3[Nat, Nat, Nat, A]](
							"matrix_reciprocal_pencil(field_ring(K), "+
								"    n, "+
								"    module_basis_matrix(field_ring(K), M, n, e, λv:B. v + -f(v)))")),
					At(polynomial.PolynomialRingOn.Inst[A](), scalars)),
			)
			polynomialOver := a.Have(
				"so it is a polynomial over K",
				"polynomial_over(field_ring(K).zero, "+
					"    field_ring(K).carrier, "+
					"    module_reciprocal_polynomial(field_ring(K), M, λv:B. v + -f(v)))",
				BySets(inPolynomialRing),
			)
			powerTraces := a.Have(
				"the traces of the powers of 1 − f are those of the powers of its matrix",
				"(λk:num. "+
					"    COND(k = 0, "+
					"        field_ring(K).zero, "+
					"        field_ring(K).neg(module_trace(field_ring(K), "+
					"                M, "+
					"                monoid_pow(o, identity_map, λv:B. v + -f(v), k))))) = "+
					"λk:num. "+
					"    COND(k = 0, "+
					"        field_ring(K).zero, "+
					"        field_ring(K).neg(matrix_trace(field_ring(K), "+
					"                n, "+
					"                matrix_pow(field_ring(K), "+
					"                    n, "+
					"                    module_basis_matrix(field_ring(K), M, n, e, λv:B. v + -f(v)), "+
					"                    k))))",
				Derive(func(b *Argument) {
					b.Do(Funext())
					k := b.FixAs[Nat]("k")
					b.Show(
						"the trace of a power is the trace of the matrix power",
						By(
							kModule,
							shiftLinear,
							basis,
							At(
								b.Ctx().AtTypeVars(PowerTraceMatrix, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								scalars,
								M,
								n,
								k,
								e,
								shift)),
					)
				}),
			)
			recurrence := a.Have(
				"so its coefficients satisfy the recurrence of the traces of the powers of 1 − f",
				"series_recurrence(field_ring(K), "+
					"    module_reciprocal_polynomial(field_ring(K), M, λv:B. v + -f(v)), "+
					"    λk:num. "+
					"        COND(k = 0, "+
					"            field_ring(K).zero, "+
					"            field_ring(K).neg(module_trace(field_ring(K), "+
					"                    M, "+
					"                    monoid_pow(o, identity_map, λv:B. v + -f(v), k)))))",
				By(
					powerTraces,
					matrixOver,
					basis,
					At(characteristic_polynomial.ReciprocalPolynomialTraces.Inst[A](), scalars, n, shiftMatrix)),
			)
			identityMatrix := a.Have(
				"the matrix of the identity is the identity matrix",
				"module_basis_matrix(field_ring(K), M, n, e, identity_map) = matrix_identity(field_ring(K), n)",
				By(
					kModule,
					basis,
					linear_determinant.ModuleBasisMatrixAsChange.At(scalars, M, n, e, identity),
					linear_determinant.BasisChangeIdentity.At(scalars, M, n, e),
					functions.IdentityApply.Inst[B]()),
			)
			doubleShiftMatrix := a.Have(
				"so the matrix of 1 − (1 − f) is the identity matrix minus the matrix of 1 − f",
				"module_basis_matrix(field_ring(K), M, n, e, λv:B. v + -(v + -f(v))) = "+
					"matrix_sub(field_ring(K), "+
					"    matrix_identity(field_ring(K), n), "+
					"    module_basis_matrix(field_ring(K), M, n, e, λv:B. v + -f(v)))",
				By(
					identityMatrix,
					kModule,
					shiftLinear,
					basis,
					At(a.Ctx().AtTypeVars(BasisMatrixDifference, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						scalars, M, n, e, identity, shift),
					functions.IdentityApply.Inst[B]()),
			)
			doubleShift := a.Have(
				"1 − (1 − f) is f on M",
				"∀u:B. u ∈ M.carrier ⇒ u + -(u + -f(u)) = f(u)",
				Derive(func(b *Argument) {
					u := b.FixAs[B]("u")
					inM := b.Assume()
					fu := f.Apply(u)
					imageIn := b.Have(
						"f(u) lies in M",
						"f(u) ∈ M.carrier",
						By(inM, linear, module_homomorphism.HomIn.At(scalars, M, M, f, u)),
					)
					additive := b.Term("module_additive_group(M)")
					b.Show(
						"u − (u − f(u)) = f(u) in the additive group of M",
						By(
							inM,
							imageIn,
							kModule,
							module.AddGroupOn.At(scalars, M),
							At(module_record.ModuleAdditiveGroupFields.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), M),
							At(group.InvIn.Inst[B](), additive, u),
							At(group.InvIn.Inst[B](), additive, fu),
							At(group.InvInvOn.Inst[B](), additive, fu),
							At(group.InvMulOn.Inst[B](), additive, u, b.TermAs[B]("-f(u)")),
							module.AddComm.At(scalars, M, fu, b.TermAs[B]("-u")),
							At(group.MulInvCancelLeftOn.Inst[B](), additive, u, fu)),
					)
				}),
			)
			valueAtOne := a.Have(
				"at 1 the reciprocal polynomial of 1 − f is the determinant "+
					"of the matrix of 1 − (1 − f), which is the determinant of f",
				"polynomial_eval(module_reciprocal_polynomial(field_ring(K), M, λv:B. v + -f(v)), "+
					"    field_ring(K).one) = "+
					"module_determinant(field_ring(K), M, f)",
				By(
					doubleShift,
					doubleShiftMatrix,
					matrixOver,
					isField,
					kModule,
					finiteDimensional,
					linear,
					shiftLinear,
					basis,
					At(characteristic_polynomial.ReciprocalPolynomialAtOne.Inst[A](), scalars, n, shiftMatrix),
					linear_determinant.LinearDeterminantFromBasis.At(
						K, M, a.TermAs[Fun[B, B]]("λv:B. v + -(v + -f(v))"), n, e),
					linear_determinant.LinearDeterminantCongruence.At(
						K, M, a.TermAs[Fun[B, B]]("λv:B. v + -(v + -f(v))"), f),
					At(field.FieldRingDef.Inst[A](), K)),
			)
			a.Show(
				"the three properties together",
				By(polynomialOver, recurrence, valueAtOne),
			)
		}),
})}
