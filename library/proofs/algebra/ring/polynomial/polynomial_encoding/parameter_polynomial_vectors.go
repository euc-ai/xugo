package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	fm "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	pf "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_formula"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ParameterPolynomialVectors uses one block of fixed coefficients for a finite
// family of univariate polynomials with parameter-polynomial coefficients.
// The specialized vectors have a common cutoff and depend only on variables
// below the end of that block.
var ParameterPolynomialVectors = parameterPolynomialVectorsThm{family.Add(registry.ProofEntry{
	Name: "ParameterPolynomialVectors",
	Key:  "prop_df936d8675012a69",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "Z", Text: "restrict_ring(integer_polynomial_ring, polynomial_algebra(int_ring, 𝕌))"},
		{Name: "B", Text: "polynomial_ring(«Z»)"},
		{Name: "val", Text: "λρ:(num → A). λp:(num → (num → num) → int). λj:num. " +
			"    integer_polynomial_eval(R, ρ, p(j))"},
		{Name: "actual", Text: "λρ:(num → A). λi:C. λj:num. " +
			"    polynomial_value(R, P(i, j), decode_tuple(R, n, x, ρ))"},
		{Name: "all", Text: "λρ:(num → A). ∀j:num. ρ(j) ∈ R.carrier"},
		{Name: "match", Text: "λb:num. λσ:(num → A). λρ:(num → A). ∀j:num. c ≤ j ∧ j < b ⇒ ρ(j) = σ(j)"},
	},
		Binders: "∀R:ring_ops(A). ∀S:set(C). ∀n x c:num. ∀P:(C → num → (num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(S)",
			"x + n ≤ c",
			"∀i:C. i ∈ S ⇒ P(i) ∈ polynomial_ring(polynomial_algebra_ring(R, {k:num | k < n})).carrier",
		},
		Conclusion: "∃b D:num. ∃σ:(num → A). ∃K:(C → num → (num → num) → int). " +
			"    c ≤ b ∧ " +
			"    «all»(σ) ∧ " +
			"    (∀i:C. i ∈ S ⇒ K(i) ∈ «B».carrier) ∧ " +
			"    (∀ρ τ:(num → A). ∀i:C. " +
			"        (∀j:num. j < b ⇒ ρ(j) = τ(j)) ∧ i ∈ S ⇒ «val»(ρ, K(i)) = «val»(τ, K(i))) ∧ " +
			"    (∀ρ:(num → A). ∀i:C. " +
			"        «all»(ρ) ∧ «match»(b, σ, ρ) ∧ i ∈ S ⇒ " +
			"        «val»(ρ, K(i)) = «actual»(ρ, i) ∧ vec⟨D⟩(R.zero, «actual»(ρ, i)))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		S *Expr[Set[C]],
		n, x, c *Expr[Nat],
		P *Expr[Fun[C, Fun[Nat, Fun[Fun[Nat, Nat], A]]]],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the scalar ring is commutative",
			"there are finitely many vectors",
			"the fixed block follows the coordinates",
			"each vector is a polynomial over the parameter polynomials")
		type parameterPolynomial = Fun[Fun[Nat, Nat], A]
		coefficientRing := a.TermAs[module_record.RingOps[parameterPolynomial]](
			"polynomial_algebra_ring(R, {k:num | k < n})")
		below := a.TermAs[Set[Nat]]("{k:num | k < n}")
		tails := a.Have(
			"and each vector vanishes from some index on",
			"∀i:C. i ∈ S ⇒ ∃k:num. ∀j:num. k ≤ j ⇒ P(i, j) = λm:(num → num). R.zero",
			Derive(func(b *Argument) {
				i := b.FixAs[C]("i")
				in := b.Assume()
				b.Show(
					"a polynomial vanishes from some index on, at the zero of the coefficient ring",
					By(
						in,
						h[3].At(i),
						polynomial.PolynomialRingCarrier.At(
							coefficientRing, b.TermAs[Fun[Nat, parameterPolynomial]]("P(i)")),
						pa.PolynomialAlgebraRingDef.At(R, below),
						fm.FunZeroDef))
			}))
		cut, limits := a.ObtainAs[Fun[C, Nat]](
			"choose an individual cutoff for each parameter vector",
			"∃d:(C → num). ∀i:C. i ∈ S ⇒ ∀j:num. d(i) ≤ j ⇒ P(i, j) = λm:(num → num). R.zero",
			By(
				tails,
				functions.ChooseOn.At(
					a.TermAs[Fun2[C, Nat, Bool]]("λi:C. λk:num. ∀j:num. k ≤ j ⇒ P(i, j) = λm:(num → num). R.zero"), S)))
		dDef := a.Let("D", a.Term("nat_sum(S, d)"))
		D := a.TermAs[Nat]("D")
		tail := a.Have(
			"the sum of all cutoffs is a cutoff for every vector",
			"∀i:C. ∀j:num. i ∈ S ∧ D ≤ j ⇒ P(i, j) = λm:(num → num). R.zero",
			Derive(func(b *Argument) {
				i := b.FixAs[C]("i")
				b.FixAs[Nat]("j")
				in := b.Assume()
				small := b.Have(
					"the individual cutoff is bounded by their sum",
					"d(i) ≤ D",
					By(Normalized, in, dDef, h[1], nat_sum.TermLeSum.At(cut, S, i)))
				past := b.Have(
					"the coefficient lies in this individual tail",
					"d(i) ≤ j",
					ByArith(in, small))
				b.Show(
					"use the zero tail",
					By(past, in, limits.At(i)))
			}))
		rect := a.TermAs[Set[Prod[C, Nat]]]("set_cross(S, {j:num | j < D})")
		degrees := a.TermAs[Set[Nat]]("{j:num | j < D}")
		coeffs := a.TermAs[Fun[Prod[C, Nat], Fun[Fun[Nat, Nat], A]]]("λp:prod(C, num). P(fst(p), snd(p))")
		finite := a.Have(
			"the active coefficient rectangle is finite",
			"finite(set_cross(S, {j:num | j < D}))",
			By(h[1], num_segment.FiniteBelowStrict.At(D), finite_set.FiniteProduct.At(S, degrees)))
		over := a.Have(
			"every cell of the rectangle is a parameter polynomial",
			Statement{
				Binders: "∀p:prod(C, num).",
				Hypotheses: []string{
					"p ∈ set_cross(S, {j:num | j < D})",
				},
				Conclusion: "P(fst(p), snd(p)) ∈ polynomial_algebra(R, {k:num | k < n})",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Prod[C, Nat]]("p")
				inside := b.Assume()
				b.Show(
					"the polynomial at the projected row has its coefficients in the coefficient ring",
					By(
						inside,
						set_product.InCrossProjections.At(S, degrees, p),
						h[3].At(b.TermAs[C]("fst(p)")),
						polynomial.PolynomialRingCarrier.At(coefficientRing,
							b.TermAs[Fun[Nat, parameterPolynomial]]("P(fst(p))")),
						pa.PolynomialAlgebraRingDef.At(R, below)))
			}))
		b, sigma, _, system := a.Obtain3As[Nat, Fun[Nat, A], Fun[Prod[C, Nat], IntegerPolynomial]](
			"encode the rectangular family of scalar coefficients",
			"∃b:num. ∃σ:(num → A). ∃T:(prod(C, num) → (num → num) → int). "+
				"    c ≤ b ∧ "+
				"    «all»(σ) ∧ "+
				"    (∀p:prod(C, num). "+
				"        p ∈ set_cross(S, {j:num | j < D}) ⇒ "+
				"        integer_polynomial(T(p)) ∧ integer_polynomial_vars(T(p)) ⊆ {k:num | k < b}) ∧ "+
				"    (∀ρ:(num → A). ∀p:prod(C, num). "+
				"        «all»(ρ) ∧ «match»(b, σ, ρ) ∧ p ∈ set_cross(S, {j:num | j < D}) ⇒ "+
				"        integer_polynomial_eval(R, ρ, T(p)) = "+
				"        polynomial_value(R, P(fst(p), snd(p)), decode_tuple(R, n, x, ρ)))",
			By(h[0], h[2], finite, over, At(IndexedParameterExpressions, R, rect, n, x, c, coeffs)))
		laws := a.Conjuncts(
			system,
			"the coefficient block extends its origin",
			"its assignment has scalar values",
			"the coefficient codes are valid with bounded support",
			"the codes give the scalar coefficients")
		K, kDef := a.LetAs[Fun[C, Fun[Nat, IntegerPolynomial]]](
			"K", "λi:C. λj:num. COND(j < D, T((i, j)), «Z».zero)")
		exprRing := a.TermAs[module_record.RingOps[IntegerPolynomial]]("«Z»")
		zero := a.TermAs[IntegerPolynomial]("«Z».zero")
		carrier := a.TermAs[Set[IntegerPolynomial]]("«Z».carrier")
		active := a.Have(
			"an active row and degree index a coefficient code",
			"∀i:C. ∀j:num. i ∈ S ∧ j < D ⇒ (i, j) ∈ set_cross(S, {k:num | k < D})",
			Derive(func(v *Argument) {
				i := v.FixAs[C]("i")
				j := v.FixAs[Nat]("j")
				in := v.Assume()
				v.Show(
					"the pair lies in the rectangle",
					BySets(in, set_product.InCross.At(S, degrees, i, j)))
			}))
		zeroIn := a.Have(
			"zero belongs to the ring of integer expressions",
			"«Z».zero ∈ «Z».carrier",
			By(pf.ParameterRingCommutative.At(a.TermAs[Set[Nat]]("𝕌")), comm_ring.ZeroIn.At(exprRing)))
		zp := a.Have(
			"the zero coordinate expression evaluates to the scalar zero",
			"∀ρ:(num → A). integer_polynomial_eval(R, ρ, «Z».zero) = R.zero",
			a.ForEach(func(rho *Expr[Fun[Nat, A]]) Action {
				return By(
					pf.ZeroPolynomialValue.At(R, rho),
					pf.IntegerPolynomialRingOperations,
					module_record.RestrictRingDef)
			}))
		finiteVectors := a.Have(
			"padding the expressions by zero gives symbolic univariate polynomials",
			"∀i:C. i ∈ S ⇒ K(i) ∈ «B».carrier",
			Derive(func(v *Argument) {
				i := v.FixAs[C]("i")
				row := v.Assume()
				p := v.TermAs[Fun[Nat, IntegerPolynomial]]("K(i)")
				values := v.Have(
					"all coefficients are symbolic scalars",
					"∀j:num. K(i, j) ∈ «Z».carrier",
					Simp(Fwd(kDef)),
					Derive(func(q *Argument) {
						j := q.FixAs[Nat]("j")
						q.Cases(q.Term("j < D"))
						q.When(
							"take the code inside the rectangle",
							func(z *Argument, yes Fact) {
								z.Show(
									"an integer polynomial is a scalar expression",
									BySets(
										yes,
										row,
										active.At(i, j),
										laws[2].At(z.TermAs[Prod[C, Nat]]("(i, j)")),
										pf.IntegerPolynomialDef))
							})
						q.Otherwise(
							"use zero in the tail",
							func(z *Argument, no Fact) {
								z.Show(
									"the padded value is in the coefficient ring",
									By(no, zeroIn))
							})
					}))
				tails := v.Have(
					"the padded vector vanishes from D onward",
					"∀j:num. D ≤ j ⇒ K(i, j) = «Z».zero",
					Simp(Fwd(kDef)),
					Derive(func(q *Argument) {
						q.FixAs[Nat]("j")
						past := q.Assume()
						out := q.Have(
							"the index lies outside the code rectangle",
							"¬(j < D)",
							ByArith(past))
						q.Show(
							"use zero padding",
							By(out))
					}))
				bounded := v.Have(
					"the expression vector has length D",
					"vec⟨D⟩(«Z».zero, K(i))",
					By(tails, vec_space.VecDef.AsFact().At(zero, D, p)))
				v.Show(
					"use the finite coefficient representation",
					BySets(
						values,
						bounded,
						polynomial.PolynomialOverDef.At(zero, carrier, p),
						polynomial.PolynomialRingDef.At(exprRing)))
			}))
		fresh := a.Have(
			"these expression vectors read only names before b",
			"∀ρ τ:(num → A). ∀i:C. (∀j:num. j < b ⇒ ρ(j) = τ(j)) ∧ i ∈ S ⇒ «val»(ρ, K(i)) = «val»(τ, K(i))",
			Derive(func(v *Argument) {
				rho := v.FixAs[Fun[Nat, A]]("ρ")
				tau := v.FixAs[Fun[Nat, A]]("τ")
				i := v.FixAs[C]("i")
				given := v.Assume()
				v.Show(
					"compare the two assignments coefficient by coefficient",
					Simp(Fwd(kDef)),
					Funext(),
					Derive(func(z *Argument) {
						j := z.FixAs[Nat]("j")
						z.Cases(z.Term("j < D"))
						z.When(
							"the coefficient is a code",
							func(q *Argument, inside Fact) {
								p := q.TermAs[IntegerPolynomial]("T((i, j))")
								pair := q.TermAs[Prod[C, Nat]]("(i, j)")
								agree := q.Have(
									"all variables of this code see the same assignment",
									"∀v:num. v ∈ integer_polynomial_vars(T((i, j))) ⇒ ρ(v) = τ(v)",
									BySets(given, inside, active.At(i, j), laws[2].At(pair)))
								q.Show(
									"evaluation respects agreement on a polynomial's variables",
									By(inside, agree, pf.EvaluationCongruence.At(R, rho, tau, p)))
							})
						z.Otherwise(
							"both evaluations read zero",
							func(q *Argument, out Fact) {
								q.Show(
									"zero has a constant value",
									By(out, zp.At(rho), zp.At(tau)))
							})
					}))
			}))
		semantic := a.Have(
			"the expression vectors specialize to their parameter values with the common cutoff",
			Statement{
				Binders: "∀ρ:(num → A). ∀i:C.",
				Hypotheses: []string{
					"«all»(ρ)",
					"«match»(b, σ, ρ)",
					"i ∈ S",
				},
				Conclusion: "«val»(ρ, K(i)) = «actual»(ρ, i) ∧ vec⟨D⟩(R.zero, «actual»(ρ, i))",
			},
			Derive(func(v *Argument) {
				rho := v.FixAs[Fun[Nat, A]]("ρ")
				i := v.FixAs[C]("i")
				given := v.Assume()
				zeroTail := v.Have(
					"all high coefficients have value zero",
					"∀j:num. D ≤ j ⇒ «actual»(ρ, i, j) = R.zero",
					v.ForEach(func(j *Expr[Nat]) Action {
						return By(
							Normalized,
							given,
							tail.At(i, j),
							PolynomialValueZero.At(R, v.TermAs[Fun[Nat, A]]("decode_tuple(R, n, x, ρ)")))
					}))
				equal := v.Have(
					"every coefficient of the specialized vector is the desired scalar value",
					"«val»(ρ, K(i)) = «actual»(ρ, i)",
					Simp(Fwd(kDef)),
					Funext(),
					Derive(func(q *Argument) {
						j := q.FixAs[Nat]("j")
						q.Cases(q.Term("j < D"))
						q.When(
							"test an active coefficient",
							func(z *Argument, inside Fact) {
								pair := z.TermAs[Prod[C, Nat]]("(i, j)")
								z.Show(
									"use the value of the code at this cell",
									By(given, inside, active.At(i, j), laws[3].At(rho, pair), pairs.Fst.At(i, j), pairs.Snd.At(i, j)))
							})
						q.Otherwise(
							"test a padded coefficient",
							func(z *Argument, out Fact) {
								past := z.Have(
									"the coefficient lies past the cutoff",
									"D ≤ j",
									ByArith(out))
								z.Show(
									"both coefficients vanish",
									By(out, past, zeroTail.At(j), zp.At(rho)))
							})
					}))
				v.Show(
					"combine the equality and the finite length",
					By(
						equal,
						zeroTail,
						vec_space.VecDef.AsFact().At(v.TermAs[A]("R.zero"), D, v.TermAs[Fun[Nat, A]]("«actual»(ρ, i)"))))
			}))
		a.Show(
			"use the same fixed coefficient assignment and cutoff for all vectors",
			Witness(b),
			Witness(D),
			Witness(sigma),
			Witness(K),
			By(laws[0], laws[1], finiteVectors, fresh, semantic))
	})})}
