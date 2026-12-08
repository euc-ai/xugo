package polynomial_system_descent

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/homogeneous_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"

	// algebraically_closed_field_transfer states EmbeddingElementary, which ByElementarity's
	// embedding mode reads by name: the import keeps this chapter above it in Go's import graph.
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraically_closed_field_transfer"
)

// PolynomialSystemDef — A tuple satisfying a finite list of equations and a finite list of inequations.
var PolynomialSystemDef = polynomialSystemDefThm{family.Define(registry.DefEntry{
	Name:  "PolynomialSystemDef",
	Const: "polynomial_system_solution",
	Type: "ring_ops(A) → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → (num → num) → A) → " +
		"(num → (num → num) → A) → " +
		"(num → A) → " +
		"bool",
	Key: "prop_cac2de71f4de8b97",
	Equations: []string{
		"∀R:ring_ops(A). ∀n r s:num. ∀P Q:(num → (num → num) → A). ∀x:(num → A). " +
			"    polynomial_system_solution(R, n, r, s, P, Q, x) ⇔ " +
			"    ring_tuple(R, n, x) ∧ " +
			"    (∀j:num. j < r ⇒ polynomial_value(R, P(j), x) = R.zero) ∧ " +
			"    (∀j:num. j < s ⇒ polynomial_value(R, Q(j), x) ≠ R.zero)",
	},
})}

// SolutionDescent — finite polynomial systems with inequations descend along algebraically closed
// embeddings: both systems read as one formula with P and Q its parameters, bounded at the common
// degree bound of their memberships, encoded in one environment over F and their images in its
// image over G, and algebraically_closed_field_transfer.EmbeddingElementary makes the embedding
// elementary at it.
var SolutionDescent = solutionDescentThm{family.Add(registry.ProofEntry{
	Name: "SolutionDescent",
	Key:  "prop_b241084949111f6d",
	Reading: "The system over G applies i to every coefficient of P and Q. " +
		"Solvability goes both ways, inequations included, because i embeds one " +
		"algebraically closed field elementarily in the other. With no constraints " +
		"the zero tuple is a solution; dimension zero leaves only constant conditions.",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀G:field_ops(B). " +
			"∀i:(A → B). " +
			"∀n r s:num. " +
			"∀P Q:(num → (num → num) → A).",
		Hypotheses: []string{
			"algebraically_closed_field_on(F)",
			"algebraically_closed_field_on(G)",
			"ring_homomorphism(field_ring(F), field_ring(G), i)",
			"∀j:num. j < r ⇒ P(j) ∈ polynomial_algebra(field_ring(F), {v:num | v < n})",
			"∀j:num. j < s ⇒ Q(j) ∈ polynomial_algebra(field_ring(F), {v:num | v < n})",
		},
		Conclusion: "(∃y:(num → B). " +
			"    polynomial_system_solution(field_ring(G), " +
			"        n, " +
			"        r, " +
			"        s, " +
			"        λj:num. λm:(num → num). i(P(j, m)), " +
			"        λj:num. λm:(num → num). i(Q(j, m)), " +
			"        y)) ⇔ " +
			"∃x:(num → A). polynomial_system_solution(field_ring(F), n, r, s, P, Q, x)",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		G *Expr[FieldOps[B]],
		i *Arrow[A, B],
		n, r, s *Expr[Nat],
		P, Q *Arrow2[Nat, Fun[Nat, Nat], A],
		closedF algebraic_closure.AlgebraicallyClosedFieldFact[on.F],
		closedG algebraic_closure.AlgebraicallyClosedFieldFact[on.G],
		hom, pIn, qIn Fact,
	) {
		a.Show(
			"solvable over G exactly when over F, i being elementary "+
				"(algebraically_closed_field_transfer.EmbeddingElementary)",
			ByElementarity(nil, closedF, closedG, hom, pIn, qIn))
	}),
})}

// NonzeroSolutionDescent — forms P(j) over an algebraically closed field M,
// carried by a ring homomorphism σ into a field K, with a common zero y in K
// that is 1 at a variable i ≤ n and zero past n, have a common zero x in M
// with a nonzero coordinate. K maps into an algebraically closed field L
// (algebraic_closure.ClosedFieldEmbedding), where the image of y solves the
// system P(j) = 0, Xᵢ ≠ 0 carried along σ, and SolutionDescent brings a
// solution of the system down to M.
var NonzeroSolutionDescent = nonzeroSolutionDescentThm{family.Add(registry.ProofEntry{
	Name: "NonzeroSolutionDescent",
	Key:  "prop_aedf226c8e8422e5",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). " +
			"∀K:field_ops(B). " +
			"∀σ:(A → B). " +
			"∀n r i:num. " +
			"∀P:(num → (num → num) → A). " +
			"∀y:(num → B).",
		Hypotheses: []string{
			"algebraically_closed_field_on(M)",
			"field_on(K)",
			"ring_homomorphism(field_ring(M), field_ring(K), σ)",
			"i ≤ n",
			"∀v:num. y(v) ∈ K.carrier",
			"y(i) = K.one",
			"∀v:num. n < v ⇒ y(v) = K.zero",
			"∀j:num. j < r ⇒ P(j) ∈ polynomial_algebra(field_ring(M), {v:num | v ≤ n})",
			"∀j:num. j < r ⇒ polynomial_algebra_eval(field_ring(M), field_ring(K), σ, y, P(j)) = K.zero",
		},
		Conclusion: "∃x:(num → A). " +
			"    (∀v:num. v ≤ n ⇒ x(v) ∈ M.carrier) ∧ " +
			"    (∃v:num. v ≤ n ∧ x(v) ≠ M.zero) ∧ " +
			"    (∀j:num. j < r ⇒ polynomial_value(field_ring(M), P(j), x) = M.zero)",
		Abbrev: Abbrev{
			{Name: "embed", Text: "λb:B. {(0, λk:num. b)}"},
			{Name: "carried", Text: "λa:A. «embed»(σ(a))"},
			{Name: "image", Text: "λv:num. «embed»(y(v))"},
			{Name: "inequation", Text: "λj:num. polynomial_algebra_var(field_ring(M), i)"},
		},
	},
		func(
			a *Argument,
			M *Expr[FieldOps[A]],
			K *Expr[FieldOps[B]],
			σ *Arrow[A, B],
			n, r, i *Expr[Nat],
			P *Arrow2[Nat, Fun[Nat, Nat], A],
			y *Arrow[Nat, B],
			closedM algebraic_closure.AlgebraicallyClosedFieldFact[on.M],
			fieldK field.FieldFact[on.K],
			hom, iBelow, inK, normalized, padded, polynomials, zeros Fact,
		) {
			type point = algebraic_closure.ClosurePoint[B]
			type polynomial = Fun[Fun[Nat, Nat], A]
			L, closure := a.UnpackAs[FieldOps[point]](algebraic_closure.ClosedFieldEmbedding.Read(fieldK), "L")
			parts := a.Conjuncts(
				closure,
				"L is an algebraically closed field",
				"and K maps into it")
			closedL, embedding := parts[0], parts[1]
			MRing := a.TermAs[RingOps[A]]("field_ring(M)")
			KRing := a.TermAs[RingOps[B]]("field_ring(K)")
			LRing := a.TermAs[RingOps[point]]("field_ring(L)")
			embed := a.TermAs[Fun[B, point]]("«embed»")
			carriedMap := a.TermAs[Fun[A, point]]("«carried»")
			image := a.TermAs[Fun[Nat, point]]("«image»")
			inequation := a.TermAs[Fun2[Nat, Fun[Nat, Nat], A]]("«inequation»")
			variables := a.TermAs[Set[Nat]]("{v:num | v ≤ n}")
			carried := a.Have(
				"σ followed by the embedding maps M into L",
				"ring_homomorphism(field_ring(M), field_ring(L), «carried»)",
				By(hom, embedding, ring_homomorphism.RingHomCompose.At(MRing, KRing, LRing, σ, embed)))
			one := a.Have(
				"the image of y is one at i",
				"«embed»(y(i)) = L.one",
				By(
					Normalized,
					normalized,
					embedding,
					ring_homomorphism.MapOne.Read(embedding),
					field.FieldRingDef.At(K),
					field.FieldRingDef.At(L)))
			zero := a.Have(
				"the embedding keeps the zero",
				"«embed»(K.zero) = L.zero",
				By(embedding, ring_homomorphism.MapZero.Read(embedding)))
			inL := a.Have(
				"and carries the coordinates of y into L",
				"∀v:num. «embed»(y(v)) ∈ field_ring(L).carrier",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					b.Show(
						"the embedding carries K into L",
						By(inK.At(v), embedding, ring_homomorphism.MapIn.Read(embedding), field.FieldRingDef.At(K)))
				}))
			nontrivial := a.Have(
				"L is a field, where one is not zero",
				"field_ring(L).one ≠ field_ring(L).zero",
				By(field.OneNotZeroOn.Read(algebraic_closure.FieldOn.Read(closedL)), field.FieldRingDef.At(L)))
			tuple := a.Have(
				"the image of y is a point of L in the variables up to n",
				"ring_tuple(field_ring(L), n + 1, «image»)",
				By(
					inL,
					padded,
					zero,
					field.FieldRingDef.At(L),
					polynomial_encoding.RingTupleDef.Inst[point]().At(LRing, a.TermAs[Nat]("n + 1"), image),
					vec_space.VecDef.Inst[point]().At(
						a.TermAs[point]("field_ring(L).zero"), a.TermAs[Nat]("n + 1"), image),
					At(nat_order.SucLessEqIffLessThan, n),
					nat_arith.Add1.At(n)))
			sameVariables := a.Have(
				"the variables below n + 1 are those up to n",
				"{v:num | v < n + 1} = {v:num | v ≤ n}",
				BySets(nat_order.LessThanSucIffLessEq, nat_arith.Add1))
			polynomialsBelow := a.Have(
				"so the P(j) are polynomials in the variables below n + 1",
				"∀j:num. j < r ⇒ P(j) ∈ polynomial_algebra(field_ring(M), {v:num | v < n + 1})",
				By(polynomials, sameVariables))
			ring := a.Have(
				"M's ring is commutative",
				"comm_ring_on(field_ring(M))",
				By(field.RingOn.Read(algebraic_closure.FieldOn.Read(closedM))))
			variableIn := a.Have(
				"the variable Xᵢ, a form of degree one, is a polynomial in the variables up to n",
				"polynomial_algebra_var(field_ring(M), i) ∈ polynomial_algebra(field_ring(M), {v:num | v ≤ n})",
				By(
					ring,
					iBelow,
					homogeneous_polynomial.FormVariable.At(MRing, n, i),
					homogeneous_polynomial.FormPolynomial.At(
						MRing, n, a.TermAs[Nat]("1"), a.TermAs[polynomial]("polynomial_algebra_var(field_ring(M), i)"))))
			variableBelow := a.Have(
				"so it is one in the variables below n + 1",
				"∀j:num. j < 1 ⇒ «inequation»(j) ∈ polynomial_algebra(field_ring(M), {v:num | v < n + 1})",
				By(variableIn, sameVariables))
			coordinates := a.Have(
				"the coordinates of y up to n lie in K",
				"∀v:num. v ∈ {v:num | v ≤ n} ⇒ y(v) ∈ field_ring(K).carrier",
				By(inK, field.FieldRingDef.At(K)))
			zerosL := a.Have(
				"carried to L, the forms vanish at the image of y",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < r",
					},
					Conclusion: "polynomial_value(field_ring(L), λm:(num → num). «carried»(P(j, m)), «image») = " +
						"field_ring(L).zero",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					form := b.TermAs[polynomial]("P(j)")
					b.Show(
						"evaluating along σ and then embedding is evaluating along the carried map at the image of y",
						By(
							zeros.At(j),
							polynomials.At(j),
							below,
							coordinates,
							inL,
							zero,
							embedding,
							hom,
							carried,
							field.FieldRingDef.At(L),
							polynomial_algebra_evaluation.PolynomialAlgebraEvalNatural.At(
								MRing, KRing, LRing, σ, embed, carriedMap, variables, y, form),
							polynomial_algebra_evaluation.PolynomialAlgebraEvalMapCoefficients.At(
								MRing, LRing, carriedMap, variables, image, form),
							polynomial_encoding.PolynomialValueDef.At(
								LRing, b.TermAs[Fun[Fun[Nat, Nat], point]]("λm:(num → num). «carried»(P(j, m))"), image)))
				}))
			nonzeroL := a.Have(
				"and the variable Xᵢ, carried to L, is one there",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < 1",
					},
					Conclusion: "polynomial_value(field_ring(L), " +
						"    λm:(num → num). «carried»(«inequation»(j, m)), " +
						"    «image») ≠ " +
						"field_ring(L).zero",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Assume()
					form := b.TermAs[polynomial]("polynomial_algebra_var(field_ring(M), i)")
					b.Show(
						"its value is the coordinate of the image of y at i, which is one",
						By(
							nontrivial,
							inL,
							inL.At(i),
							variableIn,
							one,
							carried,
							field.FieldRingDef.At(L),
							polynomial_algebra_evaluation.PolynomialAlgebraEvalVar.At(MRing, LRing, carriedMap, image, i),
							polynomial_algebra_evaluation.PolynomialAlgebraEvalMapCoefficients.At(
								MRing, LRing, carriedMap, variables, image, form),
							polynomial_encoding.PolynomialValueDef.At(
								LRing,
								b.TermAs[Fun[Fun[Nat, Nat], point]](
									"λm:(num → num). «carried»(polynomial_algebra_var(field_ring(M), i, m))"),
								image)))
				}))
			solvedInL := a.Have(
				"so the carried system P(j) = 0, Xᵢ ≠ 0 has a solution in L",
				"∃u:(num → set(prod(num, num → B))). "+
					"    polynomial_system_solution(field_ring(L), "+
					"        n + 1, "+
					"        r, "+
					"        1, "+
					"        λj:num. λm:(num → num). «carried»(P(j, m)), "+
					"        λj:num. λm:(num → num). «carried»(«inequation»(j, m)), "+
					"        u)",
				Derive(func(b *Argument) {
					b.Take(image)
					b.Show(
						"the image of y",
						By(
							zerosL,
							nonzeroL,
							tuple,
							PolynomialSystemDef.At(
								LRing,
								b.TermAs[Nat]("n + 1"),
								r,
								b.TermAs[Nat]("1"),
								b.TermAs[Fun2[Nat, Fun[Nat, Nat], point]]("λj:num. λm:(num → num). «carried»(P(j, m))"),
								b.TermAs[Fun2[Nat, Fun[Nat, Nat], point]]("λj:num. λm:(num → num). «carried»(«inequation»(j, m))"),
								image)))
				}))
			x, solvedInM := a.ObtainAs[Fun[Nat, A]](
				"the system descends to M along the carried map",
				"∃x:(num → A). polynomial_system_solution(field_ring(M), n + 1, r, 1, P, «inequation», x)",
				By(
					closedM,
					closedL,
					carried,
					polynomialsBelow,
					variableBelow,
					solvedInL,
					SolutionDescent.At(M, L, carriedMap, a.TermAs[Nat]("n + 1"), r, a.TermAs[Nat]("1"), P, inequation)))
			system := PolynomialSystemDef.At(
				MRing, a.TermAs[Nat]("n + 1"), r, a.TermAs[Nat]("1"), P, inequation, x)
			a.Take(x)
			inM := a.Have(
				"the coordinates of x up to n lie in M",
				"∀v:num. v ≤ n ⇒ x(v) ∈ M.carrier",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					upTo := b.Assume()
					b.Show(
						"x is a point of M in the variables below n + 1",
						By(
							upTo,
							solvedInM,
							field.FieldRingDef.At(M),
							system,
							polynomial_encoding.RingTupleDef.Inst[A]().At(MRing, b.TermAs[Nat]("n + 1"), x),
							nat_order.LessThanSucIffLessEq.At(v, n),
							nat_arith.Add1.At(n)))
				}))
			nonzero := a.Have(
				"Xᵢ does not vanish at x",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < 1",
					},
					Conclusion: "polynomial_value(field_ring(M), polynomial_algebra_var(field_ring(M), i), x) ≠ M.zero",
				},
				By(solvedInM, field.FieldRingDef.At(M), system))
			zerosM := a.Have(
				"and the forms do",
				"∀j:num. j < r ⇒ polynomial_value(field_ring(M), P(j), x) = M.zero",
				By(solvedInM, field.FieldRingDef.At(M), system))
			coordinate := a.Have(
				"Xᵢ takes the value x(i) at x",
				"polynomial_value(field_ring(M), polynomial_algebra_var(field_ring(M), i), x) = x(i)",
				By(
					ring,
					iBelow,
					inM.At(i),
					field.FieldRingDef.At(M),
					ring_homomorphism.RingHomIdentity.Read(ring),
					polynomial_encoding.PolynomialValueDef.At(
						MRing, a.TermAs[polynomial]("polynomial_algebra_var(field_ring(M), i)"), x),
					polynomial_algebra_evaluation.PolynomialAlgebraEvalVar.At(
						MRing, MRing, a.TermAs[Fun[A, A]]("λa:A. a"), x, i)))
			inequationIndex := a.Have(
				"the inequation Xᵢ ≠ 0 is the one at index 0",
				"0 < 1",
				ByArith())
			atI := a.Have(
				"so x(i) is not zero",
				"x(i) ≠ M.zero",
				By(coordinate, inequationIndex, nonzero.At(a.TermAs[Nat]("0"))))
			a.Show(
				"x is a common zero in M with x(i) ≠ 0",
				By(Normalized, inM, iBelow, atI, zerosM))
		}),
})}
