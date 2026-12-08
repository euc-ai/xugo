// cohomology_comparison.go — two cohomology theories compared along short
// exact sequences whose middle complexes are acyclic. In degree one the
// cohomology of the subcomplex is the cokernel of the projection on degree
// zero (FirstCohomologyOfAcyclicMiddle), so two theories that agree on
// degree zero agree in degree one (FirstCohomologyComparison); above it the
// connecting maps are isomorphisms, which carry a comparison up one degree
// (CoconnectingComparison) and, along a sequence of such rows, to every
// positive degree (PositiveCohomologyComparisonInduction).

package cohomology_long_exact

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// FirstCohomologyOfAcyclicMiddle — for a short exact sequence of cochain
// complexes 0 → Q' → Q → Q” → 0 whose middle complex has no cohomology in
// degree one, and modules V and W identified with the degree-zero
// cohomology of Q and of Q” so that a map f : V → W becomes the projection,
// the cokernel of f is the first cohomology of Q': it is the cokernel of the
// projection in degree zero, which the connecting map carries onto the
// first cohomology of Q' with the image of the projection as its kernel.
var FirstCohomologyOfAcyclicMiddle = firstCohomologyOfAcyclicMiddleThm{family.Add(registry.ProofEntry{
	Name: "FirstCohomologyOfAcyclicMiddle",
	Key:  "prop_1545b6e6edc812e4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q':complex_ops(A, B). " +
			"∀Q:complex_ops(A, C). " +
			"∀Q'':complex_ops(A, D). " +
			"∀i:(num → B → C). " +
			"∀p:(num → C → D). " +
			"∀V:module_ops(A, E). " +
			"∀W:module_ops(A, F). " +
			"∀f:(E → F). " +
			"∀v:(E → set(C)). " +
			"∀w:(F → set(D)).",
		Hypotheses: []string{
			"short_exact_cochain_complexes(R, Q', Q, Q'', i, p)",
			"cocycles(Q, 1) = coboundaries(Q, 1)",
			"module_homomorphism(R, V, W, f)",
			"module_isomorphism(R, V, cohomology_module(Q, 0), v)",
			"module_isomorphism(R, W, cohomology_module(Q'', 0), w)",
			"∀x:E. x ∈ V.carrier ⇒ w(f(x)) = cohomology_map(Q'', p, 0, v(x))",
		},
		Conclusion: "module_isomorphic(R, " +
			"    quotient_module(W, image(f, V.carrier)), " +
			"    cohomology_module(Q', 1))",
		Abbrev: Abbrev{
			{Name: "cokernel", Text: "quotient_module(cohomology_module(Q'', 0), " +
				"    image(cohomology_map(Q'', p, 0), cohomology_module(Q, 0).carrier))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q1 *Expr[ComplexOps[A, B]],
		Q *Expr[ComplexOps[A, C]],
		Q2 *Expr[ComplexOps[A, D]],
		_ *Arrow2[Nat, B, C],
		_ *Arrow2[Nat, C, D],
		V *Expr[ModuleOps[A, E]],
		W *Expr[ModuleOps[A, F]],
		f *Arrow[E, F],
		v *Arrow[E, Set[C]],
		w *Arrow[F, Set[D]],
		exact, acyclic, linear, vIso, wIso, square Fact,
	) {
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		middleZero := a.TermAs[ModuleOps[A, Set[C]]]("cohomology_module(Q, 0)")
		lastZero := a.TermAs[ModuleOps[A, Set[D]]]("cohomology_module(Q'', 0)")
		firstOne := a.TermAs[ModuleOps[A, Set[B]]]("cohomology_module(Q', 1)")
		projection := a.TermAs[Fun[Set[C], Set[D]]]("cohomology_map(Q'', p, 0)")
		connecting := a.TermAs[Fun[Set[D], Set[B]]]("coconnecting_hom(Q', Q, i, p, 0)")
		degreeOne := a.Have(
			"the degree after zero is one",
			"0 + 1 = 1",
			ByArith())
		firstClasses := cochain_complex.CohomologyClassCarrier.At(Q1, one)
		middleClasses := cochain_complex.CohomologyClassCarrier.At(Q, zero)
		lastClasses := cochain_complex.CohomologyClassCarrier.At(Q2, zero)
		sections := a.Have(
			"the cokernel of f is the cokernel of the projection in degree zero",
			"module_isomorphic(R, quotient_module(W, image(f, V.carrier)), «cokernel»)",
			By(
				linear,
				vIso,
				wIso,
				square,
				At(
					module_homomorphism.QuotientByImageIsomorphism, R, V, W, middleZero, lastZero, f, projection, v, w),
				module_homomorphism.IsomorphicOfIsomorphism))
		delta := a.Have(
			"the connecting map is linear",
			"module_homomorphism(R, "+
				"    cohomology_module(Q'', 0), "+
				"    cohomology_module(Q', 1), "+
				"    coconnecting_hom(Q', Q, i, p, 0))",
			Simp(Fwd(cochain_complex.CohomologyModuleDef)),
			By(CoconnectingHom.Read(exact).At(zero)))
		kernel := a.Have(
			"its kernel is the image of the projection",
			"exact_at(cohomology_module(Q', 1).zero, "+
				"    cohomology_module(Q, 0).carrier, "+
				"    cohomology_module(Q'', 0).carrier, "+
				"    cohomology_map(Q'', p, 0), "+
				"    coconnecting_hom(Q', Q, i, p, 0))",
			By(degreeOne, firstClasses, middleClasses, lastClasses, CoLongExactQuotient.Read(exact).At(zero)))
		onto := a.Have(
			"it is onto, the middle having no first cohomology",
			"image(coconnecting_hom(Q', Q, i, p, 0), cohomology_module(Q'', 0).carrier) = "+
				"cohomology_module(Q', 1).carrier",
			By(degreeOne, firstClasses, lastClasses, acyclic, CoconnectingOnto.Read(exact).At(zero)))
		cokernel := a.Have(
			"so the connecting map identifies the cokernel of the projection with the first cohomology of Q'",
			"module_isomorphic(R, «cokernel», cohomology_module(Q', 1))",
			By(
				delta,
				kernel,
				onto,
				module_homomorphism.CokernelIsomorphic.At(
					R,
					lastZero,
					firstOne,
					a.TermAs[Set[Set[C]]]("cohomology_module(Q, 0).carrier"),
					projection,
					connecting)))
		a.Show(
			"compose the two identifications",
			By(
				sections,
				cokernel,
				module_homomorphism.IsomorphicTrans.At(
					R,
					a.TermAs[ModuleOps[A, Set[F]]]("quotient_module(W, image(f, V.carrier))"),
					a.TermAs[ModuleOps[A, Set[Set[D]]]]("«cokernel»"),
					firstOne)))
	}),
})}

// FirstCohomologyComparison — two short exact sequences of cochain
// complexes 0 → Q' → Q → Q” → 0 and 0 → P' → P → P” → 0 whose middle
// complexes have no cohomology in degree one, with the degree-zero
// cohomology of both middles identified with one module V and of both
// quotients with one module W so that one map f : V → W is both
// projections, have isomorphic first cohomology of their subcomplexes: each
// is the cokernel of f (FirstCohomologyOfAcyclicMiddle).
var FirstCohomologyComparison = firstCohomologyComparisonThm{family.Add(registry.ProofEntry{
	Name: "FirstCohomologyComparison",
	Key:  "prop_eb8573745805b763",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q':complex_ops(A, B). " +
			"∀Q:complex_ops(A, C). " +
			"∀Q'':complex_ops(A, D). " +
			"∀i:(num → B → C). " +
			"∀p:(num → C → D). " +
			"∀P':complex_ops(A, E). " +
			"∀P:complex_ops(A, F). " +
			"∀P'':complex_ops(A, G). " +
			"∀j:(num → E → F). " +
			"∀q:(num → F → G). " +
			"∀V:module_ops(A, Z). " +
			"∀W:module_ops(A, H). " +
			"∀f:(Z → H). " +
			"∀v:(Z → set(C)). " +
			"∀w:(H → set(D)). " +
			"∀v':(Z → set(F)). " +
			"∀w':(H → set(G)).",
		Hypotheses: []string{
			"short_exact_cochain_complexes(R, Q', Q, Q'', i, p)",
			"short_exact_cochain_complexes(R, P', P, P'', j, q)",
			"cocycles(Q, 1) = coboundaries(Q, 1)",
			"cocycles(P, 1) = coboundaries(P, 1)",
			"module_homomorphism(R, V, W, f)",
			"module_isomorphism(R, V, cohomology_module(Q, 0), v)",
			"module_isomorphism(R, W, cohomology_module(Q'', 0), w)",
			"∀x:Z. x ∈ V.carrier ⇒ w(f(x)) = cohomology_map(Q'', p, 0, v(x))",
			"module_isomorphism(R, V, cohomology_module(P, 0), v')",
			"module_isomorphism(R, W, cohomology_module(P'', 0), w')",
			"∀x:Z. x ∈ V.carrier ⇒ w'(f(x)) = cohomology_map(P'', q, 0, v'(x))",
		},
		Conclusion: "module_isomorphic(R, cohomology_module(Q', 1), cohomology_module(P', 1))",
	}, func(
		a *Argument,
		R, Q1, Q, Q2, i, p, P1, P, P2, j, q, V, W, f, v, w, v1, w1 Term,
		rowQ, rowP, acyclicQ, acyclicP, linear, vQ, wQ, squareQ, vP, wP, squareP Fact,
	) {
		cokernel := a.Term("quotient_module(W, image(f, V.carrier))")
		firstQ := a.Term("cohomology_module(Q', 1)")
		firstP := a.Term("cohomology_module(P', 1)")
		viaQ := a.Have(
			"the cokernel of f is the first cohomology of Q'",
			"module_isomorphic(R, quotient_module(W, image(f, V.carrier)), cohomology_module(Q', 1))",
			By(
				rowQ,
				acyclicQ,
				linear,
				vQ,
				wQ,
				squareQ,
				At(FirstCohomologyOfAcyclicMiddle, R, Q1, Q, Q2, i, p, V, W, f, v, w)))
		viaP := a.Have(
			"and the first cohomology of P'",
			"module_isomorphic(R, quotient_module(W, image(f, V.carrier)), cohomology_module(P', 1))",
			By(
				rowP,
				acyclicP,
				linear,
				vP,
				wP,
				squareP,
				At(FirstCohomologyOfAcyclicMiddle, R, P1, P, P2, j, q, V, W, f, v1, w1)))
		a.Show(
			"both are the cokernel of f",
			By(
				viaQ,
				viaP,
				At(module_homomorphism.IsomorphicSym, R, cokernel, firstQ),
				At(module_homomorphism.IsomorphicTrans, R, firstQ, cokernel, firstP)))
	}),
})}

// CoconnectingComparison — two short exact sequences of cochain complexes
// 0 → Q' → Q → Q” → 0 and 0 → P' → P → P” → 0 whose middle complexes have
// no cohomology in degrees m and m + 1 carry an isomorphism of the
// cohomology of Q” and P” in degree m to one of the cohomology of Q' and P'
// in degree m + 1: both connecting maps are then isomorphisms
// (CoconnectingIsomorphism).
var CoconnectingComparison = coconnectingComparisonThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingComparison",
	Key:  "prop_24294ebf98a6f194",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q':complex_ops(A, B). " +
			"∀Q:complex_ops(A, C). " +
			"∀Q'':complex_ops(A, D). " +
			"∀i:(num → B → C). " +
			"∀p:(num → C → D). " +
			"∀P':complex_ops(A, E). " +
			"∀P:complex_ops(A, F). " +
			"∀P'':complex_ops(A, G). " +
			"∀j:(num → E → F). " +
			"∀q:(num → F → G). " +
			"∀m:num.",
		Hypotheses: []string{
			"short_exact_cochain_complexes(R, Q', Q, Q'', i, p)",
			"short_exact_cochain_complexes(R, P', P, P'', j, q)",
			"cocycles(Q, m) = coboundaries(Q, m)",
			"cocycles(Q, m + 1) = coboundaries(Q, m + 1)",
			"cocycles(P, m) = coboundaries(P, m)",
			"cocycles(P, m + 1) = coboundaries(P, m + 1)",
			"module_isomorphic(R, cohomology_module(Q'', m), cohomology_module(P'', m))",
		},
		Conclusion: "module_isomorphic(R, cohomology_module(Q', m + 1), cohomology_module(P', m + 1))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		_ *Expr[ComplexOps[A, B]],
		_ *Expr[ComplexOps[A, C]],
		_ *Expr[ComplexOps[A, D]],
		_ *Arrow2[Nat, B, C],
		_ *Arrow2[Nat, C, D],
		_ *Expr[ComplexOps[A, E]],
		_ *Expr[ComplexOps[A, F]],
		_ *Expr[ComplexOps[A, G]],
		_ *Arrow2[Nat, E, F],
		_ *Arrow2[Nat, F, G],
		m *Expr[Nat],
		rowQ, rowP, exactQ, nextQ, exactP, nextP, compare Fact,
	) {
		shiftQ := a.Have(
			"the first connecting map is an isomorphism",
			"module_isomorphic(R, cohomology_module(Q'', m), cohomology_module(Q', m + 1))",
			By(
				exactQ,
				nextQ,
				CoconnectingIsomorphism.Read(rowQ).At(m),
				module_homomorphism.IsomorphicOfIsomorphism))
		shiftP := a.Have(
			"so is the second",
			"module_isomorphic(R, cohomology_module(P'', m), cohomology_module(P', m + 1))",
			By(
				exactP,
				nextP,
				CoconnectingIsomorphism.Read(rowP).At(m),
				module_homomorphism.IsomorphicOfIsomorphism))
		lastQ := a.TermAs[ModuleOps[A, Set[D]]]("cohomology_module(Q'', m)")
		lastP := a.TermAs[ModuleOps[A, Set[G]]]("cohomology_module(P'', m)")
		firstQ := a.TermAs[ModuleOps[A, Set[B]]]("cohomology_module(Q', m + 1)")
		firstP := a.TermAs[ModuleOps[A, Set[E]]]("cohomology_module(P', m + 1)")
		a.Show(
			"back along the first connecting map, across, and forward along the second",
			By(
				shiftQ,
				compare,
				shiftP,
				module_homomorphism.IsomorphicSym.At(R, lastQ, firstQ),
				module_homomorphism.IsomorphicTrans.At(R, firstQ, lastQ, lastP),
				module_homomorphism.IsomorphicTrans.At(R, firstQ, lastP, firstP)))
	}),
})}

// PositiveCohomologyComparisonInduction — two sequences of short exact
// sequences of cochain complexes 0 → Q(k) → I(k) → Q(k + 1) → 0 and
// 0 → P(k) → J(k) → P(k + 1) → 0 whose middle complexes have no cohomology
// in positive degrees, and whose first cohomology agrees at every k, agree
// in every positive degree at every k: by induction on the degree, each
// step a CoconnectingComparison along the rows at k from the comparison at
// k + 1.
var PositiveCohomologyComparisonInduction = positiveCohomologyComparisonInductionThm{family.Add(registry.ProofEntry{
	Name: "PositiveCohomologyComparisonInduction",
	Key:  "prop_ce67a618eb2b4b74",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:(num → complex_ops(A, B)). " +
			"∀P:(num → complex_ops(A, C)). " +
			"∀I:(num → complex_ops(A, D)). " +
			"∀J:(num → complex_ops(A, E)). " +
			"∀i:(num → num → B → D). " +
			"∀p:(num → num → D → B). " +
			"∀j:(num → num → C → E). " +
			"∀q:(num → num → E → C). " +
			"∀n k:num.",
		Hypotheses: []string{
			"∀l:num. short_exact_cochain_complexes(R, Q(l), I(l), Q(l + 1), i(l), p(l))",
			"∀l:num. short_exact_cochain_complexes(R, P(l), J(l), P(l + 1), j(l), q(l))",
			"∀l m:num. 0 < m ⇒ cocycles(I(l), m) = coboundaries(I(l), m)",
			"∀l m:num. 0 < m ⇒ cocycles(J(l), m) = coboundaries(J(l), m)",
			"∀l:num. module_isomorphic(R, cohomology_module(Q(l), 1), cohomology_module(P(l), 1))",
		},
		Conclusion: "module_isomorphic(R, cohomology_module(Q(k), n + 1), cohomology_module(P(k), n + 1))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Arrow[Nat, ComplexOps[A, B]],
		P *Arrow[Nat, ComplexOps[A, C]],
		I *Arrow[Nat, ComplexOps[A, D]],
		J *Arrow[Nat, ComplexOps[A, E]],
		_ *Expr[Fun3[Nat, Nat, B, D]],
		_ *Expr[Fun3[Nat, Nat, D, B]],
		_ *Expr[Fun3[Nat, Nat, C, E]],
		_ *Expr[Fun3[Nat, Nat, E, C]],
		n, k *Expr[Nat],
		leftRows, rightRows, leftAcyclic, rightAcyclic, first Fact,
	) {
		every := a.Have(
			"the comparison holds at every row, by induction on the degree",
			"∀d l:num. module_isomorphic(R, cohomology_module(Q(l), d + 1), cohomology_module(P(l), d + 1))",
			Derive(func(c *Argument) {
				c.Induct(c.FixAs[Nat]("d"))
				c.Base(
					"degree one is the hypothesis",
					ByArith(first))
				c.Step(
					"compare along the rows at l, from the comparison at l + 1",
					func(b *Argument, below Fact) {
						l := b.FixAs[Nat]("l")
						m := b.TermAs[Nat]("d + 1")
						next := b.TermAs[Nat]("(d + 1) + 1")
						positive := b.Have(
							"both degrees are positive",
							"0 < d + 1 ∧ 0 < (d + 1) + 1",
							ByArith())
						successor := b.Have(
							"the successor of d is d + 1",
							"suc(d) = d + 1",
							ByArith())
						b.Show(
							"the connecting maps of the two rows at l shift the comparison at l + 1",
							successor.Rw(),
							By(
								positive,
								leftRows.At(l),
								rightRows.At(l),
								leftAcyclic.At(l, m),
								leftAcyclic.At(l, next),
								rightAcyclic.At(l, m),
								rightAcyclic.At(l, next),
								below.At(b.TermAs[Nat]("l + 1")),
								At(
									CoconnectingComparison,
									R,
									Q.Apply(l),
									I.Apply(l),
									Q.Apply(b.TermAs[Nat]("l + 1")),
									b.Term("i(l)"),
									b.Term("p(l)"),
									P.Apply(l),
									J.Apply(l),
									P.Apply(b.TermAs[Nat]("l + 1")),
									b.Term("j(l)"),
									b.Term("q(l)"),
									m)))
					})
			}))
		a.Show(
			"at the given degree and row",
			By(every.At(n, k)))
	}),
})}
