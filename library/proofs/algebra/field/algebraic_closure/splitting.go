// splitting.go — splitting inside an algebraically closed field: every
// polynomial splits over it, and the field a subfield K generates with the
// roots of one polynomial over K is a finite extension over which the
// polynomial splits, lying in every subfield holding K over which it splits.

package algebraic_closure

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_division"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/registry"
)

// ClosedFieldSplits — over an algebraically closed field every
// polynomial splits: an irreducible polynomial has a root in the field,
// and so is linear.
var ClosedFieldSplits = closedFieldSplitsThm{family.Add(registry.ProofEntry{
	Name: "ClosedFieldSplits",
	Key:  "prop_ab8062020d7f7fd9",
	Reading: "No hypothesis on p: polynomial_splits reads only the " +
		"irreducible polynomials dividing p, and over a closed field every " +
		"irreducible polynomial has degree one, so even the zero polynomial splits.",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀p:(num → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
		},
		Conclusion: "polynomial_splits(field_ring(M), p)",
	}, func(a *Argument, M field.FieldFact[on.M], p *Arrow[Nat, A], closed Fact) {
		fieldRecord := a.TermAs[FieldOps[A]]("M")
		coefficients := a.TermAs[module_record.RingOps[A]]("field_ring(M)")
		domain := integral_domain.FieldIntegralDomain.Read(M)
		irreduciblesLinear := a.Have(
			"every irreducible polynomial over M is linear",
			"∀q:(num → A). polynomial_irreducible(field_ring(M), q) ⇒ polynomial_degree(q) = 1",
			Derive(func(b *Argument) {
				q := b.FixAs[Fun[Nat, A]]("q")
				irreducible := b.Assume()
				data := b.Conjuncts(
					b.Unfolded(irreducible, polynomial_division.PolynomialIrreducibleDef),
					"q is a polynomial over M",
					"q has positive degree",
					"one factor of every factorization of q has degree zero")
				r, root := b.ObtainAs[A](
					"q has a root in the closed field",
					"∃r:A. r ∈ M.carrier ∧ polynomial_eval(q, r) = M.zero",
					By(closed, data[1], data[0], AlgebraicallyClosedDef.At(fieldRecord)))
				rootParts := b.Conjuncts(
					root,
					"r lies in M",
					"q vanishes at r")
				b.Show(
					"an irreducible polynomial with a root in the field is linear",
					By(
						irreducible,
						rootParts[1],
						polynomial_roots.IrreducibleRootLinear.Read(domain).At(q, b.MemberOf[on.M](r, rootParts[0]))))
			}))
		a.Show(
			"every irreducible divisor has degree one, so p splits",
			By(irreduciblesLinear, separable_polynomial.PolynomialSplitsDef.At(coefficients, p)))
	}),
})}

// SplittingFieldInClosed — inside an algebraically closed field, adjoining
// a polynomial's roots gives a finite splitting field, contained in every
// intermediate field over which the polynomial splits. Finite: the nonzero
// polynomial has finitely many roots, each algebraic over K. Splits: an
// irreducible divisor q over the root field E has a root r in the closed
// field, which is a root of p and so lies in E, and an irreducible
// polynomial with a root in its field is linear. Least: by induction on a
// degree bound, a nonzero polynomial that splits over a subfield S has all
// its roots in S — splitting gives a root in S, and the cofactor left by its
// linear factor splits over S with smaller degree; so S, holding K and every
// root of p, holds the field they generate.
var SplittingFieldInClosed = splittingFieldInClosedThm{family.Add(registry.ProofEntry{
	Name: "SplittingFieldInClosed",
	Key:  "prop_6a5418e7c2dcad3e",
	Reading: "p ≠ 0 is load-bearing for finiteness: the zero polynomial has every point as a " +
		"root. A nonzero constant has no roots, and E is K. Minimality reads splitting over S as a " +
		"factorization into linear factors over S, whose roots are all the roots in M, M having no " +
		"zero divisors. K ⊆ S is load-bearing for minimality: a p not over S has no irreducible " +
		"divisor over S and splits there vacuously. The splitting field exists for every polynomial " +
		"over every field, through the algebraic closure of the field (AlgebraicClosureFieldOn).",
	Build: family.Sections(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A). ∀p:(num → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"polynomial_over(K, p)",
			"p ≠ vec_zero",
		},
		Conclusion: "finite_extension(M, K, «E») ∧ " +
			"polynomial_splits(restrict_ring(field_ring(M), «E»), p) ∧ " +
			"(∀S:set(A). " +
			"    subfield(M, S) ∧ K ⊆ S ∧ polynomial_splits(restrict_ring(field_ring(M), S), p) ⇒ «E» ⊆ S)",
		Abbrev: Abbrev{
			{Name: "E", Text: "field_adjoin(M, K, polynomial_roots(M.carrier, p))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		return ctx.Theorem(headline, func(
			a *Argument,
			M field.FieldFact[on.M],
			K *Expr[Set[A]],
			p *Arrow[Nat, A],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"M is algebraically closed",
				"K is a subfield",
				"p is over K",
				"p is not zero")
			closed, subK, overK, nonzero := parts[0], parts[1], parts[2], parts[3]
			fieldM := a.TermAs[FieldOps[A]]("M")
			zero := a.TermAs[A]("M.zero")
			carrier := a.TermAs[Set[A]]("M.carrier")
			add, mul, one := a.TermAs[Op[A]]("M.add"), a.TermAs[Op[A]]("M.mul"), a.TermAs[A]("M.one")
			roots := a.TermAs[Set[A]]("polynomial_roots(M.carrier, p)")
			E := a.TermAs[Set[A]]("«E»")
			ringM := field.RingOn.Read(M)
			rootDescription := polynomial_roots.PolynomialRootsDef.At(add, zero, mul, one, carrier, p)
			insideM := a.Have(
				"the base field and all the roots lie in M",
				"K ⊆ M.carrier ∧ polynomial_roots(M.carrier, p) ⊆ M.carrier",
				BySets(subK, field.SubfieldSubset.At(fieldM, K), rootDescription))
			ambientPolynomial := a.Have(
				"p is a nonzero polynomial over M",
				"polynomial_over(M.carrier, p) ∧ p ≠ vec_zero",
				By(nonzero, insideM, overK, polynomial.PolynomialOverMono.At(zero, K, carrier, p)))
			algebraicRoots := a.Have(
				"there are finitely many roots, each algebraic over K",
				"finite(polynomial_roots(M.carrier, p)) ∧ "+
					"(∀x:A. x ∈ polynomial_roots(M.carrier, p) ⇒ algebraic_over(M, K, x))",
				SplitConj(
					Case(
						"the nonzero polynomial has finitely many roots",
						By(
							ambientPolynomial,
							polynomial_roots.RootBound.Read(integral_domain.FieldIntegralDomain.Read(M)).At(p))),
					Case(
						"p witnesses algebraicity of every root",
						BySets(
							ambientPolynomial,
							overK,
							rootDescription,
							At(algebraic_element.AlgebraicOverDef.Inst[A](), fieldM, K)))))
			a.Show(
				"the root field is finite, splits p, and is least",
				SplitConjAll(
					Case(
						"finitely many algebraic generators give a finite extension",
						By(subK, algebraicRoots, insideM, algebraic_element.FiniteAlgebraicAdjoin.Read(M).At(K, roots))),
					Case(
						"p splits over the field generated by its roots",
						Derive(func(b *Argument) {
							adjoin := b.Have(
								"the root field contains K and every root",
								"subfield(M, «E») ∧ K ⊆ «E» ∧ polynomial_roots(M.carrier, p) ⊆ «E»",
								By(insideM, algebraic_element.AdjoinSubfield.Read(M).At(K, roots)))
							adjoinParts := b.Conjuncts(
								adjoin,
								"E is a subfield of M",
								"E contains K",
								"E contains all roots of p")
							b.Do(Unfold(separable_polynomial.PolynomialSplitsDef))
							q := b.FixAs[Fun[Nat, A]]("q")
							divisor := b.Conjuncts(
								b.Assume(),
								"q is irreducible over E",
								"q divides p over E")
							irreducible := b.Unfolded(divisor[0], polynomial_division.PolynomialIrreducibleDef)
							irrParts := b.Conjuncts(
								irreducible,
								"q is a polynomial over E",
								"q has positive degree",
								"an irreducible factorization has a constant factor")
							qAmbient := b.Have(
								"q is a polynomial over the ambient closed field",
								"polynomial_over(M.carrier, q)",
								By(
									adjoinParts[0],
									irrParts[0],
									field.SubfieldSubset.At(fieldM, E),
									polynomial.PolynomialOverMono.At(zero, E, carrier, q)))
							r, root := b.ObtainAs[A](
								"q has a root in M",
								"∃r:A. r ∈ M.carrier ∧ polynomial_eval(q, r) = M.zero",
								By(closed, irrParts[1], qAmbient, AlgebraicallyClosedDef.At(fieldM)))
							rootOfP := b.Have(
								"a root of the divisor is a root of p",
								"polynomial_eval(p, r) = M.zero",
								Derive(func(c *Argument) {
									s, product := c.UnpackAs[Fun[Nat, A]](
										c.Unfolded(divisor[1], polynomial_division.PolynomialDividesDef), "s")
									sAmbient := c.Have(
										"the cofactor is also a polynomial over M",
										"polynomial_over(M.carrier, s)",
										By(
											adjoinParts[0],
											product,
											field.SubfieldSubset.At(fieldM, E),
											polynomial.PolynomialOverMono.At(zero, E, carrier, s)))
									c.Show(
										"the vanishing factor makes the product vanish",
										By(
											Normalized,
											root,
											product,
											qAmbient,
											sAmbient,
											polynomial_evaluation.EvalMulRoot.Read(ringM).AsFact().At(q, s, r)))
								}))
							inE := b.Have(
								"this root belongs to the root field",
								"r ∈ «E»",
								BySets(rootOfP, adjoinParts[2], root, rootDescription))
							fieldE := b.Have(
								"the restriction to E is a field",
								"field_on(restrict_field(M, «E»))",
								By(adjoinParts[0], field.SubfieldFieldOn.Read(M).At(E)))
							b.Show(
								"an irreducible polynomial over E with a root in E is linear",
								By(
									divisor[0],
									root,
									field.RestrictFieldRing.At(fieldM, E),
									polynomial_roots.IrreducibleRootLinear.Read(integral_domain.FieldIntegralDomain.Read(fieldE)).At(
										q, b.MemberOf[on.Any](r, inE))))
						})),
					Case(
						"every subfield containing K over which p splits contains the root field",
						Derive(func(b *Argument) {
							S := b.FixAs[Set[A]]("S")
							candidate := b.Assume()
							overS := b.Have(
								"p is a polynomial over S since S contains K",
								"polynomial_over(S, p)",
								By(candidate, overK, polynomial.PolynomialOverMono.At(zero, K, S, p)))
							b.Show(
								"adjoining all the roots gives a subfield of S",
								By(
									candidate,
									ambientPolynomial,
									overS,
									separable_polynomial.SplitsExtension.Read(M).At(S, p),
									algebraic_element.AdjoinLeast.Read(M).At(K, roots, S)))
						}))))
		})
	}),
})}
