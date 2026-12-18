package trace_dual

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/functional_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// CodifferentBoundedFractionalIdeal — the trace dual of B contains B and is
// a bounded fractional ideal with a finite S-basis given by trace duality.
var CodifferentBoundedFractionalIdeal = codifferentBoundedFractionalIdealThm{family.Add(registry.ProofEntry{
	Name: "CodifferentBoundedFractionalIdeal",
	Key:  "prop_611ae91b44d7f3a9",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K S B E:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"finite_extension(L, K, L.carrier)",
			"S ⊆ K",
			"subring(field_ring(L), S)",
			"subring(field_ring(L), B)",
			"S ⊆ B",
			"finite(E)",
			"module_basis(«ScalarS», restrict_module(«Regular», B), E)",
			"module_basis(«ScalarK», «Regular», E)",
			"∀x:A. x ∈ L.carrier ∧ x ≠ L.zero ⇒ ∃y:A. y ∈ L.carrier ∧ field_trace(L, K, x * y) ≠ L.zero",
			"fraction_field_carrier(«ScalarK», S)",
			"fraction_field_carrier(field_ring(L), B)",
		},
		Conclusion: "bounded_fractional(field_ring(L), B, trace_dual(L, K, B, S)) ∧ " +
			"B ⊆ trace_dual(L, K, B, S) ∧ " +
			"(∃F:set(A). " +
			"    finite(F) ∧ module_basis(«ScalarS», restrict_module(«Regular», trace_dual(L, K, B, S)), F))",
	},
		func(a *Argument, L field.FieldFact[on.L], K, S, B, E *Expr[Set[A]], hypotheses Fact) {
			given := a.Conjuncts(
				hypotheses,
				"K is a subfield of L",
				"L is a finite extension of K",
				"S lies in K",
				"S is a subring of L",
				"B is a subring of L",
				"S lies in B",
				"E is finite",
				"E is an S-basis of B",
				"E is a K-basis of L",
				"the trace pairing on L is nondegenerate",
				"K is the fraction field of S",
				"L is the fraction field of B")
			subK, finiteExtension, sInK := given[0], given[1], given[2]
			subS, subB, sInB := given[3], given[4], given[5]
			finiteE, basisS, basisK := given[6], given[7], given[8]
			nondegenerate, fractionB := given[9], given[11]

			a.Show(
				"the codifferent is bounded, contains B, and has a finite S-basis",
				SplitConjAll(
					Case(
						"boundedness of the trace dual",
						Derive(func(b *Argument) {
							ring := field.RingOn.Read(L)
							y, atOne := b.ObtainAs[A](
								"nondegeneracy at one gives a nonzero trace",
								"∃y:A. y ∈ L.carrier ∧ field_trace(L, K, L.one * y) ≠ L.zero",
								By(
									comm_ring.OneIn.Read(ring),
									field.OneNotZeroOn.At(b.TermAs[FieldOps[A]]("L")),
									nondegenerate.At(b.TermAs[A]("L.one"))))
							oneTimes := b.Have(
								"one times y is y",
								"L.one * y = y",
								ByArith(L, atOne))
							nonzeroTrace := b.Have(
								"the field trace takes a nonzero value",
								"∃x:A. x ∈ L.carrier ∧ field_trace(L, K, x) ≠ L.zero",
								Witness(y),
								By(Normalized, atOne, oneTimes))
							trace := b.TermAs[Fun[A, A]]("field_trace(L, K)")
							b.Show(
								"the dual for the nonzero K-linear trace is a bounded fractional ideal of B",
								Simp(Fwd(TraceDualIsFunctionalDual)),
								By(
									subK,
									finiteExtension,
									nonzeroTrace,
									sInK,
									sInB,
									subS,
									subB,
									fractionB,
									finiteE,
									basisS,
									basisK,
									field_trace.FieldTraceLinear.Read(L).At(K),
									functional_dual.FunctionalDualBounded.Read(L).At(K, trace, S, B, E)))
						})),
					Case(
						"every element of B lies in the trace dual",
						Derive(func(b *Argument) {
							regular := b.TermAs[module_record.ModuleOps[A, A]]("«Regular»")
							carrier := b.TermAs[Set[A]]("L.carrier")
							finiteDimensional := b.Have(
								"the regular module of L is finite dimensional over K",
								"finite_dimensional(«ScalarK», «Regular»)",
								By(
									Normalized,
									finiteExtension,
									field_extension.FiniteExtensionDef.At(b.TermAs[FieldOps[A]]("L"), K, carrier),
									module_record.RestrictModuleCarrier.At(regular)))
							bInL := b.Have(
								"B lies in the carrier of L",
								"B ⊆ L.carrier",
								By(comm_ring.SubringSubset.Read(subB)))
							b.Show(
								"elements of B pass all the trace tests against B",
								Simp(Fwd(set_basic.SubsetDef)),
								Derive(func(c *Argument) {
									x := c.FixAs[A]("x")
									xInB := c.Assume()
									xInL := c.Have(
										"x is a field element",
										"x ∈ L.carrier",
										By(xInB, bInL, set_basic.SubsetDef.At(B, carrier)))
									tests := c.Have(
										"every product of x with an element of B has its trace in S",
										"∀y:A. y ∈ B ⇒ field_trace(L, K, x * y) ∈ S",
										Derive(func(d *Argument) {
											y := d.FixAs[A]("y")
											yInB := d.Assume()
											productInB := d.Have(
												"the product x times y belongs to the subring B",
												"x * y ∈ B",
												By(comm_ring.SubringMul.Read(subB).At(proof.MemberOf(x, xInB), proof.MemberOf(y, yInB))))
											d.Show(
												"the trace of that product lies in S by the common basis",
												By(
													subK,
													finiteDimensional,
													subS,
													sInK,
													subB,
													sInB,
													finiteE,
													basisS,
													basisK,
													productInB,
													field_trace.FieldTraceInSubring.Read(L).At(K, S, B, E, d.TermAs[A]("x * y"))))
										}))
									c.Show(
										"x belongs to the trace dual of B",
										Simp(Fwd(TraceDualDef)),
										BySets(xInL, tests))
								}))
						})),
					Case(
						"a finite S-basis of the trace dual",
						Derive(func(b *Argument) {
							moduleS := b.Have(
								"L is a module over S",
								"module_on(«ScalarS», «Regular»)",
								By(subS, fractional_ideal.FieldModuleOn.Read(L).At(S)))
							submoduleB := b.Have(
								"B is an S-submodule of L",
								"submodule(«ScalarS», «Regular», B)",
								By(subB, sInB, fractional_ideal.SubringSubmodule.Read(L).At(S, B)))
							span := b.Have(
								"E spans B over S inside L",
								"module_span(«ScalarS», «Regular», E) = B",
								By(basisS, submoduleB, linear_independence.BasisRestrict.Read(moduleS).At(B, E)))
							d, dualBasis := b.ObtainAs[Fun[A, A]](
								"the trace-dual vectors of E form an S-basis of the codifferent",
								"∃d:(A → A). "+
									"    module_basis(«ScalarS», restrict_module(«Regular», trace_dual(L, K, B, S)), image(d, E))",
								Simp(Rev(span)),
								By(subK, sInK, subS, finiteE, basisK, nondegenerate, TraceDualFreeLattice.Read(L).At(K, S, E)))
							b.Take(b.TermAs[Set[A]]("image(d, E)"))
							b.Show(
								"the trace-dual images of E form a finite S-basis",
								By(dualBasis, finiteE, finite_set.FiniteImage.At(d, E)))
						}))))
		}),
})}

// CodifferentInvertible — the codifferent is an invertible fractional ideal
// of B, and its inverse is a nonzero integral ideal of B.
var CodifferentInvertible = codifferentInvertibleThm{family.Add(registry.ProofEntry{
	Name: "CodifferentInvertible",
	Key:  "prop_f1c768e87e942dc4",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K S B E:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"finite_extension(L, K, L.carrier)",
			"S ⊆ K",
			"subring(field_ring(L), S)",
			"subring(field_ring(L), B)",
			"S ⊆ B",
			"finite(E)",
			"module_basis(«ScalarS», restrict_module(«Regular», B), E)",
			"module_basis(«ScalarK», «Regular», E)",
			"∀x:A. x ∈ L.carrier ∧ x ≠ L.zero ⇒ ∃y:A. y ∈ L.carrier ∧ field_trace(L, K, x * y) ≠ L.zero",
			"fraction_field_carrier(«ScalarK», S)",
			"fraction_field_carrier(field_ring(L), B)",
			"∀I:set(A). ring_ideal(«ScalarB», I) ∧ I ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), B, I)",
		},
		Conclusion: "invertible_fractional(field_ring(L), B, «Codifferent») ∧ " +
			"ring_ideal(«ScalarB», «InverseCodifferent») ∧ " +
			"«InverseCodifferent» ≠ {L.zero}",
		Abbrev: Abbrev{
			{Name: "Codifferent", Text: "trace_dual(L, K, B, S)"},
			{Name: "InverseCodifferent", Text: "fractional_inverse(field_ring(L), B, «Codifferent»)"},
		},
	},
		func(a *Argument, L field.FieldFact[on.L], K, S, B, E *Expr[Set[A]], hypotheses Fact) {
			given := a.Conjuncts(
				hypotheses,
				"K is a subfield of L",
				"L is a finite extension of K",
				"S lies in K",
				"S is a subring of L",
				"B is a subring of L",
				"S lies in B",
				"E is finite",
				"E is an S-basis of B",
				"E is a K-basis of L",
				"the trace pairing on L is nondegenerate",
				"K is the fraction field of S",
				"L is the fraction field of B",
				"nonzero integral ideals of B are invertible")
			subK, finiteExtension, sInK := given[0], given[1], given[2]
			subS, subB, sInB := given[3], given[4], given[5]
			finiteE, basisS, basisK := given[6], given[7], given[8]
			nondegenerate, fractionS, fractionB, integralInvertible := given[9], given[10], given[11], given[12]

			codifferent := a.TermAs[Set[A]]("«Codifferent»")
			inverse := a.TermAs[Set[A]]("«InverseCodifferent»")
			lattice := a.Have(
				"the codifferent is bounded and contains B by the common basis",
				"bounded_fractional(field_ring(L), B, «Codifferent») ∧ B ⊆ «Codifferent»",
				By(
					finiteE,
					nondegenerate,
					fractionB,
					fractionS,
					subK,
					subB,
					subS,
					sInB,
					sInK,
					finiteExtension,
					basisK,
					basisS,
					CodifferentBoundedFractionalIdeal.Read(L).At(K, S, B, E)))
			parts := a.Conjuncts(
				lattice,
				"the codifferent is bounded",
				"B lies in the codifferent")
			bounded, containsB := parts[0], parts[1]
			invertible := a.Have(
				"the bounded codifferent is invertible by the criterion over B",
				"invertible_fractional(field_ring(L), B, «Codifferent»)",
				By(
					bounded,
					subB,
					fractionB,
					integralInvertible,
					ideal_factorization.FractionalIdealInvertibleIffBounded.Read(L).At(B, codifferent)))
			inverseInvertible := a.Have(
				"the fractional inverse of the codifferent is invertible",
				"invertible_fractional(field_ring(L), B, «InverseCodifferent»)",
				By(invertible, subB, fractional_ideal.InvertibleInverse.Read(L).At(B, codifferent)))
			inverseNonzero := a.Have(
				"the invertible inverse is not contained in the zero ideal",
				"¬(«InverseCodifferent» ⊆ {L.zero})",
				By(inverseInvertible, subB, fractional_ideal.InvertibleFractionalNonzero.Read(L).At(B, inverse)))

			codifferentInL := a.Have(
				"the trace dual consists of elements of L",
				"«Codifferent» ⊆ L.carrier",
				Simp(Fwd(TraceDualDef)),
				BySets())
			inverseModule := a.Have(
				"the fractional inverse is a B-submodule of L",
				"submodule(«ScalarB», «Regular», «InverseCodifferent»)",
				By(subB, codifferentInL, fractional_ideal.FractionalInverseSubmodule.Read(L).At(B, codifferent)))
			oneInCodifferent := a.Have(
				"the codifferent contains one because it contains B",
				"L.one ∈ «Codifferent»",
				BySets(comm_ring.SubringOne.Read(subB), containsB))
			inverseInB := a.Have(
				"testing against one puts the fractional inverse inside B",
				"«InverseCodifferent» ⊆ B",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					xInInverse := b.Assume()
					tests := b.Unfolded(xInInverse, fractional_ideal.FractionalInverseDef)
					xInL := b.Have(
						"x is a field element",
						"x ∈ L.carrier",
						BySets(tests))
					product := b.Have(
						"the inverse condition at one puts the product in B",
						"x * L.one ∈ B",
						BySets(tests, oneInCodifferent))
					rightIdentity := b.Have(
						"multiplying x by one returns x",
						"x * L.one = x",
						ByArith(L, xInL))
					b.Show(
						"x therefore belongs to B",
						By(Normalized, product, rightIdentity))
				}))
			integral := a.Have(
				"the B-submodule contained in B is an integral ideal",
				"ring_ideal(«ScalarB», «InverseCodifferent»)",
				By(
					subB,
					inverseModule,
					inverseInB,
					fractional_ideal.IntegralIdealFractional.Read(L).At(B, inverse)))
			nonzero := a.Have(
				"the inverse differs from the zero ideal",
				"«InverseCodifferent» ≠ {L.zero}",
				BySets(inverseNonzero))
			a.Show(
				"the codifferent is invertible and its inverse is a nonzero integral ideal",
				By(invertible, integral, nonzero))
		}),
})}
