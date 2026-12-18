package trace_dual

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/functional_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_pairing"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/invertible_fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// TraceDualSubmodule — the trace dual of an S-submodule of K, tested against a
// subring B, is a B-submodule of L.
var TraceDualSubmodule = traceDualSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "TraceDualSubmodule",
	Key:  "prop_545b07668e619d08",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K S B N:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"finite_extension(L, K, L.carrier)",
			"subring(field_ring(L), B)",
			"submodule(«ScalarS», «VectorsK», N)",
		},
		Conclusion: "submodule(«ScalarB», «Regular», trace_dual(L, K, B, N))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		K, S, B, N *Expr[Set[A]],
		subK, finite, subringB, subN Fact,
	) {
		a.Show(
			"the trace dual is the functional dual of the K-linear trace",
			Simp(Fwd(TraceDualIsFunctionalDual)),
			By(
				subK,
				finite,
				subringB,
				subN,
				field_trace.FieldTraceLinear.Read(L).At(K),
				functional_dual.FunctionalDualSubmodule.Read(L).At(
					K, a.TermAs[Fun[A, A]]("field_trace(L, K)"), S, B, N)))
	}),
})}

var TraceDualMonotone = traceDualMonotoneThm{family.Add(registry.ProofEntry{
	Name: "TraceDualMonotone",
	Key:  "prop_e8f3de8c9e1c8de0",
	Deps: []registry.EntryLike{TraceDualDef},
	Build: family.Card(Statement{
		Binders: "∀L:field_on(A). ∀K X Y N P:set(A).",
		Hypotheses: []string{
			"X ⊆ Y",
			"N ⊆ P",
		},
		Conclusion: "trace_dual(L, K, Y, N) ⊆ trace_dual(L, K, X, P)",
	},
		"A smaller test set imposes fewer conditions, and a larger target permits "+
			"more trace values. This uses the defining membership condition only."),
})}

var TraceDualHomIso = traceDualHomIsoThm{family.Add(registry.ProofEntry{
	Name: "TraceDualHomIso",
	Key:  "prop_8f2ef00d8ddb5bf1",
	Reading: "The function is zero off B. The codomain uses the B precomposition " +
		"action rather than pointwise B multiplication on the target N.",
	Deps: []registry.EntryLike{
		TraceDualSubmodule,
		linear_pairing.NondegeneratePairingDualityIso,
		hom_module.CoextendScalarsDef,
	},
	Build: family.Card(Statement{
		Binders: "∀L:field_on(A). ∀K S B E N:set(A).",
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
			"submodule(«ScalarS», «VectorsK», N)",
		},
		Conclusion: "module_isomorphism(«ScalarB», " +
			"    restrict_module(«Regular», trace_dual(L, K, B, N)), " +
			"    coextend_scalars(«ScalarS», «ScalarB», λa:A. a, restrict_module(«Regular», N)), " +
			"    λz:A. λb:A. COND(b ∈ B, field_trace(L, K, z * b), L.zero))",
	},
		"Extend a map on the common S-basis to a K-linear functional on L. "+
			"Nondegenerate pairing duality represents it uniquely by trace "+
			"multiplication; the B-action is precomposition, as in coextend_scalars."),
})}

var TraceDualValueInvertible = traceDualValueInvertibleThm{family.Add(registry.ProofEntry{
	Name: "TraceDualValueInvertible",
	Key:  "prop_61aa69e52314c60c",
	Deps: []registry.EntryLike{
		TraceDualSubmodule,
		invertible_fractional_ideal.InvertiblePartitionOfUnity,
		field_trace.FieldTraceLinear,
	},
	Build: family.Card(Statement{
		Binders: "∀L:field_on(A). ∀K S B N:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"finite_extension(L, K, L.carrier)",
			"S ⊆ K",
			"subring(field_ring(L), S)",
			"subring(field_ring(L), B)",
			"S ⊆ B",
			"invertible_fractional(«ScalarK», S, N)",
		},
		Conclusion: "trace_dual(L, K, B, N) = fractional_mul(field_ring(L), B, N, trace_dual(L, K, B, S))",
	},
		"One containment follows by trace linearity. For the other, expand one by the partition "+
			"of unity for N and its inverse and move each inverse base-field factor through the trace."),
})}

var TraceDualTestIdealInvertible = traceDualTestIdealInvertibleThm{family.Add(registry.ProofEntry{
	Name: "TraceDualTestIdealInvertible",
	Key:  "prop_ac926df721cdd45",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K S B I N:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"finite_extension(L, K, L.carrier)",
			"subring(field_ring(L), B)",
			"submodule(«ScalarS», «VectorsK», N)",
			"invertible_fractional(field_ring(L), B, I)",
		},
		Conclusion: "trace_dual(L, K, I, N) = " +
			"fractional_mul(field_ring(L), B, fractional_inverse(field_ring(L), B, I), trace_dual(L, K, B, N))",
		Abbrev: Abbrev{
			{Name: "DualB", Text: "trace_dual(L, K, B, N)"},
			{Name: "InverseI", Text: "fractional_inverse(field_ring(L), B, I)"},
			{Name: "Colon", Text: "{z:A | z ∈ L.carrier ∧ (∀i:A. i ∈ I ⇒ z * i ∈ «DualB»)}"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], K, S, B, I, N *Expr[Set[A]],
		subK, finite, subB, values, invertible Fact) {
		R := comm_ring.RingOn.Read(field.RingOn.Read(L))
		dual := a.TermAs[Set[A]]("«DualB»")
		inverse := a.TermAs[Set[A]]("«InverseI»")
		fractional := a.Conjuncts(
			a.Unfolded(invertible, fractional_ideal.InvertibleFractionalDef),
			"I is a fractional ideal",
			"I times its inverse equals B")[0]
		iInL := a.Have(
			"the test ideal lies in the field",
			"I ⊆ L.carrier",
			By(submodule.SubmoduleSubset.Read(fractional)))
		bInL := a.Have(
			"the subring lies in the field",
			"B ⊆ L.carrier",
			By(comm_ring.SubringSubset.Read(subB)))
		oneInB := a.Have(
			"the subring contains one",
			"L.one ∈ B",
			By(comm_ring.SubringOne.Read(subB)))
		testColon := a.Have(
			"the trace tests against I say that multiplication by I lands in the trace dual of B",
			"trace_dual(L, K, I, N) = «Colon»",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				b.Iff()
				b.Forward(
					"multiply every test in I by every element of B",
					func(c *Argument, inDual Fact) {
						tests := c.Conjuncts(
							c.Simplified(inDual, Fwd(TraceDualDef)),
							"z lies in the field",
							"z passes every trace test in I")
						lands := c.Have(
							"each z times i passes the trace tests in B",
							"∀i:A. i ∈ I ⇒ z * i ∈ «DualB»",
							Derive(func(d *Argument) {
								i := d.FixAs[A]("i")
								inI := d.Assume()
								iL := d.Have(
									"the test element lies in the field",
									"i ∈ L.carrier",
									BySets(inI, iInL))
								ziL := d.Have(
									"z times the test element lies in the field",
									"z * i ∈ L.carrier",
									By(tests[0], iL, ring.MulIn.Read(R).AsFact().At(z, i)))
								pairings := d.Have(
									"testing z times i against B gives a test in I",
									"∀v:A. v ∈ B ⇒ field_trace(L, K, (z * i) * v) ∈ N",
									Derive(func(e *Argument) {
										v := e.FixAs[A]("v")
										inB := e.Assume()
										vL := e.Have(
											"the subring factor lies in the field",
											"v ∈ L.carrier",
											BySets(inB, bInL))
										iv := e.TermAs[A]("i * v")
										inTest := e.Have(
											"the test ideal absorbs the subring factor",
											"i * v ∈ I",
											ByArith(
												inI,
												inB,
												iL,
												vL,
												field.RingOn.Read(L),
												submodule.SubmoduleSmul.Read(fractional).AsFact().At(v, i)))
										e.Show(
											"associate the product before taking the trace",
											By(
												Normalized,
												tests[0],
												iL,
												vL,
												inTest,
												tests[1].At(iv),
												ring.MulAssocOn.Read(R).AsFact().At(z, i, v)))
									}))
								d.Show(
									"read the trace-dual membership criterion",
									Simp(Fwd(TraceDualDef)),
									BySets(ziL, pairings))
							}))
						c.Show(
							"z carries I into the trace dual of B",
							BySets(tests[0], lands))
					})
				b.Backward(
					"read each trace test by evaluating at one in B",
					func(c *Argument, inColon Fact) {
						parts := c.Conjuncts(
							c.Simplified(inColon),
							"z lies in the field",
							"z times every element of I belongs to the trace dual of B")
						lands := c.Have(
							"testing at one recovers the trace of z times each i",
							"∀i:A. i ∈ I ⇒ field_trace(L, K, z * i) ∈ N",
							Derive(func(d *Argument) {
								i := d.FixAs[A]("i")
								inI := d.Assume()
								zi := d.TermAs[A]("z * i")
								inDual := d.Have(
									"z times i belongs to the trace dual of B",
									"z * i ∈ «DualB»",
									By(inI, parts[1].At(i)))
								tests := d.Conjuncts(
									d.Simplified(inDual, Fwd(TraceDualDef)),
									"z times i lies in the field",
									"z times i passes the tests in B")
								d.Show(
									"one belongs to B and leaves the product unchanged",
									By(tests[0], oneInB, tests[1].At(d.TermAs[A]("L.one")), ring.MulOneOn.Read(R).AsFact().At(zi)))
							}))
						c.Show(
							"read the trace dual of I",
							Simp(Fwd(TraceDualDef)),
							BySets(parts[0], lands))
					})
			}))
		dualModule := a.Have(
			"the trace dual of B is a B-submodule of L",
			"submodule(«ScalarB», «Regular», «DualB»)",
			By(subK, finite, subB, values, TraceDualSubmodule.Read(L).At(K, S, B, N)))
		divided := a.Have(
			"division by I gives precisely the colon",
			"fractional_mul(field_ring(L), B, «DualB», «InverseI») = «Colon»",
			By(
				subB,
				invertible,
				dualModule,
				invertible_fractional_ideal.MulInverseIsColon.Read(L).At(B, I, dual)))
		dualInL := a.Have(
			"the trace dual lies in the field",
			"«DualB» ⊆ L.carrier",
			By(submodule.SubmoduleSubset.Read(dualModule)))
		a.Show(
			"identify the colon and interchange the factors",
			By(
				testColon,
				divided,
				dualInL,
				fractional_ideal.FractionalInverseSubset.Read(L).At(B, I),
				fractional_ideal.FractionalMulComm.Read(L).At(B, dual, inverse)))
	}),
})}
