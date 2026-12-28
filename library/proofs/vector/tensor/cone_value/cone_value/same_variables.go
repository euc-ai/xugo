// same_variables.go — two contexts on the same variables have the same assignments, rear words and
// rear reference; with the same sites and the same bodies at the assignments they have the same
// value.

package cone_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeSameVariables — a context D with the variables of C, each with C's alphabet and sector, has
// C's assignments, C's rear words and C's rear reference at every radius: the assignments read the
// alphabets of the variables, and the rear words and the rear reference their alphabets and sectors.
var ConeSameVariables = coneSameVariablesThm{family.Add(registry.ProofEntry{
	Name: "ConeSameVariables",
	Key:  "prop_75de5a07b42ef426",
	Build: family.Theorem(Statement{
		Binders: "∀C D:cone_context(A).",
		Hypotheses: []string{
			"D.arity = C.arity",
			"∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i) ∧ D.sector(i) = C.sector(i)",
		},
		Conclusion: "cone_assignments(D) = cone_assignments(C) ∧ " +
			"(∀r:real. cone_rear_word(D, r) = cone_rear_word(C, r)) ∧ " +
			"(∀r:real. cone_rear_reference(D, r) = cone_rear_reference(C, r))",
	}, func(a *Argument, C, D *Expr[ConeContext[A]], arity, variables Fact) {
		sameAssignments := a.Have(
			"D has the assignments of C, its variables having C's alphabets",
			"cone_assignments(D) = cone_assignments(C)",
			Simp(Fwd(cone_context.ConeAssignmentsDef)),
			arity.Rw(),
			By(
				variables,
				At(
					indexed_functions.IndexedFunctionsCongruence.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindI[Nat]()),
					a.TermAs[Set[Nat]]("{i:num | i < C.arity}"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("D.alphabet"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"))))
		sameWords := a.Have(
			"and the rear words of C, its variables having C's sectors",
			"∀r:real. cone_rear_word(D, r) = cone_rear_word(C, r)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("r")
				b.Show(
					"at each assignment and site the variables with a rear tap there, and their letters, agree",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("x")
						c.FixAs[Fun[Nat, Real]]("d")
						c.FixAs[Nat]("k")
						taps := c.Have(
							"the variables with a rear tap at d, and their letters, are the same",
							"(λi:num. "+
								"    COND(i < D.arity ∧ d ∈ sector_rear_points(D.sector(i), r), "+
								"        number_label(x(i)), "+
								"        λk:num. 0)) = "+
								"(λi:num. "+
								"    COND(i < C.arity ∧ d ∈ sector_rear_points(C.sector(i), r), number_label(x(i)), λk:num. 0))",
							Funext(),
							Derive(func(e *Argument) {
								e.FixAs[Nat]("i")
								e.FixAs[Nat]("l")
								e.Show(
									"the arities agree, and so do the sectors below them",
									By(arity, variables))
							}))
						c.Show(
							"so the packs agree",
							Simp(Fwd(ConeRearWordDef)),
							taps.Rw(),
							Basic())
					}))
			}))
		sameReference := a.Have(
			"and the rear reference of C, its variables having C's alphabets and sectors",
			"∀r:real. cone_rear_reference(D, r) = cone_rear_reference(C, r)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("r")
				b.Show(
					"the sums over the variables agree term by term",
					Simp(Fwd(ConeRearReferenceDef)),
					arity.Rw(),
					By(variables, real_sum.Congruence))
			}))
		a.Show(
			"the assignments, the rear words and the rear reference",
			By(sameAssignments, sameWords, sameReference))
	}),
})}

// ConeValueCongruence — two contexts on the same variables with the same sites whose bodies agree
// at every assignment have the same value at every radius and the same cone value. At every level
// the two truncations have the same assignments and rear words and the same bodies there grouped at
// the same sites, so the same tensor with rear taps; they have the same rear reference, and the
// same levels keep their terms nonzero, so the suprema at each radius agree, and with them the
// limits.
var ConeValueCongruence = coneValueCongruenceThm{family.Add(registry.ProofEntry{
	Name: "ConeValueCongruence",
	Key:  "prop_b22e95f8a07bd663",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀C D:cone_context(A).",
		Hypotheses: []string{
			"D.arity = C.arity",
			"∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i) ∧ D.sector(i) = C.sector(i)",
			"D.site = C.site",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ D.body(x) = C.body(x)",
		},
		Conclusion: "(∀r:real. cone_rear_value(K, p, D, r) = cone_rear_value(K, p, C, r)) ∧ " +
			"cone_value(K, p, D) = cone_value(K, p, C)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D *Expr[ConeContext[A]],
		arity, variables, sites, bodies Fact,
	) {
		same := a.Conjuncts(
			a.Have(
				"D has the assignments, the rear words and the rear reference of C",
				"cone_assignments(D) = cone_assignments(C) ∧ "+
					"(∀r:real. cone_rear_word(D, r) = cone_rear_word(C, r)) ∧ "+
					"(∀r:real. cone_rear_reference(D, r) = cone_rear_reference(C, r))",
				By(arity, variables, ConeSameVariables.At(C, D))),
			"D has the assignments of C",
			"its rear words",
			"and its rear reference")
		sameAssignments, sameWords, sameReference := same[0], same[1], same[2]
		values := a.Have(
			"at every level and radius the truncations of D and C have one value",
			"∀n:num. ∀r:real. "+
				"    cone_backed_value(K, p, cone_truncate(K, n, D), r) = "+
				"    cone_backed_value(K, p, cone_truncate(K, n, C), r)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.FixAs[Real]("r")
				fieldsD := cone_context.ConeTruncateFields.At(K, n, D)
				fieldsC := cone_context.ConeTruncateFields.At(K, n, C)
				truncD := b.TermAs[ConeContext[A]]("cone_truncate(K, n, D)")
				truncC := b.TermAs[ConeContext[A]]("cone_truncate(K, n, C)")
				ownD := b.Conjuncts(
					b.Have(
						"the truncation of D has D's variables, so D's assignments, rear words and rear reference",
						"cone_assignments(cone_truncate(K, n, D)) = cone_assignments(D) ∧ "+
							"cone_rear_word(cone_truncate(K, n, D), r) = cone_rear_word(D, r) ∧ "+
							"cone_rear_reference(cone_truncate(K, n, D), r) = cone_rear_reference(D, r)",
						By(fieldsD, ConeSameVariables.At(D, truncD))),
					"the truncation of D has D's assignments",
					"its rear words",
					"and its rear reference")
				ownC := b.Conjuncts(
					b.Have(
						"and the truncation of C those of C",
						"cone_assignments(cone_truncate(K, n, C)) = cone_assignments(C) ∧ "+
							"cone_rear_word(cone_truncate(K, n, C), r) = cone_rear_word(C, r) ∧ "+
							"cone_rear_reference(cone_truncate(K, n, C), r) = cone_rear_reference(C, r)",
						By(fieldsC, ConeSameVariables.At(C, truncC))),
					"the truncation of C has C's assignments",
					"its rear words",
					"and its rear reference")
				backed := b.Have(
					"so the two truncations have one tensor with rear taps, term by term over one set of assignments",
					"cone_backed(K, cone_truncate(K, n, D), r) = cone_backed(K, cone_truncate(K, n, C), r)",
					Simp(
						Fwd(ConeBackedDef),
						Fwd(cone_context.ConeTermDef),
						Fwd(ownD[0]),
						Fwd(ownC[0]),
						Fwd(ownD[1]),
						Fwd(ownC[1]),
						Fwd(sameAssignments),
						Fwd(sameWords)),
					By(fieldsD, fieldsC, sites, bodies, tensor_family.SiteFamilySumCongruence))
				b.Show(
					"and one rear reference",
					Simp(Fwd(ConeBackedValueDef)),
					By(backed, ownD[2], ownC[2], sameReference))
			}))
		radius := a.Have(
			"the same levels keep the terms nonzero, so the values at every radius agree",
			"∀r:real. cone_rear_value(K, p, D, r) = cone_rear_value(K, p, C, r)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("r")
				levels := b.Have(
					"D and C keep their truncated terms nonzero at the same levels, their bodies agreeing",
					"∀n:num. "+
						"    (∀x:(num → num). "+
						"        x ∈ cone_assignments(C) ⇒ "+
						"        site_nonzero(field_ring(K), site_truncate(field_ring(K), n, D.body(x)))) ⇔ "+
						"    (∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(n, x)))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("n")
						c.Show(
							"at each assignment of C the two bodies are one",
							By(bodies))
					}))
				sameSets := b.Have(
					"so the values at the levels kept are one set",
					"{cone_backed_value(K, p, cone_truncate(K, n, D), r) | "+
						"    n:num | "+
						"    ∀x:(num → num). "+
						"        x ∈ cone_assignments(C) ⇒ "+
						"        site_nonzero(field_ring(K), site_truncate(field_ring(K), n, D.body(x)))} = "+
						"{cone_backed_value(K, p, cone_truncate(K, n, C), r) | "+
						"    n:num | "+
						"    ∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(n, x))}",
					BySets(levels, values))
				b.Show(
					"the two suprema are of one set",
					Simp(Fwd(ConeRearValueDef), Fwd(sameAssignments)),
					By(sameSets))
			}))
		a.Show(
			"and so do the limits",
			SplitConj(
				Case(
					"at every radius",
					By(radius)),
				Case(
					"in the limit",
					Simp(Fwd(ConeValueDef)),
					By(radius))))
	}),
})}
