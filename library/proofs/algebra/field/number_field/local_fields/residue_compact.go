// residue_compact.go — the closed unit ball of the completion at a nonzero
// prime is sequentially compact: finitely many residues at every level
// refine any infinitely many indices, a diagonal choice of indices makes a
// Cauchy subsequence, and completeness gives its limit.

package local_fields

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicResidueRefine — among infinitely many terms of a sequence of the
// valuation ring, infinitely many are congruent to one element of the ring
// modulo the n-th ideal. The residue classes modulo the n-th ideal are
// finitely many, so the class of a term takes one value infinitely often on
// I; the indices taking it are congruent to the term at one of them.
var AdicResidueRefine = adicResidueRefineThm{family.Add(registry.ProofEntry{
	Name: "AdicResidueRefine",
	Key:  "prop_c3e2dc425356fb00",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num. ∀a:(num → complex). ∀I:set(num).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"∀i:num. a(i) ∈ adic_ideal(K, P, 0)",
			"infinite(I)",
		},
		Conclusion: "∃J:set(num). " +
			"    J ⊆ I ∧ " +
			"    infinite(J) ∧ " +
			"    (∃c:complex. " +
			"        c ∈ adic_ideal(K, P, 0) ∧ " +
			"        (∀k:num. k ∈ J ⇒ adic_field(K, P).sub(a(k), c) ∈ adic_ideal(K, P, n)))",
		Abbrev: Abbrev{
			{Name: "Rel", Text: "λx y:complex. y ∈ left_coset(adic_field(K, P).add, x, adic_ideal(K, P, n))"},
			{Name: "E", Text: "relation_on(adic_ideal(K, P, 0), «Rel»)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		host, prime Fact,
		n *Expr[Nat],
		a *Arrow[Nat, Complex],
		terms Fact,
		I *Expr[Set[Nat]],
		infinite Fact,
	) {
		model := arg.Conjuncts(
			arg.Unfolded(GroupPremises(host, prime, AdicModelChosen.At(K, P)), AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it",
			"the embedding keeps the order of K",
			"K is dense in it",
			"it is complete")
		completion := model[0]
		residues := arg.TermAs[Set[Complex]]("adic_ideal(K, P, n)")
		ring := arg.TermAs[Set[Complex]]("adic_ideal(K, P, 0)")
		class := arg.TermAs[Fun[Nat, Set[Complex]]]("λi:num. equivalence_class(«E», a(i))")
		equiv := arg.Have(
			"congruence modulo the n-th ideal is an equivalence on the valuation ring",
			"equivalence_on(adic_ideal(K, P, 0), «Rel»)",
			By(host, prime, AdicIdealCosets.At(K, P, n)))
		count := arg.Conjuncts(
			GroupPremises(host, prime, AdicCosetCount.At(K, P, n)),
			"the valuation ring has finitely many classes modulo the n-th ideal",
			"N(P)ⁿ of them")
		inField := arg.Have(
			"the ideals lie in the completion",
			"adic_ideal(K, P, n) ⊆ adic_field(K, P).carrier ∧ adic_ideal(K, P, 0) ⊆ adic_field(K, P).carrier",
			Simp(Fwd(AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			BySets())
		fields := arg.Conjuncts(
			inField,
			"the n-th ideal lies in the completion",
			"so does the valuation ring")
		finitely := arg.Have(
			"the classes of the terms of I are among those finitely many classes",
			"finite(image(λi:num. equivalence_class(«E», a(i)), I))",
			By(
				count[0],
				quotient_group.LeftCosetsDef,
				finite_set.FiniteSubset,
				arg.Have(
					"each is the class of a point of the valuation ring",
					"image(λi:num. equivalence_class(«E», a(i)), I) ⊆ quotient_on(adic_ideal(K, P, 0), «Rel»)",
					Simp(Fwd(set_image.ImageSubsetIff)),
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						b.Assume()
						b.Show(
							"a(i) lies in the valuation ring",
							By(
								terms.At(i),
								equivalence.ClassInQuotientOn.At(
									ring,
									b.TermAs[Fun2[Complex, Complex, Bool]]("«Rel»"),
									b.TermAs[Complex]("a(i)"))))
					}))))
		index, fibre := arg.ObtainAs[Nat](
			"so one class is taken infinitely often on I",
			"∃i:num. "+
				"    i ∈ I ∧ "+
				"    infinite({k:num | k ∈ I ∧ equivalence_class(«E», a(k)) = equivalence_class(«E», a(i))})",
			By(infinite, finitely, finite_set.FiniteImageInfinite.At(class, I)))
		parts := arg.Conjuncts(
			fibre,
			"i lies in I",
			"the indices of I whose terms have the class of a(i) are infinitely many")
		centre := arg.TermAs[Complex]("a(i)")
		cm := arg.MemberOf[on.Any](centre, arg.Have(
			"a(i) lies in the completion",
			"a(i) ∈ adic_field(K, P).carrier",
			BySets(terms.At(index), fields[1])))
		arg.Take(
			arg.TermAs[Set[Nat]](
				"{k:num | k ∈ I ∧ equivalence_class(«E», a(k)) = equivalence_class(«E», a(i))}"))
		arg.Do(SplitConjAll(
			Case(
				"those indices lie in I",
				BySets()),
			Case(
				"they are infinitely many",
				By(parts[1])),
			Case(
				"each term is congruent to a(i) modulo the n-th ideal",
				Derive(func(b *Argument) {
					b.Take(centre)
					b.Do(SplitConj(
						Case(
							"a(i) lies in the valuation ring",
							By(terms.At(index))),
						Case(
							"a term of the class of a(i) differs from it by an element of the n-th ideal",
							Derive(func(c *Argument) {
								k := c.FixAs[Nat]("k")
								member := c.Assume()
								sameClass := c.Conjuncts(
									c.Have(
										"k lies in I, and a(k) has the class of a(i)",
										"k ∈ I ∧ equivalence_class(«E», a(k)) = equivalence_class(«E», a(i))",
										BySets(member)),
									"k lies in I",
									"a(k) has the class of a(i)")
								km := c.MemberOf[on.Any](c.TermAs[Complex]("a(k)"), c.Have(
									"a(k) lies in the completion",
									"a(k) ∈ adic_field(K, P).carrier",
									BySets(terms.At(k), fields[1])))
								related := c.Have(
									"so a(k) lies in the coset of a(i)",
									"a(k) ∈ left_coset(adic_field(K, P).add, a(i), adic_ideal(K, P, n))",
									By(
										sameClass[1],
										equivalence.ClassOnEqIff.Read(equiv).At(
											c.MemberOf[on.Any](centre, terms.At(index)),
											c.MemberOf[on.Any](c.TermAs[Complex]("a(k)"), terms.At(k)))))
								c.Show(
									"and a(k) − a(i) lies in the n-th ideal",
									By(related, fields[0], cm, km, field.FieldCosetMember.Read(completion).At(residues, cm, km)))
							})),
					))
				})),
		))
	}),
})}

// AdicCauchySubsequence — every sequence of the valuation ring has a Cauchy
// subsequence. The indices are refined level by level (AdicResidueRefine):
// I(0) holds every index, and I(n + 1) is an infinite part of I(n) whose
// terms are congruent modulo the n-th ideal to one element of the ring. A
// strictly increasing σ picks an index from each I(j + 1); past n every σ(j)
// lies in I(n + 1), so any two of those terms differ by an element of the
// n-th ideal, through the element of that level.
var AdicCauchySubsequence = adicCauchySubsequenceThm{family.Add(registry.ProofEntry{
	Name: "AdicCauchySubsequence",
	Key:  "prop_192677b460807814",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀a:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"∀i:num. a(i) ∈ adic_ideal(K, P, 0)",
		},
		Conclusion: "∃σ:(num → num). " +
			"    (∀j:num. σ(j) < σ(j + 1)) ∧ " +
			"    (∀n:num. ∃m:num. ∀i j:num. " +
			"        m ≤ i ∧ m ≤ j ⇒ adic_field(K, P).sub(a(σ(i)), a(σ(j))) ∈ adic_ideal(K, P, n))",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		host, prime Fact,
		a *Arrow[Nat, Complex],
		terms Fact,
	) {
		model := arg.Conjuncts(
			arg.Unfolded(GroupPremises(host, prime, AdicModelChosen.At(K, P)), AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it",
			"the embedding keeps the order of K",
			"K is dense in it",
			"it is complete")
		completion := model[0]
		valuation := model[1]
		adicOrder := arg.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		ringInField := arg.Have(
			"the valuation ring lies in the completion",
			"adic_ideal(K, P, 0) ⊆ adic_field(K, P).carrier",
			Simp(Fwd(AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			BySets())
		refinable := arg.Have(
			"at each level n, infinitely many indices I have infinitely many "+
				"whose terms are congruent to one element modulo the n-th ideal",
			Statement{
				Binders: "∀I:set(num). ∀n:num.",
				Hypotheses: []string{
					"infinite(I)",
				},
				Conclusion: "∃J:set(num). " +
					"    J ⊆ I ∧ " +
					"    infinite(J) ∧ " +
					"    (∃c:complex. " +
					"        c ∈ adic_ideal(K, P, 0) ∧ " +
					"        (∀k:num. k ∈ J ⇒ adic_field(K, P).sub(a(k), c) ∈ adic_ideal(K, P, n)))",
			},
			Derive(func(e *Argument) {
				I := e.FixAs[Set[Nat]]("I")
				n := e.FixAs[Nat]("n")
				infinite := e.Assume()
				e.Show(
					"refining I at level n",
					By(GroupPremises(host, prime, terms, infinite, AdicResidueRefine.At(K, P, n, a, I))))
			}))
		// R(I, n) chooses, in an infinite I, an infinite part whose terms are
		// congruent modulo the n-th ideal to one element of the ring.
		R, refinement := arg.ObtainAs[Fun2[Set[Nat], Nat, Set[Nat]]](
			"one such part chosen for every infinite I and every level n",
			"∃R:(set(num) → num → set(num)). ∀I:set(num). ∀n:num. "+
				"    infinite(I) ⇒ "+
				"    R(I, n) ⊆ I ∧ "+
				"    infinite(R(I, n)) ∧ "+
				"    (∃c:complex. "+
				"        c ∈ adic_ideal(K, P, 0) ∧ "+
				"        (∀k:num. k ∈ R(I, n) ⇒ adic_field(K, P).sub(a(k), c) ∈ adic_ideal(K, P, n)))",
			By(refinable))
		I, levels := arg.ObtainAs[Fun[Nat, Set[Nat]]](
			"the levels: I(0) holds every index, and I(n + 1) is R(I(n), n)",
			"∃I:(num → set(num)). I(0) = 𝕌 ∧ (∀n:num. I(n + 1) = R(I(n), n))",
			By(peano.Recursion.At(R, arg.TermAs[Set[Nat]]("𝕌")), nat_arith.Add1))
		level := arg.Conjuncts(
			levels,
			"I(0) holds every index",
			"I(n + 1) refines I(n)")
		infiniteLevels := arg.Have(
			"every level is infinite",
			"∀n:num. infinite(I(n))",
			Derive(func(e *Argument) {
				e.Induct("n")
				e.Base(
					"I(0) holds every index, infinitely many",
					By(level[0], num_segment.Infinite))
				e.Step(
					"R keeps infinitely many indices of an infinite level",
					func(g *Argument, ih Fact) {
						n := g.TermAs[Nat]("n")
						g.Do(Simp(Fwd(nat_arith.Add1)))
						g.Show(
							"I(n + 1) is R(I(n), n), infinite as I(n) is",
							By(Normalized, ih, level[1].At(n), refinement.At(g.TermAs[Set[Nat]]("I(n)"), n)))
					})
			}))
		shrink := arg.Have(
			"each level lies in the one before, and its terms are "+
				"congruent to one element modulo the ideal of that level",
			"∀n:num. "+
				"    I(n + 1) ⊆ I(n) ∧ "+
				"    (∃c:complex. "+
				"        c ∈ adic_ideal(K, P, 0) ∧ "+
				"        (∀k:num. k ∈ I(n + 1) ⇒ adic_field(K, P).sub(a(k), c) ∈ adic_ideal(K, P, n)))",
			Derive(func(e *Argument) {
				n := e.FixAs[Nat]("n")
				e.Show(
					"I(n + 1) is R(I(n), n), and I(n) is infinite",
					By(Normalized, level[1].At(n), refinement.At(e.TermAs[Set[Nat]]("I(n)"), n), infiniteLevels.At(n)))
			}))
		decreasing := arg.Have(
			"the levels decrease all the way: I(n) lies in I(m) whenever m ≤ n",
			"∀n m:num. m ≤ n ⇒ I(n) ⊆ I(m)",
			By(shrink, At(order.DecreasingFromSteps, I)))
		_, selection := arg.ObtainAs[Fun[Nat, Nat]](
			"a strictly increasing σ picks an index from each level I(j + 1)",
			"∃σ:(num → num). (∀j:num. σ(j) < σ(j + 1)) ∧ (∀j:num. σ(j) ∈ I(j + 1))",
			By(
				infiniteLevels,
				complete_metric.IncreasingSelection.At(arg.TermAs[Fun[Nat, Set[Nat]]]("λj:num. I(j + 1)"))))
		picked := arg.Conjuncts(
			selection,
			"σ is strictly increasing",
			"σ(j) lies in the level I(j + 1)")
		arg.Take(arg.TermAs[Fun[Nat, Nat]]("σ"))
		arg.Do(SplitConj(
			Case(
				"σ is strictly increasing",
				By(picked[0])),
			Case(
				"past n the terms lie in level n + 1, congruent modulo the n-th ideal to one element",
				Derive(func(e *Argument) {
					n := e.FixAs[Nat]("n")
					centred := e.Conjuncts(
						shrink.At(n),
						"level n + 1 lies in level n",
						"the terms of level n + 1 are congruent to one element modulo the n-th ideal")
					c, centre := e.UnpackAs[Complex](centred[1], "c")
					around := e.Conjuncts(
						centre,
						"c lies in the valuation ring",
						"the terms of level n + 1 differ from c by elements of the n-th ideal")
					cm := e.MemberOf[on.Any](c, e.Have(
						"c lies in the completion",
						"c ∈ adic_field(K, P).carrier",
						BySets(around[0], ringInField)))
					e.Take(n)
					i := e.FixAs[Nat]("i")
					j := e.FixAs[Nat]("j")
					past := e.Conjuncts(
						e.Assume(),
						"i is past n",
						"j is past n")
					σi := e.TermAs[Nat]("σ(i)")
					σj := e.TermAs[Nat]("σ(j)")
					inLevel := e.Have(
						"σ(i) and σ(j) lie in their levels i + 1 and j + 1, which lie in level n + 1",
						"σ(i) ∈ I(n + 1) ∧ σ(j) ∈ I(n + 1)",
						ByArith(
							picked[1].At(i),
							picked[1].At(j),
							past[0],
							past[1],
							decreasing.At(e.TermAs[Nat]("i + 1"), e.TermAs[Nat]("n + 1")),
							decreasing.At(e.TermAs[Nat]("j + 1"), e.TermAs[Nat]("n + 1")),
							set_basic.SubsetDef))
					levelParts := e.Conjuncts(
						inLevel,
						"σ(i) lies in level n + 1",
						"σ(j) lies in level n + 1")
					xi := e.MemberOf[on.Any](e.TermAs[Complex]("a(σ(i))"), e.Have(
						"a(σ(i)) lies in the completion",
						"a(σ(i)) ∈ adic_field(K, P).carrier",
						BySets(terms.At(σi), ringInField)))
					xj := e.MemberOf[on.Any](e.TermAs[Complex]("a(σ(j))"), e.Have(
						"a(σ(j)) lies in the completion",
						"a(σ(j)) ∈ adic_field(K, P).carrier",
						BySets(terms.At(σj), ringInField)))
					di := e.TermAs[Complex]("adic_field(K, P).sub(a(σ(i)), c)")
					dj := e.TermAs[Complex]("adic_field(K, P).sub(a(σ(j)), c)")
					e.Show(
						"a(σ(i)) − a(σ(j)) = (a(σ(i)) − c) − (a(σ(j)) − c), a difference of two elements of the n-th ideal",
						By(
							e.Have(
								"a(σ(i)) − a(σ(j)) = (a(σ(i)) − c) − (a(σ(j)) − c)",
								"adic_field(K, P).sub(a(σ(i)), a(σ(j))) = "+
									"adic_field(K, P).sub(adic_field(K, P).sub(a(σ(i)), c), adic_field(K, P).sub(a(σ(j)), c))",
								ByArith(completion, xi, xj, cm)),
							valuation,
							around[1].At(σi),
							around[1].At(σj),
							levelParts[0],
							levelParts[1],
							AdicIdealDef,
							field_completion.AdicBallClosed.Read(completion).At(adicOrder, n, di, dj)))
				})),
		))
	}),
})}

// AdicIntegersCompact — the valuation ring of the completion is sequentially
// compact: every sequence of it has a subsequence converging in it. A Cauchy
// subsequence a ∘ σ (AdicCauchySubsequence) converges to some y in the
// completion, which is complete; past some m its terms lie within the unit
// ball of y, so y = a(σ(m)) − (a(σ(m)) − y) lies in the valuation ring.
var AdicIntegersCompact = adicIntegersCompactThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegersCompact",
	Key:  "prop_7d4e129935f1b18",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀a:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"∀i:num. a(i) ∈ adic_ideal(K, P, 0)",
		},
		Conclusion: "∃y:complex. ∃k:(num → num). " +
			"    y ∈ adic_ideal(K, P, 0) ∧ " +
			"    (∀j:num. k(j) < k(suc(j))) ∧ " +
			"    (∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ adic_field(K, P).sub(a(k(i)), y) ∈ adic_ideal(K, P, n))",
		Abbrev: Abbrev{
			{Name: "B", Text: "λn:num. adic_ball(adic_field(K, P), adic_order(K, P), n)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		host, prime Fact,
		a *Arrow[Nat, Complex],
		terms Fact,
	) {
		model := arg.Conjuncts(
			arg.Unfolded(GroupPremises(host, prime, AdicModelChosen.At(K, P)), AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it",
			"the embedding keeps the order of K",
			"K is dense in it",
			"it is complete")
		completion := model[0]
		valuation := model[1]
		adicOrder := arg.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		ringInField := arg.Have(
			"the valuation ring lies in the completion",
			"adic_ideal(K, P, 0) ⊆ adic_field(K, P).carrier",
			Simp(Fwd(AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			BySets())
		_, subsequence := arg.ObtainAs[Fun[Nat, Nat]](
			"a has a Cauchy subsequence a ∘ σ",
			"∃σ:(num → num). "+
				"    (∀j:num. σ(j) < σ(j + 1)) ∧ "+
				"    (∀n:num. ∃m:num. ∀i j:num. "+
				"        m ≤ i ∧ m ≤ j ⇒ adic_field(K, P).sub(a(σ(i)), a(σ(j))) ∈ adic_ideal(K, P, n))",
			By(GroupPremises(host, prime, terms, AdicCauchySubsequence.At(K, P, a))))
		cauchy := arg.Conjuncts(
			subsequence,
			"σ is strictly increasing",
			"a ∘ σ is Cauchy")
		inField := arg.Have(
			"the terms of a ∘ σ lie in the completion",
			"∀i:num. a(σ(i)) ∈ adic_field(K, P).carrier",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"a(σ(i)) lies in the valuation ring",
					BySets(terms.At(b.TermAs[Nat]("σ(i)")), ringInField))
			}))
		sequence := arg.TermAs[Fun[Nat, Complex]]("λi:num. a(σ(i))")
		y, limit := arg.ObtainAs[Complex](
			"the completion is complete: a ∘ σ converges to some y",
			"∃y:complex. adic_converges(adic_field(K, P), adic_order(K, P), λi:num. a(σ(i)), y)",
			By(model[5].At(sequence), inField, arg.Simplified(cauchy[1], Fwd(AdicIdealDef))))
		converges := arg.Conjuncts(
			arg.Have(
				"y lies in the completion, and a ∘ σ less y is null",
				"y ∈ adic_field(K, P).carrier ∧ "+
					"(λi:num. adic_field(K, P).sub(a(σ(i)), y)) ∈ adic_null(adic_field(K, P), adic_order(K, P))",
				By(
					limit,
					valuation,
					inField,
					field_completion.AdicConvergesNull.Read(completion).At(adicOrder, sequence, y))),
			"y lies in the completion",
			"a ∘ σ less y is null")
		null := field_completion.NullParts(arg, converges[1])
		m, near := arg.ObtainAs[Nat](
			"past some m the terms lie in the unit ball about y",
			"∃m:num. ∀i:num. m ≤ i ⇒ adic_field(K, P).sub(a(σ(i)), y) ∈ «B»(0)",
			By(null[1].At(arg.TermAs[Nat]("0"))))
		σm := arg.TermAs[Nat]("σ(m)")
		xm := arg.MemberOf[on.Any](arg.TermAs[Complex]("a(σ(m))"), inField.At(m))
		ym := arg.MemberOf[on.Any](y, converges[0])
		difference := arg.TermAs[Complex]("adic_field(K, P).sub(a(σ(m)), y)")
		inRing := arg.Have(
			"y = a(σ(m)) − (a(σ(m)) − y), a difference of two elements of the valuation ring",
			"y ∈ adic_ideal(K, P, 0)",
			By(
				arg.Have(
					"y = a(σ(m)) − (a(σ(m)) − y)",
					"y = adic_field(K, P).sub(a(σ(m)), adic_field(K, P).sub(a(σ(m)), y))",
					ByArith(completion, xm, ym)),
				valuation,
				terms.At(σm),
				near.At(m),
				nat_order.LessEqRefl.At(m),
				AdicIdealDef,
				field_completion.AdicBallClosed.Read(completion).At(
					adicOrder,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Complex]("a(σ(m))"),
					difference)))
		arg.Take(y)
		arg.Take(arg.TermAs[Fun[Nat, Nat]]("σ"))
		arg.Do(SplitConjAll(
			Case(
				"y lies in the valuation ring",
				By(inRing)),
			Case(
				"σ is strictly increasing",
				By(cauchy[0], nat_arith.Add1)),
			Case(
				"a ∘ σ converges to y",
				Simp(Fwd(AdicIdealDef)),
				By(null[1]))))
	}),
})}
