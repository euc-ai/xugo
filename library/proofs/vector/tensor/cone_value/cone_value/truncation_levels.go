// truncation_levels.go — the values of the truncations of a context: from some level on the
// truncations are contexts whose values at a radius rise with the level to the value of the context
// there, and at a level whose terms are nonzero the value of the truncation is at most that value;
// a bound on the values of the truncations from some level on bounds the value at the radius; and
// where every leg of the body is finite the truncations change nothing the value reads.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTruncationLevels — from some level on the truncations of a context are contexts, and at
// each radius their values rise with the level to the value of the context: take the level N
// from which the context makes its truncated terms nonzero tensors on the legs. The values at
// the levels with nonzero truncated terms are bounded, so their supremum, the value of the
// context, lies above each of them; a value within ε of it is reached at some level k, and from
// N + k on every value lies between that one and the supremum.
var ConeTruncationLevels = coneTruncationLevelsThm{family.Add(registry.ProofEntry{
	Name: "ConeTruncationLevels",
	Key:  "prop_7c8228a32e914337",
	Reading: "From some level on the truncations of a context are contexts, and " +
		"at each radius their values do not decrease as the level grows and converge " +
		"to the value of the context at that radius, which is at least each of them.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "∃N:num. " +
			"    (∀n:num. N ≤ n ⇒ cone_context_on(K, ν, cone_truncate(K, n, C))) ∧ " +
			"    (∀n m:num. ∀r:real. N ≤ n ∧ n ≤ m ⇒ «value»(n, r) ≤ «value»(m, r)) ∧ " +
			"    (∀n:num. ∀r:real. N ≤ n ⇒ «value»(n, r) ≤ cone_rear_value(K, p, C, r)) ∧ " +
			"    (∀r:real. (λn:num. «value»(n, r)) ⟶ cone_rear_value(K, p, C, r))",
		Abbrev: Abbrev{
			{Name: "nonzero", Text: "λk:num. ∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(k, x))"},
			{Name: "value", Text: "λk:num. λr:real. cone_backed_value(K, p, cone_truncate(K, k, C), r)"},
			{Name: "values", Text: "λr:real. " +
				"    {cone_backed_value(K, p, cone_truncate(K, k, C), r) | " +
				"        k:num | " +
				"        ∀x:(num → num). " +
				"            x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(k, x))}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		functional Fact,
		context cone_context.ConeContextFact[on.K],
	) {
		N, level := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(context), "N")
		a.Take(N)
		fromN := a.Have(
			"from N on the truncated terms are nonzero",
			"∀n:num. N ≤ n ⇒ «nonzero»(n)",
			By(a.Unfolded(level, cone_context.ConeLevelDef)))
		member := a.Have(
			"the value at a level with nonzero truncated terms is one of those the supremum runs over",
			"∀r:real. ∀k:num. «nonzero»(k) ⇒ «value»(k, r) ∈ «values»(r)",
			BySets())
		bounded := a.Have(
			"at each radius these values are bounded above",
			"∀r:real. ∃b:real. ∀v:real. v ∈ «values»(r) ⇒ v ≤ b",
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				b.Show(
					"by one bound for the values at all levels with nonzero truncated terms",
					BySets(functional, context, ConeBackedValueBounded.At(K, ν, p, C, r)))
			}))
		belowSup := a.Have(
			"so from N on each value is at most their supremum",
			"∀n:num. ∀r:real. N ≤ n ⇒ «value»(n, r) ≤ sup(«values»(r))",
			By(fromN, member, bounded, real_sup_inf.MemberLessEqSup))
		a.Show(
			"the truncations from N on are contexts whose values rise to the value of C",
			SplitConjAll(
				Case(
					"a truncation from N on is a context",
					By(level, context, cone_context.ConeTruncateContext)),
				Case(
					"from N on the values do not decrease with the level",
					By(fromN, functional, context, ConeBackedValueMonotone)),
				Case(
					"the value of C, their supremum, is at least each of them",
					Simp(Fwd(ConeRearValueDef)),
					By(belowSup)),
				Case(
					"and they converge to it",
					Simp(Fwd(ConeRearValueDef)),
					Unfold(real_sequences.RealConvergesToDef),
					Derive(func(b *Argument) {
						r := b.FixAs[Real]("r")
						b.FixAs[Real]("ε")
						positive := b.Assume()
						nonempty := b.Have(
							"the values at r include the one at N",
							"«values»(r) ≠ ∅",
							BySets(fromN, nat_order.LessEqRefl))
						approach := b.Have(
							"one of them lies above the supremum less ε",
							"∃v:real. v ∈ «values»(r) ∧ sup(«values»(r)) - ε < v",
							ByArith(
								nonempty,
								positive,
								real_sup_inf.SupApproach.At(
									b.TermAs[Set[Real]]("«values»(r)"),
									b.TermAs[Real]("sup(«values»(r)) - ε"))))
						k, atK := b.ObtainAs[Nat](
							"it is the value at a level k with nonzero truncated terms",
							"∃k:num. «nonzero»(k) ∧ sup(«values»(r)) - ε < «value»(k, r)",
							BySets(approach))
						near := b.Conjuncts(
							atK,
							"the truncated terms at k are nonzero",
							"the value at k lies above the supremum less ε")
						b.Take(b.TermAs[Nat]("N + k"))
						n := b.FixAs[Nat]("n")
						later := b.Assume()
						order := b.Have(
							"n lies above k and above N",
							"k ≤ n ∧ N ≤ n",
							ByArith(later))
						rising := b.Have(
							"the value at n is at least the one at k",
							"«value»(k, r) ≤ «value»(n, r)",
							By(near[0], order, functional, context, ConeBackedValueMonotone.At(K, ν, p, C, k, n, r)))
						below := b.Have(
							"and at most the supremum",
							"«value»(n, r) ≤ sup(«values»(r))",
							By(order, belowSup.At(n, r)))
						b.Show(
							"so it lies within ε of the supremum",
							ByArith(rising, below, near[1]))
					}))))
	}),
})}

// ConeFiniteLegsValue — where the terms of a context are nonzero and every
// leg of its body has finitely many labels, the truncations change nothing
// the value reads: at an assignment the truncated body is the body, so the
// tensor with rear taps and the rear reference of each truncation are those
// of the context, and the supremum over the kept levels, every level being
// kept, is the supremum of one number.
var ConeFiniteLegsValue = coneFiniteLegsValueThm{family.Add(registry.ProofEntry{
	Name: "ConeFiniteLegsValue",
	Key:  "prop_1eb2c8ada15d69ea",
	Reading: "Where the terms of a context are nonzero and every leg of its body " +
		"has finitely many labels, the body of each truncation is the body of the " +
		"context, and the value at a radius is the functional at the tensor with rear " +
		"taps less the rear reference: every level of truncation gives that one number.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀C:cone_context(A).",
		Hypotheses: []string{
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), C.body(x))",
			"cone_finite_legs(C)",
		},
		Conclusion: "(∀n:num. ∀x:(num → num). " +
			"    x ∈ cone_assignments(C) ⇒ cone_truncate(K, n, C).body(x) = C.body(x)) ∧ " +
			"(∀n:num. ∀r:real. " +
			"    cone_backed_value(K, p, cone_truncate(K, n, C), r) = cone_backed_value(K, p, C, r)) ∧ " +
			"(∀r:real. cone_rear_value(K, p, C, r) = cone_backed_value(K, p, C, r))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		nonzero, noInfiniteLeg Fact,
	) {
		finiteLegs := a.Unfolded(noInfiniteLeg, cone_context.ConeFiniteLegsDef)
		truncationIsBody := a.Have(
			"at an assignment the body has no infinite leg, so truncating it changes nothing",
			"∀n:num. ∀x:(num → num). x ∈ cone_assignments(C) ⇒ cone_truncate(K, n, C).body(x) = C.body(x)",
			By(
				finiteLegs,
				tensor_family.SiteTruncateFinite,
				cone_context.ConeTruncateDef,
				cone_context.ConeBodyDef))
		backedValue := a.Have(
			"every truncation has the value of the context at every radius",
			"∀n:num. ∀r:real. "+
				"    cone_backed_value(K, p, cone_truncate(K, n, C), r) = cone_backed_value(K, p, C, r)",
			Derive(func(b *Argument) {
				b.Fix()
				b.Fix()
				truncatedTerms := b.Have(
					"at an assignment the truncated body grouped at the sites is the term of C",
					Statement{
						Binders:    "∀x:(num → num).",
						Hypotheses: []string{"x ∈ cone_assignments(C)"},
						Conclusion: "site_group(field_ring(K), «truncated»(n, x), C.site) = cone_term(K, C, x)",
					},
					By(Normalized, truncationIsBody, cone_context.ConeTruncateDef, cone_context.ConeTermDef))
				sameBacked := b.Have(
					"so the tensors with rear taps are sums over the same assignments of the same summands",
					"cone_backed(K, cone_truncate(K, n, C), r) = cone_backed(K, C, r)",
					Simp(Fwd(ConeBackedTruncation)),
					Simp(Fwd(ConeBackedDef)),
					By(truncatedTerms, tensor_family.SiteFamilySumCongruence))
				b.Show(
					"the value of the truncation subtracts the rear reference "+
						"of C, read off its variables, alphabets and sectors",
					Simp(Fwd(ConeBackedValueTruncation)),
					Simp(Fwd(ConeBackedValueDef), Fwd(sameBacked)),
					Refl())
			}))
		rearValue := a.Have(
			"the supremum over the kept levels is the value of the context",
			"∀r:real. cone_rear_value(K, p, C, r) = cone_backed_value(K, p, C, r)",
			Derive(func(b *Argument) {
				b.Fix()
				everyLevelKept := b.Have(
					"every level keeps the terms nonzero, the truncated body being the body",
					"∀n:num. ∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(n, x))",
					By(nonzero, finiteLegs, tensor_family.SiteTruncateFinite))
				oneValue := b.Have(
					"so the values at the kept levels are the one value of the context",
					"{cone_backed_value(K, p, cone_truncate(K, n, C), r) | "+
						"    n | "+
						"    ∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(n, x))} = "+
						"{cone_backed_value(K, p, C, r)}",
					BySets(everyLevelKept, backedValue))
				b.Show(
					"the supremum of one number is that number",
					Simp(Fwd(ConeRearValueDef), Fwd(oneValue), Fwd(real_sup_inf.SupSingleton)),
					Refl())
			}))
		a.Show(
			"the three claims together",
			By(truncationIsBody, backedValue, rearValue))
	}),
})}

// ConeLevelValueBelowRear — at a level whose truncated terms are all nonzero, the value of the
// truncation at a radius is at most the value of the context there: that value is the supremum of
// the values of such levels, which are bounded (ConeBackedValueBounded), and a member of a set
// bounded above lies below its supremum.
var ConeLevelValueBelowRear = coneLevelValueBelowRearThm{family.Add(registry.ProofEntry{
	Name: "ConeLevelValueBelowRear",
	Key:  "prop_37a51bf1e6e62560",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀n:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(n, x))",
		},
		Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, C), r) ≤ cone_rear_value(K, p, C, r)",
		Abbrev: Abbrev{
			{Name: "levelValues", Text: "{cone_backed_value(K, p, cone_truncate(K, k, C), r) | " +
				"    k:num | " +
				"    ∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(k, x))}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		r *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
		nonzero Fact,
	) {
		_, bounded := a.ObtainAs[Real](
			"the values at r of the levels with nonzero terms are bounded",
			"∃B:real. ∀k:num. "+
				"    (∀x:(num → num). "+
				"        x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(k, x))) ⇒ "+
				"    cone_backed_value(K, p, cone_truncate(K, k, C), r) ≤ B",
			By(functional, context, At(ConeBackedValueBounded, K, ν, p, C, r)),
			Named("B"))
		member := a.Have(
			"the value at the level n is one of them",
			"cone_backed_value(K, p, cone_truncate(K, n, C), r) ∈ «levelValues»",
			BySets(nonzero))
		bound := a.Have(
			"and B bounds them all",
			"∀y:real. y ∈ «levelValues» ⇒ y ≤ B",
			BySets(bounded))
		a.Show(
			"so it lies below their supremum, the value of the context at r",
			By(
				bound,
				member,
				ConeRearValueDef,
				At(
					real_sup_inf.MemberLessEqSup,
					a.TermAs[Set[Real]]("«levelValues»"),
					a.TermAs[Real]("cone_backed_value(K, p, cone_truncate(K, n, C), r)"))))
	}),
})}

// ConeRearValueLevelBound — a constant that bounds the values at a radius of the truncations of a
// context from some level on bounds the value of the context at the radius: that value is the limit
// of the values at the levels (ConeTruncationLevels), and a limit of terms that are at most c from
// some index on is at most c.
var ConeRearValueLevelBound = coneRearValueLevelBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeRearValueLevelBound",
	Key:  "prop_503b64ba5fffaa01",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀N:num. " +
			"∀c r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀n:num. N ≤ n ⇒ cone_backed_value(K, p, cone_truncate(K, n, C), r) ≤ c",
		},
		Conclusion: "cone_rear_value(K, p, C, r) ≤ c",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		N *Expr[Nat],
		c, r *Expr[Real],
		functional, context, below Fact,
	) {
		converges := a.Have(
			"the values at the levels converge to the value at the radius",
			"(λn:num. cone_backed_value(K, p, cone_truncate(K, n, C), r)) ⟶ cone_rear_value(K, p, C, r)",
			By(functional, context, ConeTruncationLevels.At(K, ν, p, C)))
		a.Show(
			"a limit of terms at most c from the level N on is at most c, the limit of the constant sequence",
			By(
				below,
				converges,
				real_sequences.LimitConst.At(c),
				real_sequences.LimitLessEq.At(
					a.TermAs[Fun[Nat, Real]]("λn:num. cone_backed_value(K, p, cone_truncate(K, n, C), r)"),
					a.TermAs[Fun[Nat, Real]]("λn:num. c"),
					a.TermAs[Real]("cone_rear_value(K, p, C, r)"),
					c,
					N)))
	}),
})}
