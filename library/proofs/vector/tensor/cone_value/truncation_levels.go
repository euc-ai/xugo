// truncation_levels.go — the truncations of a context: truncated at a level
// where its terms are nonzero tensors on the legs it is again a context; from
// some level on the truncations are contexts whose values rise with the level
// to the value of the context; and where every leg of the body is finite the
// truncations change nothing the value reads.

package cone_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTruncateContext — a context truncated at a level where every truncated
// term is a nonzero tensor on the legs is again a context: the truncation
// keeps the variables, alphabets, sectors, legs and sites, so it has the
// assignments of C; its terms have finitely many labels on every leg, so
// each is its own truncation at every level and no leg is infinite; a
// nonzero coefficient of a truncated term is one of the term, so the taps of
// C still separate, and its ν is at most M, the decay of C at sum zero.
var ConeTruncateContext = coneTruncateContextThm{family.Add(registry.ProofEntry{
	Name: "ConeTruncateContext",
	Key:  "prop_1eaa1e204b41f21",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀n:num. ∀C:cone_context(A).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    site_tensor_on(field_ring(K), " +
				"        {j:num | j < C.legs}, " +
				"        site_truncate(field_ring(K), n, C.body(x))) ∧ " +
				"    site_nonzero(field_ring(K), site_truncate(field_ring(K), n, C.body(x)))",
		},
		Conclusion: "cone_context_on(K, ν, cone_truncate(K, n, C))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		n *Expr[Nat],
		C *Expr[ConeContext[A]],
		context, level Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(context, ConeContextOnDef),
			"each variable has a finite nonempty alphabet and a sector of positive length",
			"the legs stand in the plane",
			"the body has one format",
			"an infinite leg is a leg",
			"from some level on the truncated terms are nonzero tensors on the legs",
			"there are separating taps",
			"the coefficients decay along the infinite legs")
		same := a.Have(
			"the truncation has the variables and alphabets of C, so its assignments",
			"cone_assignments(cone_truncate(K, n, C)) = cone_assignments(C)",
			Simp(Fwd(ConeAssignmentsDef), Fwd(ConeTruncateDef)),
			Refl())
		finiteLegs := a.Have(
			"every leg of a truncated term has finitely many labels",
			Statement{
				Binders: "∀x:(num → num). ∀j:num.",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "finite(site_truncate(field_ring(K), n, C.body(x)).labels(j))",
			},
			By(level, site_tensor.SiteTensorOnDef))
		again := a.Have(
			"so a truncated term is its own truncation at every level",
			Statement{
				Binders: "∀m:num. ∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "site_truncate(field_ring(K), m, site_truncate(field_ring(K), n, C.body(x))) = " +
					"site_truncate(field_ring(K), n, C.body(x))",
			},
			By(finiteLegs, SiteTruncateFinite))
		atLevels := a.Have(
			"and from any level on its truncations are nonzero tensors on the legs",
			"∃N:num. ∀m:num. ∀x:(num → num). "+
				"    N ≤ m ∧ x ∈ cone_assignments(C) ⇒ "+
				"    site_tensor_on(field_ring(K), "+
				"        {j:num | j < C.legs}, "+
				"        site_truncate(field_ring(K), m, site_truncate(field_ring(K), n, C.body(x)))) ∧ "+
				"    site_nonzero(field_ring(K), "+
				"        site_truncate(field_ring(K), m, site_truncate(field_ring(K), n, C.body(x))))",
			By(level, again))
		format := a.Have(
			"the truncated terms share the format of the terms",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "site_truncate(field_ring(K), n, C.body(x)).labels = " +
					"site_truncate(field_ring(K), n, C.body(y)).labels",
			},
			By(Normalized, parts[2]))
		kept := a.Have(
			"a nonzero coefficient of a truncated term is the coefficient of the term",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"site_truncate(field_ring(K), n, C.body(x)).coeff(y) ≠ K.zero",
				},
				Conclusion: "site_truncate(field_ring(K), n, C.body(x)).coeff(y) = C.body(x).coeff(y) ∧ " +
					"C.body(x).coeff(y) ≠ K.zero",
			},
			By(SiteTruncateDef))
		J, l, taps := a.Unpack2(parts[5])
		tap := a.Conjuncts(
			taps,
			"the taps are legs",
			"a tap has finitely many labels",
			"a nonzero coefficient carries the label l(j, x) on the tap j",
			"the labels on the taps tell the assignments apart")
		separating := a.Have(
			"J and l are separating taps of the truncation",
			"∃J:set(num). ∃l:(num → (num → num) → num → num). "+
				"    (∀j:num. j ∈ J ⇒ j < C.legs) ∧ "+
				"    (∀j:num. ∀x:(num → num). "+
				"        j ∈ J ∧ x ∈ cone_assignments(C) ⇒ "+
				"        finite(site_truncate(field_ring(K), n, C.body(x)).labels(j))) ∧ "+
				"    (∀j:num. ∀x:(num → num). ∀y:(num → num → num). "+
				"        j ∈ J ∧ "+
				"        x ∈ cone_assignments(C) ∧ "+
				"        site_truncate(field_ring(K), n, C.body(x)).coeff(y) ≠ K.zero ⇒ "+
				"        y(j) = l(j, x)) ∧ "+
				"    (∀x y:(num → num). "+
				"        x ∈ cone_assignments(C) ∧ "+
				"        y ∈ cone_assignments(C) ∧ "+
				"        (∀j:num. j ∈ J ⇒ l(j, x) = l(j, y)) ⇒ "+
				"        x = y)",
			Derive(func(b *Argument) {
				b.Take(J)
				b.Take(l)
				b.Show(
					"a nonzero truncated coefficient is a coefficient of the term",
					By(tap[0], finiteLegs, tap[2], kept, tap[3]))
			}))
		e, M, decay := a.Unpack2(parts[6])
		decays := a.Conjuncts(
			decay,
			"e is positive",
			"a nonzero coefficient has ν at most M less e times the sum of its indices")
		nonneg := a.Have(
			"the sum of the indices is never negative",
			"∀x:(num → num). ∀y:(num → num → num). "+
				"    &0 ≤ Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &y(j, 0))",
			ByArith(real_sum.Nonneg))
		zero := a.Have(
			"over the legs of a truncated term, all finite, it is zero",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "Σ_{j<C.legs} COND(finite(site_truncate(field_ring(K), n, C.body(x)).labels(j)), &0, &y(j, 0)) = " +
					"&0",
			},
			By(finiteLegs, real_sum.EqZero))
		bounded := a.Have(
			"so ν of a nonzero coefficient of a truncated term is at most M",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"site_truncate(field_ring(K), n, C.body(x)).coeff(y) ≠ K.zero",
				},
				Conclusion: "ν(site_truncate(field_ring(K), n, C.body(x)).coeff(y)) ≤ " +
					"M - " +
					"e * Σ_{j<C.legs} COND(finite(site_truncate(field_ring(K), n, C.body(x)).labels(j)), &0, &y(j, 0))",
			},
			Derive(func(b *Argument) {
				x := b.Fix()
				y := b.Fix()
				nonzero := b.Assume()
				b.Show(
					"e times a nonnegative sum takes nothing from M, and the truncated sum is zero",
					ByArith(kept.At(x, y), decays[1].At(x, y), nonneg.At(x, y), zero.At(x, y), decays[0], nonzero))
			}))
		decaying := a.Have(
			"e and M are decay constants of the truncation",
			"∃e M:real. "+
				"    &0 < e ∧ "+
				"    (∀x:(num → num). ∀y:(num → num → num). "+
				"        x ∈ cone_assignments(C) ∧ "+
				"        site_truncate(field_ring(K), n, C.body(x)).coeff(y) ≠ K.zero ⇒ "+
				"        (∀j:num. "+
				"            ¬finite(site_truncate(field_ring(K), n, C.body(x)).labels(j)) ⇒ "+
				"            y(j) = number_label(y(j, 0))) ∧ "+
				"        ν(site_truncate(field_ring(K), n, C.body(x)).coeff(y)) ≤ "+
				"        M - "+
				"        e * "+
				"        Σ_{j<C.legs} COND(finite(site_truncate(field_ring(K), n, C.body(x)).labels(j)), &0, &y(j, 0)))",
			Derive(func(b *Argument) {
				b.Take(e)
				b.Take(M)
				b.Show(
					"no leg of a truncated term is infinite",
					By(decays[0], finiteLegs, bounded))
			}))
		a.Show(
			"so the truncation of C at n is a context",
			Unfold(ConeContextOnDef),
			same.Rw(),
			By(parts[0], parts[1], format, finiteLegs, atLevels, separating, decaying))
	}),
})}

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
				"    x ∈ cone_assignments(C) ⇒ " +
				"    site_nonzero(field_ring(K), site_truncate(field_ring(K), k, C.body(x)))"},
			{Name: "value", Text: "λk:num. λr:real. cone_backed_value(K, p, cone_truncate(K, k, C), r)"},
			{Name: "values", Text: "λr:real. " +
				"    {cone_backed_value(K, p, cone_truncate(K, k, C), r) | " +
				"        k:num | " +
				"        ∀x:(num → num). " +
				"            x ∈ cone_assignments(C) ⇒ " +
				"            site_nonzero(field_ring(K), site_truncate(field_ring(K), k, C.body(x)))}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		functional, context Fact,
	) {
		N, level := a.ObtainAs[Nat](
			"a level N from which the truncated terms are nonzero tensors on the legs",
			"∃N:num. ∀n:num. ∀x:(num → num). "+
				"    N ≤ n ∧ x ∈ cone_assignments(C) ⇒ "+
				"    site_tensor_on(field_ring(K), "+
				"        {j:num | j < C.legs}, "+
				"        site_truncate(field_ring(K), n, C.body(x))) ∧ "+
				"    site_nonzero(field_ring(K), site_truncate(field_ring(K), n, C.body(x)))",
			By(context, ConeContextOnDef))
		a.Take(N)
		fromN := a.Have(
			"from N on the truncated terms are nonzero",
			"∀n:num. N ≤ n ⇒ «nonzero»(n)",
			By(level))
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
					By(level, context, ConeTruncateContext)),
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
	Key:  "prop_3500cbc6b87ec595",
	Reading: "Where the terms of a context are nonzero and every leg of its body " +
		"has finitely many labels, the body of each truncation is the body of the " +
		"context, and the value at a radius is the functional at the tensor with rear " +
		"taps less the rear reference: every level of truncation gives that one number.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀C:cone_context(A).",
		Hypotheses: []string{
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), C.body(x))",
			"∀x:(num → num). ∀j:num. x ∈ cone_assignments(C) ⇒ finite(C.body(x).labels(j))",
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
		nonzero, finiteLegs Fact,
	) {
		truncationIsBody := a.Have(
			"at an assignment the body has no infinite leg, so truncating it changes nothing",
			"∀n:num. ∀x:(num → num). x ∈ cone_assignments(C) ⇒ cone_truncate(K, n, C).body(x) = C.body(x)",
			By(finiteLegs, SiteTruncateFinite, ConeTruncateDef, ConeBodyDef))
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
						Conclusion: "site_group(field_ring(K), site_truncate(field_ring(K), n, C.body(x)), C.site) = " +
							"cone_term(K, C, x)",
					},
					By(truncationIsBody, ConeTruncateDef, ConeTermDef))
				sameBacked := b.Have(
					"so the tensors with rear taps are sums over the same assignments of the same summands",
					"cone_backed(K, cone_truncate(K, n, C), r) = cone_backed(K, C, r)",
					Simp(Fwd(ConeBackedTruncation)),
					Simp(Fwd(ConeBackedDef)),
					By(truncatedTerms, SiteFamilySumCongruence))
				b.Show(
					"the rear reference reads the variables, alphabets and sectors alone",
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
					Statement{
						Binders:    "∀n:num. ∀x:(num → num).",
						Hypotheses: []string{"x ∈ cone_assignments(C)"},
						Conclusion: "site_nonzero(field_ring(K), site_truncate(field_ring(K), n, C.body(x)))",
					},
					By(nonzero, finiteLegs, SiteTruncateFinite))
				oneValue := b.Have(
					"so the values at the kept levels are the one value of the context",
					"{cone_backed_value(K, p, cone_truncate(K, n, C), r) | "+
						"    n | "+
						"    ∀x:(num → num). "+
						"        x ∈ cone_assignments(C) ⇒ "+
						"        site_nonzero(field_ring(K), site_truncate(field_ring(K), n, C.body(x)))} = "+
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
