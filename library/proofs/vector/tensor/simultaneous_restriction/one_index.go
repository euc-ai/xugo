package simultaneous_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionOneIndex — a simultaneous restriction of two one-member families is a
// chain of integral site maps from the one tensor to the other, U being a tensor on S over K. Read
// at the one index, a step of the families is no change or such a map, and such a map applied at
// the one index is a step of the families, so either chain is carried to the other
// (ReflexiveTransitiveClosureMap).
var SimultaneousRestrictionOneIndex = simultaneousRestrictionOneIndexThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionOneIndex",
	Key:  "prop_cb3eea8eb216a488",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀T U:site_tensor(A, B).",
		Conclusion: "simultaneous_restriction(K, ν, S, {0}, λe:num. T, λe:num. U) ⇔ " +
			"site_tensor_on(field_ring(K), S, U) ∧ reflexive_transitive_closure(«integralStep», T, U)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
	) {
		families := a.TermAs[Fun2[Fun[Nat, SiteTensor[A, B]], Fun[Nat, SiteTensor[A, B]], Bool]](
			"«singletonStep»")
		maps := a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«integralStep»")
		atT := a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. T")
		atU := a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. U")
		a.Do(Unfold(SimultaneousRestrictionDef))
		a.Iff()
		a.Forward(
			"read at the index 0, the chain of the families is a chain of integral site maps",
			func(b *Argument, restricted Fact) {
				parts := b.Conjuncts(
					restricted,
					"U is a tensor on S over K",
					"steps of the families carry the family at U to the family at T")
				onU := b.Have(
					"U is a tensor on S over K, the family at U being one at the index 0",
					"site_tensor_on(field_ring(K), S, U)",
					BySets(parts[0]))
				steps := b.Have(
					"read at the index 0, a step of the families is no change or one integral site map",
					Statement{
						Binders:    "∀X Y:(num → site_tensor(A, B)).",
						Hypotheses: []string{"«singletonStep»(X, Y)"},
						Conclusion: "reflexive_transitive_closure(«integralStep», X(0), Y(0))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, SiteTensor[A, B]]]("X")
						c.FixAs[Fun[Nat, SiteTensor[A, B]]]("Y")
						c.Show(
							"the step is no change or a site map",
							c.Assume().SplitDisj(
								LeftHolds(
									"no change at the index 0",
									Given(func(d *Argument, same Fact) {
										atZero := d.Have(
											"X(0) is Y(0)",
											"X(0) = Y(0)",
											BySets(same))
										d.Show(
											"which reaches itself in no steps",
											By(atZero, closure.ReflexiveTransitiveClosureDef))
									})),
								RightHolds(
									"a site map with integral entries: read at the index 0 it is one step",
									Given(func(d *Argument, mapped Fact) {
										s, L, M, step := d.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
											mapped, "s", "L", "M")
										single := d.Have(
											"read at the index 0 it is an integral site map",
											"∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
												"    s ∈ S ∧ "+
												"    finite(L) ∧ "+
												"    (∀u v:(num → num). M(u, v) ∈ «integral») ∧ "+
												"    X(0) = site_map(field_ring(K), s, L, M, Y(0))",
											Derive(func(e *Argument) {
												e.Take(s)
												e.Take(L)
												e.Take(M)
												e.Show(
													"the site, the labels and the entries are those of the step",
													BySets(step))
											}))
										d.Show(
											"one step of the chain",
											By(
												single,
												closure.ReflexiveTransitiveClosureStep.At(
													maps,
													d.TermAs[SiteTensor[A, B]]("X(0)"),
													d.TermAs[SiteTensor[A, B]]("Y(0)"))))
									}))))
					}))
				b.Show(
					"U is a tensor on S over K, and evaluating the chain at index 0 gives a restriction of U to T",
					By(
						onU,
						parts[1],
						steps,
						closure.ReflexiveTransitiveClosureMap.At(
							families,
							maps,
							b.TermAs[Fun[Fun[Nat, SiteTensor[A, B]], SiteTensor[A, B]]]("λX:(num → site_tensor(A, B)). X(0)"),
							atT,
							atU)))
			})
		a.Backward(
			"applied at the one index, the chain of integral site maps is a chain of the families",
			func(b *Argument, chain Fact) {
				parts := b.Conjuncts(
					chain,
					"U is a tensor on S over K",
					"integral site maps carry U to T")
				lifted := b.Have(
					"an integral site map, applied at the one index, is a step of the families",
					Statement{
						Binders:    "∀X Y:site_tensor(A, B).",
						Hypotheses: []string{"«integralStep»(X, Y)"},
						Conclusion: "reflexive_transitive_closure(«singletonStep», λe:num. X, λe:num. Y)",
					},
					Derive(func(c *Argument) {
						c.FixAs[SiteTensor[A, B]]("X")
						c.FixAs[SiteTensor[A, B]]("Y")
						s, L, M, mapped := c.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
							c.Assume(), "s", "L", "M")
						single := c.Have(
							"the same map at the one index is a step of the families",
							"∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
								"    s ∈ S ∧ "+
								"    finite(L) ∧ "+
								"    (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ "+
								"    (∀e:num. e ∈ {0} ⇒ X = site_map(field_ring(K), s, L, M, Y))",
							Derive(func(d *Argument) {
								d.Take(s)
								d.Take(L)
								d.Take(M)
								d.Show(
									"the site, the labels and the entries are those of the map",
									BySets(mapped))
							}))
						c.Show(
							"one step of the families",
							By(
								single,
								closure.ReflexiveTransitiveClosureStep.At(
									families,
									c.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. X"),
									c.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. Y"))))
					}))
				b.Show(
					"the constant family at U is on S, and the lifted maps carry it to the constant family at T",
					By(
						parts[0],
						parts[1],
						lifted,
						closure.ReflexiveTransitiveClosureMap.At(
							maps,
							families,
							b.TermAs[Fun[SiteTensor[A, B], Fun[Nat, SiteTensor[A, B]]]]("λX:site_tensor(A, B). λe:num. X"),
							T,
							U)))
			})
	}),
})}

// SimultaneousRestrictionOverField — an integral restriction of one tensor to another is a
// restriction over the field: it is a chain of integral site maps (SimultaneousRestrictionOneIndex),
// and integral entries are entries of K.
var SimultaneousRestrictionOverField = simultaneousRestrictionOverFieldThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionOverField",
	Key:  "prop_cc5cabd0b543fe95",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{"simultaneous_restriction(K, ν, S, {0}, λe:num. T, λe:num. U)"},
		Conclusion: "site_restriction(field_ring(K), S, T, U)",
		Abbrev: Abbrev{
			{Name: "fieldStep", Text: "λX Y:site_tensor(A, B). " +
				"∃s:B. " +
				"∃L:set(num → num). " +
				"∃M:((num → num) → (num → num) → A). " +
				"    s ∈ S ∧ " +
				"    finite(L) ∧ " +
				"    (∀v u:(num → num). M(v, u) ∈ K.carrier) ∧ " +
				"    X = site_map(field_ring(K), s, L, M, Y)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		restricted Fact,
	) {
		weaker := a.Have(
			"an integral site map is a site map over K, an integral entry lying in K",
			"∀X Y:site_tensor(A, B). «integralStep»(X, Y) ⇒ «fieldStep»(X, Y)",
			Derive(func(b *Argument) {
				b.FixAs[SiteTensor[A, B]]("X")
				b.FixAs[SiteTensor[A, B]]("Y")
				s, L, M, mapped := b.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
					b.Assume(), "s", "L", "M")
				b.Take(s)
				b.Take(L)
				b.Take(M)
				b.Show(
					"the site, the labels and the map are the same, and the entries lie in K",
					BySets(mapped))
			}))
		a.Show(
			"U is a tensor on S over K, and the chain of integral site maps from U to T is one over K",
			Unfold(site_tensor.SiteRestrictionDef),
			By(
				restricted,
				weaker,
				SimultaneousRestrictionOneIndex.At(K, ν, S, T, U),
				closure.ReflexiveTransitiveClosureMonotone.At(
					a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«integralStep»"),
					a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«fieldStep»"),
					T,
					U)))
	}),
})}
