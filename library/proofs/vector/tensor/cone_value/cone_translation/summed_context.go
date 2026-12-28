// summed_context.go — the summed bodies of a context, every leg at one point of the plane: a
// context whose cone value does not depend on the point.

package cone_translation

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeSumContext — the context with no variable whose body is the sum over the assignments of the
// bodies of a context C, all its legs at one point u of the plane, is a context (cone_value.ConeConstantContext).
// The sum has the labels of one body, all bodies having one format, so its infinite legs are legs.
// Truncating it at a level is summing the truncated bodies, which from some level on are nonzero
// tensors on the legs; at a choice where the body at one assignment is nonzero, the taps make every
// other body vanish (cone_context.ConeBodiesSeparate), so the sum is that body there (tensor_family.SiteFamilySumOneTerm): the
// truncated sum is not zero, and a nonzero coefficient of the sum is one body's coefficient, which
// decays as the bodies' do.
var ConeSumContext = coneSumContextThm{family.Add(registry.ProofEntry{
	Name: "ConeSumContext",
	Key:  "prop_e5c90391520d3d7f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀u:(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"u ∈ vec_plane",
		},
		Conclusion: "cone_context_on(K, ν, cone_sum(K, C, u))",
		Abbrev: Abbrev{
			// The sum over the assignments of the bodies of C, the body of the summed context.
			{Name: "bodies", Text: "site_family_sum(field_ring(K), " +
				"    cone_assignments(C), " +
				"    λy:(num → num). C.body(y))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		u *Arrow[Nat, Real],
		isField field.FieldFact[on.K],
		context cone_context.ConeContextFact[on.K],
		inPlane Fact,
	) {
		ring := field.RingOn.Read(isField)
		R := a.TermAs[RingOps[A]]("field_ring(K)")
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		bodyOf := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λy:(num → num). C.body(y)")
		bodies := a.TermAs[SiteTensor[A, Nat]]("«bodies»")
		finitelyMany := a.Have(
			"the assignments are finitely many, and there is one",
			"finite(cone_assignments(C)) ∧ cone_assignments(C) ≠ ∅",
			By(cone_context.ConeAssignmentsFinite.Read(context)))
		x0, isAssignment := a.ObtainAs[Fun[Nat, Nat]](
			"an assignment x₀",
			"∃x₀:(num → num). x₀ ∈ cone_assignments(C)",
			BySets(finitelyMany))
		labels := a.Have(
			"the sum carries the labels of the body at x₀, all bodies having one format",
			"«bodies».labels = C.body(x₀).labels",
			By(
				cone_context.ConeOneFormat.Read(context),
				isAssignment,
				tensor_family.SiteFamilySumLabels.At(R, assignments, bodyOf, x0)))
		infinite := a.Have(
			"so an infinite leg of the sum is one of the legs",
			"∀j:num. ¬finite(«bodies».labels(j)) ⇒ j < C.legs",
			By(cone_context.ConeInfiniteLegs.Read(context), labels, isAssignment))
		truncatedSum := a.Have(
			"truncating the sum at a level is summing the truncated bodies",
			"∀n:num. "+
				"    site_truncate(field_ring(K), n, «bodies») = "+
				"    site_family_sum(field_ring(K), cone_assignments(C), λy:(num → num). «truncated»(n, y))",
			By(
				cone_context.ConeOneFormat.Read(context),
				finitelyMany,
				Read(tensor_family.SiteTruncateFamilySum, ring)))
		N, eventually := a.ObtainAs[Nat](
			"from some level N on every level is a level of C",
			"∃N:num. ∀n:num. N ≤ n ⇒ cone_level(K, C, n)",
			By(cone_context.ConeEventualLevel.Read(context)))
		levels := a.Have(
			"from N on the truncated sum is a nonzero tensor on the legs",
			"∃N:num. ∀n:num. "+
				"    N ≤ n ⇒ "+
				"    site_tensor_on(field_ring(K), "+
				"        {j:num | j < C.legs}, "+
				"        site_truncate(field_ring(K), n, «bodies»)) ∧ "+
				"    site_nonzero(field_ring(K), site_truncate(field_ring(K), n, «bodies»))",
			Witness(N),
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				above := b.Assume()
				level := b.Have(
					"every truncated body at n is a nonzero tensor on the legs",
					Statement{
						Binders:    "∀x:(num → num).",
						Hypotheses: []string{"x ∈ cone_assignments(C)"},
						Conclusion: "site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(n, x)) ∧ " +
							"site_nonzero(field_ring(K), «truncated»(n, x))",
					},
					By(eventually.At(n), above, cone_context.ConeLevelDef))
				onLegs := b.Have(
					"so their sum is a tensor on the legs",
					"site_tensor_on(field_ring(K), {j:num | j < C.legs}, site_truncate(field_ring(K), n, «bodies»))",
					By(
						truncatedSum.At(n),
						level,
						finitelyMany,
						ring,
						Read(tensor_family.SiteFamilySumOn, ring).At(
							b.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
							assignments,
							b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λy:(num → num). «truncated»(n, y)"))))
				t, nonzeroAt := b.ObtainAs[Op[Nat]](
					"the truncated body at x₀ is not zero at some choice t",
					"∃t:(num → num → num). «truncated»(n, x₀).coeff(t) ≠ K.zero",
					By(
						level.At(x0),
						isAssignment,
						site_tensor.SiteNonzeroDef,
						field.FieldRingDef,
						module_record.RingZeroDef))
				alone := b.Have(
					"every truncated body at n has its coefficient at t in K, and only the one at x₀ is not zero there",
					Statement{
						Binders:    "∀y:(num → num).",
						Hypotheses: []string{"y ∈ cone_assignments(C)"},
						Conclusion: "«truncated»(n, y).coeff(t) ∈ K.carrier ∧ " +
							"(y ≠ x₀ ⇒ «truncated»(n, y).coeff(t) = K.zero)",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[Nat, Nat]]("y")
						inY := c.Assume()
						c.Show(
							"a truncated body is a tensor on the legs, and the taps tell y from x₀",
							By(
								inY,
								isAssignment,
								nonzeroAt,
								ring,
								context,
								At(cone_context.ConeTruncateOnLegs, K, ν, C, n, y),
								site_tensor.OnCoeffIn.Read(ring),
								cone_context.ConeTapsSeparate.At(K, ν, C, n, y, x0, t),
								field.FieldRingDef,
								module_record.RingCarrierDef))
					}))
				sumNonzero := b.Have(
					"so the sum of the truncated bodies reads that coefficient there, and is not zero",
					"site_nonzero(field_ring(K), "+
						"    site_family_sum(field_ring(K), cone_assignments(C), λy:(num → num). «truncated»(n, y)))",
					Simp(Fwd(site_tensor.SiteNonzeroDef)),
					Witness(t),
					By(
						alone,
						isAssignment,
						nonzeroAt,
						finitelyMany,
						Read(tensor_family.SiteFamilySumOneTerm, ring).At(
							assignments,
							b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λy:(num → num). «truncated»(n, y)"),
							x0,
							t),
						field.FieldRingDef,
						module_record.RingCarrierDef,
						module_record.RingZeroDef))
				b.Show(
					"the truncated sum is a nonzero tensor on the legs",
					By(onLegs, truncatedSum.At(n), sumNonzero))
			}))
		e, M, decays := a.Obtain2As[Real, Real](
			"the coefficients of the bodies decay at the rate e from M",
			"∃e M:real. cone_decays(K, ν, C, e, M)",
			By(cone_context.ConeDecay.Read(context)))
		positiveRate := cone_context.ConeDecaysRate.Read(decays)
		bodiesDecay := cone_context.ConeDecaysBound.Read(decays)
		decay := a.Have(
			"a nonzero coefficient of the sum is one body's, so it decays as the bodies' do",
			"∃e M:real. "+
				"    &0 < e ∧ "+
				"    (∀y:(num → num → num). "+
				"        «bodies».coeff(y) ≠ K.zero ⇒ "+
				"        (∀j:num. ¬finite(«bodies».labels(j)) ⇒ y(j) = number_label(y(j, 0))) ∧ "+
				"        ν(«bodies».coeff(y)) ≤ "+
				"        M - e * Σ_{j<C.legs} COND(finite(«bodies».labels(j)), &0, &y(j, 0)))",
			Witness(e),
			Witness(M),
			SplitConjAll(
				Case(
					"the rate e is positive",
					By(positiveRate)),
				Case(
					"at a choice y where the sum is not zero",
					Derive(func(b *Argument) {
						y := b.FixAs[Op[Nat]]("y")
						sumNonzero := b.Assume()
						sum := b.Have(
							"the coefficient of the sum at y is the sum of the coefficients",
							"«bodies».coeff(y) = "+
								"module_sum(field_ring(K).add, "+
								"    field_ring(K).zero, "+
								"    cone_assignments(C), "+
								"    λx:(num → num). C.body(x).coeff(y))",
							By(At(tensor_family.SiteFamilySumDef, R, assignments, bodyOf), site_tensor.SiteCoeffDef))
						x1, owner := b.ObtainAs[Fun[Nat, Nat]](
							"some body is not zero at y, a sum of zeros being zero",
							"∃x₁:(num → num). x₁ ∈ cone_assignments(C) ∧ C.body(x₁).coeff(y) ≠ K.zero",
							By(
								sumNonzero,
								sum,
								finitelyMany,
								finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(ring)).At(
									assignments,
									b.TermAs[Fun[Fun[Nat, Nat], A]]("λx:(num → num). C.body(x).coeff(y)")),
								field.FieldRingDef,
								module_record.RingZeroDef))
						ownerParts := b.Conjuncts(
							owner,
							"x₁ is an assignment",
							"whose body is not zero at y")
						isOwner, ownerNonzero := ownerParts[0], ownerParts[1]
						others := b.Have(
							"every body has its coefficient at y in K, and only the one at x₁ is not zero there",
							Statement{
								Binders:    "∀z:(num → num).",
								Hypotheses: []string{"z ∈ cone_assignments(C)"},
								Conclusion: "C.body(z).coeff(y) ∈ K.carrier ∧ (z ≠ x₁ ⇒ C.body(z).coeff(y) = K.zero)",
							},
							Derive(func(c *Argument) {
								z := c.FixAs[Fun[Nat, Nat]]("z")
								inZ := c.Assume()
								c.Show(
									"the taps tell z from x₁",
									By(
										inZ,
										isOwner,
										ownerNonzero,
										At(cone_context.ConeBodiesSeparate, K, ν, C, z, x1, y),
										At(cone_context.ConeCoeffInField, K, ν, C, z, y),
										isField,
										context))
							}))
						alone := b.Have(
							"so the sum is the body at x₁ there",
							"«bodies».coeff(y) = C.body(x₁).coeff(y)",
							By(
								others,
								isOwner,
								finitelyMany,
								Read(tensor_family.SiteFamilySumOneTerm, ring).At(assignments, bodyOf, x1, y),
								field.FieldRingDef,
								module_record.RingCarrierDef,
								module_record.RingZeroDef))
						format := b.Have(
							"and the sum carries the labels of the body at x₁",
							"«bodies».labels = C.body(x₁).labels",
							By(labels, isOwner, isAssignment, cone_context.ConeOneFormat.Read(context)))
						b.Show(
							"so it decays as the body at x₁ does",
							By(Normalized, bodiesDecay.At(x1, y), alone, format, isOwner, ownerNonzero))
					}))))
		a.Show(
			"a context with no variable whose body is one tensor of these properties",
			By(
				infinite,
				levels,
				decay,
				inPlane,
				At(
					cone_value.ConeConstantContext,
					K,
					ν,
					a.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"),
					a.TermAs[Fun[Nat, Prod[Real, Real]]]("C.sector"),
					a.TermAs[Nat]("C.legs"),
					a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. u"),
					bodies),
				At(ConeSumDef, K, C, u)))
	}),
})}

// ConeSumValueInvariant — the cone value of the context with no variable whose body is the sum of
// the bodies of C does not depend on the point of the plane its legs all stand at. Both are
// contexts (ConeSumContext), so each cone value is the limit of the functional at the truncated sum
// grouped at that point (cone_value.ConeValueNoVariables); from the level on which the truncated sum is a
// nonzero tensor on the legs, moving all its legs from the origin to u keeps the functional
// (tensor_functional.TensorFunctionalMotion), so the two sequences agree from there on and have one limit.
var ConeSumValueInvariant = coneSumValueInvariantThm{family.Add(registry.ProofEntry{
	Name: "ConeSumValueInvariant",
	Key:  "prop_ee4f13286a9373d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀u:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"u ∈ vec_plane",
		},
		Conclusion: "cone_value(K, p, cone_sum(K, C, u)) = cone_value(K, p, cone_sum(K, C, λk:num. &0))",
		Abbrev: Abbrev{
			// The sum over the assignments of the bodies of C, the body of the summed context.
			{Name: "bodies", Text: "site_family_sum(field_ring(K), " +
				"    cone_assignments(C), " +
				"    λy:(num → num). C.body(y))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		u *Arrow[Nat, Real],
		functional Fact,
		context cone_context.ConeContextFact[on.K],
		inPlane Fact,
	) {
		origin := a.TermAs[Fun[Nat, Real]]("λk:num. &0")
		isField := a.Have(
			"K is a field, ν being its logarithmic absolute value",
			"field_on(K)",
			By(ultrametric_log_abs.LogAbsField.Read(
				tensor_functional.TensorFunctionalValuation.Read(functional))))
		atU := a.Have(
			"gathered at u the summed bodies are a context",
			"cone_context_on(K, ν, cone_sum(K, C, u))",
			By(isField, context, inPlane, At(ConeSumContext, K, ν, C, u)))
		atOrigin := a.Have(
			"and so they are gathered at the origin",
			"cone_context_on(K, ν, cone_sum(K, C, λk:num. &0))",
			By(isField, context, euclidean.OriginInPlane, At(ConeSumContext, K, ν, C, origin)))
		noVariable := a.Have(
			"the summed bodies have no variable, wherever their legs stand",
			"∀z:(num → real). cone_sum(K, C, z).arity = 0",
			By(ConeSumDef))
		terms := a.Have(
			"the functional at the term of a truncation of either "+
				"is at the truncated sum grouped at its one point",
			"∀z:(num → real). "+
				"    (λn:num. p(cone_term(K, cone_truncate(K, n, cone_sum(K, C, z)), λi:num. 0))) = "+
				"    (λn:num. p(site_group(field_ring(K), site_truncate(field_ring(K), n, «bodies»), λj:num. z)))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("z")
				b.Show(
					"level by level, the summed bodies truncated and grouped at their one point",
					Funext(),
					By(cone_context.ConeTermDef, cone_context.ConeTruncateDef, ConeSumDef))
			}))
		limitU := a.Have(
			"so the cone value at u is the limit of the functional at the truncated sum grouped at u",
			"(λn:num. p(site_group(field_ring(K), site_truncate(field_ring(K), n, «bodies»), λj:num. u))) ⟶ "+
				"cone_value(K, p, cone_sum(K, C, u))",
			By(
				functional,
				atU,
				noVariable.At(u),
				terms.At(u),
				At(cone_value.ConeValueNoVariables, K, ν, p, a.TermAs[ConeContext[A]]("cone_sum(K, C, u)"))))
		limitOrigin := a.Have(
			"and the cone value at the origin the limit of the functional at it grouped at the origin",
			"(λn:num. "+
				"    p(site_group(field_ring(K), "+
				"            site_truncate(field_ring(K), n, «bodies»), "+
				"            λj:num. λk:num. &0))) ⟶ "+
				"cone_value(K, p, cone_sum(K, C, λk:num. &0))",
			By(
				functional,
				atOrigin,
				noVariable.At(origin),
				terms.At(origin),
				At(
					cone_value.ConeValueNoVariables, K, ν, p, a.TermAs[ConeContext[A]]("cone_sum(K, C, λk:num. &0)"))))
		M, eventually := a.ObtainAs[Nat](
			"from some level M on every level is a level of the sum at the origin",
			"∃M:num. ∀n:num. M ≤ n ⇒ cone_level(K, cone_sum(K, C, λk:num. &0), n)",
			By(cone_context.ConeEventualLevel.Read(atOrigin)))
		_, isAssignment := a.ObtainAs[Fun[Nat, Nat]](
			"it has an assignment x",
			"∃x:(num → num). x ∈ cone_assignments(cone_sum(K, C, λk:num. &0))",
			BySets(cone_context.ConeAssignmentsFinite.Read(atOrigin)))
		levels := a.Have(
			"so from M on the truncated sum is a nonzero tensor on the legs",
			Statement{
				Binders:    "∀n:num.",
				Hypotheses: []string{"M ≤ n"},
				Conclusion: "site_tensor_on(field_ring(K), " +
					"    {j:num | j < C.legs}, " +
					"    site_truncate(field_ring(K), n, «bodies»)) ∧ " +
					"site_nonzero(field_ring(K), site_truncate(field_ring(K), n, «bodies»))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				above := b.Assume()
				b.Show(
					"its body at x, the sum, truncated at a level of the context",
					By(eventually.At(n), above, isAssignment, cone_context.ConeLevelDef, ConeSumDef))
			}))
		shifted := a.Have(
			"the origin moved by u is u",
			"(λi:num. λk:num. &0 + u(k)) = (λj:num. u)",
			Funext(),
			ByArith())
		atLegs := a.Have(
			"the origin is a point of the plane",
			"∀i:num. i ∈ {j:num | j < C.legs} ⇒ (λk:num. &0) ∈ vec_plane ∧ (λk:num. &0) ∈ vec_plane",
			By(euclidean.OriginInPlane))
		agree := a.Have(
			"from M on, moving the legs of the truncated sum from the origin to u keeps the functional",
			Statement{
				Binders:    "∀n:num.",
				Hypotheses: []string{"M ≤ n"},
				Conclusion: "p( " +
					"    site_group(field_ring(K), site_truncate(field_ring(K), n, «bodies»), λj:num. λk:num. &0)) = " +
					"p(site_group(field_ring(K), site_truncate(field_ring(K), n, «bodies»), λj:num. u))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				above := b.Assume()
				zero := b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λk:num. &0")
				b.Show(
					"the functional is invariant under translation of a nonzero "+
						"tensor on the legs, here placed at the origin and moved by u",
					By(
						levels.At(n),
						above,
						inPlane,
						functional,
						shifted,
						atLegs,
						At(
							tensor_functional.TensorFunctionalMotion,
							K,
							ν,
							p,
							b.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
							b.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), n, «bodies»)"),
							zero,
							zero,
							u,
							b.TermAs[Real]("&0"))))
			}))
		sequenceAtU := a.TermAs[Fun[Nat, Real]](
			"λn:num. p(site_group(field_ring(K), site_truncate(field_ring(K), n, «bodies»), λj:num. u))")
		sequenceAtOrigin := a.TermAs[Fun[Nat, Real]](
			"λn:num. " +
				"    p(site_group(field_ring(K), site_truncate(field_ring(K), n, «bodies»), λj:num. λk:num. &0))")
		valueOrigin := a.TermAs[Real]("cone_value(K, p, cone_sum(K, C, λk:num. &0))")
		sameLimit := a.Have(
			"so the sequence at u has the limit of the sequence at the origin",
			"(λn:num. p(site_group(field_ring(K), site_truncate(field_ring(K), n, «bodies»), λj:num. u))) ⟶ "+
				"cone_value(K, p, cone_sum(K, C, λk:num. &0))",
			By(
				agree,
				limitOrigin,
				real_sequences.LimitEventuallyEqual.At(sequenceAtOrigin, sequenceAtU, valueOrigin, M)))
		a.Show(
			"and a sequence has one limit",
			By(
				limitU,
				sameLimit,
				real_sequences.LimitUnique.At(
					sequenceAtU, a.TermAs[Real]("cone_value(K, p, cone_sum(K, C, u))"), valueOrigin)))
	}),
})}
