// site_read_free.go — a value read off legs at one site, whatever their labels, is tapped at that
// site at no cost to the value at any radius.
//
// A value read at each point of a finite set is tapped at all of them at no cost to the value at
// any radius.

package cone_tap_bound

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeSiteReadTapRearFree — a value read off legs of a context that all stand at one site a is tapped
// at a at no cost to the value at any radius, whether or not the legs have finitely many labels. At
// a level k of E the truncation is a context (cone_context.ConeTruncateContext) whose legs all have
// finitely many labels and still read the value (cone_context.ConeTruncateFields), so the tap is free
// in it (ConeSiteReadTapRearValue); it and its tap have the value
// of their tensors with rear taps (cone_value.ConeFiniteLegsValue), and the tensor of the tapped truncation is
// that of the truncation of the tapped context (cone_tap.ConeTruncateTapBacked). So the truncations of the
// tapped context and of E have equal values from some level on, hence the two contexts have equal
// values at every positive radius (cone_value.ConeValueLevelEqual).
var ConeSiteReadTapRearFree = coneSiteReadTapRearFreeThm{family.Add(registry.ProofEntry{
	Name: "ConeSiteReadTapRearFree",
	Key:  "prop_f9b128b5deb62585",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀E:cone_context(A). " +
			"∀n:num. " +
			"∀ρ:(num → num). " +
			"∀v:(num → (num → num) → num → num). " +
			"∀g:((num → num) → num). " +
			"∀a:(num → real). " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, E)",
			"a ∈ vec_plane",
			"injective_on({i:num | i < n}, ρ)",
			"∀i:num. i < n ⇒ ρ(i) < E.legs ∧ E.site(ρ(i)) = a",
			"∀i:num. ∀x:(num → num). ∀y:(num → num → num). " +
				"    i < n ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(ρ(i)) = v(i, x)",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E) ∧ (∀i:num. i < n ⇒ v(i, x) = v(i, y)) ⇒ " +
				"    g(x) = g(y)",
			"&0 < r",
		},
		Conclusion: "cone_rear_value(K, p, «tapped», r) = cone_rear_value(K, p, E, r)",
		Abbrev: Abbrev{
			{Name: "tapped", Text: "cone_tap(K, E, g, a)"},
			// The tap of g at a on the truncation of E at the level k of the lemma or the step that reads it.
			{Name: "cutTap", Text: "cone_tap(K, cone_truncate(K, k, E), g, a)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The tap of g at a is free in the truncation of E at a level, at every radius: its legs ρ(i)
		// stand at a, have finitely many labels and still read v(i, ·).
		freeAtLevel := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀E:cone_context(A). " +
				"∀n:num. " +
				"∀ρ:(num → num). " +
				"∀v:(num → (num → num) → num → num). " +
				"∀g:((num → num) → num). " +
				"∀a:(num → real). " +
				"∀k:num. " +
				"∀t:real.",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"cone_context_on(K, ν, E)",
				"a ∈ vec_plane",
				"injective_on({i:num | i < n}, ρ)",
				"∀i:num. i < n ⇒ ρ(i) < E.legs ∧ E.site(ρ(i)) = a",
				"∀i:num. ∀x:(num → num). ∀y:(num → num → num). " +
					"    i < n ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(ρ(i)) = v(i, x)",
				"∀x y:(num → num). " +
					"    x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E) ∧ (∀i:num. i < n ⇒ v(i, x) = v(i, y)) ⇒ " +
					"    g(x) = g(y)",
				"cone_level(K, E, k)",
			},
			Conclusion: "cone_rear_value(K, p, «cutTap», t) = cone_rear_value(K, p, cone_truncate(K, k, E), t)",
		}, func(
			m *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			E *Expr[ConeContext[A]],
			n *Expr[Nat],
			ρ *Arrow[Nat, Nat],
			v *Expr[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]],
			g *Arrow[Fun[Nat, Nat], Nat],
			a *Arrow[Nat, Real],
			k *Expr[Nat],
			t *Expr[Real],
			functional, context, inPlane, injective, atSite, reads, determined, level Fact,
		) {
			truncation := m.TermAs[ConeContext[A]]("cone_truncate(K, k, E)")
			ring := m.TermAs[RingOps[A]]("field_ring(K)")
			truncatedContext := m.Have(
				"the truncation of E at the level k is a context",
				"cone_context_on(K, ν, cone_truncate(K, k, E))",
				By(context, level, cone_context.ConeTruncateContext.At(K, ν, k, E)))
			fields := truncateFields(m, At(cone_context.ConeTruncateFields, K, k, E))
			sameAssignments, bodies, sameLegs, sameSites, truncatedFinite :=
				fields.assignments, fields.bodies, fields.legs, fields.sites, fields.finiteLegs
			truncatedReads := m.Have(
				"a nonzero coefficient of a truncated body is one of the body, so the legs ρ(i) still read v(i, x)",
				Statement{
					Binders: "∀i:num. ∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"i < n",
						"x ∈ cone_assignments(cone_truncate(K, k, E))",
						"cone_truncate(K, k, E).body(x).coeff(y) ≠ K.zero",
					},
					Conclusion: "y(ρ(i)) = v(i, x)",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					x := c.FixAs[Fun[Nat, Nat]]("x")
					y := c.FixAs[Op[Nat]]("y")
					nonzero := c.Assume()
					c.Show(
						"the coefficient of E's body at y is not zero either",
						By(
							reads.At(i, x, y),
							sameAssignments,
							bodies.At(x),
							nonzero,
							tensor_family.SiteTruncateCoeff.At(ring, k, c.TermAs[SiteTensor[A, Nat]]("E.body(x)"), y)))
				}))
			truncatedAtSite := m.Have(
				"the legs ρ(i) are legs of the truncation, at a",
				"∀i:num. i < n ⇒ ρ(i) < cone_truncate(K, k, E).legs ∧ cone_truncate(K, k, E).site(ρ(i)) = a",
				By(atSite, sameLegs, sameSites))
			truncatedFinitely := m.Have(
				"each with finitely many labels",
				Statement{
					Binders: "∀i:num. ∀x:(num → num).",
					Hypotheses: []string{
						"i < n",
						"x ∈ cone_assignments(cone_truncate(K, k, E))",
					},
					Conclusion: "finite(cone_truncate(K, k, E).body(x).labels(ρ(i)))",
				},
				By(truncatedFinite, cone_context.ConeFiniteLegsDef))
			truncatedDetermined := m.Have(
				"and what they read determines g on the assignments of the truncation",
				Statement{
					Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(cone_truncate(K, k, E))",
						"y ∈ cone_assignments(cone_truncate(K, k, E))",
						"∀i:num. i < n ⇒ v(i, x) = v(i, y)",
					},
					Conclusion: "g(x) = g(y)",
				},
				By(determined, sameAssignments))
			m.Show(
				"so the tap of g at a is free in the truncation at the radius t",
				By(
					functional,
					truncatedContext,
					inPlane,
					injective,
					truncatedAtSite,
					truncatedReads,
					truncatedFinitely,
					truncatedDetermined,
					At(ConeSiteReadTapRearValue, K, ν, p, truncation, n, ρ, v, g, a, t)))
		})
		// The truncation of E at a level and its tap have, at every radius, the value of their
		// tensors with rear taps: their legs have finitely many labels and their bodies are not zero.
		valuesAtLevel := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀E:cone_context(A). " +
				"∀g:((num → num) → num). " +
				"∀a:(num → real). " +
				"∀k:num. " +
				"∀t:real.",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, E)",
				"a ∈ vec_plane",
				"cone_level(K, E, k)",
			},
			Conclusion: "cone_rear_value(K, p, cone_truncate(K, k, E), t) = " +
				"cone_backed_value(K, p, cone_truncate(K, k, E), t) ∧ " +
				"cone_rear_value(K, p, «cutTap», t) = cone_backed_value(K, p, «cutTap», t)",
		}, func(
			m *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			E *Expr[ConeContext[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			a *Arrow[Nat, Real],
			k *Expr[Nat],
			t *Expr[Real],
			isField, context, inPlane, level Fact,
		) {
			truncation := m.TermAs[ConeContext[A]]("cone_truncate(K, k, E)")
			tappedTruncation := m.TermAs[ConeContext[A]]("«cutTap»")
			ring := m.TermAs[RingOps[A]]("field_ring(K)")
			truncatedContext := m.Have(
				"the truncation of E at the level k is a context",
				"cone_context_on(K, ν, cone_truncate(K, k, E))",
				By(context, level, cone_context.ConeTruncateContext.At(K, ν, k, E)))
			fields := truncateFields(m, At(cone_context.ConeTruncateFields, K, k, E))
			sameAssignments, bodies, truncatedFinite := fields.assignments, fields.bodies, fields.finiteLegs
			tapContext := m.Have(
				"the tapped truncation is a context",
				"cone_context_on(K, ν, cone_tap(K, cone_truncate(K, k, E), g, a))",
				By(isField, truncatedContext, inPlane, At(cone_tap.ConeTapStructure, K, ν, truncation, g, a)))
			tapFinite := m.Have(
				"whose legs have finitely many labels as well",
				"cone_finite_legs(cone_tap(K, cone_truncate(K, k, E), g, a))",
				By(truncatedContext, truncatedFinite, At(cone_tap.ConeTapFiniteLegs, K, ν, truncation, g, a)))
			truncatedNonzero := m.Have(
				"the bodies of the truncation are not zero, k being a level of E",
				Statement{
					Binders: "∀x:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(cone_truncate(K, k, E))",
					},
					Conclusion: "site_nonzero(field_ring(K), cone_truncate(K, k, E).body(x))",
				},
				By(m.Unfolded(level, cone_context.ConeLevelDef), sameAssignments, bodies))
			M, tapEventual := m.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(tapContext), "M")
			tapLevel := m.Have(
				"the tapped truncation has a level M",
				"cone_level(K, cone_tap(K, cone_truncate(K, k, E), g, a), M)",
				By(tapEventual, nat_order.LessEqRefl))
			tapNonzero := m.Have(
				"each of its bodies has finitely many labels on every "+
					"leg, so it is its own truncation at M, which is not zero",
				Statement{
					Binders: "∀x:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(cone_tap(K, cone_truncate(K, k, E), g, a))",
					},
					Conclusion: "site_nonzero(field_ring(K), cone_tap(K, cone_truncate(K, k, E), g, a).body(x))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Nat]]("x")
					assignment := c.Assume()
					c.Show(
						"the truncation at M of the body at x is the body",
						By(
							tapLevel,
							tapFinite,
							assignment,
							cone_context.ConeLevelDef.At(K, tappedTruncation, M),
							cone_context.ConeFiniteLegsDef.At(tappedTruncation),
							tensor_family.SiteTruncateFinite.At(
								ring,
								M,
								c.TermAs[SiteTensor[A, Nat]]("cone_tap(K, cone_truncate(K, k, E), g, a).body(x)"))))
				}))
			truncatedValue := m.Have(
				"so the truncation has at t the value of its tensor with rear taps",
				"cone_rear_value(K, p, cone_truncate(K, k, E), t) = "+
					"cone_backed_value(K, p, cone_truncate(K, k, E), t)",
				By(truncatedNonzero, truncatedFinite, cone_value.ConeFiniteLegsValue.At(K, p, truncation)))
			tapValue := m.Have(
				"and so has the tapped truncation",
				"cone_rear_value(K, p, cone_tap(K, cone_truncate(K, k, E), g, a), t) = "+
					"cone_backed_value(K, p, cone_tap(K, cone_truncate(K, k, E), g, a), t)",
				By(tapNonzero, tapFinite, cone_value.ConeFiniteLegsValue.At(K, p, tappedTruncation)))
			m.Show(
				"the two values",
				By(truncatedValue, tapValue))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			E *Expr[ConeContext[A]],
			n *Expr[Nat],
			ρ *Arrow[Nat, Nat],
			v *Expr[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]],
			g *Arrow[Fun[Nat, Nat], Nat],
			a *Arrow[Nat, Real],
			r *Expr[Real],
			functional tensor_functional.TensorFunctionalFact[on.K],
			context cone_context.ConeContextFact[on.K],
			inPlane, injective, atSite, reads, determined, positive Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(
				tensor_functional.TensorFunctionalValuation.Read(functional))
			tapped := arg.TermAs[ConeContext[A]]("«tapped»")
			tappedContext := arg.Have(
				"the tapped context is a context",
				"cone_context_on(K, ν, «tapped»)",
				By(isField, context, inPlane, At(cone_tap.ConeTapStructure, K, ν, E, g, a)))
			N, eventual := arg.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(context), "N")
			levelValues := arg.Have(
				"from the level N on the truncations of the tapped "+
					"context and of E have one value at every positive radius",
				Statement{
					Binders: "∀k:num. ∀t:real.",
					Hypotheses: []string{
						"N ≤ k",
						"&0 < t",
					},
					Conclusion: "cone_backed_value(K, p, cone_truncate(K, k, «tapped»), t) = " +
						"cone_backed_value(K, p, cone_truncate(K, k, E), t)",
				},
				Derive(func(m *Argument) {
					k := m.FixAs[Nat]("k")
					t := m.FixAs[Real]("t")
					atLevel := m.Conjuncts(
						m.Assume(),
						"k is at least N",
						"t is positive")
					truncation := m.TermAs[ConeContext[A]]("cone_truncate(K, k, E)")
					tappedTruncation := m.TermAs[ConeContext[A]]("«cutTap»")
					level := m.Have(
						"k is a level of E",
						"cone_level(K, E, k)",
						By(eventual, atLevel[0]))
					free := m.Have(
						"the tap of g at a is free in the truncation at the radius t",
						"cone_rear_value(K, p, «cutTap», t) = cone_rear_value(K, p, cone_truncate(K, k, E), t)",
						By(
							functional,
							context,
							inPlane,
							injective,
							atSite,
							reads,
							determined,
							level,
							At(freeAtLevel, K, ν, p, E, n, ρ, v, g, a, k, t)))
					values := m.Have(
						"the truncation and the tapped truncation have at t the values of their tensors with rear taps",
						"cone_rear_value(K, p, cone_truncate(K, k, E), t) = "+
							"cone_backed_value(K, p, cone_truncate(K, k, E), t) ∧ "+
							"cone_rear_value(K, p, «cutTap», t) = cone_backed_value(K, p, «cutTap», t)",
						By(isField, context, inPlane, level, At(valuesAtLevel, K, ν, p, E, g, a, k, t)))
					backed := m.Have(
						"truncating the tapped context gives the tensor with rear taps of the tapped truncation",
						"cone_backed(K, cone_truncate(K, k, «tapped»), t) = "+
							"cone_backed(K, cone_tap(K, cone_truncate(K, k, E), g, a), t)",
						By(isField, context, At(cone_tap.ConeTruncateTapBacked, K, ν, E, g, a, k, t)))
					truncatedReference := m.Have(
						"a truncation keeps the variables, their alphabets and sectors, so the rear reference of E",
						"cone_rear_reference(cone_truncate(K, k, E), t) = cone_rear_reference(E, t)",
						Simp(Fwd(cone_value.ConeRearReferenceDef), Fwd(cone_context.ConeTruncateDef)),
						Basic())
					references := m.Have(
						"and so does a tap, of E or of its truncation",
						"cone_rear_reference(«tapped», t) = cone_rear_reference(E, t) ∧ "+
							"cone_rear_reference(cone_tap(K, cone_truncate(K, k, E), g, a), t) = cone_rear_reference(E, t)",
						By(
							truncatedReference,
							cone_tap.TapFieldClauses(m, At(cone_tap.ConeTapFields, K, E, g, a)).RearReference,
							cone_tap.TapFieldClauses(m, At(cone_tap.ConeTapFields, K, truncation, g, a)).RearReference))
					m.Show(
						"the value of a truncation is p at its tensor with rear taps less the rear reference",
						ByArith(
							free,
							values,
							backed,
							references,
							cone_value.ConeBackedValueTruncation.At(K, p, tapped, k, t),
							cone_value.ConeBackedValueDef.At(K, p, tappedTruncation, t)))
				}))
			arg.Show(
				"contexts whose truncations have equal values from some level on have equal values at the radius",
				By(
					functional,
					context,
					tappedContext,
					levelValues,
					positive,
					At(cone_value.ConeValueLevelEqual, K, ν, p, E, tapped, N)))
		})
	}),
})}

// ConeSiteReadTapsContext — in a context D let m distinct legs at each point of a set W carry the
// labels of m values h(i, ·) that determine a value g. Tapping g at the points of a finite subset Z
// of W in the plane, one point at a time, gives a context E with the variables, alphabets, sectors
// and assignments of D, whose legs stand at sites of legs of D or at points of Z and still read the
// h(i, ·) at each point of W (cone_tap.ConeTapKeepsLegLabel), with an explicit tap of g at every point of Z
// (cone_tap.ConeTapContext, cone_tap.ConeTapKeepsExplicitTap). Each tap is free at every positive radius, g being
// read at its point (ConeSiteReadTapRearFree), so E is worth at most D there; and a further tap is
// worth in D at most what it is worth in E, a tap not lowering the cone value and two taps commuting
// (cone_tap.ConeTapMonotone, cone_tap.ConeTapsCommute).
var ConeSiteReadTapsContext = coneSiteReadTapsContextThm{family.Add(registry.ProofEntry{
	Name: "ConeSiteReadTapsContext",
	Key:  "prop_34cadbd3cbd872e8",
	Reading: "W may be infinite and need not lie in the plane: only the finite set Z of " +
		"the points tapped does. With m = 0 no leg is read and g is constant on the assignments.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀D:cone_context(A). " +
			"∀m:num. " +
			"∀h:(num → (num → num) → num). " +
			"∀g:((num → num) → num). " +
			"∀W Z:set(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, D)",
			"«reads»(D)",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ∧ (∀i:num. i < m ⇒ h(i, x) = h(i, y)) ⇒ " +
				"    g(x) = g(y)",
			"finite(Z)",
			"Z ⊆ W",
			"Z ⊆ vec_plane",
		},
		Conclusion: "∃E:cone_context(A). «tappedAt»(Z, E)",
		Abbrev: Abbrev{
			{Name: "reads", Text: "λC:cone_context(A). ∀a:(num → real). " +
				"    a ∈ W ⇒ " +
				"    ∃ρ:(num → num). " +
				"        injective_on({i:num | i < m}, ρ) ∧ " +
				"        (∀i:num. " +
				"            i < m ⇒ " +
				"            ρ(i) < C.legs ∧ " +
				"            C.site(ρ(i)) = a ∧ " +
				"            (∀u:(num → num). ∀y:(num → num → num). " +
				"                u ∈ cone_assignments(C) ∧ C.body(u).coeff(y) ≠ K.zero ⇒ " +
				"                y(ρ(i)) = number_label(h(i, u))))"},
			{Name: "tappedAt", Text: "λY:set(num → real). λE:cone_context(A). " +
				"    cone_context_on(K, ν, E) ∧ " +
				"    E.arity = D.arity ∧ " +
				"    E.alphabet = D.alphabet ∧ " +
				"    E.sector = D.sector ∧ " +
				"    cone_assignments(E) = cone_assignments(D) ∧ " +
				"    (∀j:num. j < E.legs ⇒ (∃k:num. k < D.legs ∧ E.site(j) = D.site(k)) ∨ E.site(j) ∈ Y) ∧ " +
				"    «reads»(E) ∧ " +
				"    (∀c:(num → real). c ∈ Y ⇒ cone_explicit_tap(K, E, g, c)) ∧ " +
				"    (∀r:real. &0 < r ⇒ cone_rear_value(K, p, E, r) ≤ cone_rear_value(K, p, D, r)) ∧ " +
				"    (∀f:((num → num) → num). ∀b:(num → real). " +
				"        b ∈ vec_plane ⇒ " +
				"        cone_value(K, p, cone_tap(K, D, f, b)) ≤ cone_value(K, p, cone_tap(K, E, f, b)))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		D *Expr[ConeContext[A]],
		m *Expr[Nat],
		h *Arrow2[Nat, Fun[Nat, Nat], Nat],
		g *Arrow[Fun[Nat, Nat], Nat],
		W, Z *Expr[Set[Fun[Nat, Real]]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context, reads, determined, finite, subset, plane Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		arg.Show(
			"by induction on the finite set Z, one tap at a time",
			ByInduction(finite_set.FiniteInduct, finite, Generalizing(subset, plane),
				Case(
					"with no point to tap at, D itself",
					Derive(func(b *Argument) {
						b.Assume()
						b.Take(D)
						ownSites := b.Have(
							"each leg of D stands at its own site",
							"∀j:num. j < D.legs ⇒ (∃k:num. k < D.legs ∧ D.site(j) = D.site(k)) ∨ D.site(j) ∈ ∅⟨A:num → real⟩",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("j")
								isLeg := c.Assume()
								c.Show(
									"j is the leg of D it stands at",
									By(isLeg))
							}))
						noTaps := b.Have(
							"no tap is asked for",
							"∀c:(num → real). c ∈ ∅⟨A:num → real⟩ ⇒ cone_explicit_tap(K, D, g, c)",
							By(set_basic.NotInEmpty))
						ownValues := b.Have(
							"and the values of D and of its taps compare with themselves",
							"(∀r:real. &0 < r ⇒ cone_rear_value(K, p, D, r) ≤ cone_rear_value(K, p, D, r)) ∧ "+
								"(∀f:((num → num) → num). ∀b:(num → real). "+
								"    b ∈ vec_plane ⇒ "+
								"    cone_value(K, p, cone_tap(K, D, f, b)) ≤ cone_value(K, p, cone_tap(K, D, f, b)))",
							By(real_order_ring.LessEqRefl))
						b.Show(
							"D is a context whose legs at the points of W read the values",
							By(context, reads, ownSites, noTaps, ownValues))
					})),
				Case(
					"one more point x: one more tap of g, free at x, which keeps what the taps before it made",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Real]]("x")
						s := b.FixAs[Set[Fun[Nat, Real]]]("s")
						carried := b.Assume()
						given := b.Assume()
						points := b.Conjuncts(
							b.Have(
								"x and the points of s are points of W in the plane",
								"x ∈ W ∧ x ∈ vec_plane ∧ s ⊆ W ∧ s ⊆ vec_plane",
								By(given, set_order.InsertSubset)),
							"x is a point of W",
							"in the plane",
							"s lies in W",
							"and in the plane")
						xInW, xInPlane, restInW, restInPlane := points[0], points[1], points[2], points[3]
						E, made := b.ObtainAs[ConeContext[A]](
							"by the induction hypothesis, taps of g at the points of s make a context E",
							"∃E:cone_context(A). «tappedAt»(s, E)",
							By(carried, restInW, restInPlane))
						kept := tapsContextClauses(b, made)
						tapped := b.TermAs[ConeContext[A]]("cone_tap(K, E, g, x)")
						tappedContext := b.Have(
							"E with a tap of g at x is a context",
							"cone_context_on(K, ν, cone_tap(K, E, g, x))",
							By(isField, kept.context, xInPlane, At(cone_tap.ConeTapStructure, K, ν, E, g, x)))
						fields := cone_tap.TapFieldClauses(b, At(cone_tap.ConeTapFields, K, E, g, x))
						newVariables := b.Have(
							"so it has the variables and the assignments of D",
							"cone_tap(K, E, g, x).arity = D.arity ∧ "+
								"cone_tap(K, E, g, x).alphabet = D.alphabet ∧ "+
								"cone_tap(K, E, g, x).sector = D.sector ∧ "+
								"cone_assignments(cone_tap(K, E, g, x)) = cone_assignments(D)",
							By(
								Normalized,
								fields.Arity,
								fields.Alphabets,
								fields.Sectors,
								fields.Assignments,
								kept.arity,
								kept.alphabets,
								kept.sectors,
								kept.assignments))
						newSites := b.Have(
							"its legs are those of E at their sites and one more at x",
							Statement{
								Binders: "∀j:num.",
								Hypotheses: []string{
									"j < cone_tap(K, E, g, x).legs",
								},
								Conclusion: "(∃k:num. k < D.legs ∧ cone_tap(K, E, g, x).site(j) = D.site(k)) ∨ " +
									"cone_tap(K, E, g, x).site(j) ∈ insert(x, s)",
							},
							Simp(Fwd(fields.Legs), Fwd(fields.Sites)),
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								c.Assume()
								c.Cases(c.Term("j < E.legs"))
								c.When(
									"a leg of E stands where it stood, at the site of a leg of D or at a point of s",
									func(d *Argument, old Fact) {
										d.Show(
											"and a point of s is one of insert(x, s)",
											By(old, kept.sites.At(j), set_basic.InInsert.At(s, x, d.TermAs[Fun[Nat, Real]]("E.site(j)"))))
									})
								c.Otherwise(
									"the new leg stands at x",
									func(d *Argument, added Fact) {
										d.Show(
											"which is a point of insert(x, s)",
											By(added, set_basic.InInsert.At(s, x, x)))
									})
							}))
						newReads := b.Have(
							"the legs of E at a point of W still read the values there: a tap keeps the label a leg carries",
							"«reads»(cone_tap(K, E, g, x))",
							Derive(func(c *Argument) {
								point := c.FixAs[Fun[Nat, Real]]("a")
								inW := c.Assume()
								ρ, legs := c.UnpackAs[Fun[Nat, Nat]](GroupPremises(inW, kept.reads.At(point)), "ρ")
								reading := c.Conjuncts(
									legs,
									"the legs of E that read at a are distinct",
									"each stands at a and carries the label of its value")
								distinct, readAt := reading[0], reading[1]
								c.Take(ρ)
								each := c.Have(
									"each of them is a leg of the tapped context, at a, with the label of its value",
									Statement{
										Binders: "∀i:num.",
										Hypotheses: []string{
											"i < m",
										},
										Conclusion: "ρ(i) < cone_tap(K, E, g, x).legs ∧ " +
											"cone_tap(K, E, g, x).site(ρ(i)) = a ∧ " +
											"(∀u:(num → num). ∀y:(num → num → num). " +
											"    u ∈ cone_assignments(cone_tap(K, E, g, x)) ∧ " +
											"    cone_tap(K, E, g, x).body(u).coeff(y) ≠ K.zero ⇒ " +
											"    y(ρ(i)) = number_label(h(i, u)))",
									},
									Derive(func(d *Argument) {
										i := d.FixAs[Nat]("i")
										below := d.Assume()
										d.Show(
											"the tap at x keeps the leg ρ(i) of E, its site and its label",
											By(
												readAt.At(i),
												below,
												isField,
												kept.context,
												xInPlane,
												At(
													cone_tap.ConeTapKeepsLegLabel,
													K,
													ν,
													E,
													g,
													x,
													d.TermAs[Nat]("ρ(i)"),
													d.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λu:(num → num). number_label(h(i, u))"))))
									}))
								c.Show(
									"the same distinct legs read at a",
									By(distinct, each))
							}))
						newTaps := b.Have(
							"g is tapped at x, and the tap keeps the taps at the points of s",
							"∀c:(num → real). c ∈ insert(x, s) ⇒ cone_explicit_tap(K, cone_tap(K, E, g, x), g, c)",
							Derive(func(c *Argument) {
								site := c.FixAs[Fun[Nat, Real]]("c")
								member := c.Assume()
								c.Show(
									"c is x, where the new tap is, or a point of s, whose tap the new one keeps",
									By(
										member,
										kept.taps.At(site),
										isField,
										kept.context,
										xInPlane,
										set_basic.InInsert,
										cone_tap.ConeTapContext.At(K, ν, E, g, x),
										At(cone_tap.ConeTapKeepsExplicitTap, K, ν, E, g, g, site, x)))
							}))
						ρ, legs := b.UnpackAs[Fun[Nat, Nat]](GroupPremises(xInW, kept.reads.At(x)), "ρ")
						atX := b.Conjuncts(
							legs,
							"the legs of E that read at x are distinct",
							"each stands at x and carries the label of its value")
						distinctAtX, readAtX := atX[0], atX[1]
						standing := b.Have(
							"they stand at x",
							"∀i:num. i < m ⇒ ρ(i) < E.legs ∧ E.site(ρ(i)) = x",
							By(readAtX))
						labels := b.Have(
							"and read the labels of the values off the nonzero coefficients of E",
							Statement{
								Binders: "∀i:num. ∀u:(num → num). ∀y:(num → num → num).",
								Hypotheses: []string{
									"i < m",
									"u ∈ cone_assignments(E)",
									"E.body(u).coeff(y) ≠ K.zero",
								},
								Conclusion: "y(ρ(i)) = number_label(h(i, u))",
							},
							By(readAtX))
						labelsDetermine := b.Have(
							"equal labels are equal values, so the labels determine g on the assignments of E, those of D",
							Statement{
								Binders: "∀u w:(num → num).",
								Hypotheses: []string{
									"u ∈ cone_assignments(E)",
									"w ∈ cone_assignments(E)",
									"∀i:num. i < m ⇒ number_label(h(i, u)) = number_label(h(i, w))",
								},
								Conclusion: "g(u) = g(w)",
							},
							Derive(func(c *Argument) {
								u := c.FixAs[Fun[Nat, Nat]]("u")
								w := c.FixAs[Fun[Nat, Nat]]("w")
								equalLabels := c.Assume()
								c.Show(
									"the label of a number determines the number",
									By(determined.At(u, w), kept.assignments, equalLabels, site_tensor.NumberLabelInjective))
							}))
						newRear := b.Have(
							"so the tap at x is free at every positive radius, and the tapped context is worth at most D there",
							"∀r:real. &0 < r ⇒ cone_rear_value(K, p, cone_tap(K, E, g, x), r) ≤ cone_rear_value(K, p, D, r)",
							Derive(func(c *Argument) {
								r := c.FixAs[Real]("r")
								positive := c.Assume()
								c.Show(
									"it is worth what E is worth, at most D",
									ByArith(
										functional,
										kept.context,
										xInPlane,
										distinctAtX,
										standing,
										labels,
										labelsDetermine,
										positive,
										kept.worth.At(r),
										At(
											ConeSiteReadTapRearFree,
											K,
											ν,
											p,
											E,
											m,
											ρ,
											c.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("λi:num. λu:(num → num). number_label(h(i, u))"),
											g,
											x,
											r)))
							}))
						newValue := b.Have(
							"a further tap is worth in E at most what it is worth after the tap at x",
							Statement{
								Binders: "∀f:((num → num) → num). ∀b:(num → real).",
								Hypotheses: []string{
									"b ∈ vec_plane",
								},
								Conclusion: "cone_value(K, p, cone_tap(K, D, f, b)) ≤ " +
									"cone_value(K, p, cone_tap(K, cone_tap(K, E, g, x), f, b))",
							},
							Derive(func(c *Argument) {
								f := c.FixAs[Fun[Fun[Nat, Nat], Nat]]("f")
								site := c.FixAs[Fun[Nat, Real]]("b")
								inPlane := c.Assume()
								further := c.Have(
									"E with the further tap is a context",
									"cone_context_on(K, ν, cone_tap(K, E, f, b))",
									By(isField, kept.context, inPlane, At(cone_tap.ConeTapStructure, K, ν, E, f, site)))
								c.Show(
									"the tap at x does not lower its cone value, and the two taps commute",
									ByArith(
										kept.further.At(f, site),
										inPlane,
										functional,
										further,
										xInPlane,
										kept.context,
										At(cone_tap.ConeTapMonotone, K, ν, p, c.TermAs[ConeContext[A]]("cone_tap(K, E, f, b)"), g, x),
										At(cone_tap.ConeTapsCommute, K, ν, p, E, f, g, site, x)))
							}))
						b.Take(tapped)
						b.Show(
							"so E with the tap at x is the context for the points of insert(x, s)",
							By(tappedContext, newVariables, newSites, newReads, newTaps, newRear, newValue))
					})),
			))
	}),
})}

// tapsContextData holds the ten clauses of a context E made from a context D by taps of a value at
// the points of a set, as ConeSiteReadTapsContext concludes them.
type tapsContextData struct {
	context     Fact // E is a context
	arity       Fact // with the arity of D
	alphabets   Fact // its alphabets
	sectors     Fact // its sectors
	assignments Fact // and its assignments
	sites       Fact // each leg of E stands at the site of a leg of D or at a point tapped
	reads       Fact // the legs of E at the points given read the values
	taps        Fact // the value is tapped in E at each point tapped
	worth       Fact // E is worth at most D at every positive radius
	further     Fact // a further tap is worth in D at most what it is worth in E
}

// tapsContextClauses reads the clauses of a context made by ConeSiteReadTapsContext apart.
func tapsContextClauses(a *Argument, made Fact) tapsContextData {
	c := a.Conjuncts(
		made,
		"E is a context",
		"with the arity of D",
		"its alphabets",
		"its sectors",
		"and its assignments",
		"each leg of E stands at the site of a leg of D or at a point tapped",
		"the legs of E at the points given read the values",
		"the value is tapped in E at each point tapped",
		"E is worth at most D at every positive radius",
		"and a further tap is worth in D at most what it is worth in E")
	return tapsContextData{
		context:     c[0],
		arity:       c[1],
		alphabets:   c[2],
		sectors:     c[3],
		assignments: c[4],
		sites:       c[5],
		reads:       c[6],
		taps:        c[7],
		worth:       c[8],
		further:     c[9],
	}
}

// truncateFieldsData names the clauses of the fields of a truncation of a context, as
// cone_context.ConeTruncateFields states them.
type truncateFieldsData struct {
	arity       Fact // the truncation has the arity of the context
	alphabets   Fact // its alphabets
	sectors     Fact // its sectors
	legs        Fact // its legs
	sites       Fact // at their sites
	bodies      Fact // its bodies are the truncated bodies of the context
	assignments Fact // it has the assignments of the context
	finiteLegs  Fact // and its legs have finitely many labels
}

// truncateFields reads the clauses of the fields of a truncation apart.
func truncateFields(a *Argument, fields Fact) truncateFieldsData {
	c := a.Conjuncts(
		fields,
		"the truncation has the arity of the context",
		"its alphabets",
		"its sectors",
		"its legs",
		"at their sites",
		"its bodies are the truncated bodies of the context",
		"it has the assignments of the context",
		"and its legs have finitely many labels")
	return truncateFieldsData{
		arity:       c[0],
		alphabets:   c[1],
		sectors:     c[2],
		legs:        c[3],
		sites:       c[4],
		bodies:      c[5],
		assignments: c[6],
		finiteLegs:  c[7],
	}
}
