// common_scalings.go — the common scalings of a context: at a level where the truncated bodies are
// nonzero tensors on the legs, one nonzero g makes every coefficient integral, each body has a
// chosen nonzero coefficient, and one nonzero h has an integral quotient by each chosen
// coefficient.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeCommonScalings — the truncated bodies of a context at a level where they are nonzero tensors on
// the legs have scalings in common, wherever the legs are: one nonzero g that makes every
// coefficient of every truncated body integral, a nonzero coefficient τ(x) of each, and one nonzero
// h whose quotient by each chosen coefficient is integral. Each truncated body has a scaling of its
// own (tensor_functional.IntegralScaling), and g is the one of least ν over the finitely many assignments
// (real_sup_inf.FiniteLeastValue), so ν of g times a nonzero coefficient is at most ν of that
// body's scaling times it; and h is the chosen coefficient of least ν, ν at an inverse being minus
// ν (ultrametric_log_abs.LogAbsInverse).
var ConeCommonScalings = coneCommonScalingsThm{family.Add(registry.ProofEntry{
	Name: "ConeCommonScalings",
	Key:  "prop_f2bb544de6bcc625",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀n:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_level(K, C, n)",
		},
		Conclusion: "∃g h:A. ∃τ:((num → num) → num → num → num). " +
			"    g ∈ K.carrier ∧ " +
			"    g ≠ K.zero ∧ " +
			"    (∀x:(num → num). ∀t:(num → num → num). " +
			"        x ∈ cone_assignments(C) ⇒ g * «truncated»(n, x).coeff(t) ∈ «integral») ∧ " +
			"    h ∈ K.carrier ∧ " +
			"    h ≠ K.zero ∧ " +
			"    (∀x:(num → num). " +
			"        x ∈ cone_assignments(C) ⇒ " +
			"        «truncated»(n, x).coeff(τ(x)) ≠ K.zero ∧ " +
			"        h * K.inv(«truncated»(n, x).coeff(τ(x))) ∈ «integral»)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		scaling := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀C:cone_context(A). " +
				"∀n:num.",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"cone_context_on(K, ν, C)",
				"cone_level(K, C, n)",
			},
			Conclusion: "∃g:A. " +
				"    g ∈ K.carrier ∧ " +
				"    g ≠ K.zero ∧ " +
				"    (∀x:(num → num). ∀t:(num → num → num). " +
				"        x ∈ cone_assignments(C) ⇒ g * «truncated»(n, x).coeff(t) ∈ «integral»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			n *Expr[Nat],
			functional tensor_functional.TensorFunctionalFact[on.K],
			context cone_context.ConeContextFact[on.K],
			level Fact,
		) {
			logAbs := tensor_functional.TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(logAbs)
			product := ultrametric_log_abs.LogAbsProduct.Read(logAbs).AsFact()
			ring := field.RingOn.Read(isField)
			onLegs := a.Unfolded(level, cone_context.ConeLevelDef)
			integers := a.Have(
				"the integral elements form a ring",
				"comm_ring_on(«integers»)",
				By(logAbs, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
			assignments := a.Conjuncts(
				GroupPremises(context, cone_context.ConeAssignmentsFinite.At(K, ν, C)),
				"there are finitely many assignments",
				"and at least one")
			finiteAssignments, someAssignment := assignments[0], assignments[1]
			legSet := a.TermAs[Set[Nat]]("{j:num | j < C.legs}")
			scalings := a.Have(
				"each truncated body has a nonzero scaling that makes its coefficients integral",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(C)"},
					Conclusion: "∃c:A. " +
						"    c ∈ K.carrier ∧ " +
						"    c ≠ K.zero ∧ " +
						"    (∀t:(num → num → num). c * «truncated»(n, x).coeff(t) ∈ «integral»)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					assignment := b.Assume()
					c, scaled := b.UnpackAs[A](
						GroupPremises(
							functional,
							GroupPremises(assignment, onLegs.At(x)),
							tensor_functional.IntegralScaling.At(
								K, ν, p, legSet, b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"))),
						"c")
					scaling := b.Conjuncts(
						scaled,
						"c lies in K",
						"c is not zero",
						"c times the truncated body is a tensor over the integral elements",
						"and shifts the functional of every placement by ν(c)")
					cIn, cNonzero, scaledOn := scaling[0], scaling[1], scaling[2]
					scaledBody := b.TermAs[SiteTensor[A, Nat]]("site_scale(field_ring(K), c, «truncated»(n, x))")
					integral := b.Have(
						"so c times each coefficient of the truncated body is integral",
						"∀t:(num → num → num). c * «truncated»(n, x).coeff(t) ∈ «integral»",
						b.ForEach(func(t *Expr[Fun2[Nat, Nat, Nat]]) Action {
							return By(
								scaledOn,
								site_tensor.OnCoeffIn.Read(integers).At(legSet, scaledBody, t),
								site_tensor.SiteScaleCoeff.At(
									b.TermAs[RingOps[A]]("field_ring(K)"),
									c,
									b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"),
									t))
						}))
					b.Take(c)
					b.Show(
						"c is a nonzero element of K",
						By(cIn, cNonzero, integral))
				}))
			_, chosenScalings := a.ObtainAs[Fun[Fun[Nat, Nat], A]](
				"a choice f(x) of such a scaling at each assignment",
				"∃f:(num → num) → A. ∀x:(num → num). "+
					"    x ∈ cone_assignments(C) ⇒ "+
					"    f(x) ∈ K.carrier ∧ "+
					"    f(x) ≠ K.zero ∧ "+
					"    (∀t:(num → num → num). f(x) * «truncated»(n, x).coeff(t) ∈ «integral»)",
				By(scalings))
			x1, lowestScaling := a.ObtainAs[Fun[Nat, Nat]](
				"an assignment x₁ where ν(f(x)) is least",
				"∃x₁:(num → num). "+
					"    x₁ ∈ cone_assignments(C) ∧ (∀x:(num → num). x ∈ cone_assignments(C) ⇒ ν(f(x₁)) ≤ ν(f(x)))",
				By(
					finiteAssignments,
					someAssignment,
					real_sup_inf.FiniteLeastValue.At(
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
						a.TermAs[Fun[Fun[Nat, Nat], Real]]("λx:(num → num). ν(f(x))"))),
				Named("x₁"))
			lowest := a.Conjuncts(
				lowestScaling,
				"x₁ is an assignment",
				"where ν(f(x)) is least")
			x1In, leastValue := lowest[0], lowest[1]
			integral := a.Have(
				"f(x₁) makes every coefficient of every truncated body integral",
				Statement{
					Binders:    "∀x:(num → num). ∀t:(num → num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(C)"},
					Conclusion: "f(x₁) * «truncated»(n, x).coeff(t) ∈ «integral»",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					t := b.FixAs[Fun2[Nat, Nat, Nat]]("t")
					assignment := b.Assume()
					coefficient := b.TermAs[A]("«truncated»(n, x).coeff(t)")
					b.Cases(b.TermAs[Bool]("«truncated»(n, x).coeff(t) = K.zero"))
					b.When(
						"f(x₁) times a zero coefficient is zero",
						func(d *Argument, zero Fact) {
							d.Show(
								"which is integral",
								ByArith(ring, comm_ring.ZeroIn.Read(ring), zero, x1In, chosenScalings.At(x1)))
						})
					b.Otherwise(
						"at a nonzero coefficient ν adds, and ν(f(x₁)) is at most ν(f(x))",
						func(d *Argument, nonzero Fact) {
							coefficientIn := d.Have(
								"the coefficient lies in K, the truncated body being a tensor on the legs",
								"«truncated»(n, x).coeff(t) ∈ K.carrier",
								By(
									assignment,
									onLegs.At(x),
									site_tensor.OnCoeffIn.Read(ring).At(
										legSet,
										d.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"),
										t)))
							values := d.Have(
								"ν adds on its products with the scalings f(x₁) and f(x), nonzero elements of K",
								"ν(f(x₁) * «truncated»(n, x).coeff(t)) = ν(f(x₁)) + ν(«truncated»(n, x).coeff(t)) ∧ "+
									"ν(f(x) * «truncated»(n, x).coeff(t)) = ν(f(x)) + ν(«truncated»(n, x).coeff(t))",
								By(
									nonzero,
									coefficientIn,
									assignment,
									x1In,
									chosenScalings.At(x),
									chosenScalings.At(x1),
									product.At(d.TermAs[A]("f(x₁)"), coefficient),
									product.At(d.TermAs[A]("f(x)"), coefficient)))
							own := d.Have(
								"f(x) makes the coefficient integral, and their product is not zero, so ν is at most zero there",
								"ν(f(x) * «truncated»(n, x).coeff(t)) ≤ &0",
								ByArith(isField, nonzero, coefficientIn, assignment, chosenScalings.At(x)))
							d.Show(
								"so ν of f(x₁) times it is at most ν of f(x) times it, which is at most zero",
								ByArith(
									isField,
									values,
									own,
									assignment,
									leastValue.At(x),
									x1In,
									chosenScalings.At(x1),
									coefficientIn,
									comm_ring.MulIn.Read(ring)))
						})
				}))
			a.Take(a.TermAs[A]("f(x₁)"))
			a.Show(
				"g = f(x₁), a nonzero element of K",
				By(x1In, chosenScalings.At(x1), integral))
		})
		quotient := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀C:cone_context(A). " +
				"∀n:num. " +
				"∀τ:((num → num) → num → num → num).",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"cone_context_on(K, ν, C)",
				"cone_level(K, C, n)",
				"∀x:(num → num). x ∈ cone_assignments(C) ⇒ «truncated»(n, x).coeff(τ(x)) ≠ K.zero",
			},
			Conclusion: "∃h:A. " +
				"    h ∈ K.carrier ∧ " +
				"    h ≠ K.zero ∧ " +
				"    (∀x:(num → num). " +
				"        x ∈ cone_assignments(C) ⇒ h * K.inv(«truncated»(n, x).coeff(τ(x))) ∈ «integral»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			n *Expr[Nat],
			τ *Arrow[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]],
			functional tensor_functional.TensorFunctionalFact[on.K],
			context cone_context.ConeContextFact[on.K],
			level, chosen Fact,
		) {
			logAbs := tensor_functional.TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(logAbs)
			ring := field.RingOn.Read(isField)
			onLegs := a.Unfolded(level, cone_context.ConeLevelDef)
			assignments := a.Conjuncts(
				GroupPremises(context, cone_context.ConeAssignmentsFinite.At(K, ν, C)),
				"there are finitely many assignments",
				"and at least one")
			finiteAssignments, someAssignment := assignments[0], assignments[1]
			coefficients := a.Have(
				"each chosen coefficient is a nonzero element of K, the truncated bodies being tensors on the legs",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(C)"},
					Conclusion: "«truncated»(n, x).coeff(τ(x)) ∈ K.carrier ∧ «truncated»(n, x).coeff(τ(x)) ≠ K.zero",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					assignment := b.Assume()
					b.Show(
						"a coefficient of a tensor over K, not zero by the choice of τ",
						By(
							assignment,
							chosen.At(x),
							onLegs.At(x),
							site_tensor.OnCoeffIn.Read(ring).At(
								a.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
								b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"),
								τ.Apply(x))))
				}))
			x2, lowestChoice := a.ObtainAs[Fun[Nat, Nat]](
				"an assignment x₂ where ν at the chosen coefficient is least",
				"∃x₂:(num → num). "+
					"    x₂ ∈ cone_assignments(C) ∧ "+
					"    (∀x:(num → num). "+
					"        x ∈ cone_assignments(C) ⇒ "+
					"        ν(«truncated»(n, x₂).coeff(τ(x₂))) ≤ ν(«truncated»(n, x).coeff(τ(x))))",
				By(
					finiteAssignments,
					someAssignment,
					real_sup_inf.FiniteLeastValue.At(
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
						a.TermAs[Fun[Fun[Nat, Nat], Real]]("λx:(num → num). ν(«truncated»(n, x).coeff(τ(x)))"))),
				Named("x₂"))
			lowest := a.Conjuncts(
				lowestChoice,
				"x₂ is an assignment",
				"where ν at the chosen coefficient is least")
			x2In, leastValue := lowest[0], lowest[1]
			h, hDef := a.LetAs[A]("h", "«truncated»(n, x₂).coeff(τ(x₂))")
			hIn := a.Have(
				"h, the chosen coefficient at x₂, is a nonzero element of K",
				"h ∈ K.carrier ∧ h ≠ K.zero",
				By(Normalized, hDef, x2In, coefficients.At(x2)))
			quotients := a.Have(
				"h over each chosen coefficient is integral",
				"∀x:(num → num). x ∈ cone_assignments(C) ⇒ h * K.inv(«truncated»(n, x).coeff(τ(x))) ∈ «integral»",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					assignment := b.Assume()
					coefficient := b.TermAs[A]("«truncated»(n, x).coeff(τ(x))")
					inverse := b.TermAs[A]("K.inv(«truncated»(n, x).coeff(τ(x)))")
					nonzero := b.Conjuncts(
						GroupPremises(assignment, coefficients.At(x)),
						"the chosen coefficient at x lies in K",
						"and is not zero")
					coefficientIn, coefficientNonzero := nonzero[0], nonzero[1]
					inverseIn := b.Have(
						"so its inverse is a nonzero element of K",
						"K.inv(«truncated»(n, x).coeff(τ(x))) ∈ K.carrier ∧ K.inv(«truncated»(n, x).coeff(τ(x))) ≠ K.zero",
						By(
							coefficientIn,
							coefficientNonzero,
							At(field.InvIn.Read(isField), coefficient),
							At(field.InvEqZeroOn.Read(isField), coefficient)))
					quotientValue := b.Have(
						"ν adds on h times the inverse, where it is minus ν of the coefficient",
						"ν(h * K.inv(«truncated»(n, x).coeff(τ(x)))) = ν(h) - ν(«truncated»(n, x).coeff(τ(x)))",
						ByArith(
							hIn,
							inverseIn,
							ultrametric_log_abs.LogAbsProduct.Read(logAbs).AsFact().At(h, inverse),
							coefficientIn,
							coefficientNonzero,
							ultrametric_log_abs.LogAbsInverse.Read(logAbs).AsFact().At(coefficient)))
					b.Show(
						"and ν(h) is at most ν of the coefficient, so the quotient is integral",
						ByArith(
							hDef,
							assignment,
							leastValue.At(x),
							quotientValue,
							hIn,
							inverseIn,
							comm_ring.MulIn.Read(ring)))
				}))
			a.Take(h)
			a.Show(
				"h is a nonzero element of K whose quotients by the chosen coefficients are integral",
				By(hIn, quotients))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			n *Expr[Nat],
			functional tensor_functional.TensorFunctionalFact[on.K],
			context cone_context.ConeContextFact[on.K],
			level Fact,
		) {
			g, common := a.UnpackAs[A](
				GroupPremises(functional, context, level, At(scaling, K, ν, p, C, n)), "g")
			nonzeroCoefficients := a.Have(
				"each truncated body, being nonzero, has a nonzero coefficient",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(C)"},
					Conclusion: "∃y:(num → num → num). «truncated»(n, x).coeff(y) ≠ K.zero",
				},
				By(level, cone_context.ConeLevelDef, site_tensor.SiteNonzeroDef))
			τ, chosen := a.ObtainAs[Fun[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]]](
				"a choice τ(x) of a nonzero coefficient at each assignment",
				"∃τ:((num → num) → num → num → num). ∀x:(num → num). "+
					"    x ∈ cone_assignments(C) ⇒ «truncated»(n, x).coeff(τ(x)) ≠ K.zero",
				By(nonzeroCoefficients))
			h, quotients := a.UnpackAs[A](
				GroupPremises(functional, context, level, chosen, At(quotient, K, ν, p, C, n, τ)), "h")
			a.Take(g)
			a.Take(h)
			a.Take(τ)
			a.Show(
				"g makes every coefficient integral, τ chooses a nonzero "+
					"coefficient of each body, and h over each is integral",
				By(common, chosen, quotients))
		})
	}),
})}
