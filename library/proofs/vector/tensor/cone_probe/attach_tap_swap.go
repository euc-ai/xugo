// attach_tap_swap.go — attaching a reading and tapping a value commute.

package cone_probe

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeAttachTapSwap — attaching the reading F(f) to C with a tap of g at b has the cone value of
// tapping g, read on the old part, at b after the reading is attached to C. Both are contexts
// (ConeTapContext, ProbeAttachExtension) on the same variables, C's and then the copies of the seeds,
// and their bodies at an assignment are C's body, the tap's word and the probe's body side by side, the
// word, a tensor on one leg that every truncation leaves (ConeTapWord), before the probe's legs in the
// one and after them in the other: the tap after the reading has
// the labels of g's values on the assignments of C, every one of which is the old part of an
// assignment of the attached context (ProbeAttachOnto). Moving the word past the probe's legs, each
// leg keeping its site, keeps the cone value (ConeSwapAfterValue).
var ProbeAttachTapSwap = probeAttachTapSwapThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachTapSwap",
	Key:  "prop_84758c7a7046eb6e",
	Reading: "Attaching a reading to a context with one more tap has the cone " +
		"value of tapping, at the same site, the context with the reading attached.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f g:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"b ∈ vec_plane",
		},
		Conclusion: "cone_value(K, p, probe_attach(K, cone_tap(K, C, g, b), F, f)) = " +
			"cone_value(K, p, cone_tap(K, probe_attach(K, C, F, f), λx:(num → num). g(«old»(x)), b))",
		Abbrev: Abbrev{
			// C with the tap, C with the reading, and the two contexts the statement compares.
			{Name: "tapped", Text: "cone_tap(K, C, g, b)"},
			{Name: "attached", Text: "probe_attach(K, C, F, f)"},
			{Name: "tapFirst", Text: "probe_attach(K, cone_tap(K, C, g, b), F, f)"},
			{Name: "tapLast", Text: "cone_tap(K, probe_attach(K, C, F, f), λx:(num → num). g(«old»(x)), b)"},
			// The assignment of the probe that an assignment of the attached context reads.
			{Name: "probe assignment", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(«old»(x)), x(C.arity + i - 1))"},
			// The tap's labels, those of g's values on C's assignments, and its word at an assignment of C.
			{Name: "tapLabels", Text: "λj:num. " +
				"    COND(j = 0, {number_label(g(y)) | y | y ∈ cone_assignments(C)}, {λk:num. 0})"},
			{Name: "word", Text: "λx:(num → num). " +
				"    site_word(field_ring(K), «tapLabels», λj:num. COND(j = 0, number_label(g(x)), λk:num. 0))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The tap after the reading has the labels of g's values on the assignments of C, each of which
		// is the old part of an assignment of the attached context.
		tapLabels := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀f g:((num → num) → num). " +
				"∀b:(num → real).",
			Hypotheses: []string{
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, f)",
			},
			Conclusion: "{number_label(g(«old»(y))) | y | y ∈ cone_assignments(«attached»)} = " +
				"{number_label(g(y)) | y | y ∈ cone_assignments(C)}",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			probe, argument Fact,
		) {
			attachedParts := a.Have(
				"an assignment of C with the reading attached has an assignment of C for its old part",
				"∀y:(num → num). y ∈ cone_assignments(«attached») ⇒ «old»(y) ∈ cone_assignments(C)",
				By(probe, argument, ProbeAttachParts))
			a.Show(
				"so the tap after the reading has the labels of g's values on the assignments of C",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Nat]]("u")
					c.Iff()
					c.Forward(
						"a value at an assignment of the attached context is one at its old part",
						func(d *Argument, inAttached Fact) {
							y, at := d.UnpackAs[Fun[Nat, Nat]](inAttached, "y")
							d.Show(
								"an assignment of C",
								By(at, attachedParts.At(y)))
						})
					c.Backward(
						"a value at an assignment of C is one at an assignment "+
							"of the attached context it is the old part of",
						func(d *Argument, inC Fact) {
							y, at := d.UnpackAs[Fun[Nat, Nat]](inC, "y")
							d.Show(
								"which exists",
								By(at, probe, At(ProbeAttachOnto, K, ν, X, I, C, F, f, y)))
						})
				}))
		})
		// The blocks: C's body, the tap's word and the probe's body, at the parts of an assignment.
		blocks := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀f g:((num → num) → num). " +
				"∀b:(num → real).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"cone_context_on(K, ν, C)",
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, f)",
			},
			Conclusion: "(∀x:(num → num). ∀y:(num → num → num). " +
				"    x ∈ cone_assignments(«tapFirst») ⇒ " +
				"    C.body(«old»(x)).coeff(y) ∈ K.carrier ∧ " +
				"    «word»(«old»(x)).coeff(y) ∈ K.carrier ∧ " +
				"    F.context.body(«probe assignment»(x)).coeff(y) ∈ K.carrier) ∧ " +
				"(∀x:(num → num). ∀N:num. " +
				"    x ∈ cone_assignments(«tapFirst») ⇒ " +
				"    site_tensor_on(field_ring(K), " +
				"        {j:num | j < C.legs}, " +
				"        site_truncate(field_ring(K), N, C.body(«old»(x)))) ∧ " +
				"    site_tensor_on(field_ring(K), " +
				"        {j:num | j < 1}, " +
				"        site_truncate(field_ring(K), N, «word»(«old»(x)))) ∧ " +
				"    site_tensor_on(field_ring(K), " +
				"        {j:num | j < F.context.legs}, " +
				"        site_truncate(field_ring(K), N, F.context.body(«probe assignment»(x))))) ∧ " +
				"(∀x y:(num → num). " +
				"    x ∈ cone_assignments(«tapFirst») ∧ y ∈ cone_assignments(«tapFirst») ⇒ " +
				"    C.body(«old»(x)).labels = C.body(«old»(y)).labels ∧ " +
				"    «word»(«old»(x)).labels = «word»(«old»(y)).labels ∧ " +
				"    F.context.body(«probe assignment»(x)).labels = F.context.body(«probe assignment»(y)).labels)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			context, probe, argument Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			sameAssignments := a.Have(
				"the tap first beside the reading has the assignments of C with the reading attached",
				"cone_assignments(«tapFirst») = cone_assignments(«attached»)",
				Simp(
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(ProbeAttachDef),
					Fwd(cone_tap.ConeTapDef),
					Fwd(cone_context.ConeArityDef),
					Fwd(cone_context.ConeAlphabetDef)),
				Basic())
			blockAssignments := a.Have(
				"at an assignment the blocks are read at an assignment of C and one of the probe",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«tapFirst»)"},
					Conclusion: "«old»(x) ∈ cone_assignments(C) ∧ «probe assignment»(x) ∈ cone_assignments(F.context)",
				},
				By(sameAssignments, probe, argument, ProbeAttachParts))
			word := a.Conjuncts(
				GroupPremises(isField, context, At(cone_tap.ConeTapWord, K, ν, C, g)),
				"the tap's labels are finitely many on every leg",
				"at an assignment of C the tap's word is a nonzero tensor on its one leg",
				"and every truncation leaves it")
			wordOnLeg, wordUncut := word[1], word[2]
			probeContext := ProbeContextOn.Read(probe)
			coefficients := a.Have(
				"the blocks' coefficients lie in K, the word's being one and zero",
				Statement{
					Binders:    "∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«tapFirst»)"},
					Conclusion: "C.body(«old»(x)).coeff(y) ∈ K.carrier ∧ " +
						"«word»(«old»(x)).coeff(y) ∈ K.carrier ∧ " +
						"F.context.body(«probe assignment»(x)).coeff(y) ∈ K.carrier",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[Fun[Nat, Nat]]("x")
					c.FixAs[Fun2[Nat, Nat, Nat]]("y")
					inFirst := c.Assume()
					ring := field.RingOn.Read(isField)
					c.Show(
						"C's and the probe's are coefficients of contexts at their assignments",
						By(
							isField,
							context,
							probeContext,
							inFirst,
							blockAssignments.At(x),
							cone_context.ConeCoeffInField,
							site_tensor.SiteWordDef,
							site_tensor.SiteCoeffDef,
							comm_ring.OneIn.Read(ring),
							comm_ring.ZeroIn.Read(ring)))
				}))
			onLegs := a.Have(
				"each truncated block is a tensor on its legs",
				Statement{
					Binders:    "∀x:(num → num). ∀N:num.",
					Hypotheses: []string{"x ∈ cone_assignments(«tapFirst»)"},
					Conclusion: "site_tensor_on(field_ring(K), " +
						"    {j:num | j < C.legs}, " +
						"    site_truncate(field_ring(K), N, C.body(«old»(x)))) ∧ " +
						"site_tensor_on(field_ring(K), " +
						"    {j:num | j < 1}, " +
						"    site_truncate(field_ring(K), N, «word»(«old»(x)))) ∧ " +
						"site_tensor_on(field_ring(K), " +
						"    {j:num | j < F.context.legs}, " +
						"    site_truncate(field_ring(K), N, F.context.body(«probe assignment»(x))))",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[Fun[Nat, Nat]]("x")
					N := c.FixAs[Nat]("N")
					inFirst := c.Assume()
					old := c.TermAs[Fun[Nat, Nat]]("«old»(x)")
					c.Show(
						"C's and the probe's by their contexts, the word being its own truncation",
						By(
							inFirst,
							blockAssignments.At(x),
							context,
							probeContext,
							wordUncut.At(old, N),
							wordOnLeg.At(old),
							cone_context.ConeTruncateOnLegs.At(K, ν, C, N, old),
							cone_context.ConeTruncateOnLegs.At(
								K,
								ν,
								c.TermAs[ConeContext[A]]("F.context"),
								N,
								c.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)"))))
				}))
			formats := a.Have(
				"and each block carries one format for all assignments",
				Statement{
					Binders:    "∀x y:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«tapFirst»)", "y ∈ cone_assignments(«tapFirst»)"},
					Conclusion: "C.body(«old»(x)).labels = C.body(«old»(y)).labels ∧ " +
						"«word»(«old»(x)).labels = «word»(«old»(y)).labels ∧ " +
						"F.context.body(«probe assignment»(x)).labels = F.context.body(«probe assignment»(y)).labels",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[Fun[Nat, Nat]]("x")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					both := c.Assume()
					c.Show(
						"C and the probe have one format each, and the word's labels are the tap's",
						By(
							both,
							blockAssignments.At(x),
							blockAssignments.At(y),
							cone_context.ConeOneFormat.Read(context).At(
								c.TermAs[Fun[Nat, Nat]]("«old»(x)"),
								c.TermAs[Fun[Nat, Nat]]("«old»(y)")),
							cone_context.ConeOneFormat.Read(probeContext).At(
								c.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)"),
								c.TermAs[Fun[Nat, Nat]]("«probe assignment»(y)")),
							site_tensor.SiteWordDef,
							site_tensor.SiteLabelsDef))
				}))
			a.Show(
				"the three blocks have their coefficients in K, "+
					"their truncations on their legs, and one format each",
				By(coefficients, onLegs, formats))
		})
		// The two contexts are the blocks side by side, the word before or after the probe's legs.
		sideBySide := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀f g:((num → num) → num). " +
				"∀b:(num → real).",
			Hypotheses: []string{
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, f)",
			},
			Conclusion: "«tapLast».arity = «tapFirst».arity ∧ " +
				"(∀i:num. " +
				"    i < «tapFirst».arity ⇒ " +
				"    «tapLast».alphabet(i) = «tapFirst».alphabet(i) ∧ " +
				"    «tapLast».sector(i) = «tapFirst».sector(i)) ∧ " +
				"«tapFirst».legs = C.legs + 1 + F.context.legs ∧ " +
				"«tapLast».legs = C.legs + F.context.legs + 1 ∧ " +
				"(∀j:num. " +
				"    «tapFirst».site(j) = " +
				"    COND(j < C.legs + 1, COND(j < C.legs, C.site(j), b), F.context.site(j - (C.legs + 1)))) ∧ " +
				"(∀j:num. " +
				"    «tapLast».site(j) = " +
				"    COND(j < C.legs + F.context.legs, " +
				"        COND(j < C.legs, C.site(j), F.context.site(j - C.legs)), " +
				"        b)) ∧ " +
				"(∀x:(num → num). " +
				"    «tapFirst».body(x) = " +
				"    site_juxtapose(field_ring(K), " +
				"        C.legs + 1, " +
				"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), «word»(«old»(x))), " +
				"        F.context.body(«probe assignment»(x))) ∧ " +
				"    «tapLast».body(x) = " +
				"    site_juxtapose(field_ring(K), " +
				"        C.legs + F.context.legs, " +
				"        site_juxtapose(field_ring(K), " +
				"            C.legs, " +
				"            C.body(«old»(x)), " +
				"            F.context.body(«probe assignment»(x))), " +
				"        «word»(«old»(x))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			probe, argument Fact,
		) {
			sameLabels := a.Have(
				"the tap after the reading has the labels of g's values on the assignments of C",
				"{number_label(g(«old»(y))) | y | y ∈ cone_assignments(«attached»)} = "+
					"{number_label(g(y)) | y | y ∈ cone_assignments(C)}",
				By(probe, argument, At(tapLabels, K, ν, X, I, C, F, f, g, b)))
			variables := a.Have(
				"both have C's variables and then the copies of the seeds",
				"«tapLast».arity = «tapFirst».arity ∧ "+
					"(∀i:num. "+
					"    i < «tapFirst».arity ⇒ "+
					"    «tapLast».alphabet(i) = «tapFirst».alphabet(i) ∧ «tapLast».sector(i) = «tapFirst».sector(i))",
				By(
					ProbeAttachDef,
					cone_tap.ConeTapDef,
					cone_context.ConeArityDef,
					cone_context.ConeAlphabetDef,
					cone_context.ConeSectorDef))
			legs := a.Have(
				"both have C's legs, the tap's leg at b and the probe's legs, the tap's leg second or last",
				"«tapFirst».legs = C.legs + 1 + F.context.legs ∧ "+
					"«tapLast».legs = C.legs + F.context.legs + 1 ∧ "+
					"(∀j:num. "+
					"    «tapFirst».site(j) = "+
					"    COND(j < C.legs + 1, COND(j < C.legs, C.site(j), b), F.context.site(j - (C.legs + 1)))) ∧ "+
					"(∀j:num. "+
					"    «tapLast».site(j) = "+
					"    COND(j < C.legs + F.context.legs, "+
					"        COND(j < C.legs, C.site(j), F.context.site(j - C.legs)), "+
					"        b))",
				By(ProbeAttachDef, cone_tap.ConeTapDef, cone_context.ConeLegsDef, cone_context.ConeSiteDef))
			bodies := a.Have(
				"and at each assignment their bodies are the blocks side by side",
				"∀x:(num → num). "+
					"    «tapFirst».body(x) = "+
					"    site_juxtapose(field_ring(K), "+
					"        C.legs + 1, "+
					"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), «word»(«old»(x))), "+
					"        F.context.body(«probe assignment»(x))) ∧ "+
					"    «tapLast».body(x) = "+
					"    site_juxtapose(field_ring(K), "+
					"        C.legs + F.context.legs, "+
					"        site_juxtapose(field_ring(K), "+
					"            C.legs, "+
					"            C.body(«old»(x)), "+
					"            F.context.body(«probe assignment»(x))), "+
					"        «word»(«old»(x)))",
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Nat]]("x")
					first := c.Have(
						"with the tap first, C's body beside the word and then the probe's body",
						"«tapFirst».body(x) = "+
							"site_juxtapose(field_ring(K), "+
							"    C.legs + 1, "+
							"    site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), «word»(«old»(x))), "+
							"    F.context.body(«probe assignment»(x)))",
						By(
							ProbeAttachDef,
							cone_tap.ConeTapDef,
							cone_context.ConeLegsDef,
							cone_context.ConeArityDef,
							cone_context.ConeBodyDef))
					last := c.Have(
						"with the tap last, C's body beside the probe's and then the word, of the tap's labels",
						"«tapLast».body(x) = "+
							"site_juxtapose(field_ring(K), "+
							"    C.legs + F.context.legs, "+
							"    site_juxtapose(field_ring(K), "+
							"        C.legs, "+
							"        C.body(«old»(x)), "+
							"        F.context.body(«probe assignment»(x))), "+
							"    «word»(«old»(x)))",
						Simp(Fwd(cone_tap.ConeTapDef), Fwd(cone_context.ConeBodyDef), Fwd(cone_context.ConeLegsDef)),
						sameLabels.Rw(),
						Basic())
					c.Show(
						"the two bodies",
						By(first, last))
				}))
			a.Show(
				"the two contexts have the same variables, the legs in the two orders, and the blocks for bodies",
				By(variables, legs, bodies))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			functional, context, probe, argument, plane Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			tapped := a.TermAs[ConeContext[A]]("«tapped»")
			attached := a.TermAs[ConeContext[A]]("«attached»")
			tappedContext := a.Have(
				"C with g tapped at b is a context, extending C",
				"cone_context_on(K, ν, «tapped»)",
				By(
					isField,
					context,
					plane,
					cone_tap.ConeTapContext.At(K, ν, C, g, b),
					cone_context.ConeExtensionDef))
			tappedArgument := a.Have(
				"a tap adds a leg and no variable, so f, an argument of F in C, is one in C with the tap",
				"probe_argument(«tapped», X, I, f)",
				By(argument, At(ProbeArgumentTap, K, C, X, I, f, g, b)))
			tapFirstContext := a.Have(
				"attaching the reading to C with the tap gives a context, extending it",
				"cone_context_on(K, ν, «tapFirst»)",
				By(
					valuation,
					tappedContext,
					probe,
					tappedArgument,
					ProbeAttachExtension.At(K, ν, X, I, tapped, F, f),
					cone_context.ConeExtensionDef))
			attachedContext := a.Have(
				"so does attaching it to C",
				"cone_context_on(K, ν, «attached»)",
				By(
					valuation,
					context,
					probe,
					argument,
					ProbeAttachExtension.At(K, ν, X, I, C, F, f),
					cone_context.ConeExtensionDef))
			tapLastContext := a.Have(
				"and then tapping g, read on the old part, at b",
				"cone_context_on(K, ν, «tapLast»)",
				By(
					isField,
					attachedContext,
					plane,
					cone_tap.ConeTapContext.At(
						K,
						ν,
						attached,
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). g(«old»(x))"),
						b),
					cone_context.ConeExtensionDef))
			a.Show(
				"moving the tap's leg past the probe's legs, each leg keeping its site, keeps the cone value",
				By(
					functional,
					tapFirstContext,
					tapLastContext,
					GroupPremises(probe, argument, At(sideBySide, K, ν, X, I, C, F, f, g, b)),
					GroupPremises(valuation, context, probe, argument, At(blocks, K, ν, X, I, C, F, f, g, b)),
					At(
						cone_restriction.ConeSwapAfterValue,
						K,
						ν,
						p,
						a.TermAs[ConeContext[A]]("«tapFirst»"),
						a.TermAs[ConeContext[A]]("«tapLast»"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). C.body(«old»(x))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). «word»(«old»(x))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
							"λx:(num → num). F.context.body(«probe assignment»(x))"),
						a.TermAs[Fun2[Nat, Nat, Real]]("C.site"),
						a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. b"),
						a.TermAs[Fun2[Nat, Nat, Real]]("F.context.site"),
						a.TermAs[Nat]("C.legs"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("F.context.legs"))))
		})
	}),
})}
