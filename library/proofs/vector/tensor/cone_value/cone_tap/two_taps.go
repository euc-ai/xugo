// two_taps.go — two taps added to a context in either order give one cone value.
//
// The taps of two contexts set side by side may be gathered after both.
//
// Two taps at one site are one tap of a value that tells apart the assignments the two values tell
// apart.

package cone_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTapsCommute — a tap of f at a followed by a tap of g at b gives the cone value of the two taps
// taken in the other order. Both are contexts on the variables of C (ConeTapStructure, twice), a tap
// adding a leg and no variable (ConeTapFields), so a tap's labels are those of its value on the
// assignments of C;
// at an assignment the body of each is C's body beside the two taps' words, f's word before g's in
// the one and after it in the other. Moving the last word past the other, each leg keeping its
// site, keeps the cone value (cone_restriction.ConeSwapAfterValue).
var ConeTapsCommute = coneTapsCommuteThm{family.Add(registry.ProofEntry{
	Name:    "ConeTapsCommute",
	Key:     "prop_f11282dfc0c3f7e2",
	Reading: "Two taps added to a context in either order give one cone value.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀f g:((num → num) → num). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
		},
		Conclusion: "cone_value(K, p, «gAfter») = cone_value(K, p, «fAfter»)",
		Abbrev: Abbrev{
			// C tapped with f at a and then with g at b, and the two taps in the other order.
			{Name: "gAfter", Text: "cone_tap(K, cone_tap(K, C, f, a), g, b)"},
			{Name: "fAfter", Text: "cone_tap(K, cone_tap(K, C, g, b), f, a)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		f, g *Arrow[Fun[Nat, Nat], Nat],
		a, b *Arrow[Nat, Real],
		functional, context, aPlane, bPlane Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		tappedOnce := arg.Have(
			"C with f tapped at a and C with g tapped at b are contexts",
			"cone_context_on(K, ν, cone_tap(K, C, f, a)) ∧ cone_context_on(K, ν, cone_tap(K, C, g, b))",
			By(
				isField,
				context,
				aPlane,
				bPlane,
				ConeTapStructure.At(K, ν, C, f, a),
				ConeTapStructure.At(K, ν, C, g, b)))
		tappedTwice := arg.Have(
			"and so are both contexts tapped twice",
			"cone_context_on(K, ν, «gAfter») ∧ cone_context_on(K, ν, «fAfter»)",
			By(
				isField,
				tappedOnce,
				aPlane,
				bPlane,
				ConeTapStructure.At(K, ν, arg.TermAs[ConeContext[A]]("cone_tap(K, C, f, a)"), g, b),
				ConeTapStructure.At(K, ν, arg.TermAs[ConeContext[A]]("cone_tap(K, C, g, b)"), f, a)))
		fTap := TapFieldClauses(arg, At(ConeTapFields, K, C, f, a))
		gTap := TapFieldClauses(arg, At(ConeTapFields, K, C, g, b))
		gLast := TapFieldClauses(
			arg, At(ConeTapFields, K, arg.TermAs[ConeContext[A]]("cone_tap(K, C, f, a)"), g, b))
		fLast := TapFieldClauses(
			arg, At(ConeTapFields, K, arg.TermAs[ConeContext[A]]("cone_tap(K, C, g, b)"), f, a))
		variables := arg.Have(
			"a tap adds a leg and no variable, so both have the variables of C",
			"«fAfter».arity = «gAfter».arity ∧ "+
				"(∀i:num. "+
				"    i < «gAfter».arity ⇒ "+
				"    «fAfter».alphabet(i) = «gAfter».alphabet(i) ∧ «fAfter».sector(i) = «gAfter».sector(i))",
			By(
				fTap.Arity,
				fTap.Alphabets,
				fTap.Sectors,
				gTap.Arity,
				gTap.Alphabets,
				gTap.Sectors,
				gLast.Arity,
				gLast.Alphabets,
				gLast.Sectors,
				fLast.Arity,
				fLast.Alphabets,
				fLast.Sectors))
		legs := arg.Have(
			"both have the legs of C and two more, at a and at b in one order or the other",
			"«gAfter».legs = C.legs + 1 + 1 ∧ "+
				"«fAfter».legs = C.legs + 1 + 1 ∧ "+
				"(∀j:num. «gAfter».site(j) = COND(j < C.legs + 1, COND(j < C.legs, C.site(j), a), b)) ∧ "+
				"(∀j:num. «fAfter».site(j) = COND(j < C.legs + 1, COND(j < C.legs, C.site(j), b), a))",
			By(fTap.Legs, fTap.Sites, gTap.Legs, gTap.Sites, gLast.Legs, gLast.Sites, fLast.Legs, fLast.Sites))
		assignments := arg.Have(
			"and every context on the way has the assignments of C",
			"cone_assignments(cone_tap(K, C, f, a)) = cone_assignments(C) ∧ "+
				"cone_assignments(cone_tap(K, C, g, b)) = cone_assignments(C) ∧ "+
				"cone_assignments(«gAfter») = cone_assignments(C) ∧ "+
				"cone_assignments(«fAfter») = cone_assignments(C)",
			By(fTap.Assignments, gTap.Assignments, gLast.Assignments, fLast.Assignments))
		bodies := arg.Have(
			"so at an assignment their bodies are C's body beside "+
				"the two words, f's first in the one and g's in the other",
			"∀x:(num → num). "+
				"    «gAfter».body(x) = "+
				"    site_juxtapose(field_ring(K), "+
				"        C.legs + 1, "+
				"        site_juxtapose(field_ring(K), C.legs, C.body(x), «tapWord»(C, f, x)), "+
				"        «tapWord»(C, g, x)) ∧ "+
				"    «fAfter».body(x) = "+
				"    site_juxtapose(field_ring(K), "+
				"        C.legs + 1, "+
				"        site_juxtapose(field_ring(K), C.legs, C.body(x), «tapWord»(C, g, x)), "+
				"        «tapWord»(C, f, x))",
			By(assignments, fTap.Legs, fTap.Body, gTap.Legs, gTap.Body, gLast.Body, fLast.Body))
		coefficients := arg.Have(
			"the blocks' coefficients lie in K, the words' being one and zero",
			Statement{
				Binders:    "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(«gAfter»)"},
				Conclusion: "C.body(x).coeff(y) ∈ K.carrier ∧ " +
					"«tapWord»(C, f, x).coeff(y) ∈ K.carrier ∧ " +
					"«tapWord»(C, g, x).coeff(y) ∈ K.carrier",
			},
			By(
				isField,
				assignments,
				context,
				cone_context.ConeCoeffInField,
				site_tensor.SiteWordDef,
				site_tensor.SiteCoeffDef,
				comm_ring.OneIn.Read(ring),
				comm_ring.ZeroIn.Read(ring)))
		tapWords := arg.Have(
			"the word of a tap at an assignment of C is a tensor on its one leg that every truncation leaves",
			Statement{
				Binders:    "∀h:((num → num) → num). ∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(C)"},
				Conclusion: "site_tensor_on(field_ring(K), {j:num | j < 1}, «tapWord»(C, h, x)) ∧ " +
					"(∀N:num. site_truncate(field_ring(K), N, «tapWord»(C, h, x)) = «tapWord»(C, h, x))",
			},
			Derive(func(w *Argument) {
				h := w.FixAs[Fun[Fun[Nat, Nat], Nat]]("h")
				w.FixAs[Fun[Nat, Nat]]("x")
				assignment := w.Assume()
				w.Show(
					"the word of the tap of h",
					By(isField, context, assignment, At(ConeTapWord, K, ν, C, h)))
			}))
		onLegs := arg.Have(
			"each truncated block is a tensor on its legs",
			Statement{
				Binders:    "∀x:(num → num). ∀N:num.",
				Hypotheses: []string{"x ∈ cone_assignments(«gAfter»)"},
				Conclusion: "site_tensor_on(field_ring(K), " +
					"    {j:num | j < C.legs}, " +
					"    site_truncate(field_ring(K), N, C.body(x))) ∧ " +
					"site_tensor_on(field_ring(K), " +
					"    {j:num | j < 1}, " +
					"    site_truncate(field_ring(K), N, «tapWord»(C, f, x))) ∧ " +
					"site_tensor_on(field_ring(K), " +
					"    {j:num | j < 1}, " +
					"    site_truncate(field_ring(K), N, «tapWord»(C, g, x)))",
			},
			Derive(func(w *Argument) {
				x := w.FixAs[Fun[Nat, Nat]]("x")
				N := w.FixAs[Nat]("N")
				inTapped := w.Assume()
				w.Show(
					"C's by its context, each word being its own truncation",
					By(
						inTapped,
						assignments,
						context,
						tapWords.At(f, x),
						tapWords.At(g, x),
						cone_context.ConeTruncateOnLegs.At(K, ν, C, N, x)))
			}))
		formats := arg.Have(
			"and each block carries one format for all assignments",
			Statement{
				Binders:    "∀x y:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(«gAfter»)", "y ∈ cone_assignments(«gAfter»)"},
				Conclusion: "C.body(x).labels = C.body(y).labels ∧ " +
					"«tapWord»(C, f, x).labels = «tapWord»(C, f, y).labels ∧ " +
					"«tapWord»(C, g, x).labels = «tapWord»(C, g, y).labels",
			},
			By(
				assignments,
				cone_context.ConeOneFormat.Read(context),
				site_tensor.SiteWordDef,
				site_tensor.SiteLabelsDef))
		arg.Show(
			"moving g's word past f's, each leg keeping its site, keeps the cone value",
			By(
				functional,
				tappedTwice,
				variables,
				legs,
				bodies,
				coefficients,
				onLegs,
				formats,
				At(
					cone_restriction.ConeSwapAfterValue,
					K,
					ν,
					p,
					arg.TermAs[ConeContext[A]]("«gAfter»"),
					arg.TermAs[ConeContext[A]]("«fAfter»"),
					arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). C.body(x)"),
					arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«tapWord»(C, f)"),
					arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«tapWord»(C, g)"),
					arg.TermAs[Fun2[Nat, Nat, Real]]("C.site"),
					arg.TermAs[Fun2[Nat, Nat, Real]]("λj:num. a"),
					arg.TermAs[Fun2[Nat, Nat, Real]]("λj:num. b"),
					arg.TermAs[Nat]("C.legs"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("1"))))
	}),
})}

// ConeTapsGather — the product of P with a tap of g at b and Q with a tap of h at b has the cone
// value of the product of P and Q with the two taps after both legs' blocks, h's first: the tap
// of g is moved past Q's block. At an assignment the body of the first is P's body, g's word and
// the body of Q with its tap side by side; the body of the second is the same three blocks with
// g's word after Q's tapped block, the words of the gathered taps being the words of g and of h
// at the parts of the assignment and setting side by side regrouping (SiteJuxtaposeAssoc). Moving
// the word past the block after it, each leg keeping its site, keeps the cone value
// (cone_restriction.ConeSwapAfterValue).
var ConeTapsGather = coneTapsGatherThm{family.Add(registry.ProofEntry{
	Name: "ConeTapsGather",
	Key:  "prop_a84d86565df49e5f",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀P Q:cone_context(A). " +
			"∀g h:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, P)",
			"cone_context_on(K, ν, Q)",
			"b ∈ vec_plane",
		},
		Conclusion: "cone_value(K, p, «apart») = cone_value(K, p, «gathered»)",
		Abbrev: Abbrev{
			// The parts of an assignment of the product of P and Q, and the assignment two parts join to.
			{Name: "left", Text: "λx:(num → num). λi:num. COND(i < P.arity, x(i), 0)"},
			{Name: "right", Text: "λx:(num → num). λi:num. x(P.arity + i)"},
			{Name: "joined", Text: "λu v:(num → num). λi:num. COND(i < P.arity, u(i), v(i - P.arity))"},
			{Name: "apart", Text: "cone_product(K, cone_tap(K, P, g, b), cone_tap(K, Q, h, b))"},
			{Name: "inner", Text: "cone_tap(K, cone_product(K, P, Q), λx:(num → num). h(«right»(x)), b)"},
			{Name: "gathered", Text: "cone_tap(K, «inner», λx:(num → num). g(«left»(x)), b)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The labels of the values of c read along a map φ of a set S onto a set T are the labels of
		// its values on T.
		valuesAlong := ctx.Lemma(Statement{
			Binders: "∀S T:set(num → num). ∀φ:((num → num) → num → num). ∀c:((num → num) → num).",
			Hypotheses: []string{
				"∀y:(num → num). y ∈ S ⇒ φ(y) ∈ T",
				"∀u:(num → num). u ∈ T ⇒ ∃y:(num → num). y ∈ S ∧ φ(y) = u",
			},
			Conclusion: "{number_label(c(φ(y))) | y | y ∈ S} = {number_label(c(u)) | u | u ∈ T}",
		}, func(
			a *Argument,
			S, T *Expr[Set[Fun[Nat, Nat]]],
			φ *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
			c *Arrow[Fun[Nat, Nat], Nat],
			into, onto Fact,
		) {
			imageForm := a.Have(
				"the labels read along φ form the image of S",
				"{number_label(c(φ(y))) | y | y ∈ S} = image(λy:(num → num). number_label(c(φ(y))), S)",
				BySets())
			a.Show(
				"the two sets have the same members",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(d *Argument) {
					d.FixAs[Fun[Nat, Nat]]("w")
					d.Iff()
					d.Forward(
						"a label read along φ is the label of a value on T",
						func(e *Argument, along Fact) {
							y, read := e.ObtainAs[Fun[Nat, Nat]](
								"an element of S it is read at",
								"∃y:(num → num). y ∈ S ∧ w = number_label(c(φ(y)))",
								BySets(along))
							e.Show(
								"the value at its image under φ, in T",
								BySets(read, into.At(y)))
						})
					d.Backward(
						"the label of a value on T is read along φ at a preimage",
						func(e *Argument, onT Fact) {
							u, read := e.ObtainAs[Fun[Nat, Nat]](
								"an element of T it is read at",
								"∃u:(num → num). u ∈ T ∧ w = number_label(c(u))",
								BySets(onT))
							v, pre := e.ObtainAs[Fun[Nat, Nat]](
								"an element of S that φ sends to it",
								"∃v:(num → num). v ∈ S ∧ φ(v) = u",
								By(read, onto.At(u)))
							atPre := e.Have(
								"the label read along φ there is one of the labels",
								"number_label(c(φ(v))) ∈ {number_label(c(φ(y))) | y | y ∈ S}",
								By(
									pre,
									set_image.FunInImage.At(
										e.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λy:(num → num). number_label(c(φ(y)))"),
										S,
										v),
									imageForm))
							e.Show(
								"and it is the label of the value at u",
								By(Normalized, read, pre, atPre))
						})
				}))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			P, Q *Expr[ConeContext[A]],
			g, h *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			functional tensor_functional.TensorFunctionalFact[on.K],
			contextP, contextQ cone_context.ConeContextFact[on.K],
			inPlane Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			tapP := a.TermAs[ConeContext[A]]("cone_tap(K, P, g, b)")
			tapQ := a.TermAs[ConeContext[A]]("cone_tap(K, Q, h, b)")
			pq := a.TermAs[ConeContext[A]]("cone_product(K, P, Q)")
			inner := a.TermAs[ConeContext[A]]("«inner»")
			apart := a.TermAs[ConeContext[A]]("«apart»")
			gathered := a.TermAs[ConeContext[A]]("«gathered»")
			gAtFirst := a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λy:(num → num). g(«left»(y))")
			hAtSecond := a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λy:(num → num). h(«right»(y))")
			contexts := a.Conjuncts(
				a.Have(
					"taps and products of contexts are contexts",
					"cone_context_on(K, ν, cone_tap(K, P, g, b)) ∧ "+
						"cone_context_on(K, ν, cone_tap(K, Q, h, b)) ∧ "+
						"cone_context_on(K, ν, «apart») ∧ "+
						"cone_context_on(K, ν, cone_product(K, P, Q)) ∧ "+
						"cone_context_on(K, ν, «inner») ∧ "+
						"cone_context_on(K, ν, «gathered»)",
					By(
						valuation,
						isField,
						contextP,
						contextQ,
						inPlane,
						ConeTapStructure.At(K, ν, P, g, b),
						ConeTapStructure.At(K, ν, Q, h, b),
						At(cone_product.ConeProductContext, K, ν, tapP, tapQ),
						At(cone_product.ConeProductContext, K, ν, P, Q),
						ConeTapStructure.At(K, ν, pq, hAtSecond, b),
						ConeTapStructure.At(K, ν, inner, gAtFirst, b))),
				"P with g's tap is a context",
				"so is Q with h's tap",
				"so is their product",
				"so is the product of P and Q",
				"so is it with h's tap",
				"and with g's tap after that")
			tapQContext, apartContext, gatheredContext := contexts[1], contexts[2], contexts[5]
			variables := a.Have(
				"the gathered taps keep the variables and the assignments of the product",
				"«gathered».arity = «apart».arity ∧ "+
					"«gathered».alphabet = «apart».alphabet ∧ "+
					"«gathered».sector = «apart».sector ∧ "+
					"cone_assignments(«gathered») = cone_assignments(«apart»)",
				Simp(
					Fwd(ConeTapDef),
					Fwd(cone_product.ConeProductDef),
					Fwd(cone_context.ConeArityDef),
					Fwd(cone_context.ConeAlphabetDef),
					Fwd(cone_context.ConeSectorDef),
					Fwd(cone_context.ConeAssignmentsDef)),
				ByArith())
			parts := a.Have(
				"a tap keeps its context's variables and adds one leg, and a product adds the legs",
				"cone_tap(K, P, g, b).arity = P.arity ∧ "+
					"cone_tap(K, P, g, b).legs = P.legs + 1 ∧ "+
					"cone_assignments(cone_tap(K, P, g, b)) = cone_assignments(P) ∧ "+
					"cone_tap(K, Q, h, b).legs = Q.legs + 1 ∧ "+
					"cone_assignments(cone_tap(K, Q, h, b)) = cone_assignments(Q) ∧ "+
					"«inner».legs = P.legs + Q.legs + 1 ∧ "+
					"cone_assignments(«inner») = cone_assignments(cone_product(K, P, Q)) ∧ "+
					"cone_product(K, P, Q).legs = P.legs + Q.legs ∧ "+
					"cone_assignments(«apart») = cone_assignments(cone_product(K, P, Q))",
				Simp(
					Fwd(ConeTapDef),
					Fwd(cone_product.ConeProductDef),
					Fwd(cone_context.ConeArityDef),
					Fwd(cone_context.ConeAlphabetDef),
					Fwd(cone_context.ConeLegsDef),
					Fwd(cone_context.ConeAssignmentsDef)),
				ByArith())
			legs := a.Have(
				"apart, P's legs come first, g's tap next and Q's tapped legs last; gathered, g's tap comes last",
				"«apart».legs = P.legs + 1 + (Q.legs + 1) ∧ "+
					"«gathered».legs = P.legs + (Q.legs + 1) + 1 ∧ "+
					"(∀j:num. "+
					"    «apart».site(j) = "+
					"    COND(j < P.legs + 1, "+
					"        COND(j < P.legs, P.site(j), b), "+
					"        cone_tap(K, Q, h, b).site(j - (P.legs + 1)))) ∧ "+
					"(∀j:num. "+
					"    «gathered».site(j) = "+
					"    COND(j < P.legs + (Q.legs + 1), "+
					"        COND(j < P.legs, P.site(j), cone_tap(K, Q, h, b).site(j - P.legs)), "+
					"        b))",
				SplitConjAll(
					Case(
						"the legs of P, g's tap, and the legs of Q with h's tap",
						Simp(Fwd(ConeTapDef), Fwd(cone_product.ConeProductDef), Fwd(cone_context.ConeLegsDef)),
						ByArith()),
					Case(
						"the same legs, g's tap last",
						Simp(Fwd(ConeTapDef), Fwd(cone_product.ConeProductDef), Fwd(cone_context.ConeLegsDef)),
						ByArith()),
					Case(
						"P's sites, b, then Q's tapped sites",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Show(
								"the product reads its first factor's sites, P's and then b, before its second's",
								Simp(
									Fwd(ConeTapDef),
									Fwd(cone_product.ConeProductDef),
									Fwd(cone_context.ConeSiteDef),
									Fwd(cone_context.ConeLegsDef)),
								ByArith())
						})),
					Case(
						"P's sites, Q's tapped sites, then b",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Show(
								"the taps of the product stand after its legs, h's first",
								Simp(
									Fwd(ConeTapDef),
									Fwd(cone_product.ConeProductDef),
									Fwd(cone_context.ConeSiteDef),
									Fwd(cone_context.ConeLegsDef)),
								Funext(),
								ByArith())
						}))))
			split := a.Have(
				"an assignment of the product of P and Q has its parts in P and in Q",
				Statement{
					Binders:    "∀y:(num → num).",
					Hypotheses: []string{"y ∈ cone_assignments(cone_product(K, P, Q))"},
					Conclusion: "«left»(y) ∈ cone_assignments(P) ∧ «right»(y) ∈ cone_assignments(Q)",
				},
				By(At(cone_product.ConeProductAssignmentParts, K, P, Q)))
			join := a.Have(
				"and two assignments of P and of Q join to one of the product with those parts",
				Statement{
					Binders:    "∀u v:(num → num).",
					Hypotheses: []string{"u ∈ cone_assignments(P)", "v ∈ cone_assignments(Q)"},
					Conclusion: "«joined»(u, v) ∈ cone_assignments(cone_product(K, P, Q)) ∧ " +
						"«left»(«joined»(u, v)) = u ∧ " +
						"«right»(«joined»(u, v)) = v",
				},
				By(At(cone_product.ConeProductAssignmentJoin, K, P, Q)))
			someP := a.Have(
				"P has an assignment",
				"∃u:(num → num). u ∈ cone_assignments(P)",
				BySets(cone_context.ConeAssignmentsFinite.Read(contextP)))
			someQ := a.Have(
				"so has Q",
				"∃v:(num → num). v ∈ cone_assignments(Q)",
				BySets(cone_context.ConeAssignmentsFinite.Read(contextQ)))
			product := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(cone_product(K, P, Q))")
			firstParts := a.Have(
				"the first part maps the assignments of the product onto those of P",
				"(∀y:(num → num). "+
					"    y ∈ cone_assignments(cone_product(K, P, Q)) ⇒ «left»(y) ∈ cone_assignments(P)) ∧ "+
					"(∀u:(num → num). "+
					"    u ∈ cone_assignments(P) ⇒ "+
					"    ∃y:(num → num). y ∈ cone_assignments(cone_product(K, P, Q)) ∧ «left»(y) = u)",
				SplitConj(
					Case(
						"an assignment of the product has its first part in P",
						By(split)),
					Case(
						"an assignment of P is the first part of its join with an assignment of Q",
						Derive(func(d *Argument) {
							u := d.FixAs[Fun[Nat, Nat]]("u")
							inP := d.Assume()
							v, inQ := d.Unpack(someQ, "v")
							d.Take(d.TermAs[Fun[Nat, Nat]]("«joined»(u, v)"))
							d.Show(
								"the join is an assignment of the product with u for first part",
								By(inP, inQ, join.At(u, v)))
						}))))
			firstValues := a.Have(
				"the values of g at the first parts of the product's assignments are its values on P",
				"{number_label(g(«left»(y))) | y | y ∈ cone_assignments(cone_product(K, P, Q))} = "+
					"{number_label(g(y)) | y | y ∈ cone_assignments(P)}",
				By(
					firstParts,
					At(
						valuesAlong,
						product,
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(P)"),
						a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«left»"),
						g)))
			secondParts := a.Have(
				"and the second part maps them onto those of Q",
				"(∀y:(num → num). "+
					"    y ∈ cone_assignments(cone_product(K, P, Q)) ⇒ «right»(y) ∈ cone_assignments(Q)) ∧ "+
					"(∀v:(num → num). "+
					"    v ∈ cone_assignments(Q) ⇒ "+
					"    ∃y:(num → num). y ∈ cone_assignments(cone_product(K, P, Q)) ∧ «right»(y) = v)",
				SplitConj(
					Case(
						"an assignment of the product has its second part in Q",
						By(split)),
					Case(
						"an assignment of Q is the second part of the join of an assignment of P with it",
						Derive(func(d *Argument) {
							v := d.FixAs[Fun[Nat, Nat]]("v")
							inQ := d.Assume()
							u, inP := d.Unpack(someP, "u")
							d.Take(d.TermAs[Fun[Nat, Nat]]("«joined»(u, v)"))
							d.Show(
								"the join is an assignment of the product with v for second part",
								By(inP, inQ, join.At(u, v)))
						}))))
			secondValues := a.Have(
				"so the values of h at the second parts are its values on Q",
				"{number_label(h(«right»(y))) | y | y ∈ cone_assignments(cone_product(K, P, Q))} = "+
					"{number_label(h(y)) | y | y ∈ cone_assignments(Q)}",
				By(
					secondParts,
					At(
						valuesAlong,
						product,
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(Q)"),
						a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«right»"),
						h)))
			words := a.Have(
				"a tap's word has its coefficients one and zero, in K",
				"∀X:cone_context(A). ∀f:((num → num) → num). ∀u:(num → num). ∀y:(num → num → num). "+
					"    «tapWord»(X, f, u).coeff(y) ∈ K.carrier",
				By(
					site_tensor.SiteWordDef,
					site_tensor.SiteCoeffDef,
					field.FieldRingDef,
					comm_ring.OneIn.Read(ring),
					comm_ring.ZeroIn.Read(ring)))
			sides := a.Have(
				"an assignment of the apart taps has its parts in P and in Q",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«apart»)"},
					Conclusion: "«left»(x) ∈ cone_assignments(P) ∧ «right»(x) ∈ cone_assignments(Q)",
				},
				By(parts, split))
			bodies := a.Have(
				"at an assignment both bodies are P's body, g's word and Q's "+
					"tapped body side by side, the word second apart and last gathered",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«apart»)"},
					Conclusion: "«apart».body(x) = " +
						"site_juxtapose(field_ring(K), " +
						"    P.legs + 1, " +
						"    site_juxtapose(field_ring(K), P.legs, P.body(«left»(x)), «tapWord»(P, g, «left»(x))), " +
						"    cone_tap(K, Q, h, b).body(«right»(x))) ∧ " +
						"«gathered».body(x) = " +
						"site_juxtapose(field_ring(K), " +
						"    P.legs + (Q.legs + 1), " +
						"    site_juxtapose(field_ring(K), " +
						"        P.legs, " +
						"        P.body(«left»(x)), " +
						"        cone_tap(K, Q, h, b).body(«right»(x))), " +
						"    «tapWord»(P, g, «left»(x)))",
				},
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]("x")
					inApart := d.Assume()
					first := d.TermAs[Fun[Nat, Nat]]("«left»(x)")
					second := d.TermAs[Fun[Nat, Nat]]("«right»(x)")
					apartBody := d.Have(
						"the product sets the bodies of its factors side "+
							"by side, and P's tap sets g's word beside P's body",
						"«apart».body(x) = "+
							"site_juxtapose(field_ring(K), "+
							"    P.legs + 1, "+
							"    site_juxtapose(field_ring(K), P.legs, P.body(«left»(x)), «tapWord»(P, g, «left»(x))), "+
							"    cone_tap(K, Q, h, b).body(«right»(x)))",
						Simp(
							Fwd(cone_product.ConeProductDef),
							Fwd(ConeTapDef),
							Fwd(cone_context.ConeBodyDef),
							Fwd(cone_context.ConeLegsDef),
							Fwd(cone_context.ConeArityDef)),
						Basic())
					unfolded := d.Have(
						"the gathered body is the product's body, P's beside "+
							"Q's, then the word of h's tap, then that of g's",
						"«gathered».body(x) = "+
							"site_juxtapose(field_ring(K), "+
							"    P.legs + Q.legs + 1, "+
							"    site_juxtapose(field_ring(K), "+
							"        P.legs + Q.legs, "+
							"        site_juxtapose(field_ring(K), P.legs, P.body(«left»(x)), Q.body(«right»(x))), "+
							"        «tapWord»(cone_product(K, P, Q), λy:(num → num). h(«right»(y)), x)), "+
							"    «tapWord»(«inner», λy:(num → num). g(«left»(y)), x))",
						Simp(
							Fwd(ConeTapDef),
							Fwd(cone_product.ConeProductDef),
							Fwd(cone_context.ConeBodyDef),
							Fwd(cone_context.ConeLegsDef),
							Fwd(cone_context.ConeArityDef)),
						Basic())
					firstWord := d.Have(
						"g's gathered tap sets the word of g's value at the first part",
						"«tapWord»(«inner», λy:(num → num). g(«left»(y)), x) = «tapWord»(P, g, «left»(x))",
						By(parts, firstValues))
					secondWord := d.Have(
						"and h's sets the word of h's value at the second part",
						"«tapWord»(cone_product(K, P, Q), λy:(num → num). h(«right»(y)), x) = «tapWord»(Q, h, «right»(x))",
						By(secondValues))
					tappedQ := d.Have(
						"Q's tapped body is Q's body beside h's word",
						"cone_tap(K, Q, h, b).body(«right»(x)) = "+
							"site_juxtapose(field_ring(K), Q.legs, Q.body(«right»(x)), «tapWord»(Q, h, «right»(x)))",
						By(At(ConeTapFields, K, Q, h, b)))
					inField := d.Have(
						"the bodies and h's word have their coefficients in K",
						"∀y:(num → num → num). "+
							"    P.body(«left»(x)).coeff(y) ∈ K.carrier ∧ "+
							"    Q.body(«right»(x)).coeff(y) ∈ K.carrier ∧ "+
							"    «tapWord»(Q, h, «right»(x)).coeff(y) ∈ K.carrier",
						By(
							inApart,
							sides.At(x),
							isField,
							contextP,
							contextQ,
							words,
							At(cone_context.ConeCoeffInField, K, ν, P, first),
							At(cone_context.ConeCoeffInField, K, ν, Q, second)))
					regrouped := d.Have(
						"Q's body and h's word regroup with P's body before them",
						"site_juxtapose(field_ring(K), "+
							"    P.legs + Q.legs, "+
							"    site_juxtapose(field_ring(K), P.legs, P.body(«left»(x)), Q.body(«right»(x))), "+
							"    «tapWord»(Q, h, «right»(x))) = "+
							"site_juxtapose(field_ring(K), P.legs, P.body(«left»(x)), cone_tap(K, Q, h, b).body(«right»(x)))",
						tappedQ.Rw(),
						By(
							inField,
							isField,
							tensor_family.SiteJuxtaposeAssoc.Read(field.RingOn.Read(isField)).At(
								d.TermAs[Nat]("P.legs"),
								d.TermAs[Nat]("Q.legs"),
								d.TermAs[SiteTensor[A, Nat]]("P.body(«left»(x))"),
								d.TermAs[SiteTensor[A, Nat]]("Q.body(«right»(x))"),
								d.TermAs[SiteTensor[A, Nat]]("«tapWord»(Q, h, «right»(x))"))))
					count := d.Have(
						"the legs before g's gathered tap are P's, then Q's and h's tap",
						"P.legs + Q.legs + 1 = P.legs + (Q.legs + 1)",
						ByArith())
					gatheredBody := d.Have(
						"so the gathered body is P's body, Q's tapped body and then g's word",
						"«gathered».body(x) = "+
							"site_juxtapose(field_ring(K), "+
							"    P.legs + (Q.legs + 1), "+
							"    site_juxtapose(field_ring(K), "+
							"        P.legs, "+
							"        P.body(«left»(x)), "+
							"        cone_tap(K, Q, h, b).body(«right»(x))), "+
							"    «tapWord»(P, g, «left»(x)))",
						By(unfolded, firstWord, secondWord, regrouped, count))
					d.Show(
						"the two bodies as three blocks each",
						By(apartBody, gatheredBody))
				}))
			coefficients := a.Have(
				"the three blocks have their coefficients in K",
				Statement{
					Binders:    "∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«apart»)"},
					Conclusion: "P.body(«left»(x)).coeff(y) ∈ K.carrier ∧ " +
						"«tapWord»(P, g, «left»(x)).coeff(y) ∈ K.carrier ∧ " +
						"cone_tap(K, Q, h, b).body(«right»(x)).coeff(y) ∈ K.carrier",
				},
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]("x")
					y := d.FixAs[Fun2[Nat, Nat, Nat]]("y")
					inApart := d.Assume()
					d.Show(
						"the bodies by their contexts, the word's being one and zero",
						By(
							inApart,
							sides.At(x),
							parts,
							isField,
							contextP,
							tapQContext,
							words,
							At(cone_context.ConeCoeffInField, K, ν, P, d.TermAs[Fun[Nat, Nat]]("«left»(x)"), y),
							At(cone_context.ConeCoeffInField, K, ν, tapQ, d.TermAs[Fun[Nat, Nat]]("«right»(x)"), y)))
				}))
			gWord := a.Have(
				"g's word at an assignment of P is a tensor on its one leg that every truncation leaves",
				Statement{
					Binders:    "∀u:(num → num).",
					Hypotheses: []string{"u ∈ cone_assignments(P)"},
					Conclusion: "site_tensor_on(field_ring(K), {j:num | j < 1}, «tapWord»(P, g, u)) ∧ " +
						"(∀N:num. site_truncate(field_ring(K), N, «tapWord»(P, g, u)) = «tapWord»(P, g, u))",
				},
				Derive(func(d *Argument) {
					d.FixAs[Fun[Nat, Nat]]("u")
					inP := d.Assume()
					d.Show(
						"the word of the tap of g on P",
						By(isField, contextP, inP, At(ConeTapWord, K, ν, P, g)))
				}))
			onLegs := a.Have(
				"each truncated block is a tensor on its legs",
				Statement{
					Binders:    "∀x:(num → num). ∀N:num.",
					Hypotheses: []string{"x ∈ cone_assignments(«apart»)"},
					Conclusion: "site_tensor_on(field_ring(K), " +
						"    {j:num | j < P.legs}, " +
						"    site_truncate(field_ring(K), N, P.body(«left»(x)))) ∧ " +
						"site_tensor_on(field_ring(K), " +
						"    {j:num | j < 1}, " +
						"    site_truncate(field_ring(K), N, «tapWord»(P, g, «left»(x)))) ∧ " +
						"site_tensor_on(field_ring(K), " +
						"    {j:num | j < Q.legs + 1}, " +
						"    site_truncate(field_ring(K), N, cone_tap(K, Q, h, b).body(«right»(x))))",
				},
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]("x")
					N := d.FixAs[Nat]("N")
					inApart := d.Assume()
					first := d.TermAs[Fun[Nat, Nat]]("«left»(x)")
					second := d.TermAs[Fun[Nat, Nat]]("«right»(x)")
					d.Show(
						"the bodies by their contexts, the word being its own truncation",
						By(
							inApart,
							sides.At(x),
							parts,
							contextP,
							tapQContext,
							gWord.At(first),
							cone_context.ConeTruncateOnLegs.At(K, ν, P, N, first),
							cone_context.ConeTruncateOnLegs.At(K, ν, tapQ, N, second)))
				}))
			formats := a.Have(
				"and each block carries one format for all assignments",
				Statement{
					Binders:    "∀x y:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«apart»)", "y ∈ cone_assignments(«apart»)"},
					Conclusion: "P.body(«left»(x)).labels = P.body(«left»(y)).labels ∧ " +
						"«tapWord»(P, g, «left»(x)).labels = «tapWord»(P, g, «left»(y)).labels ∧ " +
						"cone_tap(K, Q, h, b).body(«right»(x)).labels = cone_tap(K, Q, h, b).body(«right»(y)).labels",
				},
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]("x")
					y := d.FixAs[Fun[Nat, Nat]]("y")
					both := d.Assume()
					d.Show(
						"a context has one format, and a word's format does not read the assignment",
						Simp(Fwd(site_tensor.SiteLabelsDef), Fwd(site_tensor.SiteWordDef)),
						By(
							both,
							sides.At(x),
							sides.At(y),
							parts,
							cone_context.ConeOneFormat.Read(contextP).At(
								d.TermAs[Fun[Nat, Nat]]("«left»(x)"),
								d.TermAs[Fun[Nat, Nat]]("«left»(y)")),
							cone_context.ConeOneFormat.Read(tapQContext).At(
								d.TermAs[Fun[Nat, Nat]]("«right»(x)"),
								d.TermAs[Fun[Nat, Nat]]("«right»(y)"))))
				}))
			a.Show(
				"moving g's word past Q's tapped block, each leg keeping its site, keeps the cone value",
				By(
					functional,
					apartContext,
					gatheredContext,
					variables,
					legs,
					bodies,
					coefficients,
					onLegs,
					formats,
					At(
						cone_restriction.ConeSwapAfterValue,
						K,
						ν,
						p,
						apart,
						gathered,
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). P.body(«left»(x))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). «tapWord»(P, g, «left»(x))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
							"λx:(num → num). cone_tap(K, Q, h, b).body(«right»(x))"),
						a.TermAs[Fun2[Nat, Nat, Real]]("P.site"),
						a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. b"),
						a.TermAs[Fun2[Nat, Nat, Real]]("cone_tap(K, Q, h, b).site"),
						a.TermAs[Nat]("P.legs"),
						a.TermAs[Nat]("1"),
						a.TermAs[Nat]("Q.legs + 1"))))
		})
	}),
})}

// ConeTapsMerge — a tap of g and then a tap of h at one site b have the cone value of one tap at b
// of a value H that tells apart exactly the assignments the pair of g and h tells apart. Past C's
// legs the two taps are the word of the pair of values on two legs at b, the tap of H the word of
// H's value on one, and at every assignment each value recovers the other; so one relabeling at b
// carries each word to the other, a restriction through truncations both ways
// (TruncationRestrictionRelabel), which C's body set before them keeps
// (truncation_restriction.TruncationRestrictionLeftFactor), and the cone values bound each other (cone_restriction.ConeValueRestriction).
var ConeTapsMerge = coneTapsMergeThm{family.Add(registry.ProofEntry{
	Name: "ConeTapsMerge",
	Key:  "prop_75d36ec28435d893",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀g h H:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ⇒ (H(x) = H(y) ⇔ g(x) = g(y) ∧ h(x) = h(y))",
		},
		Conclusion: "cone_value(K, p, «twice») = cone_value(K, p, «once»)",
		Abbrev: Abbrev{
			{Name: "twice", Text: "cone_tap(K, cone_tap(K, C, g, b), h, b)"},
			{Name: "once", Text: "cone_tap(K, C, H, b)"},
			// The letter a tap of the value c sets at x: the label of c(x) on its one leg, the empty label past it.
			{Name: "spelled", Text: "λc:((num → num) → num). λx:(num → num). λj:num. " +
				"    COND(j = 0, number_label(c(x)), λk:num. 0)"},
			// The two taps as one word on two legs.
			{Name: "pairLetters", Text: "λj:num. COND(j < 1, «tapLabels»(C, g, j), «tapLabels»(C, h, j - 1))"},
			{Name: "pairSpelled", Text: "λx:(num → num). λj:num. " +
				"    COND(j < 1, «spelled»(g, x, j), «spelled»(h, x, j - 1))"},
			{Name: "pair", Text: "λx:(num → num). site_word(field_ring(K), «pairLetters», «pairSpelled»(x))"},
			// The assignment a word of the pair, or of H, is read back to.
			{Name: "fromPair", Text: "λu:(num → num → num). inverse_on(cone_assignments(C), «pairSpelled», u)"},
			{Name: "fromH", Text: "λu:(num → num → num). inverse_on(cone_assignments(C), «spelled»(H), u)"},
			{Name: "sites", Text: "λj:num. COND(j < C.legs, C.site(j), b)"},
			{Name: "legSites", Text: "{b} ∪ image(C.site, {j:num | j < C.legs})"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The labels of the words: a tap of a value carries on its one leg the labels of the value at
		// the assignments, finitely many, and the empty label alone past it; the word of the two
		// values carries them on two legs.
		wordLetters := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀g h:((num → num) → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
			},
			Conclusion: "(∀c:((num → num) → num). ∀j:num. " +
				"    finite(«tapLabels»(C, c, j)) ∧ " +
				"    (1 ≤ j ⇒ «tapLabels»(C, c, j) = {λk:num. 0}) ∧ " +
				"    (∀e:(num → num). e ∈ cone_assignments(C) ⇒ «spelled»(c, e, j) ∈ «tapLabels»(C, c, j))) ∧ " +
				"(∀j:num. " +
				"    finite(«pairLetters»(j)) ∧ " +
				"    (2 ≤ j ⇒ «pairLetters»(j) = {λk:num. 0}) ∧ " +
				"    (∀e:(num → num). e ∈ cone_assignments(C) ⇒ «pairSpelled»(e, j) ∈ «pairLetters»(j)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			g, h *Arrow[Fun[Nat, Nat], Nat],
			isField, context Fact,
		) {
			values := a.Have(
				"a value takes finitely many labels on the assignments, these being finitely many",
				"∀c:((num → num) → num). finite({number_label(c(y)) | y | y ∈ cone_assignments(C)})",
				Derive(func(d *Argument) {
					c := d.FixAs[Fun[Fun[Nat, Nat], Nat]]("c")
					d.Show(
						"they are the labels of the tap of c on its leg",
						By(isField, context, At(ConeTapWord, K, ν, C, c)))
				}))
			letters := a.Have(
				"a tap's labels are finitely many, the empty label alone "+
					"past its leg, and hold its value at every assignment",
				"∀c:((num → num) → num). ∀j:num. "+
					"    finite(«tapLabels»(C, c, j)) ∧ "+
					"    (1 ≤ j ⇒ «tapLabels»(C, c, j) = {λk:num. 0}) ∧ "+
					"    (∀e:(num → num). e ∈ cone_assignments(C) ⇒ «spelled»(c, e, j) ∈ «tapLabels»(C, c, j))",
				Derive(func(d *Argument) {
					c := d.FixAs[Fun[Fun[Nat, Nat], Nat]]("c")
					d.FixAs[Nat]("j")
					d.Cases(d.TermAs[Bool]("j = 0"))
					d.When(
						"the tap's own leg carries the labels of the values",
						func(e *Argument, onLeg Fact) {
							e.Show(
								"finitely many, and each assignment's value among them",
								SplitConj(
									Case(
										"the values are finitely many, and 0 lies below 1",
										ByArith(Normalized, onLeg, values.At(c))),
									Case(
										"the value at an assignment is one of the values",
										Derive(func(f *Argument) {
											f.FixAs[Fun[Nat, Nat]]("e")
											inA := f.Assume()
											f.Show(
												"its own value",
												BySets(Normalized, onLeg, inA))
										}))))
						})
					d.Otherwise(
						"past it the tap carries the empty label alone",
						func(e *Argument, past Fact) {
							e.Show(
								"one label, which the zero word takes",
								By(past, finite_set.FiniteSing.At(e.TermAs[Fun[Nat, Nat]]("λk:num. 0")), set_basic.InSing))
						})
				}))
			pairLetters := a.Have(
				"so the word of the two values has finitely many labels, "+
					"the empty label alone past its two legs, and holds the pair",
				"∀j:num. "+
					"    finite(«pairLetters»(j)) ∧ "+
					"    (2 ≤ j ⇒ «pairLetters»(j) = {λk:num. 0}) ∧ "+
					"    (∀e:(num → num). e ∈ cone_assignments(C) ⇒ «pairSpelled»(e, j) ∈ «pairLetters»(j))",
				Derive(func(d *Argument) {
					j := d.FixAs[Nat]("j")
					d.Cases(d.TermAs[Bool]("j < 1"))
					d.When(
						"the first leg is g's tap",
						func(e *Argument, first Fact) {
							e.Show(
								"read at g",
								ByArith(Normalized, first, letters.At(g, j)))
						})
					d.Otherwise(
						"the second leg on is h's tap, shifted by one",
						func(e *Argument, second Fact) {
							e.Show(
								"read at h one leg back",
								ByArith(Normalized, second, letters.At(h, e.TermAs[Nat]("j - 1"))))
						})
				}))
			a.Show(
				"the labels of a tap's word and of the word of the two values",
				By(letters, pairLetters))
		})
		// The word of the pair of values and the word of H's value relabel to each other at b: at an
		// assignment the pair of values tells H's value and H's value tells the pair, so reading a
		// word back to an assignment that spells it and spelling the other word there is one map of
		// the labels each way.
		mutualRelabeling := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C:cone_context(A). " +
				"∀g h H:((num → num) → num). " +
				"∀b:(num → real).",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"cone_context_on(K, ν, C)",
				"∀x y:(num → num). " +
					"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ⇒ (H(x) = H(y) ⇔ g(x) = g(y) ∧ h(x) = h(y))",
			},
			Conclusion: "mutual_truncation_restriction(K, " +
				"    ν, " +
				"    {b}, " +
				"    cone_assignments(C), " +
				"    «tapWord»(C, H), " +
				"    λj:num. b, " +
				"    «pair», " +
				"    λj:num. b)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			g, h, H *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			isField, oneIntegral, context, coding Fact,
		) {
			assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
			lettersOf := a.Conjuncts(
				GroupPremises(isField, context, At(wordLetters, K, ν, C, g, h)),
				"a tap's labels are finitely many, the empty label alone "+
					"past its leg, and hold its value at every assignment",
				"and so are the labels of the word of the two values, the empty label alone past its two legs")
			letters, pairLetters := lettersOf[0], lettersOf[1]
			fromPair := a.Have(
				"the word of the pair at an assignment is read back to an assignment with H's value",
				"∀e:(num → num). e ∈ cone_assignments(C) ⇒ H(«fromPair»(«pairSpelled»(e))) = H(e)",
				Derive(func(d *Argument) {
					e := d.FixAs[Fun[Nat, Nat]]("e")
					inA := d.Assume()
					spelled := d.TermAs[Fun[Nat, Fun[Nat, Nat]]]("«pairSpelled»(e)")
					image := d.Have(
						"the word of the pair at e is the word of an assignment",
						"«pairSpelled»(e) ∈ image(«pairSpelled», cone_assignments(C))",
						BySets(inA))
					read := d.Have(
						"so it is read back to an assignment with the same word",
						"«fromPair»(«pairSpelled»(e)) ∈ cone_assignments(C) ∧ "+
							"«pairSpelled»(«fromPair»(«pairSpelled»(e))) = «pairSpelled»(e)",
						By(
							image,
							functions.InverseOnRight.At(
								assignments,
								d.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Fun[Nat, Nat]]]]("«pairSpelled»"),
								spelled),
							functions.InverseOnIn.At(
								assignments,
								d.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Fun[Nat, Nat]]]]("«pairSpelled»"),
								spelled)))
					legs := d.Have(
						"whose two legs carry the same labels",
						"«pairSpelled»(«fromPair»(«pairSpelled»(e)), 0) = «pairSpelled»(e, 0) ∧ "+
							"«pairSpelled»(«fromPair»(«pairSpelled»(e)), 1) = «pairSpelled»(e, 1)",
						By(read))
					same := d.Have(
						"so it has the values of g and h at e, a number's label telling the number",
						"g(«fromPair»(«pairSpelled»(e))) = g(e) ∧ h(«fromPair»(«pairSpelled»(e))) = h(e)",
						By(legs, site_tensor.NumberLabelInjective))
					d.Show(
						"and so H's value at e",
						By(coding.At(d.TermAs[Fun[Nat, Nat]]("«fromPair»(«pairSpelled»(e))"), e), inA, read, same))
				}))
			fromH := a.Have(
				"the word of H at an assignment is read back to an assignment with the values of g and h",
				Statement{
					Binders:    "∀e:(num → num).",
					Hypotheses: []string{"e ∈ cone_assignments(C)"},
					Conclusion: "«pairSpelled»(«fromH»(«spelled»(H, e))) = «pairSpelled»(e)",
				},
				Derive(func(d *Argument) {
					e := d.FixAs[Fun[Nat, Nat]]("e")
					inA := d.Assume()
					spelled := d.TermAs[Fun[Nat, Fun[Nat, Nat]]]("«spelled»(H, e)")
					image := d.Have(
						"the word of H at e is the word of an assignment",
						"«spelled»(H, e) ∈ image(«spelled»(H), cone_assignments(C))",
						BySets(inA))
					read := d.Have(
						"so it is read back to an assignment with the same value of H",
						"«fromH»(«spelled»(H, e)) ∈ cone_assignments(C) ∧ "+
							"«spelled»(H, «fromH»(«spelled»(H, e)), 0) = «spelled»(H, e, 0)",
						By(
							image,
							functions.InverseOnRight.At(
								assignments,
								d.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Fun[Nat, Nat]]]]("«spelled»(H)"),
								spelled),
							functions.InverseOnIn.At(
								assignments,
								d.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Fun[Nat, Nat]]]]("«spelled»(H)"),
								spelled)))
					same := d.Have(
						"which has the values of g and h at e, H telling them apart",
						"g(«fromH»(«spelled»(H, e))) = g(e) ∧ h(«fromH»(«spelled»(H, e))) = h(e)",
						By(
							coding.At(d.TermAs[Fun[Nat, Nat]]("«fromH»(«spelled»(H, e))"), e),
							inA,
							read,
							site_tensor.NumberLabelInjective))
					d.Show(
						"so the word of the pair there is the word at e",
						By(same))
				}))
			pastH := a.Have(
				"read as a word on two legs, the tap of H carries the empty label alone past them",
				"∀j:num. 2 ≤ j ⇒ «tapLabels»(C, H, j) = {λk:num. 0}",
				Derive(func(d *Argument) {
					j := d.FixAs[Nat]("j")
					far := d.Assume()
					d.Show(
						"past its one leg",
						ByArith(far, letters.At(H, j)))
				}))
			intoH := a.Have(
				"read back, the word of the pair lands on the word of H",
				"(∀e:(num → num). ∀j:num. "+
					"    e ∈ cone_assignments(C) ⇒ "+
					"    «spelled»(H, «fromPair»(«pairSpelled»(e)), j) ∈ «tapLabels»(C, H, j)) ∧ "+
					"(∀e:(num → num). "+
					"    e ∈ cone_assignments(C) ⇒ "+
					"    «tapWord»(C, H, e) = "+
					"    site_word(field_ring(K), «tapLabels»(C, H), «spelled»(H, «fromPair»(«pairSpelled»(e)))))",
				By(fromPair, letters))
			intoPair := a.Have(
				"and read back, the word of H lands on the word of the pair",
				"(∀e:(num → num). ∀j:num. "+
					"    e ∈ cone_assignments(C) ⇒ «pairSpelled»(«fromH»(«spelled»(H, e)), j) ∈ «pairLetters»(j)) ∧ "+
					"(∀e:(num → num). "+
					"    e ∈ cone_assignments(C) ⇒ "+
					"    «pair»(e) = site_word(field_ring(K), «pairLetters», «pairSpelled»(«fromH»(«spelled»(H, e)))))",
				By(fromH, pairLetters))
			atB := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("λj:num. b")
			pairWords := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«pair»")
			hWords := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«tapWord»(C, H)")
			a.Show(
				"so one relabeling at b carries either word to the other, a restriction through truncations",
				Simp(Fwd(truncation_restriction.MutualTruncationRestrictionDef)),
				SplitConj(
					Case(
						"the word of the pair relabels to the word of H",
						By(
							isField,
							oneIntegral,
							letters,
							pairLetters,
							pastH,
							intoH,
							At(
								truncation_restriction.TruncationRestrictionRelabel,
								K,
								ν,
								b,
								atB,
								a.TermAs[Nat]("2"),
								a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«pairLetters»"),
								a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«tapLabels»(C, H)"),
								assignments,
								a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Fun[Nat, Nat]]]]("«pairSpelled»"),
								a.TermAs[Fun[Fun[Nat, Fun[Nat, Nat]], Fun[Nat, Fun[Nat, Nat]]]](
									"λu:(num → num → num). «spelled»(H, «fromPair»(u))"),
								hWords,
								pairWords))),
					Case(
						"and the word of H relabels to the word of the pair",
						By(
							isField,
							oneIntegral,
							letters,
							pairLetters,
							pastH,
							intoPair,
							At(
								truncation_restriction.TruncationRestrictionRelabel,
								K,
								ν,
								b,
								atB,
								a.TermAs[Nat]("2"),
								a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«tapLabels»(C, H)"),
								a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«pairLetters»"),
								assignments,
								a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Fun[Nat, Nat]]]]("«spelled»(H)"),
								a.TermAs[Fun[Fun[Nat, Fun[Nat, Nat]], Fun[Nat, Fun[Nat, Nat]]]](
									"λu:(num → num → num). «pairSpelled»(«fromH»(u))"),
								pairWords,
								hWords)))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			g, h, H *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			functional tensor_functional.TensorFunctionalFact[on.K],
			context cone_context.ConeContextFact[on.K],
			inPlane, coding Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
			oneIntegral := a.Have(
				"one is integral, ν being the logarithm of an absolute value",
				"ν(K.one) ≤ &0",
				ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
			tapped := a.Have(
				"a context with a tap is a context",
				"cone_context_on(K, ν, cone_tap(K, C, g, b)) ∧ "+
					"cone_context_on(K, ν, «twice») ∧ "+
					"cone_context_on(K, ν, «once»)",
				By(
					isField,
					context,
					inPlane,
					ConeTapStructure.At(K, ν, C, g, b),
					ConeTapStructure.At(K, ν, a.TermAs[ConeContext[A]]("cone_tap(K, C, g, b)"), h, b),
					ConeTapStructure.At(K, ν, C, H, b)))
			contexts := a.Conjuncts(
				tapped,
				"C with the tap of g is a context",
				"so is C with both taps",
				"and so is C with the tap of H")
			twiceContext, onceContext := contexts[1], contexts[2]
			tapOfG := TapFieldClauses(a, At(ConeTapFields, K, C, g, b))
			tapOfBoth := TapFieldClauses(
				a, At(ConeTapFields, K, a.TermAs[ConeContext[A]]("cone_tap(K, C, g, b)"), h, b))
			tapOfH := TapFieldClauses(a, At(ConeTapFields, K, C, H, b))
			fields := a.Have(
				"the taps keep C's variables and assignments, and the tap of H stands its leg at b",
				"«twice».arity = C.arity ∧ "+
					"«once».arity = C.arity ∧ "+
					"«twice».alphabet = C.alphabet ∧ "+
					"«once».alphabet = C.alphabet ∧ "+
					"«twice».sector = C.sector ∧ "+
					"«once».sector = C.sector ∧ "+
					"«once».site = «sites» ∧ "+
					"cone_assignments(cone_tap(K, C, g, b)) = cone_assignments(C) ∧ "+
					"cone_assignments(«twice») = cone_assignments(C) ∧ "+
					"cone_assignments(«once») = cone_assignments(C)",
				By(
					tapOfG.Arity,
					tapOfG.Alphabets,
					tapOfG.Sectors,
					tapOfG.Assignments,
					tapOfBoth.Arity,
					tapOfBoth.Alphabets,
					tapOfBoth.Sectors,
					tapOfBoth.Assignments,
					tapOfH.Arity,
					tapOfH.Alphabets,
					tapOfH.Sectors,
					tapOfH.Sites,
					tapOfH.Assignments))
			wordLabels := a.Have(
				"a word carries its letters",
				"∀c:((num → num) → num). ∀u:(num → num). "+
					"    «tapWord»(C, c, u).labels = «tapLabels»(C, c) ∧ «pair»(u).labels = «pairLetters»",
				Derive(func(d *Argument) {
					d.FixAs[Fun[Fun[Nat, Nat], Nat]]("c")
					d.FixAs[Fun[Nat, Nat]]("u")
					d.Show(
						"the format of a word is the one it is built on",
						Simp(Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteLabelsDef)),
						SplitConj(
							Case(
								"for the word of a value",
								Refl()),
							Case(
								"and for the word of the pair",
								Refl())))
				}))
			words := a.Have(
				"a word has its coefficients one and zero in K, and "+
					"vanishes where a choice takes a label past its legs",
				"∀c:((num → num) → num). ∀u:(num → num). ∀y:(num → num → num). "+
					"    «tapWord»(C, c, u).coeff(y) ∈ K.carrier ∧ "+
					"    «pair»(u).coeff(y) ∈ K.carrier ∧ "+
					"    (∀j:num. 1 ≤ j ∧ y(j) ≠ (λk:num. 0) ⇒ «tapWord»(C, c, u).coeff(y) = K.zero) ∧ "+
					"    (∀j:num. 2 ≤ j ∧ y(j) ≠ (λk:num. 0) ⇒ «pair»(u).coeff(y) = K.zero)",
				Derive(func(d *Argument) {
					d.FixAs[Fun[Fun[Nat, Nat], Nat]]("c")
					d.FixAs[Fun[Nat, Nat]]("u")
					d.FixAs[Fun[Nat, Fun[Nat, Nat]]]("y")
					ones := d.Have(
						"one and zero lie in K",
						"K.one ∈ K.carrier ∧ K.zero ∈ K.carrier",
						By(comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring), field.FieldRingDef))
					d.Show(
						"a word is one at its choice and zero elsewhere",
						Simp(Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteCoeffDef), Fwd(field.FieldRingDef)),
						SplitConjAll(
							Case(
								"a coefficient of the word of a value is one or zero",
								By(ones)),
							Case(
								"so is a coefficient of the word of the pair",
								By(ones)),
							Case(
								"a choice with a label past the value's leg is not the word",
								Derive(func(e *Argument) {
									e.FixAs[Nat]("j")
									past := e.Assume()
									e.Cases(e.TermAs[Bool]("y = (λj:num. «spelled»(c, u, j))"))
									e.When(
										"the word takes the empty label there",
										func(f *Argument, atWord Fact) {
											f.Show(
												"which the choice does not",
												ByArith(Normalized, atWord, past))
										})
									e.Otherwise(
										"so its coefficient is zero",
										func(f *Argument, offWord Fact) {
											f.Show(
												"off the word",
												By(offWord))
										})
								})),
							Case(
								"a choice with a label past the pair's legs is not the word of the pair",
								Derive(func(e *Argument) {
									e.FixAs[Nat]("j")
									past := e.Assume()
									e.Cases(e.TermAs[Bool]("y = (λj:num. «pairSpelled»(u, j))"))
									e.When(
										"the word takes the empty label there",
										func(f *Argument, atWord Fact) {
											f.Show(
												"which the choice does not",
												ByArith(Normalized, atWord, past))
										})
									e.Otherwise(
										"so its coefficient is zero",
										func(f *Argument, offWord Fact) {
											f.Show(
												"off the word",
												By(offWord))
										})
								}))))
				}))
			twiceBody := a.Have(
				"at an assignment the two taps are C's body beside the word of the pair of values",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(C)"},
					Conclusion: "«twice».body(x) = site_juxtapose(field_ring(K), C.legs, C.body(x), «pair»(x))",
				},
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]("x")
					inA := d.Assume()
					nested := d.Have(
						"the tap of h is set after the tap of g",
						"«twice».body(x) = "+
							"site_juxtapose(field_ring(K), "+
							"    C.legs + 1, "+
							"    site_juxtapose(field_ring(K), C.legs, C.body(x), «tapWord»(C, g, x)), "+
							"    «tapWord»(C, h, x))",
						By(fields, tapOfG.Legs, tapOfG.Body, tapOfBoth.Body))
					inField := d.Have(
						"the body's coefficients and the words' lie in K",
						"∀y:(num → num → num). "+
							"    C.body(x).coeff(y) ∈ K.carrier ∧ "+
							"    «tapWord»(C, g, x).coeff(y) ∈ K.carrier ∧ "+
							"    «tapWord»(C, h, x).coeff(y) ∈ K.carrier",
						By(
							words.At(g, x),
							words.At(h, x),
							inA,
							isField,
							context,
							At(cone_context.ConeCoeffInField, K, ν, C, x)))
					regrouped := d.Have(
						"so setting side by side regroups",
						"«twice».body(x) = "+
							"site_juxtapose(field_ring(K), "+
							"    C.legs, "+
							"    C.body(x), "+
							"    site_juxtapose(field_ring(K), 1, «tapWord»(C, g, x), «tapWord»(C, h, x)))",
						By(
							nested,
							inField,
							isField,
							tensor_family.SiteJuxtaposeAssoc.Read(field.RingOn.Read(isField)).At(
								d.TermAs[Nat]("C.legs"),
								d.TermAs[Nat]("1"),
								d.TermAs[SiteTensor[A, Nat]]("C.body(x)"),
								d.TermAs[SiteTensor[A, Nat]]("«tapWord»(C, g, x)"),
								d.TermAs[SiteTensor[A, Nat]]("«tapWord»(C, h, x)"))))
					blank := d.Have(
						"past its one leg the word of g takes the empty label",
						"∀j:num. 1 ≤ j ⇒ «spelled»(g, x, j) = (λk:num. 0)",
						ByArith())
					joined := d.Have(
						"and the two words side by side are the word of the pair",
						"site_juxtapose(field_ring(K), 1, «tapWord»(C, g, x), «tapWord»(C, h, x)) = «pair»(x)",
						By(
							blank,
							ring,
							At(
								tensor_family.SiteJuxtaposeWords,
								d.TermAs[RingOps[A]]("field_ring(K)"),
								d.TermAs[Nat]("1"),
								d.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«tapLabels»(C, g)"),
								d.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«tapLabels»(C, h)"),
								d.TermAs[Fun[Nat, Fun[Nat, Nat]]]("«spelled»(g, x)"),
								d.TermAs[Fun[Nat, Fun[Nat, Nat]]]("«spelled»(h, x)"))))
					d.Show(
						"which is C's body beside the word of the pair",
						By(regrouped, joined))
				}))
			twicePlaced := a.Have(
				"the tap of h stands after the legs of C at their sites and the tap of g at b",
				"∀j:num. «twice».site(j) = COND(j < C.legs + 1, COND(j < C.legs, C.site(j), b), b)",
				By(tapOfG.Legs, tapOfG.Sites, tapOfBoth.Sites))
			twiceSites := a.Have(
				"so both taps stand past C's legs at b",
				"«twice».site = «sites»",
				Funext(),
				ByArith(twicePlaced))
			// The tap of H is C's body beside the word of H's value.
			onceBody := tapOfH.Body
			atB := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("λj:num. b")
			pairWords := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«pair»")
			hWords := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«tapWord»(C, H)")
			relabeled := a.Have(
				"so one relabeling at b carries either word to the other, a restriction through truncations",
				"mutual_truncation_restriction(K, "+
					"    ν, "+
					"    {b}, "+
					"    cone_assignments(C), "+
					"    «tapWord»(C, H), "+
					"    λj:num. b, "+
					"    «pair», "+
					"    λj:num. b)",
				By(isField, oneIntegral, context, coding, At(mutualRelabeling, K, ν, C, g, h, H, b)))
			legSites := a.TermAs[Set[Fun[Nat, Real]]]("«legSites»")
			legSitesInPlane := a.Have(
				"C's legs stand in the plane",
				"image(C.site, {j:num | j < C.legs}) ⊆ vec_plane",
				BySets(cone_context.ConeLegsInPlane.Read(context)))
			siteSet := a.Have(
				"b and the sites of C's legs are finitely many points of the plane",
				"finite(«legSites») ∧ "+
					"{b} ⊆ «legSites» ∧ "+
					"(∀j:num. j < C.legs ⇒ C.site(j) ∈ «legSites») ∧ "+
					"(∀j:num. j < 2 ⇒ b ∈ «legSites») ∧ "+
					"«legSites» ⊆ vec_plane",
				SplitConjAll(
					Case(
						"one point and the image of finitely many legs",
						By(
							finite_set.FiniteImage.At(
								a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
								a.TermAs[Set[Nat]]("{j:num | j < C.legs}")),
							num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("C.legs")),
							finite_set.FiniteUnion.At(
								a.TermAs[Set[Fun[Nat, Real]]]("{b}"),
								a.TermAs[Set[Fun[Nat, Real]]]("image(C.site, {j:num | j < C.legs})")),
							finite_set.FiniteSing.At(b))),
					Case(
						"b is one of them",
						BySets()),
					Case(
						"so is each leg's site",
						BySets()),
					Case(
						"b again, for each leg of the words",
						BySets()),
					Case(
						"all of them in the plane",
						By(
							inPlane,
							legSitesInPlane,
							set_order.UnionSubset.At(
								a.TermAs[Set[Fun[Nat, Real]]]("{b}"),
								a.TermAs[Set[Fun[Nat, Real]]]("image(C.site, {j:num | j < C.legs})"),
								a.TermAs[Set[Fun[Nat, Real]]]("vec_plane")),
							set_order.SingSubset))))
			bodyFormat := a.Have(
				"C's body has one format, and its coefficients lie in K",
				"(∀d e:(num → num). "+
					"    d ∈ cone_assignments(C) ∧ e ∈ cone_assignments(C) ⇒ C.body(d).labels = C.body(e).labels) ∧ "+
					"(∀e:(num → num). ∀y:(num → num → num). e ∈ cone_assignments(C) ⇒ C.body(e).coeff(y) ∈ K.carrier)",
				By(isField, context, cone_context.ConeOneFormat.Read(context), cone_context.ConeCoeffInField))
			formats := a.Have(
				"each word has one format on the assignments",
				"(∀d e:(num → num). "+
					"    d ∈ cone_assignments(C) ∧ e ∈ cone_assignments(C) ⇒ «pair»(d).labels = «pair»(e).labels) ∧ "+
					"(∀d e:(num → num). "+
					"    d ∈ cone_assignments(C) ∧ e ∈ cone_assignments(C) ⇒ "+
					"    «tapWord»(C, H, d).labels = «tapWord»(C, H, e).labels)",
				By(wordLabels))
			lettersOf := a.Conjuncts(
				GroupPremises(isField, context, At(wordLetters, K, ν, C, g, h)),
				"a tap's labels are finitely many, the empty label alone "+
					"past its leg, and hold its value at every assignment",
				"and so are the labels of the word of the two values, the empty label alone past its two legs")
			letters, pairLetters := lettersOf[0], lettersOf[1]
			pastLegs := a.Have(
				"past two legs both words carry the empty label alone",
				Statement{
					Binders:    "∀e:(num → num). ∀j:num.",
					Hypotheses: []string{"e ∈ cone_assignments(C) ∧ 2 ≤ j"},
					Conclusion: "«pair»(e).labels(j) = {λk:num. 0} ∧ «tapWord»(C, H, e).labels(j) = {λk:num. 0}",
				},
				Derive(func(d *Argument) {
					e := d.FixAs[Fun[Nat, Nat]]("e")
					j := d.FixAs[Nat]("j")
					far := d.Assume()
					d.Show(
						"by their letters",
						ByArith(far, wordLabels.At(H, e), pairLetters.At(j), letters.At(H, j)))
				}))
			inField := a.Have(
				"their coefficients lie in K",
				Statement{
					Binders:    "∀e:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{"e ∈ cone_assignments(C)"},
					Conclusion: "«pair»(e).coeff(y) ∈ K.carrier ∧ «tapWord»(C, H, e).coeff(y) ∈ K.carrier",
				},
				Derive(func(d *Argument) {
					e := d.FixAs[Fun[Nat, Nat]]("e")
					y := d.FixAs[Fun[Nat, Fun[Nat, Nat]]]("y")
					d.Assume()
					d.Show(
						"as for every word",
						By(words.At(H, e, y)))
				}))
			vanishing := a.Have(
				"and they vanish at a choice with a label past their two legs",
				Statement{
					Binders:    "∀e:(num → num). ∀y:(num → num → num). ∀j:num.",
					Hypotheses: []string{"e ∈ cone_assignments(C) ∧ 2 ≤ j ∧ y(j) ≠ (λk:num. 0)"},
					Conclusion: "«pair»(e).coeff(y) = K.zero ∧ «tapWord»(C, H, e).coeff(y) = K.zero",
				},
				Derive(func(d *Argument) {
					e := d.FixAs[Fun[Nat, Nat]]("e")
					y := d.FixAs[Fun[Nat, Fun[Nat, Nat]]]("y")
					d.FixAs[Nat]("j")
					far := d.Assume()
					d.Show(
						"past the legs of either word",
						ByArith(far, words.At(H, e, y)))
				}))
			swapped := a.Have(
				"the same, the word of H named first",
				"(∀e:(num → num). ∀j:num. "+
					"    e ∈ cone_assignments(C) ∧ 2 ≤ j ⇒ "+
					"    «tapWord»(C, H, e).labels(j) = {λk:num. 0} ∧ «pair»(e).labels(j) = {λk:num. 0}) ∧ "+
					"(∀e:(num → num). ∀y:(num → num → num). "+
					"    e ∈ cone_assignments(C) ⇒ "+
					"    «tapWord»(C, H, e).coeff(y) ∈ K.carrier ∧ «pair»(e).coeff(y) ∈ K.carrier) ∧ "+
					"(∀e:(num → num). ∀y:(num → num → num). ∀j:num. "+
					"    e ∈ cone_assignments(C) ∧ 2 ≤ j ∧ y(j) ≠ (λk:num. 0) ⇒ "+
					"    «tapWord»(C, H, e).coeff(y) = K.zero ∧ «pair»(e).coeff(y) = K.zero)",
				By(pastLegs, inField, vanishing))
			itself := a.Have(
				"the identity keeps the assignments of C",
				"∀e:(num → num). e ∈ cone_assignments(C) ⇒ e ∈ cone_assignments(C)",
				Basic())
			bodies := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). C.body(x)")
			identity := a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λx:(num → num). x")
			legs := a.TermAs[Nat]("C.legs")
			lifted := a.Have(
				"C's body set before the words keeps the restrictions",
				"mutual_truncation_restriction(K, "+
					"    ν, "+
					"    «legSites», "+
					"    cone_assignments(C), "+
					"    λx:(num → num). site_juxtapose(field_ring(K), C.legs, C.body(x), «tapWord»(C, H, x)), "+
					"    «sites», "+
					"    λx:(num → num). site_juxtapose(field_ring(K), C.legs, C.body(x), «pair»(x)), "+
					"    «sites»)",
				Simp(Fwd(truncation_restriction.MutualTruncationRestrictionDef)),
				SplitConj(
					Case(
						"from the words of the pair to those of H",
						By(
							isField,
							oneIntegral,
							relabeled,
							truncation_restriction.MutualTruncationRestrictionDef,
							bodyFormat,
							formats,
							pastLegs,
							inField,
							vanishing,
							swapped,
							itself,
							siteSet,
							At(
								truncation_restriction.TruncationRestrictionLeftFactor,
								K,
								ν,
								a.TermAs[Set[Fun[Nat, Real]]]("{b}"),
								legSites,
								assignments,
								assignments,
								pairWords,
								hWords,
								bodies,
								a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
								atB,
								identity,
								legs,
								a.TermAs[Nat]("2")))),
					Case(
						"and from the words of H to those of the pair",
						By(
							isField,
							oneIntegral,
							relabeled,
							truncation_restriction.MutualTruncationRestrictionDef,
							bodyFormat,
							formats,
							pastLegs,
							inField,
							vanishing,
							swapped,
							itself,
							siteSet,
							At(
								truncation_restriction.TruncationRestrictionLeftFactor,
								K,
								ν,
								a.TermAs[Set[Fun[Nat, Real]]]("{b}"),
								legSites,
								assignments,
								assignments,
								hWords,
								pairWords,
								bodies,
								a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
								atB,
								identity,
								legs,
								a.TermAs[Nat]("2"))))))
			twiceBodies := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«twice».body")
			onceBodies := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«once».body")
			withH := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
				"λx:(num → num). site_juxtapose(field_ring(K), C.legs, C.body(x), «tapWord»(C, H, x))")
			withPair := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
				"λx:(num → num). site_juxtapose(field_ring(K), C.legs, C.body(x), «pair»(x))")
			sites := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«sites»")
			restricted := a.Have(
				"so the bodies of the two contexts restrict to each other through truncations",
				"mutual_truncation_restriction(K, "+
					"    ν, "+
					"    «legSites», "+
					"    cone_assignments(C), "+
					"    «once».body, "+
					"    «sites», "+
					"    «twice».body, "+
					"    «sites»)",
				Simp(Fwd(truncation_restriction.MutualTruncationRestrictionDef)),
				SplitConj(
					Case(
						"the tap of H from both taps",
						By(
							lifted,
							truncation_restriction.MutualTruncationRestrictionDef,
							onceBody,
							twiceBody,
							At(
								truncation_restriction.TruncationRestrictionOnIndexSet,
								K,
								ν,
								legSites,
								assignments,
								withH,
								withPair,
								onceBodies,
								twiceBodies,
								sites,
								sites))),
					Case(
						"both taps from the tap of H",
						By(
							lifted,
							truncation_restriction.MutualTruncationRestrictionDef,
							onceBody,
							twiceBody,
							At(
								truncation_restriction.TruncationRestrictionOnIndexSet,
								K,
								ν,
								legSites,
								assignments,
								withPair,
								withH,
								twiceBodies,
								onceBodies,
								sites,
								sites)))))
			a.Show(
				"each cone value is at most the other",
				ByArith(
					functional,
					twiceContext,
					onceContext,
					fields,
					twiceSites,
					siteSet,
					restricted,
					truncation_restriction.MutualTruncationRestrictionDef,
					At(
						cone_restriction.ConeValueRestriction,
						K,
						ν,
						p,
						a.TermAs[ConeContext[A]]("«twice»"),
						a.TermAs[ConeContext[A]]("«once»"),
						legSites),
					At(
						cone_restriction.ConeValueRestriction,
						K,
						ν,
						p,
						a.TermAs[ConeContext[A]]("«once»"),
						a.TermAs[ConeContext[A]]("«twice»"),
						legSites)))
		})
	}),
})}
