// tap_monotone.go — one more tap does not lower the cone value: the old bodies are an integral
// restriction, through truncations, of the tapped ones.

package cone_tap

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTapSumRestriction — the bodies of a context are an integral restriction, through
// truncations, of the bodies of the context with one more tap. At an assignment x and a level n
// the tapped body truncated at n is the old one beside the word of f(x), whose one nonzero
// coefficient is one at the label of f(x); so summing the labels of the new leg C.legs, one map at
// that leg with every entry one, gives the old truncated body back, at every assignment at once:
// a simultaneous integral restriction of the truncated bodies on the legs of the tap. Grouping the
// legs at the tap's sites keeps it (simultaneous_restriction.SimultaneousRestrictionGroup), and the
// old body grouped at the tap's sites is the old body grouped at its own, its legs standing where
// they stood (index_placement.GroupCongruence).
var ConeTapSumRestriction = coneTapSumRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ConeTapSumRestriction",
	Key:  "prop_c322b41c3aa266e3",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
		},
		Conclusion: "truncation_restriction(K, " +
			"    ν, " +
			"    image(cone_tap(K, C, f, b).site, {j:num | j < cone_tap(K, C, f, b).legs}), " +
			"    cone_assignments(cone_tap(K, C, f, b)), " +
			"    λx:(num → num). C.body(x), " +
			"    C.site, " +
			"    λx:(num → num). cone_tap(K, C, f, b).body(x), " +
			"    cone_tap(K, C, f, b).site)",
		Abbrev: Abbrev{
			// The tapped body at z truncated at the level n of the lemma or the step that reads it.
			{Name: "tapCut", Text: "λz:(num → num). " +
				"    site_truncate(field_ring(K), n, cone_tap(K, C, f, b).body(z))"},
			// The map at the new leg C.legs that sums its labels: the empty label alone there, every
			// entry one.
			{Name: "summed", Text: "λz:(num → num). " +
				"    site_map(field_ring(K), C.legs, {λk:num. 0}, λv u:(num → num). K.one, «tapCut»(z))"},
			// y with the label u laid on the new leg.
			{Name: "laid", Text: "λy:(num → num → num). λu:(num → num). λt:num. COND(t = C.legs, u, y(t))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		truncatedTap := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C:cone_context(A). " +
				"∀f:((num → num) → num). " +
				"∀b:(num → real). " +
				"∀n:num. " +
				"∀x:(num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"x ∈ cone_assignments(C)",
			},
			Conclusion: "(∀j:num. " +
				"    «tapCut»(x).labels(j) = " +
				"    COND(j < C.legs, «truncated»(n, x).labels(j), «tapLabels»(C, f, j - C.legs))) ∧ " +
				"(∀y:(num → num → num). " +
				"    «tapCut»(x).coeff(y) = " +
				"    «truncated»(n, x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) * " +
				"    «tapWord»(C, f, x).coeff(λj:num. y(C.legs + j)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			n *Expr[Nat],
			x *Arrow[Nat, Nat],
			h Fact,
		) {
			beside := a.Have(
				"the truncated body of the tap is the truncated body of C beside the tap's word",
				"«tapCut»(x) = site_juxtapose(field_ring(K), C.legs, «truncated»(n, x), «tapWord»(C, f, x))",
				By(h, At(ConeTapTruncatedBody, K, ν, C, f, b, n, x)))
			a.Do(beside.Rw())
			a.Show(
				"read leg by leg and coefficient by coefficient",
				By(
					tensor_family.SiteJuxtaposeDef,
					site_tensor.SiteWordDef,
					site_tensor.SiteLabelsDef,
					site_tensor.SiteCoeffDef))
		})

		tapCoefficients := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C:cone_context(A). " +
				"∀f:((num → num) → num). " +
				"∀b:(num → real). " +
				"∀n:num. " +
				"∀x:(num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"x ∈ cone_assignments(C)",
			},
			Conclusion: "(∀t:(num → num → num). " +
				"    «truncated»(n, x).coeff(t) ≠ K.zero ⇒ " +
				"    «tapCut»(x).coeff(λj:num. COND(j = C.legs, number_label(f(x)), t(j))) = " +
				"    «truncated»(n, x).coeff(t)) ∧ " +
				"(∀y:(num → num → num). " +
				"    «tapCut»(x).coeff(y) ≠ K.zero ⇒ " +
				"    y(C.legs) = number_label(f(x)) ∧ " +
				"    «tapCut»(x).coeff(y) = «truncated»(n, x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			n *Expr[Nat],
			x *Arrow[Nat, Nat],
			h Fact,
		) {
			given := a.Conjuncts(
				h,
				"K is a field",
				"C is a context",
				"x is an assignment of C")
			isField, context, assignment := given[0], given[1], given[2]
			fieldRing := field.RingOn.Read(isField)
			F := a.TermAs[RingOps[A]]("field_ring(K)")
			legs := a.TermAs[Set[Nat]]("{j:num | j < C.legs}")
			truncated := a.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)")
			onLegs := cone_context.ConeTruncateOnLegs.At(K, ν, C, n, x)
			product := a.Have(
				"a coefficient of the truncated tap is the old truncated coefficient times the word's",
				"∀y:(num → num → num). "+
					"    «tapCut»(x).coeff(y) = "+
					"    «truncated»(n, x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) * "+
					"    «tapWord»(C, f, x).coeff(λj:num. y(C.legs + j))",
				By(h, At(truncatedTap, K, ν, C, f, b, n, x)))
			word := a.Have(
				"the word's coefficient is one at the word and zero elsewhere",
				"∀z:(num → num → num). "+
					"    «tapWord»(C, f, x).coeff(z) = "+
					"    COND(z = (λj:num. COND(j = 0, number_label(f(x)), λk:num. 0)), K.one, K.zero)",
				By(site_tensor.SiteWordDef, site_tensor.SiteCoeffDef))
			pastLegs := a.Have(
				"a nonzero coefficient of the truncated old body carries the empty label past the legs",
				"∀t:(num → num → num). "+
					"    «truncated»(n, x).coeff(t) ≠ K.zero ⇒ (∀j:num. ¬(j < C.legs) ⇒ t(j) = λk:num. 0)",
				Derive(func(c *Argument) {
					t := c.FixAs[Fun2[Nat, Nat, Nat]]("t")
					nonzero := c.Assume()
					j := c.FixAs[Nat]("j")
					past := c.Assume()
					nonzeroRing := c.Have(
						"the coefficient is not the zero of the field's ring",
						"«truncated»(n, x).coeff(t) ≠ field_ring(K).zero",
						By(nonzero, field.FieldRingDef.At(K), module_record.RingZeroDef))
					c.Show(
						"off the legs the truncated body has the empty label alone",
						BySets(
							past,
							nonzeroRing,
							assignment,
							context,
							onLegs,
							site_tensor.NonzeroAtLabels.At(F, legs, truncated, t, j),
							site_tensor.OnOutside.At(F, legs, truncated, j)))
				}))
			lifted := a.Have(
				"the old choice with f(x) on the new leg reads the old coefficient times one",
				Statement{
					Binders: "∀t:(num → num → num).",
					Hypotheses: []string{
						"«truncated»(n, x).coeff(t) ≠ K.zero",
					},
					Conclusion: "«tapCut»(x).coeff(λj:num. COND(j = C.legs, number_label(f(x)), t(j))) = " +
						"«truncated»(n, x).coeff(t)",
				},
				Derive(func(c *Argument) {
					t := c.FixAs[Fun2[Nat, Nat, Nat]]("t")
					nonzero := c.Assume()
					onOld := c.Have(
						"on the old legs the lifted choice is t, t being zero past them",
						"(λj:num. COND(j < C.legs, COND(j = C.legs, number_label(f(x)), t(j)), λk:num. 0)) = t",
						Derive(func(d *Argument) {
							pointwise := d.Have(
								"leg by leg",
								"∀j:num. COND(j < C.legs, COND(j = C.legs, number_label(f(x)), t(j)), λk:num. 0) = t(j)",
								Derive(func(e *Argument) {
									j := e.FixAs[Nat]("j")
									e.Cases(e.TermAs[Bool]("j < C.legs"))
									e.When(
										"an old leg",
										func(g *Argument, leg Fact) {
											g.Show(
												"keeps its label",
												ByArith(leg))
										})
									e.Otherwise(
										"past the legs",
										func(g *Argument, past Fact) {
											g.Show(
												"t carries the empty label",
												By(past, nonzero, pastLegs.At(t, j)))
										})
								}))
							d.Show(
								"so the two choices are one",
								By(pointwise))
						}))
					onNew := c.Have(
						"from the new leg on the lifted choice is the word of f(x)",
						"(λj:num. COND(C.legs + j = C.legs, number_label(f(x)), t(C.legs + j))) = "+
							"(λj:num. COND(j = 0, number_label(f(x)), λk:num. 0))",
						Derive(func(d *Argument) {
							pointwise := d.Have(
								"leg by leg",
								"∀j:num. "+
									"    COND(C.legs + j = C.legs, number_label(f(x)), t(C.legs + j)) = "+
									"    COND(j = 0, number_label(f(x)), λk:num. 0)",
								Derive(func(e *Argument) {
									e.FixAs[Nat]("j")
									e.Cases(e.TermAs[Bool]("j = 0"))
									e.When(
										"the new leg",
										func(g *Argument, first Fact) {
											g.Show(
												"carries f(x)",
												ByArith(first))
										})
									e.Otherwise(
										"past the new leg",
										func(g *Argument, later Fact) {
											g.Show(
												"t carries the empty label",
												ByArith(later, nonzero, pastLegs.At(t, g.TermAs[Nat]("C.legs + j"))))
										})
								}))
							d.Show(
								"so the two choices are one",
								By(pointwise))
						}))
					c.Show(
						"the word's coefficient is one there",
						By(
							product.At(c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j = C.legs, number_label(f(x)), t(j))")),
							word,
							onOld,
							onNew,
							assignment,
							context,
							ring.MulOneOn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(
								c.TermAs[A]("«truncated»(n, x).coeff(t)")),
							site_tensor.OnCoeffIn.Read(fieldRing).At(legs, truncated, t),
							onLegs))
				}))
			dropped := a.Have(
				"a nonzero coefficient of the truncated tap carries f(x) on the new leg and is the old one",
				Statement{
					Binders: "∀y:(num → num → num).",
					Hypotheses: []string{
						"«tapCut»(x).coeff(y) ≠ K.zero",
					},
					Conclusion: "y(C.legs) = number_label(f(x)) ∧ " +
						"«tapCut»(x).coeff(y) = «truncated»(n, x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0))",
				},
				Derive(func(c *Argument) {
					y := c.FixAs[Fun2[Nat, Nat, Nat]]("y")
					nonzero := c.Assume()
					old := c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(j), λk:num. 0)")
					reads := c.Have(
						"the word's coefficient is not zero, so y reads the word from the new leg on",
						"(λj:num. y(C.legs + j)) = (λj:num. COND(j = 0, number_label(f(x)), λk:num. 0))",
						By(
							nonzero,
							product.At(y),
							word.At(c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. y(C.legs + j)")),
							assignment,
							context,
							ring.MulRightZeroOn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(
								c.TermAs[A]("«truncated»(n, x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0))")),
							site_tensor.OnCoeffIn.Read(fieldRing).At(legs, truncated, old),
							onLegs))
					pointwise := c.Have(
						"leg by leg",
						"∀j:num. y(C.legs + j) = COND(j = 0, number_label(f(x)), λk:num. 0)",
						By(reads))
					newLeg := c.Have(
						"at the new leg itself, y carries f(x)",
						"y(C.legs) = number_label(f(x))",
						ByArith(pointwise.At(c.TermAs[Nat]("0"))))
					c.Show(
						"and the word's coefficient is one",
						By(
							newLeg,
							product.At(y),
							word.At(c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. y(C.legs + j)")),
							reads,
							assignment,
							context,
							ring.MulOneOn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(
								c.TermAs[A]("«truncated»(n, x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0))")),
							site_tensor.OnCoeffIn.Read(fieldRing).At(legs, truncated, old),
							onLegs))
				}))
			a.Show(
				"both readings of a coefficient of the tap",
				By(lifted, dropped))
		})

		sumOut := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C:cone_context(A). " +
				"∀f:((num → num) → num). " +
				"∀b:(num → real). " +
				"∀n:num. " +
				"∀x:(num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"x ∈ cone_assignments(C)",
			},
			Conclusion: "«truncated»(n, x) = «summed»(x)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			n *Expr[Nat],
			x *Arrow[Nat, Nat],
			isField, context, assignment Fact,
		) {
			ring := field.RingOn.Read(isField)
			F := a.TermAs[RingOps[A]]("field_ring(K)")
			legs := a.TermAs[Set[Nat]]("{j:num | j < C.legs}")
			truncated := a.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)")
			onLegs := a.Have(
				"the truncated old body is a tensor on the legs of C",
				"site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(n, x))",
				By(context, assignment, cone_context.ConeTruncateOnLegs.At(K, ν, C, n, x)))
			tapped := a.Conjuncts(
				GroupPremises(isField, context, assignment, At(truncatedTap, K, ν, C, f, b, n, x)),
				"the truncated tapped body carries the old labels on the old legs and the tap's past them",
				"and its coefficient is the old one at the cut choice times the word's")
			reads := a.Conjuncts(
				GroupPremises(isField, context, assignment, At(tapCoefficients, K, ν, C, f, b, n, x)),
				"a nonzero old coefficient is the tapped one with the label of f(x) laid on the new leg",
				"a nonzero tapped coefficient carries the label of f(x) "+
					"on the new leg and is the old one at the cut choice")
			off := a.Have(
				"from the new leg on the truncated old body has the empty label alone",
				"∀j:num. ¬(j < C.legs) ⇒ «truncated»(n, x).labels(j) = {λk:num. 0}",
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					past := c.Assume()
					c.Show(
						"a tensor on the legs of C",
						BySets(past, onLegs, site_tensor.OnOutside.At(F, legs, truncated, j)))
				}))
			sameOff := a.Have(
				"off the new leg the truncated tapped body carries the old labels",
				"∀t:num. t ≠ C.legs ⇒ «tapCut»(x).labels(t) = «truncated»(n, x).labels(t)",
				Derive(func(c *Argument) {
					t := c.FixAs[Nat]("t")
					apart := c.Assume()
					c.Cases(c.TermAs[Bool]("t < C.legs"))
					c.When(
						"an old leg keeps its labels",
						func(d *Argument, leg Fact) {
							d.Show(
								"the old ones",
								By(leg, tapped[0].At(t)))
						})
					c.Otherwise(
						"a leg past the new one carries the empty label alone in both",
						func(d *Argument, past Fact) {
							later := d.Have(
								"it is no leg of the tap's word",
								"t - C.legs ≠ 0",
								ByArith(past, apart))
							d.Show(
								"the empty label alone",
								By(past, later, off.At(t), tapped[0].At(t)))
						})
				}))
			notOld := a.Have(
				"the new leg C.legs is no old leg",
				"¬(C.legs < C.legs) ∧ C.legs - C.legs = 0",
				ByArith())
			labels := a.Have(
				"the map puts the empty label alone on the new leg "+
					"and keeps the tapped labels elsewhere: the old ones",
				"∀t:num. «summed»(x).labels(t) = «truncated»(n, x).labels(t)",
				Derive(func(c *Argument) {
					t := c.FixAs[Nat]("t")
					c.Do(Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)))
					c.Cases(c.TermAs[Bool]("t = C.legs"))
					c.When(
						"on the new leg the empty label alone",
						func(d *Argument, here Fact) {
							d.Show(
								"as the old body carries there",
								By(here, notOld, off.At(t)))
						})
					c.Otherwise(
						"elsewhere the tapped labels",
						func(d *Argument, apart Fact) {
							d.Show(
								"which are the old ones",
								By(apart, sameOff.At(t)))
						})
				}))
			newLeg := a.Have(
				"the new leg carries the labels of the values of f",
				"«tapCut»(x).labels(C.legs) = {number_label(f(y)) | y | y ∈ cone_assignments(C)}",
				By(notOld, tapped[0].At(a.TermAs[Nat]("C.legs"))))
			coefficients := a.Have(
				"at every choice y the map's coefficient is the old one",
				"∀y:(num → num → num). «summed»(x).coeff(y) = «truncated»(n, x).coeff(y)",
				Derive(func(c *Argument) {
					y := c.FixAs[Fun2[Nat, Nat, Nat]]("y")
					c.Do(Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef)))
					c.Cases(c.TermAs[Bool](
						"y(C.legs) ∈ {λk:num. 0} ∧ (∀t:num. t ≠ C.legs ⇒ y(t) ∈ «tapCut»(x).labels(t))"))
					c.When(
						"y is a choice of the map's labels: the sum over the "+
							"labels of the new leg is its one term, at the label of f(x)",
						func(d *Argument, choice Fact) {
							zeroPast := d.Have(
								"from the new leg on y carries the empty label",
								"∀j:num. ¬(j < C.legs) ⇒ y(j) = λk:num. 0",
								Derive(func(e *Argument) {
									j := e.FixAs[Nat]("j")
									past := e.Assume()
									e.Cases(e.TermAs[Bool]("j = C.legs"))
									e.When(
										"on the new leg the map's one label",
										func(g *Argument, here Fact) {
											g.Show(
												"the empty label",
												BySets(here, choice))
										})
									e.Otherwise(
										"past it the old one",
										func(g *Argument, later Fact) {
											inTap := g.Have(
												"y carries there one of the tapped labels",
												"y(j) ∈ «tapCut»(x).labels(j)",
												By(later, choice))
											single := g.Have(
												"which are the old ones, the empty label alone",
												"«tapCut»(x).labels(j) = {λk:num. 0}",
												By(later, past, sameOff.At(j), off.At(j)))
											g.Show(
												"the empty label",
												By(inTap, single, set_basic.InSing))
										})
								}))
							row := d.Have(
								"with a label u laid on the new leg, the tapped coefficient is "+
									"the old one where u is the label of f(x), and zero elsewhere",
								"∀u:(num → num). "+
									"    «tapCut»(x).coeff(«laid»(y, u)) = "+
									"    COND(u = number_label(f(x)), «truncated»(n, x).coeff(y), K.zero)",
								Derive(func(e *Argument) {
									e.FixAs[Fun[Nat, Nat]]("u")
									lifted := e.TermAs[Fun2[Nat, Nat, Nat]]("«laid»(y, u)")
									pointwise := e.Have(
										"leg by leg the lifted choice cut back to the old legs is y",
										"∀j:num. COND(j < C.legs, «laid»(y, u, j), λk:num. 0) = y(j)",
										Derive(func(g *Argument) {
											j := g.FixAs[Nat]("j")
											g.Cases(g.TermAs[Bool]("j < C.legs"))
											g.When(
												"an old leg",
												func(h *Argument, leg Fact) {
													h.Show(
														"keeps y's label",
														ByArith(leg))
												})
											g.Otherwise(
												"from the new leg on",
												func(h *Argument, past Fact) {
													h.Show(
														"y carries the empty label",
														By(Normalized, past, zeroPast.At(j)))
												})
										}))
									cutBack := e.Have(
										"so cut back to the old legs the lifted choice is y",
										"(λj:num. COND(j < C.legs, «laid»(y, u, j), λk:num. 0)) = y",
										By(pointwise))
									e.Cases(e.TermAs[Bool]("«tapCut»(x).coeff(«laid»(y, u)) = K.zero"))
									e.When(
										"the tapped coefficient vanishes",
										func(g *Argument, vanishes Fact) {
											g.Cases(g.TermAs[Bool]("u = number_label(f(x))"))
											g.When(
												"at the label of f(x) the old coefficient vanishes too, else the tapped one would read it",
												func(h *Argument, atLabel Fact) {
													h.Show(
														"both are zero",
														By(atLabel, vanishes, reads[0].At(y)))
												})
											g.Otherwise(
												"at any other label",
												func(h *Argument, other Fact) {
													h.Show(
														"both are zero",
														By(other, vanishes))
												})
										})
									e.Otherwise(
										"the tapped coefficient does not vanish: u is the "+
											"label of f(x) and the coefficient the old one at y",
										func(g *Argument, nonzero Fact) {
											g.Show(
												"read off the tapped body",
												By(nonzero, reads[1].At(lifted), cutBack))
										})
								}))
							labelHere := d.Have(
								"the label of f(x) is one of the labels of the new leg",
								"number_label(f(x)) ∈ «tapCut»(x).labels(C.legs)",
								BySets(newLeg, assignment))
							finiteLabels := d.Have(
								"which are finitely many",
								"finite(«tapCut»(x).labels(C.legs))",
								By(newLeg, isField, context, At(ConeTapWord, K, ν, C, f)))
							oldIn := d.Have(
								"the old coefficient lies in K",
								"«truncated»(n, x).coeff(y) ∈ field_ring(K).carrier",
								By(onLegs, site_tensor.OnCoeffIn.Read(ring).At(legs, truncated, y)))
							terms := d.Have(
								"every term of the sum lies in K",
								"∀u:(num → num). K.one * «tapCut»(x).coeff(«laid»(y, u)) ∈ field_ring(K).carrier",
								Derive(func(e *Argument) {
									u := e.FixAs[Fun[Nat, Nat]]("u")
									coefficient := e.Have(
										"the tapped coefficient is the old one or zero, in K",
										"«tapCut»(x).coeff(«laid»(y, u)) ∈ field_ring(K).carrier",
										Derive(func(g *Argument) {
											g.Cases(g.TermAs[Bool]("u = number_label(f(x))"))
											g.When(
												"at the label of f(x) the old one",
												func(h *Argument, atLabel Fact) {
													h.Show(
														"in K",
														By(atLabel, row.At(u), oldIn))
												})
											g.Otherwise(
												"elsewhere zero",
												func(h *Argument, other Fact) {
													h.Show(
														"in K",
														By(other, row.At(u), comm_ring.ZeroIn.Read(ring), field.FieldRingDef, module_record.RingZeroDef))
												})
										}))
									e.Show(
										"one times it",
										By(
											coefficient,
											comm_ring.MulIn.Read(ring),
											comm_ring.OneIn.Read(ring),
											field.FieldRingDef,
											module_record.RingOneDef,
											module_record.RingMulDef))
								}))
							vanish := d.Have(
								"every term at another label is zero",
								Statement{
									Binders:    "∀u:(num → num).",
									Hypotheses: []string{"u ≠ number_label(f(x))"},
									Conclusion: "K.one * «tapCut»(x).coeff(«laid»(y, u)) = field_ring(K).zero",
								},
								Derive(func(e *Argument) {
									u := e.FixAs[Fun[Nat, Nat]]("u")
									other := e.Assume()
									e.Show(
										"one times zero",
										ByArith(isField, other, row.At(u), field.FieldRingDef, module_record.RingZeroDef))
								}))
							collapse := d.Have(
								"so the sum is its term at the label of f(x)",
								"module_sum(field_ring(K).add, "+
									"    field_ring(K).zero, "+
									"    «tapCut»(x).labels(C.legs), "+
									"    λu:(num → num). K.one * «tapCut»(x).coeff(«laid»(y, u))) = "+
									"K.one * «tapCut»(x).coeff(«laid»(y, number_label(f(x))))",
								ByModuleSum(ring, labelHere, finiteLabels, vanish, terms))
							d.Show(
								"one times the old coefficient",
								ByArith(
									isField,
									choice,
									collapse,
									row.At(d.TermAs[Fun[Nat, Nat]]("number_label(f(x))")),
									onLegs,
									site_tensor.OnCoeffIn.Read(ring).At(legs, truncated, y),
									field.FieldRingDef,
									module_record.RingCarrierDef))
						})
					c.Otherwise(
						"y is no choice of the map's labels, nor then of the old ones, where the old body vanishes",
						func(d *Argument, notChoice Fact) {
							vanishes := d.Have(
								"the old coefficient at y is zero",
								"«truncated»(n, x).coeff(y) = field_ring(K).zero",
								Derive(func(e *Argument) {
									nonzero := e.SupposeNot()
									atLabels := e.Have(
										"else y would carry the old labels at every leg",
										"∀t:num. y(t) ∈ «truncated»(n, x).labels(t)",
										Derive(func(g *Argument) {
											t := g.FixAs[Nat]("t")
											g.Show(
												"a nonzero coefficient of a tensor on the legs sits at its labels",
												By(nonzero, onLegs, site_tensor.NonzeroAtLabels.At(F, legs, truncated, y, t)))
										}))
									newLabel := e.Have(
										"on the new leg the empty label, the old body's one label there",
										"y(C.legs) ∈ {λk:num. 0}",
										By(atLabels.At(e.TermAs[Nat]("C.legs")), off.At(e.TermAs[Nat]("C.legs")), notOld))
									elsewhere := e.Have(
										"elsewhere a tapped label, the tapped labels being the old ones there",
										"∀t:num. t ≠ C.legs ⇒ y(t) ∈ «tapCut»(x).labels(t)",
										Derive(func(g *Argument) {
											t := g.FixAs[Nat]("t")
											apart := g.Assume()
											g.Show(
												"an old label",
												By(apart, atLabels.At(t), sameOff.At(t)))
										}))
									e.Show(
										"and so be a choice of the map's labels",
										By(notChoice, newLabel, elsewhere))
								}))
							d.Show(
								"both are zero",
								By(notChoice, vanishes))
						})
				}))
			a.Show(
				"tensors with the same labels and coefficients are one",
				By(labels, coefficients, site_tensor.SiteTensorData.Ext))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			isField, oneIntegral, context, inPlane Fact,
		) {
			fieldRing := field.RingOn.Read(isField)
			F := a.TermAs[RingOps[A]]("field_ring(K)")
			tap := a.TermAs[ConeContext[A]]("cone_tap(K, C, f, b)")
			tapLegs := a.TermAs[Set[Nat]]("{j:num | j < cone_tap(K, C, f, b).legs}")
			tapAssignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(cone_tap(K, C, f, b))")
			tapSites := a.TermAs[Fun2[Nat, Nat, Real]]("cone_tap(K, C, f, b).site")
			tapContext := a.Have(
				"the tap is a context",
				"cone_context_on(K, ν, cone_tap(K, C, f, b))",
				By(isField, context, inPlane, ConeTapStructure.At(K, ν, C, f, b)))
			fields := TapFieldClauses(a, At(ConeTapFields, K, C, f, b))
			assigned := a.Have(
				"an assignment of the tap is one of C",
				"∀x:(num → num). x ∈ cone_assignments(cone_tap(K, C, f, b)) ⇒ x ∈ cone_assignments(C)",
				By(Normalized, fields.Assignments))
			newLeg := a.Have(
				"the new leg C.legs is a leg of the tap",
				"C.legs ∈ {j:num | j < cone_tap(K, C, f, b).legs}",
				BySets(a.Have(
					"one leg more than C",
					"C.legs < cone_tap(K, C, f, b).legs",
					ByArith(fields.Legs))))
			integral := a.Have(
				"one lies in K and is integral, the map's every entry",
				"K.one ∈ K.carrier ∧ ν(K.one) ≤ &0",
				By(
					oneIntegral,
					comm_ring.OneIn.Read(fieldRing),
					field.FieldRingDef.At(K),
					module_record.RingOneDef))
			a.Show(
				"at each level the old bodies are the tapped ones with the new leg summed, grouped at their sites",
				Simp(Fwd(truncation_restriction.TruncationRestrictionDef)),
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					c.Take(n)
					oldBodies := c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). «truncated»(n, x)")
					tapBodies := c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«tapCut»")
					onTapLegs := c.Have(
						"the truncated tapped bodies are tensors on the legs of the tap",
						Statement{
							Binders:    "∀x:(num → num).",
							Hypotheses: []string{"x ∈ cone_assignments(cone_tap(K, C, f, b))"},
							Conclusion: "site_tensor_on(field_ring(K), {j:num | j < cone_tap(K, C, f, b).legs}, «tapCut»(x))",
						},
						Derive(func(d *Argument) {
							x := d.FixAs[Fun[Nat, Nat]]("x")
							assignment := d.Assume()
							d.Show(
								"a truncated body of the tap",
								By(tapContext, assignment, cone_context.ConeTruncateOnLegs.At(K, ν, tap, n, x)))
						}))
					summing := c.Have(
						"summing the labels of the new leg takes every truncated tapped body to the old one",
						"simultaneous_restriction(K, "+
							"    ν, "+
							"    {j:num | j < cone_tap(K, C, f, b).legs}, "+
							"    cone_assignments(cone_tap(K, C, f, b)), "+
							"    λx:(num → num). «truncated»(n, x), "+
							"    «tapCut»)",
						Simp(Fwd(simultaneous_restriction.SimultaneousRestrictionDef)),
						Derive(func(d *Argument) {
							maps := d.Have(
								"at every assignment of the tap the old truncated body is the summed tapped one",
								"∀x:(num → num). x ∈ cone_assignments(cone_tap(K, C, f, b)) ⇒ «truncated»(n, x) = «summed»(x)",
								Derive(func(e *Argument) {
									x := e.FixAs[Fun[Nat, Nat]]("x")
									assignment := e.Assume()
									e.Show(
										"an assignment of C",
										By(isField, context, assignment, assigned.At(x), At(sumOut, K, ν, C, f, b, n, x)))
								}))
							step := d.Have(
								"one integral map at the new leg takes the tapped bodies to the old ones",
								"∃s:num. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
									"    s ∈ {j:num | j < cone_tap(K, C, f, b).legs} ∧ "+
									"    finite(L) ∧ "+
									"    (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ "+
									"    (∀x:(num → num). "+
									"        x ∈ cone_assignments(cone_tap(K, C, f, b)) ⇒ "+
									"        «truncated»(n, x) = site_map(field_ring(K), s, L, M, «tapCut»(x)))",
								Derive(func(e *Argument) {
									e.Take(e.TermAs[Nat]("C.legs"))
									e.Take(e.TermAs[Set[Fun[Nat, Nat]]]("{λk:num. 0}"))
									e.Take(e.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("λv u:(num → num). K.one"))
									e.Show(
										"the new leg, the empty label alone, and every entry one",
										By(newLeg, finite_set.FiniteSing, integral, maps))
								}))
							d.Show(
								"the tapped bodies are tensors on the legs, and one step of the closure reaches the old ones",
								By(onTapLegs, step, closure.ReflexiveTransitiveClosureStep))
						}))
					oneFormat := c.Have(
						"the truncated tapped bodies have one format, as the tapped bodies have",
						Statement{
							Binders: "∀d e:(num → num).",
							Hypotheses: []string{
								"d ∈ cone_assignments(cone_tap(K, C, f, b))",
								"e ∈ cone_assignments(cone_tap(K, C, f, b))",
							},
							Conclusion: "«tapCut»(d).labels = «tapCut»(e).labels",
						},
						Derive(func(d *Argument) {
							x := d.FixAs[Fun[Nat, Nat]]("d")
							y := d.FixAs[Fun[Nat, Nat]]("e")
							both := d.Assume()
							format := d.Have(
								"the tapped bodies at the two have one format",
								"cone_tap(K, C, f, b).body(d).labels = cone_tap(K, C, f, b).body(e).labels",
								By(both, cone_context.ConeOneFormat.Read(tapContext).At(x, y)))
							d.Show(
								"so have their truncations",
								Simp(Fwd(tensor_family.SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef)),
								format.Rw(),
								Basic())
						}))
					grouped := c.Have(
						"grouping the legs at the tap's sites keeps the restriction",
						"simultaneous_restriction(K, "+
							"    ν, "+
							"    image(cone_tap(K, C, f, b).site, {j:num | j < cone_tap(K, C, f, b).legs}), "+
							"    cone_assignments(cone_tap(K, C, f, b)), "+
							"    λx:(num → num). site_group(field_ring(K), «truncated»(n, x), cone_tap(K, C, f, b).site), "+
							"    λx:(num → num). site_group(field_ring(K), «tapCut»(x), cone_tap(K, C, f, b).site))",
						By(
							isField,
							oneFormat,
							summing,
							simultaneous_restriction.SimultaneousRestrictionGroup.At(
								K, ν, tapLegs, tapAssignments, oldBodies, tapBodies, tapSites)))
					regrouped := c.Have(
						"the old body grouped at the tap's sites is the old body "+
							"grouped at its own, its legs standing where they stood",
						Statement{
							Binders:    "∀x:(num → num).",
							Hypotheses: []string{"x ∈ cone_assignments(cone_tap(K, C, f, b))"},
							Conclusion: "site_group(field_ring(K), «truncated»(n, x), C.site) = " +
								"site_group(field_ring(K), «truncated»(n, x), cone_tap(K, C, f, b).site)",
						},
						Derive(func(d *Argument) {
							x := d.FixAs[Fun[Nat, Nat]]("x")
							assignment := d.Assume()
							legs := d.TermAs[Set[Nat]]("{j:num | j < C.legs}")
							truncated := d.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)")
							onLegs := d.Have(
								"the truncated old body is a tensor on the legs of C",
								"site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(n, x))",
								By(context, assignment, assigned.At(x), cone_context.ConeTruncateOnLegs.At(K, ν, C, n, x)))
							offLegs := d.Have(
								"off the legs of C the truncated old body has the empty label alone",
								"∀i:num. i ∉ {j:num | j < C.legs} ⇒ «truncated»(n, x).labels(i) = {λk:num. 0}",
								Derive(func(e *Argument) {
									i := e.FixAs[Nat]("i")
									outside := e.Assume()
									e.Show(
										"a tensor on the legs of C",
										By(outside, onLegs, site_tensor.OnOutside.At(F, legs, truncated, i)))
								}))
							sameSites := d.Have(
								"and the tap keeps the old legs at their sites",
								"∀i:num. i ∈ {j:num | j < C.legs} ⇒ C.site(i) = cone_tap(K, C, f, b).site(i)",
								Derive(func(e *Argument) {
									e.FixAs[Nat]("i")
									leg := e.Assume()
									e.Show(
										"an old leg stands at its site",
										By(Normalized, leg, fields.Sites))
								}))
							d.Show(
								"so grouped at either the old body is one tensor",
								By(
									offLegs,
									sameSites,
									index_placement.GroupCongruence.At(
										F,
										legs,
										truncated,
										d.TermAs[Fun2[Nat, Nat, Real]]("C.site"),
										tapSites)))
						}))
					c.Show(
						"so the old bodies grouped at their sites restrict from the tapped ones grouped at theirs",
						By(
							grouped,
							regrouped,
							simultaneous_restriction.SimultaneousRestrictionOnIndexSet.At(
								K,
								ν,
								c.TermAs[Set[Fun[Nat, Real]]](
									"image(cone_tap(K, C, f, b).site, {j:num | j < cone_tap(K, C, f, b).legs})"),
								tapAssignments,
								c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
									"λx:(num → num). site_group(field_ring(K), «truncated»(n, x), cone_tap(K, C, f, b).site)"),
								c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
									"λx:(num → num). site_group(field_ring(K), «tapCut»(x), cone_tap(K, C, f, b).site)"),
								c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
									"λx:(num → num). site_group(field_ring(K), «truncated»(n, x), C.site)"),
								c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
									"λx:(num → num). site_group(field_ring(K), «tapCut»(x), cone_tap(K, C, f, b).site)"))))
				}))
		})
	}),
})}

// ConeTapMonotone — one more tap of a value at a site of the plane does not lower the value of
// a context at any radius, nor its cone value: the old bodies are an integral
// restriction of the tapped ones through truncations (ConeTapSumRestriction), on the same
// variables, and a restriction of the bodies does not increase the values
// (cone_restriction.ConeValueRestriction).
var ConeTapMonotone = coneTapMonotoneThm{family.Add(registry.ProofEntry{
	Name: "ConeTapMonotone",
	Key:  "prop_43adfdcdfbb9e156",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
		},
		Conclusion: "(∀r:real. " +
			"    cone_rear_value(K, p, C, r) ≤ cone_rear_value(K, p, cone_tap(K, C, f, b), r)) ∧ " +
			"cone_value(K, p, C) ≤ cone_value(K, p, cone_tap(K, C, f, b))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		functional, context, plane Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		fieldAndOne := a.Have(
			"K is a field and one is integral, ν being the logarithm of an absolute value",
			"field_on(K) ∧ ν(K.one) ≤ &0",
			ByArith(
				ultrametric_log_abs.LogAbsField.Read(valuation),
				ultrametric_log_abs.LogAbsOne.Read(valuation)))
		tapContext := a.Have(
			"the tap is a context",
			"cone_context_on(K, ν, cone_tap(K, C, f, b))",
			By(fieldAndOne, plane, context, ConeTapStructure.At(K, ν, C, f, b)))
		variables := a.Have(
			"it has the variables of C, with their alphabets and sectors",
			"C.arity = cone_tap(K, C, f, b).arity ∧ "+
				"(∀i:num. "+
				"    i < cone_tap(K, C, f, b).arity ⇒ "+
				"    C.alphabet(i) = cone_tap(K, C, f, b).alphabet(i) ∧ "+
				"    C.sector(i) = cone_tap(K, C, f, b).sector(i))",
			By(At(ConeTapFields, K, C, f, b)))
		sites := a.Have(
			"its legs stand in the plane",
			"image(cone_tap(K, C, f, b).site, {j:num | j < cone_tap(K, C, f, b).legs}) ⊆ vec_plane",
			BySets(cone_context.ConeLegsInPlane.Read(tapContext)))
		restriction := a.Have(
			"summing over the new leg restricts the tapped bodies to the old ones",
			"truncation_restriction(K, "+
				"    ν, "+
				"    image(cone_tap(K, C, f, b).site, {j:num | j < cone_tap(K, C, f, b).legs}), "+
				"    cone_assignments(cone_tap(K, C, f, b)), "+
				"    λx:(num → num). C.body(x), "+
				"    C.site, "+
				"    λx:(num → num). cone_tap(K, C, f, b).body(x), "+
				"    cone_tap(K, C, f, b).site)",
			By(fieldAndOne, plane, context, At(ConeTapSumRestriction, K, ν, C, f, b)))
		a.Show(
			"a restriction of the bodies does not increase the values",
			By(
				functional,
				tapContext,
				context,
				variables,
				sites,
				restriction,
				At(
					cone_restriction.ConeValueRestriction,
					K,
					ν,
					p,
					a.TermAs[ConeContext[A]]("cone_tap(K, C, f, b)"),
					C,
					a.TermAs[Set[Fun[Nat, Real]]](
						"image(cone_tap(K, C, f, b).site, {j:num | j < cone_tap(K, C, f, b).legs})"))))
	}),
})}
