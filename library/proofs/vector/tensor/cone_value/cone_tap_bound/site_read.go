// site_read.go — a value read off legs at one site is tapped at that site at no cost to the value
// at any radius.
//
// A value read off legs at one site costs nothing tapped at that site.

package cone_tap_bound

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeSiteReadTapRestriction — tapping at a site a a value read off legs of a context that all
// stand at a, each leg with finitely many labels, restricts the context's bodies through
// truncations to the tapped context's: at a one integral map adds the tap's label to the labels
// of the read legs and another forgets it (TruncationRestrictionRelabel), and each body is its
// word on the read legs and the new leg times one factor that reads the other legs
// (TruncationRestrictionFactor).
var ConeSiteReadTapRestriction = coneSiteReadTapRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ConeSiteReadTapRestriction",
	Key:  "prop_95e3c5782cb985e4",
	Reading: "For every level of the tapped context's bodies a level of " +
		"the context's bodies restricts to it, by the same integral maps at " +
		"every assignment, at the sites of the tapped context's legs.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀E:cone_context(A). " +
			"∀n:num. " +
			"∀ρ:(num → num). " +
			"∀v:(num → (num → num) → num → num). " +
			"∀g:((num → num) → num). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, E)",
			"injective_on({i:num | i < n}, ρ)",
			"∀i:num. i < n ⇒ ρ(i) < E.legs ∧ E.site(ρ(i)) = a",
			"∀i:num. ∀x:(num → num). ∀y:(num → num → num). " +
				"    i < n ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(ρ(i)) = v(i, x)",
			"∀i:num. ∀x:(num → num). i < n ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(ρ(i)))",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E) ∧ (∀i:num. i < n ⇒ v(i, x) = v(i, y)) ⇒ " +
				"    g(x) = g(y)",
		},
		Conclusion: "truncation_restriction(K, " +
			"    ν, " +
			"    «sites», " +
			"    cone_assignments(E), " +
			"    λx:(num → num). «tapped».body(x), " +
			"    «tapped».site, " +
			"    λx:(num → num). E.body(x), " +
			"    E.site)",
		Abbrev: Abbrev{
			// The context with the tap of g at a, and the labels the tap's leg carries.
			{Name: "tapped", Text: "cone_tap(K, E, g, a)"},
			{Name: "tapLabels", Text: "{number_label(g(z)) | z | z ∈ cone_assignments(E)}"},
			// An assignment of E, chosen once: the bodies have its format.
			{Name: "base", Text: "εz:(num → num). z ∈ cone_assignments(E)"},
			// The legs read, then the new leg: the n + 1 legs that stand at a in the tapped context.
			{Name: "legs", Text: "λi:num. COND(i < n, ρ(i), E.legs)"},
			// The labels read at an assignment on those legs, the empty label from n on.
			{Name: "read", Text: "λx:(num → num). λi:num. COND(i < n, v(i, x), λk:num. 0)"},
			// An assignment at which given labels are read, and those labels with the label of its value of g added at n.
			{Name: "pick", Text: "λt:(num → num → num). εz:(num → num). " +
				"    z ∈ cone_assignments(E) ∧ «read»(z) = t"},
			{Name: "retag", Text: "λt:(num → num → num). λi:num. " +
				"    COND(i = n, number_label(g(«pick»(t))), t(i))"},
			// The formats on the legs read, without and with the labels of the tap at n.
			{Name: "oldLabels", Text: "λi:num. COND(i < n, E.body(«base»).labels(ρ(i)), {λk:num. 0})"},
			{Name: "newLabels", Text: "λi:num. " +
				"    COND(i < n, E.body(«base»).labels(ρ(i)), COND(i = n, «tapLabels», {λk:num. 0}))"},
			// At an assignment, a choice of labels with a nonzero coefficient of the body, a label of the body on every
			// leg that has finitely many.
			{Name: "nonzeroAt", Text: "λx:(num → num). εy:(num → num → num). " +
				"    E.body(x).coeff(y) ≠ K.zero ∧ " +
				"    (∀l:num. finite(E.body(x).labels(l)) ⇒ y(l) ∈ E.body(x).labels(l))"},
			// The coefficient of E's body with the labels of the n + 1 legs replaced by the chosen ones: the one factor
			// of both bodies off those legs.
			{Name: "factor", Text: "λx:(num → num). λy:(num → num → num). " +
				"    COND(x ∈ cone_assignments(E), " +
				"        E.body(x).coeff( " +
				"            λk:num. COND(k ∈ image(«legs», {i:num | i < n + 1}), «nonzeroAt»(x, k), y(k))), " +
				"        K.zero)"},
			// The sites of the legs of the tapped context.
			{Name: "sites", Text: "image(«tapped».site, {j:num | j < «tapped».legs})"},
			// The words on the n + 1 legs: of the labels read, and of those with the tap's label added.
			{Name: "oldWord", Text: "λx:(num → num). site_word(field_ring(K), «oldLabels», «read»(x))"},
			{Name: "newWord", Text: "λx:(num → num). " +
				"    site_word(field_ring(K), «newLabels», «retag»(«read»(x)))"},
			// The word of the tap on its one leg.
			{Name: "tapWord", Text: "λx:(num → num). " +
				"    site_word(field_ring(K), " +
				"        λj:num. COND(j = 0, «tapLabels», {λk:num. 0}), " +
				"        λj:num. COND(j = 0, number_label(g(x)), λk:num. 0))"},
			// A choice of labels read along the n + 1 legs.
			{Name: "pulled", Text: "λy:(num → num → num). λj:num. COND(j < n + 1, y(«legs»(j)), λk:num. 0)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			nonzeroChoice := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀E:cone_context(A). ∀x:(num → num).",
				Hypotheses: []string{
					"cone_context_on(K, ν, E)",
					"x ∈ cone_assignments(E)",
				},
				Conclusion: "∃y:(num → num → num). " +
					"    E.body(x).coeff(y) ≠ K.zero ∧ " +
					"    (∀l:num. finite(E.body(x).labels(l)) ⇒ y(l) ∈ E.body(x).labels(l))",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					E *Expr[ConeContext[A]],
					x *Arrow[Nat, Nat],
					context, assignment Fact,
				) {
					N, eventually := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(context), "N")
					atN := a.Have(
						"from N on E is at a level, at N in particular",
						"cone_level(K, E, N)",
						By(eventually.At(N), nat_order.LessEqRefl.At(N)))
					level := a.Conjuncts(
						GroupPremises(
							assignment,
							a.Unfolded(atN, cone_context.ConeLevelDef).At(x)),
						"at the level N the body at x truncated at N is a tensor on the legs",
						"and it is nonzero")
					y, nonzero := a.Unpack(a.Unfolded(level[1], site_tensor.SiteNonzeroDef), "y")
					coefficient := a.Have(
						"so E's coefficient at y is nonzero",
						"E.body(x).coeff(y) ≠ K.zero",
						By(nonzero))
					choice := a.Have(
						"and y chooses on each leg a label of the truncated body",
						"y ∈ "+
							"indexed_functions({j:num | j < E.legs}, "+
							"    λj:num. λk:num. 0, "+
							"    site_truncate(field_ring(K), N, E.body(x)).labels)",
						By(
							nonzero,
							level[0],
							site_tensor.SiteTensorOnDef,
							tensor_family.SiteTruncateDef,
							site_tensor.SiteCoeffDef))
					labels := a.Have(
						"so y carries a label of E on every leg with finitely many labels",
						"∀l:num. finite(E.body(x).labels(l)) ⇒ y(l) ∈ E.body(x).labels(l)",
						Derive(func(b *Argument) {
							l := b.FixAs[Nat]("l")
							finitely := b.Assume()
							b.Cases(b.TermAs[Bool]("l < E.legs"))
							b.When(
								"on a leg the truncation keeps the finitely many labels",
								func(c *Argument, onLeg Fact) {
									truncated := c.Have(
										"y(l) is a label of the truncated body there",
										"y(l) ∈ site_truncate(field_ring(K), N, E.body(x)).labels(l)",
										ByIndex(onLeg, choice))
									c.Show(
										"which keeps the finitely many labels of E",
										By(finitely, truncated, tensor_family.SiteTruncateDef, site_tensor.SiteLabelsDef))
								})
							b.Otherwise(
								"off the legs y and E carry the empty label",
								func(c *Argument, offLeg Fact) {
									empty := c.Have(
										"y(l) is the empty label",
										"y(l) = (λk:num. 0)",
										ByIndex(offLeg, choice))
									c.Show(
										"E's only label there",
										BySets(empty, cone_context.ConeBodyOffLegs.At(K, ν, E, x, l), context, assignment, offLeg))
								})
						}))
					a.Take(y)
					a.Show(
						"y is such a coefficient",
						By(coefficient, labels))
				})
			// The labels read at an assignment, and a nonzero coefficient that carries them: «nonzeroAt» at an
			// assignment, «base» an assignment, one format for the bodies, and the assignment picked for the
			// labels read.
			labelsRead := func(
				arg *Argument,
				K *Expr[FieldOps[A]],
				ν *Arrow[A, Real],
				E *Expr[ConeContext[A]],
				context cone_context.ConeContextFact[on.K],
				reads Fact,
				finitely Fact,
				determined Fact,
			) (Fact, Fact, Fact, Fact, Fact) {
				chosen := arg.Have(
					"at each assignment «nonzeroAt» is a nonzero coefficient of "+
						"E's body, with a label of E on every leg that has finitely many",
					Statement{
						Binders: "∀x:(num → num).",
						Hypotheses: []string{
							"x ∈ cone_assignments(E)",
						},
						Conclusion: "E.body(x).coeff(«nonzeroAt»(x)) ≠ K.zero ∧ " +
							"(∀l:num. finite(E.body(x).labels(l)) ⇒ «nonzeroAt»(x, l) ∈ E.body(x).labels(l))",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						assigned := b.Assume()
						b.Show(
							"such a coefficient exists, and «nonzeroAt» chooses one",
							By(assigned, context, At(nonzeroChoice, K, ν, E, x)))
					}))
				readLabels := arg.Have(
					"on a read leg it carries the label v reads, a label of E there",
					Statement{
						Binders: "∀i:num. ∀x:(num → num).",
						Hypotheses: []string{
							"i < n",
							"x ∈ cone_assignments(E)",
						},
						Conclusion: "«nonzeroAt»(x, ρ(i)) = v(i, x) ∧ v(i, x) ∈ E.body(x).labels(ρ(i))",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						x := b.FixAs[Fun[Nat, Nat]]("x")
						given := b.Assume()
						b.Show(
							"v reads the label of a nonzero coefficient, and the leg has finitely many labels",
							By(
								chosen.At(x),
								reads.At(i, x, b.TermAs[Fun2[Nat, Nat, Nat]]("«nonzeroAt»(x)")),
								finitely.At(i, x),
								given))
					}))
				baseAssigned := arg.Have(
					"E has an assignment, and «base» is one",
					"«base» ∈ cone_assignments(E)",
					BySets(HilbertDenoted, cone_context.ConeAssignmentsFinite.Read(context)))
				sameFormat := arg.Have(
					"the body of E has at every assignment the format it has at «base»",
					"∀x:(num → num). x ∈ cone_assignments(E) ⇒ E.body(x).labels = E.body(«base»).labels",
					By(cone_context.ConeOneFormat.Read(context), baseAssigned))
				picked := arg.Have(
					"the assignment picked for the labels read at x is an assignment where g has its value at x",
					Statement{
						Binders: "∀x:(num → num).",
						Hypotheses: []string{
							"x ∈ cone_assignments(E)",
						},
						Conclusion: "«pick»(λi:num. «read»(x, i)) ∈ cone_assignments(E) ∧ " +
							"g(«pick»(λi:num. «read»(x, i))) = g(x)",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						assigned := b.Assume()
						choice := b.Have(
							"x has these labels, so the picked assignment is one and has them",
							"«pick»(λi:num. «read»(x, i)) ∈ cone_assignments(E) ∧ "+
								"(λi:num. «read»(«pick»(λi:num. «read»(x, i)), i)) = λi:num. «read»(x, i)",
							By(HilbertDenoted, assigned))
						sameLabels := b.Have(
							"so v reads on each read leg the same label at it as at x",
							"∀i:num. i < n ⇒ v(i, «pick»(λi:num. «read»(x, i))) = v(i, x)",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("i")
								below := c.Assume()
								c.Show(
									"the two families of labels agree at i",
									By(below, choice))
							}))
						b.Show(
							"and g, which those labels determine, has the same value",
							By(
								determined.At(b.TermAs[Fun[Nat, Nat]]("«pick»(λi:num. «read»(x, i))"), x),
								sameLabels,
								assigned,
								choice))
					}))

				return chosen, readLabels, baseAssigned, sameFormat, picked
			}
			// The words on the legs read and the new one: the old format on the read legs, the new format
			// with the labels of the tap added; the old words restrict to the new by a relabeling at a.
			wordsOnLegs := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀E:cone_context(A). " +
					"∀n:num. " +
					"∀ρ:(num → num). " +
					"∀v:(num → (num → num) → num → num). " +
					"∀g:((num → num) → num). " +
					"∀a:(num → real).",
				Hypotheses: []string{
					"field_on(K)",
					"ν(K.one) ≤ &0",
					"cone_context_on(K, ν, E)",
					"∀i:num. ∀x:(num → num). ∀y:(num → num → num). " +
						"    i < n ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(ρ(i)) = v(i, x)",
					"∀i:num. ∀x:(num → num). i < n ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(ρ(i)))",
					"∀x y:(num → num). " +
						"    x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E) ∧ (∀i:num. i < n ⇒ v(i, x) = v(i, y)) ⇒ " +
						"    g(x) = g(y)",
				},
				Conclusion: "truncation_restriction(K, " +
					"    ν, " +
					"    {a}, " +
					"    cone_assignments(E), " +
					"    «newWord», " +
					"    λj:num. a, " +
					"    «oldWord», " +
					"    λj:num. a) ∧ " +
					"(∀x:(num → num). ∀y:(num → num → num). " +
					"    «oldWord»(x).labels = «oldLabels» ∧ " +
					"    «newWord»(x).labels = «newLabels» ∧ " +
					"    «oldWord»(x).coeff(y) = COND(y = λi:num. «read»(x, i), K.one, K.zero) ∧ " +
					"    «newWord»(x).coeff(y) = " +
					"    COND(y = λi:num. COND(i = n, number_label(g(«pick»(λi:num. «read»(x, i)))), «read»(x, i)), " +
					"        K.one, " +
					"        K.zero)) ∧ " +
					"(∀j:num. n + 1 ≤ j ⇒ «oldLabels»(j) = {λk:num. 0} ∧ «newLabels»(j) = {λk:num. 0})",
			},
				func(
					arg *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					E *Expr[ConeContext[A]],
					n *Expr[Nat],
					ρ *Arrow[Nat, Nat],
					v *Expr[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]],
					g *Arrow[Fun[Nat, Nat], Nat],
					a *Arrow[Nat, Real],
					isField, integralOne Fact,
					context cone_context.ConeContextFact[on.K],
					reads Fact,
					finitely Fact,
					determined Fact,
				) {
					_, readLabels, baseAssigned, sameFormat, picked := labelsRead(
						arg, K, ν, E, context, reads, finitely, determined)
					tapLabelsImage := arg.Have(
						"the tap's labels are the image of the assignments under the label of g",
						"«tapLabels» = image(λz:(num → num). number_label(g(z)), cone_assignments(E))",
						BySets())
					finiteTapLabels := arg.Have(
						"so they are finitely many, the assignments being so",
						"finite(«tapLabels»)",
						By(
							cone_context.ConeAssignmentsFinite.Read(context),
							tapLabelsImage,
							finite_set.FiniteImage.At(
								arg.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). number_label(g(z))"),
								arg.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(E)"))))
					finiteFormats := arg.Have(
						"the old format and the new have finitely many labels on every leg",
						"∀j:num. finite(«oldLabels»(j)) ∧ finite(«newLabels»(j))",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							b.Cases(b.TermAs[Bool]("j < n"))
							b.When(
								"on a read leg both carry the labels of E there, finitely many",
								func(c *Argument, below Fact) {
									c.Show(
										"the labels of E's body at «base»",
										By(finitely.At(j, c.TermAs[Fun[Nat, Nat]]("«base»")), below, baseAssigned))
								})
							b.Otherwise(
								"past the read legs they carry the tap's labels or the one empty label",
								func(c *Argument, notBelow Fact) {
									c.Show(
										"finitely many either way",
										By(finiteTapLabels, notBelow, finite_set.FiniteSing.At(c.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
								})
						}))
					emptyFormats := arg.Have(
						"past the new leg both formats carry the one empty label",
						"∀j:num. n + 1 ≤ j ⇒ «oldLabels»(j) = {λk:num. 0} ∧ «newLabels»(j) = {λk:num. 0}",
						ByArith())
					inFormats := arg.Have(
						"the labels read at an assignment are labels of the "+
							"old format and, with the tap's label added, of the new",
						Statement{
							Binders: "∀x:(num → num). ∀j:num.",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
							},
							Conclusion: "«read»(x, j) ∈ «oldLabels»(j) ∧ " +
								"COND(j = n, number_label(g(«pick»(λi:num. «read»(x, i)))), «read»(x, j)) ∈ «newLabels»(j)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							j := b.FixAs[Nat]("j")
							assigned := b.Assume()
							b.Cases(b.TermAs[Bool]("j < n"))
							b.When(
								"on a read leg v reads a label of E, a label of both formats",
								func(c *Argument, below Fact) {
									notTap := c.Have(
										"a read leg is not the new leg",
										"j ≠ n",
										ByArith(below))
									c.Show(
										"E's labels at x are those at «base»",
										By(notTap, sameFormat.At(x), readLabels.At(j, x), below, assigned))
								})
							b.Otherwise(
								"past the read legs nothing is read",
								func(c *Argument, notBelow Fact) {
									c.Cases(c.TermAs[Bool]("j = n"))
									c.When(
										"on the new leg the label added is the label of a value of g",
										func(d *Argument, atTap Fact) {
											d.Show(
												"the empty label in the old format, a tap's label in the new",
												atTap.Rw(),
												Derive(func(e *Argument) {
													nothingRead := e.Have(
														"no label is read at n",
														"«read»(x, n) = (λk:num. 0)",
														ByArith())
													oldAtTap := e.Have(
														"the old format carries the one empty label at n",
														"«oldLabels»(n) = {λk:num. 0}",
														ByArith())
													newAtTap := e.Have(
														"and the new format the tap's labels",
														"COND(n < n, E.body(«base»).labels(ρ(n)), «tapLabels») = «tapLabels»",
														ByArith())
													e.Show(
														"the picked assignment is an assignment, so the label of g at it is a tap's label",
														newAtTap.Rw(),
														oldAtTap.Rw(),
														nothingRead.Rw(),
														BySets(picked.At(x), assigned))
												}))
										})
									c.Otherwise(
										"past the new leg both formats carry the one empty label, which is what is read",
										func(d *Argument, notTap Fact) {
											empty := d.Conjuncts(
												d.Have(
													"nothing is read at j, nothing is added, and the formats are empty there",
													"«read»(x, j) = (λk:num. 0) ∧ "+
														"«oldLabels»(j) = {λk:num. 0} ∧ "+
														"«newLabels»(j) = {λk:num. 0} ∧ "+
														"COND(j = n, number_label(g(«pick»(λi:num. «read»(x, i)))), «read»(x, j)) = λk:num. 0",
													ByArith(notBelow, notTap)),
												"no label is read at j",
												"the old format carries the one empty label at j",
												"so does the new",
												"and no label is added")
											d.Show(
												"the empty label is the one label of both formats",
												empty[3].Rw(),
												empty[1].Rw(),
												empty[2].Rw(),
												BySets(empty[0]))
										})
								})
						}))
					wordsRestrict := arg.Have(
						"at the site a an integral map adds the tap's label to the labels "+
							"read and another forgets it, so the old words restrict to the new",
						"truncation_restriction(K, "+
							"    ν, "+
							"    {a}, "+
							"    cone_assignments(E), "+
							"    «newWord», "+
							"    λj:num. a, "+
							"    «oldWord», "+
							"    λj:num. a)",
						By(
							isField,
							integralOne,
							finiteFormats,
							emptyFormats,
							inFormats,
							At(
								truncation_restriction.TruncationRestrictionRelabel,
								K,
								ν,
								a,
								arg.TermAs[Fun2[Nat, Nat, Real]]("λj:num. a"),
								arg.TermAs[Nat]("n + 1"),
								arg.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«oldLabels»"),
								arg.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«newLabels»"),
								arg.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(E)"),
								arg.TermAs[Fun3[Fun[Nat, Nat], Nat, Nat, Nat]]("«read»"),
								arg.TermAs[Fun3[Op[Nat], Nat, Nat, Nat]]("«retag»"),
								arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«newWord»"),
								arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«oldWord»"))))
					wordData := arg.Have(
						"a word has its format for labels, and the coefficient one at its own labels, zero elsewhere",
						"∀x:(num → num). ∀y:(num → num → num). "+
							"    «oldWord»(x).labels = «oldLabels» ∧ "+
							"    «newWord»(x).labels = «newLabels» ∧ "+
							"    «oldWord»(x).coeff(y) = COND(y = λi:num. «read»(x, i), K.one, K.zero) ∧ "+
							"    «newWord»(x).coeff(y) = "+
							"    COND(y = λi:num. COND(i = n, number_label(g(«pick»(λi:num. «read»(x, i)))), «read»(x, i)), "+
							"        K.one, "+
							"        K.zero)",
						By(
							site_tensor.SiteWordDef,
							site_tensor.SiteLabelsDef,
							site_tensor.SiteCoeffDef,
							field.FieldRingDef,
							module_record.RingOneDef,
							module_record.RingZeroDef))

					arg.Show(
						"the words restrict, with their formats and their coefficients",
						By(wordsRestrict, wordData, emptyFormats))
				})
			// The legs: the read legs and the new one are distinct legs of the tapped context at a, where
			// the two bodies carry the labels of the words; elsewhere they agree.
			legsOfTap := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀E:cone_context(A). " +
					"∀n:num. " +
					"∀ρ:(num → num). " +
					"∀v:(num → (num → num) → num → num). " +
					"∀g:((num → num) → num). " +
					"∀a:(num → real).",
				Hypotheses: []string{
					"field_on(K)",
					"ν(K.one) ≤ &0",
					"cone_context_on(K, ν, E)",
					"injective_on({i:num | i < n}, ρ)",
					"∀i:num. i < n ⇒ ρ(i) < E.legs ∧ E.site(ρ(i)) = a",
					"∀i:num. ∀x:(num → num). ∀y:(num → num → num). " +
						"    i < n ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(ρ(i)) = v(i, x)",
					"∀i:num. ∀x:(num → num). i < n ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(ρ(i)))",
					"∀x y:(num → num). " +
						"    x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E) ∧ (∀i:num. i < n ⇒ v(i, x) = v(i, y)) ⇒ " +
						"    g(x) = g(y)",
				},
				Conclusion: "injective_on({j:num | j < n + 1}, «legs») ∧ " +
					"(∀j:num. j < n + 1 ⇒ «legs»(j) < E.legs + 1 ∧ «tapped».site(«legs»(j)) = a) ∧ " +
					"(∀x:(num → num). ∀k:num. " +
					"    x ∈ cone_assignments(E) ∧ E.legs + 1 ≤ k ⇒ E.body(x).labels(k) = {λl:num. 0}) ∧ " +
					"(∀x:(num → num). ∀j:num. " +
					"    x ∈ cone_assignments(E) ∧ j < n + 1 ⇒ " +
					"    E.body(x).labels(«legs»(j)) = «oldWord»(x).labels(j) ∧ " +
					"    «tapped».body(x).labels(«legs»(j)) = «newWord»(x).labels(j)) ∧ " +
					"(∀x:(num → num). ∀k:num. " +
					"    x ∈ cone_assignments(E) ∧ (∀j:num. j < n + 1 ⇒ k ≠ «legs»(j)) ⇒ " +
					"    «tapped».body(x).labels(k) = E.body(x).labels(k))",
			},
				func(
					arg *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					E *Expr[ConeContext[A]],
					n *Expr[Nat],
					ρ *Arrow[Nat, Nat],
					v *Expr[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]],
					g *Arrow[Fun[Nat, Nat], Nat],
					a *Arrow[Nat, Real],
					isField, integralOne Fact,
					context cone_context.ConeContextFact[on.K],
					injective Fact,
					atSite Fact,
					reads Fact,
					finitely Fact,
					determined Fact,
				) {
					tapLegs := arg.Have(
						"the tapped context has the legs of E at their sites and one more leg, at a",
						"«tapped».legs = E.legs + 1 ∧ (∀j:num. «tapped».site(j) = COND(j < E.legs, E.site(j), a))",
						By(At(cone_tap.ConeTapFields, K, E, g, a)))
					_, _, _, sameFormat, _ := labelsRead(arg, K, ν, E, context, reads, finitely, determined)
					wordsOnLegsFacts := arg.Conjuncts(
						GroupPremises(
							isField,
							integralOne,
							context,
							reads,
							finitely,
							determined,
							At(wordsOnLegs, K, ν, E, n, ρ, v, g, a)),
						"at the site a an integral map adds the tap's label to the labels "+
							"read and another forgets it, so the old words restrict to the new",
						"a word has its format for labels, and the coefficient one at its own labels, zero elsewhere",
						"past the new leg both formats carry the one empty label",
					)
					wordData := wordsOnLegsFacts[1]
					legsInjective := arg.Have(
						"the read legs and the new leg are distinct",
						"injective_on({j:num | j < n + 1}, «legs»)",
						Simp(Fwd(functions.InjectiveOnDef)),
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							j := b.FixAs[Nat]("j")
							sameLeg := b.Assume()
							b.Cases(b.TermAs[Bool]("i < n ∧ j < n"))
							b.When(
								"two read legs: ρ is injective on them",
								func(c *Argument, both Fact) {
									c.Show(
										"equal legs have equal indices",
										By(injective, both, sameLeg, functions.InjectiveOnDef))
								})
							b.Otherwise(
								"one of them is the new leg, which no read leg is",
								func(c *Argument, notBoth Fact) {
									c.Show(
										"a read leg is a leg of E, so the other is the new leg as well",
										ByArith(notBoth, atSite.At(i), atSite.At(j), sameLeg))
								})
						}))
					legsAtSite := arg.Have(
						"they are legs of the tapped context, at the site a",
						"∀j:num. j < n + 1 ⇒ «legs»(j) < E.legs + 1 ∧ «tapped».site(«legs»(j)) = a",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							inRange := b.Assume()
							b.Cases(b.TermAs[Bool]("j < n"))
							b.When(
								"a read leg is a leg of E at a, and the tapped context keeps E's sites",
								func(c *Argument, below Fact) {
									c.Show(
										"the site of the leg ρ(j)",
										ByArith(atSite.At(j), below, tapLegs))
								})
							b.Otherwise(
								"the other is the new leg, at a",
								func(c *Argument, notBelow Fact) {
									c.Show(
										"the site of the leg E.legs",
										ByArith(notBelow, inRange, tapLegs))
								})
						}))
					pastLegs := arg.Have(
						"past the new leg the body of E carries the one empty label",
						Statement{
							Binders: "∀x:(num → num). ∀k:num.",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
								"E.legs + 1 ≤ k",
							},
							Conclusion: "E.body(x).labels(k) = {λl:num. 0}",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							k := b.FixAs[Nat]("k")
							given := b.Assume()
							b.Show(
								"k is no leg of E",
								ByArith(given, context, cone_context.ConeBodyOffLegs.At(K, ν, E, x, k)))
						}))
					tappedLabels := arg.Have(
						"the tapped body carries E's labels on the legs of E and the tap's labels on the new leg",
						"∀x:(num → num). ∀k:num. "+
							"    «tapped».body(x).labels(k) = "+
							"    COND(k < E.legs, E.body(x).labels(k), COND(k = E.legs, «tapLabels», {λl:num. 0}))",
						Simp(
							Fwd(cone_tap.TapFieldClauses(arg, At(cone_tap.ConeTapFields, K, E, g, a)).Body),
							Fwd(tensor_family.SiteJuxtaposeDef),
							Fwd(site_tensor.SiteLabelsDef),
							Fwd(site_tensor.SiteWordDef)),
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Nat]]("x")
							b.FixAs[Nat]("k")
							firstOfWord := b.Have(
								"past the legs of E, the first leg of the tap's word is the leg E.legs",
								"(k - E.legs = 0 ⇔ k = E.legs) ∨ k < E.legs",
								ByArith())
							b.Show(
								"the juxtaposition reads E on its legs and the word from E.legs on",
								By(firstOfWord))
						}))
					legLabels := arg.Have(
						"on those legs the body of E carries the old word's labels and the tapped body the new word's",
						Statement{
							Binders: "∀x:(num → num). ∀j:num.",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
								"j < n + 1",
							},
							Conclusion: "E.body(x).labels(«legs»(j)) = «oldWord»(x).labels(j) ∧ " +
								"«tapped».body(x).labels(«legs»(j)) = «newWord»(x).labels(j)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							j := b.FixAs[Nat]("j")
							given := b.Conjuncts(
								b.Assume(),
								"x is an assignment",
								"j is a read leg or the new one")
							b.Cases(b.TermAs[Bool]("j < n"))
							b.When(
								"on a read leg both bodies carry E's labels, those of the two formats",
								func(c *Argument, below Fact) {
									c.Show(
										"E's labels at x are those at «base»",
										By(
											wordData.At(x),
											tappedLabels.At(x, c.TermAs[Nat]("ρ(j)")),
											sameFormat.At(x),
											atSite.At(j),
											below,
											given[0]))
								})
							b.Otherwise(
								"the other is the new leg",
								func(c *Argument, notBelow Fact) {
									last := c.Have(
										"the one index past the read legs is n",
										"j = n",
										ByArith(notBelow, given[1]))
									c.Show(
										"where E carries the one empty label and the tapped body the tap's labels",
										last.Rw(),
										Derive(func(d *Argument) {
											atNewLeg := d.Have(
												"the leg is E.legs, where the old format is empty and the new carries the tap's labels",
												"«legs»(n) = E.legs ∧ «oldLabels»(n) = {λk:num. 0} ∧ «newLabels»(n) = «tapLabels»",
												ByArith())
											d.Show(
												"E.legs is no leg of E, and the first leg of the tap's word",
												By(
													wordData.At(x),
													tappedLabels.At(x, d.TermAs[Nat]("E.legs")),
													given[0],
													atNewLeg,
													context,
													cone_context.ConeBodyOffLegs.At(K, ν, E, x, d.TermAs[Nat]("E.legs")),
													nat_order.LessThanIrrefl.At(d.TermAs[Nat]("E.legs"))))
										}))
								})
						}))
					otherLabels := arg.Have(
						"on every other leg the two bodies carry the same labels",
						Statement{
							Binders: "∀x:(num → num). ∀k:num.",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
								"∀j:num. j < n + 1 ⇒ k ≠ «legs»(j)",
							},
							Conclusion: "«tapped».body(x).labels(k) = E.body(x).labels(k)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							k := b.FixAs[Nat]("k")
							given := b.Conjuncts(
								b.Assume(),
								"x is an assignment",
								"k is neither a read leg nor the new one")
							b.Cases(b.TermAs[Bool]("k < E.legs"))
							b.When(
								"on a leg of E the tapped body carries E's labels",
								func(c *Argument, onLeg Fact) {
									c.Show(
										"the juxtaposition reads E there",
										By(tappedLabels.At(x, k), onLeg))
								})
							b.Otherwise(
								"past the legs of E, k is not the new leg",
								func(c *Argument, offLeg Fact) {
									beyond := c.Have(
										"so it lies past the new leg",
										"E.legs + 1 ≤ k",
										ByArith(offLeg, given[1].At(n)))
									c.Show(
										"where both bodies carry the one empty label",
										ByArith(tappedLabels.At(x, k), pastLegs.At(x, k), offLeg, beyond, given[0]))
								})
						}))

					arg.Show(
						"the legs, their site and the labels on them and off them",
						By(legsInjective, legsAtSite, pastLegs, legLabels, otherLabels))
				})
			// The coefficients: each body is its word on the legs times one factor, the coefficient of E
			// with the labels of the legs replaced by the chosen ones.
			factorOffLegs := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀E:cone_context(A). " +
					"∀n:num. " +
					"∀ρ:(num → num). " +
					"∀v:(num → (num → num) → num → num). " +
					"∀g:((num → num) → num). " +
					"∀a:(num → real).",
				Hypotheses: []string{
					"field_on(K)",
					"ν(K.one) ≤ &0",
					"cone_context_on(K, ν, E)",
					"injective_on({i:num | i < n}, ρ)",
					"∀i:num. i < n ⇒ ρ(i) < E.legs ∧ E.site(ρ(i)) = a",
					"∀i:num. ∀x:(num → num). ∀y:(num → num → num). " +
						"    i < n ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(ρ(i)) = v(i, x)",
					"∀i:num. ∀x:(num → num). i < n ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(ρ(i)))",
					"∀x y:(num → num). " +
						"    x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E) ∧ (∀i:num. i < n ⇒ v(i, x) = v(i, y)) ⇒ " +
						"    g(x) = g(y)",
				},
				Conclusion: "(∀x:(num → num). ∀y:(num → num → num). «factor»(x, y) ∈ K.carrier) ∧ " +
					"(∀x:(num → num). ∀y z:(num → num → num). " +
					"    (∀k:num. (∀j:num. j < n + 1 ⇒ k ≠ «legs»(j)) ⇒ y(k) = z(k)) ⇒ " +
					"    «factor»(x, y) = «factor»(x, z)) ∧ " +
					"(∀x:(num → num). ∀y:(num → num → num). " +
					"    x ∈ cone_assignments(E) ⇒ " +
					"    E.body(x).coeff(y) = «oldWord»(x).coeff(λj:num. «pulled»(y, j)) * «factor»(x, y)) ∧ " +
					"(∀x:(num → num). ∀y:(num → num → num). " +
					"    x ∈ cone_assignments(E) ⇒ " +
					"    «tapped».body(x).coeff(y) = «newWord»(x).coeff(λj:num. «pulled»(y, j)) * «factor»(x, y))",
			},
				func(
					arg *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					E *Expr[ConeContext[A]],
					n *Expr[Nat],
					ρ *Arrow[Nat, Nat],
					v *Expr[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]],
					g *Arrow[Fun[Nat, Nat], Nat],
					a *Arrow[Nat, Real],
					isField, integralOne Fact,
					context cone_context.ConeContextFact[on.K],
					injective Fact,
					atSite Fact,
					reads Fact,
					finitely Fact,
					determined Fact,
				) {
					fieldRing := field.RingOn.Read(isField)
					chosen, readLabels, baseAssigned, _, picked := labelsRead(
						arg, K, ν, E, context, reads, finitely, determined)
					wordsOnLegsFacts := arg.Conjuncts(
						GroupPremises(
							isField,
							integralOne,
							context,
							reads,
							finitely,
							determined,
							At(wordsOnLegs, K, ν, E, n, ρ, v, g, a)),
						"at the site a an integral map adds the tap's label to the labels "+
							"read and another forgets it, so the old words restrict to the new",
						"a word has its format for labels, and the coefficient one at its own labels, zero elsewhere",
						"past the new leg both formats carry the one empty label",
					)
					wordData := wordsOnLegsFacts[1]
					legsOfTapFacts := arg.Conjuncts(
						GroupPremises(
							isField,
							integralOne,
							context,
							injective,
							atSite,
							reads,
							finitely,
							determined,
							At(legsOfTap, K, ν, E, n, ρ, v, g, a)),
						"the read legs and the new leg are distinct",
						"they are legs of the tapped context, at the site a",
						"past the new leg the body of E carries the one empty label",
						"on those legs the body of E carries the old word's labels and the tapped body the new word's",
						"on every other leg the two bodies carry the same labels",
					)
					legsAtSite := legsOfTapFacts[1]
					pastLegs := legsOfTapFacts[2]
					factorInField := arg.Have(
						"the factor has its values in K",
						"∀x:(num → num). ∀y:(num → num → num). «factor»(x, y) ∈ K.carrier",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Nat]]("x")
							b.FixAs[Fun2[Nat, Nat, Nat]]("y")
							b.Cases(b.TermAs[Bool]("x ∈ cone_assignments(E)"))
							b.When(
								"at an assignment it is a coefficient of E's body",
								func(c *Argument, assigned Fact) {
									c.Show(
										"which lies in K",
										By(isField, assigned, context, cone_context.ConeCoeffInField))
								})
							b.Otherwise(
								"elsewhere it is zero",
								func(c *Argument, unassigned Fact) {
									c.Show(
										"which lies in K",
										By(comm_ring.ZeroIn.Read(fieldRing), unassigned))
								})
						}))
					factorLocal := arg.Have(
						"and reads only the labels off the legs",
						Statement{
							Binders: "∀x:(num → num). ∀y z:(num → num → num).",
							Hypotheses: []string{
								"∀k:num. (∀j:num. j < n + 1 ⇒ k ≠ «legs»(j)) ⇒ y(k) = z(k)",
							},
							Conclusion: "«factor»(x, y) = «factor»(x, z)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Nat]]("x")
							b.FixAs[Fun2[Nat, Nat, Nat]]("y")
							b.FixAs[Fun2[Nat, Nat, Nat]]("z")
							agree := b.Assume()
							sameLabels := b.Have(
								"with the chosen labels on the legs, y and z are one choice of labels",
								"(λk:num. COND(k ∈ image(«legs», {i:num | i < n + 1}), «nonzeroAt»(x, k), y(k))) = "+
									"λk:num. COND(k ∈ image(«legs», {i:num | i < n + 1}), «nonzeroAt»(x, k), z(k))",
								Derive(func(c *Argument) {
									c.Do(Funext())
									k := c.FixAs[Nat]("k")
									c.FixAs[Nat]("l")
									c.Cases(c.TermAs[Bool]("k ∈ image(«legs», {i:num | i < n + 1})"))
									c.When(
										"on the legs both carry the chosen label",
										func(d *Argument, onLegs Fact) {
											d.Show(
												"the same label",
												By(onLegs))
										})
									c.Otherwise(
										"off the legs y and z agree",
										func(d *Argument, offLegs Fact) {
											d.Show(
												"k is none of the legs",
												By(offLegs, agree.At(k), set_basic.InImage))
										})
								}))
							b.Show(
								"so the factor reads one coefficient of E",
								By(sameLabels))
						}))
					pulledIsRead := arg.Have(
						"a nonzero coefficient of E carries on the legs the labels read",
						Statement{
							Binders: "∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
								"E.body(x).coeff(y) ≠ K.zero",
							},
							Conclusion: "(λj:num. «pulled»(y, j)) = λi:num. «read»(x, i)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
							nonzero := b.Assume()
							b.Do(Funext())
							j := b.FixAs[Nat]("j")
							b.FixAs[Nat]("l")
							b.Cases(b.TermAs[Bool]("j < n"))
							b.When(
								"on a read leg it carries the label v reads",
								func(c *Argument, below Fact) {
									c.Show(
										"the coefficient being nonzero",
										ByArith(reads.At(j, x, y), below, nonzero))
								})
							b.Otherwise(
								"on the new leg, no leg of E, it carries the empty label, and past it nothing is pulled",
								func(c *Argument, notBelow Fact) {
									c.Show(
										"a nonzero coefficient carries the empty label off the legs of E",
										ByArith(
											notBelow,
											nonzero,
											context,
											nat_order.LessThanIrrefl.At(c.TermAs[Nat]("E.legs")),
											cone_context.ConeCoeffOffLegs.At(K, ν, E, x, y, c.TermAs[Nat]("E.legs"))))
								})
						}))
					chosenIsOwn := arg.Have(
						"labels that carry on the legs the labels read are kept by the replacement",
						Statement{
							Binders: "∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
								"(λj:num. «pulled»(y, j)) = λi:num. «read»(x, i)",
							},
							Conclusion: "(λk:num. COND(k ∈ image(«legs», {i:num | i < n + 1}), «nonzeroAt»(x, k), y(k))) = y",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							b.FixAs[Fun2[Nat, Nat, Nat]]("y")
							given := b.Conjuncts(
								b.Assume(),
								"x is an assignment",
								"y carries on the legs the labels read at x")
							onLegs := b.Have(
								"on the legs the chosen coefficient carries the labels of y",
								"∀j:num. j < n + 1 ⇒ «nonzeroAt»(x, «legs»(j)) = y(«legs»(j))",
								Derive(func(c *Argument) {
									j := c.FixAs[Nat]("j")
									inRange := c.Assume()
									atLeg := c.Have(
										"y carries at the leg j the label read at x",
										"«pulled»(y, j) = «read»(x, j)",
										By(Normalized, given[1]))
									c.Cases(c.TermAs[Bool]("j < n"))
									c.When(
										"on a read leg both carry the label v reads",
										func(d *Argument, below Fact) {
											d.Show(
												"the label v reads at x",
												ByArith(readLabels.At(j, x), below, atLeg, given[0]))
										})
									c.Otherwise(
										"on the new leg, no leg of E, both carry the empty label",
										func(d *Argument, notBelow Fact) {
											d.Show(
												"a nonzero coefficient carries the empty label off the legs of E",
												ByArith(
													notBelow,
													chosen.At(x),
													inRange,
													atLeg,
													given[0],
													context,
													nat_order.LessThanIrrefl.At(d.TermAs[Nat]("E.legs")),
													cone_context.ConeCoeffOffLegs.At(
														K,
														ν,
														E,
														x,
														d.TermAs[Fun2[Nat, Nat, Nat]]("«nonzeroAt»(x)"),
														d.TermAs[Nat]("E.legs"))))
										})
								}))
							b.Do(Funext())
							b.FixAs[Nat]("k")
							b.FixAs[Nat]("l")
							b.Show(
								"so replacing the labels of y on the legs by the chosen ones gives y back",
								By(onLegs, set_basic.InImage))
						}))
					bodyFactors := arg.Have(
						"a coefficient of E's body is the old word's on the legs times the factor",
						Statement{
							Binders: "∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
							},
							Conclusion: "E.body(x).coeff(y) = «oldWord»(x).coeff(λj:num. «pulled»(y, j)) * «factor»(x, y)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
							assigned := b.Assume()
							onLegs := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. «pulled»(y, j)")
							b.Cases(b.TermAs[Bool]("(λj:num. «pulled»(y, j)) = λi:num. «read»(x, i)"))
							b.When(
								"where y carries on the legs the labels read, the word's "+
									"coefficient is one and the factor the coefficient itself",
								func(c *Argument, reading Fact) {
									c.Show(
										"one times the coefficient",
										ByArith(
											isField,
											factorInField.At(x, y),
											chosenIsOwn.At(x, y),
											wordData.At(x, onLegs),
											reading,
											assigned))
								})
							b.Otherwise(
								"elsewhere the word's coefficient is zero, and so is E's",
								func(c *Argument, notReading Fact) {
									c.Show(
										"a nonzero coefficient of E carries the labels read",
										ByArith(
											isField,
											notReading,
											factorInField.At(x, y),
											pulledIsRead.At(x, y),
											wordData.At(x, onLegs),
											assigned))
								})
						}))
					tappedCoeff := arg.Have(
						"a coefficient of the tapped body is E's on the legs of E times the "+
							"tap's word's past them, which is one at the word's own labels, else zero",
						"∀x:(num → num). ∀y:(num → num → num). "+
							"    «tapped».body(x).coeff(y) = "+
							"    E.body(x).coeff(λj:num. COND(j < E.legs, y(j), λk:num. 0)) * "+
							"    «tapWord»(x).coeff(λj:num. y(E.legs + j)) ∧ "+
							"    «tapWord»(x).coeff(λj:num. y(E.legs + j)) = "+
							"    COND((λj:num. y(E.legs + j)) = λj:num. COND(j = 0, number_label(g(x)), λk:num. 0), "+
							"        K.one, "+
							"        K.zero)",
						By(
							pastLegs,
							tensor_family.SiteJuxtaposeDef,
							site_tensor.SiteWordDef,
							site_tensor.SiteCoeffDef,
							field.FieldRingDef,
							module_record.RingOneDef,
							module_record.RingZeroDef))
					factorSupport := arg.Have(
						"where the factor is nonzero, the labels are empty past the new leg",
						"∀x:(num → num). ∀y:(num → num → num). "+
							"    x ∈ cone_assignments(E) ∧ «factor»(x, y) ≠ K.zero ⇒ ∀j:num. E.legs + 1 ≤ j ⇒ y(j) = λk:num. 0",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							b.FixAs[Fun2[Nat, Nat, Nat]]("y")
							nonzero := b.Assume()
							j := b.FixAs[Nat]("j")
							beyond := b.Assume()
							noLeg := b.Have(
								"j is neither a read leg nor the new one",
								"j ∉ image(«legs», {i:num | i < n + 1})",
								ByArith(legsAtSite, beyond, set_basic.InImage))
							coefficient := b.Have(
								"the factor is a nonzero coefficient of E's body, with the labels of y off the legs",
								"E.body(x).coeff( "+
									"    λk:num. COND(k ∈ image(«legs», {i:num | i < n + 1}), «nonzeroAt»(x, k), y(k))) ≠ "+
									"K.zero",
								By(nonzero))
							offE := b.Have(
								"and j is no leg of E",
								"¬(j < E.legs)",
								ByArith(beyond))
							b.Show(
								"a nonzero coefficient carries the empty label off the legs of E, and at j it carries y's",
								By(
									offE,
									coefficient,
									noLeg,
									nonzero,
									context,
									cone_context.ConeCoeffOffLegs.At(
										K,
										ν,
										E,
										x,
										b.TermAs[Fun2[Nat, Nat, Nat]](
											"λk:num. COND(k ∈ image(«legs», {i:num | i < n + 1}), «nonzeroAt»(x, k), y(k))"),
										j)))
						}))
					factorCut := arg.Have(
						"on labels empty past the new leg, the factor reads their cut to the legs of E",
						Statement{
							Binders: "∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{
								"∀j:num. E.legs + 1 ≤ j ⇒ y(j) = λk:num. 0",
							},
							Conclusion: "«factor»(x, y) = «factor»(x, λk:num. COND(k < E.legs, y(k), λk:num. 0))",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
							empty := b.Assume()
							agree := b.Have(
								"off the legs y is its cut to the legs of E",
								"∀k:num. (∀j:num. j < n + 1 ⇒ k ≠ «legs»(j)) ⇒ y(k) = COND(k < E.legs, y(k), λl:num. 0)",
								Derive(func(c *Argument) {
									k := c.FixAs[Nat]("k")
									apart := c.Assume()
									c.Cases(c.TermAs[Bool]("k < E.legs"))
									c.When(
										"on a leg of E the cut keeps y",
										func(d *Argument, onLeg Fact) {
											d.Show(
												"the same label",
												By(onLeg))
										})
									c.Otherwise(
										"past the legs of E, k is not the new leg",
										func(d *Argument, offLeg Fact) {
											past := d.Have(
												"so it lies past the new leg",
												"E.legs + 1 ≤ k",
												ByArith(offLeg, apart.At(n)))
											d.Show(
												"where y carries the empty label",
												By(Normalized, offLeg, empty.At(k), past))
										})
								}))
							b.Show(
								"and the factor reads only the labels off the legs",
								By(
									factorLocal.At(
										x, y, b.TermAs[Fun2[Nat, Nat, Nat]]("λk:num. COND(k < E.legs, y(k), λl:num. 0)")),
									agree))
						}))
					retagRead := arg.Have(
						"the legs carry the labels read with the tap's label added exactly "+
							"when the legs of E carry the labels read and the new leg the label of g",
						Statement{
							Binders: "∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
							},
							Conclusion: "(λj:num. «pulled»(y, j)) = " +
								"(λi:num. COND(i = n, number_label(g(«pick»(λi:num. «read»(x, i)))), «read»(x, i))) ⇔ " +
								"(λj:num. COND(j < n + 1, COND(«legs»(j) < E.legs, y(«legs»(j)), λk:num. 0), λk:num. 0)) = " +
								"(λi:num. «read»(x, i)) ∧ " +
								"y(E.legs) = number_label(g(x))",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							b.FixAs[Fun2[Nat, Nat, Nat]]("y")
							assigned := b.Assume()
							b.Iff()
							b.Forward(
								"labels carrying the retagged labels carry the labels read and the label of g",
								func(c *Argument, tagged Fact) {
									legwise := c.Have(
										"leg by leg, g having at the picked assignment its value at x",
										"∀j:num. «pulled»(y, j) = COND(j = n, number_label(g(x)), «read»(x, j))",
										By(picked.At(x), tagged, assigned))
									onReadLegs := c.Have(
										"on the read legs, legs of E, the cut carries the labels read",
										"∀j:num. "+
											"    COND(j < n + 1, COND(«legs»(j) < E.legs, y(«legs»(j)), λk:num. 0), λk:num. 0) = «read»(x, j)",
										Derive(func(d *Argument) {
											j := d.FixAs[Nat]("j")
											d.Cases(d.TermAs[Bool]("j < n"))
											d.When(
												"a read leg is a leg of E",
												func(e *Argument, below Fact) {
													e.Show(
														"where the cut carries the label of y",
														ByArith(legwise.At(j), atSite.At(j), below))
												})
											d.Otherwise(
												"the new leg is no leg of E, and nothing is read past the read legs",
												func(e *Argument, notBelow Fact) {
													e.Show(
														"the empty label on both sides",
														ByArith(notBelow))
												})
										}))
									c.Show(
										"and on the new leg the label of g(x)",
										ByArith(legwise.At(n), onReadLegs))
								})
							b.Backward(
								"and conversely",
								func(c *Argument, both Fact) {
									parts := c.Conjuncts(
										both,
										"cut to the legs of E, y carries on the legs the labels read",
										"on the new leg y carries the label of g(x)")
									legwise := c.Have(
										"leg by leg y carries the labels read with the label of g(x) added",
										"∀j:num. «pulled»(y, j) = COND(j = n, number_label(g(x)), «read»(x, j))",
										Derive(func(d *Argument) {
											j := d.FixAs[Nat]("j")
											atLeg := d.Have(
												"the cut carries at j the label read",
												"COND(j < n + 1, COND(«legs»(j) < E.legs, y(«legs»(j)), λk:num. 0), λk:num. 0) = «read»(x, j)",
												By(parts[0]))
											d.Cases(d.TermAs[Bool]("j < n"))
											d.When(
												"a read leg is a leg of E",
												func(e *Argument, below Fact) {
													e.Show(
														"where the cut carries the label of y",
														ByArith(atSite.At(j), below, parts[1], atLeg))
												})
											d.Otherwise(
												"past the read legs only the new leg carries a label",
												func(e *Argument, notBelow Fact) {
													e.Show(
														"the label of g(x)",
														ByArith(notBelow, parts[1], atLeg))
												})
										}))
									c.Show(
										"which are the retagged labels, g having at the picked assignment its value at x",
										By(picked.At(x), legwise, assigned))
								})
						}))
					tapWordRead := arg.Have(
						"labels read the tap's word past the legs of E exactly when they "+
							"carry the label of g on the new leg and the empty label past it",
						"∀x:(num → num). ∀y:(num → num → num). "+
							"    (λj:num. y(E.legs + j)) = (λj:num. COND(j = 0, number_label(g(x)), λk:num. 0)) ⇔ "+
							"    y(E.legs) = number_label(g(x)) ∧ (∀j:num. E.legs + 1 ≤ j ⇒ y(j) = λk:num. 0)",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Nat]]("x")
							b.FixAs[Fun2[Nat, Nat, Nat]]("y")
							b.Iff()
							b.Forward(
								"labels reading the word",
								func(c *Argument, isWord Fact) {
									legwise := c.Have(
										"leg by leg",
										"∀j:num. y(E.legs + j) = COND(j = 0, number_label(g(x)), λk:num. 0)",
										By(isWord))
									onNewLeg := c.Have(
										"on the new leg, the first of the word, the label of g(x)",
										"y(E.legs) = number_label(g(x))",
										ByArith(legwise.At(c.TermAs[Nat]("0"))))
									pastIt := c.Have(
										"and past it the empty label",
										"∀j:num. E.legs + 1 ≤ j ⇒ y(j) = λk:num. 0",
										Derive(func(d *Argument) {
											d.FixAs[Nat]("j")
											beyond := d.Assume()
											offset := d.Have(
												"j is a leg of the word past its first",
												"E.legs + (j - E.legs) = j ∧ j - E.legs ≠ 0",
												ByArith(beyond))
											d.Show(
												"where the word carries the empty label",
												By(Normalized, legwise.At(d.TermAs[Nat]("j - E.legs")), offset))
										}))
									c.Show(
										"the two together",
										By(onNewLeg, pastIt))
								})
							b.Backward(
								"and conversely",
								func(c *Argument, both Fact) {
									parts := c.Conjuncts(
										both,
										"y carries the label of g(x) on the new leg",
										"and the empty label past it")
									legwise := c.Have(
										"leg by leg y reads the word",
										"∀j:num. y(E.legs + j) = COND(j = 0, number_label(g(x)), λk:num. 0)",
										Derive(func(d *Argument) {
											d.FixAs[Nat]("j")
											d.Cases(d.TermAs[Bool]("j = 0"))
											d.When(
												"the first leg of the word is the new leg",
												func(e *Argument, isFirst Fact) {
													e.Show(
														"with the label of g(x)",
														ByArith(parts[0], isFirst))
												})
											d.Otherwise(
												"the others lie past it",
												func(e *Argument, notFirst Fact) {
													past := e.Have(
														"a later leg of the word is past the new leg",
														"E.legs + 1 ≤ E.legs + j",
														ByArith(notFirst))
													e.Show(
														"where y carries the empty label",
														By(notFirst, parts[1].At(e.TermAs[Nat]("E.legs + j")), past))
												})
										}))
									c.Show(
										"which is the equation of the two choices of labels",
										By(legwise))
								})
						}))
					tappedFactors := arg.Have(
						"a coefficient of the tapped body is the new word's on the legs times the same factor",
						Statement{
							Binders: "∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
							},
							Conclusion: "«tapped».body(x).coeff(y) = " +
								"«newWord»(x).coeff(λj:num. «pulled»(y, j)) * «factor»(x, y)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
							assigned := b.Assume()
							onLegs := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. «pulled»(y, j)")
							cut := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < E.legs, y(j), λk:num. 0)")
							b.Cases(b.TermAs[Bool](
								"(λj:num. «pulled»(y, j)) = " +
									"λi:num. COND(i = n, number_label(g(«pick»(λi:num. «read»(x, i)))), «read»(x, i))"))
							b.When(
								"where y carries on the legs the labels read with the tap's label added",
								func(c *Argument, tagged Fact) {
									c.Cases(c.TermAs[Bool]("∀j:num. E.legs + 1 ≤ j ⇒ y(j) = λk:num. 0"))
									c.When(
										"and the empty label past the new leg",
										func(d *Argument, empty Fact) {
											ones := d.Have(
												"the tap's word, the old word on the cut of y and the new word have the coefficient one",
												"«tapWord»(x).coeff(λj:num. y(E.legs + j)) = K.one ∧ "+
													"«oldWord»(x).coeff( "+
													"    λj:num. COND(j < n + 1, COND(«legs»(j) < E.legs, y(«legs»(j)), λk:num. 0), λk:num. 0)) = "+
													"K.one ∧ "+
													"«newWord»(x).coeff(λj:num. «pulled»(y, j)) = K.one",
												By(
													tapWordRead.At(x, y),
													retagRead.At(x, y),
													tappedCoeff.At(x, y),
													wordData.At(
														x,
														d.TermAs[Fun2[Nat, Nat, Nat]](
															"λj:num. COND(j < n + 1, COND(«legs»(j) < E.legs, y(«legs»(j)), λk:num. 0), λk:num. 0)")),
													wordData.At(x, onLegs),
													empty,
													tagged,
													assigned))
											d.Show(
												"so both sides are E's coefficient at the cut of y, where the factor reads what it reads at y",
												ByArith(
													isField,
													factorInField.At(x, cut),
													factorCut.At(x, y),
													bodyFactors.At(x, cut),
													tappedCoeff.At(x, y),
													empty,
													assigned,
													ones))
										})
									c.Otherwise(
										"but some label past the new leg",
										func(d *Argument, notEmpty Fact) {
											zeros := d.Have(
												"the tap's word has the coefficient zero, and the factor vanishes",
												"«tapWord»(x).coeff(λj:num. y(E.legs + j)) = K.zero ∧ «factor»(x, y) = K.zero",
												By(notEmpty, tapWordRead.At(x, y), factorSupport.At(x, y), tappedCoeff.At(x, y), baseAssigned))
											d.Show(
												"so both sides are zero",
												ByArith(
													isField,
													tappedCoeff.At(x, y),
													wordData.At(x, onLegs),
													tagged,
													assigned,
													zeros,
													context,
													cone_context.ConeCoeffInField.At(K, ν, E, x, cut)))
										})
								})
							b.Otherwise(
								"elsewhere the new word has the coefficient zero",
								func(c *Argument, notTagged Fact) {
									oneVanishes := c.Have(
										"and so has E's body on the cut of y, or the tap's word",
										"E.body(x).coeff(λj:num. COND(j < E.legs, y(j), λk:num. 0)) = K.zero ∨ "+
											"«tapWord»(x).coeff(λj:num. y(E.legs + j)) = K.zero",
										By(
											notTagged,
											tapWordRead.At(x, y),
											retagRead.At(x, y),
											pulledIsRead.At(x, cut),
											tappedCoeff.At(x, y),
											assigned))
									newVanishes := c.Have(
										"the new word's coefficient is zero off its own labels",
										"«newWord»(x).coeff(λj:num. «pulled»(y, j)) = K.zero",
										By(notTagged, wordData.At(x, onLegs)))
									c.Show(
										"either way both sides are zero",
										oneVanishes.SplitDisj(
											LeftHolds(
												"the coefficient of E's body vanishes",
												Given(func(d *Argument, bodyZero Fact) {
													wordInField := d.Have(
														"the tap's word's coefficient, one or zero, lies in K",
														"«tapWord»(x).coeff(λj:num. y(E.legs + j)) ∈ K.carrier",
														By(comm_ring.OneIn.Read(fieldRing), comm_ring.ZeroIn.Read(fieldRing), tappedCoeff.At(x, y)))
													d.Show(
														"zero times it is zero",
														ByArith(isField, factorInField.At(x, y), tappedCoeff.At(x, y), bodyZero, newVanishes, wordInField))
												})),
											RightHolds(
												"the coefficient of the tap's word vanishes",
												Given(func(d *Argument, wordZero Fact) {
													d.Show(
														"a coefficient of E's body, in K, times zero is zero",
														ByArith(
															isField,
															factorInField.At(x, y),
															tappedCoeff.At(x, y),
															newVanishes,
															wordZero,
															assigned,
															context,
															cone_context.ConeCoeffInField.At(K, ν, E, x, cut)))
												}))))
								})
						}))

					arg.Show(
						"the factor, and the two bodies as their words times it",
						By(factorInField, factorLocal, bodyFactors, tappedFactors))
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					E *Expr[ConeContext[A]],
					n *Expr[Nat],
					ρ *Arrow[Nat, Nat],
					v *Expr[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]],
					g *Arrow[Fun[Nat, Nat], Nat],
					a *Arrow[Nat, Real],
					isField, integralOne Fact,
					context cone_context.ConeContextFact[on.K],
					injective Fact,
					atSite Fact,
					reads Fact,
					finitely Fact,
					determined Fact,
				) {
					// The lift: the restriction of the words is one of the bodies, on the sites of the tapped
					// context's legs.
					fieldRing := field.RingOn.Read(isField)
					tapLegs := arg.Have(
						"the tapped context has the legs of E at their sites and one more leg, at a",
						"«tapped».legs = E.legs + 1 ∧ (∀j:num. «tapped».site(j) = COND(j < E.legs, E.site(j), a))",
						By(At(cone_tap.ConeTapFields, K, E, g, a)))
					wordsOnLegsFacts := arg.Conjuncts(
						GroupPremises(
							isField,
							integralOne,
							context,
							reads,
							finitely,
							determined,
							At(wordsOnLegs, K, ν, E, n, ρ, v, g, a)),
						"at the site a an integral map adds the tap's label to the labels "+
							"read and another forgets it, so the old words restrict to the new",
						"a word has its format for labels, and the coefficient one at its own labels, zero elsewhere",
						"past the new leg both formats carry the one empty label",
					)
					wordsRestrict := wordsOnLegsFacts[0]
					wordData := wordsOnLegsFacts[1]
					emptyFormats := wordsOnLegsFacts[2]
					legsOfTapFacts := arg.Conjuncts(
						GroupPremises(
							isField,
							integralOne,
							context,
							injective,
							atSite,
							reads,
							finitely,
							determined,
							At(legsOfTap, K, ν, E, n, ρ, v, g, a)),
						"the read legs and the new leg are distinct",
						"they are legs of the tapped context, at the site a",
						"past the new leg the body of E carries the one empty label",
						"on those legs the body of E carries the old word's labels and the tapped body the new word's",
						"on every other leg the two bodies carry the same labels",
					)
					legsInjective := legsOfTapFacts[0]
					legsAtSite := legsOfTapFacts[1]
					pastLegs := legsOfTapFacts[2]
					legLabels := legsOfTapFacts[3]
					otherLabels := legsOfTapFacts[4]
					factorOffLegsFacts := arg.Conjuncts(
						GroupPremises(
							isField,
							integralOne,
							context,
							injective,
							atSite,
							reads,
							finitely,
							determined,
							At(factorOffLegs, K, ν, E, n, ρ, v, g, a)),
						"the factor has its values in K",
						"and reads only the labels off the legs",
						"a coefficient of E's body is the old word's on the legs times the factor",
						"a coefficient of the tapped body is the new word's on the legs times the same factor",
					)
					factorInField := factorOffLegsFacts[0]
					factorLocal := factorOffLegsFacts[1]
					bodyFactors := factorOffLegsFacts[2]
					tappedFactors := factorOffLegsFacts[3]
					finiteSites := arg.Have(
						"the sites of the tapped context's legs are finitely many",
						"finite(«sites»)",
						By(
							finite_set.FiniteImage.At(
								arg.TermAs[Fun2[Nat, Nat, Real]]("«tapped».site"),
								arg.TermAs[Set[Nat]]("{j:num | j < «tapped».legs}")),
							num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("«tapped».legs"))))
					newLegAtSite := arg.Have(
						"the new leg stands at a",
						"«tapped».site(E.legs) = a ∧ E.legs < «tapped».legs",
						ByArith(tapLegs))
					siteAmongSites := arg.Have(
						"so a is one of those sites",
						"{a} ⊆ «sites»",
						BySets(newLegAtSite))
					legSites := arg.Have(
						"and every leg of the tapped context stands at one of them",
						"∀k:num. k < E.legs + 1 ⇒ «tapped».site(k) ∈ «sites»",
						BySets(tapLegs, set_basic.InImage))
					wordsPastLegs := arg.Have(
						"past the new leg the words carry the one empty label",
						Statement{
							Binders: "∀e:(num → num). ∀j:num.",
							Hypotheses: []string{
								"e ∈ cone_assignments(E)",
								"n + 1 ≤ j",
							},
							Conclusion: "«oldWord»(e).labels(j) = {λk:num. 0} ∧ «newWord»(e).labels(j) = {λk:num. 0}",
						},
						By(wordData, emptyFormats))
					oldWordInField := arg.Have(
						"and the coefficients of the old words, one and zero, lie in K",
						"∀e:(num → num). ∀y:(num → num → num). e ∈ cone_assignments(E) ⇒ «oldWord»(e).coeff(y) ∈ K.carrier",
						By(comm_ring.OneIn.Read(fieldRing), comm_ring.ZeroIn.Read(fieldRing), wordData))
					sameIndex := arg.Have(
						"the two bodies are compared at one assignment: the identity keeps the assignments",
						"∀e:(num → num). e ∈ cone_assignments(E) ⇒ (λx:(num → num). x)(e) ∈ cone_assignments(E)",
						Basic())
					bodyForm := arg.Have(
						"so E's body is of the factor form over the old word, on the legs read and the new leg",
						Statement{
							Binders: "∀x:(num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
							},
							Conclusion: "site_factor_form(field_ring(K), E.body(x), «oldWord»(x), «legs», n + 1, «factor»(x))",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							assigned := b.Assume()
							b.Show(
								"the five clauses of the factor form",
								Unfold(index_placement.SiteFactorFormDef),
								By(
									assigned,
									legsInjective,
									wordsPastLegs.At(x),
									legLabels.At(x),
									factorLocal.At(x),
									bodyFactors.At(x)))
						}))
					tappedForm := arg.Have(
						"and the tapped body over the new word, with the same factor",
						Statement{
							Binders: "∀x:(num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(E)",
							},
							Conclusion: "site_factor_form(field_ring(K), " +
								"    «tapped».body(x), " +
								"    «newWord»(x), " +
								"    «legs», " +
								"    n + 1, " +
								"    «factor»(x))",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							assigned := b.Assume()
							b.Show(
								"the five clauses of the factor form",
								Unfold(index_placement.SiteFactorFormDef),
								By(
									assigned,
									legsInjective,
									wordsPastLegs.At(x),
									legLabels.At(x),
									factorLocal.At(x),
									tappedFactors.At(x)))
						}))
					lifted := arg.Have(
						"each body is its word on the legs times one factor reading the "+
							"other legs, so the restriction lifts from the words to the bodies",
						"truncation_restriction(K, "+
							"    ν, "+
							"    «sites», "+
							"    cone_assignments(E), "+
							"    λx:(num → num). «tapped».body(x), "+
							"    «tapped».site, "+
							"    λx:(num → num). E.body(x), "+
							"    «tapped».site)",
						By(
							factorInField,
							bodyForm,
							tappedForm,
							cone_context.ConeOneFormat.Read(context),
							otherLabels,
							pastLegs,
							legsAtSite,
							isField,
							integralOne,
							oldWordInField,
							finiteSites,
							siteAmongSites,
							legSites,
							wordsRestrict,
							sameIndex,
							At(
								truncation_restriction.TruncationRestrictionFactor,
								K,
								ν,
								arg.TermAs[Set[Fun[Nat, Real]]]("{a}"),
								arg.TermAs[Set[Fun[Nat, Real]]]("«sites»"),
								arg.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(E)"),
								arg.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(E)"),
								arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«oldWord»"),
								arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«newWord»"),
								arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). E.body(x)"),
								arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). «tapped».body(x)"),
								arg.TermAs[Fun2[Nat, Nat, Real]]("λj:num. a"),
								arg.TermAs[Fun2[Nat, Nat, Real]]("«tapped».site"),
								arg.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λx:(num → num). x"),
								arg.TermAs[Fun[Nat, Nat]]("«legs»"),
								arg.TermAs[Nat]("n + 1"),
								arg.TermAs[Nat]("E.legs + 1"),
								arg.TermAs[Fun2[Fun[Nat, Nat], Op[Nat], A]]("«factor»"))))
					sameGrouping := arg.Have(
						"a truncation of E's body is grouped alike by the sites of the tapped context and by E's",
						Statement{
							Binders: "∀m:num. ∀e:(num → num).",
							Hypotheses: []string{
								"e ∈ cone_assignments(E)",
							},
							Conclusion: "site_group(field_ring(K), " +
								"    site_truncate(field_ring(K), m, E.body(e)), " +
								"    «tapped».site) = " +
								"site_group(field_ring(K), site_truncate(field_ring(K), m, E.body(e)), E.site)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("m")
							e := b.FixAs[Fun[Nat, Nat]]("e")
							assigned := b.Assume()
							emptyOffLegs := b.Have(
								"off the legs of E the truncation carries the one empty label",
								Statement{
									Binders: "∀i:num.",
									Hypotheses: []string{
										"i ∉ {i:num | i < E.legs}",
									},
									Conclusion: "site_truncate(field_ring(K), m, E.body(e)).labels(i) = {λk:num. 0}",
								},
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									offLeg := c.Assume()
									c.Show(
										"as E's body does, a truncation keeping a finite set of labels",
										By(
											offLeg,
											assigned,
											context,
											cone_context.ConeBodyOffLegs.At(K, ν, E, e, i),
											finite_set.FiniteSing.At(c.TermAs[Fun[Nat, Nat]]("λk:num. 0")),
											tensor_family.SiteTruncateDef,
											site_tensor.SiteLabelsDef))
								}))
							sameSites := b.Have(
								"on the legs of E the tapped context keeps E's sites",
								"∀i:num. i ∈ {i:num | i < E.legs} ⇒ «tapped».site(i) = E.site(i)",
								By(tapLegs))
							b.Show(
								"so the two groupings are one",
								By(
									emptyOffLegs,
									sameSites,
									index_placement.GroupCongruence.At(
										b.TermAs[RingOps[A]]("field_ring(K)"),
										b.TermAs[Set[Nat]]("{i:num | i < E.legs}"),
										b.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), m, E.body(e))"),
										b.TermAs[Fun2[Nat, Nat, Real]]("«tapped».site"),
										b.TermAs[Fun2[Nat, Nat, Real]]("E.site"))))
						}))
					arg.Show(
						"the legs of E standing at their own sites, the restriction is the one claimed",
						Derive(func(b *Argument) {
							levels := b.Have(
								"each level of the tapped bodies is a restriction of a "+
									"level of E's bodies, grouped by the tapped context's sites",
								"∀k:num. ∃m:num. "+
									"    simultaneous_restriction(K, "+
									"        ν, "+
									"        «sites», "+
									"        cone_assignments(E), "+
									"        λe:(num → num). "+
									"            site_group(field_ring(K), "+
									"                site_truncate(field_ring(K), k, «tapped».body(e)), "+
									"                «tapped».site), "+
									"        λe:(num → num). "+
									"            site_group(field_ring(K), site_truncate(field_ring(K), m, E.body(e)), «tapped».site))",
								By(lifted, truncation_restriction.TruncationRestrictionDef))
							regrouped := b.Have(
								"and so it is with E's bodies grouped by E's own sites",
								"∀k:num. ∃m:num. "+
									"    simultaneous_restriction(K, "+
									"        ν, "+
									"        «sites», "+
									"        cone_assignments(E), "+
									"        λe:(num → num). "+
									"            site_group(field_ring(K), "+
									"                site_truncate(field_ring(K), k, «tapped».body(e)), "+
									"                «tapped».site), "+
									"        λe:(num → num). "+
									"            site_group(field_ring(K), site_truncate(field_ring(K), m, E.body(e)), E.site))",
								Derive(func(c *Argument) {
									k := c.FixAs[Nat]("k")
									m, atLevel := c.UnpackAs[Nat](levels.At(k), "m")
									c.Take(m)
									c.Show(
										"the two families agree on the assignments",
										By(
											sameGrouping.At(m),
											atLevel,
											simultaneous_restriction.SimultaneousRestrictionOnIndexSet.At(
												K,
												ν,
												c.TermAs[Set[Fun[Nat, Real]]]("«sites»"),
												c.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(E)"),
												c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
													"λe:(num → num). "+
														"    site_group(field_ring(K), site_truncate(field_ring(K), k, «tapped».body(e)), «tapped».site)"),
												c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
													"λe:(num → num). "+
														"    site_group(field_ring(K), site_truncate(field_ring(K), m, E.body(e)), «tapped».site)"),
												c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
													"λe:(num → num). "+
														"    site_group(field_ring(K), site_truncate(field_ring(K), k, «tapped».body(e)), «tapped».site)"),
												c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
													"λe:(num → num). site_group(field_ring(K), site_truncate(field_ring(K), m, E.body(e)), E.site)"))))
								}))
							b.Show(
								"which is the restriction through truncations",
								By(regrouped, truncation_restriction.TruncationRestrictionDef))
						}))
				})
		}),
})}

// ConeSiteReadTapRearValue — a value read off legs of a context that all stand at one site a,
// each leg with finitely many labels, is tapped at a at no cost to the value at any radius: the
// bodies of the tapped context are a restriction through truncations of the bodies of the context
// (ConeSiteReadTapRestriction), so its value at the radius is at most the context's
// (cone_restriction.ConeValueRestriction), and a tap does not lower the value at a radius (cone_tap.ConeTapMonotone).
var ConeSiteReadTapRearValue = coneSiteReadTapRearValueThm{family.Add(registry.ProofEntry{
	Name: "ConeSiteReadTapRearValue",
	Key:  "prop_8681c2daf0ddb186",
	Reading: "The value at a radius is the supremum over the " +
		"truncations: the tap is free there already, before the radius grows.",
	Build: family.Theorem(Statement{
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
			"∀i:num. ∀x:(num → num). i < n ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(ρ(i)))",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E) ∧ (∀i:num. i < n ⇒ v(i, x) = v(i, y)) ⇒ " +
				"    g(x) = g(y)",
		},
		Conclusion: "cone_rear_value(K, p, «tapped», r) = cone_rear_value(K, p, E, r)",
		Abbrev: Abbrev{
			{Name: "tapped", Text: "cone_tap(K, E, g, a)"},
			{Name: "sites", Text: "image(«tapped».site, {j:num | j < «tapped».legs})"},
		},
	}, func(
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
		functional Fact,
		context cone_context.ConeContextFact[on.K],
		inPlane, injective, atSite, reads, finitely, determined Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		integralOne := arg.Have(
			"ν, the logarithm of an absolute value, is at most 0 at 1",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
		tappedContext := arg.Have(
			"the tapped context is a context",
			"cone_context_on(K, ν, «tapped»)",
			By(isField, context, inPlane, At(cone_tap.ConeTapStructure, K, ν, E, g, a)))
		variables := arg.Have(
			"with the variables of E, their alphabets and their sectors",
			"«tapped».arity = E.arity ∧ "+
				"(∀i:num. i < E.arity ⇒ «tapped».alphabet(i) = E.alphabet(i) ∧ «tapped».sector(i) = E.sector(i))",
			By(At(cone_tap.ConeTapFields, K, E, g, a)))
		restricted := arg.Have(
			"its bodies are a restriction through truncations of the bodies of E on the sites of its legs",
			"truncation_restriction(K, "+
				"    ν, "+
				"    «sites», "+
				"    cone_assignments(E), "+
				"    λx:(num → num). «tapped».body(x), "+
				"    «tapped».site, "+
				"    λx:(num → num). E.body(x), "+
				"    E.site)",
			By(
				isField,
				integralOne,
				context,
				injective,
				atSite,
				reads,
				finitely,
				determined,
				At(ConeSiteReadTapRestriction, K, ν, E, n, ρ, v, g, a)))
		sitesInPlane := arg.Have(
			"the sites of its legs lie in the plane",
			"«sites» ⊆ vec_plane",
			BySets(cone_context.ConeLegsInPlane.Read(tappedContext), set_basic.InImage))
		below := arg.Have(
			"so at the radius r the tapped context is worth at most E",
			"cone_rear_value(K, p, «tapped», r) ≤ cone_rear_value(K, p, E, r)",
			By(
				functional,
				context,
				tappedContext,
				variables,
				sitesInPlane,
				restricted,
				cone_restriction.ConeValueRestriction.At(
					K,
					ν,
					p,
					E,
					arg.TermAs[ConeContext[A]]("«tapped»"),
					arg.TermAs[Set[Fun[Nat, Real]]]("«sites»"))))
		above := arg.Have(
			"and a tap does not lower the value at a radius",
			"cone_rear_value(K, p, E, r) ≤ cone_rear_value(K, p, «tapped», r)",
			By(functional, context, inPlane, At(cone_tap.ConeTapMonotone, K, ν, p, E, g, a)))
		arg.Show(
			"the two values at r are equal",
			ByArith(below, above))
	}),
})}

// ConeSiteReadTapFree — a value read off legs of a context that all stand at one site a, each leg
// with finitely many labels, is tapped at a at no cost: the bodies of the tapped context are a
// restriction through truncations of the bodies of the context (ConeSiteReadTapRestriction), so its
// value is at most the context's (cone_restriction.ConeValueRestriction), and a tap does not lower the value
// (cone_tap.ConeTapMonotone).
var ConeSiteReadTapFree = coneSiteReadTapFreeThm{family.Add(registry.ProofEntry{
	Name: "ConeSiteReadTapFree",
	Key:  "prop_268725aadb8a67ec",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀E:cone_context(A). " +
			"∀n:num. " +
			"∀ρ:(num → num). " +
			"∀v:(num → (num → num) → num → num). " +
			"∀g:((num → num) → num). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, E)",
			"a ∈ vec_plane",
			"injective_on({i:num | i < n}, ρ)",
			"∀i:num. i < n ⇒ ρ(i) < E.legs ∧ E.site(ρ(i)) = a",
			"∀i:num. ∀x:(num → num). ∀y:(num → num → num). " +
				"    i < n ∧ x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero ⇒ y(ρ(i)) = v(i, x)",
			"∀i:num. ∀x:(num → num). i < n ∧ x ∈ cone_assignments(E) ⇒ finite(E.body(x).labels(ρ(i)))",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(E) ∧ y ∈ cone_assignments(E) ∧ (∀i:num. i < n ⇒ v(i, x) = v(i, y)) ⇒ " +
				"    g(x) = g(y)",
		},
		Conclusion: "cone_value(K, p, «tap») = cone_value(K, p, E)",
		Abbrev: Abbrev{
			// E with g tapped at a.
			{Name: "tap", Text: "cone_tap(K, E, g, a)"},
			// The sites of the tapped context's legs.
			{Name: "sites", Text: "image(«tap».site, {j:num | j < «tap».legs})"},
		},
	}, func(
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
		functional, context, inPlane, injective, atSite, reads, finitely, determined Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		integralOne := arg.Have(
			"ν, the logarithm of an absolute value, is at most 0 at 1",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
		tappedContext := arg.Have(
			"E with the tap of g at a is a context",
			"cone_context_on(K, ν, «tap»)",
			By(isField, context, inPlane, At(cone_tap.ConeTapStructure, K, ν, E, g, a)))
		variables := arg.Have(
			"with the variables of E, their alphabets and their sectors",
			"«tap».arity = E.arity ∧ "+
				"(∀i:num. i < E.arity ⇒ «tap».alphabet(i) = E.alphabet(i) ∧ «tap».sector(i) = E.sector(i))",
			By(At(cone_tap.ConeTapFields, K, E, g, a)))
		restricted := arg.Have(
			"its bodies are a restriction through truncations of the bodies of E on the sites of its legs",
			"truncation_restriction(K, "+
				"    ν, "+
				"    «sites», "+
				"    cone_assignments(E), "+
				"    λx:(num → num). «tap».body(x), "+
				"    «tap».site, "+
				"    λx:(num → num). E.body(x), "+
				"    E.site)",
			By(
				isField,
				integralOne,
				context,
				injective,
				atSite,
				reads,
				finitely,
				determined,
				At(ConeSiteReadTapRestriction, K, ν, E, n, ρ, v, g, a)))
		sitesInPlane := arg.Have(
			"the sites of its legs lie in the plane",
			"«sites» ⊆ vec_plane",
			BySets(cone_context.ConeLegsInPlane.Read(tappedContext), set_basic.InImage))
		below := arg.Have(
			"so the tapped context is worth at most E",
			"cone_value(K, p, «tap») ≤ cone_value(K, p, E)",
			By(
				functional,
				context,
				tappedContext,
				variables,
				sitesInPlane,
				restricted,
				cone_restriction.ConeValueRestriction.At(
					K,
					ν,
					p,
					E,
					arg.TermAs[ConeContext[A]]("«tap»"),
					arg.TermAs[Set[Fun[Nat, Real]]]("«sites»"))))
		above := arg.Have(
			"and a tap does not lower the value",
			"cone_value(K, p, E) ≤ cone_value(K, p, «tap»)",
			By(functional, context, inPlane, At(cone_tap.ConeTapMonotone, K, ν, p, E, g, a)))
		arg.Show(
			"the two values are equal",
			ByArith(below, above))
	}),
})}
