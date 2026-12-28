package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshMappedDigitOnlyCost preserves the cost of a list whose inputs are
// functions of fresh coordinates when separating digits replace the coordinate
// legs. The digits recover each coordinate, so both windows supply its image
// at depth zero. The input sectors need agree only at active coordinates.
var FreshMappedDigitOnlyCost = freshMappedDigitOnlyCostThm{family.Add(registry.ProofEntry{
	Name: "FreshMappedDigitOnlyCost",
	Key:  "prop_2c00b86ab990ed6e",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀a:num. " +
			"∀S S₁:(num → prod(real, real)). " +
			"∀B:(num → group_ops(num)). " +
			"∀R:window_test. " +
			"∀r:(num → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀v:(num → num → num). " +
			"∀Y:(num → group_ops(num)). " +
			"∀g:(num → num → num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"∀l:num. l < a ⇒ S₁(l) = S(l)",
			"∀l:num. l < a ⇒ abelian_group_on(B(l)) ∧ finite(«Q»(l)) ∧ fst(S(l)) < snd(S(l))",
			"R.arity = a",
			"R.alphabet = «Q»",
			"R.sector = S",
			"R.site = «origin»",
			"probe_limit_context(U, K, ν, «P»)",
			"∀j:num. " +
				"    j < R.legs ⇒ " +
				"    r(j) < a ∧ " +
				"    abelian_group_on(X(j)) ∧ " +
				"    finite(X(j).carrier) ∧ " +
				"    image(v(j), «Q»(r(j))) = X(j).carrier ∧ " +
				"    R.tapped(j) = λx:(num → num). v(j, x(r(j)))",
			"∀l:num. " +
				"    l < a ⇒ " +
				"    ∃m:num. ∃w:(num → num). " +
				"        (∀j:num. j < m ⇒ w(j) < R.legs ∧ r(w(j)) = l) ∧ " +
				"        (∀u b:num. u ∈ «Q»(l) ∧ b ∈ «Q»(l) ∧ (∀j:num. j < m ⇒ v(w(j), u) = v(w(j), b)) ⇒ u = b)",
			"∀l:num. " +
				"    l < a ⇒ " +
				"    abelian_group_on(Y(l)) ∧ finite(Y(l).carrier) ∧ (∀u:num. u ∈ «Q»(l) ⇒ g(l, u) ∈ Y(l).carrier)",
			"term_list_on(U, K, ν, p, «C», «V», S₁, «leaf», «N», t, F, k)",
		},
		Conclusion: "term_list_on(U, K, ν, p, «P», «V», S₁, «leaf», «N», t, F, k) ∧ " +
			"ultra_equal(U, " +
			"    term_list_cost(U, K, ν, p, «P», «V», S₁, «leaf», t, F, k), " +
			"    term_list_cost(U, K, ν, p, «C», «V», S₁, «leaf», t, F, k))",
		Abbrev: Abbrev{
			{Name: "W", Text: "λi:D. window_test_body(K(i), T)"},
			{Name: "coordinate", Text: "λi:D. λx:(num → num). x(l)"},
			{Name: "value", Text: "λi:D. λx:(num → num). g(x(l))"},
			{Name: "baseTap", Text: "λi:D. probe_tap(K(i), B, T.sector(l), depth_site(&0))"},
			{Name: "imageTap", Text: "λi:D. probe_tap(K(i), Y, T.sector(l), depth_site(&0))"},
			{Name: "Q", Text: "λl:num. B(l).carrier"},
			{Name: "C", Text: "λi:D. fresh_context(K(i), a, «Q», S)"},
			{Name: "P", Text: "λi:D. window_test_body(K(i), R)"},
			{Name: "N", Text: "{j:num | j < a}"},
			{Name: "origin", Text: "λj:num. depth_site(&0)"},
			{Name: "Z", Text: "λl:num. λi:D. B(l)"},
			{Name: "read", Text: "λl:num. λi:D. λx:(num → num). x(l)"},
			{Name: "tap", Text: "λl:num. λi:D. probe_tap(K(i), B(l), S(l), depth_site(&0))"},
			{Name: "I", Text: "λj:num. S(r(j))"},
			{Name: "digit", Text: "λj:num. λi:D. probe_tap(K(i), X(j), S(r(j)), depth_site(&0))"},
			{Name: "V", Text: "λl:num. λi:D. Y(l)"},
			{Name: "leaf", Text: "λl:num. λi:D. λx:(num → num). g(l, x(l))"},
			{Name: "mapped", Text: "λl:num. λi:D. probe_tap(K(i), Y(l), S₁(l), depth_site(&0))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			mapReading := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀T:window_test. " +
					"∀l:num. " +
					"∀B Y:group_ops(num). " +
					"∀g:(num → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_context(U, K, ν, «W»)",
					"l < T.arity",
					"T.alphabet(l) = B.carrier",
					"fst(T.sector(l)) < snd(T.sector(l))",
					"abelian_group_on(B)",
					"finite(B.carrier)",
					"abelian_group_on(Y)",
					"finite(Y.carrier)",
					"∀u:num. u ∈ B.carrier ⇒ g(u) ∈ Y.carrier",
					"probe_limit_argument(U, «W», λi:D. B, λi:D. T.sector(l), «coordinate»)",
					"probe_limit_supplied(U, K, ν, p, «W», «baseTap», «coordinate»)",
				},
				Conclusion: "probe_limit_tempered(U, K, ν, p, «W», λi:D. Y, T.sector(l), «value») ∧ " +
					"probe_limit_supplied(U, K, ν, p, «W», «imageTap», «value»)",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					T *Expr[WindowTest],
					l *Expr[Nat],
					B, Y *Expr[GroupOps[Nat]],
					g *Arrow[Nat, Nat],
					system, context, active, alphabet, width, baseGroup, baseFinite Fact,
					targetGroup, targetFinite, maps, argument, supplied Fact,
				) {
					all := a.Have(
						"The ultrafilter contains the full index set",
						"𝕌⟨A:D⟩ ∈ U",
						BySets(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p), ultrafilter.UltraOnDef.At(U)))
					pointwise := a.Have(
						"The sector fixes the letter, whose image belongs to the target group",
						"∀i:D. "+
							"    probe_argument(«W»(i), Y, T.sector(l), «value»(i)) ∧ "+
							"    (∀x:(num → num). x ∈ cone_assignments(«W»(i)) ⇒ «value»(i, x) ∈ Y.carrier)",
						Derive(func(b *Argument) {
							i := b.FixAs[D]("i")
							b.Show(
								"Apply the same function to equal letters",
								Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
								By(
									maps,
									active,
									alphabet,
									WindowTestVariable.At(K.Apply(i), T, l),
									cone_context.ConeTypeDef.At(
										b.TermAs[ConeContext[A]]("«W»(i)"),
										b.TermAs[Prod[Real, Real]]("T.sector(l)"),
										b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«coordinate»(i)"))))
						}))
					image := a.Have(
						"The coordinate tap supplies its image at the same site",
						"probe_limit_supplied(U, K, ν, p, «W», «imageTap», «value»)",
						BySets(
							baseGroup,
							targetGroup,
							baseFinite,
							targetFinite,
							pointwise,
							width,
							all,
							context,
							system,
							argument,
							supplied,
							plane_sector.DepthSiteInPlane.At(a.TermAs[Real]("&0")),
							probe_limit.ProbeLimitTapImageSupplied.At(
								U, K, ν, p,
								a.TermAs[Fun[D, ConeContext[A]]]("«W»"),
								a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. B"),
								a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y"),
								a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. T.sector(l)"),
								a.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(&0)"),
								a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«coordinate»"),
								a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«value»"))))
					a.Show(
						"The tap at depth zero witnesses tempering",
						Simp(Fwd(term_circuit.ProbeLimitTemperedDef), Fwd(probe_limit.ProbeLimitArgumentDef)),
						BySets(targetGroup, targetFinite, pointwise, width, all, image))
				})
			return ctx.Theorem(headline, func(
				arg *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				a *Expr[Nat],
				S, S1 *Arrow[Nat, Prod[Real, Real]],
				B *Arrow[Nat, GroupOps[Nat]],
				R *Expr[WindowTest],
				r *Arrow[Nat, Nat],
				X *Arrow[Nat, GroupOps[Nat]],
				v *Arrow2[Nat, Nat, Nat],
				Y *Arrow[Nat, GroupOps[Nat]],
				g *Arrow2[Nat, Nat, Nat],
				t *Arrow[Nat, GateTerm[D]],
				F *Arrow2[D, Nat, ConeProbe[A]],
				k *Expr[Nat],
				system, agree, inputs, arity, alphabet, sectors, sites, context, digits, separates, maps, list Fact,
			) {
				inhabited := arg.Have(
					"Every input alphabet contains its identity",
					"∀l:num. l < a ⇒ «Q»(l) ≠ ∅",
					Derive(func(b *Argument) {
						l := b.FixAs[Nat]("l")
						active := b.Assume()
						b.Show(
							"Take the identity in the underlying group",
							Simp(Rev(set_basic.MemberNotEmpty)),
							Witness(b.TermAs[Nat]("B(l).one")),
							By(inputs.At(l), active, abelian_group.GroupOn.At(B.Apply(l)), group.OneIn.At(B.Apply(l))))
					}))
				recovered := arg.Have(
					"The separating digit lists supply every original coordinate with its full range",
					Statement{
						Binders:    "∀l:num.",
						Hypotheses: []string{"l < a"},
						Conclusion: "(∀i:D. image(λx:(num → num). x(l), cone_assignments(«P»(i))) = «Q»(l)) ∧ " +
							"probe_limit_on(U, K, ν, «Z»(l), λi:D. S(l), «tap»(l)) ∧ " +
							"probe_limit_argument(U, «P», «Z»(l), λi:D. S(l), «read»(l)) ∧ " +
							"probe_limit_supplied(U, K, ν, p, «P», «tap»(l), «read»(l))",
					},
					Derive(func(b *Argument) {
						l := b.FixAs[Nat]("l")
						active := b.Assume()
						m, w, selected := b.Unpack2As[Nat, Fun[Nat, Nat]](GroupPremises(active, separates.At(l)), "m", "w")
						selection := b.Conjuncts(
							selected,
							"Every selected leg reads this coordinate",
							"The selected values separate letters")
						legs := b.Have(
							"Each selected digit is read at the origin in its own finite group",
							Statement{
								Binders:    "∀j:num.",
								Hypotheses: []string{"j < m"},
								Conclusion: "w(j) < R.legs ∧ " +
									"R.tapped(w(j)) = (λx:(num → num). v(w(j), x(l))) ∧ " +
									"R.site(w(j)) = depth_site(&0) ∧ " +
									"abelian_group_on(X(w(j))) ∧ " +
									"finite(X(w(j)).carrier) ∧ " +
									"(∀u:num. u ∈ R.alphabet(l) ⇒ v(w(j), u) ∈ X(w(j)).carrier)",
							},
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								inside := c.Assume()
								c.Show(
									"The digit at the selected leg maps the coordinate alphabet onto its group",
									Simp(Fwd(alphabet), Fwd(sites)),
									BySets(inside, selection[0].At(j), digits.At(c.TermAs[Nat]("w(j)"))))
							}))
						onto := b.Have(
							"Every input letter occurs on some assignment of the digit window",
							"∀i:D. image(λx:(num → num). x(l), cone_assignments(«P»(i))) = «Q»(l)",
							Derive(func(c *Argument) {
								i := c.FixAs[D]("i")
								c.Show(
									"Read the identity on the full alphabet",
									BySets(
										active,
										alphabet,
										arity,
										inhabited,
										WindowDigitRange.At(K.Apply(i), R, l, c.TermAs[Fun[Nat, Nat]]("λu:num. u"))))
							}))
						unique := b.Have(
							"The digit window has exactly the alphabet on which the selected digits separate",
							"l < R.arity ∧ "+
								"R.alphabet(l) ⊆ «Q»(l) ∧ "+
								"(∀u b:num. "+
								"    u ∈ R.alphabet(l) ∧ b ∈ R.alphabet(l) ∧ (∀j:num. j < m ⇒ v(w(j), u) = v(w(j), b)) ⇒ u = b)",
							Simp(Fwd(alphabet), Fwd(arity)),
							BySets(active, selection[1]))
						b.Show(
							"Decode the coordinate from its selected digits",
							By(
								onto,
								legs,
								active,
								sectors,
								unique,
								context,
								system,
								inputs.At(l),
								WindowDigitInverse.At(
									U,
									K,
									ν,
									p,
									R,
									l,
									m,
									B.Apply(l),
									b.TermAs[Fun[Nat, GroupOps[Nat]]]("λj:num. X(w(j))"),
									b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. v(w(j))"),
									w)))
					}))
				C := arg.TermAs[Fun[D, ConeContext[A]]]("«C»")
				V := arg.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("«V»")
				leaf := arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«leaf»")
				N := arg.TermAs[Set[Nat]]("«N»")
				tempered := arg.Have(
					"The decoded letter gives a tempered input in the prescribed sector",
					"∀l:num. l ∈ «N» ⇒ probe_limit_tempered(U, K, ν, p, «P», «V»(l), S₁(l), «leaf»(l))",
					Derive(func(b *Argument) {
						l := b.FixAs[Nat]("l")
						active := b.Assume()
						b.Show(
							"Apply the input function to the recovered coordinate",
							BySets(
								active,
								agree.At(l),
								inputs.At(l),
								maps.At(l),
								recovered.At(l),
								alphabet,
								sectors,
								arity,
								context,
								system,
								At(mapReading, U, K, ν, p, R, l, B.Apply(l), Y.Apply(l), b.TermAs[Fun[Nat, Nat]]("g(l)"))))
					}))
				transferred := arg.Have(
					"Term formation and bounds stay fixed as the input readings change context",
					"term_list_on(U, K, ν, p, «P», «V», S₁, «leaf», «N», t, F, k)",
					Simp(Fwd(term_circuit.TermListOnDef)),
					By(tempered, list, term_circuit.TermListOnDef.At(U, K, ν, p, C, V, S1, leaf, N, t, F, k)))
				fresh := arg.Conjuncts(
					GroupPremises(system, inputs, FreshInputTaps.At(U, K, ν, p, a, B, S)),
					"The fresh context is admissible",
					"The fresh inputs are tempered and supplied at depth zero")
				T, window := arg.UnpackAs[WindowTest](
					GroupPremises(inhabited, FreshContextWindow.At[A](a, arg.TermAs[Fun2[Nat, Nat, Bool]]("«Q»"), S)),
					"T")
				data := arg.Conjuncts(
					window,
					"There is one variable per input",
					"The alphabets are the input carriers",
					"The sectors agree with the inputs",
					"There is one leg per variable",
					"The legs read their coordinates",
					"Every site is at depth zero",
					"There are no masks",
					"There are no windows",
					"The body realizes the fresh context over each field")
				variables, letters, intervals, count, coordinates, origin, body :=
					data[0], data[1], data[2], data[3], data[4], data[5], data[8]
				forward := arg.Have(
					"The fresh window supplies each digit with its prescribed range",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < R.legs"},
						Conclusion: "(∀i:D. image(R.tapped(j), cone_assignments(«W»(i))) = X(j).carrier) ∧ " +
							"probe_limit_on(U, K, ν, λi:D. X(j), λi:D. «I»(j), «digit»(j)) ∧ " +
							"probe_limit_argument(U, «W», λi:D. X(j), λi:D. «I»(j), λi:D. R.tapped(j)) ∧ " +
							"probe_limit_supplied(U, K, ν, p, «W», «digit»(j), λi:D. R.tapped(j))",
					},
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						active := b.Assume()
						leg := b.Have(
							"The source coordinate has its own leg at zero and its letters map into the digit group",
							"probe_limit_context(U, K, ν, «W») ∧ "+
								"(∀l:num. l < T.arity ⇒ T.alphabet(l) ≠ ∅) ∧ "+
								"r(j) < T.arity ∧ "+
								"r(j) < T.legs ∧ "+
								"T.tapped(r(j)) = (λx:(num → num). x(r(j))) ∧ "+
								"T.site(r(j)) = depth_site(&0) ∧ "+
								"(∀u:num. u ∈ T.alphabet(r(j)) ⇒ v(j, u) ∈ X(j).carrier)",
							Simp(Fwd(body), Fwd(coordinates), Fwd(letters), Fwd(origin), Fwd(variables), Fwd(count)),
							BySets(fresh[0], inhabited, active, digits.At(j)))
						reading := b.Have(
							"The digit depends only on its source coordinate",
							"R.tapped(j) = (λx:(num → num). v(j, x(r(j))))",
							By(active, digits.At(j)))
						digit := b.TermAs[Fun[Nat, Nat]]("v(j)")
						onto := b.Have(
							"Every digit value occurs in the fresh window",
							"∀i:D. image(R.tapped(j), cone_assignments(«W»(i))) = X(j).carrier",
							Derive(func(c *Argument) {
								i := c.FixAs[D]("i")
								c.Show(
									"Compute the range on the source alphabet",
									Simp(Fwd(reading)),
									CalcEq(Leg(
										c.TermAs[Set[Nat]]("image(v(j), T.alphabet(r(j)))"),
										"Every source letter occurs",
										By(leg, WindowDigitRange.At(K.Apply(i), T, r.Apply(j), digit))), FinalLeg(
										"The digit maps onto the group carrier",
										Simp(Fwd(letters)),
										By(active, digits.At(j)))))
							}))
						b.Show(
							"Apply the digit map to the coordinate tap",
							By(
								onto,
								active,
								digits.At(j),
								reading,
								intervals,
								leg,
								system,
								WindowDigitTap.At(U, K, ν, p, T, r.Apply(j), X.Apply(j), digit)))
					}))
				backward := arg.Have(
					"The recovered readings supply precisely the legs of the fresh window",
					Statement{
						Binders:    "∀l:num.",
						Hypotheses: []string{"l < T.legs"},
						Conclusion: "(∀i:D. image(T.tapped(l), cone_assignments(«P»(i))) = «Q»(l)) ∧ " +
							"probe_limit_on(U, K, ν, «Z»(l), λi:D. S(l), «tap»(l)) ∧ " +
							"probe_limit_argument(U, «P», «Z»(l), λi:D. S(l), λi:D. T.tapped(l)) ∧ " +
							"probe_limit_supplied(U, K, ν, p, «P», «tap»(l), λi:D. T.tapped(l))",
					},
					Simp(Fwd(coordinates), Fwd(count)),
					By(recovered))
				supply := arg.Have(
					"The fresh window supplies every mapped input at depth zero",
					"∀l:num. l ∈ «N» ⇒ probe_limit_supplied(U, K, ν, p, «W», «mapped»(l), «leaf»(l))",
					Derive(func(b *Argument) {
						l := b.FixAs[Nat]("l")
						active := b.Assume()
						coordinate := b.Have(
							"The fresh coordinate is admissible and supplied at the origin",
							"probe_limit_context(U, K, ν, «W») ∧ "+
								"probe_limit_argument(U, «W», «Z»(l), λi:D. S(l), «read»(l)) ∧ "+
								"probe_limit_supplied(U, K, ν, p, «W», «tap»(l), «read»(l))",
							Simp(Fwd(body)),
							BySets(
								active,
								fresh[0],
								fresh[1].At(l),
								term_circuit.ProbeLimitTemperedDef.At(
									U,
									K,
									ν,
									p,
									C,
									b.TermAs[Fun[D, GroupOps[Nat]]]("«Z»(l)"),
									S.Apply(l),
									b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«read»(l)"))))
						b.Show(
							"Apply the input function in the common sector",
							BySets(
								active,
								agree.At(l),
								inputs.At(l),
								maps.At(l),
								coordinate,
								letters,
								intervals,
								variables,
								system,
								At(mapReading, U, K, ν, p, T, l, B.Apply(l), Y.Apply(l), b.TermAs[Fun[Nat, Nat]]("g(l)"))))
					}))
				source := arg.Have(
					"The fresh window admits the given list",
					"probe_limit_context(U, K, ν, «W») ∧ term_list_on(U, K, ν, p, «W», «V», S₁, «leaf», «N», t, F, k)",
					Simp(Fwd(body)),
					By(fresh[0], list))
				common := arg.Have(
					"Both windows use the same variables, alphabets and sectors",
					"T.arity = R.arity ∧ T.alphabet = R.alphabet ∧ T.sector = R.sector",
					Simp(Fwd(alphabet), Fwd(letters), Fwd(sectors), Fwd(intervals), Fwd(arity), Fwd(variables)),
					Basic())
				equal := arg.Have(
					"Mutual supply at the origin preserves the term list cost",
					"ultra_equal(U, "+
						"    term_list_cost(U, K, ν, p, «P», «V», S₁, «leaf», t, F, k), "+
						"    term_list_cost(U, K, ν, p, «W», «V», S₁, «leaf», t, F, k))",
					By(
						forward,
						backward,
						sites,
						origin,
						common,
						source,
						supply,
						context,
						system,
						transferred,
						WindowOriginCost.At(
							U, K, ν, p, T, R, X, B, arg.TermAs[Fun[Nat, Prod[Real, Real]]]("«I»"), S, V, S1, leaf, N, t, F, k)))
				arg.Show(
					"Identify the source window with the fresh context",
					By(transferred, arg.Simplified(equal, Fwd(body))))
			})
		}),
})}
