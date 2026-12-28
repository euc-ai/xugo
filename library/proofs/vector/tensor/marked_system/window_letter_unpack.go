package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowLetterUnpack replaces the letters of a coordinate window by their
// independent digits. First tap the digits of the original letters at the
// origin, then pack fresh digits back into letters. Both changes preserve
// the cost of any list read through the letter maps.
var WindowLetterUnpack = windowLetterUnpackThm{family.Add(registry.ProofEntry{
	Name: "WindowLetterUnpack",
	Key:  "prop_69e584c90e68ac68",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀T:window_test. " +
			"∀a m:num. " +
			"∀S I:(num → prod(real, real)). " +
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
			"T.arity = a",
			"T.legs = a",
			"T.tapped = «coordinate»",
			"T.site = «origin»",
			"∀l:num. " +
				"    l < a ⇒ " +
				"    S(l) = T.sector(l) ∧ " +
				"    finite(T.alphabet(l)) ∧ " +
				"    T.alphabet(l) ≠ ∅ ∧ " +
				"    fst(T.sector(l)) < snd(T.sector(l))",
			"∀j:num. " +
				"    j < m ⇒ " +
				"    I(j) = S(r(j)) ∧ " +
				"    r(j) < a ∧ " +
				"    abelian_group_on(X(j)) ∧ " +
				"    finite(X(j).carrier) ∧ " +
				"    (∀b:num. b ∈ T.alphabet(r(j)) ⇒ v(j, b) ∈ X(j).carrier)",
			"«coding»",
			"∀l:num. " +
				"    l < a ⇒ " +
				"    abelian_group_on(Y(l)) ∧ " +
				"    finite(Y(l).carrier) ∧ " +
				"    (∀b:num. b ∈ T.alphabet(l) ⇒ g(l, b) ∈ Y(l).carrier)",
			"term_list_on(U, K, ν, p, «W», «V», S, «leaf», «letters», t, F, k)",
		},
		Conclusion: "∃σ:((num → num) → num → num). " +
			"    (∀x:(num → num). " +
			"        x ∈ indexed_functions({j:num | j < m}, λj:num. 0, «digitSets») ⇒ " +
			"        σ(x) ∈ indexed_functions(«letters», λl:num. 0, T.alphabet) ∧ " +
			"        (∀j:num. j < m ⇒ v(j, σ(x, r(j))) = x(j))) ∧ " +
			"    term_list_on(U, K, ν, p, «fresh», «V», S, «packed»(σ), «letters», t, F, k) ∧ " +
			"    ultra_equal(U, «final»(σ), «original»)",
		Abbrev: Abbrev{
			{Name: "coordinate", Text: "λj:num. λx:(num → num). x(j)"},
			{Name: "origin", Text: "λj:num. depth_site(&0)"},
			{Name: "coding", Text: "∀l:num. " +
				"    l < a ⇒ " +
				"    ∀x:(num → num). " +
				"        (∀j:num. j < m ∧ r(j) = l ⇒ x(j) ∈ X(j).carrier) ⇒ " +
				"        ∃!b:num. b ∈ T.alphabet(l) ∧ (∀j:num. j < m ∧ r(j) = l ⇒ v(j, b) = x(j))"},
			{Name: "W", Text: "λi:D. window_test_body(K(i), T)"},
			{Name: "V", Text: "λl:num. λi:D. Y(l)"},
			{Name: "leaf", Text: "λl:num. λi:D. λx:(num → num). g(l, x(l))"},
			{Name: "letters", Text: "{l:num | l < a}"},
			{Name: "digitSets", Text: "λj:num. X(j).carrier"},
			{Name: "fresh", Text: "λi:D. fresh_context(K(i), m, «digitSets», I)"},
			{Name: "packed", Text: "λσ:((num → num) → num → num). λl:num. λi:D. λx:(num → num). g(l, σ(x, l))"},
			{Name: "read", Text: "λj:num. λx:(num → num). v(j, x(r(j)))"},
			{Name: "window", Text: "window_test_of(a, " +
				"    T.alphabet, " +
				"    T.sector, " +
				"    m, " +
				"    «read», " +
				"    «origin», " +
				"    0, " +
				"    T.mask_leg, " +
				"    T.mask_group, " +
				"    T.mask_type, " +
				"    T.mask_across, " +
				"    T.mask_top, " +
				"    0, " +
				"    T.window_leg, " +
				"    T.number, " +
				"    T.denominator, " +
				"    T.window_type, " +
				"    T.window_across, " +
				"    T.band, " +
				"    T.top)"},
			{Name: "Q", Text: "λl:num. B(l).carrier"},
			{Name: "C", Text: "λi:D. fresh_context(K(i), a, «Q», T.sector)"},
			{Name: "P", Text: "λi:D. window_test_body(K(i), R)"},
			{Name: "original", Text: "term_list_cost(U, K, ν, p, «W», «V», S, «leaf», t, F, k)"},
			{Name: "middle", Text: "term_list_cost(U, K, ν, p, «P», «V», S, «leaf», t, F, k)"},
			{Name: "final", Text: "λσ:((num → num) → num → num). " +
				"    term_list_cost(U, K, ν, p, «fresh», «V», S, «packed»(σ), t, F, k)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		alphabetGroups := ctx.Lemma(Statement{
			Binders:    "∀T:window_test. ∀a:num.",
			Hypotheses: []string{"∀l:num. l < a ⇒ finite(T.alphabet(l)) ∧ T.alphabet(l) ≠ ∅"},
			Conclusion: "∃B:(num → group_ops(num)). " +
				"    (λl:num. B(l).carrier) = T.alphabet ∧ (∀l:num. l < a ⇒ abelian_group_on(B(l)))",
		}, func(arg *Argument, T *Expr[WindowTest], a *Expr[Nat], letters Fact) {
			choices := arg.Have(
				"Give each active alphabet an abelian group, keeping all carriers fixed",
				"∀l:num. ∃G:group_ops(num). G.carrier = T.alphabet(l) ∧ (l < a ⇒ abelian_group_on(G))",
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					b.Cases(b.TermAs[Bool]("l < a"))
					b.When(
						"The alphabet is finite and inhabited",
						func(c *Argument, active Fact) {
							c.Do(By(
								letters.At(l),
								active,
								abelian_torsion.FiniteSetAbelianGroup.At(c.TermAs[Set[Nat]]("T.alphabet(l)"))))
						})
					b.Otherwise(
						"Outside the window only the carrier is prescribed",
						func(c *Argument, outside Fact) {
							c.Take(c.TermAs[GroupOps[Nat]]("mk_group(λx y:num. 0, 0, λx:num. x, T.alphabet(l))"))
							c.Do(By(outside, group.GroupCarrierDef))
						})
				}))
			arg.Show(
				"Choose the operations simultaneously",
				By(choices))
		})

		onto := ctx.Lemma(Statement{
			Binders: "∀T:window_test. " +
				"∀a m:num. " +
				"∀r:(num → num). " +
				"∀X:(num → group_ops(num)). " +
				"∀v:(num → num → num). " +
				"∀j:num.",
			Hypotheses: []string{
				"«coding»",
				"∀i:num. i < m ⇒ abelian_group_on(X(i))",
				"j < m",
				"r(j) < a",
				"∀b:num. b ∈ T.alphabet(r(j)) ⇒ v(j, b) ∈ X(j).carrier",
			},
			Conclusion: "image(v(j), T.alphabet(r(j))) = X(j).carrier",
		}, func(
			arg *Argument,
			T *Expr[WindowTest],
			a, m *Expr[Nat],
			r *Arrow[Nat, Nat],
			X *Arrow[Nat, GroupOps[Nat]],
			v *Arrow2[Nat, Nat, Nat],
			j *Expr[Nat],
			coding, groups, leg, active, maps Fact,
		) {
			lift := arg.Have(
				"Extend one prescribed digit by the identities at the other positions",
				"∀c:num. c ∈ X(j).carrier ⇒ ∃b:num. b ∈ T.alphabet(r(j)) ∧ v(j, b) = c",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("c")
					given := b.Assume()
					x, fill := b.LetAs[Fun[Nat, Nat]]("x", "λi:num. COND(i = j, c, X(i).one)")
					valid := b.Have(
						"Each digit belongs to its own group",
						"∀i:num. i < m ⇒ x(i) ∈ X(i).carrier",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							inside := d.Assume()
							d.Show(
								"Read the prescribed value or the group identity",
								By(
									groups.At(i),
									inside,
									fill,
									given,
									abelian_group.GroupOn.At(X.Apply(i)),
									group.OneIn.At(X.Apply(i))))
						}))
					packed := b.Have(
						"The extended digits specify a single letter at this address",
						"∃!b:num. b ∈ T.alphabet(r(j)) ∧ (∀i:num. i < m ∧ r(i) = r(j) ⇒ v(i, b) = x(i))",
						By(valid, active, coding.At(r.Apply(j), x)))
					b.Show(
						"Read back the prescribed digit",
						By(packed, leg, fill))
				}))
			arg.Show(
				"The image is precisely the digit group",
				BySets(lift, maps))
		})

		separate := ctx.Lemma(Statement{
			Binders: "∀T:window_test. " +
				"∀a m:num. " +
				"∀r:(num → num). " +
				"∀X:(num → group_ops(num)). " +
				"∀v:(num → num → num). " +
				"∀l:num.",
			Hypotheses: []string{
				"«coding»",
				"∀j:num. j < m ⇒ ∀b:num. b ∈ T.alphabet(r(j)) ⇒ v(j, b) ∈ X(j).carrier",
				"l < a",
			},
			Conclusion: "∃n:num. ∃w:(num → num). " +
				"    (∀i:num. i < n ⇒ w(i) < m ∧ r(w(i)) = l) ∧ " +
				"    (∀u b:num. " +
				"        u ∈ T.alphabet(l) ∧ b ∈ T.alphabet(l) ∧ (∀i:num. i < n ⇒ v(w(i), u) = v(w(i), b)) ⇒ " +
				"        u = b)",
		}, func(
			arg *Argument,
			T *Expr[WindowTest],
			a, m *Expr[Nat],
			r *Arrow[Nat, Nat],
			X *Arrow[Nat, GroupOps[Nat]],
			v *Arrow2[Nat, Nat, Nat],
			l *Expr[Nat],
			coding, maps, active Fact,
		) {
			J, address := arg.LetAs[Set[Nat]]("J", "{j:num | j < m ∧ r(j) = l}")
			finite := arg.Have(
				"The legs reading this letter form a finite set",
				"finite(J)",
				BySets(
					address,
					num_segment.FiniteBelowStrict.At(m),
					finite_set.FiniteSubset.At(J, arg.TermAs[Set[Nat]]("{j:num | j < m}"))))
			w, enumeration := arg.UnpackAs[Fun[Nat, Nat]](
				GroupPremises(finite, num_segment.FiniteEnumeration.At(J)), "w")
			arg.Take(arg.TermAs[Nat]("card(J)"))
			arg.Take(w)
			arg.Do(SplitConj(
				Case(
					"Every listed leg reads this letter",
					BySets(address, enumeration)),
				Case(
					"Agreement on the list determines the letter",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("u")
						b := c.FixAs[Nat]("b")
						given := c.Assume()
						same := c.Have(
							"Every digit of the two letters agrees",
							"∀j:num. j < m ∧ r(j) = l ⇒ v(j, u) = v(j, b)",
							BySets(address, enumeration, given))
						valid := c.Have(
							"The digits of the second letter are admissible",
							"∀j:num. j < m ∧ r(j) = l ⇒ v(j, b) ∈ X(j).carrier",
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								here := d.Assume()
								d.Show(
									"Apply the digit map at its address",
									By(Normalized, here, given, maps.At(j, b)))
							}))
						unique := c.Have(
							"Only one letter has those digits",
							"∃!z:num. z ∈ T.alphabet(l) ∧ (∀j:num. j < m ∧ r(j) = l ⇒ v(j, z) = v(j, b))",
							By(valid, active, coding.At(l, c.TermAs[Fun[Nat, Nat]]("λj:num. v(j, b)"))))
						pair := c.Conjuncts(
							given,
							"The first letter belongs to the alphabet",
							"The second letter belongs to the alphabet",
							"The listed digits coincide")
						c.Show(
							"Both letters solve the same decoding problem",
							By(Normalized, same, unique, pair[1], pair[0]))
					}))))
		})

		coordinateBody := ctx.Lemma(Statement{
			Binders: "∀K:(D → field_ops(A)). ∀T:window_test. ∀a:num.",
			Hypotheses: []string{
				"T.arity = a",
				"T.legs = a",
				"T.tapped = «coordinate»",
				"T.site = «origin»",
				"∀l:num. l < a ⇒ T.alphabet(l) ≠ ∅",
			},
			Conclusion: "«W» = (λi:D. fresh_context(K(i), a, T.alphabet, T.sector))",
		}, func(
			arg *Argument,
			K *Arrow[D, FieldOps[A]],
			T *Expr[WindowTest],
			a *Expr[Nat],
			arity, count, taps, sites, nonempty Fact,
		) {
			_, test := arg.UnpackAs[WindowTest](GroupPremises(
				nonempty,
				FreshContextWindow.At[A](
					a,
					arg.TermAs[Fun2[Nat, Nat, Bool]]("T.alphabet"),
					arg.TermAs[Fun[Nat, Prod[Real, Real]]]("T.sector"))))
			data := arg.Conjuncts(
				test,
				"The arity is the letter count",
				"The alphabets agree",
				"The sectors agree",
				"There is one leg per letter",
				"Each leg reads its own coordinate",
				"Every site is the origin",
				"There are no masks",
				"There are no windows",
				"The body realizes the fresh context over each field")
			arg.Show(
				"The body depends only on the common variables, legs and readings",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[D]("i")
					b.Do(Simp(
						Rev(data[8]),
						Fwd(window_product_formula.WindowTestBodyDef),
						Fwd(taps),
						Fwd(data[4]),
						Fwd(data[1]),
						Fwd(sites),
						Fwd(data[5]),
						Fwd(data[2]),
						Fwd(arity),
						Fwd(data[0]),
						Fwd(count),
						Fwd(data[3])), Refl())
				}))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			T *Expr[WindowTest],
			a, m *Expr[Nat],
			S, I *Arrow[Nat, Prod[Real, Real]],
			r *Arrow[Nat, Nat],
			X *Arrow[Nat, GroupOps[Nat]],
			v *Arrow2[Nat, Nat, Nat],
			Y *Arrow[Nat, GroupOps[Nat]],
			g *Arrow2[Nat, Nat, Nat],
			t *Arrow[Nat, GateTerm[D]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			k *Expr[Nat],
			system, arity, count, taps, sites, letters, digits, coding, maps, list Fact,
		) {
			B, groups := arg.ObtainAs[Fun[Nat, GroupOps[Nat]]](
				"Choose abelian groups on the letter alphabets",
				"∃B:(num → group_ops(num)). "+
					"    (λl:num. B(l).carrier) = T.alphabet ∧ (∀l:num. l < a ⇒ abelian_group_on(B(l)))",
				By(letters, At(alphabetGroups, T, a)))
			base := arg.Conjuncts(
				groups,
				"The carrier family is the original alphabet family",
				"The active groups are abelian")
			carriers := base[0]
			body := arg.Have(
				"The letter window realizes the fresh context on these carriers",
				"«W» = «C»",
				Simp(Fwd(carriers)),
				By(letters, taps, sites, arity, count, At(coordinateBody, K, T, a)))
			variables := arg.Have(
				"Each active letter group is finite and has a sector of positive width",
				Statement{
					Binders:    "∀l:num.",
					Hypotheses: []string{"l < a"},
					Conclusion: "abelian_group_on(B(l)) ∧ finite(B(l).carrier) ∧ fst(T.sector(l)) < snd(T.sector(l))",
				},
				By(Normalized, base[1], letters, carriers))

			R, window := arg.ObtainAs[WindowTest](
				"Keep the letter variables and tap their digits at the origin",
				"∃R:window_test. "+
					"    R.arity = a ∧ "+
					"    R.alphabet = T.alphabet ∧ "+
					"    R.sector = T.sector ∧ "+
					"    R.legs = m ∧ "+
					"    R.tapped = «read» ∧ "+
					"    R.site = «origin» ∧ "+
					"    R.masks = 0 ∧ "+
					"    R.windows = 0",
				Witness(arg.TermAs[WindowTest]("«window»")),
				Simp(
					Fwd(window_product_formula.WindowTestArityDef),
					Fwd(window_product_formula.WindowTestAlphabetDef),
					Fwd(window_product_formula.WindowTestSectorDef),
					Fwd(window_product_formula.WindowTestLegsDef),
					Fwd(window_product_formula.WindowTestTappedDef),
					Fwd(window_product_formula.WindowTestSiteDef),
					Fwd(window_product_formula.WindowTestMasksDef),
					Fwd(window_product_formula.WindowTestWindowsDef)),
				Basic())
			data := arg.Conjuncts(
				window,
				"The letter count is unchanged",
				"The alphabets are unchanged",
				"The sectors are unchanged",
				"There is one leg per digit",
				"The taps apply the digit maps",
				"Every site is the origin",
				"There are no masks",
				"There are no windows")
			size, alphabet, sector, legs, read, origin := data[0], data[1], data[2], data[3], data[4], data[5]
			separates := arg.Have(
				"For each letter list all digit legs at its address",
				Statement{
					Binders:    "∀l:num.",
					Hypotheses: []string{"l < a"},
					Conclusion: "∃n:num. ∃w:(num → num). " +
						"    (∀i:num. i < n ⇒ w(i) < R.legs ∧ r(w(i)) = l) ∧ " +
						"    (∀u b:num. " +
						"        u ∈ B(l).carrier ∧ b ∈ B(l).carrier ∧ (∀i:num. i < n ⇒ v(w(i), u) = v(w(i), b)) ⇒ u = b)",
				},
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					active := b.Assume()
					b.Show(
						"The listed digits separate letters",
						Simp(Fwd(carriers), Fwd(legs)),
						By(coding, digits, active, At(separate, T, a, m, r, X, v, l)))
				}))
			readings := arg.Have(
				"Each leg reads a digit with its full range",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < R.legs"},
					Conclusion: "r(j) < a ∧ " +
						"abelian_group_on(X(j)) ∧ " +
						"finite(X(j).carrier) ∧ " +
						"image(v(j), B(r(j)).carrier) = X(j).carrier ∧ " +
						"R.tapped(j) = «read»(j)",
				},
				Simp(Fwd(read), Fwd(carriers), Fwd(legs)),
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					inside := b.Assume()
					b.Show(
						"Lift every value to a letter",
						By(coding, digits, inside, At(onto, T, a, m, r, X, v, j)))
				}))

			letterSets := arg.Have(
				"The digit window still uses the letter groups",
				"R.alphabet = «Q»",
				Simp(Fwd(alphabet), Fwd(carriers)),
				Basic())
			intervals := arg.TermAs[Fun[Nat, Prod[Real, Real]]]("T.sector")
			context := arg.Have(
				"Separation makes the digit window admissible",
				"probe_limit_context(U, K, ν, «P»)",
				By(
					system,
					variables,
					size,
					letterSets,
					sector,
					origin,
					data[6],
					data[7],
					readings,
					separates,
					WindowDigitContext.At(U, K, ν, p, a, intervals, B, R, r, v)))
			freshList := arg.Simplified(list, Fwd(body))
			inputs := arg.Simplified(maps, Rev(carriers))
			transferred := arg.Have(
				"Replace coordinate taps by the separating digit taps without changing the list cost",
				"term_list_on(U, K, ν, p, «P», «V», S, «leaf», «letters», t, F, k) ∧ "+
					"ultra_equal(U, «middle», «original»)",
				Simp(Fwd(body)),
				By(
					system,
					letters,
					variables,
					size,
					letterSets,
					sector,
					origin,
					context,
					readings,
					separates,
					inputs,
					freshList,
					FreshMappedDigitOnlyCost.At(U, K, ν, p, a, intervals, S, B, R, r, X, v, Y, g, t, F, k)))

			domains := arg.Have(
				"Each digit has its own finite inhabited alphabet in its source sector",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < m"},
					Conclusion: "r(j) < R.arity ∧ " +
						"R.site(j) = depth_site(&0) ∧ " +
						"R.tapped(j) = «read»(j) ∧ " +
						"I(j) = R.sector(r(j)) ∧ " +
						"fst(I(j)) < snd(I(j)) ∧ " +
						"finite(X(j).carrier) ∧ " +
						"X(j).carrier ≠ ∅ ∧ " +
						"(∀b:num. b ∈ R.alphabet(r(j)) ⇒ v(j, b) ∈ X(j).carrier)",
				},
				Simp(Fwd(size), Fwd(origin), Fwd(read), Fwd(sector), Fwd(alphabet)),
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					inside := b.Assume()
					b.Show(
						"Use sector agreement at the active address and the identity of the digit group",
						BySets(
							inside,
							digits.At(j),
							letters.At(r.Apply(j)),
							abelian_group.GroupOn.At(X.Apply(j)),
							group.OneIn.At(X.Apply(j))))
				}))
			codes := arg.Have(
				"The coding bijections apply to the unchanged letter variables",
				Statement{
					Binders:    "∀l:num.",
					Hypotheses: []string{"l < R.arity"},
					Conclusion: "∀x:(num → num). " +
						"    (∀j:num. j < m ∧ r(j) = l ⇒ x(j) ∈ X(j).carrier) ⇒ " +
						"    ∃!b:num. b ∈ R.alphabet(l) ∧ (∀j:num. j < m ∧ r(j) = l ⇒ v(j, b) = x(j))",
				},
				Simp(Fwd(size), Fwd(alphabet)),
				By(coding))
			ultra := arg.Have(
				"The system uses an ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			realized := arg.Have(
				"The window realizes its body at every index",
				"{i:D | «P»(i) = window_test_body(K(i), R)} ∈ U",
				BySets(ultra, ultrafilter.UltraOnDef.At(U)))
			σ, packing := arg.UnpackAs[Fun2[Fun[Nat, Nat], Nat, Nat]](
				GroupPremises(
					system,
					context,
					realized,
					legs,
					domains,
					codes,
					WindowDigitUnpack.At(
						U,
						K,
						ν,
						p,
						arg.TermAs[Fun[D, ConeContext[A]]]("«P»"),
						R,
						m,
						arg.TermAs[Fun2[Nat, Nat, Bool]]("«digitSets»"),
						I,
						r,
						v)),
				"σ")
			unpack := arg.Conjuncts(
				packing,
				"The packed letters read back all the digits",
				"Packing preserves lists and costs")
			arg.Take(σ)
			pulled := arg.Have(
				"Pull the list on the digit window back to independent digits",
				"term_list_on(U, K, ν, p, «fresh», «V», S, «packed»(σ), «letters», t, F, k) ∧ "+
					"ultra_equal(U, «final»(σ), «middle»)",
				By(
					transferred,
					unpack[1].At(
						arg.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("«V»"),
						S,
						arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«leaf»"),
						arg.TermAs[Set[Nat]]("«letters»"),
						t,
						F,
						k)))
			recovered := arg.Simplified(unpack[0], Fwd(size), Fwd(alphabet))
			arg.Do(SplitConjAll(
				Case(
					"Packing gives an original letter assignment with the prescribed digits",
					By(recovered)),
				Case(
					"The list uses the packed letters",
					By(pulled)),
				Case(
					"Compose the two cost equalities",
					By(
						pulled,
						transferred,
						ultra,
						probe_limit.UltraEqualTransitive.At(
							U,
							arg.TermAs[Fun[D, Real]]("«final»(σ)"),
							arg.TermAs[Fun[D, Real]]("«middle»"),
							arg.TermAs[Fun[D, Real]]("«original»"))))))
		})
	}),
})}
