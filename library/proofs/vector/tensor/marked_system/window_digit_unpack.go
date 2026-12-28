package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowDigitUnpack replaces each letter by its independent digits.
// Packing them recovers each letter within its own sector. The resulting
// change of assignments preserves every term list and its cost.
var WindowDigitUnpack = windowDigitUnpackThm{family.Add(registry.ProofEntry{
	Name: "WindowDigitUnpack",
	Key:  "prop_fe6dcb35d96f41ba",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀W:window_test. " +
			"∀m:num. " +
			"∀A₁:(num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀l:(num → num). " +
			"∀v:(num → num → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | C(i) = window_test_body(K(i), W)} ∈ U",
			"W.legs = m",
			"∀j:num. " +
				"    j < m ⇒ " +
				"    l(j) < W.arity ∧ " +
				"    W.site(j) = depth_site(&0) ∧ " +
				"    W.tapped(j) = (λx:(num → num). v(j, x(l(j)))) ∧ " +
				"    I(j) = W.sector(l(j)) ∧ " +
				"    fst(I(j)) < snd(I(j)) ∧ " +
				"    finite(A₁(j)) ∧ " +
				"    A₁(j) ≠ ∅ ∧ " +
				"    (∀b:num. b ∈ W.alphabet(l(j)) ⇒ v(j, b) ∈ A₁(j))",
			"«coding»",
		},
		Conclusion: "∃σ:((num → num) → num → num). " +
			"    «packs»(σ) ∧ " +
			"    (∀Z:(num → D → group_ops(num)). " +
			"    ∀S:(num → prod(real, real)). " +
			"    ∀u:(num → D → (num → num) → num). " +
			"    ∀N:set(num). " +
			"    ∀t:(num → gate_term(D)). " +
			"    ∀F:(D → num → cone_probe(A)). " +
			"    ∀k:num. " +
			"        term_list_on(U, K, ν, p, C, Z, S, u, N, t, F, k) ⇒ " +
			"        term_list_on(U, K, ν, p, «contexts», Z, S, «reads»(u, σ), N, t, F, k) ∧ " +
			"        ultra_equal(U, " +
			"            term_list_cost(U, K, ν, p, «contexts», Z, S, «reads»(u, σ), t, F, k), " +
			"            term_list_cost(U, K, ν, p, C, Z, S, u, t, F, k)))",
		Abbrev: Abbrev{
			{Name: "legs", Text: "{j:num | j < m}"},
			{Name: "places", Text: "{a:num | a < W.arity}"},
			{Name: "digits", Text: "indexed_functions(«legs», λj:num. 0, A₁)"},
			{Name: "letters", Text: "indexed_functions(«places», λa:num. 0, W.alphabet)"},
			{Name: "matches", Text: "λa:num. λx:(num → num). λb:num. ∀j:num. " +
				"    j < m ∧ l(j) = a ⇒ v(j, b) = x(j)"},
			{Name: "coding", Text: "∀a:num. " +
				"    a < W.arity ⇒ " +
				"    ∀x:(num → num). " +
				"        (∀j:num. j < m ∧ l(j) = a ⇒ x(j) ∈ A₁(j)) ⇒ " +
				"        ∃!b:num. b ∈ W.alphabet(a) ∧ «matches»(a, x, b)"},
			{Name: "values", Text: "∀j:num. " +
				"    j < m ⇒ l(j) < W.arity ∧ (∀b:num. b ∈ W.alphabet(l(j)) ⇒ v(j, b) ∈ A₁(j))"},
			{Name: "packs", Text: "λσ:((num → num) → num → num). ∀x:(num → num). " +
				"    x ∈ «digits» ⇒ σ(x) ∈ «letters» ∧ (∀j:num. j < m ⇒ v(j, σ(x, l(j))) = x(j))"},
			{Name: "unpack", Text: "λy:(num → num). λj:num. COND(j < m, v(j, y(l(j))), 0)"},
			{Name: "basis", Text: "λj:num. COND(j < m, {number_label(b) | b | b ∈ A₁(j)}, {λk:num. 0})"},
			{Name: "windowBasis", Text: "λj:num. " +
				"    COND(j < m, {number_label(W.tapped(j, y)) | y | y ∈ «letters»}, {λk:num. 0})"},
			{Name: "fresh", Text: "λL:field_ops(A). fresh_context(L, m, A₁, I)"},
			{Name: "contexts", Text: "λi:D. «fresh»(K(i))"},
			{Name: "reindexes", Text: "λB E:cone_context(A). λσ:((num → num) → num → num). " +
				"    (∀v:num. " +
				"        v < E.arity ⇒ " +
				"        finite(E.alphabet(v)) ∧ E.alphabet(v) ≠ ∅ ∧ fst(E.sector(v)) < snd(E.sector(v))) ∧ " +
				"    cone_triangular(B, E, σ) ∧ " +
				"    E.legs = B.legs ∧ " +
				"    (∀j:num. j < B.legs ⇒ E.site(j) = B.site(j)) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(E) ⇒ E.body(x) = B.body(σ(x)))"},
			{Name: "reads", Text: "λu:(num → D → (num → num) → num). " +
				"λσ:((num → num) → num → num). " +
				"λa:num. " +
				"λi:D. " +
				"λx:(num → num). " +
				"    u(a, i, σ(x))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			pack := ctx.Lemma(Statement{
				Binders:    "∀W:window_test. ∀m:num. ∀A₁:(num → set(num)). ∀l:(num → num). ∀v:(num → num → num).",
				Hypotheses: []string{"∀j:num. j < m ⇒ l(j) < W.arity", "«coding»"},
				Conclusion: "∃σ:((num → num) → num → num). «packs»(σ)",
			}, func(
				a *Argument,
				W *Expr[WindowTest],
				m *Expr[Nat],
				A1 *Arrow[Nat, Set[Nat]],
				l *Arrow[Nat, Nat],
				v *Arrow2[Nat, Nat, Nat],
				addresses, coding Fact,
			) {
				possible := a.Have(
					"Every digit assignment can be packed into letters",
					Statement{
						Binders:    "∀x:(num → num).",
						Hypotheses: []string{"x ∈ «digits»"},
						Conclusion: "∃y:(num → num). y ∈ «letters» ∧ (∀j:num. j < m ⇒ v(j, y(l(j))) = x(j))",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						given := b.Assume()
						valid := b.Have(
							"Every digit lies in its own alphabet",
							"∀j:num. j < m ⇒ x(j) ∈ A₁(j)",
							ByIndex(given))
						local := b.Have(
							"At each address a letter realizes the prescribed digits",
							"∀a:num. a ∈ «places» ⇒ ∃b:num. b ∈ W.alphabet(a) ∧ «matches»(a, x, b)",
							Derive(func(c *Argument) {
								place := c.FixAs[Nat]("a")
								active := c.Assume()
								c.Show(
									"Use existence in the coding hypothesis",
									BySets(valid, active, coding.At(place, x)))
							}))
						y, matches := b.ObtainAs[Fun[Nat, Nat]](
							"Choose these letters simultaneously",
							"∃y:(num → num). y ∈ «letters» ∧ (∀a:num. a ∈ «places» ⇒ «matches»(a, x, y(a)))",
							By(
								local,
								indexed_functions.IndexedChoice.At(
									b.TermAs[Set[Nat]]("«places»"),
									b.TermAs[Fun[Nat, Nat]]("λa:num. 0"),
									b.TermAs[Fun2[Nat, Nat, Bool]]("W.alphabet"),
									b.TermAs[Fun2[Nat, Nat, Bool]]("λa:num. λb:num. «matches»(a, x, b)"))))
						b.Take(y)
						b.Show(
							"Read each digit at its address",
							BySets(addresses, matches))
					}))
				a.Show(
					"Choose a packing for each assignment",
					By(possible))
			})

			recoverLetter := ctx.Lemma(Statement{
				Binders: "∀W:window_test. " +
					"∀m:num. " +
					"∀A₁:(num → set(num)). " +
					"∀l:(num → num). " +
					"∀v:(num → num → num). " +
					"∀σ:((num → num) → num → num). " +
					"∀x y:(num → num). " +
					"∀a:num.",
				Hypotheses: []string{
					"«coding»",
					"«packs»(σ)",
					"x ∈ «digits»",
					"y ∈ «letters»",
					"a < W.arity",
					"«matches»(a, x, y(a))",
				},
				Conclusion: "σ(x, a) = y(a)",
			}, func(
				arg *Argument,
				W *Expr[WindowTest],
				m *Expr[Nat],
				A1 *Arrow[Nat, Set[Nat]],
				l *Arrow[Nat, Nat],
				v *Arrow2[Nat, Nat, Nat],
				σ *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
				x, y *Arrow[Nat, Nat],
				a *Expr[Nat],
				coding, packs, digits, letters, active, matches Fact,
			) {
				valid := arg.Have(
					"The prescribed digits are admissible",
					"∀j:num. j < m ⇒ x(j) ∈ A₁(j)",
					ByIndex(digits))
				unique := arg.Have(
					"The digits at this address specify a unique letter",
					"∃!b:num. b ∈ W.alphabet(a) ∧ «matches»(a, x, b)",
					By(valid, active, coding.At(a, x)))
				packed := arg.Have(
					"The packed letter is a solution",
					"σ(x, a) ∈ W.alphabet(a) ∧ «matches»(a, x, σ(x, a))",
					SplitConjAll(Case(
						"It lies in the alphabet",
						ByIndex(active, digits, packs.At(x))),
						Case(
							"It reads back all digits at this address",
							By(digits, packs.At(x)))))
				allowed := arg.Have(
					"The candidate letter belongs to the same alphabet",
					"y(a) ∈ W.alphabet(a)",
					ByIndex(active, letters))
				arg.Show(
					"Uniqueness identifies the letters",
					By(unique, allowed, matches, packed))
			})

			onto := ctx.Lemma(Statement{
				Binders: "∀W:window_test. " +
					"∀m:num. " +
					"∀A₁:(num → set(num)). " +
					"∀l:(num → num). " +
					"∀v:(num → num → num). " +
					"∀σ:((num → num) → num → num). " +
					"∀y:(num → num).",
				Hypotheses: []string{"«values»", "«coding»", "«packs»(σ)", "y ∈ «letters»"},
				Conclusion: "∃x:(num → num). x ∈ «digits» ∧ σ(x) = y",
			}, func(
				a *Argument,
				W *Expr[WindowTest],
				m *Expr[Nat],
				A1 *Arrow2[Nat, Nat, Bool],
				l *Arrow[Nat, Nat],
				v *Arrow2[Nat, Nat, Nat],
				σ *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
				y *Arrow[Nat, Nat],
				values, coding, packs, letters Fact,
			) {
				x, unpack := a.LetAs[Fun[Nat, Nat]]("x", "«unpack»(y)")
				a.Take(x)
				allowed := a.Have(
					"Each active coordinate carries a letter",
					"∀a:num. a < W.arity ⇒ y(a) ∈ W.alphabet(a)",
					ByIndex(letters))
				digits := a.Have(
					"Reading the letters gives a digit assignment",
					"x ∈ «digits»",
					Derive(func(b *Argument) {
						valuesIn := b.Have(
							"Each digit map takes values in its prescribed alphabet",
							"∀j:num. j < m ⇒ v(j, y(l(j))) ∈ A₁(j)",
							By(values, allowed))
						active := b.Have(
							"Each active digit is admissible",
							"∀j:num. j < m ⇒ x(j) ∈ A₁(j)",
							By(valuesIn, unpack))
						outside := b.Have(
							"All remaining coordinates are zero",
							"∀j:num. ¬(j < m) ⇒ x(j) = 0",
							By(unpack))
						b.Show(
							"These are the two conditions for membership",
							BySets(
								active,
								outside,
								indexed_functions.IndexedFunctionsDef.At(
									b.TermAs[Set[Nat]]("«legs»"), b.TermAs[Fun[Nat, Nat]]("λj:num. 0"), A1)))
					}))
				same := a.Have(
					"Packing after reading recovers every active letter",
					"∀a:num. a < W.arity ⇒ σ(x, a) = y(a)",
					Derive(func(b *Argument) {
						place := b.FixAs[Nat]("a")
						active := b.Assume()
						matches := b.Have(
							"The original letter gives exactly the digits read there",
							"«matches»(a, x, y(a))",
							By(unpack))
						b.Show(
							"Recover the original letter by uniqueness",
							By(
								coding,
								packs,
								digits,
								letters,
								active,
								matches,
								At(recoverLetter, W, m, A1, l, v, σ, x, y, place)))
					}))
				a.Do(SplitConjAll(Case(
					"The preimage is admissible",
					By(digits)), Case(
					"Both assignments extend the same letters by zero",
					ByIndex(digits, packs.At(x), letters, same))))
			})

			sectors := ctx.Lemma(Statement{
				Binders: "∀W:window_test. " +
					"∀m:num. " +
					"∀A₁:(num → set(num)). " +
					"∀I:(num → prod(real, real)). " +
					"∀l:(num → num). " +
					"∀v:(num → num → num). " +
					"∀σ:((num → num) → num → num). " +
					"∀J:prod(real, real). " +
					"∀x y:(num → num).",
				Hypotheses: []string{
					"∀j:num. j < m ⇒ l(j) < W.arity ∧ I(j) = W.sector(l(j))",
					"«coding»",
					"«packs»(σ)",
					"x ∈ «digits»",
					"y ∈ «digits»",
				},
				Conclusion: "(∀j:num. j < m ∧ sector_within(I(j), J) ⇒ x(j) = y(j)) ⇔ " +
					"∀a:num. a < W.arity ∧ sector_within(W.sector(a), J) ⇒ σ(x, a) = σ(y, a)",
			}, func(
				a *Argument,
				W *Expr[WindowTest],
				m *Expr[Nat],
				A1 *Arrow[Nat, Set[Nat]],
				I *Arrow[Nat, Prod[Real, Real]],
				l *Arrow[Nat, Nat],
				v *Arrow2[Nat, Nat, Nat],
				σ *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
				J *Expr[Prod[Real, Real]],
				x, y *Arrow[Nat, Nat],
				sector, coding, packs, first, second Fact,
			) {
				a.Iff()
				a.Forward(
					"Agreement on the digits determines every letter in the sector",
					func(b *Argument, agree Fact) {
						place := b.FixAs[Nat]("a")
						inside := b.Assume()
						matches := b.Have(
							"Every digit of this letter lies in the sector and agrees with x",
							"«matches»(a, x, σ(y, a))",
							By(sector, agree, second, inside, packs.At(y)))
						b.Show(
							"Both letters encode the same digits",
							By(
								packs,
								coding,
								first,
								second,
								inside,
								matches,
								packs.At(y),
								At(recoverLetter, W, m, A1, l, v, σ, x, b.TermAs[Fun[Nat, Nat]]("σ(y)"), place)))
					})
				a.Backward(
					"Agreement on letters implies agreement on each of their digits",
					func(b *Argument, agree Fact) {
						j := b.FixAs[Nat]("j")
						inside := b.Assume()
						b.Show(
							"Read the same digit from the common letter",
							By(inside, sector.At(j), agree.At(b.TermAs[Nat]("l(j)")), first, second, packs.At(x), packs.At(y)))
					})
			})

			labels := ctx.Lemma(Statement{
				Binders: "∀W:window_test. " +
					"∀m:num. " +
					"∀A₁:(num → set(num)). " +
					"∀l:(num → num). " +
					"∀v:(num → num → num). " +
					"∀σ:((num → num) → num → num). " +
					"∀j:num.",
				Hypotheses: []string{
					"∀j:num. j < m ⇒ A₁(j) ≠ ∅",
					"∀j:num. j < m ⇒ W.tapped(j) = λy:(num → num). v(j, y(l(j)))",
					"«values»",
					"«packs»(σ)",
					"j < m",
				},
				Conclusion: "{number_label(W.tapped(j, y)) | y | y ∈ «letters»} = " +
					"{number_label(b) | b | b ∈ A₁(j)}",
			}, func(
				a *Argument,
				W *Expr[WindowTest],
				m *Expr[Nat],
				A1 *Arrow2[Nat, Nat, Bool],
				l *Arrow[Nat, Nat],
				v *Arrow2[Nat, Nat, Nat],
				σ *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
				j *Expr[Nat],
				nonempty, taps, values, packs, active Fact,
			) {
				valid := a.Have(
					"The tap always reads an allowed digit",
					"∀y:(num → num). y ∈ «letters» ⇒ W.tapped(j, y) ∈ A₁(j)",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("y")
						letters := b.Assume()
						letter := b.Have(
							"The addressed letter is admissible",
							"y(l(j)) ∈ W.alphabet(l(j))",
							ByIndex(letters, active, values.At(j)))
						b.Show(
							"Apply the digit map",
							By(letter, active, taps.At(j), values.At(j)))
					}))
				covers := a.Have(
					"Every allowed digit occurs as a tap",
					"∀b:num. b ∈ A₁(j) ⇒ ∃y:(num → num). y ∈ «letters» ∧ W.tapped(j, y) = b",
					Derive(func(arg *Argument) {
						arg.FixAs[Nat]("b")
						allowed := arg.Assume()
						possible := arg.Have(
							"Prescribe the given digit only at j",
							"∀r:num. r ∈ «legs» ⇒ ∃c:num. c ∈ A₁(r) ∧ (r = j ⇒ c = b)",
							BySets(nonempty, allowed))
						x, selected := arg.ObtainAs[Fun[Nat, Nat]](
							"Fill the remaining coordinates from their nonempty alphabets",
							"∃x:(num → num). x ∈ «digits» ∧ (∀r:num. r ∈ «legs» ⇒ (r = j ⇒ x(r) = b))",
							By(
								possible,
								indexed_functions.IndexedChoice.At(
									arg.TermAs[Set[Nat]]("«legs»"),
									arg.TermAs[Fun[Nat, Nat]]("λj:num. 0"),
									A1,
									arg.TermAs[Fun2[Nat, Nat, Bool]]("λr:num. λc:num. r = j ⇒ c = b"))))
						arg.Take(arg.TermAs[Fun[Nat, Nat]]("σ(x)"))
						arg.Show(
							"Packing realizes the prescribed tap",
							BySets(selected, active, taps.At(j), packs.At(x)))
					}))
				a.Show(
					"Taking number labels gives equal sets",
					BySets(valid, covers))
			})

			sameWord := ctx.Lemma(Statement{
				Binders: "∀L:field_ops(A). " +
					"∀W:window_test. " +
					"∀m:num. " +
					"∀A₁:(num → set(num)). " +
					"∀I:(num → prod(real, real)). " +
					"∀l:(num → num). " +
					"∀v:(num → num → num). " +
					"∀σ:((num → num) → num → num). " +
					"∀x:(num → num).",
				Hypotheses: []string{
					"W.legs = m",
					"∀j:num. j < m ⇒ A₁(j) ≠ ∅",
					"∀j:num. j < m ⇒ W.tapped(j) = λy:(num → num). v(j, y(l(j)))",
					"«values»",
					"«packs»(σ)",
					"x ∈ «digits»",
				},
				Conclusion: "«fresh»(L).body(x) = window_test_body(L, W).body(σ(x))",
			}, func(
				a *Argument,
				L *Expr[FieldOps[A]],
				W *Expr[WindowTest],
				m *Expr[Nat],
				A1 *Arrow[Nat, Set[Nat]],
				I *Arrow[Nat, Prod[Real, Real]],
				l *Arrow[Nat, Nat],
				v *Arrow2[Nat, Nat, Nat],
				σ *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
				x *Arrow[Nat, Nat],
				count, nonempty, taps, values, packs, digits Fact,
			) {
				ranges := a.Have(
					"The active legs have the same label sets",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < m"},
						Conclusion: "{number_label(W.tapped(j, y)) | y | y ∈ «letters»} = " +
							"{number_label(b) | b | b ∈ A₁(j)}",
					},
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						active := b.Assume()
						b.Show(
							"Identify the range of the tap",
							By(nonempty, taps, values, packs, active, At(labels, W, m, A1, l, v, σ, j)))
					}))
				sameLabels := a.Have(
					"Outside the active legs both families use the singleton padding label",
					"«windowBasis» = «basis»",
					By(ranges))
				read := a.Have(
					"Each tap recovers the corresponding digit",
					"∀j:num. j < m ⇒ W.tapped(j, σ(x)) = x(j)",
					By(taps, digits, packs.At(x)))
				sameValues := a.Have(
					"The selected labels also agree after padding",
					"(λj:num. COND(j < m, number_label(W.tapped(j, σ(x))), λk:num. 0)) = "+
						"λj:num. COND(j < m, number_label(x(j)), λk:num. 0)",
					By(read))
				a.Show(
					"The two bodies are the same basis word",
					Simp(
						Fwd(window_product_formula.WindowTestBodyDef),
						Fwd(convolution_window.FreshContextDef),
						Fwd(count),
						Fwd(sameLabels),
						Fwd(sameValues)),
					Basic())
			})

			reindex := ctx.Lemma(Statement{
				Binders: "∀L:field_ops(A). " +
					"∀W:window_test. " +
					"∀m:num. " +
					"∀A₁:(num → set(num)). " +
					"∀I:(num → prod(real, real)). " +
					"∀l:(num → num). " +
					"∀v:(num → num → num). " +
					"∀σ:((num → num) → num → num).",
				Hypotheses: []string{
					"W.legs = m",
					"∀j:num. " +
						"    j < m ⇒ " +
						"    l(j) < W.arity ∧ " +
						"    W.site(j) = depth_site(&0) ∧ " +
						"    W.tapped(j) = (λx:(num → num). v(j, x(l(j)))) ∧ " +
						"    I(j) = W.sector(l(j)) ∧ " +
						"    fst(I(j)) < snd(I(j)) ∧ " +
						"    finite(A₁(j)) ∧ " +
						"    A₁(j) ≠ ∅ ∧ " +
						"    (∀b:num. b ∈ W.alphabet(l(j)) ⇒ v(j, b) ∈ A₁(j))",
					"«coding»",
					"«packs»(σ)",
				},
				Conclusion: "«reindexes»(window_test_body(L, W), «fresh»(L), σ)",
			}, func(
				a *Argument,
				L *Expr[FieldOps[A]],
				W *Expr[WindowTest],
				m *Expr[Nat],
				A1 *Arrow[Nat, Set[Nat]],
				I *Arrow[Nat, Prod[Real, Real]],
				l *Arrow[Nat, Nat],
				v *Arrow2[Nat, Nat, Nat],
				σ *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
				count, legs, coding, packs Fact,
			) {
				a.Do(SplitConjAll(
					Case(
						"Fresh alphabets are finite and nonempty and the sectors have positive width",
						Simp(Fwd(convolution_window.FreshContextDef)),
						By(legs)),
					Case(
						"Packing is triangular",
						Simp(
							Fwd(cone_reindex.ConeTriangularDef),
							Fwd(cone_context.ConeAssignmentsDef),
							Fwd(convolution_window.FreshContextDef),
							Fwd(window_product_formula.WindowTestBodyDef)),
						SplitConjAll(
							Case(
								"Packing sends digit assignments to letter assignments",
								By(packs)),
							Case(
								"Every letter assignment has a preimage",
								Derive(func(b *Argument) {
									y := b.FixAs[Fun[Nat, Nat]]("y")
									letters := b.Assume()
									b.Show(
										"Read the digits of the given letters",
										By(legs, coding, packs, letters, At(onto, W, m, A1, l, v, σ, y)))
								})),
							Case(
								"Packing preserves and reflects agreement inside each sector",
								Derive(func(b *Argument) {
									J := b.FixAs[Prod[Real, Real]]("J")
									x, y := b.FixAs[Fun[Nat, Nat]]("x"), b.FixAs[Fun[Nat, Nat]]("y")
									inputs := b.Assume()
									b.Show(
										"Apply the sector comparison in both directions",
										By(legs, coding, packs, inputs, At(sectors, W, m, A1, I, l, v, σ, J, x, y)))
								})))),
					Case(
						"The numbers of legs agree",
						Simp(Fwd(convolution_window.FreshContextDef), Fwd(window_product_formula.WindowTestBodyDef)),
						By(count)),
					Case(
						"Every active leg lies at the origin",
						Simp(
							Fwd(convolution_window.FreshContextDef),
							Fwd(window_product_formula.WindowTestBodyDef),
							Fwd(count)),
						By(legs, plane_sector.DepthSiteDef.At(a.TermAs[Real]("&0")))),
					Case(
						"Corresponding assignments give the same tensor",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							given := b.Assume()
							digits := b.Simplified(
								given,
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(convolution_window.FreshContextDef))
							b.Show(
								"Compare the basis words",
								By(packs, legs, count, digits, At(sameWord, L, W, m, A1, I, l, v, σ, x)))
						})),
				))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				W *Expr[WindowTest],
				m *Expr[Nat],
				A1 *Arrow[Nat, Set[Nat]],
				I *Arrow[Nat, Prod[Real, Real]],
				l *Arrow[Nat, Nat],
				v *Arrow2[Nat, Nat, Nat],
				system, context, realized, count, legs, coding Fact,
			) {
				σ, packs := a.ObtainAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
					"Choose the same packing for every term list",
					"∃σ:((num → num) → num → num). «packs»(σ)",
					By(legs, coding, At(pack, W, m, A1, l, v)))
				a.Take(σ)
				a.Do(SplitConjAll(
					Case(
						"Packing recovers the given digits",
						By(packs)),
					Case(
						"Transport an arbitrary list with its cost",
						Derive(func(b *Argument) {
							atWindow := b.Have(
								"Packing reindexes the window over each field",
								"∀i:D. «reindexes»(window_test_body(K(i), W), «contexts»(i), σ)",
								Derive(func(c *Argument) {
									i := c.FixAs[D]("i")
									c.Show(
										"Apply the comparison over this field",
										By(packs, legs, coding, count, At(reindex, K.Apply(i), W, m, A1, I, l, v, σ)))
								}))
							large := b.Have(
								"The reindexing holds on a large set",
								"{i:D | «reindexes»(C(i), «contexts»(i), σ)} ∈ U",
								Derive(func(c *Argument) {
									contains := c.Have(
										"Include every index where the original context is the window",
										"{i:D | C(i) = window_test_body(K(i), W)} ⊆ {i:D | «reindexes»(C(i), «contexts»(i), σ)}",
										BySets(Normalized, atWindow))
									c.Show(
										"Use upward closure of the ultrafilter",
										By(
											system,
											realized,
											contains,
											probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
											ultrafilter.UltraOnDef.At(U)))
								}))
							Z := b.FixAs[Fun2[Nat, D, GroupOps[Nat]]]("Z")
							S := b.FixAs[Fun[Nat, Prod[Real, Real]]]("S")
							u := b.FixAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("u")
							N := b.FixAs[Set[Nat]]("N")
							t := b.FixAs[Fun[Nat, GateTerm[D]]]("t")
							F := b.FixAs[Fun2[D, Nat, ConeProbe[A]]]("F")
							k := b.FixAs[Nat]("k")
							list := b.Assume()
							b.Show(
								"Precompose the inputs with packing and preserve the cost",
								By(
									context,
									large,
									list,
									term_circuit.TermReindex.Read(system).At(
										C,
										b.TermAs[Fun[D, ConeContext[A]]]("«contexts»"),
										b.TermAs[Fun3[D, Fun[Nat, Nat], Nat, Nat]]("λi:D. σ"),
										Z,
										S,
										u,
										N,
										t,
										F,
										k)))
						})),
				))
			})
		}),
})}
