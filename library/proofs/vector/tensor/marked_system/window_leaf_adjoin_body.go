package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowLeafAdjoinBody identifies adjoining a test along its first m variables
// with prefixing its word by their coordinate readings at depth h. Nonempty
// alphabets let every prefix letter occur in a full assignment.
var WindowLeafAdjoinBody = windowLeafAdjoinBodyThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafAdjoinBody",
	Key:  "prop_3dcb877edbb1a5e5",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). ∀T P V:window_test. ∀m:num. ∀h:real.",
		Hypotheses: []string{
			"comm_ring_on(field_ring(K))",
			"m ≤ T.arity",
			"∀i:num. i < T.arity ⇒ T.alphabet(i) ≠ ∅",
			"P.arity = m",
			"P.alphabet = T.alphabet",
			"P.sector = T.sector",
			"P.legs = m",
			"P.tapped = «read»",
			"P.site = λj:num. depth_site(h)",
			"V.arity = T.arity",
			"V.alphabet = T.alphabet",
			"V.sector = T.sector",
			"V.legs = m + T.legs",
			"V.tapped = «taps»",
			"V.site = λj:num. COND(j < m, depth_site(h), T.site(j - m))",
		},
		Conclusion: "cone_adjoin(K, window_test_body(K, P), T, m, «read») = window_test_body(K, V)",
		Abbrev: Abbrev{
			{Name: "assign", Text: "λW:window_test. " +
				"    indexed_functions({i:num | i < W.arity}, λi:num. 0, W.alphabet)"},
			{Name: "labels", Text: "λW:window_test. λj:num. " +
				"    COND(j < W.legs, {number_label(W.tapped(j, y)) | y | y ∈ «assign»(W)}, {λk:num. 0})"},
			{Name: "read", Text: "λj:num. λy:(num → num). y(j)"},
			{Name: "taps", Text: "λj:num. COND(j < m, λy:(num → num). y(j), T.tapped(j - m))"},
			{Name: "word", Text: "λW:window_test. λx:(num → num). λj:num. " +
				"    COND(j < W.legs, number_label(W.tapped(j, x)), λk:num. 0)"},
			{Name: "prefix", Text: "λx:(num → num). λi:num. COND(i < m, x(i), 0)"},
			{Name: "body", Text: "λW:window_test. λx:(num → num). " +
				"    site_word(field_ring(K), «labels»(W), «word»(W, x))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			labelSets := ctx.Lemma(Statement{
				Binders: "∀T P V:window_test. ∀m:num.",
				Hypotheses: []string{
					"m ≤ T.arity",
					"∀i:num. i < T.arity ⇒ T.alphabet(i) ≠ ∅",
					"P.arity = m",
					"P.alphabet = T.alphabet",
					"P.legs = m",
					"P.tapped = «read»",
					"V.arity = T.arity",
					"V.alphabet = T.alphabet",
					"V.legs = m + T.legs",
					"V.tapped = «taps»",
				},
				Conclusion: "«labels»(V) = λj:num. COND(j < m, «labels»(P, j), «labels»(T, j - m))",
			}, func(a *Argument, T, P, V *Expr[WindowTest], m *Expr[Nat],
				fits, nonempty, pArity, pAlphabet, pLegs, pTaps, vArity, vAlphabet, vLegs, vTaps Fact) {
				a.Show(
					"Compare the available labels at each leg",
					Funext(),
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.Fix()
						b.Do(Simp(Fwd(pTaps), Fwd(vTaps), Fwd(vAlphabet), Fwd(vArity), Fwd(pLegs), Fwd(vLegs)))
						active := b.Have(
							"Split the active legs at the end of the prefix",
							"j < m + T.legs ⇔ j < m ∨ j - m < T.legs",
							ByArith())
						b.Cases(b.TermAs[Bool]("j < m"))
						b.When(
							"A coordinate tap has the same range on prefix and full assignments",
							func(c *Argument, first Fact) {
								prefixNonempty := c.Have(
									"Every prefix alphabet is nonempty",
									"∀i:num. i < P.arity ⇒ P.alphabet(i) ≠ ∅",
									ByArith(nonempty, fits, pAlphabet, pArity))
								shared := c.Have(
									"Both assignments include this variable",
									"j < P.arity ∧ j < T.arity",
									ByArith(first, fits, pArity))
								c.Show(
									"Both ranges consist of the number labels of the same alphabet",
									By(
										prefixNonempty,
										nonempty,
										first,
										active,
										pAlphabet,
										shared,
										WindowLeafLabels.At(P, j),
										WindowLeafLabels.At(T, j)))
							})
						b.Otherwise(
							"The remaining legs retain the ranges and padding of T",
							func(c *Argument, later Fact) { c.Do(By(later, active)) })
					}))
			})

			letters := ctx.Lemma(Statement{
				Binders: "∀T P V:window_test. ∀m:num. ∀x:(num → num).",
				Hypotheses: []string{
					"P.legs = m",
					"P.tapped = «read»",
					"V.legs = m + T.legs",
					"V.tapped = «taps»",
				},
				Conclusion: "«word»(V, x) = λj:num. COND(j < m, «word»(P, «prefix»(x), j), «word»(T, x, j - m))",
			}, func(a *Argument, T, P, V *Expr[WindowTest], m *Expr[Nat], x *Arrow[Nat, Nat],
				pLegs, pTaps, vLegs, vTaps Fact) {
				a.Show(
					"Read the prefix coordinates and then the taps of T",
					Funext(),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						b.Fix()
						b.Do(Simp(Fwd(pTaps), Fwd(vTaps), Fwd(pLegs), Fwd(vLegs)))
						active := b.Have(
							"Split the active legs at the end of the prefix",
							"j < m + T.legs ⇔ j < m ∨ j - m < T.legs",
							ByArith())
						b.Show(
							"The prefix agrees with x on the first m legs",
							By(Normalized, active))
					}))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				T, P, V *Expr[WindowTest],
				m *Expr[Nat],
				h *Expr[Real],
				ring, fits, nonempty Fact,
				pArity, pAlphabet, pSector, pLegs, pTaps, pSite Fact,
				vArity, vAlphabet, vSector, vLegs, vTaps, vSite Fact,
			) {
				words := a.Have(
					"Juxtapose the prefix word with the word of T",
					"∀x:(num → num). "+
						"    site_juxtapose(field_ring(K), m, «body»(P, «prefix»(x)), «body»(T, x)) = «body»(V, x)",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						padded := b.Have(
							"The prefix word has the empty label from m onwards",
							"∀j:num. m ≤ j ⇒ «word»(P, «prefix»(x), j) = λk:num. 0",
							ByArith(pLegs))
						b.Show(
							"The ranges and the chosen letters concatenate at the same leg",
							By(
								ring,
								padded,
								fits,
								nonempty,
								pArity,
								pAlphabet,
								pLegs,
								pTaps,
								vArity,
								vAlphabet,
								vLegs,
								vTaps,
								At(labelSets, T, P, V, m),
								At(letters, T, P, V, m, x),
								tensor_family.SiteJuxtaposeWords.At(
									b.TermAs[RingOps[A]]("field_ring(K)"), m,
									b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«labels»(P)"),
									b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«labels»(T)"),
									b.TermAs[Op[Nat]]("«word»(P, «prefix»(x))"),
									b.TermAs[Op[Nat]]("«word»(T, x)"))))
					}))
				a.Do(Simp(Fwd(ConeAdjoinDef), Fwd(window_product_formula.WindowTestBodyDef)))
				recover := a.Have(
					"Reading the prefix and adjoining the other variables recovers all of x",
					"∀x:(num → num). (λi:num. COND(i < m, «prefix»(x, i), x(m + i - m))) = x",
					ByArith())
				bodies := a.Simplified(words, Fwd(pArity), Fwd(pLegs))
				a.Do(Simp(Fwd(pArity), Fwd(pLegs), Fwd(recover), Fwd(bodies)),
					Simp(
						Fwd(pAlphabet),
						Fwd(vAlphabet),
						Fwd(pSite),
						Fwd(vSite),
						Fwd(pSector),
						Fwd(vSector),
						Fwd(vArity),
						Fwd(vLegs)))
				arity := a.Have(
					"The two parts account for all variables of T",
					"m + (T.arity - m) = T.arity",
					ByArith(fits))
				index := a.Have(
					"Outside the prefix, subtracting m and adding it back preserves the index",
					"∀i:num. i < m ∨ i - m + m = i",
					ByArith())
				alphabet := a.Have(
					"Splitting the alphabet at m and shifting the suffix back preserves it, tail included",
					"(λi:num. COND(i < m, T.alphabet(i), T.alphabet(i - m + m))) = T.alphabet",
					Funext(),
					By(Normalized, index))
				sector := a.Have(
					"Splitting the sector function at m and shifting the suffix back preserves it, tail included",
					"(λi:num. COND(i < m, T.sector(i), T.sector(i - m + m))) = T.sector",
					Funext(),
					By(Normalized, index))
				a.Show(
					"The alphabet and sector agree even at inactive indices",
					By(arity, alphabet, sector))
			})
		}),
})}
