package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestTapsStep appends the next reading at a common height. The empty
// prefix uses the original test, including its choice of sites beyond the
// active legs. After the first reading those sites all have depth h.
var WindowTestTapsStep = windowTestTapsStepThm{family.Add(registry.ProofEntry{
	Name: "WindowTestTapsStep",
	Key:  "prop_db871885c01a55ee",
	Build: family.Sections(Statement{
		Binders:    "∀K:field_ops(A). ∀T:window_test. ∀f:(num → (num → num) → num). ∀h:real. ∀n:num.",
		Hypotheses: []string{"comm_ring_on(field_ring(K))"},
		Conclusion: "window_test_body(K, «next») = " +
			"cone_tap(K, window_test_body(K, «prefix»), f(n), depth_site(h))",
		Abbrev: Abbrev{
			{Name: "labels", Text: "λW:window_test. λj:num. " +
				"    COND(j < W.legs, " +
				"        {number_label(W.tapped(j,y)) | " +
				"            y | " +
				"            y ∈ indexed_functions({i:num | i < W.arity}, λi:num. 0, W.alphabet)}, " +
				"        {λk:num. 0})"},
			{Name: "word", Text: "λW:window_test. λx:(num → num). λj:num. " +
				"    COND(j < W.legs, number_label(W.tapped(j,x)), λk:num. 0)"},
			{Name: "prefix", Text: "COND(n = 0, T, window_test_taps(T, n, f, λj:num. h))"},
			{Name: "next", Text: "window_test_taps(T, n + 1, f, λj:num. h)"},
			{Name: "append", Text: "window_test_taps(«prefix», 1, λj:num. f(n), λj:num. h)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		agree := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). ∀U V:window_test.",
			Hypotheses: []string{
				"U.arity = V.arity",
				"U.alphabet = V.alphabet",
				"U.sector = V.sector",
				"U.legs = V.legs",
				"U.site = V.site",
				"∀j:num. j < U.legs ⇒ U.tapped(j) = V.tapped(j)",
			},
			Conclusion: "window_test_body(K, U) = window_test_body(K, V)",
		}, func(a *Argument, K *Expr[FieldOps[A]], U, V *Expr[WindowTest], data Fact) {
			fields := a.Conjuncts(
				data,
				"Arity",
				"Alphabets",
				"Sectors",
				"Leg count",
				"Sites",
				"Readings on the legs")
			labels := a.Have(
				"An active leg has the same image on the shared assignments",
				"«labels»(U) = «labels»(V)",
				Funext(),
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("j < U.legs"))
					b.When(
						"Use the common reading on this leg",
						func(c *Argument, active Fact) {
							read := c.Have(
								"The functions agree",
								"U.tapped(j) = V.tapped(j)",
								By(active, fields[5].At(j)))
							c.Do(Simp(Fwd(fields[0]), Fwd(fields[1]), Fwd(read)), By(active, fields[3]))
						})
					b.Otherwise(
						"Both alphabets are padded by the same singleton",
						func(c *Argument, past Fact) { c.Do(By(past, fields[3])) })
				}))
			words := a.Have(
				"Every assignment has the same padded word",
				"∀x:(num → num). «word»(U,x) = «word»(V,x)",
				Derive(func(b *Argument) {
					b.Fix()
					b.Do(Funext(), Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Do(By(fields[3], fields[5].At(j)))
					}))
				}))
			a.Show(
				"The two bodies use the same words over the same label sets",
				Simp(Fwd(window_product_formula.WindowTestBodyDef), Fwd(labels), Fwd(words)),
				Simp(Fwd(fields[0]), Fwd(fields[1]), Fwd(fields[2]), Fwd(fields[3]), Fwd(fields[4])),
				TrivialNormalized())
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			T *Expr[WindowTest],
			f *Expr[Fun2[Nat, Fun[Nat, Nat], Nat]],
			h *Expr[Real],
			n *Expr[Nat],
			ring Fact,
		) {
			fields := a.Have(
				"The variables and the number of legs agree",
				"«next».arity = «append».arity ∧ "+
					"«next».alphabet = «append».alphabet ∧ "+
					"«next».sector = «append».sector ∧ "+
					"«next».legs = «append».legs",
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("n = 0"))
					b.When(
						"Append to the original test",
						func(c *Argument, zero Fact) { c.Do(Simp(Fwd(zero), Fwd(WindowTestTapsDef)), ByArith()) })
					b.Otherwise(
						"Add one leg to the prefix",
						func(c *Argument, positive Fact) { c.Do(Simp(Fwd(positive), Fwd(WindowTestTapsDef)), ByArith()) })
				}))
			sites := a.Have(
				"Every added site has the same depth",
				"«next».site = «append».site",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("n = 0"))
					b.When(
						"The first extra site has depth h",
						func(c *Argument, zero Fact) { c.Do(Simp(Fwd(zero), Fwd(WindowTestTapsDef)), ByArith()) })
					b.Otherwise(
						"The prefix and the last leg have the same depth",
						func(c *Argument, positive Fact) { c.Do(Simp(Fwd(positive), Fwd(WindowTestTapsDef)), ByArith()) })
				}))
			taps := a.Have(
				"The last active index uses f at n",
				"∀j:num. j < «next».legs ⇒ «next».tapped(j) = «append».tapped(j)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("n = 0"))
					b.When(
						"The first added index reads f at zero",
						func(c *Argument, zero Fact) { c.Do(Simp(Fwd(zero), Fwd(WindowTestTapsDef)), ByArith()) })
					b.Otherwise(
						"The preceding indices retain their readings",
						func(c *Argument, positive Fact) {
							c.Do(Simp(Fwd(positive), Fwd(WindowTestTapsDef)), Derive(func(d *Argument) {
								active := d.Assume()
								location := d.Have(
									"Only the final leg can lie beyond the prefix",
									"j < T.legs + n ∨ (¬(j < T.legs) ∧ j - T.legs = n)",
									ByArith(active))
								d.Show(
									"The index difference selects exactly the last reading",
									By(location))
							}))
						})
				}))
			a.Show(
				"Apply the single tap identity to the prefix",
				By(
					ring,
					fields,
					sites,
					taps,
					At(agree, K, a.TermAs[WindowTest]("«next»"), a.TermAs[WindowTest]("«append»")),
					WindowTestTapBody.At(
						K, a.TermAs[WindowTest]("«prefix»"), a.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(n)"), h)))
		})
	}),
})}
