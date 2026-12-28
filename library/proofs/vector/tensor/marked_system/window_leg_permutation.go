package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestLegPermutation — permuting the legs of a test with their sites
// and taps gives an extension along the identity on variables. Its extra
// factor checks that the word is padded by zero beyond the permuted legs.
var WindowTestLegPermutation = windowTestLegPermutationThm{family.Add(registry.ProofEntry{
	Name: "WindowTestLegPermutation",
	Key:  "prop_dfce131f293a8fa3",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀T U:window_test. ∀w:(num → num).",
		Hypotheses: []string{
			"comm_ring_on(field_ring(K))",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"cone_context_on(K, ν, window_test_body(K, U))",
			"T.arity = U.arity",
			"T.alphabet = U.alphabet",
			"T.sector = U.sector",
			"injective_on({j:num | j < T.legs}, w)",
			"∀j:num. j < T.legs ⇒ w(j) < U.legs ∧ U.site(w(j)) = T.site(j) ∧ U.tapped(w(j)) = T.tapped(j)",
			"∀l:num. l < U.legs ⇒ ∃j:num. j < T.legs ∧ w(j) = l",
		},
		Conclusion: "cone_extension(K, ν, window_test_body(K, T), window_test_body(K, U), λi:num. i)",
		Abbrev: Abbrev{
			{Name: "word", Text: "λW:window_test. λx:(num → num). λj:num. " +
				"    COND(j < W.legs, number_label(W.tapped(j, x)), λk:num. 0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		wordProjection := ctx.Lemma(Statement{
			Binders: "∀T U:window_test. ∀w x:(num → num). ∀y:(num → num → num).",
			Hypotheses: []string{
				"∀j:num. j < T.legs ⇒ w(j) < U.legs ∧ U.tapped(w(j)) = T.tapped(j)",
				"∀l:num. l < U.legs ⇒ ∃j:num. j < T.legs ∧ w(j) = l",
			},
			Conclusion: "y = «word»(U, x) ⇔ " +
				"(λj:num. COND(j < T.legs, y(w(j)), λk:num. 0)) = «word»(T, x) ∧ " +
				"(∀l:num. ¬(l < U.legs) ⇒ y(l) = λk:num. 0)",
		}, func(
			a *Argument,
			T, U *Expr[WindowTest],
			w *Arrow[Nat, Nat],
			preserves, covers Fact,
			x *Arrow[Nat, Nat],
			y *Arrow2[Nat, Nat, Nat],
		) {
			a.Iff()
			a.Forward(
				"Read the word of U along w",
				func(b *Argument, word Fact) {
					b.Show(
						"The taps agree on every old leg and the tail of the word is zero",
						word.Rw(),
						By(preserves))
				})
			a.Backward(
				"Recover each letter of U from its preimage or the padding",
				func(b *Argument, matches Fact) {
					parts := b.Conjuncts(
						matches,
						"The projected word is the word of T",
						"All letters past the legs of U are zero")
					b.Do(Funext())
					l := b.FixAs[Nat]("l")
					b.FixAs[Nat]()
					b.Cases(b.TermAs[Bool]("l < U.legs"))
					b.When(
						"A leg of U has a preimage in T",
						func(c *Argument, active Fact) {
							j, preimage := c.UnpackAs[Nat](GroupPremises(active, covers.At(l)), "j")
							c.Show(
								"The projected letter at j reads the tap at l",
								By(preserves.At(j), parts[0], preimage))
						})
					b.Otherwise(
						"Beyond the legs both letters are zero",
						func(c *Argument, off Fact) {
							c.Do(By(Normalized, off, parts[1].At(l)))
						})
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			T, U *Expr[WindowTest],
			ring Fact,
			source, target cone_context.ConeContextFact[on.K],
			arity, alphabet, sector Fact,
			w *Arrow[Nat, Nat],
			injective, preserves, covers Fact,
		) {
			R := a.TermAs[RingOps[A]]("field_ring(K)")
			one := a.Have(
				"The unit belongs to the coefficient ring",
				"K.one ∈ K.carrier",
				By(ring, comm_ring.OneIn.At(R)))
			zero := a.Have(
				"Zero belongs to the coefficient ring",
				"K.zero ∈ K.carrier",
				By(ring, comm_ring.ZeroIn.At(R)))
			reads := a.Have(
				"Forget the sites when comparing the two words",
				"∀j:num. j < T.legs ⇒ w(j) < U.legs ∧ U.tapped(w(j)) = T.tapped(j)",
				By(preserves))
			a.Do(Unfold(cone_context.ConeExtensionDef), SplitConj(
				Case(
					"The identity preserves the variables, alphabets and sectors",
					By(source, target, arity, alphabet, sector, functions.InjectiveOnDef)),
				Case(
					"Send the legs along w and test the padding beyond them",
					Witness(w),
					Witness(a.TermAs[Fun2[Fun[Nat, Nat], Op[Nat], A]](
						"λx:(num → num). λy:(num → num → num). "+
							"    COND(∀l:num. ¬(l < U.legs) ⇒ y(l) = (λk:num. 0), K.one, K.zero)")),
					Unfold(cone_context.ConeLegEmbeddingDef),
					SplitConj(
						Case(
							"The factor depends only on labels outside the image",
							SplitConj(
								Case(
									"The legs have distinct images at the prescribed sites and the factor lies in K",
									By(injective, preserves, one, zero)),
								Case(
									"Agreement outside the image includes the entire tail",
									Derive(func(b *Argument) {
										b.FixAs[Op[Nat]]("y")
										b.FixAs[Op[Nat]]("z")
										agree := b.Assume()
										b.Show(
											"Every image leg lies within the legs of U",
											By(agree, preserves))
									})))),
						Case(
							"Compare the two basis tensors at each assignment",
							Derive(func(b *Argument) {
								x := b.FixAs[Fun[Nat, Nat]]("x")
								y := b.FixAs[Op[Nat]]("y")
								assignment := b.Assume()
								b.Do(SplitConj(
									Case(
										"Corresponding taps have the same range of labels",
										Derive(func(c *Argument) {
											j := c.FixAs[Nat]("j")
											active := c.Assume()
											tap := c.Have(
												"The same tap is read at w(j)",
												"U.tapped(w(j)) = T.tapped(j)",
												By(preserves, active))
											c.Show(
												"Both label sets are its image on the same assignments",
												tap.Rw(),
												alphabet.Rw(),
												arity.Rw(),
												By(active, preserves.At(j)))
										})),
									Case(
										"The coefficient is the product of the projected coefficient and the padding indicator",
										Derive(func(c *Argument) {
											pull := c.Have(
												"Pulling the assignment back along the identity fixes it",
												"cone_assignment_pull(T.arity, λi:num. i, x) = x",
												By(
													Normalized,
													arity,
													assignment,
													cone_context.ConeAssignmentPullIdentity.At(c.TermAs[ConeContext[A]]("window_test_body(K, U)"), x)))
											match := c.Simplified(GroupPremises(reads, covers, At(wordProjection, T, U, w, x, y)))
											c.Show(
												"The indicator of a conjunction multiplies the two indicators",
												pull.Rw(),
												match.Rw(),
												By(
													one,
													zero,
													ring,
													comm_ring.MulMonoidOn.At(R),
													comm_monoid.RightIdentityOn,
													comm_ring.MulRightZeroOn))
										}))))
							}))))))
		})
	}),
})}
