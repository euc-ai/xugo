package num_segment

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteBlockListing concatenates blocks of arbitrary finite widths in
// either order. Locate a block by the prefix sums, reflecting the position
// for reverse order. Subtracting the block's left endpoint in either case
// preserves its internal order. A block of width zero receives no position.
var FiniteBlockListing = finiteBlockListingThm{family.Add(registry.ProofEntry{
	Name: "FiniteBlockListing",
	Key:  "prop_ff7bcec70e7a32ee",
	Build: family.Sections(Statement{
		Binders: "∀B:set(P). ∀δ:(num → P). ∀r:num. ∀m:(P → num). ∀k:(num → num). ∀b:bool.",
		Hypotheses: []string{
			"B = image(δ, «indices»)",
			"injective_on(«indices», δ)",
			"k(0) = 0",
			"∀s:num. s < r ⇒ k(suc(s)) = m(δ(s)) + k(s)",
		},
		Conclusion: "∃d:(P → num). ∃g:(num → prod(P, num)). " +
			"    (∀s:num. s < r ⇒ d(δ(s)) = «blockStart»(s)) ∧ " +
			"    (∀j:num. " +
			"        j < k(r) ⇒ fst(g(j)) ∈ B ∧ snd(g(j)) < m(fst(g(j))) ∧ d(fst(g(j))) + snd(g(j)) = j) ∧ " +
			"    (∀p:P. ∀l:num. p ∈ B ∧ l < m(p) ⇒ d(p) + l < k(r) ∧ g(d(p) + l) = (p, l))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{s:num | s < r}"},
			{Name: "index", Text: "λp:P. inverse_on(«indices», δ, p)"},
			{Name: "blockStart", Text: "λs:num. COND(b, k(r) - k(suc(s)), k(s))"},
			{Name: "scan", Text: "λj:num. COND(b, k(r) - 1 - j, j)"},
			{Name: "block", Text: "λj:num. h(«scan»(j))"},
			{Name: "owner", Text: "λj:num. δ(«block»(j))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			crossing := ctx.Lemma(Statement{
				Binders: "∀k:(num → num). ∀u r:num.",
				Hypotheses: []string{
					"k(0) = 0",
					"u < k(r)",
				},
				Conclusion: "∃s:num. s < r ∧ k(s) ≤ u ∧ u < k(suc(s))",
			}, func(a *Argument, k *Arrow[Nat, Nat], u, r *Expr[Nat]) {
				a.Induct(r)
				a.Base(
					"there is no position below the initial endpoint",
					ByArith())
				a.Step(
					"a crossing occurs in the old prefix or at its last step",
					func(a *Argument, earlier Fact) {
						bounds := a.Assume()
						a.Cases(a.TermAs[Bool]("u < k(r)"))
						a.When(
							"the old prefix already reaches past u",
							func(a *Argument, below Fact) {
								s, meets := a.ObtainAs[Nat](
									"choose the earlier crossing",
									"∃s:num. s < r ∧ k(s) ≤ u ∧ u < k(suc(s))",
									By(below, bounds, earlier))
								a.Take(s)
								a.Show(
									"the same crossing remains in the longer prefix",
									ByArith(meets))
							})
						a.Otherwise(
							"the last step crosses u",
							func(a *Argument, beyond Fact) {
								a.Take(r)
								a.Show(
									"u lies between the final two endpoints",
									ByArith(beyond, bounds))
							})
					})
			})

			monotone := ctx.Lemma(Statement{
				Binders: "∀k:(num → num). ∀r i j:num.",
				Hypotheses: []string{
					"∀s:num. s < r ⇒ k(s) ≤ k(suc(s))",
					"i ≤ j",
					"j ≤ r",
				},
				Conclusion: "k(i) ≤ k(j)",
			}, func(a *Argument, k *Arrow[Nat, Nat], r, i, j *Expr[Nat]) {
				a.Induct(j)
				a.Base(
					"the only possible earlier index is zero",
					ByArith())
				a.Step(
					"compare through j unless i is the new endpoint",
					func(a *Argument, throughJ Fact) {
						bounds := a.Conjuncts(
							a.Assume(),
							"successive endpoints are ordered",
							"i is no later than the new endpoint",
							"this step lies in the prefix")
						a.Show(
							"the last step can only increase the endpoint",
							ByArith(bounds[0], bounds[1], bounds[2], throughJ, bounds[0].At(j)))
					})
			})

			locate := ctx.Lemma(Statement{
				Binders: "∀k:(num → num). ∀r:num.",
				Hypotheses: []string{
					"k(0) = 0",
					"∀s:num. s < r ⇒ k(s) ≤ k(suc(s))",
				},
				Conclusion: "∃h:(num → num). " +
					"    (∀u:num. u < k(r) ⇒ h(u) < r ∧ k(h(u)) ≤ u ∧ u < k(suc(h(u)))) ∧ " +
					"    (∀s u:num. s < r ∧ k(s) ≤ u ∧ u < k(suc(s)) ⇒ h(u) = s)",
			}, func(a *Argument, k *Arrow[Nat, Nat], r *Expr[Nat], zero, ordered Fact) {
				covered := a.Have(
					"every position belongs to some half-open interval",
					"∀u:num. u < k(r) ⇒ ∃s:num. s < r ∧ k(s) ≤ u ∧ u < k(suc(s))",
					By(zero, crossing))
				h, chosen := a.ObtainAs[Fun[Nat, Nat]](
					"choose a containing interval at every position",
					"∃h:(num → num). ∀u:num. u < k(r) ⇒ h(u) < r ∧ k(h(u)) ≤ u ∧ u < k(suc(h(u)))",
					By(covered))
				a.Take(h)
				a.Show(
					"the containing interval determines its own index",
					SplitConj(
						Case(
							"the chosen interval contains the position",
							By(chosen)),
						Case(
							"two different intervals cannot share a position",
							Derive(func(a *Argument) {
								s := a.FixAs[Nat]("s")
								u := a.FixAs[Nat]("u")
								inside := a.Assume()
								orderedEnds := a.Have(
									"endpoints stay ordered across any intervening blocks",
									"∀i j:num. i ≤ j ∧ j ≤ r ⇒ k(i) ≤ k(j)",
									By(ordered, monotone))
								next := a.TermAs[Nat]("suc(s)")
								a.Show(
									"in either strict order the earlier interval ends at or before the next begins",
									ByArith(
										inside,
										orderedEnds.At(next, r),
										chosen.At(u),
										orderedEnds.At(next, a.TermAs[Nat]("h(u)")),
										orderedEnds.At(a.TermAs[Nat]("suc(h(u))"), s)))
							}))))
			})

			reflectedInterval := ctx.Lemma(Statement{
				Binders: "∀n x y w d j:num. ∀b:bool.",
				Hypotheses: []string{
					"y = w + x",
					"y ≤ n",
					"d = COND(b, n - y, x)",
				},
				Conclusion: "d ≤ j ∧ j < d + w ⇔ j < n ∧ x ≤ «position» ∧ «position» < y",
				Abbrev:     Abbrev{{Name: "position", Text: "COND(b, n - 1 - j, j)"}},
			}, func(a *Argument, n, x, y, w, d, j *Expr[Nat], b *Expr[Bool], interval Fact) {
				a.Show(
					"reflection sends the half-open interval from x to y to the one from n − y to n − x",
					ByArith(interval))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				B *Expr[Set[P]],
				δ *Arrow[Nat, P],
				r *Expr[Nat],
				m *Arrow[P, Nat],
				k *Arrow[Nat, Nat],
				b *Expr[Bool],
				listed, distinct, zero, increment Fact,
			) {
				indices := a.TermAs[Set[Nat]]("«indices»")
				d, offset := a.ObtainAs[Fun[P, Nat]](
					"give each block the offset at its unique listing index",
					"∃d:(P → num). ∀s:num. s < r ⇒ d(δ(s)) = «blockStart»(s)",
					Derive(func(a *Argument) {
						a.Take(a.TermAs[Fun[P, Nat]]("λp:P. «blockStart»(«index»(p))"))
						s := a.FixAs[Nat]("s")
						inRange := a.Assume()
						a.Show(
							"injectivity recovers the index used to compute this offset",
							By(distinct, inRange, functions.InverseOnLeft.At(indices, δ, s)))
					}))
				ordered := a.Have(
					"widths are nonnegative so successive endpoints are ordered",
					"∀s:num. s < r ⇒ k(s) ≤ k(suc(s))",
					a.ForEach(func(s *Expr[Nat]) Action { return ByArith(increment.At(s)) }))
				_, locator := a.UnpackAs[Fun[Nat, Nat]](GroupPremises(zero, ordered, At(locate, k, r)), "h")
				contains := a.Have(
					"scanning from the selected end detects exactly the positions in a block",
					Statement{
						Binders: "∀s j:num.",
						Hypotheses: []string{
							"s < r",
						},
						Conclusion: "d(δ(s)) ≤ j ∧ j < d(δ(s)) + m(δ(s)) ⇔ " +
							"j < k(r) ∧ k(s) ≤ «scan»(j) ∧ «scan»(j) < k(suc(s))",
					},
					Derive(func(a *Argument) {
						s := a.FixAs[Nat]("s")
						a.FixAs[Nat]("j")
						inRange := a.Assume()
						end := a.Have(
							"the block ends no later than the total length",
							"k(suc(s)) ≤ k(r)",
							ByArith(inRange, ordered, At(monotone, k, r, a.TermAs[Nat]("suc(s)"), r)))
						a.Show(
							"apply the interval formula with this width and offset",
							By(inRange, increment.At(s), end, offset.At(s), reflectedInterval))
					}))
				location := a.Conjuncts(
					locator,
					"h finds the interval containing a position",
					"h returns the index of any interval containing it")
				a.Take(d)
				a.Take(a.TermAs[Fun[Nat, Prod[P, Nat]]]("λj:num. («owner»(j), j - d(«owner»(j)))"))
				a.Show(
					"adding the offset and decoding a position are inverse operations",
					SplitConjAll(
						Case(
							"every offset uses the prescribed block order",
							By(offset)),
						Case(
							"each position decodes to a valid block and an offset within it",
							Derive(func(a *Argument) {
								j := a.FixAs[Nat]("j")
								inRange := a.Assume()
								a.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
								located := a.Have(
									"the scanned position lies between the selected endpoints",
									"«block»(j) < r ∧ k(«block»(j)) ≤ «scan»(j) ∧ «scan»(j) < k(suc(«block»(j)))",
									ByArith(inRange, location[0].At(a.TermAs[Nat]("«scan»(j)"))))
								s := a.TermAs[Nat]("«block»(j)")
								member := a.Have(
									"the selected block occurs in the listing",
									"«owner»(j) ∈ B",
									By(listed, located, set_image.FunInImage.At(δ, indices, s)))
								a.Show(
									"subtract the left endpoint to recover the local coordinate",
									ByArith(member, inRange, located, contains.At(s, j)))
							})),
						Case(
							"each allowed local coordinate decodes back to its original pair",
							Derive(func(a *Argument) {
								p := a.FixAs[P]("p")
								a.FixAs[Nat]("l")
								valid := a.Assume()
								s, index := a.ObtainAs[Nat](
									"take the listing index of p",
									"∃s:num. s < r ∧ p = δ(s)",
									By(listed, valid, set_basic.InImage.At(δ, indices, p)))
								j, address := a.LetAs[Nat]("j", "d(p) + l")
								located := a.Have(
									"the encoded position lies in range and identifies the original block",
									"j < k(r) ∧ «block»(j) = s",
									ByArith(index, valid, address, contains.At(s, j), location[1].At(s, a.TermAs[Nat]("«scan»(j)"))))
								a.Show(
									"subtracting the same offset recovers l",
									ByArith(located, index, address))
							}))))
			})
		}),
})}
