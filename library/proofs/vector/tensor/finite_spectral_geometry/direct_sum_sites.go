package finite_spectral_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// A direct sum of two tensors on S, formed over a larger support S ∪ K, carries on each site of K
// the two tagged zero labels and nothing else. Summing the two tags out at one such site is a
// restriction, and it gives back the direct sum formed one site smaller.

// DirectSumRestrictsFromMoreSites — the direct sum of two tensors on a nonempty S, formed over S, is
// a restriction of their direct sum formed over S together with finitely many sites K outside S:
// adding the sites of K one at a time, the unit map at the new site adds its two tags.
var DirectSumRestrictsFromMoreSites = directSumRestrictsFromMoreSitesThm{family.Add(registry.ProofEntry{
	Name: "DirectSumRestrictsFromMoreSites",
	Key:  "prop_8c3d2c4fa4c60b8a",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S:set(B). ∀T U:site_tensor(A, B). ∀K:set(B).",
		Hypotheses: []string{
			"S ≠ ∅",
			"site_tensor_on(R, S, T)",
			"site_tensor_on(R, S, U)",
			"finite(K)",
			"∀z:B. z ∈ K ⇒ z ∉ S",
		},
		Conclusion: "site_restriction(R, " +
			"    S ∪ K, " +
			"    site_direct_sum(R, S, T, U), " +
			"    site_direct_sum(R, S ∪ K, T, U))",
		Abbrev: Abbrev{
			{Name: "zero label", Text: "λk:num. 0"},
			{Name: "uniform tag", Text: "λI:set(B). λL:(B → set(num → num)). λy:(B → num → num). λb:num. " +
				"    (∀t:B. t ∈ I ⇒ ∃u:(num → num). u ∈ L(t) ∧ y(t) = label_pair(number_label(b),u)) ∧ " +
				"    (∀t:B. t ∉ I ⇒ y(t) = «zero label»)"},
			{Name: "inserted tag", Text: "λs:B. λy:(B → num → num). λa:num. λt:B. " +
				"    COND(t=s,label_pair(number_label(a),«zero label»),y(t))"},
			{Name: "payload word", Text: "λy:(B → num → num). λt:B. λk:num. y(t)(2*k+1)"},
			{Name: "unit map", Text: "λR:ring_ops(A). λs:B. λT:site_tensor(A, B). " +
				"    site_map(R, s, {«zero label»}, λv:(num → num). λu:(num → num). R.one, T)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A word that is the zero label at an inactive site s carries a uniform tag over
			// insert(s, S), once the tag a is placed at s, exactly when a is that tag and the word
			// carries it over S.
			insertedTagUniform := ctx.Lemma(Statement{
				Binders: "∀S:set(B). ∀s:B. ∀L:(B → set(num → num)). ∀y:(B → num → num). ∀a b:num.",
				Hypotheses: []string{
					"s ∉ S",
					"L(s) = {«zero label»}",
					"y(s) = «zero label»",
				},
				Conclusion: "«uniform tag»(insert(s, S), L, λt:B. «inserted tag»(s, y, a, t), b) ⇔ " +
					"a = b ∧ «uniform tag»(S, L, y, b)",
			},
				func(
					arg *Argument,
					S *Expr[Set[B]],
					s *Expr[B],
					L *Arrow[B, Set[Fun[Nat, Nat]]],
					y *Arrow[B, Fun[Nat, Nat]],
					a, b *Expr[Nat],
					inactive, defaultLabels, defaultWord Fact,
				) {
					zero := arg.TermAs[Fun[Nat, Nat]]("«zero label»")
					arg.Iff()
					arg.Forward(
						"a uniform tag over insert(s, S) is the inserted one, and it is uniform over S",
						func(arg *Argument, extended Fact) {
							parts := arg.Conjuncts(
								extended,
								"every site of insert(s, S) carries the tag b",
								"every other site carries the zero label")
							tagged, zeroOff := parts[0], parts[1]
							arg.Show(
								"read the tag at s, and restrict the rest to S",
								SplitConj(
									Case(
										"at s the inserted tag a is the tag b",
										Derive(func(arg *Argument) {
											active := arg.Have(
												"s lies in insert(s, S)",
												"s ∈ insert(s, S)",
												BySets())
											u, pairing := arg.ObtainAs[Fun[Nat, Nat]](
												"the word at s pairs the tag b with a label",
												"∃u:(num → num). "+
													"    u ∈ L(s) ∧ label_pair(number_label(a), «zero label») = label_pair(number_label(b), u)",
												By(Normalized, tagged.At(s), active))
											tagsEqual := arg.Have(
												"paired labels agree in their first parts",
												"number_label(a) = number_label(b)",
												By(
													pairing,
													site_tensor.LabelPairInjective.At(
														arg.TermAs[Fun[Nat, Nat]]("number_label(a)"),
														zero,
														arg.TermAs[Fun[Nat, Nat]]("number_label(b)"),
														u)))
											atZero := arg.Have(
												"so they agree at the place 0",
												"number_label(a, 0) = number_label(b, 0)",
												By(Normalized, tagsEqual))
											origin := arg.TermAs[Nat]("0")
											arg.Show(
												"a number label reads its number at the place 0",
												ByArith(atZero, site_tensor.NumberLabelDef.At(a, origin), site_tensor.NumberLabelDef.At(b, origin)))
										})),
									Case(
										"the word carries the tag b over S",
										SplitConj(
											Case(
												"each site of S carries the tag b",
												Derive(func(arg *Argument) {
													t := arg.FixAs[B]()
													old := arg.Assume()
													arg.Show(
														"a site of S is not s, so its word is unchanged",
														By(inactive, old, tagged.At(t), set_basic.InInsert.At(S, s, t)))
												})),
											Case(
												"each site off S carries the zero label",
												Derive(func(arg *Argument) {
													t := arg.FixAs[B]()
													outside := arg.Assume()
													arg.Cases(arg.TermAs[Bool]("t = s"))
													arg.When(
														"at s the old word is the zero label",
														func(arg *Argument, atInserted Fact) {
															arg.Show(
																"the inserted word at s is the old zero label",
																By(Normalized, atInserted, defaultWord))
														})
													arg.Otherwise(
														"off insert(s, S) the word is unchanged and zero",
														func(arg *Argument, elsewhere Fact) {
															arg.Show(
																"off insert(s, S) the inserted word is the old one, which is zero",
																By(Normalized, elsewhere, outside, zeroOff.At(t), set_basic.InInsert.At(S, s, t)))
														})
												})),
										)),
								))
						})
					arg.Backward(
						"the tag a placed at s extends a uniform tag a over S",
						func(arg *Argument, original Fact) {
							parts := arg.Conjuncts(
								original,
								"the inserted tag is b",
								"every site of S carries the tag b",
								"every site off S carries the zero label")
							tagsEqual, tagged, zeroOff := parts[0], parts[1], parts[2]
							arg.Show(
								"check the sites of insert(s, S) and the sites off it",
								SplitConj(
									Case(
										"each site of insert(s, S) carries the tag b",
										Derive(func(arg *Argument) {
											t := arg.FixAs[B]()
											active := arg.Assume()
											arg.Cases(arg.TermAs[Bool]("t = s"))
											arg.When(
												"at s the payload is the zero label",
												func(arg *Argument, atInserted Fact) {
													arg.Take(zero)
													arg.Show(
														"the zero label is the label at s",
														By(
															Normalized,
															atInserted,
															tagsEqual,
															defaultLabels,
															set_basic.InInsert.At(arg.TermAs[Set[Fun[Nat, Nat]]]("∅"), zero, zero)))
												})
											arg.Otherwise(
												"a site of S keeps its tagged word",
												func(arg *Argument, elsewhere Fact) {
													arg.Show(
														"the inserted word at a site of S is the old tagged word",
														By(Normalized, tagged.At(t), active, elsewhere, set_basic.InInsert.At(S, s, t)))
												})
										})),
									Case(
										"each site off insert(s, S) keeps the zero label",
										Derive(func(arg *Argument) {
											t := arg.FixAs[B]()
											outside := arg.Assume()
											arg.Show(
												"a site off insert(s, S) is off S and is not s",
												CondRewrite(),
												By(Normalized, outside, zeroOff.At(t), set_basic.InInsert.At(S, s, t)))
										})),
								))
						})
				})
			// Placing a tag at a site where the word is the zero label leaves the payload words unchanged.
			insertedTagPayload := ctx.Lemma(Statement{
				Binders:    "∀s:B. ∀y:(B → num → num). ∀a:num.",
				Hypotheses: []string{"y(s) = «zero label»"},
				Conclusion: "(λt:B. λk:num. «payload word»(λu:B. «inserted tag»(s, y, a, u), t, k)) = " +
					"λt:B. λk:num. «payload word»(y, t, k)",
			},
				func(arg *Argument, s *Expr[B], y *Arrow[B, Fun[Nat, Nat]], a *Expr[Nat], defaultWord Fact) {
					arg.Do(Funext())
					arg.FixAs[B]()
					k := arg.FixAs[Nat]()
					arg.Show(
						"off s the word is unchanged, and at s the payload of the tagged zero label is zero",
						CondRewrite(),
						By(
							defaultWord,
							site_tensor.LabelPairEval.At(
								arg.TermAs[Fun[Nat, Nat]]("number_label(a)"),
								arg.TermAs[Fun[Nat, Nat]]("«zero label»"),
								k)))
				})
			// At an inactive site s the coefficients of the two tagged extensions of a word add up to
			// the coefficient of the word in the direct sum over S.
			taggedCoefficientsAdd := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀S:set(B). ∀s:B. ∀T U:site_tensor(A, B). ∀y:(B → num → num).",
				Hypotheses: []string{
					"S ≠ ∅",
					"s ∉ S",
					"site_tensor_on(R, S, T)",
					"site_tensor_on(R, S, U)",
					"y(s) = «zero label»",
				},
				Conclusion: "site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. «inserted tag»(s, y, 0, t)) + " +
					"site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. «inserted tag»(s, y, 1, t)) = " +
					"site_direct_sum(R, S, T, U).coeff(y)",
			},
				func(
					arg *Argument,
					R comm_ring.CommRingFact[on.R],
					S *Expr[Set[B]],
					s *Expr[B],
					T, U *Expr[SiteTensor[A, B]],
					y *Arrow[B, Fun[Nat, Nat]],
					nonempty, inactive, onT, onU, defaultWord Fact,
				) {
					ring := arg.TermAs[RingOps[A]]("R")
					firstLabels := arg.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels")
					secondLabels := arg.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("U.labels")
					first, second := arg.TermAs[Nat]("0"), arg.TermAs[Nat]("1")
					payloads := arg.TermAs[Fun2[B, Nat, Nat]]("λt:B. λk:num. «payload word»(y, t, k)")
					firstDefault := arg.Have(
						"T has only the zero label at the inactive site",
						"T.labels(s) = {«zero label»}",
						By(inactive, onT, site_tensor.OnOutside.At(ring, S, T, s)))
					secondDefault := arg.Have(
						"so has U",
						"U.labels(s) = {«zero label»}",
						By(inactive, onU, site_tensor.OnOutside.At(ring, S, U, s)))
					firstPayloads := arg.Have(
						"placing the first tag leaves the payloads unchanged",
						"(λt:B. λk:num. «payload word»(λu:B. «inserted tag»(s, y, 0, u), t, k)) = "+
							"λt:B. λk:num. «payload word»(y, t, k)",
						By(defaultWord, At(insertedTagPayload, s, y, first)))
					secondPayloads := arg.Have(
						"so does placing the second",
						"(λt:B. λk:num. «payload word»(λu:B. «inserted tag»(s, y, 1, u), t, k)) = "+
							"λt:B. λk:num. «payload word»(y, t, k)",
						By(defaultWord, At(insertedTagPayload, s, y, second)))
					firstInFirst := arg.Have(
						"with the first tag placed, the word is first-tagged exactly when y is",
						"«uniform tag»(insert(s, S), T.labels, λt:B. «inserted tag»(s, y, 0, t), 0) ⇔ "+
							"0 = 0 ∧ «uniform tag»(S, T.labels, y, 0)",
						By(inactive, defaultWord, firstDefault, At(insertedTagUniform, S, s, firstLabels, y, first, first)))
					firstInSecond := arg.Have(
						"with the first tag placed, the word is never second-tagged",
						"«uniform tag»(insert(s, S), U.labels, λt:B. «inserted tag»(s, y, 0, t), 1) ⇔ "+
							"0 = 1 ∧ «uniform tag»(S, U.labels, y, 1)",
						By(
							inactive,
							defaultWord,
							secondDefault,
							At(insertedTagUniform, S, s, secondLabels, y, first, second)))
					secondInFirst := arg.Have(
						"with the second tag placed, the word is never first-tagged",
						"«uniform tag»(insert(s, S), T.labels, λt:B. «inserted tag»(s, y, 1, t), 0) ⇔ "+
							"1 = 0 ∧ «uniform tag»(S, T.labels, y, 0)",
						By(
							inactive,
							defaultWord,
							firstDefault,
							At(insertedTagUniform, S, s, firstLabels, y, second, first)))
					secondInSecond := arg.Have(
						"with the second tag placed, the word is second-tagged exactly when y is",
						"«uniform tag»(insert(s, S), U.labels, λt:B. «inserted tag»(s, y, 1, t), 1) ⇔ "+
							"1 = 1 ∧ «uniform tag»(S, U.labels, y, 1)",
						By(
							inactive,
							defaultWord,
							secondDefault,
							At(insertedTagUniform, S, s, secondLabels, y, second, second)))
					firstCoefficientIn := arg.Have(
						"T's coefficient at the payloads is a ring element",
						"T.coeff(λt:B. λk:num. «payload word»(y, t, k)) ∈ R.carrier",
						By(R, onT, site_tensor.OnCoeffIn.At(ring, S, T, payloads)))
					secondCoefficientIn := arg.Have(
						"so is U's",
						"U.coeff(λt:B. λk:num. «payload word»(y, t, k)) ∈ R.carrier",
						By(R, onU, site_tensor.OnCoeffIn.At(ring, S, U, payloads)))
					exclusive := arg.Have(
						"over a nonempty S a word carries at most one of the two tags",
						"«uniform tag»(S, T.labels, y, 0) ⇒ ¬«uniform tag»(S, U.labels, y, 1)",
						Derive(func(arg *Argument) {
							firstTagged := arg.Conjuncts(
								arg.Assume(),
								"every site of S carries the first tag",
								"every site off S carries the zero label")[0]
							t, active := arg.ObtainAs[B](
								"S has a site",
								"∃t:B. t ∈ S",
								BySets(nonempty))
							arg.Show(
								"the word at that site cannot carry both tags",
								By(firstTagged.At(t), active, site_tensor.TaggedLabelsApart))
						}))
					addition := arg.Have(
						"the additive operations of R form a commutative monoid",
						"comm_monoid_on(R.carrier, R.add, R.zero)",
						By(R, comm_ring.AddMonoidOn.At(ring)))
					zeroIn := arg.Have(
						"zero is a ring element",
						"R.zero ∈ R.carrier",
						By(R, comm_ring.ZeroIn.At(ring)))
					carrier := arg.TermAs[Set[A]]("R.carrier")
					add := arg.TermAs[Op[A]]("R.add")
					zeroElement := arg.TermAs[A]("R.zero")
					zeroSum := arg.Have(
						"zero plus zero is zero",
						"R.zero + R.zero = R.zero",
						By(addition, zeroIn, comm_monoid.LeftIdentityOn.At(carrier, add, zeroElement, zeroElement)))
					firstPlusZero := arg.Have(
						"adding zero keeps T's coefficient",
						"T.coeff(λt:B. λk:num. «payload word»(y, t, k)) + R.zero = "+
							"T.coeff(λt:B. λk:num. «payload word»(y, t, k))",
						By(
							addition,
							firstCoefficientIn,
							comm_monoid.RightIdentityOn.At(
								carrier,
								add,
								zeroElement,
								arg.TermAs[A]("T.coeff(λt:B. λk:num. «payload word»(y, t, k))"))))
					zeroPlusSecond := arg.Have(
						"and U's",
						"R.zero + U.coeff(λt:B. λk:num. «payload word»(y, t, k)) = "+
							"U.coeff(λt:B. λk:num. «payload word»(y, t, k))",
						By(
							addition,
							secondCoefficientIn,
							comm_monoid.LeftIdentityOn.At(
								carrier,
								add,
								zeroElement,
								arg.TermAs[A]("U.coeff(λt:B. λk:num. «payload word»(y, t, k))"))))
					zeroNotOne := arg.Have(
						"the tags 0 and 1 differ",
						"0 ≠ 1",
						ByArith())
					oneNotZero := arg.Have(
						"and 1 differs from 0",
						"1 ≠ 0",
						ByArith())
					arg.Show(
						"read the three coefficients by their tags: the first-tagged word "+
							"takes T's coefficient, the second-tagged U's, and no word takes both",
						Simp(Fwd(site_tensor.SiteDirectSumDef), Fwd(site_tensor.SiteCoeffDef)),
						Simp(
							Fwd(firstInFirst),
							Fwd(secondInFirst),
							Fwd(firstInSecond),
							Fwd(secondInSecond),
							Fwd(firstPayloads),
							Fwd(secondPayloads)),
						Simp(Fwd(zeroNotOne), Fwd(oneNotZero)),
						CondRewrite(),
						By(zeroSum, zeroPlusSecond, firstPlusZero, exclusive))
				})
			// At an inactive site s the unit map with the zero label as its only target label adds
			// up the two tags there, so it turns the direct sum over insert(s, S) into the one over S.
			unitMapErasesSite := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀S:set(B). ∀s:B. ∀T U:site_tensor(A, B).",
				Hypotheses: []string{
					"S ≠ ∅",
					"s ∉ S",
					"site_tensor_on(R, S, T)",
					"site_tensor_on(R, S, U)",
				},
				Conclusion: "«unit map»(R, s, site_direct_sum(R, insert(s, S), T, U)) = " +
					"site_direct_sum(R, S, T, U)",
			},
				func(
					arg *Argument,
					R comm_ring.CommRingFact[on.R],
					S *Expr[Set[B]],
					s *Expr[B],
					T, U *Expr[SiteTensor[A, B]],
					nonempty, inactive, onT, onU Fact,
				) {
					ring := arg.TermAs[RingOps[A]]("R")
					enlarged := arg.TermAs[Set[B]]("insert(s, S)")
					smallSum := arg.TermAs[SiteTensor[A, B]]("site_direct_sum(R, S, T, U)")
					largeSum := arg.TermAs[SiteTensor[A, B]]("site_direct_sum(R, insert(s, S), T, U)")
					mapped := arg.TermAs[SiteTensor[A, B]]("«unit map»(R, s, site_direct_sum(R, insert(s, S), T, U))")
					zeroLabels := arg.TermAs[Set[Fun[Nat, Nat]]]("{«zero label»}")
					unitEntries := arg.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
						"λv:(num → num). λu:(num → num). R.one")
					labelsAgree := arg.Have(
						"the unit map has the labels of the smaller direct sum",
						"«unit map»(R, s, site_direct_sum(R, insert(s, S), T, U)).labels = "+
							"site_direct_sum(R, S, T, U).labels",
						Derive(func(arg *Argument) {
							arg.Do(
								Simp(
									Fwd(site_tensor.SiteMapDef),
									Fwd(site_tensor.SiteDirectSumDef),
									Fwd(site_tensor.SiteLabelsDef)),
								Funext())
							arg.FixAs[B]()
							arg.Show(
								"at s both are the zero label, and elsewhere insert(s, S) and S agree",
								By(inactive, set_basic.InInsert))
						}))
					finiteS := arg.Have(
						"S is finite",
						"finite(S)",
						By(onT, site_tensor.OnFinite.At(ring, S, T)))
					finiteEnlarged := arg.Have(
						"so is insert(s, S)",
						"finite(insert(s, S))",
						By(finiteS, finite_set.FiniteInsert.At(s, S)))
					widens := arg.Have(
						"S lies in insert(s, S)",
						"S ⊆ insert(s, S)",
						BySets())
					smallSumOn := arg.Have(
						"the smaller direct sum lies on S",
						"site_tensor_on(R, S, site_direct_sum(R, S, T, U))",
						By(R, onT, onU, site_tensor.DirectSumOn.At(ring, S, T, U)))
					firstOnEnlarged := arg.Have(
						"T lies on insert(s, S)",
						"site_tensor_on(R, insert(s, S), T)",
						By(widens, finiteEnlarged, onT, site_tensor.OnMono.At(ring, S, enlarged, T)))
					secondOnEnlarged := arg.Have(
						"so does U",
						"site_tensor_on(R, insert(s, S), U)",
						By(widens, finiteEnlarged, onU, site_tensor.OnMono.At(ring, S, enlarged, U)))
					largeSumOn := arg.Have(
						"the larger direct sum lies on insert(s, S)",
						"site_tensor_on(R, insert(s, S), site_direct_sum(R, insert(s, S), T, U))",
						By(R, firstOnEnlarged, secondOnEnlarged, site_tensor.DirectSumOn.At(ring, enlarged, T, U)))
					firstDefault := arg.Have(
						"T has only the zero label at s",
						"T.labels(s) = {«zero label»}",
						By(inactive, onT, site_tensor.OnOutside.At(ring, S, T, s)))
					secondDefault := arg.Have(
						"so has U",
						"U.labels(s) = {«zero label»}",
						By(inactive, onU, site_tensor.OnOutside.At(ring, S, U, s)))
					active := arg.Have(
						"s lies in insert(s, S)",
						"s ∈ insert(s, S)",
						BySets())
					twoLabels := arg.Have(
						"at s the larger direct sum has exactly the two tagged zero labels",
						"site_direct_sum(R, insert(s, S), T, U).labels(s) = "+
							"{label_pair(number_label(0), «zero label»), label_pair(number_label(1), «zero label»)}",
						Simp(Fwd(site_tensor.SiteDirectSumDef), Fwd(site_tensor.SiteLabelsDef)),
						BySets(firstDefault, secondDefault))
					smallSumOnEnlarged := arg.Have(
						"the smaller direct sum also lies on insert(s, S)",
						"site_tensor_on(R, insert(s, S), site_direct_sum(R, S, T, U))",
						By(widens, finiteEnlarged, smallSumOn, site_tensor.OnMono.At(ring, S, enlarged, smallSum)))
					unitEntriesIn := arg.Have(
						"every entry of the unit map is the ring's one",
						"∀v u:(num → num). (λv:(num → num). λu:(num → num). R.one)(v, u) ∈ R.carrier",
						By(R, comm_ring.OneIn.At(ring)))
					mappedOn := arg.Have(
						"the unit map is a tensor on insert(s, S)",
						"site_tensor_on(R, insert(s, S), «unit map»(R, s, site_direct_sum(R, insert(s, S), T, U)))",
						By(
							R,
							active,
							largeSumOn,
							finite_set.FiniteSing.At(arg.TermAs[Fun[Nat, Nat]]("«zero label»")),
							unitEntriesIn,
							site_tensor.MapOn.At(ring, enlarged, s, zeroLabels, unitEntries, largeSum)))
					coefficientsAgree := arg.Have(
						"the unit map has the coefficients of the smaller direct sum",
						"∀y:(B → num → num). "+
							"    «unit map»(R, s, site_direct_sum(R, insert(s, S), T, U)).coeff(y) = "+
							"    site_direct_sum(R, S, T, U).coeff(y)",
						Derive(func(arg *Argument) {
							y := arg.FixAs[Fun2[B, Nat, Nat]]()
							arg.Cases(arg.TermAs[Bool](
								"y ∈ indexed_functions(insert(s, S), λt:B. «zero label», site_direct_sum(R, S, T, U).labels)"))
							arg.When(
								"on an admissible word the two tagged coefficients add up to the smaller one",
								func(arg *Argument, admissible Fact) {
									parts := arg.Conjuncts(
										arg.Have(
											"the word takes labels of the smaller sum on insert(s, S) and zero labels off it",
											"(∀t:B. t ∈ insert(s, S) ⇒ y(t) ∈ site_direct_sum(R, S, T, U).labels(t)) ∧ "+
												"(∀t:B. t ∉ insert(s, S) ⇒ y(t) = «zero label»)",
											Derive(func(arg *Argument) {
												arg.Do(admissible.Simp(Fwd(indexed_functions.IndexedFunctionsDef)))
												arg.Show(
													"the definition of an admissible word",
													BySets(admissible))
											})),
										"on insert(s, S) the word takes labels of the smaller sum",
										"off insert(s, S) the word is the zero label")
									labelled, zeroOff := parts[0], parts[1]
									atInactive := arg.Have(
										"at the inactive site s the word is the zero label",
										"y(s) = «zero label»",
										By(
											labelled.At(s),
											active,
											inactive,
											smallSumOn,
											site_tensor.OnOutside.At(ring, S, smallSum, s),
											set_basic.InSing.At(arg.TermAs[Fun[Nat, Nat]]("y(s)"), arg.TermAs[Fun[Nat, Nat]]("«zero label»"))))
									otherSites := arg.Have(
										"at every other site the word is a label of the larger sum",
										"∀t:B. t ≠ s ⇒ y(t) ∈ site_direct_sum(R, insert(s, S), T, U).labels(t)",
										Derive(func(arg *Argument) {
											t := arg.FixAs[B]()
											notInserted := arg.Assume()
											arg.Cases(arg.TermAs[Bool]("t ∈ insert(s, S)"))
											arg.When(
												"a site of S has the same labels in both sums",
												func(arg *Argument, inEnlarged Fact) {
													old := arg.Have(
														"a site of insert(s, S) other than s lies in S",
														"t ∈ S",
														By(notInserted, inEnlarged, set_basic.InInsert.At(S, s, t)))
													arg.Show(
														"at a site of S the larger sum has the labels of the smaller",
														By(old, inEnlarged, labelled.At(t)))
												})
											arg.Otherwise(
												"off insert(s, S) the word is the zero label, a label of the larger sum",
												func(arg *Argument, outside Fact) {
													arg.Show(
														"the larger sum has only the zero label off its support",
														By(
															outside,
															zeroOff.At(t),
															largeSumOn,
															site_tensor.OnOutside.At(ring, enlarged, largeSum, t),
															set_basic.InSing.At(
																arg.TermAs[Fun[Nat, Nat]]("y(t)"),
																arg.TermAs[Fun[Nat, Nat]]("«zero label»"))))
												})
										}))
									mappedCoefficient := arg.Have(
										"the unit map sums the coefficients over the labels at s",
										"«unit map»(R, s, site_direct_sum(R, insert(s, S), T, U)).coeff(y) = "+
											"module_sum(R.add, "+
											"    R.zero, "+
											"    site_direct_sum(R, insert(s, S), T, U).labels(s), "+
											"    λu:(num → num). "+
											"        R.one * site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. COND(t = s, u, y(t))))",
										Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef)),
										By(
											atInactive,
											otherSites,
											set_basic.InSing.At(
												arg.TermAs[Fun[Nat, Nat]]("y(s)"),
												arg.TermAs[Fun[Nat, Nat]]("«zero label»"))))
									summandsIn := arg.Have(
										"every substituted coefficient is a ring element",
										"∀u:(num → num). "+
											"    site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. COND(t = s, u, y(t))) ∈ R.carrier",
										Derive(func(arg *Argument) {
											arg.FixAs[Fun[Nat, Nat]]("label")
											arg.Show(
												"coefficients of a tensor on insert(s, S) lie in R",
												By(
													R,
													largeSumOn,
													site_tensor.OnCoeffIn.At(
														ring,
														enlarged,
														largeSum,
														arg.TermAs[Fun2[B, Nat, Nat]]("λt:B. COND(t = s, label, y(t))"))))
										}))
									firstTag := arg.TermAs[Fun[Nat, Nat]]("label_pair(number_label(0), «zero label»)")
									secondTag := arg.TermAs[Fun[Nat, Nat]]("label_pair(number_label(1), «zero label»)")
									substituted := arg.TermAs[Fun[Fun[Nat, Nat], A]](
										"λu:(num → num). site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. COND(t = s, u, y(t)))")
									pairSum := arg.Have(
										"the sum over the two tagged labels is the sum of the two tagged coefficients",
										"module_sum(R.add, "+
											"    R.zero, "+
											"    {label_pair(number_label(0), «zero label»), label_pair(number_label(1), «zero label»)}, "+
											"    λu:(num → num). site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. COND(t = s, u, y(t)))) = "+
											"site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. «inserted tag»(s, y, 0, t)) + "+
											"site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. «inserted tag»(s, y, 1, t))",
										By(
											R,
											summandsIn.At(firstTag),
											summandsIn.At(secondTag),
											site_tensor.TaggedLabelsApart.At(
												arg.TermAs[Fun[Nat, Nat]]("«zero label»"),
												arg.TermAs[Fun[Nat, Nat]]("«zero label»")),
											comm_ring.PairSum.At(ring, substituted, firstTag, secondTag)))
									carrier := arg.TermAs[Set[A]]("R.carrier")
									multiplication := arg.Have(
										"the multiplicative operations of R form a commutative monoid",
										"comm_monoid_on(R.carrier, R.mul, R.one)",
										By(R, comm_ring.MulMonoidOn.At(ring)))
									unitWeight := arg.Have(
										"the unit weight leaves each coefficient unchanged",
										"∀u:(num → num). "+
											"    R.one * site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. COND(t = s, u, y(t))) = "+
											"    site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. COND(t = s, u, y(t)))",
										Derive(func(arg *Argument) {
											u := arg.FixAs[Fun[Nat, Nat]]()
											arg.Show(
												"one is a left identity on the ring's elements",
												By(
													multiplication,
													summandsIn.At(u),
													comm_monoid.LeftIdentityOn.At(
														carrier,
														arg.TermAs[Op[A]]("R.mul"),
														arg.TermAs[A]("R.one"),
														arg.TermAs[A]("site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. COND(t = s, u, y(t)))"))))
										}))
									unitWeights := arg.Have(
										"the unit weights leave every coefficient unchanged",
										"module_sum(R.add, "+
											"    R.zero, "+
											"    site_direct_sum(R, insert(s, S), T, U).labels(s), "+
											"    λu:(num → num). "+
											"        R.one * site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. COND(t = s, u, y(t)))) = "+
											"module_sum(R.add, "+
											"    R.zero, "+
											"    site_direct_sum(R, insert(s, S), T, U).labels(s), "+
											"    λu:(num → num). site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. COND(t = s, u, y(t))))",
										By(
											unitWeight,
											finite_sum.ModuleSumCongruence.At(
												arg.TermAs[Op[A]]("R.add"),
												arg.TermAs[A]("R.zero"),
												arg.TermAs[Set[Fun[Nat, Nat]]]("site_direct_sum(R, insert(s, S), T, U).labels(s)"),
												arg.TermAs[Fun[Fun[Nat, Nat], A]](
													"λu:(num → num). "+
														"    R.mul(R.one, site_direct_sum(R, insert(s, S), T, U).coeff(λt:B. COND(t = s, u, y(t))))"),
												substituted)))
									arg.Show(
										"the two tagged coefficients add up to the coefficient of the smaller sum",
										By(
											mappedCoefficient,
											pairSum,
											unitWeights,
											twoLabels,
											R,
											nonempty,
											inactive,
											atInactive,
											onT,
											onU,
											At(taggedCoefficientsAdd, ring, S, s, T, U, y)))
								})
							arg.Otherwise(
								"off the admissible words both coefficients vanish",
								func(arg *Argument, inadmissible Fact) {
									arg.Show(
										"both tensors lie on insert(s, S) with the same labels",
										By(
											inadmissible,
											labelsAgree,
											smallSumOnEnlarged,
											mappedOn,
											site_tensor.OnOffChoiceZero.At(ring, enlarged, mapped, y),
											site_tensor.OnOffChoiceZero.At(ring, enlarged, smallSum, y)))
								})
						}))
					arg.Show(
						"tensors with the same labels and coefficients are equal",
						By(coefficientsAgree, labelsAgree, site_tensor.SiteTensorData.Ext))
				})
			return ctx.Theorem(headline, func(
				arg *Argument,
				R comm_ring.CommRingFact[on.R],
				S *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				K *Expr[Set[B]],
				nonempty, onT, onU, finiteK, outsideS Fact,
			) {
				ring := arg.TermAs[RingOps[A]]("R")
				smallSum := arg.TermAs[SiteTensor[A, B]]("site_direct_sum(R, S, T, U)")
				finiteS := arg.Have(
					"S is finite",
					"finite(S)",
					By(onT, site_tensor.OnFinite.At(ring, S, T)))
				smallSumOn := arg.Have(
					"the direct sum over S lies on S",
					"site_tensor_on(R, S, site_direct_sum(R, S, T, U))",
					By(R, onT, onU, site_tensor.DirectSumOn.At(ring, S, T, U)))
				base := arg.Have(
					"with no extra site the restriction is reflexive",
					"site_restriction(R, S ∪ ∅, site_direct_sum(R, S, T, U), site_direct_sum(R, S ∪ ∅, T, U))",
					Simp(Fwd(set_algebra.UnionEmpty)),
					By(smallSumOn, site_tensor.RestrictionRefl.At(ring, S, smallSum)))
				step := arg.Have(
					"adding one more site outside S keeps the restriction",
					Statement{
						Binders: "∀x:B. ∀P:set(B).",
						Hypotheses: []string{
							"site_restriction(R, S ∪ P, site_direct_sum(R, S, T, U), site_direct_sum(R, S ∪ P, T, U))",
							"x ∉ P",
							"finite(P)",
							"x ∉ S",
							"∀y:B. y ∈ P ⇒ y ∉ S",
						},
						Conclusion: "site_restriction(R, " +
							"    S ∪ insert(x, P), " +
							"    site_direct_sum(R, S, T, U), " +
							"    site_direct_sum(R, S ∪ insert(x, P), T, U))",
					},
					Derive(func(arg *Argument) {
						x := arg.FixAs[B]()
						arg.FixAs[Set[B]]()
						parts := arg.Conjuncts(
							arg.Assume(),
							"the sum over S is a restriction of the sum over S ∪ P",
							"x is not yet in P",
							"P is finite",
							"x lies outside S",
							"the sites of P lie outside S")
						prior, fresh, finiteP, inactive := parts[0], parts[1], parts[2], parts[3]
						current := arg.TermAs[Set[B]]("S ∪ P")
						next := arg.TermAs[Set[B]]("insert(x, S ∪ P)")
						currentSum := arg.TermAs[SiteTensor[A, B]]("site_direct_sum(R, S ∪ P, T, U)")
						nextSum := arg.TermAs[SiteTensor[A, B]]("site_direct_sum(R, insert(x, S ∪ P), T, U)")
						nested := arg.Have(
							"S ⊆ S ∪ P ⊆ insert(x, S ∪ P), with x in the last",
							"S ⊆ S ∪ P ∧ S ∪ P ⊆ insert(x, S ∪ P) ∧ x ∈ insert(x, S ∪ P)",
							BySets())
						currentFresh := arg.Have(
							"S ∪ P is nonempty and does not contain x",
							"S ∪ P ≠ ∅ ∧ x ∉ S ∪ P",
							BySets(nonempty, fresh, inactive))
						reorder := arg.Have(
							"x may be added on either side of the union",
							"S ∪ insert(x, P) = insert(x, S ∪ P)",
							BySets())
						currentFinite := arg.Have(
							"S ∪ P is finite",
							"finite(S ∪ P)",
							By(finiteS, finiteP, finite_set.FiniteUnionImp.At(S, arg.TermAs[Set[B]]("P"))))
						nextFinite := arg.Have(
							"so is insert(x, S ∪ P)",
							"finite(insert(x, S ∪ P))",
							By(currentFinite, finite_set.FiniteInsert.At(x, current)))
						firstOnCurrent := arg.Have(
							"T lies on S ∪ P",
							"site_tensor_on(R, S ∪ P, T)",
							By(nested, currentFinite, onT, site_tensor.OnMono.At(ring, S, current, T)))
						secondOnCurrent := arg.Have(
							"so does U",
							"site_tensor_on(R, S ∪ P, U)",
							By(nested, currentFinite, onU, site_tensor.OnMono.At(ring, S, current, U)))
						firstOnNext := arg.Have(
							"T lies on insert(x, S ∪ P)",
							"site_tensor_on(R, insert(x, S ∪ P), T)",
							By(nested, nextFinite, firstOnCurrent, site_tensor.OnMono.At(ring, current, next, T)))
						secondOnNext := arg.Have(
							"so does U",
							"site_tensor_on(R, insert(x, S ∪ P), U)",
							By(nested, nextFinite, secondOnCurrent, site_tensor.OnMono.At(ring, current, next, U)))
						nextSumOn := arg.Have(
							"the sum over insert(x, S ∪ P) lies on that set",
							"site_tensor_on(R, insert(x, S ∪ P), site_direct_sum(R, insert(x, S ∪ P), T, U))",
							By(R, firstOnNext, secondOnNext, site_tensor.DirectSumOn.At(ring, next, T, U)))
						nextReflexive := arg.Have(
							"the sum over insert(x, S ∪ P) is a restriction of itself",
							"site_restriction(R, "+
								"    insert(x, S ∪ P), "+
								"    site_direct_sum(R, insert(x, S ∪ P), T, U), "+
								"    site_direct_sum(R, insert(x, S ∪ P), T, U))",
							By(nextSumOn, site_tensor.RestrictionRefl.At(ring, next, nextSum)))
						unitEntriesIn := arg.Have(
							"every entry of the unit map is the ring's one",
							"∀v u:(num → num). (λv:(num → num). λu:(num → num). R.one)(v, u) ∈ R.carrier",
							By(R, comm_ring.OneIn.At(ring)))
						erased := arg.Have(
							"the unit map at x turns the sum over insert(x, S ∪ P) into the sum over S ∪ P",
							"«unit map»(R, x, site_direct_sum(R, insert(x, S ∪ P), T, U)) = site_direct_sum(R, S ∪ P, T, U)",
							By(R, currentFresh, firstOnCurrent, secondOnCurrent, At(unitMapErasesSite, ring, current, x, T, U)))
						mapRestricts := arg.Have(
							"the unit map at x is a restriction of the sum over insert(x, S ∪ P)",
							"site_restriction(R, "+
								"    insert(x, S ∪ P), "+
								"    «unit map»(R, x, site_direct_sum(R, insert(x, S ∪ P), T, U)), "+
								"    site_direct_sum(R, insert(x, S ∪ P), T, U))",
							By(
								nextReflexive,
								nested,
								finite_set.FiniteSing.At(arg.TermAs[Fun[Nat, Nat]]("«zero label»")),
								unitEntriesIn,
								site_tensor.RestrictionMap.At(
									ring,
									next,
									x,
									arg.TermAs[Set[Fun[Nat, Nat]]]("{«zero label»}"),
									arg.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("λv:(num → num). λu:(num → num). R.one"),
									nextSum,
									nextSum)))
						priorLifted := arg.Have(
							"the earlier restriction holds on insert(x, S ∪ P)",
							"site_restriction(R, "+
								"    insert(x, S ∪ P), "+
								"    site_direct_sum(R, S, T, U), "+
								"    site_direct_sum(R, S ∪ P, T, U))",
							By(
								prior,
								nextFinite,
								nested,
								site_tensor.RestrictionMono.At(ring, current, next, smallSum, currentSum)))
						arg.Show(
							"chain the two restrictions",
							By(
								Normalized,
								reorder,
								erased,
								priorLifted,
								mapRestricts,
								site_tensor.RestrictionTrans.At(ring, next, smallSum, currentSum, nextSum)))
					}))
				arg.Show(
					"add the sites of K one at a time",
					By(
						finiteK,
						outsideS,
						step,
						base,
						finite_set.FiniteInductFreshOn.At(
							arg.TermAs[Set[Set[B]]](
								"λX:set(B). "+
									"    site_restriction(R, S ∪ X, site_direct_sum(R, S, T, U), site_direct_sum(R, S ∪ X, T, U))"),
							arg.TermAs[Set[B]]("λz:B. z ∉ S"),
							K)))
			})
		}),
})}
