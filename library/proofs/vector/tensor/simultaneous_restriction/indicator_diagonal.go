// indicator_diagonal.go — the indicator of a family of words beside a sum of marked tensors
// restricts to the sum of the tensors of the family, each beside its own letters.

package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionIndicatorDiagonal — let the tensors G(x), x in E, have common labels and
// be marked by words ω(x) that tell the members of E apart, and let the words W(a), a in a
// nonempty P ⊆ E, show at each site a letter that determines the letter of ω(a) there. Then the
// sum over P of the G(a), each beside the word pairing the letters of W(a) and ω(a), is an
// integral restriction of the indicator of the W(a) times the sum over E of the G(x) beside
// their marks. The restriction rebrackets the labels, one map of labels at each site
// (SimultaneousRestrictionLabelMap). A word of the first sum pairs, site by site, the letters of
// some W(a) and ω(a) with a label of the G's; where the first letters are the word of a member a
// of P the second are ω(a), which only the term of a carries in either sum, and where they are
// the word of no member both coefficients vanish.
var SimultaneousRestrictionIndicatorDiagonal = simultaneousRestrictionIndicatorDiagonalThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionIndicatorDiagonal",
	Key:  "prop_4f6ba601f89ee09c",
	Reading: "The format of the paired words holds only the pairs a member of P shows, " +
		"so the sum over P has no label pairing the letter of one member with the mark of " +
		"another; the marks ω need not be determined by W off P, and E may be larger than P.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀P E:set(D). " +
			"∀W ω:(D → B → num → num). " +
			"∀L:(B → set(num → num)). " +
			"∀G:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"finite(S)",
			"finite(E)",
			"P ⊆ E",
			"P ≠ ∅",
			"∀x:D. x ∈ E ⇒ site_tensor_on(field_ring(K), S, G(x))",
			"∀x y:D. x ∈ E ∧ y ∈ E ⇒ G(x).labels = G(y).labels",
			"∀s:B. finite(L(s))",
			"∀s:B. s ∉ S ⇒ L(s) = {λk:num. 0}",
			"∀x:D. ∀s:B. x ∈ E ⇒ ω(x, s) ∈ L(s)",
			"∀x y:D. x ∈ E ∧ y ∈ E ∧ ω(x) = ω(y) ⇒ x = y",
			"∀a:D. ∀s:B. a ∈ P ∧ s ∉ S ⇒ W(a, s) = λk:num. 0",
			"∀a c:D. ∀s:B. a ∈ P ∧ c ∈ P ∧ W(a, s) = W(c, s) ⇒ ω(a, s) = ω(c, s)",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, {0}, λi:num. «diagonal», λi:num. «source»)",
		Abbrev: Abbrev{
			// The letters of W(a) and ω(a) paired at each site, and the pairs the members of P show.
			{Name: "mark", Text: "λa:D. λs:B. label_pair(W(a, s), ω(a, s))"},
			{Name: "marks", Text: "λs:B. {label_pair(W(a, s), ω(a, s)) | a | a ∈ P}"},
			// The sum over P of the tensors beside their paired letters, and its term at a.
			{Name: "diagonal", Text: "site_family_sum(field_ring(K), " +
				"    P, " +
				"    λa:D. site_product(field_ring(K), site_word(field_ring(K), «marks», «mark»(a)), G(a)))"},
			{Name: "term", Text: "λa:D. " +
				"    site_product(field_ring(K), site_word(field_ring(K), «marks», «mark»(a)), G(a))"},
			// The sum over E of the tensors beside their marks, its term at x, and the indicator of the
			// words of P times that sum.
			{Name: "marked", Text: "site_family_sum(field_ring(K), " +
				"    E, " +
				"    λx:D. site_product(field_ring(K), G(x), site_word(field_ring(K), L, ω(x))))"},
			{Name: "markedTerm", Text: "λx:D. " +
				"    site_product(field_ring(K), G(x), site_word(field_ring(K), L, ω(x)))"},
			{Name: "source", Text: "site_product(field_ring(K), " +
				"    site_indicator(field_ring(K), P, W), " +
				"    «marked»)"},
			// Two words paired site by site.
			{Name: "paired", Text: "λu v:(B → num → num). λs:B. label_pair(u(s), v(s))"},
			// A label pairing (u, v) with q, rebracketed as u paired with (q, v).
			{Name: "rebracket", Text: "λl:(num → num). " +
				"    label_pair(λk:num. l(2 * (2 * k)), " +
				"        label_pair(λk:num. l(2 * k + 1), λk:num. l(2 * (2 * k + 1))))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// At letters u and v that some member of P shows at each site, beside labels q of the G's, the
		// sum over P reads what the source reads at the rebracketed labels.
		coefficient := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀S:set(B). " +
				"∀P E:set(D). " +
				"∀W ω:(D → B → num → num). " +
				"∀L:(B → set(num → num)). " +
				"∀G:(D → site_tensor(A, B)). " +
				"∀c:D. " +
				"∀u v q:(B → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"finite(E)",
				"P ⊆ E",
				"∀x:D. x ∈ E ⇒ site_tensor_on(field_ring(K), S, G(x))",
				"∀x y:D. x ∈ E ∧ y ∈ E ⇒ G(x).labels = G(y).labels",
				"∀x:D. ∀s:B. x ∈ E ⇒ ω(x, s) ∈ L(s)",
				"∀x y:D. x ∈ E ∧ y ∈ E ∧ ω(x) = ω(y) ⇒ x = y",
				"∀a d:D. ∀s:B. a ∈ P ∧ d ∈ P ∧ W(a, s) = W(d, s) ⇒ ω(a, s) = ω(d, s)",
				"site_tensor_on(field_ring(K), S, «marked»)",
				"c ∈ P",
				"∀s:B. ∃a:D. a ∈ P ∧ u(s) = W(a, s) ∧ v(s) = ω(a, s)",
				"∀s:B. q(s) ∈ G(c).labels(s)",
			},
			Conclusion: "«diagonal».coeff(«paired»(«paired»(u, v), q)) = " +
				"«source».coeff(«paired»(u, «paired»(q, v)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			S *Expr[Set[B]],
			P, E *Expr[Set[D]],
			W, ω *Expr[Fun3[D, B, Nat, Nat]],
			L *Arrow[B, Set[Fun[Nat, Nat]]],
			G *Arrow[D, SiteTensor[A, B]],
			c *Expr[D],
			u, v, q *Expr[Fun2[B, Nat, Nat]],
			isField field.FieldFact[on.K],
			finiteE, within, onS, format, choices, apart, determined, markedOn, member, letters, labels Fact,
		) {
			ring := field.RingOn.Read(isField)
			R := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
			inE := a.Have(
				"the members of P are members of E",
				"∀a:D. a ∈ P ⇒ a ∈ E",
				BySets(within))
			finiteP := a.Have(
				"so P is finite",
				"finite(P)",
				BySets(finiteE, within, finite_set.FiniteSubset))
			indicatorLabels := a.Have(
				"the letters of the words of P are labels of the indicator",
				"∀s:B. ∀a:D. a ∈ P ⇒ W(a, s) ∈ site_indicator(field_ring(K), P, W).labels(s)",
				Simp(Fwd(site_tensor.SiteIndicatorDef), Fwd(site_tensor.SiteLabelsDef)),
				BySets())
			markedLabels := a.Have(
				"a label of G(c) beside a label of L is a label of the marked sum",
				"∀s:B. ∀p t:(num → num). p ∈ G(c).labels(s) ∧ t ∈ L(s) ⇒ label_pair(p, t) ∈ «marked».labels(s)",
				Simp(
					Fwd(tensor_family.SiteFamilySumDef),
					Fwd(site_tensor.SiteProductDef),
					Fwd(site_tensor.SiteWordDef),
					Fwd(site_tensor.SiteLabelsDef)),
				BySets(member, inE))

			// The sum over P, term by term.
			diagonalSum := a.Have(
				"the coefficient of the sum over P is the sum of the coefficients of its terms",
				"«diagonal».coeff(«paired»(«paired»(u, v), q)) = "+
					"module_sum(field_ring(K).add, "+
					"    field_ring(K).zero, "+
					"    P, "+
					"    λa:D. «term»(a).coeff(«paired»(«paired»(u, v), q)))",
				By(tensor_family.SiteFamilySumCoeff))
			inMarks := a.Have(
				"the paired letters are marks at every site",
				"∀s:B. «paired»(u, v, s) ∈ «marks»(s)",
				BySets(letters))
			legLabels := a.Have(
				"the labels q are labels of every G(a), all of one format",
				"∀a:D. ∀s:B. a ∈ P ⇒ q(s) ∈ G(a).labels(s)",
				By(labels, format, inE, member))
			markWord := a.Have(
				"the word of the marks of a has the marks as labels, and is one at the marks of a alone",
				"∀a:D. "+
					"    site_word(field_ring(K), «marks», «mark»(a)).labels = «marks» ∧ "+
					"    (∀m:(B → num → num). "+
					"        site_word(field_ring(K), «marks», «mark»(a)).coeff(m) = «bit»(m = «mark»(a)))",
				Simp(Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteLabelsDef), Fwd(site_tensor.SiteCoeffDef)),
				Basic())
			termCoeff := a.Have(
				"so the term of a is the coefficient of G(a) where the paired letters are the marks of a",
				Statement{
					Binders:    "∀a:D.",
					Hypotheses: []string{"a ∈ P"},
					Conclusion: "«term»(a).coeff(«paired»(«paired»(u, v), q)) = " +
						"«bit»(«paired»(u, v) = «mark»(a)) * G(a).coeff(q)",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[D]("a")
					inP := b.Assume()
					b.Show(
						"a product reads the product of its factors' coefficients at paired labels",
						By(
							inMarks,
							legLabels.At(e),
							markWord.At(e),
							inP,
							site_tensor.ProductCoeffPairing.At(
								R,
								b.TermAs[SiteTensor[A, B]]("site_word(field_ring(K), «marks», «mark»(a))"),
								b.TermAs[SiteTensor[A, B]]("G(a)"),
								b.TermAs[Fun2[B, Nat, Nat]]("«paired»(u, v)"),
								q)))
				}))
			diagonalTerms := a.Have(
				"and the sum over P is the sum of those",
				"module_sum(field_ring(K).add, "+
					"    field_ring(K).zero, "+
					"    P, "+
					"    λa:D. «term»(a).coeff(«paired»(«paired»(u, v), q))) = "+
					"module_sum(field_ring(K).add, "+
					"    field_ring(K).zero, "+
					"    P, "+
					"    λa:D. «bit»(«paired»(u, v) = «mark»(a)) * G(a).coeff(q))",
				ByModuleSum(termCoeff))

			// The marked sum over E, term by term, and the source.
			markedSum := a.Have(
				"the coefficient of the marked sum is the sum of the coefficients of its terms",
				"«marked».coeff(«paired»(q, v)) = "+
					"module_sum(field_ring(K).add, field_ring(K).zero, E, λx:D. «markedTerm»(x).coeff(«paired»(q, v)))",
				By(tensor_family.SiteFamilySumCoeff))
			legLabelsE := a.Have(
				"the labels q are labels of every G(x)",
				"∀x:D. ∀s:B. x ∈ E ⇒ q(s) ∈ G(x).labels(s)",
				By(labels, format, inE, member))
			secondLetters := a.Have(
				"the second letters are labels of L",
				"∀s:B. v(s) ∈ L(s)",
				By(letters, choices, inE))
			word := a.Have(
				"the word of ω(x) has the labels L, and is one at ω(x) alone",
				"∀x:D. "+
					"    site_word(field_ring(K), L, ω(x)).labels = L ∧ "+
					"    (∀m:(B → num → num). site_word(field_ring(K), L, ω(x)).coeff(m) = «bit»(m = ω(x)))",
				Simp(Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteLabelsDef), Fwd(site_tensor.SiteCoeffDef)),
				Basic())
			markedTermCoeff := a.Have(
				"so the marked term of x is the coefficient of G(x) where the second letters are ω(x)",
				"∀x:D. x ∈ E ⇒ «markedTerm»(x).coeff(«paired»(q, v)) = G(x).coeff(q) * «bit»(v = ω(x))",
				Derive(func(b *Argument) {
					x := b.FixAs[D]("x")
					inEx := b.Assume()
					b.Show(
						"a product reads the product of its factors' coefficients at paired labels",
						By(
							legLabelsE.At(x),
							secondLetters,
							word.At(x),
							inEx,
							site_tensor.ProductCoeffPairing.At(
								R,
								b.TermAs[SiteTensor[A, B]]("G(x)"),
								b.TermAs[SiteTensor[A, B]]("site_word(field_ring(K), L, ω(x))"),
								q,
								v)))
				}))
			markedTerms := a.Have(
				"and the marked sum is the sum of those",
				"module_sum(field_ring(K).add, "+
					"    field_ring(K).zero, "+
					"    E, "+
					"    λx:D. «markedTerm»(x).coeff(«paired»(q, v))) = "+
					"module_sum(field_ring(K).add, field_ring(K).zero, E, λx:D. G(x).coeff(q) * «bit»(v = ω(x)))",
				ByModuleSum(markedTermCoeff))
			firstLetters := a.Have(
				"the first letters are labels of the indicator",
				"∀s:B. u(s) ∈ site_indicator(field_ring(K), P, W).labels(s)",
				By(letters, indicatorLabels))
			pairLabels := a.Have(
				"and the labels q beside the second letters are labels of the marked sum",
				"∀s:B. «paired»(q, v, s) ∈ «marked».labels(s)",
				By(markedLabels, labels, secondLetters))
			sourceCoeff := a.Have(
				"so the source reads the indicator at the first letters times the marked sum",
				"«source».coeff(«paired»(u, «paired»(q, v))) = "+
					"site_indicator(field_ring(K), P, W).coeff(u) * «marked».coeff(«paired»(q, v))",
				By(
					firstLetters,
					pairLabels,
					site_tensor.ProductCoeffPairing.At(
						R,
						a.TermAs[SiteTensor[A, B]]("site_indicator(field_ring(K), P, W)"),
						a.TermAs[SiteTensor[A, B]]("«marked»"),
						u,
						a.TermAs[Fun2[B, Nat, Nat]]("«paired»(q, v)"))))
			indicatorCoeff := a.Have(
				"the indicator is one at the words of the members of P and zero elsewhere",
				"site_indicator(field_ring(K), P, W).coeff(u) = «bit»(∃x:D. x ∈ P ∧ u = W(x))",
				Simp(Fwd(site_tensor.SiteIndicatorDef), Fwd(site_tensor.SiteCoeffDef)),
				Basic())

			// The coefficients lie in the ring.
			inCarrier := a.Have(
				"the coefficients of the G(x) lie in the ring",
				"∀x:D. x ∈ E ⇒ G(x).coeff(q) ∈ field_ring(K).carrier",
				Derive(func(b *Argument) {
					x := b.FixAs[D]("x")
					inEx := b.Assume()
					b.Show(
						"a tensor on S over the ring has its coefficients there",
						By(onS.At(x), inEx, site_tensor.OnCoeffIn.Read(ring).At(S, b.TermAs[SiteTensor[A, B]]("G(x)"), q)))
				}))
			markedIn := a.Have(
				"and so do the terms of the marked sum",
				"∀x:D. x ∈ E ⇒ G(x).coeff(q) * «bit»(v = ω(x)) ∈ field_ring(K).carrier",
				By(inCarrier, comm_ring.MulIn.Read(ring), comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring)))
			diagonalIn := a.Have(
				"and the terms of the sum over P",
				"∀a:D. a ∈ P ⇒ «bit»(«paired»(u, v) = «mark»(a)) * G(a).coeff(q) ∈ field_ring(K).carrier",
				By(
					inCarrier,
					inE,
					comm_ring.MulIn.Read(ring),
					comm_ring.OneIn.Read(ring),
					comm_ring.ZeroIn.Read(ring)))
			readMarks := a.Have(
				"paired letters that are the marks of a are the letters of W(a) and of ω(a)",
				"∀a:D. «paired»(u, v) = «mark»(a) ⇒ u = W(a) ∧ v = ω(a)",
				By(site_tensor.LabelPairInjective))

			a.Cases(a.TermAs[Bool]("∃x:D. x ∈ P ∧ u = W(x)"))
			a.When(
				"the first letters are the word of a member x of P: each sum is its term at x",
				func(b *Argument, some Fact) {
					x, isWord := b.UnpackAs[D](some, "x")
					pointwise := b.Have(
						"the second letters are those of ω(x), which the letters of W(x) determine",
						"∀s:B. v(s) = ω(x, s)",
						By(letters, isWord, determined))
					same := b.Have(
						"so the paired letters are the marks of x, a member of E",
						"v = ω(x) ∧ «paired»(u, v) = «mark»(x) ∧ x ∈ E",
						By(Normalized, pointwise, isWord, inE))
					othersDiagonal := b.Have(
						"the term of any other member of P vanishes, its marks being other marks",
						"∀a:D. a ∈ P ∧ a ≠ x ⇒ «bit»(«paired»(u, v) = «mark»(a)) * G(a).coeff(q) = field_ring(K).zero",
						By(readMarks, same, apart, inE, inCarrier, comm_ring.MulLeftZeroOn.Read(ring)))
					othersMarked := b.Have(
						"and so does the marked term of any other member of E, which ω tells from x",
						"∀y:D. y ∈ E ∧ y ≠ x ⇒ G(y).coeff(q) * «bit»(v = ω(y)) = field_ring(K).zero",
						By(same, apart, inCarrier, comm_ring.MulRightZeroOn.Read(ring)))
					diagonalOne := b.Have(
						"so the sum over P is its term at x",
						"module_sum(field_ring(K).add, "+
							"    field_ring(K).zero, "+
							"    P, "+
							"    λa:D. «bit»(«paired»(u, v) = «mark»(a)) * G(a).coeff(q)) = "+
							"«bit»(«paired»(u, v) = «mark»(x)) * G(x).coeff(q)",
						ByModuleSum(ring, finiteP, isWord, diagonalIn, othersDiagonal))
					markedOne := b.Have(
						"and the marked sum is its term at x",
						"module_sum(field_ring(K).add, field_ring(K).zero, E, λy:D. G(y).coeff(q) * «bit»(v = ω(y))) = "+
							"G(x).coeff(q) * «bit»(v = ω(x))",
						ByModuleSum(ring, finiteE, same, markedIn, othersMarked))
					left := b.Have(
						"the sum over P reads the coefficient of G(x)",
						"«diagonal».coeff(«paired»(«paired»(u, v), q)) = G(x).coeff(q)",
						diagonalSum.Rw(),
						diagonalTerms.Rw(),
						diagonalOne.Rw(),
						ByArith(ring, same, inCarrier.At(x)))
					isOne := b.Have(
						"the indicator is one at the word of x",
						"«bit»(∃y:D. y ∈ P ∧ u = W(y)) = field_ring(K).one",
						By(isWord))
					sameOne := b.Have(
						"and the word of ω(x) is one at the second letters",
						"«bit»(v = ω(x)) = field_ring(K).one",
						By(Normalized, same))
					right := b.Have(
						"so the source reads the coefficient of G(x) too",
						"«source».coeff(«paired»(u, «paired»(q, v))) = G(x).coeff(q)",
						sourceCoeff.Rw(),
						indicatorCoeff.Rw(),
						markedSum.Rw(),
						markedTerms.Rw(),
						markedOne.Rw(),
						isOne.Rw(),
						sameOne.Rw(),
						ByArith(ring, inCarrier.At(x), same))
					b.Show(
						"the two coefficients agree",
						By(left, right))
				})
			a.Otherwise(
				"the first letters are the word of no member of P: both coefficients vanish",
				func(b *Argument, none Fact) {
					vanish := b.Have(
						"no term of the sum over P is at these letters",
						"∀a:D. a ∈ P ⇒ «bit»(«paired»(u, v) = «mark»(a)) * G(a).coeff(q) = field_ring(K).zero",
						By(readMarks, none, inCarrier, inE, comm_ring.MulLeftZeroOn.Read(ring)))
					zeroSum := b.Have(
						"so the sum over P vanishes",
						"module_sum(field_ring(K).add, "+
							"    field_ring(K).zero, "+
							"    P, "+
							"    λa:D. «bit»(«paired»(u, v) = «mark»(a)) * G(a).coeff(q)) = "+
							"field_ring(K).zero",
						ByModuleSum(ring, finiteP, vanish))
					markedCoeffIn := b.Have(
						"the coefficient of the marked sum lies in the ring",
						"«marked».coeff(«paired»(q, v)) ∈ field_ring(K).carrier",
						By(
							markedOn,
							site_tensor.OnCoeffIn.Read(ring).At(
								S,
								b.TermAs[SiteTensor[A, B]]("«marked»"),
								b.TermAs[Fun2[B, Nat, Nat]]("«paired»(q, v)"))))
					left := b.Have(
						"the sum over P reads zero",
						"«diagonal».coeff(«paired»(«paired»(u, v), q)) = field_ring(K).zero",
						By(diagonalSum, diagonalTerms, zeroSum))
					right := b.Have(
						"and the source reads zero times the marked sum",
						"«source».coeff(«paired»(u, «paired»(q, v))) = field_ring(K).zero",
						sourceCoeff.Rw(),
						indicatorCoeff.Rw(),
						By(
							none,
							markedCoeffIn,
							comm_ring.MulLeftZeroOn.Read(ring).AsFact().At(
								b.TermAs[A]("«marked».coeff(«paired»(q, v))"))))
					b.Show(
						"the two coefficients agree",
						By(left, right))
				})
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			S *Expr[Set[B]],
			P, E *Expr[Set[D]],
			W, ω *Expr[Fun3[D, B, Nat, Nat]],
			L *Arrow[B, Set[Fun[Nat, Nat]]],
			G *Arrow[D, SiteTensor[A, B]],
			isField field.FieldFact[on.K],
			integralOne, finiteS, finiteE, within, nonempty, onS, format, finiteL, offS, choices, apart, offW, determined Fact,
		) {
			ring := field.RingOn.Read(isField)
			R := a.TermAs[module_record.RingOps[A]]("field_ring(K)")

			// The source is a tensor on S.
			sizes := a.Have(
				"P is finite and E is not empty",
				"finite(P) ∧ E ≠ ∅",
				BySets(finiteE, nonempty, within, finite_set.FiniteSubset))
			wordChoice := a.Have(
				"each mark ω(x) is a choice of the labels L on S",
				"∀x:D. x ∈ E ⇒ ω(x) ∈ indexed_functions(S, λs:B. λk:num. 0, L)",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(offS, choices))
			wordsOn := a.Have(
				"so its word is a tensor on S",
				"∀x:D. x ∈ E ⇒ site_tensor_on(field_ring(K), S, site_word(field_ring(K), L, ω(x)))",
				By(finiteS, finiteL, offS, wordChoice, site_tensor.SiteWordOn.Read(ring)))
			markedTermsOn := a.Have(
				"and so is each marked term",
				"∀x:D. x ∈ E ⇒ site_tensor_on(field_ring(K), S, «markedTerm»(x))",
				By(onS, wordsOn, site_tensor.ProductOn.Read(ring)))
			sourceOn := a.Have(
				"the marked sum and the source are tensors on S",
				"site_tensor_on(field_ring(K), S, «marked») ∧ site_tensor_on(field_ring(K), S, «source»)",
				ByStructure(ring, finiteS, sizes, nonempty, finiteE, offW, markedTermsOn))

			// The sum over P is a tensor on S.
			marksImage := a.Have(
				"the marks at a site are the image of P",
				"∀s:B. «marks»(s) = image(λa:D. «mark»(a, s), P)",
				BySets())
			marksFinite := a.Have(
				"so they are finitely many",
				"∀s:B. finite(«marks»(s))",
				By(marksImage, sizes, finite_set.FiniteImage))
			inE := a.Have(
				"the members of P are members of E",
				"∀a:D. a ∈ P ⇒ a ∈ E",
				BySets(within))
			markOff := a.Have(
				"off S the marks of a member of P are the zero label",
				"∀a:D. ∀s:B. a ∈ P ∧ s ∉ S ⇒ «mark»(a, s) = λk:num. 0",
				BySets(offW, offS, choices, within, site_tensor.LabelPairZero))
			marksOff := a.Have(
				"so the zero label is the one mark there",
				"∀s:B. s ∉ S ⇒ «marks»(s) = {λk:num. 0}",
				BySets(markOff, nonempty))
			markChoice := a.Have(
				"the marks of a member of P are a choice of the marks on S",
				"∀a:D. a ∈ P ⇒ «mark»(a) ∈ indexed_functions(S, λs:B. λk:num. 0, «marks»)",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(markOff))
			markWordsOn := a.Have(
				"so their word is a tensor on S",
				"∀a:D. a ∈ P ⇒ site_tensor_on(field_ring(K), S, site_word(field_ring(K), «marks», «mark»(a)))",
				By(finiteS, marksFinite, marksOff, markChoice, site_tensor.SiteWordOn.Read(ring)))
			termsOn := a.Have(
				"and so is each term of the sum over P",
				"∀a:D. a ∈ P ⇒ site_tensor_on(field_ring(K), S, «term»(a))",
				By(onS, markWordsOn, inE, site_tensor.ProductOn.Read(ring)))
			diagonalOn := a.Have(
				"the sum over P is a tensor on S",
				"site_tensor_on(field_ring(K), S, «diagonal»)",
				ByStructure(ring, sizes, nonempty, termsOn))

			// The labels of the two tensors, and the map of labels between them.
			c, member := a.ObtainAs[D](
				"a member c of P",
				"∃c:D. c ∈ P",
				BySets(nonempty))
			diagonalLabels := a.Have(
				"a label of the sum over P is the marks of a member of P beside a label of G(c)",
				"∀s:B. ∀l:(num → num). "+
					"    l ∈ «diagonal».labels(s) ⇔ "+
					"    (∃a:D. ∃p:(num → num). "+
					"        a ∈ P ∧ p ∈ G(c).labels(s) ∧ l = label_pair(label_pair(W(a, s), ω(a, s)), p))",
				Simp(
					Fwd(tensor_family.SiteFamilySumDef),
					Fwd(site_tensor.SiteProductDef),
					Fwd(site_tensor.SiteWordDef),
					Fwd(site_tensor.SiteLabelsDef)),
				BySets(format, member, inE))
			sourceLabels := a.Have(
				"a letter of a word of P beside a label of G(c) and a label of L is a label of the source",
				Statement{
					Binders: "∀s:B. ∀a:D. ∀p t:(num → num).",
					Hypotheses: []string{
						"a ∈ P",
						"p ∈ G(c).labels(s)",
						"t ∈ L(s)",
					},
					Conclusion: "label_pair(W(a, s), label_pair(p, t)) ∈ «source».labels(s)",
				},
				Simp(
					Fwd(tensor_family.SiteFamilySumDef),
					Fwd(site_tensor.SiteProductDef),
					Fwd(site_tensor.SiteIndicatorDef),
					Fwd(site_tensor.SiteWordDef),
					Fwd(site_tensor.SiteLabelsDef)),
				BySets(member, inE))
			readings := a.Have(
				"a label pairing (u, v) with q reads u, v and q at the places the rebracketing reads",
				"∀u v q:(num → num). "+
					"    (λk:num. label_pair(label_pair(u, v), q, 2 * (2 * k))) = u ∧ "+
					"    (λk:num. label_pair(label_pair(u, v), q, 2 * (2 * k + 1))) = v ∧ "+
					"    (λk:num. label_pair(label_pair(u, v), q, 2 * k + 1)) = q",
				By(site_tensor.LabelPairEval))
			intoSource := a.Have(
				"rebracketing takes a label of the sum over P to a label of the source",
				"∀s:B. ∀l:(num → num). l ∈ «diagonal».labels(s) ⇒ «rebracket»(l) ∈ «source».labels(s)",
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					l := b.FixAs[Fun[Nat, Nat]]("l")
					isLabel := b.Assume()
					e, p, read := b.Obtain2As[D, Fun[Nat, Nat]](
						"the label is the marks of a member a of P beside a label p of G(c)",
						"∃a:D. ∃p:(num → num). "+
							"    a ∈ P ∧ p ∈ G(c).labels(s) ∧ l = label_pair(label_pair(W(a, s), ω(a, s)), p)",
						By(diagonalLabels.At(s, l), isLabel))
					b.Show(
						"rebracketed it is the letter of W(a) beside p and the letter of ω(a), a label of L",
						By(
							read,
							readings.At(
								b.TermAs[Fun[Nat, Nat]]("W(a, s)"),
								b.TermAs[Fun[Nat, Nat]]("ω(a, s)"),
								p),
							sourceLabels.At(s, e, p, b.TermAs[Fun[Nat, Nat]]("ω(a, s)")),
							choices.At(e, s),
							inE.At(e)))
				}))
			coefficients := a.Have(
				"at a word of its labels the sum over P reads what the source reads at the rebracketed word",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ indexed_functions(S, λs:B. λk:num. 0, «diagonal».labels)"},
					Conclusion: "«diagonal».coeff(y) = «source».coeff(λs:B. COND(s ∈ S, «rebracket»(y(s)), λk:num. 0))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun2[B, Nat, Nat]]("y")
					isWord := b.Assume()
					labelsOfY := b.Have(
						"the word takes a label of the sum at every site, the zero label off S",
						"(∀s:B. y(s) ∈ «diagonal».labels(s)) ∧ (∀s:B. s ∉ S ⇒ y(s) = λk:num. 0)",
						By(
							diagonalOn,
							isWord,
							site_tensor.WordsOfFormat.At(R, S, b.TermAs[SiteTensor[A, B]]("«diagonal»"))))
					perSite := b.Have(
						"so at each site it is the marks of a member of P beside a label of G(c)",
						"∀s:B. ∃a:D. ∃p:(num → num). "+
							"    a ∈ P ∧ p ∈ G(c).labels(s) ∧ y(s) = label_pair(label_pair(W(a, s), ω(a, s)), p)",
						By(labelsOfY, diagonalLabels))
					_, q, parts := b.Obtain2As[Fun[B, D], Fun2[B, Nat, Nat]](
						"choose the member α(s) and the label q(s) at each site s",
						"∃α:(B → D). ∃q:(B → num → num). ∀s:B. "+
							"    α(s) ∈ P ∧ "+
							"    q(s) ∈ G(c).labels(s) ∧ "+
							"    y(s) = label_pair(label_pair(W(α(s), s), ω(α(s), s)), q(s))",
						By(perSite))
					projections := b.Have(
						"the rebracketing reads the letters of W(α(s)) and ω(α(s)) and the label q(s) off y(s)",
						"∀s:B. "+
							"    (λk:num. y(s, 2 * (2 * k))) = W(α(s), s) ∧ "+
							"    (λk:num. y(s, 2 * (2 * k + 1))) = ω(α(s), s) ∧ "+
							"    (λk:num. y(s, 2 * k + 1)) = q(s)",
						By(parts, readings))
					outside := b.Have(
						"off S the one label of G(c) is the zero label",
						"∀s:B. s ∉ S ⇒ G(c).labels(s) = {λk:num. 0}",
						By(
							onS.At(c),
							inE.At(c),
							member,
							At(site_tensor.OnOutside, R, S, b.TermAs[SiteTensor[A, B]]("G(c)"))))
					zeroOff := b.Have(
						"so off S the rebracketed label is the zero label",
						"∀s:B. s ∉ S ⇒ label_pair(W(α(s), s), label_pair(q(s), ω(α(s), s))) = λk:num. 0",
						BySets(parts, offW, choices, offS, inE, outside, site_tensor.LabelPairZero))
					imageAt := b.Have(
						"the rebracketed word pairs, at every site, the letter of W with the label q and the letter of ω",
						"∀s:B. "+
							"    COND(s ∈ S, «rebracket»(y(s)), λk:num. 0) = "+
							"    label_pair(W(α(s), s), label_pair(q(s), ω(α(s), s)))",
						By(projections, zeroOff))
					image := b.Have(
						"so it is the pairing of the three words",
						"(λs:B. COND(s ∈ S, «rebracket»(y(s)), λk:num. 0)) = "+
							"(λs:B. label_pair(W(α(s), s), label_pair(q(s), ω(α(s), s))))",
						By(imageAt))
					split := b.Have(
						"and y is the pairing of the letters of W and ω with q",
						"y = (λs:B. label_pair(label_pair(W(α(s), s), ω(α(s), s)), q(s)))",
						By(parts))
					guards := b.Have(
						"the letters are those of a member of P at each site, and q takes labels of G(c)",
						"(∀s:B. ∃a:D. a ∈ P ∧ W(α(s), s) = W(a, s) ∧ ω(α(s), s) = ω(a, s)) ∧ (∀s:B. q(s) ∈ G(c).labels(s))",
						By(parts))
					atParts := b.Have(
						"at such letters and labels the sum over P reads what the source reads rebracketed",
						"«diagonal».coeff(λs:B. label_pair(label_pair(W(α(s), s), ω(α(s), s)), q(s))) = "+
							"«source».coeff(λs:B. label_pair(W(α(s), s), label_pair(q(s), ω(α(s), s))))",
						By(
							isField,
							finiteE,
							within,
							onS,
							format,
							choices,
							apart,
							determined,
							sourceOn,
							member,
							guards,
							At(
								coefficient,
								K,
								S,
								P,
								E,
								W,
								ω,
								L,
								G,
								c,
								b.TermAs[Fun2[B, Nat, Nat]]("λs:B. W(α(s), s)"),
								b.TermAs[Fun2[B, Nat, Nat]]("λs:B. ω(α(s), s)"),
								q)))
					b.Show(
						"which are the two coefficients",
						image.Rw(),
						By(split, atParts))
				}))
			a.Show(
				"one map of labels at each site of S carries the source to the sum over P",
				By(
					isField,
					integralOne,
					diagonalOn,
					sourceOn,
					intoSource,
					coefficients,
					At(
						SimultaneousRestrictionLabelMap,
						K,
						ν,
						S,
						a.TermAs[Set[Nat]]("{0}"),
						a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λi:num. «diagonal»"),
						a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λi:num. «source»"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «rebracket»"))))
		})
	}),
})}
