// paired_words.go — a sum of tensors, each beside two words, restricts from the sum of the tensors
// behind the one word that pairs the two.

package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionPairedWords — for tensors G(e) with common labels on S and words w₁(e), w₂(e)
// of the formats L₁, L₂, the sum over E of (G(e) ⊗ word w₁(e)) ⊗ word w₂(e) is an integral
// restriction of the sum of the words pairing w₁(e) with w₂(e), each times G(e). The restriction
// rebrackets the labels, one map of labels at each site (SimultaneousRestrictionLabelMap): at the
// labels (g, a) beside b the term of e reads G(e) at g where a = w₁(e) and b = w₂(e), and at
// (a, b) beside g the paired term reads G(e) at g where the pair is that of w₁(e) and w₂(e), the
// same condition.
var SimultaneousRestrictionPairedWords = simultaneousRestrictionPairedWordsThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionPairedWords",
	Key:  "prop_415d9fb338d8c169",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀G:(D → site_tensor(A, B)). " +
			"∀L₁ L₂:(B → set(num → num)). " +
			"∀w₁ w₂:(D → B → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"finite(S)",
			"finite(E)",
			"E ≠ ∅",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, G(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ G(d).labels = G(e).labels",
			"∀s:B. finite(L₁(s)) ∧ finite(L₂(s))",
			"∀s:B. s ∉ S ⇒ L₁(s) = {λk:num. 0} ∧ L₂(s) = {λk:num. 0}",
			"∀e:D. ∀s:B. e ∈ E ⇒ w₁(e, s) ∈ L₁(s) ∧ w₂(e, s) ∈ L₂(s)",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, {0}, λi:num. «turned», λi:num. «fused»)",
		Abbrev: Abbrev{
			// The pairs of a label of L₁ with one of L₂, and the two words of e paired site by site.
			{Name: "pairs", Text: "λs:B. {label_pair(a, b) | a, b | a ∈ L₁(s) ∧ b ∈ L₂(s)}"},
			{Name: "pair", Text: "λe:D. λs:B. label_pair(w₁(e, s), w₂(e, s))"},
			// The basis tensors of the two words of e and of their pairing.
			{Name: "word₁", Text: "λe:D. site_word(field_ring(K), L₁, w₁(e))"},
			{Name: "word₂", Text: "λe:D. site_word(field_ring(K), L₂, w₂(e))"},
			{Name: "both", Text: "λe:D. site_word(field_ring(K), «pairs», «pair»(e))"},
			// The sum of the tensors beside their two words, and of the paired words times the tensors,
			// with their terms at e.
			{Name: "turnedTerm", Text: "λe:D. " +
				"    site_product(field_ring(K), site_product(field_ring(K), G(e), «word₁»(e)), «word₂»(e))"},
			{Name: "fusedTerm", Text: "λe:D. site_product(field_ring(K), «both»(e), G(e))"},
			{Name: "turned", Text: "site_family_sum(field_ring(K), " +
				"    E, " +
				"    λe:D. " +
				"        site_product(field_ring(K), " +
				"            site_product(field_ring(K), G(e), site_word(field_ring(K), L₁, w₁(e))), " +
				"            site_word(field_ring(K), L₂, w₂(e))))"},
			{Name: "fused", Text: "site_family_sum(field_ring(K), " +
				"    E, " +
				"    λe:D. site_product(field_ring(K), site_word(field_ring(K), «pairs», «pair»(e)), G(e)))"},
			// Two words paired site by site.
			{Name: "paired", Text: "λu v:(B → num → num). λs:B. label_pair(u(s), v(s))"},
			// A label pairing (g, a) with b, rebracketed as (a, b) paired with g.
			{Name: "rebracket", Text: "λl:(num → num). " +
				"    label_pair(label_pair(λk:num. l(2 * (2 * k + 1)), λk:num. l(2 * k + 1)), " +
				"        λk:num. l(2 * (2 * k)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// At labels g of the G's beside labels a of L₁ and b of L₂, the first sum reads what the second
		// reads at the rebracketed labels.
		coefficient := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀S:set(B). " +
				"∀E:set(D). " +
				"∀G:(D → site_tensor(A, B)). " +
				"∀L₁ L₂:(B → set(num → num)). " +
				"∀w₁ w₂:(D → B → num → num). " +
				"∀c:D. " +
				"∀g a b:(B → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, G(e))",
				"∀d e:D. d ∈ E ∧ e ∈ E ⇒ G(d).labels = G(e).labels",
				"c ∈ E",
				"(∀s:B. g(s) ∈ G(c).labels(s)) ∧ (∀s:B. a(s) ∈ L₁(s)) ∧ (∀s:B. b(s) ∈ L₂(s))",
			},
			Conclusion: "«turned».coeff(«paired»(«paired»(g, a), b)) = " +
				"«fused».coeff(«paired»(«paired»(a, b), g))",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			S *Expr[Set[B]],
			E *Expr[Set[D]],
			G *Arrow[D, SiteTensor[A, B]],
			L1, L2 *Arrow[B, Set[Fun[Nat, Nat]]],
			w1, w2 *Expr[Fun3[D, B, Nat, Nat]],
			c *Expr[D],
			g, a, b *Expr[Fun2[B, Nat, Nat]],
			isField field.FieldFact[on.K],
			onS, format, member, labels Fact,
		) {
			ring := field.RingOn.Read(isField)
			R := arg.TermAs[module_record.RingOps[A]]("field_ring(K)")
			turnedSum := arg.Have(
				"the coefficient of the first sum is the sum of the coefficients of its terms",
				"«turned».coeff(«paired»(«paired»(g, a), b)) = "+
					"module_sum(field_ring(K).add, "+
					"    field_ring(K).zero, "+
					"    E, "+
					"    λe:D. «turnedTerm»(e).coeff(«paired»(«paired»(g, a), b)))",
				By(tensor_family.SiteFamilySumCoeff))
			fusedSum := arg.Have(
				"and so is that of the second",
				"«fused».coeff(«paired»(«paired»(a, b), g)) = "+
					"module_sum(field_ring(K).add, "+
					"    field_ring(K).zero, "+
					"    E, "+
					"    λe:D. «fusedTerm»(e).coeff(«paired»(«paired»(a, b), g)))",
				By(tensor_family.SiteFamilySumCoeff))
			everyLabels := arg.Have(
				"the labels g are labels of every G(e), all of one format",
				"∀e:D. ∀s:B. e ∈ E ⇒ g(s) ∈ G(e).labels(s)",
				By(labels, format, member))
			words := arg.Have(
				"each word has its format as labels, and is one at its word alone",
				"∀e:D. "+
					"    «word₁»(e).labels = L₁ ∧ "+
					"    «word₂»(e).labels = L₂ ∧ "+
					"    «both»(e).labels = «pairs» ∧ "+
					"    (∀m:(B → num → num). «word₁»(e).coeff(m) = «bit»(m = w₁(e))) ∧ "+
					"    (∀m:(B → num → num). «word₂»(e).coeff(m) = «bit»(m = w₂(e))) ∧ "+
					"    (∀m:(B → num → num). «both»(e).coeff(m) = «bit»(m = «pair»(e)))",
				Simp(Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteLabelsDef), Fwd(site_tensor.SiteCoeffDef)),
				Basic())
			innerLabels := arg.Have(
				"the labels g beside a are labels of G(e) times its first word",
				"∀e:D. ∀s:B. e ∈ E ⇒ «paired»(g, a, s) ∈ site_product(field_ring(K), G(e), «word₁»(e)).labels(s)",
				Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteLabelsDef)),
				BySets(everyLabels, labels))
			pairLabels := arg.Have(
				"the labels a beside b are pairs",
				"∀s:B. «paired»(a, b, s) ∈ «pairs»(s)",
				BySets(labels))
			inner := arg.Have(
				"G(e) times its first word reads G(e) at g where a is the first word",
				Statement{
					Binders: "∀e:D.",
					Hypotheses: []string{
						"e ∈ E",
					},
					Conclusion: "site_product(field_ring(K), G(e), «word₁»(e)).coeff(«paired»(g, a)) = " +
						"G(e).coeff(g) * «bit»(a = w₁(e))",
				},
				Derive(func(d *Argument) {
					e := d.FixAs[D]("e")
					inE := d.Assume()
					d.Show(
						"a product reads the product of its factors' coefficients at paired labels",
						By(
							everyLabels.At(e),
							labels,
							words.At(e),
							inE,
							site_tensor.ProductCoeffPairing.At(
								R,
								d.TermAs[SiteTensor[A, B]]("G(e)"),
								d.TermAs[SiteTensor[A, B]]("«word₁»(e)"),
								g,
								a)))
				}))
			turnedTerm := arg.Have(
				"so the term of e reads G(e) at g where a and b are the two words of e",
				Statement{
					Binders: "∀e:D.",
					Hypotheses: []string{
						"e ∈ E",
					},
					Conclusion: "«turnedTerm»(e).coeff(«paired»(«paired»(g, a), b)) = " +
						"G(e).coeff(g) * «bit»(a = w₁(e)) * «bit»(b = w₂(e))",
				},
				Derive(func(d *Argument) {
					e := d.FixAs[D]("e")
					inE := d.Assume()
					d.Show(
						"the product with the second word, read the same way",
						By(
							innerLabels.At(e),
							labels,
							words.At(e),
							inE,
							inner.At(e),
							site_tensor.ProductCoeffPairing.At(
								R,
								d.TermAs[SiteTensor[A, B]]("site_product(field_ring(K), G(e), «word₁»(e))"),
								d.TermAs[SiteTensor[A, B]]("«word₂»(e)"),
								d.TermAs[Fun2[B, Nat, Nat]]("«paired»(g, a)"),
								b)))
				}))
			fusedTerm := arg.Have(
				"and the paired term of e reads G(e) at g where the pair of a and b is that of the words of e",
				Statement{
					Binders: "∀e:D.",
					Hypotheses: []string{
						"e ∈ E",
					},
					Conclusion: "«fusedTerm»(e).coeff(«paired»(«paired»(a, b), g)) = " +
						"«bit»(«paired»(a, b) = «pair»(e)) * G(e).coeff(g)",
				},
				Derive(func(d *Argument) {
					e := d.FixAs[D]("e")
					inE := d.Assume()
					d.Show(
						"a product reads the product of its factors' coefficients at paired labels",
						By(
							pairLabels,
							everyLabels.At(e),
							words.At(e),
							inE,
							site_tensor.ProductCoeffPairing.At(
								R,
								d.TermAs[SiteTensor[A, B]]("«both»(e)"),
								d.TermAs[SiteTensor[A, B]]("G(e)"),
								d.TermAs[Fun2[B, Nat, Nat]]("«paired»(a, b)"),
								g)))
				}))
			readPair := arg.Have(
				"the pair of a and b is that of the words of e exactly when a and b are the words",
				"∀e:D. «paired»(a, b) = «pair»(e) ⇔ a = w₁(e) ∧ b = w₂(e)",
				By(site_tensor.LabelPairInjective))
			bits := arg.Have(
				"so the two conditions multiply to the one",
				"∀e:D. «bit»(a = w₁(e)) * «bit»(b = w₂(e)) = «bit»(«paired»(a, b) = «pair»(e))",
				By(readPair, comm_ring.IndicatorProduct.Read(ring)))
			inCarrier := arg.Have(
				"the coefficients of the G(e) lie in the ring",
				"∀e:D. e ∈ E ⇒ G(e).coeff(g) ∈ field_ring(K).carrier",
				Derive(func(d *Argument) {
					e := d.FixAs[D]("e")
					inE := d.Assume()
					d.Show(
						"a tensor on S over the ring has its coefficients there",
						By(onS.At(e), inE, site_tensor.OnCoeffIn.Read(ring).At(S, d.TermAs[SiteTensor[A, B]]("G(e)"), g)))
				}))
			bitIn := arg.Have(
				"and so do one and zero",
				"∀p:bool. «bit»(p) ∈ field_ring(K).carrier",
				By(comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring)))
			sameTerm := arg.Have(
				"the two terms of e read the same",
				Statement{
					Binders: "∀e:D.",
					Hypotheses: []string{
						"e ∈ E",
					},
					Conclusion: "«turnedTerm»(e).coeff(«paired»(«paired»(g, a), b)) = " +
						"«fusedTerm»(e).coeff(«paired»(«paired»(a, b), g))",
				},
				Derive(func(d *Argument) {
					e := d.FixAs[D]("e")
					inE := d.Assume()
					d.Show(
						"a product of three ring elements, regrouped",
						ByArith(
							ring,
							turnedTerm.At(e),
							fusedTerm.At(e),
							bits.At(e),
							inCarrier.At(e),
							inE,
							bitIn.At(d.TermAs[Bool]("a = w₁(e)")),
							bitIn.At(d.TermAs[Bool]("b = w₂(e)")),
							bitIn.At(d.TermAs[Bool]("«paired»(a, b) = «pair»(e)"))))
				}))
			sameSum := arg.Have(
				"so the sums of the terms agree",
				"module_sum(field_ring(K).add, "+
					"    field_ring(K).zero, "+
					"    E, "+
					"    λe:D. «turnedTerm»(e).coeff(«paired»(«paired»(g, a), b))) = "+
					"module_sum(field_ring(K).add, "+
					"    field_ring(K).zero, "+
					"    E, "+
					"    λe:D. «fusedTerm»(e).coeff(«paired»(«paired»(a, b), g)))",
				ByModuleSum(sameTerm))
			arg.Show(
				"and with them the two coefficients",
				By(turnedSum, fusedSum, sameSum))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			S *Expr[Set[B]],
			E *Expr[Set[D]],
			G *Arrow[D, SiteTensor[A, B]],
			L1, L2 *Arrow[B, Set[Fun[Nat, Nat]]],
			w1, w2 *Expr[Fun3[D, B, Nat, Nat]],
			isField field.FieldFact[on.K],
			integralOne, finiteS, finiteE, nonempty, onS, format, finiteLabels, offS, choices Fact,
		) {
			ring := field.RingOn.Read(isField)
			R := a.TermAs[module_record.RingOps[A]]("field_ring(K)")

			// The first sum is a tensor on S.
			wordChoices := a.Have(
				"the two words of e are choices of their labels on S",
				Statement{
					Binders: "∀e:D.",
					Hypotheses: []string{
						"e ∈ E",
					},
					Conclusion: "w₁(e) ∈ indexed_functions(S, λs:B. λk:num. 0, L₁) ∧ " +
						"w₂(e) ∈ indexed_functions(S, λs:B. λk:num. 0, L₂)",
				},
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(offS, choices))
			formats := a.Have(
				"the two formats have finitely many labels at each site, the zero label alone off S",
				"(∀s:B. finite(L₁(s))) ∧ "+
					"(∀s:B. finite(L₂(s))) ∧ "+
					"(∀s:B. s ∉ S ⇒ L₁(s) = {λk:num. 0}) ∧ "+
					"(∀s:B. s ∉ S ⇒ L₂(s) = {λk:num. 0})",
				By(offS, finiteLabels))
			wordsOn := a.Have(
				"so the two words of e are tensors on S",
				Statement{
					Binders: "∀e:D.",
					Hypotheses: []string{
						"e ∈ E",
					},
					Conclusion: "site_tensor_on(field_ring(K), S, «word₁»(e)) ∧ " +
						"site_tensor_on(field_ring(K), S, «word₂»(e))",
				},
				By(finiteS, formats, wordChoices, site_tensor.SiteWordOn.Read(ring)))
			productsOn := a.Have(
				"and so are G(e) times the first, the term of e, and the product of the two words",
				Statement{
					Binders: "∀e:D.",
					Hypotheses: []string{
						"e ∈ E",
					},
					Conclusion: "site_tensor_on(field_ring(K), S, site_product(field_ring(K), G(e), «word₁»(e))) ∧ " +
						"site_tensor_on(field_ring(K), S, «turnedTerm»(e)) ∧ " +
						"site_tensor_on(field_ring(K), S, site_product(field_ring(K), «word₁»(e), «word₂»(e)))",
				},
				By(onS, wordsOn, site_tensor.ProductOn.Read(ring)))
			turnedOn := a.Have(
				"the first sum is a tensor on S",
				"site_tensor_on(field_ring(K), S, «turned»)",
				ByStructure(ring, finiteE, nonempty, productsOn))

			// The second sum is a tensor on S.
			productLabels := a.Have(
				"the labels of the product of the two words are the pairs",
				"∀e:D. site_product(field_ring(K), «word₁»(e), «word₂»(e)).labels = «pairs»",
				Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteLabelsDef)),
				Basic())
			c, member := a.ObtainAs[D](
				"a member c of E",
				"∃c:D. c ∈ E",
				BySets(nonempty))
			wordsAtC := a.TermAs[SiteTensor[A, B]](
				"site_product(field_ring(K), «word₁»(c), «word₂»(c))")
			pairsFormat := a.Have(
				"so the pairs are finitely many at each site, the zero label alone off S",
				"(∀s:B. finite(«pairs»(s))) ∧ (∀s:B. s ∉ S ⇒ «pairs»(s) = {λk:num. 0})",
				By(
					productLabels.At(c),
					productsOn.At(c),
					member,
					At(site_tensor.OnLabelsFinite, R, S, wordsAtC),
					At(site_tensor.OnOutside, R, S, wordsAtC)))
			pairOff := a.Have(
				"off S the paired word of e is the zero label",
				"∀e:D. ∀s:B. e ∈ E ∧ s ∉ S ⇒ «pair»(e, s) = λk:num. 0",
				BySets(offS, choices, site_tensor.LabelPairZero))
			pairIn := a.Have(
				"and at every site it is a pair",
				"∀e:D. ∀s:B. e ∈ E ⇒ «pair»(e, s) ∈ «pairs»(s)",
				BySets(choices))
			pairChoice := a.Have(
				"so the paired word of e is a choice of the pairs on S",
				"∀e:D. e ∈ E ⇒ «pair»(e) ∈ indexed_functions(S, λs:B. λk:num. 0, «pairs»)",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(pairOff, pairIn))
			bothOn := a.Have(
				"its basis tensor is a tensor on S",
				"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, «both»(e))",
				By(finiteS, pairsFormat, pairChoice, site_tensor.SiteWordOn.Read(ring)))
			fusedTermsOn := a.Have(
				"and so is the paired term of e",
				"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, «fusedTerm»(e))",
				By(onS, bothOn, site_tensor.ProductOn.Read(ring)))
			fusedOn := a.Have(
				"the second sum is a tensor on S",
				"site_tensor_on(field_ring(K), S, «fused»)",
				ByStructure(ring, finiteE, nonempty, fusedTermsOn))

			// The labels of the two sums, and the map of labels between them.
			turnedLabels := a.Have(
				"a label of the first sum is a label of G(c) beside a label of L₁, beside a label of L₂",
				"∀s:B. ∀l:(num → num). "+
					"    l ∈ «turned».labels(s) ⇔ "+
					"    (∃g a b:(num → num). "+
					"        g ∈ G(c).labels(s) ∧ a ∈ L₁(s) ∧ b ∈ L₂(s) ∧ l = label_pair(label_pair(g, a), b))",
				Simp(
					Fwd(tensor_family.SiteFamilySumDef),
					Fwd(site_tensor.SiteProductDef),
					Fwd(site_tensor.SiteWordDef),
					Fwd(site_tensor.SiteLabelsDef)),
				BySets(format, member))
			fusedLabels := a.Have(
				"a pair of labels of L₁ and L₂ beside a label of G(c) is a label of the second sum",
				Statement{
					Binders: "∀s:B. ∀g a b:(num → num).",
					Hypotheses: []string{
						"g ∈ G(c).labels(s)",
						"a ∈ L₁(s)",
						"b ∈ L₂(s)",
					},
					Conclusion: "label_pair(label_pair(a, b), g) ∈ «fused».labels(s)",
				},
				Simp(
					Fwd(tensor_family.SiteFamilySumDef),
					Fwd(site_tensor.SiteProductDef),
					Fwd(site_tensor.SiteWordDef),
					Fwd(site_tensor.SiteLabelsDef)),
				BySets(member))
			readings := a.Have(
				"a label pairing (u, v) with q reads u, v and q at the places the rebracketing reads",
				"∀u v q:(num → num). "+
					"    (λk:num. label_pair(label_pair(u, v), q, 2 * (2 * k))) = u ∧ "+
					"    (λk:num. label_pair(label_pair(u, v), q, 2 * (2 * k + 1))) = v ∧ "+
					"    (λk:num. label_pair(label_pair(u, v), q, 2 * k + 1)) = q",
				By(site_tensor.LabelPairEval))
			intoFused := a.Have(
				"rebracketing takes a label of the first sum to a label of the second",
				"∀s:B. ∀l:(num → num). l ∈ «turned».labels(s) ⇒ «rebracket»(l) ∈ «fused».labels(s)",
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					l := b.FixAs[Fun[Nat, Nat]]("l")
					isLabel := b.Assume()
					g, p, q, read := b.Obtain3As[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]](
						"the label is a label g of G(c) beside a label p of L₁, beside a label q of L₂",
						"∃g p q:(num → num). "+
							"    g ∈ G(c).labels(s) ∧ p ∈ L₁(s) ∧ q ∈ L₂(s) ∧ l = label_pair(label_pair(g, p), q)",
						By(turnedLabels.At(s, l), isLabel))
					b.Show(
						"rebracketed it is the pair of p and q beside g",
						By(read, readings.At(g, p, q), fusedLabels.At(s, g, p, q)))
				}))
			coefficients := a.Have(
				"at a word of its labels the first sum reads what the second reads at the rebracketed word",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ indexed_functions(S, λs:B. λk:num. 0, «turned».labels)"},
					Conclusion: "«turned».coeff(y) = «fused».coeff(λs:B. COND(s ∈ S, «rebracket»(y(s)), λk:num. 0))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun2[B, Nat, Nat]]("y")
					isWord := b.Assume()
					labelsOfY := b.Have(
						"the word takes a label of the sum at every site, the zero label off S",
						"(∀s:B. y(s) ∈ «turned».labels(s)) ∧ (∀s:B. s ∉ S ⇒ y(s) = λk:num. 0)",
						By(turnedOn, isWord, site_tensor.WordsOfFormat.At(R, S, b.TermAs[SiteTensor[A, B]]("«turned»"))))
					perSite := b.Have(
						"so at each site it is a label of G(c) beside a label of L₁, beside a label of L₂",
						"∀s:B. ∃g p q:(num → num). "+
							"    g ∈ G(c).labels(s) ∧ p ∈ L₁(s) ∧ q ∈ L₂(s) ∧ y(s) = label_pair(label_pair(g, p), q)",
						By(labelsOfY, turnedLabels))
					γ, α, β, parts := b.Obtain3As[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]](
						"choose the three labels γ(s), α(s) and β(s) at each site s",
						"∃γ α β:(B → num → num). ∀s:B. "+
							"    γ(s) ∈ G(c).labels(s) ∧ "+
							"    α(s) ∈ L₁(s) ∧ "+
							"    β(s) ∈ L₂(s) ∧ "+
							"    y(s) = label_pair(label_pair(γ(s), α(s)), β(s))",
						By(perSite))
					projections := b.Have(
						"the rebracketing reads γ(s), α(s) and β(s) off y(s)",
						"∀s:B. "+
							"    (λk:num. y(s, 2 * (2 * k))) = γ(s) ∧ "+
							"    (λk:num. y(s, 2 * (2 * k + 1))) = α(s) ∧ "+
							"    (λk:num. y(s, 2 * k + 1)) = β(s)",
						By(parts, readings))
					outside := b.Have(
						"off S the one label of G(c) is the zero label",
						"∀s:B. s ∉ S ⇒ G(c).labels(s) = {λk:num. 0}",
						By(onS.At(c), member, At(site_tensor.OnOutside, R, S, b.TermAs[SiteTensor[A, B]]("G(c)"))))
					zeroOff := b.Have(
						"so off S the rebracketed label is the zero label",
						"∀s:B. s ∉ S ⇒ label_pair(label_pair(α(s), β(s)), γ(s)) = λk:num. 0",
						BySets(parts, offS, outside, site_tensor.LabelPairZero))
					imageAt := b.Have(
						"the rebracketed word pairs α with β, beside γ, at every site",
						"∀s:B. COND(s ∈ S, «rebracket»(y(s)), λk:num. 0) = label_pair(label_pair(α(s), β(s)), γ(s))",
						By(projections, zeroOff))
					image := b.Have(
						"so it is the pairing of the three words",
						"(λs:B. COND(s ∈ S, «rebracket»(y(s)), λk:num. 0)) = «paired»(«paired»(α, β), γ)",
						By(imageAt))
					split := b.Have(
						"and y is the pairing of γ with α, beside β",
						"y = «paired»(«paired»(γ, α), β)",
						By(parts))
					guards := b.Have(
						"γ takes labels of G(c), α labels of L₁ and β labels of L₂",
						"(∀s:B. γ(s) ∈ G(c).labels(s)) ∧ (∀s:B. α(s) ∈ L₁(s)) ∧ (∀s:B. β(s) ∈ L₂(s))",
						By(parts))
					atParts := b.Have(
						"at such labels the first sum reads what the second reads rebracketed",
						"«turned».coeff(«paired»(«paired»(γ, α), β)) = «fused».coeff(«paired»(«paired»(α, β), γ))",
						By(isField, onS, format, member, guards, At(coefficient, K, S, E, G, L1, L2, w1, w2, c, γ, α, β)))
					b.Show(
						"which are the two coefficients",
						image.Rw(),
						By(split, atParts))
				}))
			a.Show(
				"one map of labels at each site of S carries the second sum to the first",
				By(
					isField,
					integralOne,
					turnedOn,
					fusedOn,
					intoFused,
					coefficients,
					At(
						SimultaneousRestrictionLabelMap,
						K,
						ν,
						S,
						a.TermAs[Set[Nat]]("{0}"),
						a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λi:num. «turned»"),
						a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λi:num. «fused»"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «rebracket»"))))
		})
	}),
})}
