// product_level_value.go — at a common level of truncation, the value at a
// radius of the product of two contexts is the sum of their values: its tensor
// with rear taps relabels onto the product of theirs, and its rear reference is
// the sum of theirs.
//
// The labels are read through their encodings. A pair label_pair(u, v) holds u at the even places
// 2k and v at the odd places 2k + 1; a pack label_pack(t) holds the label t(i) of the index i at the
// places num_pair(i, j). A label w of a tensor with rear taps at a site pairs the pack of the labels
// on the legs standing there with the rear word, a pack of letters over the variables: so
// λj. w(2 · num_pair(i, j)) is its label on the leg i, and λj. w(2 · num_pair(i, j) + 1) the letter the
// rear word shows for the variable i.

package cone_product

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeProductRelabeling — at a common level n, the split relabels the product's tensor with rear
// taps onto the product of C's and D's, at every site alike. A label of the product's tensor pairs
// the pack of a choice of labels of the truncated body at an assignment with the assignment's rear
// word; the choice splits at C's legs and the assignment into its two parts, so the split of the
// label pairs a label of C's tensor with one of D's (labelsInto), and every such pair is the split
// of the label of the joined choice and assignment (labelsOnto). The product's truncated body is
// C's beside D's, so at the tap of an assignment and a choice its coefficient is C's times D's,
// which the product of the two tensors reads at the pair of their taps (tapCoefficient); and where
// the product of the two is not zero the labels are the split of such a tap, the split telling the
// labels apart (splitInjective, tapSupport), so the two coefficients agree everywhere.
var ConeProductRelabeling = coneProductRelabelingThm{family.Add(registry.ProofEntry{
	Name: "ConeProductRelabeling",
	Key:  "prop_977916462224c74b",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:cone_context(A). ∀n:num. ∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_context_on(K, ν, cone_product(K, C, D))",
			"cone_level(K, C, n)",
			"cone_level(K, D, n)",
			"cone_level(K, cone_product(K, C, D), n)",
		},
		Conclusion: "site_relabeling(λs:(num → real). «split», «backedP», «paired»)",
		Abbrev: Abbrev{
			{Name: "tap", Text: "λX:cone_context(A). λx:(num → num). λt:(num → num → num). λs:(num → real). " +
				"    label_pair(label_pack(λi:num. COND(X.site(i) = s, t(i), λk:num. 0)), " +
				"        cone_rear_word(X, r, x, s))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The split of the product's label at a site, the pack of a choice t of the legs beside the rear
		// word of an assignment q, is the pair of C's label, t on C's legs beside the rear word of q's
		// first part, and D's label, t from C.legs on beside the rear word of q's second part. The split
		// reads t and the rear word at the packed positions, and on C's variables the product's rear word
		// is C's, from C.arity on D's.
		splitLabel := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀C D:cone_context(A). " +
				"∀r:real. " +
				"∀q:(num → num). " +
				"∀t:(num → num → num). " +
				"∀s:(num → real).",
			Conclusion: "«split»( " +
				"    label_pair(label_pack(t), cone_rear_word(cone_product(K, C, D), r, q, s))) = " +
				"label_pair(label_pair(label_pack(λi:num. COND(i < C.legs, t(i), λk:num. 0)), " +
				"        cone_rear_word(C, r, «left»(q), s)), " +
				"    label_pair(label_pack(λi:num. t(C.legs + i)), cone_rear_word(D, r, «right»(q), s)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C, D *Expr[ConeContext[A]],
			r *Expr[Real],
			q *Arrow[Nat, Nat],
			t *Arrow2[Nat, Nat, Nat],
			s *Expr[Fun[Nat, Real]],
		) {
			d := productClauses(a, At(ConeProductFields, K, C, D))
			firstWord := a.Have(
				"on C's variables the product's rear word reads C's",
				"(λi:num. "+
					"    COND(i < C.arity, "+
					"        COND(i < C.arity + D.arity ∧ "+
					"            s ∈ sector_rear_points(COND(i < C.arity, C.sector(i), D.sector(i - C.arity)), r), "+
					"            number_label(q(i)), "+
					"            λk:num. 0), "+
					"        λk:num. 0)) = "+
					"(λi:num. "+
					"    COND(i < C.arity ∧ s ∈ sector_rear_points(C.sector(i), r), "+
					"        number_label(COND(i < C.arity, q(i), 0)), "+
					"        λk:num. 0))",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("i < C.arity"))
					b.When(
						"on a variable of C",
						func(c *Argument, first Fact) {
							c.Show(
								"both read C's sector and q",
								ByArith(first))
						})
					b.Otherwise(
						"past C's variables",
						func(c *Argument, past Fact) {
							c.Show(
								"both read the empty label",
								By(past))
						})
				}))
			secondWord := a.Have(
				"from C.arity on the product's rear word reads D's",
				"(λi:num. "+
					"    COND(C.arity + i < C.arity + D.arity ∧ "+
					"        s ∈ "+
					"        sector_rear_points(COND(C.arity + i < C.arity, "+
					"                C.sector(C.arity + i), "+
					"                D.sector(C.arity + i - C.arity)), "+
					"            r), "+
					"        number_label(q(C.arity + i)), "+
					"        λk:num. 0)) = "+
					"(λi:num. "+
					"    COND(i < D.arity ∧ s ∈ sector_rear_points(D.sector(i), r), "+
					"        number_label(q(C.arity + i)), "+
					"        λk:num. 0))",
				ByArith())
			a.Show(
				"the pair's halves read off at the packed positions",
				Simp(
					Fwd(cone_value.ConeRearWordDef),
					Fwd(d.arity),
					Fwd(d.sector),
					Fwd(site_tensor.LabelPairEval),
					Fwd(index_placement.LabelPackEval)),
				By(firstWord, secondWord))
		})
		// The split of the product's tap of an assignment x and a choice t, at each site, is the pair of
		// C's tap of x's first part and t on C's legs and D's tap of x's second part and t from C.legs
		// on: on C's legs the product's legs stand at C's sites, from C.legs on at D's.
		splitTap := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀C D:cone_context(A). " +
				"∀r:real. " +
				"∀x:(num → num). " +
				"∀t:(num → num → num). " +
				"∀s:(num → real).",
			Conclusion: "«split»(«tap»(cone_product(K, C, D), x, t, s)) = " +
				"label_pair(«tap»(C, «left»(x), λi:num. COND(i < C.legs, t(i), λk:num. 0), s), " +
				"    «tap»(D, «right»(x), λi:num. t(C.legs + i), s))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C, D *Expr[ConeContext[A]],
			r *Expr[Real],
			x *Arrow[Nat, Nat],
			t *Arrow2[Nat, Nat, Nat],
			s *Expr[Fun[Nat, Real]],
		) {
			d := productClauses(a, At(ConeProductFields, K, C, D))
			firstLegs := a.Have(
				"on C's legs the product's legs at s are C's legs at s",
				"(λi:num. "+
					"    COND(i < C.legs, COND(cone_product(K, C, D).site(i) = s, t(i), λk:num. 0), λk:num. 0)) = "+
					"(λi:num. COND(C.site(i) = s, COND(i < C.legs, t(i), λk:num. 0), λk:num. 0))",
				Funext(),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("i < C.legs"))
					b.When(
						"on a leg of C",
						func(c *Argument, first Fact) {
							c.Show(
								"the product's leg stands at C's site",
								By(first, d.site.At(i)))
						})
					b.Otherwise(
						"past C's legs",
						func(c *Argument, past Fact) {
							c.Show(
								"both read the empty label",
								By(past))
						})
				}))
			secondLegs := a.Have(
				"from C.legs on the product's legs at s are D's legs at s",
				"(λi:num. COND(cone_product(K, C, D).site(C.legs + i) = s, t(C.legs + i), λk:num. 0)) = "+
					"(λi:num. COND(D.site(i) = s, t(C.legs + i), λk:num. 0))",
				Simp(Fwd(d.site), Fwd(nat_monus.JoinedPast)),
				Basic())
			a.Show(
				"the tap of the product splits into the taps of the two parts",
				Simp(Fwd(splitLabel)),
				By(firstLegs, secondLegs))
		})
		// The split tells apart two labels that pair the packs of two choices: it reads each choice below
		// C's legs and from them on, so equal splits read equal choices.
		splitInjective := ctx.Lemma(Statement{
			Binders: "∀C:cone_context(A). ∀t₁ t₂ Y₁ Y₂:(num → num → num).",
			Hypotheses: []string{
				"«split»(label_pair(label_pack(t₁), label_pack(Y₁))) = " +
					"«split»(label_pair(label_pack(t₂), label_pack(Y₂)))",
			},
			Conclusion: "label_pair(label_pack(t₁), label_pack(Y₁)) = " +
				"label_pair(label_pack(t₂), label_pack(Y₂))",
		}, func(
			a *Argument,
			C *Expr[ConeContext[A]],
			t1, t2, Y1, Y2 *Arrow2[Nat, Nat, Nat],
			same Fact,
		) {
			halves := a.Conjuncts(
				a.Simplified(
					same,
					Fwd(site_tensor.LabelPairEval),
					Fwd(index_placement.LabelPackEval),
					Fwd(site_tensor.LabelPairInjective)),
				"the two choices agree below C.legs",
				"the two rear words agree below C.arity",
				"the two choices agree from C.legs on",
				"and the two rear words from C.arity on")
			belowLegs1 := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, t₁(i), λk:num. 0)")
			belowLegs2 := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, t₂(i), λk:num. 0)")
			pastLegs1 := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. t₁(C.legs + i)")
			pastLegs2 := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. t₂(C.legs + i)")
			belowArity1 := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.arity, Y₁(i), λk:num. 0)")
			belowArity2 := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.arity, Y₂(i), λk:num. 0)")
			pastArity1 := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. Y₁(C.arity + i)")
			pastArity2 := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. Y₂(C.arity + i)")
			choices := a.Have(
				"a pack reads its entries at the paired positions, so the two choices agree",
				"t₁ = t₂",
				Funext(),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("i < C.legs"))
					b.When(
						"below C.legs, read in the first parts",
						func(c *Argument, below Fact) {
							c.Show(
								"the packs of the first parts agree at num_pair(i, j)",
								By(
									below,
									halves[0],
									index_placement.LabelPackEval.At(belowLegs1, i, j),
									index_placement.LabelPackEval.At(belowLegs2, i, j)))
						})
					b.Otherwise(
						"from C.legs on, read in the second parts at i - C.legs",
						func(c *Argument, past Fact) {
							shift := c.TermAs[Nat]("i - C.legs")
							back := c.Have(
								"C.legs + (i - C.legs) is i",
								"C.legs + (i - C.legs) = i",
								ByArith(past))
							c.Show(
								"the packs of the second parts agree at num_pair(i - C.legs, j)",
								By(
									back,
									halves[2],
									index_placement.LabelPackEval.At(pastLegs1, shift, j),
									index_placement.LabelPackEval.At(pastLegs2, shift, j)))
						})
				}))
			words := a.Have(
				"and so do the two rear words",
				"Y₁ = Y₂",
				Funext(),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("i < C.arity"))
					b.When(
						"below C.arity, read in the first parts",
						func(c *Argument, below Fact) {
							c.Show(
								"the packs of the first parts agree at num_pair(i, j)",
								By(
									below,
									halves[1],
									index_placement.LabelPackEval.At(belowArity1, i, j),
									index_placement.LabelPackEval.At(belowArity2, i, j)))
						})
					b.Otherwise(
						"from C.arity on, read in the second parts at i - C.arity",
						func(c *Argument, past Fact) {
							shift := c.TermAs[Nat]("i - C.arity")
							back := c.Have(
								"C.arity + (i - C.arity) is i",
								"C.arity + (i - C.arity) = i",
								ByArith(past))
							c.Show(
								"the packs of the second parts agree at num_pair(i - C.arity, j)",
								By(
									back,
									halves[3],
									index_placement.LabelPackEval.At(pastArity1, shift, j),
									index_placement.LabelPackEval.At(pastArity2, shift, j)))
						})
				}))
			a.Show(
				"the two labels are the same",
				By(choices, words))
		})
		// A label of the product's tensor with rear taps pairs the pack of a choice t at an assignment q
		// with q's rear word; t splits at C's legs into a choice for C's truncated body at q's first part
		// and one for D's at its second, so the split of the label pairs a label of each.
		labelsInto := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C D:cone_context(A). " +
				"∀n:num. " +
				"∀r:real. " +
				"∀s:(num → real). " +
				"∀w:(num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
				"cone_context_on(K, ν, cone_product(K, C, D))",
				"cone_level(K, C, n)",
				"cone_level(K, D, n)",
				"cone_level(K, cone_product(K, C, D), n)",
				"w ∈ «backedP».labels(s)",
			},
			Conclusion: "«split»(w) ∈ «paired».labels(s)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D *Expr[ConeContext[A]],
			n *Expr[Nat],
			r *Expr[Real],
			s *Expr[Fun[Nat, Real]],
			w *Expr[Fun[Nat, Nat]],
			isField field.FieldFact[on.K],
			left, right, product cone_context.ConeContextFact[on.K],
			levelC, levelD, levelP, member Fact,
		) {
			d := productClauses(a, At(ConeProductFields, K, C, D))
			chosen := a.Have(
				"w is the pack of a choice of the truncated body's labels on "+
					"the legs at s, at an assignment, paired with its rear word",
				"∃t:(num → num → num). ∃q:(num → num). "+
					"    q ∈ cone_assignments(cone_product(K, C, D)) ∧ "+
					"    t ∈ "+
					"    indexed_functions({i:num | cone_product(K, C, D).site(i) = s}, "+
					"        λi:num. λk:num. 0, "+
					"        site_truncate(field_ring(K), n, cone_product(K, C, D).body(q)).labels) ∧ "+
					"    w = label_pair(label_pack(t), cone_rear_word(cone_product(K, C, D), r, q, s))",
				By(
					product,
					levelP,
					member,
					At(
						cone_value.ConeBackedTruncateLabels,
						K,
						ν,
						a.TermAs[ConeContext[A]]("cone_product(K, C, D)"),
						n,
						r,
						s,
						w)))
			t, q, label := a.Unpack2As[Fun2[Nat, Nat, Nat], Fun[Nat, Nat]](chosen, "t", "q")
			read := a.Conjuncts(
				label,
				"q is an assignment of the product",
				"t is a choice of the truncated body's labels on the legs at s",
				"w pairs the pack of t with q's rear word")
			parts := productAssignmentParts(a, read[0], K, C, D, q)
			firstPart := a.TermAs[Fun[Nat, Nat]]("«left»(q)")
			secondPart := a.TermAs[Fun[Nat, Nat]]("«right»(q)")
			offLegs := a.Have(
				"off its legs C's truncated body at the first part has the empty label alone",
				"∀i:num. ¬(i < C.legs) ⇒ «truncated»(n, «left»(q)).labels(i) = {λk:num. 0}",
				By(
					left,
					parts.left,
					cone_context.ConeTruncateOnLegs.At(K, ν, C, n, firstPart),
					site_tensor.OnOutside))
			body := a.Have(
				"the product's body truncated at q is C's truncated "+
					"body at its first part beside D's at its second",
				"site_truncate(field_ring(K), n, cone_product(K, C, D).body(q)) = "+
					"site_juxtapose(field_ring(K), "+
					"    C.legs, "+
					"    «truncated»(n, «left»(q)), "+
					"    site_truncate(field_ring(K), n, D.body(«right»(q))))",
				By(isField, left, right, read[0], At(ConeProductTruncatedBody, K, ν, C, D, n, q)))
			sideBySide := a.Simplified(read[1], Fwd(body), Fwd(d.site))
			choices := a.Conjuncts(
				GroupPremises(
					sideBySide,
					offLegs,
					At(
						tensor_family.SiteJuxtaposeChoiceSplit,
						a.TermAs[RingOps[A]]("field_ring(K)"),
						a.TermAs[Nat]("C.legs"),
						a.TermAs[SiteTensor[A, Nat]]("«truncated»(n, «left»(q))"),
						a.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), n, D.body(«right»(q)))"),
						a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
						a.TermAs[Fun[Nat, Fun[Nat, Real]]]("D.site"),
						s,
						t)),
				"t below C.legs is a choice of C's truncated labels on its legs at s",
				"t from C.legs on is one of D's")
			labelC := a.TermAs[Fun[Nat, Nat]](
				"label_pair(label_pack(λi:num. COND(i < C.legs, t(i), λk:num. 0)), " +
					"    cone_rear_word(C, r, «left»(q), s))")
			labelD := a.TermAs[Fun[Nat, Nat]](
				"label_pair(label_pack(λi:num. t(C.legs + i)), cone_rear_word(D, r, «right»(q), s))")
			chosenC := a.Have(
				"the first half of the split pairs the pack of t below "+
					"C.legs, a choice at q's first part, with its rear word",
				"∃t':(num → num → num). ∃q':(num → num). "+
					"    q' ∈ cone_assignments(C) ∧ "+
					"    t' ∈ "+
					"    indexed_functions({i:num | C.site(i) = s}, λi:num. λk:num. 0, «truncated»(n, q').labels) ∧ "+
					"    label_pair(label_pack(λi:num. COND(i < C.legs, t(i), λk:num. 0)), "+
					"        cone_rear_word(C, r, «left»(q), s)) = "+
					"    label_pair(label_pack(t'), cone_rear_word(C, r, q', s))",
				Witness(a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, t(i), λk:num. 0)")),
				Witness(firstPart),
				By(parts.left, choices[0]))
			inC := a.Have(
				"so it is a label of C's tensor with rear taps",
				"label_pair(label_pack(λi:num. COND(i < C.legs, t(i), λk:num. 0)), "+
					"    cone_rear_word(C, r, «left»(q), s)) ∈ "+
					"«backedC».labels(s)",
				By(left, levelC, chosenC, At(cone_value.ConeBackedTruncateLabels, K, ν, C, n, r, s, labelC)))
			chosenD := a.Have(
				"the second half pairs the pack of t from C.legs "+
					"on, a choice at q's second part, with its rear word",
				"∃t':(num → num → num). ∃q':(num → num). "+
					"    q' ∈ cone_assignments(D) ∧ "+
					"    t' ∈ "+
					"    indexed_functions({i:num | D.site(i) = s}, "+
					"        λi:num. λk:num. 0, "+
					"        site_truncate(field_ring(K), n, D.body(q')).labels) ∧ "+
					"    label_pair(label_pack(λi:num. t(C.legs + i)), cone_rear_word(D, r, «right»(q), s)) = "+
					"    label_pair(label_pack(t'), cone_rear_word(D, r, q', s))",
				Witness(a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. t(C.legs + i)")),
				Witness(secondPart),
				By(parts.right, choices[1]))
			inD := a.Have(
				"so it is a label of D's",
				"label_pair(label_pack(λi:num. t(C.legs + i)), cone_rear_word(D, r, «right»(q), s)) ∈ "+
					"«backedD».labels(s)",
				By(right, levelD, chosenD, At(cone_value.ConeBackedTruncateLabels, K, ν, D, n, r, s, labelD)))
			splitW := a.Have(
				"the split of w pairs the two halves",
				"«split»(w) = "+
					"label_pair(label_pair(label_pack(λi:num. COND(i < C.legs, t(i), λk:num. 0)), "+
					"        cone_rear_word(C, r, «left»(q), s)), "+
					"    label_pair(label_pack(λi:num. t(C.legs + i)), cone_rear_word(D, r, «right»(q), s)))",
				By(read[2], At(splitLabel, K, C, D, r, q, t, s)))
			halves := a.Have(
				"the even and odd halves of the pair are the two labels",
				"(λk:num. "+
					"    label_pair(label_pair(label_pack(λi:num. COND(i < C.legs, t(i), λk:num. 0)), "+
					"            cone_rear_word(C, r, «left»(q), s)), "+
					"        label_pair(label_pack(λi:num. t(C.legs + i)), cone_rear_word(D, r, «right»(q), s)), "+
					"        2 * k)) = "+
					"label_pair(label_pack(λi:num. COND(i < C.legs, t(i), λk:num. 0)), "+
					"    cone_rear_word(C, r, «left»(q), s)) ∧ "+
					"(λk:num. "+
					"    label_pair(label_pair(label_pack(λi:num. COND(i < C.legs, t(i), λk:num. 0)), "+
					"            cone_rear_word(C, r, «left»(q), s)), "+
					"        label_pair(label_pack(λi:num. t(C.legs + i)), cone_rear_word(D, r, «right»(q), s)), "+
					"        2 * k + 1)) = "+
					"label_pair(label_pack(λi:num. t(C.legs + i)), cone_rear_word(D, r, «right»(q), s))",
				By(site_tensor.LabelPairEval))
			a.Show(
				"a pair of a label of each factor is a label of the product",
				splitW.Rw(),
				By(
					inC,
					inD,
					halves,
					site_tensor.ProductLabelHalves.At(
						a.TermAs[RingOps[A]]("field_ring(K)"),
						a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backedC»"),
						a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backedD»"),
						s,
						a.TermAs[Fun[Nat, Nat]](
							"label_pair(label_pair(label_pack(λi:num. COND(i < C.legs, t(i), λk:num. 0)), "+
								"        cone_rear_word(C, r, «left»(q), s)), "+
								"    label_pair(label_pack(λi:num. t(C.legs + i)), cone_rear_word(D, r, «right»(q), s)))"))))
		})
		// A label of the product of C's and D's tensors pairs a label of each: their choices and their
		// assignments join into a choice and an assignment of the product, whose label splits back into
		// the pair.
		labelsOnto := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C D:cone_context(A). " +
				"∀n:num. " +
				"∀r:real. " +
				"∀s:(num → real). " +
				"∀w:(num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
				"cone_context_on(K, ν, cone_product(K, C, D))",
				"cone_level(K, C, n)",
				"cone_level(K, D, n)",
				"cone_level(K, cone_product(K, C, D), n)",
				"w ∈ «paired».labels(s)",
			},
			Conclusion: "∃u:(num → num). u ∈ «backedP».labels(s) ∧ «split»(u) = w",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D *Expr[ConeContext[A]],
			n *Expr[Nat],
			r *Expr[Real],
			s *Expr[Fun[Nat, Real]],
			w *Expr[Fun[Nat, Nat]],
			isField field.FieldFact[on.K],
			left, right, product cone_context.ConeContextFact[on.K],
			levelC, levelD, levelP, member Fact,
		) {
			d := productClauses(a, At(ConeProductFields, K, C, D))
			evenHalf := a.TermAs[Fun[Nat, Nat]]("λk:num. w(2 * k)")
			oddHalf := a.TermAs[Fun[Nat, Nat]]("λk:num. w(2 * k + 1)")
			halves := a.Conjuncts(
				a.Have(
					"w pairs its even half, a label of C's tensor with rear taps, with its odd half, one of D's",
					"(λk:num. w(2 * k)) ∈ «backedC».labels(s) ∧ "+
						"(λk:num. w(2 * k + 1)) ∈ «backedD».labels(s) ∧ "+
						"label_pair(λk:num. w(2 * k), λk:num. w(2 * k + 1)) = w",
					By(
						member,
						site_tensor.ProductLabelHalves.At(
							a.TermAs[RingOps[A]]("field_ring(K)"),
							a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backedC»"),
							a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backedD»"),
							s,
							w))),
				"the even half of w is a label of C's tensor with rear taps",
				"the odd half one of D's",
				"and w pairs them")
			chosenC := a.Have(
				"the even half is the pack of a choice t₁ at an assignment q₁ of C, paired with q₁'s rear word",
				"∃t₁:(num → num → num). ∃q₁:(num → num). "+
					"    q₁ ∈ cone_assignments(C) ∧ "+
					"    t₁ ∈ "+
					"    indexed_functions({i:num | C.site(i) = s}, λi:num. λk:num. 0, «truncated»(n, q₁).labels) ∧ "+
					"    (λk:num. w(2 * k)) = label_pair(label_pack(t₁), cone_rear_word(C, r, q₁, s))",
				By(left, levelC, halves[0], At(cone_value.ConeBackedTruncateLabels, K, ν, C, n, r, s, evenHalf)))
			tC, qC, labelC := a.Unpack2As[Fun2[Nat, Nat, Nat], Fun[Nat, Nat]](chosenC, "t₁", "q₁")
			readC := a.Conjuncts(
				labelC,
				"q₁ is an assignment of C",
				"t₁ a choice of its truncated body's labels on the legs at s",
				"and the even half pairs the pack of t₁ with q₁'s rear word")
			chosenD := a.Have(
				"the odd half is the pack of a choice t₂ at an assignment q₂ of D, paired with q₂'s rear word",
				"∃t₂:(num → num → num). ∃q₂:(num → num). "+
					"    q₂ ∈ cone_assignments(D) ∧ "+
					"    t₂ ∈ "+
					"    indexed_functions({i:num | D.site(i) = s}, "+
					"        λi:num. λk:num. 0, "+
					"        site_truncate(field_ring(K), n, D.body(q₂)).labels) ∧ "+
					"    (λk:num. w(2 * k + 1)) = label_pair(label_pack(t₂), cone_rear_word(D, r, q₂, s))",
				By(right, levelD, halves[1], At(cone_value.ConeBackedTruncateLabels, K, ν, D, n, r, s, oddHalf)))
			tD, qD, labelD := a.Unpack2As[Fun2[Nat, Nat, Nat], Fun[Nat, Nat]](chosenD, "t₂", "q₂")
			readD := a.Conjuncts(
				labelD,
				"q₂ is an assignment of D",
				"t₂ a choice of its truncated body's labels on the legs at s",
				"and the odd half pairs the pack of t₂ with q₂'s rear word")
			joined := a.Conjuncts(
				GroupPremises(readC[0], readD[0], At(ConeProductAssignmentJoin, K, C, D, qC, qD)),
				"the two assignments join into an assignment of the product",
				"whose first part is q₁",
				"and whose second part is q₂")
			x := a.TermAs[Fun[Nat, Nat]]("«joined»(q₁, q₂)")
			body := a.Have(
				"the product's body truncated at the joined assignment is C's at q₁ beside D's at q₂",
				"site_truncate(field_ring(K), n, cone_product(K, C, D).body(«joined»(q₁, q₂))) = "+
					"site_juxtapose(field_ring(K), "+
					"    C.legs, "+
					"    «truncated»(n, q₁), "+
					"    site_truncate(field_ring(K), n, D.body(q₂)))",
				By(
					joined[1],
					joined[2],
					GroupPremises(
						isField, left, right, joined[0], At(ConeProductTruncatedBody, K, ν, C, D, n, x))))
			offLegs := a.Have(
				"off its legs C's truncated body at q₁ has the empty label alone",
				"∀i:num. ¬(i < C.legs) ⇒ «truncated»(n, q₁).labels(i) = {λk:num. 0}",
				By(left, readC[0], cone_context.ConeTruncateOnLegs.At(K, ν, C, n, qC), site_tensor.OnOutside))
			choice := a.Conjuncts(
				GroupPremises(
					readC[1],
					readD[1],
					offLegs,
					At(
						tensor_family.SiteJuxtaposeChoiceJoin,
						a.TermAs[RingOps[A]]("field_ring(K)"),
						a.TermAs[Nat]("C.legs"),
						a.TermAs[SiteTensor[A, Nat]]("«truncated»(n, q₁)"),
						a.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), n, D.body(q₂))"),
						a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
						a.TermAs[Fun[Nat, Fun[Nat, Real]]]("D.site"),
						s,
						tC,
						tD)),
				"t₁ and t₂ join into a choice for the two truncated bodies side by side",
				"which read below C.legs is t₁",
				"and from C.legs on t₂")
			joinedChoice := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs))")
			onProduct := a.Have(
				"the joined choice is a choice of the product's truncated body at the joined assignment",
				"(λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs))) ∈ "+
					"indexed_functions({i:num | cone_product(K, C, D).site(i) = s}, "+
					"    λi:num. λk:num. 0, "+
					"    site_truncate(field_ring(K), n, cone_product(K, C, D).body(«joined»(q₁, q₂))).labels)",
				body.Rw(),
				Simp(Fwd(d.site)),
				By(choice[0]))
			preimage := a.TermAs[Fun[Nat, Nat]](
				"label_pair(label_pack(λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs))), " +
					"    cone_rear_word(cone_product(K, C, D), r, «joined»(q₁, q₂), s))")
			chosenP := a.Have(
				"their pair is the pack of the joined choice beside the rear word of the joined assignment",
				"∃t:(num → num → num). ∃q:(num → num). "+
					"    q ∈ cone_assignments(cone_product(K, C, D)) ∧ "+
					"    t ∈ "+
					"    indexed_functions({i:num | cone_product(K, C, D).site(i) = s}, "+
					"        λi:num. λk:num. 0, "+
					"        site_truncate(field_ring(K), n, cone_product(K, C, D).body(q)).labels) ∧ "+
					"    label_pair(label_pack(λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs))), "+
					"        cone_rear_word(cone_product(K, C, D), r, «joined»(q₁, q₂), s)) = "+
					"    label_pair(label_pack(t), cone_rear_word(cone_product(K, C, D), r, q, s))",
				Witness(joinedChoice),
				Witness(x),
				By(joined[0], onProduct))
			inP := a.Have(
				"so it is a label of the product's tensor with rear taps",
				"label_pair(label_pack(λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs))), "+
					"    cone_rear_word(cone_product(K, C, D), r, «joined»(q₁, q₂), s)) ∈ "+
					"«backedP».labels(s)",
				By(
					product,
					levelP,
					chosenP,
					At(
						cone_value.ConeBackedTruncateLabels,
						K,
						ν,
						a.TermAs[ConeContext[A]]("cone_product(K, C, D)"),
						n,
						r,
						s,
						preimage)))
			a.Take(preimage)
			a.Show(
				"whose split is the pair of the two halves of w",
				By(
					inP,
					halves[2],
					readC[2],
					readD[2],
					joined[1],
					joined[2],
					choice[1],
					choice[2],
					At(splitLabel, K, C, D, r, x, joinedChoice, s)))
		})
		// The product's truncated body at x is C's beside D's, so its coefficient at t is C's on C's legs
		// times D's past them, two nonzero factors; C's and D's tensors with rear taps read them at their
		// taps, which read their labels at every site, and the product of the two tensors reads their
		// product at the pair of the taps, the split of the product's tap.
		tapCoefficient := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C D:cone_context(A). " +
				"∀n:num. " +
				"∀r:real. " +
				"∀x:(num → num). " +
				"∀t:(num → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
				"cone_context_on(K, ν, cone_product(K, C, D))",
				"cone_level(K, C, n)",
				"cone_level(K, D, n)",
				"x ∈ cone_assignments(cone_product(K, C, D))",
				"site_truncate(field_ring(K), n, cone_product(K, C, D).body(x)).coeff(t) ≠ K.zero",
			},
			Conclusion: "«backedP».coeff(«tap»(cone_product(K, C, D), x, t)) = " +
				"«paired».coeff(λs:(num → real). «split»(«tap»(cone_product(K, C, D), x, t, s)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D *Expr[ConeContext[A]],
			n *Expr[Nat],
			r *Expr[Real],
			x *Arrow[Nat, Nat],
			t *Arrow2[Nat, Nat, Nat],
			isField field.FieldFact[on.K],
			left, right, product cone_context.ConeContextFact[on.K],
			levelC, levelD, assignment, nonzero Fact,
		) {
			ring := field.RingOn.Read(isField)
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			P := a.TermAs[ConeContext[A]]("cone_product(K, C, D)")
			parts := productAssignmentParts(a, assignment, K, C, D, x)
			firstPart := a.TermAs[Fun[Nat, Nat]]("«left»(x)")
			secondPart := a.TermAs[Fun[Nat, Nat]]("«right»(x)")
			firstChoice := a.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, t(j), λk:num. 0)")
			secondChoice := a.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. t(C.legs + j)")
			body := a.Have(
				"the product's body truncated at x is C's truncated "+
					"body at its first part beside D's at its second",
				"site_truncate(field_ring(K), n, cone_product(K, C, D).body(x)) = "+
					"site_juxtapose(field_ring(K), "+
					"    C.legs, "+
					"    «truncated»(n, «left»(x)), "+
					"    site_truncate(field_ring(K), n, D.body(«right»(x))))",
				By(isField, left, right, assignment, At(ConeProductTruncatedBody, K, ν, C, D, n, x)))
			split := a.Have(
				"so its coefficient at t is C's at t below C.legs times D's at t from C.legs on",
				"site_truncate(field_ring(K), n, cone_product(K, C, D).body(x)).coeff(t) = "+
					"«truncated»(n, «left»(x)).coeff(λj:num. COND(j < C.legs, t(j), λk:num. 0)) * "+
					"site_truncate(field_ring(K), n, D.body(«right»(x))).coeff(λj:num. t(C.legs + j))",
				body.Rw(),
				Simp(Fwd(tensor_family.SiteJuxtaposeDef), Fwd(site_tensor.SiteCoeffDef)),
				Basic())
			inField := a.Have(
				"both factors lie in K, the truncated bodies being tensors on the legs",
				"«truncated»(n, «left»(x)).coeff(λj:num. COND(j < C.legs, t(j), λk:num. 0)) ∈ K.carrier ∧ "+
					"site_truncate(field_ring(K), n, D.body(«right»(x))).coeff(λj:num. t(C.legs + j)) ∈ K.carrier",
				By(
					left,
					right,
					parts.left,
					parts.right,
					cone_context.ConeTruncateOnLegs.At(K, ν, C, n, firstPart),
					cone_context.ConeTruncateOnLegs.At(K, ν, D, n, secondPart),
					site_tensor.OnCoeffIn.Read(ring)))
			factors := a.Have(
				"a nonzero product in K has both factors nonzero",
				"«truncated»(n, «left»(x)).coeff(λj:num. COND(j < C.legs, t(j), λk:num. 0)) ≠ K.zero ∧ "+
					"site_truncate(field_ring(K), n, D.body(«right»(x))).coeff(λj:num. t(C.legs + j)) ≠ K.zero",
				By(
					split,
					nonzero,
					inField,
					At(
						field.MulEqZeroOn.Read(isField),
						a.TermAs[A]("«truncated»(n, «left»(x)).coeff(λj:num. COND(j < C.legs, t(j), λk:num. 0))"),
						a.TermAs[A]("site_truncate(field_ring(K), n, D.body(«right»(x))).coeff(λj:num. t(C.legs + j))"))))
			taps := a.Have(
				"C's tensor with rear taps reads the first factor "+
					"at its tap of the first parts, and D's the second",
				"«backedC».coeff(«tap»(C, «left»(x), λj:num. COND(j < C.legs, t(j), λk:num. 0))) = "+
					"«truncated»(n, «left»(x)).coeff(λj:num. COND(j < C.legs, t(j), λk:num. 0)) ∧ "+
					"«backedD».coeff(«tap»(D, «right»(x), λj:num. t(C.legs + j))) = "+
					"site_truncate(field_ring(K), n, D.body(«right»(x))).coeff(λj:num. t(C.legs + j))",
				By(
					isField,
					left,
					right,
					parts.left,
					parts.right,
					factors,
					cone_value.ConeBackedTapCoefficient.At(K, ν, C, r, n, firstPart, firstChoice),
					cone_value.ConeBackedTapCoefficient.At(K, ν, D, r, n, secondPart, secondChoice)))
			sitesC := a.TermAs[Set[Fun[Nat, Real]]]("cone_sites(C, r)")
			sitesD := a.TermAs[Set[Fun[Nat, Real]]]("cone_sites(D, r)")
			backedC := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backedC»")
			backedD := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backedD»")
			tapC := a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]](
				"«tap»(C, «left»(x), λj:num. COND(j < C.legs, t(j), λk:num. 0))")
			tapD := a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("«tap»(D, «right»(x), λj:num. t(C.legs + j))")
			onC := a.Conjuncts(
				GroupPremises(isField, left, levelC, cone_value.ConeBackedOnSites.At(K, ν, C, n, r)),
				"C's tensor with rear taps is a tensor on its sites",
				"and is not zero")[0]
			onD := a.Conjuncts(
				GroupPremises(isField, right, levelD, cone_value.ConeBackedOnSites.At(K, ν, D, n, r)),
				"D's tensor with rear taps is a tensor on its sites",
				"and is not zero")[0]
			wordC := a.Have(
				"C's tap is a choice of its labels, where its coefficient is not zero",
				"«tap»(C, «left»(x), λj:num. COND(j < C.legs, t(j), λk:num. 0)) ∈ "+
					"indexed_functions(cone_sites(C, r), λs:(num → real). λk:num. 0, «backedC».labels)",
				By(onC, taps, factors, site_tensor.OnOffChoiceZero.At(fieldRing, sitesC, backedC, tapC)))
			wordD := a.Have(
				"and so is D's",
				"«tap»(D, «right»(x), λj:num. t(C.legs + j)) ∈ "+
					"indexed_functions(cone_sites(D, r), λs:(num → real). λk:num. 0, «backedD».labels)",
				By(onD, taps, factors, site_tensor.OnOffChoiceZero.At(fieldRing, sitesD, backedD, tapD)))
			labelsC := a.Have(
				"so C's tap reads a label of its tensor at every site",
				"∀s:(num → real). "+
					"    «tap»(C, «left»(x), λj:num. COND(j < C.legs, t(j), λk:num. 0), s) ∈ «backedC».labels(s)",
				By(onC, wordC, site_tensor.WordsOfFormat.At(fieldRing, sitesC, backedC)))
			labelsD := a.Have(
				"and D's tap one of D's",
				"∀s:(num → real). «tap»(D, «right»(x), λj:num. t(C.legs + j), s) ∈ «backedD».labels(s)",
				By(onD, wordD, site_tensor.WordsOfFormat.At(fieldRing, sitesD, backedD)))
			a.Show(
				"the split of the product's tap pairs the two taps, where the "+
					"product of the two tensors reads the product of their coefficients",
				Simp(Fwd(splitTap)),
				By(
					isField,
					product,
					assignment,
					nonzero,
					cone_value.ConeBackedTapCoefficient.At(K, ν, P, r, n, x, t),
					split,
					taps,
					site_tensor.ProductCoeffPairing.At(fieldRing, backedC, backedD, tapC, tapD),
					labelsC,
					labelsD))
		})
		// The halves of the split of y read nonzero coefficients of C's and D's tensors, so they are taps
		// of assignments x₁, x₂ and choices t₁, t₂; joined, these give a tap of the product whose split is
		// the split of y, so it is y, the split telling such labels apart, and there the product's tensor
		// reads the product of two nonzero coefficients.
		tapSupport := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C D:cone_context(A). " +
				"∀n:num. " +
				"∀r:real. " +
				"∀y:((num → real) → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
				"cone_context_on(K, ν, cone_product(K, C, D))",
				"cone_level(K, C, n)",
				"cone_level(K, D, n)",
				"cone_level(K, cone_product(K, C, D), n)",
				"∀s:(num → real). y(s) ∈ «backedP».labels(s)",
				"«paired».coeff(λs:(num → real). «split»(y(s))) ≠ K.zero",
			},
			Conclusion: "«backedP».coeff(y) ≠ K.zero",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D *Expr[ConeContext[A]],
			n *Expr[Nat],
			r *Expr[Real],
			y *Arrow2[Fun[Nat, Real], Nat, Nat],
			isField field.FieldFact[on.K],
			left, right, product cone_context.ConeContextFact[on.K],
			levelC, levelD, levelP, labelled, nonzero Fact,
		) {
			ring := field.RingOn.Read(isField)
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			P := a.TermAs[ConeContext[A]]("cone_product(K, C, D)")
			backedC := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backedC»")
			backedD := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backedD»")
			split := a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:(num → real). «split»(y(s))")
			into := a.Have(
				"the split of y reads a label of the product of C's and D's tensors at every site",
				"∀s:(num → real). «split»(y(s)) ∈ «paired».labels(s)",
				Derive(func(b *Argument) {
					s := b.FixAs[Fun[Nat, Real]]("s")
					b.Show(
						"y reads a label of the product's tensor there",
						By(
							isField,
							left,
							right,
							product,
							levelC,
							levelD,
							levelP,
							labelled.At(s),
							At(labelsInto, K, ν, C, D, n, r, s, b.TermAs[Fun[Nat, Nat]]("y(s)"))))
				}))
			halves := a.Conjuncts(
				GroupPremises(
					into, site_tensor.ProductWordComponents.At(fieldRing, backedC, backedD, split)),
				"the even halves of the split read C's labels",
				"the odd halves read D's",
				"the split pairs its halves",
				"and the product reads C's coefficient at the even halves times D's at the odd")
			evenHalves := a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]](
				"λs:(num → real). λk:num. «split»(y(s), 2 * k)")
			oddHalves := a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]](
				"λs:(num → real). λk:num. «split»(y(s), 2 * k + 1)")
			onC := a.Conjuncts(
				GroupPremises(isField, left, levelC, cone_value.ConeBackedOnSites.At(K, ν, C, n, r)),
				"C's tensor with rear taps is a tensor on its sites",
				"and is not zero")[0]
			onD := a.Conjuncts(
				GroupPremises(isField, right, levelD, cone_value.ConeBackedOnSites.At(K, ν, D, n, r)),
				"D's tensor with rear taps is a tensor on its sites",
				"and is not zero")[0]
			inField := a.Have(
				"C's and D's coefficients lie in K",
				"«backedC».coeff(λs:(num → real). λk:num. «split»(y(s), 2 * k)) ∈ K.carrier ∧ "+
					"«backedD».coeff(λs:(num → real). λk:num. «split»(y(s), 2 * k + 1)) ∈ K.carrier",
				By(onC, onD, site_tensor.OnCoeffIn.Read(ring)))
			factors := a.Conjuncts(
				a.Have(
					"a nonzero product in K has both factors nonzero",
					"«backedC».coeff(λs:(num → real). λk:num. «split»(y(s), 2 * k)) ≠ K.zero ∧ "+
						"«backedD».coeff(λs:(num → real). λk:num. «split»(y(s), 2 * k + 1)) ≠ K.zero",
					By(
						nonzero,
						halves[3],
						inField,
						At(
							field.MulEqZeroOn.Read(isField),
							a.TermAs[A]("«backedC».coeff(λs:(num → real). λk:num. «split»(y(s), 2 * k))"),
							a.TermAs[A]("«backedD».coeff(λs:(num → real). λk:num. «split»(y(s), 2 * k + 1))")))),
				"C's tensor is not zero at the even halves",
				"nor D's at the odd halves")
			xC, _, atC := a.Unpack2As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]](
				GroupPremises(
					isField, left, factors[0], cone_value.ConeBackedCoefficient.At(K, ν, C, r, n, evenHalves)),
				"x₁",
				"t₁")
			readC := a.Conjuncts(
				atC,
				"x₁ is an assignment of C",
				"t₁ a choice of its truncated body's labels on the legs",
				"where the truncated body is not zero",
				"the even halves are C's tap of x₁ and t₁",
				"where C's tensor reads the truncated body's coefficient")
			xD, _, atD := a.Unpack2As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]](
				GroupPremises(
					isField, right, factors[1], cone_value.ConeBackedCoefficient.At(K, ν, D, r, n, oddHalves)),
				"x₂",
				"t₂")
			readD := a.Conjuncts(
				atD,
				"x₂ is an assignment of D",
				"t₂ a choice of its truncated body's labels on the legs",
				"where the truncated body is not zero",
				"the odd halves are D's tap of x₂ and t₂",
				"where D's tensor reads the truncated body's coefficient")
			joined := a.Conjuncts(
				GroupPremises(readC[0], readD[0], At(ConeProductAssignmentJoin, K, C, D, xC, xD)),
				"the two assignments join into an assignment of the product",
				"whose first part is x₁",
				"and whose second part is x₂")
			x := a.TermAs[Fun[Nat, Nat]]("«joined»(x₁, x₂)")
			joinedChoice := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs))")
			pastLegs := a.Have(
				"past C's legs t₁ reads the empty label",
				"∀i:num. ¬(i < C.legs) ⇒ t₁(i) = (λk:num. 0)",
				ByIndex(readC[1]))
			firstOfJoin := a.Have(
				"so the joined choice read below C.legs is t₁",
				"(λi:num. COND(i < C.legs, COND(i < C.legs, t₁(i), t₂(i - C.legs)), λk:num. 0)) = t₁",
				By(pastLegs))
			secondOfJoin := a.Have(
				"and read from C.legs on it is t₂",
				"(λi:num. COND(C.legs + i < C.legs, t₁(C.legs + i), t₂(C.legs + i - C.legs))) = t₂",
				Funext(),
				By(nat_monus.JoinedPast))
			splitOfTap := a.Have(
				"at each site the split of the joined tap pairs C's tap of x₁ "+
					"and t₁ with D's tap of x₂ and t₂, the halves of the split of y",
				"∀s:(num → real). "+
					"    «split»(«tap»(cone_product(K, C, D), "+
					"            «joined»(x₁, x₂), "+
					"            λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs)), "+
					"            s)) = "+
					"    «split»(y(s))",
				Derive(func(b *Argument) {
					s := b.FixAs[Fun[Nat, Real]]("s")
					evenAt := b.Have(
						"the even half of the split of y at s is C's tap of x₁ and t₁ there",
						"(λk:num. «split»(y(s), 2 * k)) = «tap»(C, x₁, t₁, s)",
						By(readC[3]))
					oddAt := b.Have(
						"and the odd half D's tap of x₂ and t₂",
						"(λk:num. «split»(y(s), 2 * k + 1)) = «tap»(D, x₂, t₂, s)",
						By(readD[3]))
					pairBack := b.Have(
						"the split of y at s, a label of the product of the two tensors, pairs its halves",
						"label_pair(λk:num. «split»(y(s), 2 * k), λk:num. «split»(y(s), 2 * k + 1)) = «split»(y(s))",
						By(
							into.At(s),
							site_tensor.ProductLabelHalves.At(
								fieldRing,
								backedC,
								backedD,
								s,
								b.TermAs[Fun[Nat, Nat]]("«split»(y(s))"))))
					b.Show(
						"the split of the joined tap pairs the two taps",
						By(
							At(splitTap, K, C, D, r, x, joinedChoice, s),
							joined[1],
							joined[2],
							firstOfJoin,
							secondOfJoin,
							evenAt,
							oddAt,
							pairBack))
				}))
			pointwise := a.Have(
				"so y reads the joined tap at every site: both pair the "+
					"packs of two choices, and the split tells such pairs apart",
				"∀s:(num → real). "+
					"    y(s) = "+
					"    «tap»(cone_product(K, C, D), "+
					"        «joined»(x₁, x₂), "+
					"        λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs)), "+
					"        s)",
				Derive(func(b *Argument) {
					s := b.FixAs[Fun[Nat, Real]]("s")
					chosen := b.Have(
						"y(s) is the pack of a choice at an assignment of the product, paired with its rear word",
						"∃t:(num → num → num). ∃q:(num → num). "+
							"    q ∈ cone_assignments(cone_product(K, C, D)) ∧ "+
							"    t ∈ "+
							"    indexed_functions({i:num | cone_product(K, C, D).site(i) = s}, "+
							"        λi:num. λk:num. 0, "+
							"        site_truncate(field_ring(K), n, cone_product(K, C, D).body(q)).labels) ∧ "+
							"    y(s) = label_pair(label_pack(t), cone_rear_word(cone_product(K, C, D), r, q, s))",
						By(
							product,
							levelP,
							labelled.At(s),
							At(cone_value.ConeBackedTruncateLabels, K, ν, P, n, r, s, b.TermAs[Fun[Nat, Nat]]("y(s)"))))
					t0, q0, read := b.Unpack2As[Fun2[Nat, Nat, Nat], Fun[Nat, Nat]](chosen, "τ", "ρ")
					form := b.Conjuncts(
						read,
						"ρ is an assignment of the product",
						"τ a choice of its truncated body's labels at s",
						"y(s) pairs the pack of τ with ρ's rear word")
					yPacks := b.Have(
						"a rear word is a pack, so y(s) pairs two packs",
						"y(s) = "+
							"label_pair(label_pack(τ), "+
							"    label_pack(λi:num. "+
							"            COND(i < cone_product(K, C, D).arity ∧ "+
							"                s ∈ sector_rear_points(cone_product(K, C, D).sector(i), r), "+
							"                number_label(ρ(i)), "+
							"                λk:num. 0)))",
						By(form[2], cone_value.ConeRearWordDef.At(P, r, q0, s)))
					tapPacks := b.Have(
						"and so does the joined tap",
						"«tap»(cone_product(K, C, D), "+
							"    «joined»(x₁, x₂), "+
							"    λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs)), "+
							"    s) = "+
							"label_pair(label_pack(λi:num. "+
							"            COND(cone_product(K, C, D).site(i) = s, "+
							"                COND(i < C.legs, t₁(i), t₂(i - C.legs)), "+
							"                λk:num. 0)), "+
							"    label_pack(λi:num. "+
							"            COND(i < cone_product(K, C, D).arity ∧ "+
							"                s ∈ sector_rear_points(cone_product(K, C, D).sector(i), r), "+
							"                number_label(«joined»(x₁, x₂, i)), "+
							"                λk:num. 0)))",
						By(cone_value.ConeRearWordDef.At(P, r, x, s)))
					b.Show(
						"and their splits agree",
						By(
							yPacks,
							tapPacks,
							splitOfTap.At(s),
							At(
								splitInjective,
								C,
								t0,
								b.TermAs[Fun2[Nat, Nat, Nat]](
									"λi:num. "+
										"    COND(cone_product(K, C, D).site(i) = s, COND(i < C.legs, t₁(i), t₂(i - C.legs)), λk:num. 0)"),
								b.TermAs[Fun2[Nat, Nat, Nat]](
									"λi:num. "+
										"    COND(i < cone_product(K, C, D).arity ∧ "+
										"        s ∈ sector_rear_points(cone_product(K, C, D).sector(i), r), "+
										"        number_label(ρ(i)), "+
										"        λk:num. 0)"),
								b.TermAs[Fun2[Nat, Nat, Nat]](
									"λi:num. "+
										"    COND(i < cone_product(K, C, D).arity ∧ "+
										"        s ∈ sector_rear_points(cone_product(K, C, D).sector(i), r), "+
										"        number_label(«joined»(x₁, x₂, i)), "+
										"        λk:num. 0)"))))
				}))
			isTap := a.Have(
				"y is the joined tap",
				"y = "+
					"«tap»(cone_product(K, C, D), «joined»(x₁, x₂), λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs)))",
				Funext(),
				By(pointwise))
			body := a.Have(
				"the product's body truncated at the joined assignment is C's at x₁ beside D's at x₂",
				"site_truncate(field_ring(K), n, cone_product(K, C, D).body(«joined»(x₁, x₂))) = "+
					"site_juxtapose(field_ring(K), "+
					"    C.legs, "+
					"    «truncated»(n, x₁), "+
					"    site_truncate(field_ring(K), n, D.body(x₂)))",
				By(
					joined[1],
					joined[2],
					GroupPremises(
						isField, left, right, joined[0], At(ConeProductTruncatedBody, K, ν, C, D, n, x))))
			coefficient := a.Have(
				"so it reads at the joined choice C's coefficient at t₁ times D's at t₂",
				"site_truncate(field_ring(K), n, cone_product(K, C, D).body(«joined»(x₁, x₂))).coeff( "+
					"    λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs))) = "+
					"«truncated»(n, x₁).coeff(t₁) * site_truncate(field_ring(K), n, D.body(x₂)).coeff(t₂)",
				body.Rw(),
				Simp(Fwd(tensor_family.SiteJuxtaposeDef), Fwd(site_tensor.SiteCoeffDef)),
				By(firstOfJoin, secondOfJoin))
			inFieldJoined := a.Have(
				"both factors lie in K",
				"«truncated»(n, x₁).coeff(t₁) ∈ K.carrier ∧ "+
					"site_truncate(field_ring(K), n, D.body(x₂)).coeff(t₂) ∈ K.carrier",
				By(
					left,
					right,
					readC[0],
					readD[0],
					cone_context.ConeTruncateOnLegs.At(K, ν, C, n, xC),
					cone_context.ConeTruncateOnLegs.At(K, ν, D, n, xD),
					site_tensor.OnCoeffIn.Read(ring)))
			joinedNonzero := a.Have(
				"neither is zero, so neither is their product in K",
				"site_truncate(field_ring(K), n, cone_product(K, C, D).body(«joined»(x₁, x₂))).coeff( "+
					"    λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs))) ≠ "+
					"K.zero",
				By(
					coefficient,
					readC[2],
					readD[2],
					inFieldJoined,
					At(
						field.MulEqZeroOn.Read(isField),
						a.TermAs[A]("«truncated»(n, x₁).coeff(t₁)"),
						a.TermAs[A]("site_truncate(field_ring(K), n, D.body(x₂)).coeff(t₂)"))))
			tapCoefficient := a.Have(
				"the product's tensor reads at the joined tap the "+
					"coefficient of its truncated body at the joined choice",
				"«backedP».coeff(«tap»(cone_product(K, C, D), "+
					"        «joined»(x₁, x₂), "+
					"        λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs)))) = "+
					"site_truncate(field_ring(K), n, cone_product(K, C, D).body(«joined»(x₁, x₂))).coeff( "+
					"    λi:num. COND(i < C.legs, t₁(i), t₂(i - C.legs)))",
				By(
					isField,
					product,
					joined[0],
					joinedNonzero,
					cone_value.ConeBackedTapCoefficient.At(K, ν, P, r, n, x, joinedChoice)))
			a.Show(
				"so the product's tensor reads at y, the joined tap, that nonzero coefficient",
				isTap.Rw(),
				tapCoefficient.Rw(),
				By(joinedNonzero))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D *Expr[ConeContext[A]],
			n *Expr[Nat],
			r *Expr[Real],
			isField field.FieldFact[on.K],
			left, right, product cone_context.ConeContextFact[on.K],
			levelC, levelD, levelP Fact,
		) {
			P := a.TermAs[ConeContext[A]]("cone_product(K, C, D)")
			into := a.Have(
				"the split sends a label of the product's tensor to a label of the product of C's and D's",
				"∀s:(num → real). ∀w:(num → num). w ∈ «backedP».labels(s) ⇒ «split»(w) ∈ «paired».labels(s)",
				By(isField, left, right, product, levelC, levelD, levelP, labelsInto))
			onto := a.Have(
				"and reaches every label of the product of C's and D's",
				Statement{
					Binders:    "∀s:(num → real). ∀w:(num → num).",
					Hypotheses: []string{"w ∈ «paired».labels(s)"},
					Conclusion: "∃u:(num → num). u ∈ «backedP».labels(s) ∧ «split»(u) = w",
				},
				By(isField, left, right, product, levelC, levelD, levelP, labelsOnto))
			coefficients := a.Have(
				"at a choice of the product's labels the two tensors read one coefficient",
				Statement{
					Binders:    "∀y:((num → real) → num → num).",
					Hypotheses: []string{"∀s:(num → real). y(s) ∈ «backedP».labels(s)"},
					Conclusion: "«backedP».coeff(y) = «paired».coeff(λs:(num → real). «split»(y(s)))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					labelled := b.Assume()
					b.Cases(b.TermAs[Bool]("«backedP».coeff(y) = K.zero"))
					b.When(
						"where the product's tensor is zero at y",
						func(c *Argument, zero Fact) {
							c.Show(
								"so is the other, which is not zero only where the product's is not",
								By(
									zero,
									isField,
									left,
									right,
									product,
									levelC,
									levelD,
									levelP,
									labelled,
									At(tapSupport, K, ν, C, D, n, r, y)))
						})
					b.Otherwise(
						"where it is not zero, y is a tap of an assignment and a choice",
						func(c *Argument, nonzero Fact) {
							x, t, tap := c.Unpack2As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]](
								GroupPremises(isField, product, nonzero, cone_value.ConeBackedCoefficient.At(K, ν, P, r, n, y)),
								"x",
								"t")
							read := c.Conjuncts(
								tap,
								"x is an assignment of the product",
								"t a choice of its truncated body's labels on the legs",
								"where the truncated body is not zero",
								"y is the product's tap of x and t",
								"where the product's tensor reads the truncated body's coefficient")
							c.Show(
								"at the tap the two tensors read one coefficient",
								read[3].Rw(),
								By(
									isField,
									left,
									right,
									product,
									levelC,
									levelD,
									read[0],
									read[2],
									At(tapCoefficient, K, ν, C, D, n, r, x, t)))
						})
				}))
			a.Show(
				"so the split is a relabeling",
				Simp(Fwd(site_tensor.SiteRelabelingDef)),
				By(into, onto, coefficients))
		})
	}),
})}

// ConeProductLevelValue — at a level n of C, of D and of their product, the value of the product
// truncated at n is, at every radius, the sum of the values of C and D truncated at n. The rear
// reference of the product sums over C's variables and then D's. The tensors with rear taps of the
// three truncations are nonzero tensors on the sites of the three contexts, finitely many points of
// the plane; the split relabels the product's onto the product of C's and D's
// (ConeProductRelabeling), so the functional reads one value at the two
// (tensor_functional.RelabeledValue), and it adds on the product of C's and D's.
var ConeProductLevelValue = coneProductLevelValueThm{family.Add(registry.ProofEntry{
	Name: "ConeProductLevelValue",
	Key:  "prop_2a38c34e30b084e6",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀n:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_context_on(K, ν, cone_product(K, C, D))",
			"cone_level(K, C, n)",
			"cone_level(K, D, n)",
			"cone_level(K, cone_product(K, C, D), n)",
		},
		Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, cone_product(K, C, D)), r) = " +
			"cone_backed_value(K, p, cone_truncate(K, n, C), r) + " +
			"cone_backed_value(K, p, cone_truncate(K, n, D), r)",
		Abbrev: Abbrev{
			{Name: "sites", Text: "cone_sites(cone_product(K, C, D), r) ∪ cone_sites(C, r) ∪ cone_sites(D, r)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D *Expr[ConeContext[A]],
		n *Expr[Nat],
		r *Expr[Real],
		functional Fact,
		left, right, product cone_context.ConeContextFact[on.K],
		levelC, levelD, levelP Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		d := productClauses(a, At(ConeProductFields, K, C, D))
		P := a.TermAs[ConeContext[A]]("cone_product(K, C, D)")
		summand := a.TermAs[Fun[Nat, Real]](
			"λi:num. " +
				"    log(&card(cone_product(K, C, D).alphabet(i))) * " +
				"    plane_width({λk:num. &0} ∪ sector_rear_points(cone_product(K, C, D).sector(i), r))")
		split := a.Have(
			"the rear reference of the product sums over its "+
				"first C.arity variables and the D.arity after them",
			"cone_rear_reference(cone_product(K, C, D), r) = "+
				"Σ_{i<C.arity} log(&card(cone_product(K, C, D).alphabet(i))) * "+
				"plane_width({λk:num. &0} ∪ sector_rear_points(cone_product(K, C, D).sector(i), r)) + "+
				"Σ_{i<D.arity} log(&card(cone_product(K, C, D).alphabet(C.arity + i))) * "+
				"plane_width({λk:num. &0} ∪ sector_rear_points(cone_product(K, C, D).sector(C.arity + i), r))",
			Simp(Fwd(cone_value.ConeRearReferenceDef), Fwd(d.arity)),
			By(real_sum.BelowSplit.At(a.TermAs[Nat]("C.arity"), a.TermAs[Nat]("D.arity"), summand)))
		first := a.Have(
			"on C's variables the alphabets and sectors are C's",
			"Σ_{i<C.arity} log(&card(cone_product(K, C, D).alphabet(i))) * "+
				"plane_width({λk:num. &0} ∪ sector_rear_points(cone_product(K, C, D).sector(i), r)) = "+
				"cone_rear_reference(C, r)",
			Simp(Fwd(cone_value.ConeRearReferenceDef)),
			By(
				d.alphabet,
				d.sector,
				real_sum.Congruence.At(
					a.TermAs[Set[Nat]]("{i:num | i < C.arity}"),
					summand,
					a.TermAs[Fun[Nat, Real]](
						"λi:num. "+
							"    log(&card(C.alphabet(i))) * plane_width({λk:num. &0} ∪ sector_rear_points(C.sector(i), r))"))))
		second := a.Have(
			"past them they are D's",
			"Σ_{i<D.arity} log(&card(cone_product(K, C, D).alphabet(C.arity + i))) * "+
				"plane_width({λk:num. &0} ∪ sector_rear_points(cone_product(K, C, D).sector(C.arity + i), r)) = "+
				"cone_rear_reference(D, r)",
			Simp(
				Fwd(cone_value.ConeRearReferenceDef),
				Fwd(d.alphabet),
				Fwd(d.sector),
				Fwd(nat_monus.JoinedPast)),
			Basic())
		onP := a.Conjuncts(
			GroupPremises(isField, product, levelP, cone_value.ConeBackedOnSites.At(K, ν, P, n, r)),
			"the product's tensor with rear taps is a tensor on its sites",
			"and is not zero")
		onC := a.Conjuncts(
			GroupPremises(isField, left, levelC, cone_value.ConeBackedOnSites.At(K, ν, C, n, r)),
			"C's tensor with rear taps is a tensor on its sites",
			"and is not zero")
		onD := a.Conjuncts(
			GroupPremises(isField, right, levelD, cone_value.ConeBackedOnSites.At(K, ν, D, n, r)),
			"D's tensor with rear taps is a tensor on its sites",
			"and is not zero")
		sitesP := a.Conjuncts(
			GroupPremises(product, At(cone_value.ConeSitesFinite, K, ν, P, r)),
			"the product's sites are finitely many",
			"points of the plane",
			"and not none")
		sitesC := a.Conjuncts(
			GroupPremises(left, At(cone_value.ConeSitesFinite, K, ν, C, r)),
			"C's sites are finitely many",
			"points of the plane",
			"and not none")
		sitesD := a.Conjuncts(
			GroupPremises(right, At(cone_value.ConeSitesFinite, K, ν, D, r)),
			"D's sites are finitely many",
			"points of the plane",
			"and not none")
		sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
		within := a.Have(
			"the sites of each tensor are among the sites of the three",
			"cone_sites(cone_product(K, C, D), r) ⊆ «sites» ∧ "+
				"cone_sites(C, r) ⊆ «sites» ∧ "+
				"cone_sites(D, r) ⊆ «sites»",
			BySets())
		finiteSites := a.Have(
			"which are finitely many",
			"finite(«sites»)",
			By(sitesP[0], sitesC[0], sitesD[0], finite_set.FiniteUnion))
		inPlane := a.Have(
			"points of the plane",
			"«sites» ⊆ vec_plane",
			By(sitesP[1], sitesC[1], sitesD[1], set_order.UnionSubset))
		nonempty := a.Have(
			"and not none",
			"«sites» ≠ ∅",
			BySets(sitesP[2]))
		onSites := a.Have(
			"so the three tensors, and the product of C's and D's, are tensors on them",
			"site_tensor_on(field_ring(K), «sites», «backedP») ∧ "+
				"site_tensor_on(field_ring(K), «sites», «backedC») ∧ "+
				"site_tensor_on(field_ring(K), «sites», «backedD») ∧ "+
				"site_tensor_on(field_ring(K), «sites», «paired»)",
			By(
				onP[0],
				onC[0],
				onD[0],
				within,
				finiteSites,
				site_tensor.OnMono,
				site_tensor.ProductOn.Read(ring)))
		backedP := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backedP»")
		backedC := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backedC»")
		backedD := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backedD»")
		paired := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«paired»")
		productValue := a.Have(
			"the functional adds on the product of C's and D's tensors",
			"p(«paired») = p(«backedC») + p(«backedD»)",
			By(
				inPlane,
				nonempty,
				onSites,
				onC[1],
				onD[1],
				tensor_functional.TensorFunctionalProduct.Read(functional).At(sites, backedC, backedD)))
		relabeled := a.Have(
			"the split relabels the product's tensor onto the product "+
				"of C's and D's, so the functional reads one value at the two",
			"p(«backedP») = p(«paired»)",
			By(
				functional,
				inPlane,
				nonempty,
				onSites,
				onP[1],
				GroupPremises(
					isField,
					left,
					right,
					product,
					levelC,
					levelD,
					levelP,
					At(ConeProductRelabeling, K, ν, C, D, n, r)),
				At(
					tensor_functional.RelabeledValue,
					K,
					ν,
					p,
					sites,
					backedP,
					paired,
					a.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Nat], Fun[Nat, Nat]]]("λs:(num → real). «split»"))))
		a.Show(
			"the values add: the functional's values add and so do the rear references",
			ByArith(
				split,
				first,
				second,
				productValue,
				relabeled,
				cone_value.ConeBackedValueTruncation.At(K, p, P, n, r),
				cone_value.ConeBackedValueTruncation.At(K, p, C, n, r),
				cone_value.ConeBackedValueTruncation.At(K, p, D, n, r)))
	}),
})}
