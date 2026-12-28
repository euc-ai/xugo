package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupJuxtaposeProduct — two families of tensors on numbered legs, each with common labels, the first on
// its m legs placed by v and the second on its n legs placed by w, all at sites of S: the juxtaposed
// tensors grouped at their sites and the products of the two groupings restrict simultaneously to
// each other. At a site the packed label of the juxtaposition holds the labels of both blocks'
// legs there; splitting it into the pack of the first block's and the pack of the second's, shifted
// back by m, is a label of the product, and merging the two halves of a label of the product back is
// one of the grouping. A choice of labels of either side is the packing of a choice of labels of the
// legs, where its coefficient is that of the juxtaposition, the product of the two blocks'; split or
// merged it is the packing of the same choice of the legs on the other side.
var GroupJuxtaposeProduct = groupJuxtaposeProductThm{family.Add(registry.ProofEntry{
	Name: "GroupJuxtaposeProduct",
	Key:  "prop_492b56b5d768dad7",
	Reading: "Grouping a juxtaposition at its sites is, up to a renaming of labels at " +
		"each site the same for every member, the product of the two blocks grouped at theirs.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀T U:(D → site_tensor(A, num)). " +
			"∀v w:(num → B). " +
			"∀m n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"finite(S)",
			"image(v, {j:num | j < m}) ⊆ S",
			"image(w, {j:num | j < n}) ⊆ S",
			"∀e:D. " +
				"    e ∈ E ⇒ " +
				"    site_tensor_on(field_ring(K), {j:num | j < m}, T(e)) ∧ " +
				"    site_tensor_on(field_ring(K), {j:num | j < n}, U(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ T(d).labels = T(e).labels ∧ U(d).labels = U(e).labels",
		},
		Conclusion: "mutual_simultaneous_restriction(K, ν, S, E, «grouped», «paired»)",
		Abbrev: Abbrev{
			// The juxtaposed members grouped at the sites of the juxtaposition, and the products of the
			// two blocks grouped at theirs.
			{Name: "grouped", Text: "λe:D. " +
				"    site_group(field_ring(K), site_juxtapose(field_ring(K), m, T(e), U(e)), «sites»)"},
			{Name: "paired", Text: "λe:D. " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), T(e), v), " +
				"        site_group(field_ring(K), U(e), w))"},
			// The labels the legs placed at s carry under a choice t, and their pack.
			{Name: "legsAt", Text: "λx:(num → B). λt:(num → num → num). λs:B. λi:num. " +
				"    COND(x(i) = s, t(i), λk:num. 0)"},
			{Name: "packed", Text: "λx:(num → B). λt:(num → num → num). λs:B. label_pack(«legsAt»(x, t, s))"},
			// A packed label of the juxtaposition split into the pack of the first block's legs and the
			// pack of the second's, shifted back by m; and a label of the product merged back.
			{Name: "splitBlocks", Text: "λs:B. λp:(num → num). " +
				"    label_pair(label_pack(λi:num. COND(i < m, «unpack»(p, i), λk:num. 0)), " +
				"        label_pack(λi:num. «unpack»(p, m + i)))"},
			{Name: "merge", Text: "λs:B. λq:(num → num). " +
				"    label_pack(λi:num. " +
				"            COND(i < m, «unpack»(λk:num. q(2 * k), i), «unpack»(λk:num. q(2 * k + 1), i - m)))"},
			// A choice of labels of the juxtaposition's legs cut into the first block's and the
			// second's, and two choices of the blocks' legs laid side by side.
			{Name: "firstBlock", Text: "λt:(num → num → num). λi:num. COND(i < m, t(i), λk:num. 0)"},
			{Name: "secondBlock", Text: "λt:(num → num → num). λi:num. t(m + i)"},
			{Name: "beside", Text: "λt u:(num → num → num). λi:num. COND(i < m, t(i), u(i - m))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		splitLabels := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀S:set(B). " +
				"∀E:set(D). " +
				"∀T U:(D → site_tensor(A, num)). " +
				"∀v w:(num → B). " +
				"∀m n:num. " +
				"∀e:D. " +
				"∀s:B. " +
				"∀p:(num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"finite(S)",
				"image(v, {j:num | j < m}) ⊆ S",
				"image(w, {j:num | j < n}) ⊆ S",
				"∀e:D. " +
					"    e ∈ E ⇒ " +
					"    site_tensor_on(field_ring(K), {j:num | j < m}, T(e)) ∧ " +
					"    site_tensor_on(field_ring(K), {j:num | j < n}, U(e))",
				"∀d e:D. d ∈ E ∧ e ∈ E ⇒ T(d).labels = T(e).labels ∧ U(d).labels = U(e).labels",
				"e ∈ E",
				"p ∈ «grouped»(e).labels(s)",
			},
			Conclusion: "«splitBlocks»(s, p) ∈ «paired»(e).labels(s)",
		}, func(
			b *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			oneIntegral Fact,
			S *Expr[Set[B]],
			finiteS Fact,
			E *Expr[Set[D]],
			T, U *Arrow[D, SiteTensor[A, Nat]],
			v, w *Arrow[Nat, B],
			m, n *Expr[Nat],
			firstSites, secondSites, onBlocks, sameLabels Fact,
		) {
			readings := juxtapositionReadings(
				b, isField, finiteS, v, w, firstSites, secondSites, onBlocks, sameLabels)
			legArithmetic, outside, juxtLabels, sitesOf, splitPack, pairIn :=
				readings.legArithmetic,
				readings.outside,
				readings.juxtLabels,
				readings.sitesOf,
				readings.splitPack,
				readings.pairIn
			ops := b.TermAs[module_record.RingOps[A]]("field_ring(K)")
			e := b.FixAs[D]()
			s := b.FixAs[B]()
			p := b.FixAs[Fun[Nat, Nat]]()
			given := b.Conjuncts(
				b.Assume(),
				"e is an index",
				"p is a packed label of the juxtaposition at s")
			inE, labelOfP := given[0], given[1]
			_, packs := b.ObtainAs[Fun2[Nat, Nat, Nat]](
				"p packs the labels of the juxtaposition's legs at s",
				"∃y:(num → num → num). "+
					"    y ∈ "+
					"    indexed_functions({i:num | «sites»(i) = s}, "+
					"        λi:num. λk:num. 0, "+
					"        site_juxtapose(field_ring(K), m, T(e), U(e)).labels) ∧ "+
					"    p = label_pack(y)",
				By(
					labelOfP,
					index_placement.SiteGroupLabel.At(ops, b.TermAs[SiteTensor[A, Nat]](
						"site_juxtapose(field_ring(K), m, T(e), U(e))"), b.TermAs[Fun[Nat, B]]("«sites»"), s, p)),
				Named("y"))
			chosen := b.Conjuncts(
				packs,
				"y is a choice of labels at the legs placed at s",
				"p is its pack")
			choiceY, packOfY := chosen[0], chosen[1]
			y := b.TermAs[Fun2[Nat, Nat, Nat]]("y")
			reads := b.Have(
				"y reads a label of the juxtaposition at each leg placed at s, and λk. 0 at the others",
				"∀i:num. "+
					"    («sites»(i) = s ⇒ y(i) ∈ site_juxtapose(field_ring(K), m, T(e), U(e)).labels(i)) ∧ "+
					"    («sites»(i) ≠ s ⇒ y(i) = λk:num. 0)",
				Derive(func(c *Argument) {
					c.FixAs[Nat]()
					c.Show(
						"the coordinates of a choice at the legs placed at s",
						SplitConj(
							Case(
								"at a leg placed at s, a label of the juxtaposition",
								Derive(func(d *Argument) {
									placed := d.Assume()
									d.Show(
										"y's coordinate there",
										ByIndex(choiceY, placed))
								})),
							Case(
								"at a leg placed elsewhere, λk. 0",
								Derive(func(d *Argument) {
									elsewhere := d.Assume()
									d.Show(
										"y's coordinate there",
										ByIndex(choiceY, elsewhere))
								}))))
				}))
			firstReads := b.Have(
				"cut to the first block, y reads a label of T(e) at "+
					"each of its legs placed at s, and λk. 0 elsewhere",
				"∀i:num. "+
					"    (v(i) = s ⇒ «firstBlock»(y, i) ∈ T(e).labels(i)) ∧ "+
					"    (v(i) ≠ s ⇒ «firstBlock»(y, i) = λk:num. 0)",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]()
					c.Cases(c.TermAs[Bool]("i < m"))
					c.When(
						"a leg of the first block is the juxtaposition's leg i, placed by v",
						func(d *Argument, isFirst Fact) {
							d.Show(
								"where y reads T(e)'s labels",
								By(isFirst, reads.At(i), juxtLabels.At(e, i), sitesOf.At(i)))
						})
					c.Otherwise(
						"past the first block the cut reads λk. 0, T(e)'s one label there",
						func(d *Argument, past Fact) {
							d.Show(
								"T(e) has the one label λk. 0 off its legs",
								BySets(past, inE, outside.At(e, i)))
						})
				}))
			secondReads := b.Have(
				"shifted to the second block, y reads a label of U(e) "+
					"at each of its legs placed at s, and λk. 0 elsewhere",
				"∀i:num. "+
					"    (w(i) = s ⇒ «secondBlock»(y, i) ∈ U(e).labels(i)) ∧ "+
					"    (w(i) ≠ s ⇒ «secondBlock»(y, i) = λk:num. 0)",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]()
					c.Show(
						"the juxtaposition's leg m + i is the second block's leg i, placed by w",
						By(
							reads.At(c.TermAs[Nat]("m + i")),
							juxtLabels.At(e, c.TermAs[Nat]("m + i")),
							sitesOf.At(i),
							legArithmetic.At(i)))
				}))
			blocks := b.Have(
				"so the cut and the shift are choices at the legs of each block placed at s",
				"«firstBlock»(y) ∈ indexed_functions({i:num | v(i) = s}, λi:num. λk:num. 0, T(e).labels) ∧ "+
					"«secondBlock»(y) ∈ indexed_functions({i:num | w(i) = s}, λi:num. λk:num. 0, U(e).labels)",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(firstReads, secondReads))
			b.Show(
				"so the two packs are labels of the two groupings, and their pair one of the product",
				packOfY.Rw(),
				splitPack.At(s, y).Rw(),
				By(
					pairIn.At(
						e,
						s,
						b.TermAs[Fun[Nat, Nat]]("label_pack(«firstBlock»(y))"),
						b.TermAs[Fun[Nat, Nat]]("label_pack(«secondBlock»(y))")),
					blocks,
					index_placement.SiteGroupLabelPack.At(
						ops,
						b.TermAs[SiteTensor[A, Nat]]("T(e)"),
						v,
						s,
						b.TermAs[Fun2[Nat, Nat, Nat]]("«firstBlock»(y)")),
					index_placement.SiteGroupLabelPack.At(
						ops,
						b.TermAs[SiteTensor[A, Nat]]("U(e)"),
						w,
						s,
						b.TermAs[Fun2[Nat, Nat, Nat]]("«secondBlock»(y)"))))
		})
		mergeLabels := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀S:set(B). " +
				"∀E:set(D). " +
				"∀T U:(D → site_tensor(A, num)). " +
				"∀v w:(num → B). " +
				"∀m n:num. " +
				"∀e:D. " +
				"∀s:B. " +
				"∀q:(num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"finite(S)",
				"image(v, {j:num | j < m}) ⊆ S",
				"image(w, {j:num | j < n}) ⊆ S",
				"∀e:D. " +
					"    e ∈ E ⇒ " +
					"    site_tensor_on(field_ring(K), {j:num | j < m}, T(e)) ∧ " +
					"    site_tensor_on(field_ring(K), {j:num | j < n}, U(e))",
				"∀d e:D. d ∈ E ∧ e ∈ E ⇒ T(d).labels = T(e).labels ∧ U(d).labels = U(e).labels",
				"e ∈ E",
				"q ∈ «paired»(e).labels(s)",
			},
			Conclusion: "«merge»(s, q) ∈ «grouped»(e).labels(s)",
		}, func(
			b *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			oneIntegral Fact,
			S *Expr[Set[B]],
			finiteS Fact,
			E *Expr[Set[D]],
			T, U *Arrow[D, SiteTensor[A, Nat]],
			v, w *Arrow[Nat, B],
			m, n *Expr[Nat],
			firstSites, secondSites, onBlocks, sameLabels Fact,
		) {
			readings := juxtapositionReadings(
				b, isField, finiteS, v, w, firstSites, secondSites, onBlocks, sameLabels)
			juxtLabels, sitesOf := readings.juxtLabels, readings.sitesOf
			ops := b.TermAs[module_record.RingOps[A]]("field_ring(K)")
			e := b.FixAs[D]()
			s := b.FixAs[B]()
			q := b.FixAs[Fun[Nat, Nat]]()
			given := b.Conjuncts(
				b.Assume(),
				"e is an index",
				"q is a label of the product at s")
			labelOfQ := given[1]
			GT := b.TermAs[SiteTensor[A, B]]("site_group(field_ring(K), T(e), v)")
			GU := b.TermAs[SiteTensor[A, B]]("site_group(field_ring(K), U(e), w)")
			halvesIn := b.Have(
				"the halves of q are labels of the two groupings",
				"(λk:num. q(2 * k)) ∈ site_group(field_ring(K), T(e), v).labels(s) ∧ "+
					"(λk:num. q(2 * k + 1)) ∈ site_group(field_ring(K), U(e), w).labels(s)",
				By(labelOfQ, site_tensor.ProductLabelHalves.At(ops, GT, GU, s, q)))
			_, firstPack := b.ObtainAs[Fun2[Nat, Nat, Nat]](
				"the even half packs labels of the first block's legs at s",
				"∃y:(num → num → num). "+
					"    y ∈ indexed_functions({i:num | v(i) = s}, λi:num. λk:num. 0, T(e).labels) ∧ "+
					"    (λk:num. q(2 * k)) = label_pack(y)",
				By(
					halvesIn,
					index_placement.SiteGroupLabel.At(
						ops, b.TermAs[SiteTensor[A, Nat]]("T(e)"), v, s, b.TermAs[Fun[Nat, Nat]]("λk:num. q(2 * k)"))),
				Named("y"))
			_, secondPack := b.ObtainAs[Fun2[Nat, Nat, Nat]](
				"the odd half packs labels of the second block's legs at s",
				"∃z:(num → num → num). "+
					"    z ∈ indexed_functions({i:num | w(i) = s}, λi:num. λk:num. 0, U(e).labels) ∧ "+
					"    (λk:num. q(2 * k + 1)) = label_pack(z)",
				By(
					halvesIn,
					index_placement.SiteGroupLabel.At(
						ops, b.TermAs[SiteTensor[A, Nat]]("U(e)"), w, s, b.TermAs[Fun[Nat, Nat]]("λk:num. q(2 * k + 1)"))),
				Named("z"))
			firsts := b.Conjuncts(
				firstPack,
				"y is a choice at the first block's legs placed at s",
				"the even half is its pack")
			choiceY, evenPack := firsts[0], firsts[1]
			seconds := b.Conjuncts(
				secondPack,
				"z is a choice at the second block's legs placed at s",
				"the odd half is its pack")
			choiceZ, oddPack := seconds[0], seconds[1]
			evenAt := b.Have(
				"q reads the pack of y at its even places",
				"∀k:num. q(2 * k) = label_pack(y, k)",
				By(evenPack))
			oddAt := b.Have(
				"and the pack of z at its odd places",
				"∀k:num. q(2 * k + 1) = label_pack(z, k)",
				By(oddPack))
			merged := b.Have(
				"merging q lays y and z side by side",
				"«merge»(s, q) = label_pack(«beside»(y, z))",
				Simp(Fwd(evenAt), Fwd(oddAt), Fwd(index_placement.LabelPackEval)),
				Basic())
			yReads := b.Have(
				"y reads T(e)'s labels at the first block's legs placed at s, and λk. 0 elsewhere",
				"∀i:num. (v(i) = s ⇒ y(i) ∈ T(e).labels(i)) ∧ (v(i) ≠ s ⇒ y(i) = λk:num. 0)",
				Derive(func(c *Argument) {
					c.FixAs[Nat]()
					c.Show(
						"the coordinates of y",
						SplitConj(
							Case(
								"at a leg placed at s",
								Derive(func(d *Argument) {
									d.Show(
										"y's coordinate there",
										ByIndex(choiceY, d.Assume()))
								})),
							Case(
								"at a leg placed elsewhere",
								Derive(func(d *Argument) {
									d.Show(
										"y's coordinate there",
										ByIndex(choiceY, d.Assume()))
								}))))
				}))
			zReads := b.Have(
				"z reads U(e)'s labels at the second block's legs placed at s, and λk. 0 elsewhere",
				"∀i:num. (w(i) = s ⇒ z(i) ∈ U(e).labels(i)) ∧ (w(i) ≠ s ⇒ z(i) = λk:num. 0)",
				Derive(func(c *Argument) {
					c.FixAs[Nat]()
					c.Show(
						"the coordinates of z",
						SplitConj(
							Case(
								"at a leg placed at s",
								Derive(func(d *Argument) {
									d.Show(
										"z's coordinate there",
										ByIndex(choiceZ, d.Assume()))
								})),
							Case(
								"at a leg placed elsewhere",
								Derive(func(d *Argument) {
									d.Show(
										"z's coordinate there",
										ByIndex(choiceZ, d.Assume()))
								}))))
				}))
			besideReads := b.Have(
				"side by side, y and z read the juxtaposition's "+
					"labels at its legs placed at s, and λk. 0 elsewhere",
				"∀i:num. "+
					"    («sites»(i) = s ⇒ "+
					"        «beside»(y, z, i) ∈ site_juxtapose(field_ring(K), m, T(e), U(e)).labels(i)) ∧ "+
					"    («sites»(i) ≠ s ⇒ «beside»(y, z, i) = λk:num. 0)",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]()
					c.Cases(c.TermAs[Bool]("i < m"))
					c.When(
						"a leg of the first block, placed by v, where y is read",
						func(d *Argument, isFirst Fact) {
							d.Show(
								"y's coordinate at i",
								By(isFirst, yReads.At(i), juxtLabels.At(e, i), sitesOf.At(i)))
						})
					c.Otherwise(
						"a leg of the second block, placed by w shifted back, where z is read",
						func(d *Argument, isSecond Fact) {
							d.Show(
								"z's coordinate at i - m",
								By(isSecond, zReads.At(d.TermAs[Nat]("i - m")), juxtLabels.At(e, i), sitesOf.At(i)))
						})
				}))
			besideIn := b.Have(
				"so y and z side by side are a choice at the juxtaposition's legs placed at s",
				"«beside»(y, z) ∈ "+
					"indexed_functions({i:num | «sites»(i) = s}, "+
					"    λi:num. λk:num. 0, "+
					"    site_juxtapose(field_ring(K), m, T(e), U(e)).labels)",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(besideReads))
			b.Show(
				"and the merged label is its pack",
				merged.Rw(),
				By(
					besideIn,
					index_placement.SiteGroupLabelPack.At(
						ops,
						b.TermAs[SiteTensor[A, Nat]]("site_juxtapose(field_ring(K), m, T(e), U(e))"),
						b.TermAs[Fun[Nat, B]]("«sites»"),
						s,
						b.TermAs[Fun2[Nat, Nat, Nat]]("«beside»(y, z)"))))
		})
		splitCoeff := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀S:set(B). " +
				"∀E:set(D). " +
				"∀T U:(D → site_tensor(A, num)). " +
				"∀v w:(num → B). " +
				"∀m n:num. " +
				"∀e:D. " +
				"∀y:(B → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"finite(S)",
				"image(v, {j:num | j < m}) ⊆ S",
				"image(w, {j:num | j < n}) ⊆ S",
				"∀e:D. " +
					"    e ∈ E ⇒ " +
					"    site_tensor_on(field_ring(K), {j:num | j < m}, T(e)) ∧ " +
					"    site_tensor_on(field_ring(K), {j:num | j < n}, U(e))",
				"∀d e:D. d ∈ E ∧ e ∈ E ⇒ T(d).labels = T(e).labels ∧ U(d).labels = U(e).labels",
				"e ∈ E",
				"y ∈ indexed_functions(S, λs:B. λk:num. 0, «grouped»(e).labels)",
			},
			Conclusion: "«grouped»(e).coeff(y) = " +
				"«paired»(e).coeff(λs:B. COND(s ∈ S, «splitBlocks»(s, y(s)), λk:num. 0))",
		}, func(
			b *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			oneIntegral Fact,
			S *Expr[Set[B]],
			finiteS Fact,
			E *Expr[Set[D]],
			T, U *Arrow[D, SiteTensor[A, Nat]],
			v, w *Arrow[Nat, B],
			m, n *Expr[Nat],
			firstSites, secondSites, onBlocks, sameLabels Fact,
		) {
			readings := juxtapositionReadings(
				b, isField, finiteS, v, w, firstSites, secondSites, onBlocks, sameLabels)
			legArithmetic, allSites, formats, sitesOf, splitPack :=
				readings.legArithmetic, readings.allSites, readings.formats, readings.sitesOf, readings.splitPack
			ops := b.TermAs[module_record.RingOps[A]]("field_ring(K)")
			e := b.FixAs[D]()
			b.FixAs[Fun[B, Fun[Nat, Nat]]]()
			given := b.Conjuncts(
				b.Assume(),
				"e is an index",
				"y is a choice of the grouping's labels on S")
			inE, choiceY := given[0], given[1]
			fm := b.Conjuncts(
				GroupPremises(inE, formats.At(e)),
				"the juxtaposition is a tensor on its m + n legs",
				"its grouping is one on S",
				"so is the first block's grouping",
				"and the second's",
				"and their product")
			juxtOn, firstGroupOn, secondGroupOn := fm[0], fm[2], fm[3]
			blocks := b.Conjuncts(
				GroupPremises(inE, onBlocks.At(e)),
				"T(e) is a tensor on its m legs",
				"U(e) on its n legs")
			onLegsT, onLegsU := blocks[0], blocks[1]
			juxt := b.TermAs[SiteTensor[A, Nat]]("site_juxtapose(field_ring(K), m, T(e), U(e))")
			Te := b.TermAs[SiteTensor[A, Nat]]("T(e)")
			Ue := b.TermAs[SiteTensor[A, Nat]]("U(e)")
			legsJ := b.TermAs[Set[Nat]]("{j:num | j < m + n}")
			legsT := b.TermAs[Set[Nat]]("{j:num | j < m}")
			legsU := b.TermAs[Set[Nat]]("{j:num | j < n}")
			sitesJ := b.TermAs[Fun[Nat, B]]("«sites»")
			choicesJ := b.Conjuncts(
				GroupPremises(
					site_tensor.OnOutside.Read(juxtOn),
					allSites,
					index_placement.GroupChoices.At(ops, legsJ, S, juxt, sitesJ)),
				"packing the juxtaposition's choices on its legs is one-to-one",
				"onto the grouping's choices on S",
				"and keeps the coefficient")
			ontoJ, keepsJ := choicesJ[1], choicesJ[2]
			choicesT := b.Conjuncts(
				GroupPremises(
					site_tensor.OnOutside.Read(onLegsT),
					firstSites,
					index_placement.GroupChoices.At(ops, legsT, S, Te, v)),
				"packing the first block's choices on its legs is one-to-one",
				"onto its grouping's choices on S",
				"and keeps the coefficient")
			ontoT, keepsT := choicesT[1], choicesT[2]
			choicesU := b.Conjuncts(
				GroupPremises(
					site_tensor.OnOutside.Read(onLegsU),
					secondSites,
					index_placement.GroupChoices.At(ops, legsU, S, Ue, w)),
				"packing the second block's choices on its legs is one-to-one",
				"onto its grouping's choices on S",
				"and keeps the coefficient")
			ontoU, keepsU := choicesU[1], choicesU[2]
			_, packs := b.ObtainAs[Fun2[Nat, Nat, Nat]](
				"y is the pack of a choice t of the juxtaposition's labels on its legs",
				"∃t:(num → num → num). "+
					"    y = (λs:B. «packed»(«sites», t, s)) ∧ "+
					"    t ∈ "+
					"    indexed_functions({j:num | j < m + n}, "+
					"        λi:num. λk:num. 0, "+
					"        site_juxtapose(field_ring(K), m, T(e), U(e)).labels)",
				By(choiceY, ontoJ, set_basic.InImage),
				Named("t"))
			tParts := b.Conjuncts(
				packs,
				"y is the pack of t",
				"t is a choice of the juxtaposition's labels on its legs")
			packOfT, choiceT := tParts[0], tParts[1]
			t := b.TermAs[Fun2[Nat, Nat, Nat]]("t")
			tReads := b.Have(
				"t reads a label of the juxtaposition at each of its legs, and λk. 0 past them",
				"∀i:num. "+
					"    (i ∈ {j:num | j < m + n} ⇒ t(i) ∈ site_juxtapose(field_ring(K), m, T(e), U(e)).labels(i)) ∧ "+
					"    (i ∉ {j:num | j < m + n} ⇒ t(i) = λk:num. 0)",
				Derive(func(c *Argument) {
					c.FixAs[Nat]()
					c.Show(
						"the coordinates of t",
						SplitConj(
							Case(
								"at a leg",
								Derive(func(d *Argument) {
									d.Show(
										"t's coordinate there",
										ByIndex(choiceT, d.Assume()))
								})),
							Case(
								"past the legs",
								Derive(func(d *Argument) {
									d.Show(
										"t's coordinate there",
										ByIndex(choiceT, d.Assume()))
								}))))
				}))
			firstCut := b.Have(
				"cut to the first block, t reads T(e)'s labels on its legs and λk. 0 past them",
				"∀i:num. "+
					"    (i ∈ {j:num | j < m} ⇒ «firstBlock»(t, i) ∈ T(e).labels(i)) ∧ "+
					"    (i ∉ {j:num | j < m} ⇒ «firstBlock»(t, i) = λk:num. 0)",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]()
					c.Show(
						"a leg of the first block is the juxtaposition's leg i",
						BySets(tReads.At(i), legArithmetic.At(i)))
				}))
			secondCut := b.Have(
				"shifted to the second block, t reads U(e)'s labels on its legs and λk. 0 past them",
				"∀i:num. "+
					"    (i ∈ {j:num | j < n} ⇒ «secondBlock»(t, i) ∈ U(e).labels(i)) ∧ "+
					"    (i ∉ {j:num | j < n} ⇒ «secondBlock»(t, i) = λk:num. 0)",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]()
					c.Show(
						"a leg of the second block is the juxtaposition's leg m + i",
						BySets(tReads.At(c.TermAs[Nat]("m + i")), legArithmetic.At(i)))
				}))
			cuts := b.Have(
				"so the cut and the shift of t are choices of the blocks' labels on their legs",
				"«firstBlock»(t) ∈ indexed_functions({j:num | j < m}, λi:num. λk:num. 0, T(e).labels) ∧ "+
					"«secondBlock»(t) ∈ indexed_functions({j:num | j < n}, λi:num. λk:num. 0, U(e).labels)",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(firstCut, secondCut))
			cutAt := b.Have(
				"at each site, the cut and the shift of t's labels there are those of t's cut and shift",
				"∀s:B. "+
					"    «firstBlock»(«legsAt»(«sites», t, s)) = «legsAt»(v, «firstBlock»(t), s) ∧ "+
					"    «secondBlock»(«legsAt»(«sites», t, s)) = «legsAt»(w, «secondBlock»(t), s)",
				Derive(func(c *Argument) {
					c.FixAs[B]()
					c.Show(
						"leg by leg",
						SplitConj(
							Case(
								"the first block's legs are placed by v",
								Funext(),
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]()
									d.FixAs[Nat]()
									d.Cases(d.TermAs[Bool]("i < m"))
									d.When(
										"on a leg of the first block the juxtaposition places by v",
										func(f *Argument, isFirst Fact) {
											f.Show(
												"both read t at i, or λk. 0",
												By(isFirst, sitesOf.At(i)))
										})
									d.Otherwise(
										"past the first block both cuts are λk. 0",
										func(f *Argument, past Fact) {
											f.Show(
												"both are λk. 0",
												By(past))
										})
								})),
							Case(
								"the second block's legs are placed by w",
								Funext(),
								By(sitesOf))))
				}))
			offS := b.Have(
				"off S no leg of either block is placed, so t's cut and shift carry λk. 0 there",
				Statement{
					Binders:    "∀s:B.",
					Hypotheses: []string{"s ∉ S"},
					Conclusion: "«legsAt»(v, «firstBlock»(t), s) = (λi:num. λk:num. 0) ∧ " +
						"«legsAt»(w, «secondBlock»(t), s) = (λi:num. λk:num. 0)",
				},
				Derive(func(c *Argument) {
					c.FixAs[B]()
					off := c.Assume()
					c.Show(
						"leg by leg",
						SplitConj(
							Case(
								"a leg of the first block is placed at a site of S",
								Funext(),
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]()
									d.FixAs[Nat]()
									d.Show(
										"v(i) lies in S for i < m, and the cut is λk. 0 past m",
										BySets(off, firstSites, firstCut.At(i)))
								})),
							Case(
								"a leg of the second block is placed at a site of S",
								Funext(),
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]()
									d.FixAs[Nat]()
									d.Show(
										"w(i) lies in S for i < n, and the shift is λk. 0 past n",
										BySets(off, secondSites, secondCut.At(i)))
								}))))
				}))
			splitAt := b.Have(
				"at each site, splitting the pack of t gives the packs "+
					"of t's cut and shift, and off S both sides are λk. 0",
				"∀s:B. "+
					"    COND(s ∈ S, «splitBlocks»(s, y(s)), λk:num. 0) = "+
					"    label_pair(«packed»(v, «firstBlock»(t), s), «packed»(w, «secondBlock»(t), s))",
				Derive(func(c *Argument) {
					s := c.FixAs[B]()
					c.Cases(c.TermAs[Bool]("s ∈ S"))
					c.When(
						"at a site of S, y packs t there",
						func(d *Argument, inS Fact) {
							d.Show(
								"split the pack of t's labels at s",
								packOfT.Rw(),
								By(inS, splitPack.At(s, d.TermAs[Fun2[Nat, Nat, Nat]]("«legsAt»(«sites», t, s)")), cutAt.At(s)))
						})
					c.Otherwise(
						"off S both packs are of λk. 0",
						func(d *Argument, off Fact) {
							d.Show(
								"the pair of zero labels is zero",
								By(off, offS.At(s), index_placement.LabelPackZero, site_tensor.LabelPairZero))
						})
				}))
			splitFun := b.Have(
				"so the split choice is the pair of the packs of t's cut and shift",
				"(λs:B. COND(s ∈ S, «splitBlocks»(s, y(s)), λk:num. 0)) = "+
					"(λs:B. label_pair(«packed»(v, «firstBlock»(t), s), «packed»(w, «secondBlock»(t), s)))",
				Funext(),
				Derive(func(c *Argument) {
					s := c.FixAs[B]()
					c.FixAs[Nat]()
					c.Show(
						"at each site",
						By(splitAt.At(s)))
				}))
			GT := b.TermAs[SiteTensor[A, B]]("site_group(field_ring(K), T(e), v)")
			GU := b.TermAs[SiteTensor[A, B]]("site_group(field_ring(K), U(e), w)")
			packT := b.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. «packed»(v, «firstBlock»(t), s)")
			packU := b.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. «packed»(w, «secondBlock»(t), s)")
			wordsT := b.Have(
				"the pack of t's cut is a choice of the first grouping's labels on S",
				"(λs:B. «packed»(v, «firstBlock»(t), s)) ∈ "+
					"indexed_functions(S, λs:B. λk:num. 0, site_group(field_ring(K), T(e), v).labels)",
				By(
					cuts,
					ontoT,
					At(
						set_image.FunInImage,
						b.TermAs[Fun[Fun2[Nat, Nat, Nat], Fun[B, Fun[Nat, Nat]]]](
							"λt:(num → num → num). λs:B. label_pack(λi:num. COND(v(i) = s, t(i), λk:num. 0))"),
						b.TermAs[Set[Fun2[Nat, Nat, Nat]]](
							"indexed_functions({j:num | j < m}, λi:num. λk:num. 0, T(e).labels)"),
						b.TermAs[Fun2[Nat, Nat, Nat]]("«firstBlock»(t)"))))
			wordsU := b.Have(
				"and the pack of t's shift one of the second grouping's",
				"(λs:B. «packed»(w, «secondBlock»(t), s)) ∈ "+
					"indexed_functions(S, λs:B. λk:num. 0, site_group(field_ring(K), U(e), w).labels)",
				By(
					cuts,
					ontoU,
					At(
						set_image.FunInImage,
						b.TermAs[Fun[Fun2[Nat, Nat, Nat], Fun[B, Fun[Nat, Nat]]]](
							"λt:(num → num → num). λs:B. label_pack(λi:num. COND(w(i) = s, t(i), λk:num. 0))"),
						b.TermAs[Set[Fun2[Nat, Nat, Nat]]](
							"indexed_functions({j:num | j < n}, λi:num. λk:num. 0, U(e).labels)"),
						b.TermAs[Fun2[Nat, Nat, Nat]]("«secondBlock»(t)"))))
			pairing := b.Have(
				"the product's coefficient at the pair of the packs is the product of the groupings' there",
				"«paired»(e).coeff( "+
					"    λs:B. label_pair(«packed»(v, «firstBlock»(t), s), «packed»(w, «secondBlock»(t), s))) = "+
					"site_group(field_ring(K), T(e), v).coeff(λs:B. «packed»(v, «firstBlock»(t), s)) * "+
					"site_group(field_ring(K), U(e), w).coeff(λs:B. «packed»(w, «secondBlock»(t), s))",
				By(
					At(site_tensor.WordLabelAtSite, ops, S, GT, packT),
					At(site_tensor.WordLabelAtSite, ops, S, GU, packU),
					firstGroupOn,
					secondGroupOn,
					wordsT,
					wordsU,
					site_tensor.ProductCoeffPairing.At(ops, GT, GU, packT, packU)))
			b.Show(
				"both sides are T(e)'s coefficient at the cut of t times U(e)'s at its shift",
				splitFun.Rw(),
				packOfT.Rw(),
				By(
					pairing,
					choiceT,
					cuts,
					keepsJ.At(t),
					keepsT.At(b.TermAs[Fun2[Nat, Nat, Nat]]("«firstBlock»(t)")),
					keepsU.At(b.TermAs[Fun2[Nat, Nat, Nat]]("«secondBlock»(t)")),
					tensor_family.SiteJuxtaposeDef,
					site_tensor.SiteCoeffDef))
		})
		mergeCoeff := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀S:set(B). " +
				"∀E:set(D). " +
				"∀T U:(D → site_tensor(A, num)). " +
				"∀v w:(num → B). " +
				"∀m n:num. " +
				"∀e:D. " +
				"∀y:(B → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"finite(S)",
				"image(v, {j:num | j < m}) ⊆ S",
				"image(w, {j:num | j < n}) ⊆ S",
				"∀e:D. " +
					"    e ∈ E ⇒ " +
					"    site_tensor_on(field_ring(K), {j:num | j < m}, T(e)) ∧ " +
					"    site_tensor_on(field_ring(K), {j:num | j < n}, U(e))",
				"∀d e:D. d ∈ E ∧ e ∈ E ⇒ T(d).labels = T(e).labels ∧ U(d).labels = U(e).labels",
				"e ∈ E",
				"y ∈ indexed_functions(S, λs:B. λk:num. 0, «paired»(e).labels)",
			},
			Conclusion: "«paired»(e).coeff(y) = " +
				"«grouped»(e).coeff(λs:B. COND(s ∈ S, «merge»(s, y(s)), λk:num. 0))",
		}, func(
			b *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			oneIntegral Fact,
			S *Expr[Set[B]],
			finiteS Fact,
			E *Expr[Set[D]],
			T, U *Arrow[D, SiteTensor[A, Nat]],
			v, w *Arrow[Nat, B],
			m, n *Expr[Nat],
			firstSites, secondSites, onBlocks, sameLabels Fact,
		) {
			readings := juxtapositionReadings(
				b, isField, finiteS, v, w, firstSites, secondSites, onBlocks, sameLabels)
			juxtCoeff, legArithmetic, allSites, formats, sitesOf, wordIntro :=
				readings.juxtCoeff,
				readings.legArithmetic,
				readings.allSites,
				readings.formats,
				readings.sitesOf,
				readings.wordIntro
			ops := b.TermAs[module_record.RingOps[A]]("field_ring(K)")
			e := b.FixAs[D]()
			y := b.FixAs[Fun[B, Fun[Nat, Nat]]]()
			given := b.Conjuncts(
				b.Assume(),
				"e is an index",
				"y is a choice of the product's labels on S")
			inE, choiceY := given[0], given[1]
			fm := b.Conjuncts(
				GroupPremises(inE, formats.At(e)),
				"the juxtaposition is a tensor on its m + n legs",
				"its grouping is one on S",
				"so is the first block's grouping",
				"and the second's",
				"and their product")
			juxtOn, productOn := fm[0], fm[4]
			blocks := b.Conjuncts(
				GroupPremises(inE, onBlocks.At(e)),
				"T(e) is a tensor on its m legs",
				"U(e) on its n legs")
			onLegsT, onLegsU := blocks[0], blocks[1]
			juxt := b.TermAs[SiteTensor[A, Nat]]("site_juxtapose(field_ring(K), m, T(e), U(e))")
			Te := b.TermAs[SiteTensor[A, Nat]]("T(e)")
			Ue := b.TermAs[SiteTensor[A, Nat]]("U(e)")
			GT := b.TermAs[SiteTensor[A, B]]("site_group(field_ring(K), T(e), v)")
			GU := b.TermAs[SiteTensor[A, B]]("site_group(field_ring(K), U(e), w)")
			legsJ := b.TermAs[Set[Nat]]("{j:num | j < m + n}")
			legsT := b.TermAs[Set[Nat]]("{j:num | j < m}")
			legsU := b.TermAs[Set[Nat]]("{j:num | j < n}")
			sitesJ := b.TermAs[Fun[Nat, B]]("«sites»")
			choicesJ := b.Conjuncts(
				GroupPremises(
					site_tensor.OnOutside.Read(juxtOn),
					allSites,
					index_placement.GroupChoices.At(ops, legsJ, S, juxt, sitesJ)),
				"packing the juxtaposition's choices on its legs is one-to-one",
				"onto the grouping's choices on S",
				"and keeps the coefficient")
			keepsJ := choicesJ[2]
			choicesT := b.Conjuncts(
				GroupPremises(
					site_tensor.OnOutside.Read(onLegsT),
					firstSites,
					index_placement.GroupChoices.At(ops, legsT, S, Te, v)),
				"packing the first block's choices on its legs is one-to-one",
				"onto its grouping's choices on S",
				"and keeps the coefficient")
			ontoT, keepsT := choicesT[1], choicesT[2]
			choicesU := b.Conjuncts(
				GroupPremises(
					site_tensor.OnOutside.Read(onLegsU),
					secondSites,
					index_placement.GroupChoices.At(ops, legsU, S, Ue, w)),
				"packing the second block's choices on its legs is one-to-one",
				"onto its grouping's choices on S",
				"and keeps the coefficient")
			ontoU, keepsU := choicesU[1], choicesU[2]
			wordAt := b.Have(
				"y reads a label of the product at every site",
				"∀s:B. y(s) ∈ «paired»(e).labels(s)",
				By(
					At(site_tensor.WordLabelAtSite, ops, S, b.TermAs[SiteTensor[A, B]]("«paired»(e)"), y),
					productOn,
					choiceY))
			comps := b.Conjuncts(
				GroupPremises(wordAt, site_tensor.ProductWordComponents.At(ops, GT, GU, y)),
				"the even halves of y are labels of the first grouping",
				"the odd halves of the second",
				"y pairs its halves",
				"and the product's coefficient at y is the groupings' at its halves")
			evenLabels, oddLabels, productCoefficient := comps[0], comps[1], comps[3]
			offS := b.Have(
				"off S the choice y carries λk. 0",
				"∀s:B. s ∉ S ⇒ y(s) = λk:num. 0",
				Derive(func(c *Argument) {
					c.FixAs[B]()
					c.Show(
						"y's coordinate there",
						ByIndex(choiceY, c.Assume()))
				}))
			evensWord := b.Have(
				"the even halves of y are a choice of the first grouping's labels on S",
				"(λs:B. λk:num. y(s, 2 * k)) ∈ "+
					"indexed_functions(S, λs:B. λk:num. 0, site_group(field_ring(K), T(e), v).labels)",
				By(
					evenLabels,
					offS,
					wordIntro.At(GT, b.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. λk:num. y(s, 2 * k)"))))
			oddsWord := b.Have(
				"and the odd halves one of the second grouping's",
				"(λs:B. λk:num. y(s, 2 * k + 1)) ∈ "+
					"indexed_functions(S, λs:B. λk:num. 0, site_group(field_ring(K), U(e), w).labels)",
				By(
					oddLabels,
					offS,
					wordIntro.At(GU, b.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. λk:num. y(s, 2 * k + 1)"))))
			_, firstPacks := b.ObtainAs[Fun2[Nat, Nat, Nat]](
				"the even halves pack a choice t of the first block's labels on its legs",
				"∃t:(num → num → num). "+
					"    (λs:B. λk:num. y(s, 2 * k)) = (λs:B. «packed»(v, t, s)) ∧ "+
					"    t ∈ indexed_functions({j:num | j < m}, λi:num. λk:num. 0, T(e).labels)",
				By(evensWord, ontoT, set_basic.InImage),
				Named("t"))
			_, secondPacks := b.ObtainAs[Fun2[Nat, Nat, Nat]](
				"the odd halves pack a choice u of the second block's labels on its legs",
				"∃u:(num → num → num). "+
					"    (λs:B. λk:num. y(s, 2 * k + 1)) = (λs:B. «packed»(w, u, s)) ∧ "+
					"    u ∈ indexed_functions({j:num | j < n}, λi:num. λk:num. 0, U(e).labels)",
				By(oddsWord, ontoU, set_basic.InImage),
				Named("u"))
			tParts := b.Conjuncts(
				firstPacks,
				"the even halves are the pack of t",
				"t is a choice of T(e)'s labels on its legs")
			evenPackOfT, choiceT := tParts[0], tParts[1]
			uParts := b.Conjuncts(
				secondPacks,
				"the odd halves are the pack of u",
				"u is a choice of U(e)'s labels on its legs")
			oddPackOfU, choiceU := uParts[0], uParts[1]
			t := b.TermAs[Fun2[Nat, Nat, Nat]]("t")
			u := b.TermAs[Fun2[Nat, Nat, Nat]]("u")
			evenAt := b.Have(
				"y reads the pack of t at its even places",
				"∀s:B. ∀k:num. y(s, 2 * k) = «packed»(v, t, s, k)",
				By(evenPackOfT))
			oddAt := b.Have(
				"and the pack of u at its odd places",
				"∀s:B. ∀k:num. y(s, 2 * k + 1) = «packed»(w, u, s, k)",
				By(oddPackOfU))
			tReads := b.Have(
				"t reads T(e)'s labels on its legs and λk. 0 past them",
				"∀i:num. (i ∈ {j:num | j < m} ⇒ t(i) ∈ T(e).labels(i)) ∧ (i ∉ {j:num | j < m} ⇒ t(i) = λk:num. 0)",
				Derive(func(c *Argument) {
					c.FixAs[Nat]()
					c.Show(
						"the coordinates of t",
						SplitConj(
							Case(
								"on a leg",
								Derive(func(d *Argument) {
									d.Show(
										"t's coordinate there",
										ByIndex(choiceT, d.Assume()))
								})),
							Case(
								"past the legs",
								Derive(func(d *Argument) {
									d.Show(
										"t's coordinate there",
										ByIndex(choiceT, d.Assume()))
								}))))
				}))
			uReads := b.Have(
				"u reads U(e)'s labels on its legs and λk. 0 past them",
				"∀i:num. (i ∈ {j:num | j < n} ⇒ u(i) ∈ U(e).labels(i)) ∧ (i ∉ {j:num | j < n} ⇒ u(i) = λk:num. 0)",
				Derive(func(c *Argument) {
					c.FixAs[Nat]()
					c.Show(
						"the coordinates of u",
						SplitConj(
							Case(
								"on a leg",
								Derive(func(d *Argument) {
									d.Show(
										"u's coordinate there",
										ByIndex(choiceU, d.Assume()))
								})),
							Case(
								"past the legs",
								Derive(func(d *Argument) {
									d.Show(
										"u's coordinate there",
										ByIndex(choiceU, d.Assume()))
								}))))
				}))
			besideReads := b.Have(
				"side by side, t and u read the juxtaposition's labels on its legs and λk. 0 past them",
				"∀i:num. "+
					"    (i ∈ {j:num | j < m + n} ⇒ "+
					"        «beside»(t, u, i) ∈ site_juxtapose(field_ring(K), m, T(e), U(e)).labels(i)) ∧ "+
					"    (i ∉ {j:num | j < m + n} ⇒ «beside»(t, u, i) = λk:num. 0)",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]()
					c.Show(
						"t at a leg of the first block, u at one of the second, shifted back",
						BySets(tReads.At(i), uReads.At(c.TermAs[Nat]("i - m")), legArithmetic.At(i)))
				}))
			besideIn := b.Have(
				"so t and u side by side are a choice of the juxtaposition's labels on its legs",
				"«beside»(t, u) ∈ "+
					"indexed_functions({j:num | j < m + n}, "+
					"    λi:num. λk:num. 0, "+
					"    site_juxtapose(field_ring(K), m, T(e), U(e)).labels)",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(besideReads))
			legsEq := b.Have(
				"at each site, t's labels there beside u's, shifted, are those t and u side by side place there",
				"∀s:B. "+
					"    (λi:num. COND(i < m, «legsAt»(v, t, s, i), «legsAt»(w, u, s, i - m))) = "+
					"    «legsAt»(«sites», «beside»(t, u), s)",
				Derive(func(c *Argument) {
					c.FixAs[B]()
					c.Do(Funext())
					i := c.FixAs[Nat]()
					c.FixAs[Nat]()
					c.Cases(c.TermAs[Bool]("i < m"))
					c.When(
						"on a leg of the first block the juxtaposition places by v",
						func(d *Argument, isFirst Fact) {
							d.Show(
								"both read t at i, or λk. 0",
								By(isFirst, sitesOf.At(i)))
						})
					c.Otherwise(
						"on a later leg it places by w, shifted back",
						func(d *Argument, past Fact) {
							d.Show(
								"both read u at i - m, or λk. 0",
								By(past, sitesOf.At(i)))
						})
				}))
			offLegs := b.Have(
				"off S no leg is placed, and past the legs t and u side by side read λk. 0",
				"∀s:B. s ∉ S ⇒ «legsAt»(«sites», «beside»(t, u), s) = (λi:num. λk:num. 0)",
				Derive(func(c *Argument) {
					c.FixAs[B]()
					off := c.Assume()
					c.Do(Funext())
					i := c.FixAs[Nat]()
					c.FixAs[Nat]()
					c.Cases(c.TermAs[Bool]("i ∈ {j:num | j < m + n}"))
					c.When(
						"a leg is placed at a site of S",
						func(d *Argument, isLeg Fact) {
							d.Show(
								"so not at s",
								BySets(off, isLeg, allSites, At(set_image.FunInImage, sitesJ, legsJ, i)))
						})
					c.Otherwise(
						"past the legs t and u side by side read λk. 0",
						func(d *Argument, past Fact) {
							d.Show(
								"so both sides read 0",
								By(past, besideReads.At(i)))
						})
				}))
			mergeAt := b.Have(
				"at each site of S merging y gives the pack of t "+
					"and u side by side, and off S both sides are λk. 0",
				"∀s:B. COND(s ∈ S, «merge»(s, y(s)), λk:num. 0) = «packed»(«sites», «beside»(t, u), s)",
				Derive(func(c *Argument) {
					s := c.FixAs[B]()
					c.Cases(c.TermAs[Bool]("s ∈ S"))
					c.When(
						"at a site of S, the halves of y are the packs of t and u",
						func(d *Argument, inS Fact) {
							d.Show(
								"unpack the halves",
								Simp(Fwd(evenAt), Fwd(oddAt), Fwd(index_placement.LabelPackEval)),
								By(inS, legsEq.At(s)))
						})
					c.Otherwise(
						"off S both sides are λk. 0",
						func(d *Argument, off Fact) {
							d.Show(
								"the pack of λk. 0 is λk. 0",
								By(off, offLegs.At(s), index_placement.LabelPackZero))
						})
				}))
			mergeFun := b.Have(
				"so the merged choice is the pack of t and u side by side",
				"(λs:B. COND(s ∈ S, «merge»(s, y(s)), λk:num. 0)) = (λs:B. «packed»(«sites», «beside»(t, u), s))",
				Funext(),
				Derive(func(c *Argument) {
					s := c.FixAs[B]()
					c.FixAs[Nat]()
					c.Show(
						"at each site",
						By(mergeAt.At(s)))
				}))
			sides := b.Have(
				"t and u side by side, cut to the first block and shifted to the second, are t and u again",
				"«firstBlock»(«beside»(t, u)) = t ∧ «secondBlock»(«beside»(t, u)) = u",
				SplitConj(
					Case(
						"t is λk. 0 past the first block",
						Funext(),
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]()
							c.FixAs[Nat]()
							c.Show(
								"where the cut is λk. 0 too",
								BySets(tReads.At(i)))
						})),
					Case(
						"the leg m + i of the juxtaposition is u's leg i",
						Funext(),
						By(Normalized, legArithmetic))))
			b.Show(
				"both sides are T(e)'s coefficient at t times U(e)'s at u",
				CalcEq(
					Leg(
						b.TermAs[A]("site_group(field_ring(K), T(e), v).coeff(λs:B. λk:num. y(s, 2 * k)) * "+
							"site_group(field_ring(K), U(e), w).coeff(λs:B. λk:num. y(s, 2 * k + 1))"),
						"the product's coefficient at y is the groupings' at its halves",
						By(productCoefficient)),
					Leg(
						b.TermAs[A]("site_group(field_ring(K), T(e), v).coeff(λs:B. «packed»(v, t, s)) * "+
							"site_group(field_ring(K), U(e), w).coeff(λs:B. «packed»(w, u, s))"),
						"the halves are the packs of t and u",
						evenPackOfT.Rw(),
						oddPackOfU.Rw(),
						Basic()),
					Leg(
						b.TermAs[A]("T(e).coeff(t) * U(e).coeff(u)"),
						"packing keeps the coefficients",
						By(keepsT.At(t), choiceT, keepsU.At(u), choiceU)),
					Leg(
						b.TermAs[A]("site_juxtapose(field_ring(K), m, T(e), U(e)).coeff(«beside»(t, u))"),
						"the juxtaposition reads t and u at its two blocks",
						By(sides, juxtCoeff.At(e, b.TermAs[Fun2[Nat, Nat, Nat]]("«beside»(t, u)")))),
					Leg(
						b.TermAs[A]("«grouped»(e).coeff(λs:B. «packed»(«sites», «beside»(t, u), s))"),
						"its grouping reads the same at their pack",
						By(keepsJ.At(b.TermAs[Fun2[Nat, Nat, Nat]]("«beside»(t, u)")), besideIn)),
					FinalLeg(
						"which is the merged choice",
						mergeFun.Rw(),
						Basic())))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			oneIntegral Fact,
			S *Expr[Set[B]],
			finiteS Fact,
			E *Expr[Set[D]],
			T, U *Arrow[D, SiteTensor[A, Nat]],
			v, w *Arrow[Nat, B],
			m, n *Expr[Nat],
			firstSites, secondSites, onBlocks, sameLabels Fact,
		) {
			readings := juxtapositionReadings(
				a, isField, finiteS, v, w, firstSites, secondSites, onBlocks, sameLabels)
			formats, labelsAgree := readings.formats, readings.labelsAgree
			splitLabelsFact := a.Have(
				"splitting a packed label of the juxtaposition gives a label of the product",
				Statement{
					Binders:    "∀e:D. ∀s:B. ∀p:(num → num).",
					Hypotheses: []string{"e ∈ E", "p ∈ «grouped»(e).labels(s)"},
					Conclusion: "«splitBlocks»(s, p) ∈ «paired»(e).labels(s)",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[D]()
					s := b.FixAs[B]()
					p := b.FixAs[Fun[Nat, Nat]]()
					given := b.Assume()
					b.Show(
						"the section, at the hypotheses in hand",
						By(
							isField,
							oneIntegral,
							finiteS,
							firstSites,
							secondSites,
							onBlocks,
							sameLabels,
							given,
							At(splitLabels, K, ν, S, E, T, U, v, w, m, n, e, s, p)))
				}))
			mergeLabelsFact := a.Have(
				"merging the halves of a label of the product gives a packed label of the juxtaposition",
				Statement{
					Binders:    "∀e:D. ∀s:B. ∀q:(num → num).",
					Hypotheses: []string{"e ∈ E", "q ∈ «paired»(e).labels(s)"},
					Conclusion: "«merge»(s, q) ∈ «grouped»(e).labels(s)",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[D]()
					s := b.FixAs[B]()
					q := b.FixAs[Fun[Nat, Nat]]()
					given := b.Assume()
					b.Show(
						"the section, at the hypotheses in hand",
						By(
							isField,
							oneIntegral,
							finiteS,
							firstSites,
							secondSites,
							onBlocks,
							sameLabels,
							given,
							At(mergeLabels, K, ν, S, E, T, U, v, w, m, n, e, s, q)))
				}))
			splitCoeffFact := a.Have(
				"splitting keeps every coefficient: both sides read the blocks' "+
					"coefficients at the cut and the shift of one choice of the legs",
				Statement{
					Binders:    "∀e:D. ∀y:(B → num → num).",
					Hypotheses: []string{"e ∈ E", "y ∈ indexed_functions(S, λs:B. λk:num. 0, «grouped»(e).labels)"},
					Conclusion: "«grouped»(e).coeff(y) = " +
						"«paired»(e).coeff(λs:B. COND(s ∈ S, «splitBlocks»(s, y(s)), λk:num. 0))",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[D]()
					y := b.FixAs[Fun[B, Fun[Nat, Nat]]]()
					given := b.Assume()
					b.Show(
						"the section, at the hypotheses in hand",
						By(
							isField,
							oneIntegral,
							finiteS,
							firstSites,
							secondSites,
							onBlocks,
							sameLabels,
							given,
							At(splitCoeff, K, ν, S, E, T, U, v, w, m, n, e, y)))
				}))
			mergeCoeffFact := a.Have(
				"merging keeps every coefficient: both sides read the "+
					"blocks' coefficients at the two choices the halves pack",
				Statement{
					Binders:    "∀e:D. ∀y:(B → num → num).",
					Hypotheses: []string{"e ∈ E", "y ∈ indexed_functions(S, λs:B. λk:num. 0, «paired»(e).labels)"},
					Conclusion: "«paired»(e).coeff(y) = " +
						"«grouped»(e).coeff(λs:B. COND(s ∈ S, «merge»(s, y(s)), λk:num. 0))",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[D]()
					y := b.FixAs[Fun[B, Fun[Nat, Nat]]]()
					given := b.Assume()
					b.Show(
						"the section, at the hypotheses in hand",
						By(
							isField,
							oneIntegral,
							finiteS,
							firstSites,
							secondSites,
							onBlocks,
							sameLabels,
							given,
							At(mergeCoeff, K, ν, S, E, T, U, v, w, m, n, e, y)))
				}))
			grouped := a.TermAs[Fun[D, SiteTensor[A, B]]]("«grouped»")
			paired := a.TermAs[Fun[D, SiteTensor[A, B]]]("«paired»")
			a.Show(
				"rename the labels each way, by one renaming at each site for every index",
				Unfold(MutualSimultaneousRestrictionDef),
				SplitConj(
					Case(
						"the grouped juxtaposition restricts to the product, its labels split",
						By(
							isField,
							oneIntegral,
							formats,
							labelsAgree,
							splitLabelsFact,
							splitCoeffFact,
							At(
								SimultaneousRestrictionLabelMap,
								K,
								ν,
								S,
								E,
								grouped,
								paired,
								a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("«splitBlocks»")))),
					Case(
						"and the product to the grouped juxtaposition, its labels merged",
						By(
							isField,
							oneIntegral,
							formats,
							labelsAgree,
							mergeLabelsFact,
							mergeCoeffFact,
							At(
								SimultaneousRestrictionLabelMap,
								K,
								ν,
								S,
								E,
								paired,
								grouped,
								a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("«merge»"))))))
		})
	}),
})}

// juxtapositionFacts holds what the sections of GroupJuxtaposeProduct read of a juxtaposition, of its
// grouping and of the product of the two blocks' groupings.
type juxtapositionFacts struct {
	// the juxtaposition's coefficient is the first block's at its cut times the second's at its shift
	juxtCoeff     Fact
	legArithmetic Fact // the legs of the blocks inside those of the juxtaposition
	allSites      Fact // the juxtaposition places its m + n legs at sites of S
	// for each index the two sides are tensors on S, and the juxtaposition one on its legs
	formats     Fact
	labelsAgree Fact // members whose blocks have the same labels have the same labels on both sides
	outside     Fact // off its legs each block carries the one label λk. 0
	// the juxtaposition carries the first block's labels on its first m legs and the second's after
	juxtLabels Fact
	// the juxtaposition places its first m legs by v and the others by w, shifted back
	sitesOf Fact
	// a choice of labels of a tensor at the sites of S, λk. 0 off S, is one of its words on S
	wordIntro Fact
	splitPack Fact // splitting the pack of a choice gives the packs of its cut and of its shift
	halves    Fact // the halves of a pair of labels are its two labels
	pairIn    Fact // a label of each grouping at a site pairs to a label of their product there
}

// juxtapositionReadings derives those facts from the hypotheses of GroupJuxtaposeProduct, in the
// section that calls it and before the section fixes a letter of its own.
func juxtapositionReadings(
	a *Argument,
	isField field.FieldFact[on.K],
	finiteS Fact,
	v, w *Arrow[Nat, B],
	firstSites, secondSites, onBlocks, sameLabels Fact,
) juxtapositionFacts {
	ring := field.RingOn.Read(isField)
	ops := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
	juxtCoeff := a.Have(
		"the juxtaposition's coefficient at a choice is the "+
			"first block's at its cut times the second's at its shift",
		"∀e:D. ∀z:(num → num → num). "+
			"    site_juxtapose(field_ring(K), m, T(e), U(e)).coeff(z) = "+
			"    T(e).coeff(«firstBlock»(z)) * U(e).coeff(«secondBlock»(z))",
		By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteCoeffDef))
	legArithmetic := a.Have(
		"the legs of the blocks inside those of the juxtaposition",
		"∀i:num. "+
			"    (i < m ⇒ i < m + n) ∧ "+
			"    (i < n ⇔ m + i < m + n) ∧ "+
			"    ¬(m + i < m) ∧ "+
			"    m + i - m = i ∧ "+
			"    (¬(i < m) ⇒ (i < m + n ⇔ i - m < n) ∧ m + (i - m) = i)",
		ByArith())
	allSites := a.Have(
		"the juxtaposition places its m + n legs at sites of S",
		"image(«sites», {j:num | j < m + n}) ⊆ S",
		Derive(func(b *Argument) {
			b.Do(Unfold(set_basic.SubsetDef))
			b.FixAs[B]()
			_, leg := b.ObtainAs[Nat](
				"the site is that of a leg j of the juxtaposition",
				"∃j:num. j < m + n ∧ x = «sites»(j)",
				BySets(b.Assume()),
				Named("j"))
			j := b.TermAs[Nat]("j")
			b.Cases(b.TermAs[Bool]("j < m"))
			b.When(
				"a leg of the first block is placed by v at a site of S",
				func(c *Argument, isFirst Fact) {
					c.Show(
						"v(j) lies in S",
						BySets(
							leg,
							isFirst,
							firstSites,
							set_basic.InImage.At(v, c.TermAs[Set[Nat]]("{j:num | j < m}"), c.TermAs[B]("x"))))
				})
			b.Otherwise(
				"a leg of the second block is placed by w, shifted back, at a site of S",
				func(c *Argument, isSecond Fact) {
					c.Show(
						"w(j - m) lies in S",
						BySets(
							leg,
							isSecond,
							legArithmetic.At(j),
							secondSites,
							set_basic.InImage.At(w, c.TermAs[Set[Nat]]("{j:num | j < n}"), c.TermAs[B]("x"))))
				})
		}))
	formats := a.Have(
		"for each index the two sides are tensors on S, and the juxtaposition one on its m + n legs",
		Statement{
			Binders:    "∀e:D.",
			Hypotheses: []string{"e ∈ E"},
			Conclusion: "site_tensor_on(field_ring(K), " +
				"    {j:num | j < m + n}, " +
				"    site_juxtapose(field_ring(K), m, T(e), U(e))) ∧ " +
				"site_tensor_on(field_ring(K), S, «grouped»(e)) ∧ " +
				"site_tensor_on(field_ring(K), S, site_group(field_ring(K), T(e), v)) ∧ " +
				"site_tensor_on(field_ring(K), S, site_group(field_ring(K), U(e), w)) ∧ " +
				"site_tensor_on(field_ring(K), S, «paired»(e))",
		},
		Derive(func(b *Argument) {
			e := b.FixAs[D]()
			inE := b.Assume()
			blocks := b.Conjuncts(
				GroupPremises(inE, onBlocks.At(e)),
				"T(e) is a tensor on its m legs",
				"U(e) on its n legs")
			onLegsT, onLegsU := blocks[0], blocks[1]
			juxtaposed := b.Have(
				"the juxtaposition is a tensor on the m + n legs",
				"site_tensor_on(field_ring(K), {j:num | j < m + n}, site_juxtapose(field_ring(K), m, T(e), U(e)))",
				By(onLegsT, onLegsU, tensor_family.SiteJuxtaposeOn.Read(ring)))
			groupedOn := b.Have(
				"its grouping is a tensor on the sites of its legs, so on S",
				"site_tensor_on(field_ring(K), S, «grouped»(e))",
				By(juxtaposed, allSites, finiteS, index_placement.GroupOn.Read(ring), site_tensor.OnMono))
			blockGroups := b.Have(
				"and so are the blocks' groupings",
				"site_tensor_on(field_ring(K), S, site_group(field_ring(K), T(e), v)) ∧ "+
					"site_tensor_on(field_ring(K), S, site_group(field_ring(K), U(e), w))",
				By(
					onLegsT,
					onLegsU,
					firstSites,
					secondSites,
					finiteS,
					index_placement.GroupOn.Read(ring),
					site_tensor.OnMono))
			b.Show(
				"and their product",
				By(juxtaposed, groupedOn, blockGroups, site_tensor.ProductOn.Read(ring)))
		}))
	labelsAgree := a.Have(
		"members whose blocks have the same labels have the same labels on both sides",
		Statement{
			Binders:    "∀d e:D.",
			Hypotheses: []string{"d ∈ E", "e ∈ E"},
			Conclusion: "«grouped»(d).labels = «grouped»(e).labels ∧ «paired»(d).labels = «paired»(e).labels",
		},
		Derive(func(b *Argument) {
			d := b.FixAs[D]()
			e := b.FixAs[D]()
			indices := b.Assume()
			same := b.Conjuncts(
				GroupPremises(indices, sameLabels.At(d, e)),
				"T(d) has the labels of T(e)",
				"and U(d) those of U(e)")
			sameT, sameU := same[0], same[1]
			b.Show(
				"the labels of a grouping, a juxtaposition and a product are read off their parts'",
				Simp(
					Fwd(index_placement.SiteGroupDef),
					Fwd(tensor_family.SiteJuxtaposeDef),
					Fwd(site_tensor.SiteProductDef),
					Fwd(site_tensor.SiteLabelsDef)),
				sameT.Rw(),
				sameU.Rw(),
				Basic())
		}))
	outside := a.Have(
		"off its legs each block carries the one label λk. 0",
		Statement{
			Binders:    "∀e:D. ∀i:num.",
			Hypotheses: []string{"e ∈ E"},
			Conclusion: "(i ∉ {j:num | j < m} ⇒ T(e).labels(i) = {λk:num. 0}) ∧ " +
				"(i ∉ {j:num | j < n} ⇒ U(e).labels(i) = {λk:num. 0})",
		},
		Derive(func(b *Argument) {
			e := b.FixAs[D]()
			b.FixAs[Nat]()
			inE := b.Assume()
			blocks := b.Conjuncts(
				GroupPremises(inE, onBlocks.At(e)),
				"T(e) is a tensor on its m legs",
				"U(e) on its n legs")
			onLegsT, onLegsU := blocks[0], blocks[1]
			b.Show(
				"a tensor on a set of legs has the one label λk. 0 off them",
				By(onLegsT, onLegsU, site_tensor.OnOutside))
		}))
	juxtLabels := a.Have(
		"the juxtaposition carries the first block's labels on its first m legs and the second's after",
		"∀e:D. ∀i:num. "+
			"    site_juxtapose(field_ring(K), m, T(e), U(e)).labels(i) = "+
			"    COND(i < m, T(e).labels(i), U(e).labels(i - m))",
		By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
	sitesOf := a.Have(
		"the juxtaposition places its first m legs by v and the others by w, shifted back",
		"∀i:num. (i < m ⇒ «sites»(i) = v(i)) ∧ «sites»(m + i) = w(i) ∧ (¬(i < m) ⇒ «sites»(i) = w(i - m))",
		By(Normalized, legArithmetic))
	wordIntro := a.Have(
		"a choice of labels of a tensor at the sites of S, λk. 0 off S, is one of its words on S",
		Statement{
			Binders: "∀G:site_tensor(A, B). ∀f:(B → num → num).",
			Hypotheses: []string{
				"∀s:B. s ∈ S ⇒ f(s) ∈ G.labels(s)",
				"∀s:B. s ∉ S ⇒ f(s) = λk:num. 0",
			},
			Conclusion: "f ∈ indexed_functions(S, λs:B. λk:num. 0, G.labels)",
		},
		Derive(func(b *Argument) {
			b.FixAs[SiteTensor[A, B]]()
			b.FixAs[Fun[B, Fun[Nat, Nat]]]()
			given := b.Assume()
			b.Show(
				"the two conditions of a word",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(given))
		}))
	splitPack := a.Have(
		"splitting the pack of a choice gives the packs of "+
			"its cut to the first block and its shift to the second",
		"∀s:B. ∀y:(num → num → num). "+
			"    «splitBlocks»(s, label_pack(y)) = "+
			"    label_pair(label_pack(«firstBlock»(y)), label_pack(«secondBlock»(y)))",
		Simp(Fwd(index_placement.LabelPackEval)),
		Basic())
	halves := a.Have(
		"the halves of a pair of labels are its two labels",
		"∀P Q:(num → num). "+
			"    (λk:num. label_pair(P, Q, 2 * k)) = P ∧ (λk:num. label_pair(P, Q, 2 * k + 1)) = Q",
		Derive(func(b *Argument) {
			b.FixAs[Fun[Nat, Nat]]()
			b.FixAs[Fun[Nat, Nat]]()
			b.Show(
				"at every place",
				SplitConj(
					Case(
						"the even places hold P",
						Funext(),
						By(site_tensor.LabelPairEval)),
					Case(
						"the odd places hold Q",
						Funext(),
						By(site_tensor.LabelPairEval))))
		}))
	pairIn := a.Have(
		"a label of each grouping at a site pairs to a label of their product there",
		Statement{
			Binders: "∀e:D. ∀s:B. ∀P Q:(num → num).",
			Hypotheses: []string{
				"P ∈ site_group(field_ring(K), T(e), v).labels(s)",
				"Q ∈ site_group(field_ring(K), U(e), w).labels(s)",
			},
			Conclusion: "label_pair(P, Q) ∈ «paired»(e).labels(s)",
		},
		Derive(func(b *Argument) {
			b.FixAs[D]()
			b.FixAs[B]()
			P := b.FixAs[Fun[Nat, Nat]]()
			Q := b.FixAs[Fun[Nat, Nat]]()
			given := b.Conjuncts(
				b.Assume(),
				"P is a label of the first grouping",
				"Q one of the second")
			labelP, labelQ := given[0], given[1]
			b.Show(
				"the halves of the pair are the two labels, of the two groupings",
				By(
					labelP,
					labelQ,
					halves.At(P, Q),
					site_tensor.ProductLabelHalves.At(
						ops,
						b.TermAs[SiteTensor[A, B]]("site_group(field_ring(K), T(e), v)"),
						b.TermAs[SiteTensor[A, B]]("site_group(field_ring(K), U(e), w)"),
						b.TermAs[B]("s"),
						b.TermAs[Fun[Nat, Nat]]("label_pair(P, Q)"))))
		}))
	return juxtapositionFacts{
		juxtCoeff:     juxtCoeff,
		legArithmetic: legArithmetic,
		allSites:      allSites,
		formats:       formats,
		labelsAgree:   labelsAgree,
		outside:       outside,
		juxtLabels:    juxtLabels,
		sitesOf:       sitesOf,
		wordIntro:     wordIntro,
		splitPack:     splitPack,
		halves:        halves,
		pairIn:        pairIn,
	}
}
