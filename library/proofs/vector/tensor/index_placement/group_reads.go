// group_reads.go — what a tensor with its indices placed at sites reads of the
// tensor: its labels and the ring of its coefficients, its coefficient at a
// choice of its labels, a cut, sites renamed by a bijection, the basis tensor
// at a word; and so a placed tensor is a tensor on its sites as soon as its
// coefficients at the choices of its labels lie in the ring.

package index_placement

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupSameLabels — tensors with the same labels have groupings with the same labels under one
// placement: the labels of a grouping at a site are the packs of the choices of the tensor's labels
// at the legs placed there.
var GroupSameLabels = groupSameLabelsThm{family.Add(registry.ProofEntry{
	Name: "GroupSameLabels",
	Key:  "prop_b0927ddfc72a0f8",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀T U:site_tensor(A, num). ∀x:(num → B).",
		Hypotheses: []string{"T.labels = U.labels"},
		Conclusion: "site_group(R, T, x).labels = site_group(R, U, x).labels",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, U *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		same Fact,
	) {
		a.Show(
			"the grouping's labels are read off the tensor's",
			By(same, SiteGroupDef, site_tensor.SiteLabelsDef))
	}),
})}

// GroupCoeffIn — a grouping of a tensor with coefficients in a commutative ring has its
// coefficients in the ring: each is a coefficient of the tensor or zero.
var GroupCoeffIn = groupCoeffInThm{family.Add(registry.ProofEntry{
	Name: "GroupCoeffIn",
	Key:  "prop_79a3a13efbe0a502",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀T:site_tensor(A, num). ∀x:(num → B). ∀z:(B → num → num).",
		Hypotheses: []string{"∀y:(num → num → num). T.coeff(y) ∈ R.carrier"},
		Conclusion: "site_group(R, T, x).coeff(z) ∈ R.carrier",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		z *Arrow2[B, Nat, Nat],
		inRing Fact,
	) {
		a.Show(
			"the grouping's coefficient is one of T's or zero",
			Simp(Fwd(SiteGroupDef), Fwd(site_tensor.SiteCoeffDef)),
			By(inRing, comm_ring.ZeroIn.Read(R)))
	}),
})}

// GroupLabelCoefficient — at a choice y of labels of a placed tensor, one at every site, the
// coefficient is that of the tensor at the components y reads at the site of each index: each y(b)
// is the pack of a choice of labels of the tensor on the indices placed at b (SiteGroupLabel),
// chosen at all sites at once, and the coefficient at the packs of such a choice is the tensor's at
// the choice (GroupCoeffPacking), which the packs read back (LabelPackEval).
var GroupLabelCoefficient = groupLabelCoefficientThm{family.Add(registry.ProofEntry{
	Name: "GroupLabelCoefficient",
	Key:  "prop_d3fc65e432107c29",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:site_tensor(A, num). ∀x:(num → B). ∀y:(B → num → num).",
		Hypotheses: []string{
			"∀b:B. y(b) ∈ site_group(R, T, x).labels(b)",
		},
		Conclusion: "site_group(R, T, x).coeff(y) = T.coeff(λi:num. λk:num. y(x(i), num_pair(i, k)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		y *Arrow2[B, Nat, Nat],
		labelled Fact,
	) {
		perSite := a.Have(
			"each y(b) is the pack of a choice of labels on the indices placed at b",
			"∀b:B. ∃Y:(num → num → num). Y ∈ «fibreChoices»(x, T.labels, b) ∧ y(b) = label_pack(Y)",
			By(labelled, SiteGroupLabel))
		_, choices := a.Obtain(
			"choose them at all sites at once",
			"∃Y:(B → num → num → num). ∀b:B. Y(b) ∈ «fibreChoices»(x, T.labels, b) ∧ y(b) = label_pack(Y(b))",
			By(perSite),
			Named("Y"))
		packed := a.Have(
			"so y is the pack of Y",
			"y = (λb:B. label_pack(Y(b)))",
			By(choices))
		components := a.Have(
			"whose components the packs read back",
			"(λi:num. λk:num. y(x(i), num_pair(i, k))) = (λi:num. Y(x(i), i))",
			Simp(Fwd(packed), Fwd(LabelPackEval)),
			Basic())
		a.Show(
			"the coefficient at the packs of a choice is the tensor's at the choice",
			By(choices, packed, components, GroupCoeffPacking))
	}),
})}

// GroupCut — placing the indices of two tensors at sites by one placement
// keeps a cut: a choice of T's labels at the indices placed at a site is one
// of U's, and on a choice of the placed T's labels both placed tensors read
// T and U at the same choice of labels, a choice of T's labels, where they
// agree.
var GroupCut = groupCutThm{family.Add(registry.ProofEntry{
	Name: "GroupCut",
	Key:  "prop_9b1edb2e40757f22",
	Reading: "T is a cut of U when T's labels are among U's and the two agree on T's labels; " +
		"the cut passes to the two tensors with their indices placed at sites by one placement.",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀T U:site_tensor(A, num). ∀x:(num → B).",
		Hypotheses: []string{"site_cut(T, U)"},
		Conclusion: "site_cut(site_group(R, T, x), site_group(R, U, x))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, U *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		cut Fact,
	) {
		clauses := a.Conjuncts(
			a.Unfolded(cut, site_tensor.SiteCutDef),
			"T's labels are among U's",
			"T and U agree on T's labels")
		fewer, agree := clauses[0], clauses[1]
		choices := a.Have(
			"a choice of T's labels at the legs placed at b is a choice of U's",
			"∀b:B. «fibreChoices»(x, T.labels, b) ⊆ «fibreChoices»(x, U.labels, b)",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(fewer))
		labels := a.Have(
			"so the packed labels of T at each site are among U's",
			"∀b:B. site_group(R, T, x).labels(b) ⊆ site_group(R, U, x).labels(b)",
			Simp(Fwd(SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
			BySets(choices))
		coefficients := a.Have(
			"on a choice of the grouped T's labels the groupings agree",
			Statement{
				Binders: "∀z:(B → num → num).",
				Hypotheses: []string{
					"∀b:B. z(b) ∈ site_group(R, T, x).labels(b)",
				},
				Conclusion: "site_group(R, T, x).coeff(z) = site_group(R, U, x).coeff(z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				packed := b.Assume()
				unpacked := b.Have(
					"at each site z carries the packing of a choice of T's labels at the legs placed there",
					"∀b:B. ∃y:(num → num → num). y ∈ «fibreChoices»(x, T.labels, b) ∧ z(b) = label_pack(y)",
					BySets(packed))
				reads := b.Have(
					"so at each leg z reads a label of T",
					"∀i:num. (λj:num. z(x(i), num_pair(i, j))) ∈ T.labels(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]()
						y, chosen := c.ObtainAs[Fun[Nat, Fun[Nat, Nat]]](
							"the choice packed at the site of i",
							"∃y:(num → num → num). y ∈ «fibreChoices»(x, T.labels, x(i)) ∧ z(x(i)) = label_pack(y)",
							By(unpacked.At(c.TermAs[B]("x(i)"))),
							Named("y"))
						same := c.Have(
							"the label z reads at i is y's",
							"(λj:num. z(x(i), num_pair(i, j))) = y(i)",
							By(chosen, At(LabelPackEval, y, i)))
						c.Show(
							"y reads a label of T at i, a leg placed at x(i)",
							ByIndex(same, chosen))
					}))
				onU := b.Have(
					"z carries at each site the packing of a choice of U's labels too",
					"∀b:B. ∃y:(num → num → num). y ∈ «fibreChoices»(x, U.labels, b) ∧ z(b) = label_pack(y)",
					BySets(unpacked, choices))
				read := b.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λi:num. λj:num. z(x(i), num_pair(i, j))")
				agreeAt := b.Have(
					"T and U agree at the choice z reads",
					"T.coeff(λi:num. λj:num. z(x(i), num_pair(i, j))) = "+
						"U.coeff(λi:num. λj:num. z(x(i), num_pair(i, j)))",
					By(agree.At(read), reads))
				b.Show(
					"so the groupings agree at z",
					Simp(Fwd(SiteGroupDef), Fwd(site_tensor.SiteCoeffDef)),
					By(unpacked, onU, agreeAt))
			}))
		a.Show(
			"so the placed T is a cut of the placed U",
			By(site_tensor.SiteCutDef, labels, coefficients))
	}),
})}

// GroupRenameSites — for a map τ of sites with inverse ρ, placing the index i of T at τ(x(i)) is
// placing it at x(i) and renaming each site b as τ(b): the indices placed at c are those placed at
// ρ(c) before, and a choice z of packed labels on the new sites is one exactly when z read through
// τ is one on the old sites, the coefficient reading the same labels.
var GroupRenameSites = groupRenameSitesThm{family.Add(registry.ProofEntry{
	Name: "GroupRenameSites",
	Key:  "prop_c725ac8e461d363f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:site_tensor(A, num). ∀x:(num → B). ∀τ:(B → C). ∀ρ:(C → B).",
		Hypotheses: []string{
			"∀b:B. ρ(τ(b)) = b",
			"∀c:C. τ(ρ(c)) = c",
		},
		Conclusion: "site_group(R, T, λi:num. τ(x(i))) = " +
			"site_tensor_of(λc:C. site_group(R, T, x).labels(ρ(c)), " +
			"    λz:(C → num → num). site_group(R, T, x).coeff(λb:B. z(τ(b))))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		τ *Arrow[B, C],
		ρ *Arrow[C, B],
		back, forth Fact,
	) {
		inverse := a.Have(
			"τ(u) is c exactly when u is ρ(c)",
			"∀u:B. ∀c:C. τ(u) = c ⇔ u = ρ(c)",
			By(back, forth))
		choices := a.Have(
			"a choice of packs at every new site is, read through τ, one at every old site",
			"∀z:(C → num → num). "+
				"    (∀c:C. ∃y:(num → num → num). "+
				"        y ∈ «fibreChoices»(x, T.labels, ρ(c)) ∧ z(c) = label_pack(y)) ⇔ "+
				"    (∀b:B. ∃y:(num → num → num). y ∈ «fibreChoices»(x, T.labels, b) ∧ z(τ(b)) = label_pack(y))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[C, Fun[Nat, Nat]]]("z")
				b.Iff()
				b.Forward(
					"the old site s is read at the new site τ(s)",
					func(c *Argument, atNew Fact) {
						s := c.FixAs[B]("s")
						c.Show(
							"ρ(τ(s)) is s",
							By(atNew.At(τ.Apply(s)), back))
					})
				b.Backward(
					"the new site t is the image of the old site ρ(t)",
					func(c *Argument, atOld Fact) {
						t := c.FixAs[C]("t")
						c.Show(
							"τ(ρ(t)) is t",
							By(atOld.At(ρ.Apply(t)), forth))
					})
			}))
		a.Show(
			"the labels at each new site and the coefficient at each choice are the renamed ones",
			Simp(Fwd(SiteGroupDef), Fwd(site_tensor.SiteTensorData.Inj), Fwd(inverse), Fwd(choices)),
			Basic())
	}),
})}

// GroupWord — the word of a choice w of labels on finitely many legs, its legs grouped by the
// sites x, is the word of the packed choice: grouping packs the choices of the legs one to one
// onto the choices of the sites and keeps each coefficient, so the grouped tensor is one at the
// pack of w, zero at the pack of any other choice, and zero off the packed choices.
var GroupWord = groupWordThm{family.Add(registry.ProofEntry{
	Name: "GroupWord",
	Key:  "prop_2064d032fa2f4faf",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I:set(num). " +
			"∀L:(num → set(num → num)). " +
			"∀w:(num → num → num). " +
			"∀x:(num → B).",
		Hypotheses: []string{
			"finite(I)",
			"∀i:num. finite(L(i))",
			"∀i:num. i ∉ I ⇒ L(i) = {λk:num. 0}",
			"w ∈ indexed_functions(I, λi:num. λk:num. 0, L)",
		},
		Conclusion: "site_group(R, site_word(R, L, w), x) = site_word(R, «grouped», «pack»(x, w))",
		Abbrev: Abbrev{
			{Name: "grouped", Text: "λb:B. {label_pack(y) | y | y ∈ «fibreChoices»(x, L, b)}"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		L *Arrow[Nat, Set[Fun[Nat, Nat]]],
		w *Arrow2[Nat, Nat, Nat],
		x *Arrow[Nat, B],
		finiteLegs, finiteLabels, outside, choice Fact,
	) {
		word := a.TermAs[SiteTensor[A, Nat]]("site_word(R, L, w)")
		sites := a.TermAs[Set[B]]("image(x, I)")
		ring := a.TermAs[RingOps[A]]("R")
		wordOn := a.Have(
			"the word is a tensor on the legs I",
			"site_tensor_on(R, I, site_word(R, L, w))",
			By(finiteLegs, finiteLabels, outside, choice, site_tensor.SiteWordOn.Read(R).At(I, L, w)))
		groupedOn := a.Have(
			"so the grouped word is a tensor on the sites of the legs",
			"site_tensor_on(R, image(x, I), site_group(R, site_word(R, L, w), x))",
			By(wordOn, GroupOn.Read(R).At(I, word, x)))
		choices := a.Have(
			"grouping packs the choices of the legs one to one "+
				"onto the choices of the sites, keeping each coefficient",
			"injective_on(indexed_functions(I, λi:num. λk:num. 0, L), «pack»(x)) ∧ "+
				"image(«pack»(x), indexed_functions(I, λi:num. λk:num. 0, L)) = "+
				"indexed_functions(image(x, I), λs:B. λk:num. 0, site_group(R, site_word(R, L, w), x).labels) ∧ "+
				"(∀t:(num → num → num). "+
				"    t ∈ indexed_functions(I, λi:num. λk:num. 0, L) ⇒ "+
				"    site_group(R, site_word(R, L, w), x).coeff(«pack»(x, t)) = site_word(R, L, w).coeff(t))",
			By(
				outside,
				GroupChoices.At(ring, I, sites, word, x),
				site_tensor.SiteWordDef,
				site_tensor.SiteLabelsDef,
				set_order.SubsetRefl))
		packing := a.Conjuncts(
			choices,
			"packing is one to one on the choices of the legs",
			"onto the choices of the sites",
			"and keeps each coefficient")
		oneToOne, ontoSites, keepsCoefficient := packing[0], packing[1], packing[2]
		packedWord := a.Have(
			"the pack of w is a choice of the sites",
			"«pack»(x, w) ∈ "+
				"indexed_functions(image(x, I), λs:B. λk:num. 0, site_group(R, site_word(R, L, w), x).labels)",
			By(choice, ontoSites, set_basic.InImage))
		coefficients := a.Have(
			"the grouped word is one at the pack of w and zero elsewhere",
			"∀z:(B → num → num). "+
				"    site_group(R, site_word(R, L, w), x).coeff(z) = COND(z = «pack»(x, w), R.one, R.zero)",
			Derive(func(b *Argument) {
				z := b.FixAs[Fun2[B, Nat, Nat]]("z")
				b.Cases(b.Term(
					"z ∈ indexed_functions(image(x, I), λs:B. λk:num. 0, site_group(R, site_word(R, L, w), x).labels)"))
				b.When(
					"a choice of the sites is the pack of a choice t of the legs",
					func(c *Argument, chosen Fact) {
						_, packed := c.Obtain(
							"write z as the pack of a choice t of the legs",
							"∃t:(num → num → num). t ∈ indexed_functions(I, λi:num. λk:num. 0, L) ∧ z = «pack»(x, t)",
							By(
								ontoSites,
								chosen,
								set_basic.InImage.At(
									c.TermAs[Fun3[Op[Nat], B, Nat, Nat]]("«pack»(x)"),
									c.TermAs[Set[Op[Nat]]]("indexed_functions(I, λi:num. λk:num. 0, L)"),
									z)))
						preimage := c.Conjuncts(
							packed,
							"t is a choice of the legs",
							"z is its pack")
						choiceT, packOfT := preimage[0], preimage[1]
						sameWord := c.Have(
							"packing is one to one, so the pack of t is the pack of w exactly when t is w",
							"«pack»(x, t) = «pack»(x, w) ⇔ t = w",
							By(
								oneToOne,
								choiceT,
								choice,
								functions.InjectiveOnDef.At(
									c.TermAs[Set[Op[Nat]]]("indexed_functions(I, λi:num. λk:num. 0, L)"),
									c.TermAs[Fun3[Op[Nat], B, Nat, Nat]]("«pack»(x)"))))
						c.Show(
							"the grouped coefficient at the pack of t is the word's at t",
							packOfT.Rw(),
							By(sameWord, keepsCoefficient, choiceT, site_tensor.SiteWordDef, site_tensor.SiteCoeffDef))
					})
				b.Otherwise(
					"off the choices of the sites the grouped word vanishes",
					func(c *Argument, off Fact) {
						c.Show(
							"and z is not the pack of w, which is a choice",
							By(
								off,
								packedWord,
								groupedOn,
								site_tensor.OnOffChoiceZero.At(
									ring, sites, c.TermAs[SiteTensor[A, B]]("site_group(R, site_word(R, L, w), x)"), z)))
					})
			}))
		labels := a.Have(
			"grouping packs the labels of the legs at each site",
			"site_group(R, site_word(R, L, w), x).labels = site_word(R, «grouped», «pack»(x, w)).labels",
			By(SiteGroupDef, site_tensor.SiteWordDef, site_tensor.SiteLabelsDef))
		a.Show(
			"the grouped word and the word of the pack have one format and one set of coefficients",
			By(
				coefficients,
				labels,
				site_tensor.SiteTensorData.Ext,
				site_tensor.SiteWordDef,
				site_tensor.SiteCoeffDef))
	}),
})}

// GroupOnWords — a tensor X on numbered legs with finitely many labels on each leg and only the
// label λk. 0 off a finite set I of legs, grouped at the sites x of a finite set S holding the sites
// of I, is a tensor on S as soon as its grouping's coefficients at the choices of its labels lie in
// R: X's coefficients off its labels need not vanish, since grouping reads none of them. The zero
// tensor with X's labels lies on I, so grouped at x it lies on S, and it has the grouping's labels;
// a nonzero coefficient of the grouping sits at a choice of its labels on S, so off those choices
// the grouping vanishes.
var GroupOnWords = groupOnWordsThm{family.Add(registry.ProofEntry{
	Name: "GroupOnWords",
	Key:  "prop_80b8a373a3e6f94c",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I:set(num). ∀S:set(B). ∀X:site_tensor(A, num). ∀x:(num → B).",
		Hypotheses: []string{
			"finite(I)",
			"finite(S)",
			"image(x, I) ⊆ S",
			"∀i:num. finite(X.labels(i))",
			"∀i:num. i ∉ I ⇒ X.labels(i) = {λk:num. 0}",
			"∀z:(B → num → num). " +
				"    (∀s:B. z(s) ∈ site_group(R, X, x).labels(s)) ⇒ site_group(R, X, x).coeff(z) ∈ R.carrier",
		},
		Conclusion: "site_tensor_on(R, S, site_group(R, X, x))",
		Abbrev: Abbrev{
			// The tensor with X's labels and no coefficient.
			{Name: "blank", Text: "site_tensor_of(X.labels, λy:(num → num → num). R.zero)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		S *Expr[Set[B]],
		X *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		finiteI, finiteS, placed, finiteLabels, offI, wordCoefficients Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		blank := a.TermAs[SiteTensor[A, Nat]]("«blank»")
		blankGroup := a.TermAs[SiteTensor[A, B]]("site_group(R, «blank», x)")
		labels := a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("site_group(R, X, x).labels")
		zeroWord := a.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. λk:num. 0")
		blankOn := a.Have(
			"the tensor with X's labels and no coefficient lies on I",
			"site_tensor_on(R, I, «blank»)",
			By(
				finiteI,
				finiteLabels,
				offI,
				site_tensor.SiteTensorOnDef,
				site_tensor.SiteLabelsDef,
				site_tensor.SiteCoeffDef,
				comm_ring.ZeroIn.Read(R)))
		blankGroupOn := a.Have(
			"grouped at x it lies on S, which holds the sites of I",
			"site_tensor_on(R, S, site_group(R, «blank», x))",
			By(R, blankOn, placed, finiteS, GroupOn.At(ops, I, blank, x), site_tensor.OnMono))
		sameLabels := a.Have(
			"grouping reads only the labels, so the two groupings have the same labels",
			"site_group(R, «blank», x).labels = site_group(R, X, x).labels",
			By(SiteGroupDef, site_tensor.SiteLabelsDef))
		labelled := a.Have(
			"a nonzero coefficient of the grouping sits at labels of the grouping",
			Statement{
				Binders: "∀z:(B → num → num).",
				Hypotheses: []string{
					"site_group(R, X, x).coeff(z) ≠ R.zero",
				},
				Conclusion: "∀s:B. z(s) ∈ site_group(R, X, x).labels(s)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]()
				nonzero := b.Assume()
				unfolded := b.Simplified(nonzero, Fwd(SiteGroupDef), Fwd(site_tensor.SiteCoeffDef))
				packs := b.Have(
					"so every z(b) packs a choice of X's labels on the legs at b",
					"∀b:B. ∃y:(num → num → num). y ∈ «fibreChoices»(x, X.labels, b) ∧ z(b) = label_pack(y)",
					By(unfolded))
				s := b.FixAs[B]()
				b.Show(
					"z(s) is the pack of such a choice",
					By(packs.At(s), SiteGroupLabel.At(ops, X, x, s, b.TermAs[Fun[Nat, Nat]]("z(s)"))))
			}))
		labelFacts := a.Have(
			"the grouping has finitely many labels at each site, and off S only λk. 0",
			"(∀s:B. finite(site_group(R, X, x).labels(s))) ∧ "+
				"(∀s:B. s ∉ S ⇒ site_group(R, X, x).labels(s) = {λk:num. 0})",
			By(blankGroupOn, sameLabels, site_tensor.OnLabelsFinite, site_tensor.OnOutside))
		onWords := a.Have(
			"at a choice of its labels on S the grouping has a coefficient in R",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"y ∈ indexed_functions(S, λs:B. λk:num. 0, site_group(R, X, x).labels)",
				},
				Conclusion: "site_group(R, X, x).coeff(y) ∈ R.carrier",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[B, Nat, Nat]]()
				isWord := b.Assume()
				atSites := b.Have(
					"y reads a label of the grouping at every site",
					"∀s:B. y(s) ∈ site_group(R, X, x).labels(s)",
					Derive(func(c *Argument) {
						s := c.FixAs[B]()
						c.Show(
							"on S the choice reads a label, and off S it reads λk. 0, the one label there",
							By(
								isWord,
								labelFacts,
								indexed_functions.IndexedFunctionsCoordinate.At(S, zeroWord, labels, s, y),
								indexed_functions.IndexedFunctionsInactive.At(S, zeroWord, labels, s, y),
								set_basic.InSing))
					}))
				b.Show(
					"which the hypothesis on the coefficients covers",
					By(atSites, wordCoefficients.At(y)))
			}))
		offWords := a.Have(
			"off the choices of its labels on S the grouping vanishes",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"y ∉ indexed_functions(S, λs:B. λk:num. 0, site_group(R, X, x).labels)",
				},
				Conclusion: "site_group(R, X, x).coeff(y) = R.zero",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[B, Nat, Nat]]()
				notWord := b.Assume()
				isWord := b.Have(
					"a nonzero coefficient would sit at a choice of the grouping's labels on S",
					Statement{
						Hypotheses: []string{
							"site_group(R, X, x).coeff(y) ≠ R.zero",
						},
						Conclusion: "y ∈ indexed_functions(S, λs:B. λk:num. 0, site_group(R, X, x).labels)",
					},
					Derive(func(c *Argument) {
						nonzero := c.Assume()
						c.Show(
							"y then reads labels of the grouping at every site, those of the grouping of the blank tensor on S",
							By(
								nonzero,
								labelled.At(y),
								sameLabels,
								blankGroupOn,
								site_tensor.LabelledWordOnSites.At(ops, S, blankGroup, y)))
					}))
				b.Show(
					"y is no such choice",
					By(notWord, isWord))
			}))
		a.Show(
			"S is finite, the labels are finite and λk. 0 off S, and "+
				"the coefficients lie in R on the choices and vanish off them",
			By(finiteS, labelFacts, onWords, offWords, site_tensor.SiteTensorOnDef))
	}),
})}
