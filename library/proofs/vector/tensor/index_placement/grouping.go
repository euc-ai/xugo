// grouping.go — the laws of placing a tensor's indices at sites.
//
// A nonzero coefficient of a grouping is read at the unpacked choice of labels.

package index_placement

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupOn — placing the indices of a tensor on the finite set of indices
// I at sites gives a tensor on the image of I. At a site outside the image
// every index placed there lies outside I and carries the one label λk. 0,
// so the one choice over them is λi. λk. 0, which packs to λk. 0. At any
// site the choices are those over the finitely many indices of I placed
// there, finitely many, and so are their packs. A choice that packs one of
// those choices at every site unpacks, index by index, to the label each
// index has in the choice packed at its site — a choice of T's labels — so
// the coefficient there is T's and lies in the carrier; and such a choice is
// a choice of the grouped tensor's labels over the image, so off those the
// coefficient is zero.
var GroupOn = groupOnThm{family.Add(registry.ProofEntry{
	Name:       "GroupOn",
	Key:        "prop_5e165356850dc253",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀I:set(num). ∀T:site_tensor(A, num). ∀x:(num → B).",
		Hypotheses: []string{"site_tensor_on(R, I, T)"},
		Conclusion: "site_tensor_on(R, image(x, I), site_group(R, T, x))",
		Abbrev: Abbrev{
			// The choices of T's labels over the indices placed at b, the grouped tensor's labels
			// at b — their packs —, and the condition that z packs one of them at every site.
			{Name: "choices", Text: "λb:B. indexed_functions({i:num | x(i) = b}, λi:num. λk:num. 0, T.labels)"},
			{Name: "labels", Text: "λb:B. {label_pack(y) | y | y ∈ «choices»(b)}"},
			{Name: "packs", Text: "λz:(B → num → num). ∀b:B. ∃y:(num → num → num). " +
				"    y ∈ «choices»(b) ∧ z(b) = label_pack(y)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		onI Fact,
	) {
		finiteI, finiteLabels, outside := site_tensor.OnFinite.Read(onI),
			site_tensor.OnLabelsFinite.Read(onI),
			site_tensor.OnOutside.Read(onI)
		coeffIn := site_tensor.OnChoiceCoeff.Read(onI)
		outsideLabels := a.Have(
			"outside the image of I the grouped tensor has the one label λk. 0",
			"∀b:B. b ∉ image(x, I) ⇒ «labels»(b) = {λk:num. 0}",
			Derive(func(a *Argument) {
				a.FixAs[B]()
				notInImage := a.Assume()
				single := a.Have(
					"every index placed at b lies outside I, so the one choice over them is λi. λk. 0",
					"«choices»(b) = {λi:num. λk:num. 0}",
					Simp(Fwd(set_basic.Extension), Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(notInImage, outside))
				a.Show(
					"and λi. λk. 0 packs to λk. 0",
					single.Rw(),
					BySets(LabelPackZero))
			}))
		finiteChoices := a.Have(
			"at every site there are finitely many choices: those "+
				"over the finitely many indices of I placed there",
			"∀b:B. finite(«choices»(b))",
			Derive(func(a *Argument) {
				a.FixAs[B]()
				placed := a.TermAs[Set[Nat]]("{i:num | x(i) = b}")
				placedInI := a.TermAs[Set[Nat]]("I ∩ {i:num | x(i) = b}")
				zero := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0")
				labelsOfT := a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("T.labels")
				shrink := a.Have(
					"an index placed at b outside I carries the one label λk. 0, which the choices already take there",
					"indexed_functions(I ∩ {i:num | x(i) = b}, λi:num. λk:num. 0, T.labels) = «choices»(b)",
					BySets(
						outside,
						At(indexed_functions.IndexedFunctionsSingletonFactors, placedInI, placed, zero, labelsOfT)))
				a.Show(
					"the indices of I placed at b are finitely many, each with finitely many labels",
					Simp(Rev(shrink)),
					ByIndex(finiteI, finiteLabels, finite_set.FiniteInter.At(I, placed)))
			}))
		unpackedChoice := a.Have(
			"a choice packing T's labels unpacks to a choice of T's labels",
			Statement{
				Binders:    "∀z:(B → num → num).",
				Hypotheses: []string{"«packs»(z)"},
				Conclusion: "(λi:num. λj:num. z(x(i), num_pair(i, j))) ∈ " +
					"indexed_functions(I, λi:num. λk:num. 0, T.labels)",
			},
			Derive(func(a *Argument) {
				a.FixAs[Fun2[B, Nat, Nat]]()
				packs := a.Assume()
				labelled := a.Have(
					"the unpacked label of each index i is its label in the choice packed at x(i)",
					"∀i:num. (λj:num. z(x(i), num_pair(i, j))) ∈ T.labels(i)",
					Derive(func(a *Argument) {
						i := a.FixAs[Nat]()
						y, chosen := a.UnpackAs[Fun2[Nat, Nat, Nat]](packs.At(x.Apply(i)), "y")
						unpacked := a.Have(
							"z(x(i)) packs y, so its place num_pair(i, j) holds y(i, j)",
							"(λj:num. z(x(i), num_pair(i, j))) = y(i)",
							By(chosen, At(LabelPackEval, y, i)))
						a.Show(
							"i is placed at x(i), so y(i) is a label of T at i",
							ByIndex(unpacked, chosen))
					}))
				a.Show(
					"on I the unpacked labels are T's, and off I T's one label is λk. 0",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(labelled, outside))
			}))
		inBox := a.Have(
			"a choice packing T's labels is a choice of the grouped tensor's labels over the image of I",
			"∀z:(B → num → num). «packs»(z) ⇒ z ∈ indexed_functions(image(x, I), λb:B. λk:num. 0, «labels»)",
			Derive(func(a *Argument) {
				a.FixAs[Fun2[B, Nat, Nat]]()
				packs := a.Assume()
				a.Show(
					"z packs a label at every site, and outside the image of I the one packed label is λk. 0",
					Unfold(indexed_functions.IndexedFunctionsDef),
					BySets(packs, outsideLabels))
			}))
		a.Show(
			"the grouped tensor's labels and coefficients meet the five conditions on the image of I",
			Simp(Fwd(site_tensor.SiteTensorOnDef), Fwd(SiteGroupDef)),
			SplitConjAll(
				Case(
					"the image of the finite set I is finite",
					By(finiteI, finite_set.FiniteImage)),
				Case(
					"the labels at a site pack the finitely many choices there",
					a.ForEach(func(b *Expr[B]) Action {
						return By(finiteChoices.At(b), set_image.SimpleImage, finite_set.FiniteImage)
					})),
				Case(
					"outside the image of I the one label is λk. 0",
					By(outsideLabels)),
				Case(
					"a coefficient is T's at a choice of T's labels, or zero: in the carrier either way",
					a.ForEach(func(y *Expr[Fun2[B, Nat, Nat]]) Action {
						return By(unpackedChoice.At(y), coeffIn, comm_ring.ZeroIn.Read(R))
					})),
				Case(
					"off the grouped choices over the image of I the packing fails, and the coefficient is zero",
					a.ForEach(func(y *Expr[Fun2[B, Nat, Nat]]) Action {
						return By(inBox.At(y))
					})),
			))
	}),
})}

// GroupUnit — placing the indices of the unit tensor at sites gives the unit
// tensor. Every index carries the one label λk. 0, so over the indices placed
// at a site the one choice is λi. λk. 0, which packs to λk. 0: the grouped
// tensor has the one label λk. 0 at every site, and the one choice of packed
// labels is λb. λk. 0, which unpacks to λi. λk. 0, where both coefficients
// are one.
var GroupUnit = groupUnitThm{family.Add(registry.ProofEntry{
	Name: "GroupUnit",
	Key:  "prop_3d8c32229020887e",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀x:(num → B). site_group(R, site_unit(R), x) = site_unit(R)",
		func(a *Argument, R *Expr[RingOps[A]], x *Arrow[Nat, B]) {
			oneChoice := a.Have(
				"over any set of indices the one choice of the label λk. 0 at each is λi. λk. 0",
				"∀P:set(num). indexed_functions(P, λi:num. λk:num. 0, λi:num. {λk:num. 0}) = {λi:num. λk:num. 0}",
				Simp(Fwd(set_basic.Extension), Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets())
			labels := a.Have(
				"at every site the one label is the pack of λi. λk. 0, which is λk. 0",
				"∀b:B. site_group(R, site_unit(R), x).labels(b) = site_unit(R).labels(b)",
				Simp(Fwd(SiteGroupDef), Fwd(oneChoice)),
				BySets(LabelPackZero))
			coefficients := a.Have(
				"both coefficients are one at the choice λb. λk. 0, "+
					"which unpacks to λi. λk. 0, and zero at every other",
				"∀z:(B → num → num). site_group(R, site_unit(R), x).coeff(z) = site_unit(R).coeff(z)",
				Simp(Fwd(SiteGroupDef), Fwd(oneChoice)),
				BySets(LabelPackDef))
			a.Show(
				"tensors with the same labels and coefficients are equal",
				By(labels, coefficients, site_tensor.SiteTensorData.Ext))
		}),
})}

// SiteGroupLabel — the labels at the site b of a tensor with its numbered legs grouped by x are
// exactly the packs of the choices of the tensor's labels on the legs x sends to b, with the empty
// label λk. 0 elsewhere.
var SiteGroupLabel = siteGroupLabelThm{family.Add(registry.ProofEntry{
	Name: "SiteGroupLabel",
	Key:  "prop_2cf283b6f881fb76",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:site_tensor(A, num). ∀x:(num → B). ∀b:B. ∀w:(num → num).",
		Conclusion: "w ∈ site_group(R, T, x).labels(b) ⇔ " +
			"∃y:(num → num → num). y ∈ «fibreChoices»(x, T.labels, b) ∧ w = label_pack(y)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		b *Expr[B],
		w *Expr[Fun[Nat, Nat]],
	) {
		a.Show(
			"the labels at b are the packs of those choices",
			Simp(Fwd(SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
			BySets())
	}),
})}

// SiteGroupLabelPack — the pack of a choice of a tensor's labels on the legs x sends to the site b,
// with the empty label λk. 0 elsewhere, is a label at b of the tensor with its legs grouped by x: the
// labels there are the packs of such choices (SiteGroupLabel), and this one is the pack of the
// choice in hand.
var SiteGroupLabelPack = siteGroupLabelPackThm{family.Add(registry.ProofEntry{
	Name: "SiteGroupLabelPack",
	Key:  "prop_9ae9d3742a181814",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:site_tensor(A, num). ∀x:(num → B). ∀b:B. ∀y:(num → num → num).",
		Hypotheses: []string{
			"y ∈ «fibreChoices»(x, T.labels, b)",
		},
		Conclusion: "label_pack(y) ∈ site_group(R, T, x).labels(b)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		b *Expr[B],
		y *Arrow2[Nat, Nat, Nat],
		choice Fact,
	) {
		a.Show(
			"the labels at b are the packs of those choices, y's among them",
			Simp(Fwd(SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
			BySets(choice))
	}),
})}

// GroupCoeffPacking — at the packs of a choice Y(b) of T's labels over the
// indices placed at each site b, the grouped coefficient is T's at the choice
// read off in the fibres, Y(x(i), i) at the index i: the packs pass the
// grouped tensor's test, and the place num_pair(i, j) of the pack at x(i)
// holds Y(x(i), i, j).
var GroupCoeffPacking = groupCoeffPackingThm{family.Add(registry.ProofEntry{
	Name: "GroupCoeffPacking",
	Key:  "prop_4e38955669b5193e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:site_tensor(A, num). ∀x:(num → B). ∀Y:(B → num → num → num).",
		Hypotheses: []string{
			"∀b:B. Y(b) ∈ indexed_functions({i:num | x(i) = b}, λi:num. λk:num. 0, T.labels)",
		},
		Conclusion: "site_group(R, T, x).coeff(λb:B. label_pack(Y(b))) = T.coeff(λi:num. Y(x(i), i))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		Y *Expr[Fun3[B, Nat, Nat, Nat]],
		fibres Fact,
	) {
		a.Show(
			"the packs pass the grouped tensor's test, and the place "+
				"num_pair(i, j) of the pack at x(i) holds Y(x(i), i, j)",
			Simp(Fwd(SiteGroupDef), Fwd(site_tensor.SiteCoeffDef), Fwd(LabelPackEval)),
			By(fibres))
	}),
})}

// GroupNonzero — placing the indices of a nonzero tensor at sites gives a
// nonzero tensor, for a tensor whose indices outside I carry the one label
// λk. 0 and whose coefficient vanishes off its choices of labels on I, as a
// tensor on I does. A choice y where T's coefficient is not zero is a choice of
// T's labels, since off those the coefficient vanishes. At each site b the
// labels y gives the indices placed at b, with λk. 0 at the others, are a
// choice of T's labels over those indices; at their packs the grouped
// coefficient is T's at the choice read off in the fibres (GroupCoeffPacking),
// which is y.
var GroupNonzero = groupNonzeroThm{family.Add(registry.ProofEntry{
	Name: "GroupNonzero",
	Key:  "prop_3c1aadecf95e984",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀I:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x:(num → B). " +
			"∀y:(num → num → num).",
		Hypotheses: []string{
			"∀i:num. i ∉ I ⇒ T.labels(i) = {λk:num. 0}",
			"∀t:(num → num → num). t ∉ indexed_functions(I, λi:num. λk:num. 0, T.labels) ⇒ T.coeff(t) = R.zero",
			"T.coeff(y) ≠ R.zero",
		},
		Conclusion: "site_nonzero(R, site_group(R, T, x))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		I *Expr[Set[Nat]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		y *Arrow2[Nat, Nat, Nat],
		outside, offChoices, nonzero Fact,
	) {
		zero := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0")
		labelsOfT := a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("T.labels")
		labelled := a.Have(
			"y is a choice of T's labels, as T's coefficient "+
				"vanishes off those, and off I the one label is λk. 0",
			"∀i:num. y(i) ∈ T.labels(i)",
			BySets(
				nonzero,
				offChoices.At(y),
				outside,
				indexed_functions.IndexedFunctionsDef.At(I, zero, labelsOfT)))
		fibres := a.Have(
			"at each site b the labels y gives the indices placed at b, with "+
				"λk. 0 at the others, are a choice of T's labels over those indices",
			"∀b:B. «at»(x, y, b) ∈ «fibreChoices»(x, T.labels, b)",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(labelled))
		a.Do(Simp(Fwd(site_tensor.SiteNonzeroDef)))
		a.Take(a.TermAs[Fun2[B, Nat, Nat]]("«pack»(x, y)"))
		a.Show(
			"at the packs of these choices the grouped coefficient "+
				"is T's at the choice read off in the fibres, which is y",
			By(nonzero, fibres, GroupCoeffPacking.At(R, T, x, a.TermAs[Fun3[B, Nat, Nat, Nat]]("«at»(x, y)"))))
	}),
})}

// GroupNonzeroConverse — the converse of GroupNonzero: where the grouped
// tensor's coefficient at z is not zero, so is T's at the choice z unpacks
// to, the label of the index i read off z at its site x(i). The grouped
// coefficient at z is T's there where z passes the packing test, and zero
// where it fails.
var GroupNonzeroConverse = groupNonzeroConverseThm{family.Add(registry.ProofEntry{
	Name: "GroupNonzeroConverse",
	Key:  "prop_e7ffe3517c42c7c",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀T:site_tensor(A, num). ∀x:(num → B). ∀z:(B → num → num).",
		Hypotheses: []string{"site_group(R, T, x).coeff(z) ≠ R.zero"},
		Conclusion: "T.coeff(λi:num. λj:num. z(x(i), num_pair(i, j))) ≠ R.zero",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		z *Arrow2[B, Nat, Nat],
		nonzero Fact,
	) {
		a.Show(
			"the grouped coefficient at z is T's at the choice z unpacks to, or zero",
			By(nonzero, SiteGroupDef.At(R, T, x)))
	}),
})}

// GroupSiteNonzero — placing the indices of a nonzero tensor on I at sites
// gives a nonzero tensor: a tensor on I carries the one label λk. 0 off I and
// vanishes off its choices, so a coefficient where it is not zero is one
// GroupNonzero places.
var GroupSiteNonzero = groupSiteNonzeroThm{family.Add(registry.ProofEntry{
	Name: "GroupSiteNonzero",
	Key:  "prop_e0149033f1a5af3",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀I:set(num). ∀T:site_tensor(A, num). ∀x:(num → B).",
		Hypotheses: []string{"site_tensor_on(R, I, T)", "site_nonzero(R, T)"},
		Conclusion: "site_nonzero(R, site_group(R, T, x))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		I *Expr[Set[Nat]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		onI, nonzero Fact,
	) {
		y, coefficient := a.UnpackAs[Fun2[Nat, Nat, Nat]](
			a.Unfolded(nonzero, site_tensor.SiteNonzeroDef), "y")
		a.Show(
			"placing the indices keeps the nonzero coefficient at y",
			By(
				onI,
				coefficient,
				GroupNonzero.At(R, I, T, x, y),
				At(site_tensor.OnOutside, R, I, T),
				At(site_tensor.OnOffChoiceZero, R, I, T)))
	}),
})}

// GroupSiteNonzeroConverse — a tensor whose indices placed at sites give a
// nonzero tensor is nonzero: at a nonzero grouped coefficient z, T's
// coefficient at the choice z unpacks to is not zero (GroupNonzeroConverse).
var GroupSiteNonzeroConverse = groupSiteNonzeroConverseThm{family.Add(registry.ProofEntry{
	Name: "GroupSiteNonzeroConverse",
	Key:  "prop_9b5ab138dcafebd7",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀T:site_tensor(A, num). ∀x:(num → B).",
		Hypotheses: []string{"site_nonzero(R, site_group(R, T, x))"},
		Conclusion: "site_nonzero(R, T)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		nonzero Fact,
	) {
		z, coefficient := a.UnpackAs[Fun2[B, Nat, Nat]](
			a.Unfolded(nonzero, site_tensor.SiteNonzeroDef), "z")
		a.Do(Unfold(site_tensor.SiteNonzeroDef))
		a.Take(a.TermAs[Fun2[Nat, Nat, Nat]]("λi j:num. z(x(i), num_pair(i, j))"))
		a.Show(
			"T's coefficient at the choice z unpacks to is not zero",
			By(coefficient, GroupNonzeroConverse.At(R, T, x, z)))
	}),
})}

// SameZeroGroupNonzero — two rings with the same zero give the same test for a nonzero tensor
// and the same placing of a tensor's indices at sites: of the ring, each reads its zero alone.
var SameZeroGroupNonzero = sameZeroGroupNonzeroThm{family.Add(registry.ProofEntry{
	Name: "SameZeroGroupNonzero",
	Key:  "prop_8b6c81a71578f61d",
	Build: family.Theorem(Statement{
		Binders:    "∀R Q:ring_ops(A).",
		Hypotheses: []string{"R.zero = Q.zero"},
		Conclusion: "(∀T:site_tensor(A, D). site_nonzero(R, T) ⇔ site_nonzero(Q, T)) ∧ " +
			"(∀T:site_tensor(A, num). ∀x:(num → B). site_group(R, T, x) = site_group(Q, T, x))",
	}, func(a *Argument, R, Q *Expr[RingOps[A]], sameZero Fact) {
		a.Show(
			"the nonzero test and the grouped coefficient off the packed choices read the zero alone",
			Simp(Fwd(site_tensor.SiteNonzeroDef), Fwd(SiteGroupDef), Fwd(sameZero)),
			Basic())
	}),
})}

// GroupSum — placing indices at sites is additive: the sum of two tensors
// with the same labels, its indices placed at sites, is the sum of the two
// grouped tensors. The sum has T's labels, so it groups to T's grouped
// labels. At a choice z of packed labels the grouped coefficients of T, of U
// and of their sum test one condition, whether z packs a choice of the labels
// at every site, since the test reads only the labels: where z passes it, both
// sides are T's coefficient plus U's at the choice z unpacks to; where it
// fails, the left side is zero and the right side zero plus zero.
var GroupSum = groupSumThm{family.Add(registry.ProofEntry{
	Name: "GroupSum",
	Key:  "prop_d78afd80c55d0c1c",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀T U:site_tensor(A, num). ∀x:(num → B).",
		Hypotheses: []string{
			"T.labels = U.labels",
		},
		Conclusion: "site_group(R, site_sum(R, T, U), x) = " +
			"site_sum(R, site_group(R, T, x), site_group(R, U, x))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T, U *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		sameLabels Fact,
	) {
		coefficients := a.Have(
			"the grouped coefficients of the sum are the sums of the grouped coefficients",
			"site_group(R, site_sum(R, T, U), x).coeff = "+
				"fun_add(site_group(R, T, x).coeff, site_group(R, U, x).coeff)",
			Derive(func(a *Argument) {
				a.Do(Funext())
				a.FixAs[Fun2[B, Nat, Nat]]("z")
				a.Do(
					Simp(
						Fwd(site_tensor.SiteSumDef),
						Fwd(SiteGroupDef),
						Fwd(site_tensor.SiteCoeffDef),
						Fwd(function_module.FunAddDef)),
					sameLabels.RwRev())
				a.Cases(a.Term(
					"∀b:B. ∃y:(num → num → num). y ∈ «fibreChoices»(x, T.labels, b) ∧ z(b) = label_pack(y)"))
				a.When(
					"z packs a choice of T's labels at every site",
					func(b *Argument, packs Fact) {
						b.Show(
							"both sides are T's coefficient plus U's at the choice z unpacks to",
							By(packs))
					})
				a.Otherwise(
					"at some site z packs no choice of T's labels",
					func(b *Argument, fails Fact) {
						zero := b.MemberOf[on.R](b.TermAs[A]("R.zero"), comm_ring.ZeroIn.Read(R))
						b.Show(
							"the left side is zero, the right side zero plus zero",
							By(fails, comm_monoid.LeftIdentityOn.Read(comm_ring.AddMonoidOn.Read(R)).At(zero)))
					})
			}))
		a.Show(
			"the sum has T's labels, so it groups to T's grouped "+
				"labels, and its grouped coefficients are the sums",
			By(coefficients, site_tensor.SiteSumDef, site_tensor.SiteTensorData.Ext))
	}),
})}

// GroupScaling — placing indices at sites commutes with scaling: T scaled by
// c, its indices placed at sites, is the placed T scaled by c. Scaling keeps
// the labels, so both sides have the placed T's labels and test one condition
// at a choice z of packed labels, whether z packs a choice of T's labels at
// every site: where z passes it, both coefficients are c times T's at the
// choice z unpacks to; where it fails, the left one is zero and the right one
// c times zero.
var GroupScaling = groupScalingThm{family.Add(registry.ProofEntry{
	Name: "GroupScaling",
	Key:  "prop_bce61e7008c47c3b",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀T:site_tensor(A, num). ∀x:(num → B). ∀c:A.",
		Hypotheses: []string{"c ∈ R.carrier"},
		Conclusion: "site_group(R, site_scale(R, c, T), x) = site_scale(R, c, site_group(R, T, x))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		c *Member[A, on.R],
	) {
		a.Do(
			Simp(
				Fwd(site_tensor.SiteScaleDef),
				Fwd(SiteGroupDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)),
			Congr(),
			Funext())
		a.FixAs[Fun2[B, Nat, Nat]]("z")
		a.Cases(a.Term(
			"∀b:B. ∃y:(num → num → num). y ∈ «fibreChoices»(x, T.labels, b) ∧ z(b) = label_pack(y)"))
		a.When(
			"z packs a choice of T's labels at every site",
			func(b *Argument, packs Fact) {
				b.Show(
					"both coefficients are c times T's at the choice z unpacks to",
					By(packs))
			})
		a.Otherwise(
			"at some site z packs no choice of T's labels",
			func(b *Argument, fails Fact) {
				b.Show(
					"the left coefficient is zero, the right one c times zero",
					By(fails, c, comm_ring.MulRightZeroOn.Read(R)))
			})
	}),
})}

// GroupCongruence — where a tensor whose indices outside I carry the one label
// λk. 0 is placed depends only on the places of the indices in I: λk. 0 is
// also the label a choice takes at an index not placed at its site, so over
// the indices placed at a site only those of I matter; x and y place the same
// indices of I at every site, so they offer the same choices there, and the
// grouped labels and the packing test agree. Where the test passes, the
// choice z packs at a site carries λk. 0 at every index outside I, so z holds
// 0 at the places of such an index: z unpacks alike under x and y, at an
// index of I because x and y agree there and off I because both read 0. Where
// the test fails, both coefficients are zero.
var GroupCongruence = groupCongruenceThm{family.Add(registry.ProofEntry{
	Name: "GroupCongruence",
	Key:  "prop_9a1882affba17d66",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀T:site_tensor(A, num). ∀x y:(num → B).",
		Hypotheses: []string{
			"∀i:num. i ∉ I ⇒ T.labels(i) = {λk:num. 0}",
			"∀i:num. i ∈ I ⇒ x(i) = y(i)",
		},
		Conclusion: "site_group(R, T, x) = site_group(R, T, y)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		I *Expr[Set[Nat]],
		T *Expr[SiteTensor[A, Nat]],
		x, y *Arrow[Nat, B],
		outside, agree Fact,
	) {
		zero := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0")
		labelsOfT := a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("T.labels")
		fibres := a.Have(
			"over the indices a placement puts at a site only those of I matter: "+
				"off I T's one label is λk. 0, the label a choice takes anyway",
			"∀p:(num → B). ∀b:B. "+
				"    «fibreChoices»(p, T.labels, b) = "+
				"    indexed_functions(I ∩ {i:num | p(i) = b}, λi:num. λk:num. 0, T.labels)",
			Derive(func(a *Argument) {
				a.FixAs[Fun[Nat, B]]()
				a.FixAs[B]()
				a.Show(
					"an index placed at b outside I has the one label λk. 0",
					BySets(
						outside,
						At(
							indexed_functions.IndexedFunctionsSingletonFactors,
							a.TermAs[Set[Nat]]("I ∩ {i:num | p(i) = b}"),
							a.TermAs[Set[Nat]]("{i:num | p(i) = b}"),
							zero,
							labelsOfT)))
			}))
		choices := a.Have(
			"x and y offer the same choices at every site",
			"∀b:B. «fibreChoices»(x, T.labels, b) = «fibreChoices»(y, T.labels, b)",
			Derive(func(a *Argument) {
				b := a.FixAs[B]()
				parts := a.Have(
					"x and y place the same indices of I at b",
					"I ∩ {i:num | x(i) = b} = I ∩ {i:num | y(i) = b}",
					BySets(agree))
				a.Show(
					"both are the choices over those indices",
					By(fibres.At(x, b), fibres.At(y, b), parts))
			}))
		offI := a.Have(
			"a choice at a site is λk. 0 at every index outside I: that is "+
				"T's one label there, and the label a choice takes off the site",
			"∀b:B. ∀w:(num → num → num). ∀i:num. w ∈ «fibreChoices»(y, T.labels, b) ∧ i ∉ I ⇒ w(i) = λk:num. 0",
			Derive(func(a *Argument) {
				a.FixAs[B]()
				a.FixAs[Fun2[Nat, Nat, Nat]]()
				i := a.FixAs[Nat]()
				chosen := a.Assume()
				a.Show(
					"either i is placed at b and w(i) is T's one label there, or w(i) is λk. 0",
					BySets(
						chosen,
						outside.At(i),
						At(
							indexed_functions.IndexedFunctionsDef, a.TermAs[Set[Nat]]("{i:num | y(i) = b}"), zero, labelsOfT)))
			}))
		coefficients := a.Have(
			"the grouped coefficients agree",
			"site_group(R, T, x).coeff = site_group(R, T, y).coeff",
			Derive(func(a *Argument) {
				a.Do(Funext())
				a.FixAs[Fun2[B, Nat, Nat]]("z")
				a.Do(Simp(Fwd(SiteGroupDef), Fwd(site_tensor.SiteCoeffDef), Fwd(choices)))
				a.Cases(
					a.Term("∀b:B. ∃w:(num → num → num). w ∈ «fibreChoices»(y, T.labels, b) ∧ z(b) = label_pack(w)"))
				a.When(
					"z packs a choice of T's labels at every site",
					func(b *Argument, packs Fact) {
						zeros := b.Have(
							"z holds 0 at the place num_pair(i, j) of an index "+
								"i outside I, where the choice it packs carries λk. 0",
							"∀b:B. ∀i j:num. i ∉ I ⇒ z(b, num_pair(i, j)) = 0",
							By(packs, offI, LabelPackEval))
						unpacked := b.Have(
							"z unpacks alike under x and y: x and y agree on I, and off I both read 0",
							"(λi:num. λj:num. z(x(i), num_pair(i, j))) = (λi:num. λj:num. z(y(i), num_pair(i, j)))",
							By(zeros, agree))
						b.Show(
							"both coefficients are T's at that one unpacked choice",
							By(unpacked))
					})
				a.Otherwise(
					"at some site z packs no choice of T's labels",
					func(b *Argument, fails Fact) {
						b.Show(
							"both coefficients are zero",
							By(fails))
					})
			}))
		a.Show(
			"the grouped labels read x only through its choices, and the coefficients agree",
			By(choices, coefficients, site_tensor.SiteTensorData.Ext))
	}),
})}

// GroupCoeffUnpacked — a nonzero coefficient of a tensor with its legs grouped at sites sits at
// the pack of a choice of the tensor's labels: at each site b, u(b) packs a choice of labels of
// the legs placed at b, zero at the others, so reading u at the places of each leg unpacks it to
// a choice whose pack is u again, and the grouped coefficient is the tensor's there.
var GroupCoeffUnpacked = groupCoeffUnpackedThm{family.Add(registry.ProofEntry{
	Name: "GroupCoeffUnpacked",
	Key:  "prop_295e188987923a8c",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀T:site_tensor(A, num). ∀x:(num → B). ∀u:(B → num → num).",
		Hypotheses: []string{"site_group(R, T, x).coeff(u) ≠ R.zero"},
		Conclusion: "u = «pack»(x, «unpacked») ∧ site_group(R, T, x).coeff(u) = T.coeff(«unpacked»)",
		Abbrev: Abbrev{
			{Name: "unpacked", Text: "λi:num. λj:num. u(x(i), num_pair(i, j))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		u *Arrow2[B, Nat, Nat],
		nonzero Fact,
	) {
		packed := a.Have(
			"at each site b, u(b) packs a choice of T's labels over the legs placed at b",
			"∀b:B. ∃y:num → num → num. y ∈ «fibreChoices»(x, T.labels, b) ∧ u(b) = label_pack(y)",
			By(a.Simplified(
				nonzero,
				Fwd(SiteGroupDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(site_tensor.SiteLabelsDef))))
		a.Show(
			"so u is the pack of what it places at the legs, and the coefficient is T's there",
			SplitConjAll(
				Case(
					"u is the pack of the choice it unpacks to",
					Funext(),
					Derive(func(b *Argument) {
						site := b.FixAs[B]("b")
						b.FixAs[Nat]("k")
						_, choice := b.ObtainAs[Fun2[Nat, Nat, Nat]](
							"the choice y that u(b) packs",
							"∃y:num → num → num. y ∈ «fibreChoices»(x, T.labels, b) ∧ u(b) = label_pack(y)",
							By(packed.At(site)))
						off := b.Have(
							"y is the empty label at the legs placed elsewhere",
							"∀i:num. x(i) ≠ b ⇒ y(i) = (λk:num. 0)",
							BySets(b.Simplified(choice, Fwd(indexed_functions.IndexedFunctionsDef))))
						unpacked := b.Have(
							"reading u(b) at the places of the legs at b gives y back",
							"∀i j:num. «at»(x, «unpacked», b, i, j) = y(i, j)",
							By(off, choice, LabelPackEval))
						b.Show(
							"so u(b) is the pack of the unpacked choice",
							By(unpacked, choice))
					})),
				Case(
					"the grouped coefficient at a pack is T's at what it packs",
					By(packed, SiteGroupDef, site_tensor.SiteCoeffDef))))
	}),
})}
