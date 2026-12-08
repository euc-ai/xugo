// direct_sums.go — the laws of the direct sum: T sits in it as the block of
// choices tagged 0 and U as the block tagged 1, a choice mixing the two tags
// has coefficient zero, and the sum of two tensors with the same labels is a
// restriction of their direct sum.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// TaggedLabelsApart — a label tagged 0 is never a label tagged 1: the two
// tags differ at their first place, which holds 0 in one and 1 in the
// other, and a pair of labels determines its first label.
var TaggedLabelsApart = taggedLabelsApartThm{family.Add(registry.ProofEntry{
	Name: "TaggedLabelsApart",
	Key:  "prop_2236666bd9245921",
	Build: family.Theorem("∀u v:(num → num). "+
		"    label_pair(number_label(0), u) ≠ label_pair(number_label(1), v)",
		func(a *Argument, u, v *Arrow[Nat, Nat]) {
			zero, one := a.TermAs[Nat]("0"), a.TermAs[Nat]("1")
			tags := a.Have(
				"the two tags differ at their first place, 0 against 1",
				"number_label(0) ≠ number_label(1)",
				ByArith(NumberLabelDef.At(zero, zero), NumberLabelDef.At(one, zero)))
			a.Show(
				"a pair of labels determines its first label",
				By(
					tags,
					At(
						LabelPairInjective,
						a.TermAs[Fun[Nat, Nat]]("number_label(0)"),
						u,
						a.TermAs[Fun[Nat, Nat]]("number_label(1)"),
						v)))
		}),
})}

// taggedChoice — a choice w of the labels X over J, its label at each site of J
// paired after the tag t and λk. 0 elsewhere: at each site of J it carries a
// label of X paired after t, and its odd halves read w back, w being λk. 0 off
// J too. The two blocks of a direct sum are this choice at the tags 0 and 1.
var taggedChoice = taggedChoiceThm{family.Add(registry.ProofEntry{
	Name: "taggedChoice",
	Key:  "prop_5fe0695c40bb9168",
	Build: family.Theorem(Statement{
		Binders:    "∀J:set(B). ∀X:(B → set(num → num)). ∀t:(num → num). ∀w:(B → num → num).",
		Hypotheses: []string{"w ∈ indexed_functions(J, λs:B. λk:num. 0, X)"},
		Conclusion: "(∀s:B. s ∈ J ⇒ ∃u:(num → num). u ∈ X(s) ∧ «tagged»(s) = label_pair(t, u)) ∧ " +
			"(λs:B. λk:num. «tagged»(s)(2 * k + 1)) = w",
		Abbrev: Abbrev{
			{Name: "tagged", Text: "λs:B. COND(s ∈ J, label_pair(t, w(s)), λk:num. 0)"},
		},
	}, func(
		a *Argument,
		J *Expr[Set[B]],
		X *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
		t *Arrow[Nat, Nat],
		w *Arrow[B, Fun[Nat, Nat]],
		choice Fact,
	) {
		a.Show(
			"the tagged choice pairs t with w's labels on J, and its odd halves are w",
			SplitConj(
				Case(
					"at each site s of J the tagged choice is w(s), a label of X there, paired after t",
					By(choice, indexed_functions.IndexedFunctionsCoordinate)),
				Case(
					"its odd halves read w back: w's label at a site of J, and λk. 0 off J, where w is λk. 0 too",
					Funext(),
					By(choice, indexed_functions.IndexedFunctionsInactive, LabelPairEval))))
	}),
})}

// DirectSumFirstBlock — T sits in the direct sum as the block tagged 0: a
// choice w of T's labels on J, tagged 0 at every site of J and λk. 0
// elsewhere, is a choice of the direct sum's labels, and the direct sum's
// coefficient there is T's at w. The tagged choice carries at each site s of
// J the label w(s) of T tagged 0 (taggedChoice), so it passes the coefficient's
// first test, and its odd halves read w back.
var DirectSumFirstBlock = directSumFirstBlockThm{family.Add(registry.ProofEntry{
	Name: "DirectSumFirstBlock",
	Key:  "prop_a2a4bac871cf5bee",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀w:(B → num → num).",
		Hypotheses: []string{
			"w ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)",
		},
		Conclusion: "«tagged» ∈ " +
			"indexed_functions(J, λs:B. λk:num. 0, site_direct_sum(R, J, T, U).labels) ∧ " +
			"site_direct_sum(R, J, T, U).coeff(«tagged») = T.coeff(w)",
		Abbrev: Abbrev{
			{Name: "tagged", Text: "λs:B. COND(s ∈ J, label_pair(number_label(0), w(s)), λk:num. 0)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		w *Arrow[B, Fun[Nat, Nat]],
		choice Fact,
	) {
		tagged := a.Conjuncts(
			GroupPremises(
				choice,
				At(
					taggedChoice,
					J,
					a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("T.labels"),
					a.TermAs[Fun[Nat, Nat]]("number_label(0)"),
					w)),
			"at each site s of J the tagged choice is w(s), a label of T, tagged 0",
			"and its odd halves read w back")
		a.Show(
			"the tagged choice is a choice of the direct sum's "+
				"labels, where the coefficient is T's at its odd halves",
			SplitConj(
				Case(
					"it is λk. 0 off J and a label of the direct sum at each site of J",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef), Fwd(SiteDirectSumDef)),
					CondRewrite(),
					BySets(tagged[0])),
				Case(
					"it passes the coefficient's first test, so the coefficient is T's at w",
					Simp(Fwd(SiteDirectSumDef)),
					By(tagged[0], tagged[1]))))
	}),
})}

// DirectSumSecondBlock — U sits in the direct sum as the block tagged 1, on a
// nonempty set of sites: a choice w of U's labels on J, tagged 1 at every
// site of J and λk. 0 elsewhere, is a choice of the direct sum's labels, and
// the direct sum's coefficient there is U's at w. The tagged choice passes
// the second test as the first block's passes the first; it fails the first
// test at any site of J, where it carries a label tagged 1, and J has one.
var DirectSumSecondBlock = directSumSecondBlockThm{family.Add(registry.ProofEntry{
	Name: "DirectSumSecondBlock",
	Key:  "prop_a73d7fef4112b0c2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀w:(B → num → num).",
		Hypotheses: []string{
			"J ≠ ∅",
			"w ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)",
		},
		Conclusion: "«tagged» ∈ " +
			"indexed_functions(J, λs:B. λk:num. 0, site_direct_sum(R, J, T, U).labels) ∧ " +
			"site_direct_sum(R, J, T, U).coeff(«tagged») = U.coeff(w)",
		Abbrev: Abbrev{
			{Name: "tagged", Text: "λs:B. COND(s ∈ J, label_pair(number_label(1), w(s)), λk:num. 0)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		w *Arrow[B, Fun[Nat, Nat]],
		nonempty, choice Fact,
	) {
		tagged := a.Conjuncts(
			GroupPremises(
				choice,
				At(
					taggedChoice,
					J,
					a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("U.labels"),
					a.TermAs[Fun[Nat, Nat]]("number_label(1)"),
					w)),
			"at each site s of J the tagged choice is w(s), a label of U, tagged 1",
			"and its odd halves read w back")
		_, inJ := a.ObtainAs[B](
			"J has a site t",
			"∃t:B. t ∈ J",
			By(nonempty, set_basic.MemberNotEmpty))
		notFirst := a.Have(
			"the tagged choice fails the first test at t, where it carries a label tagged 1",
			"¬(∀s:B. "+
				"        s ∈ J ⇒ "+
				"        ∃u:(num → num). "+
				"            u ∈ T.labels(s) ∧ "+
				"            COND(s ∈ J, label_pair(number_label(1), w(s)), λk:num. 0) = "+
				"            label_pair(number_label(0), u))",
			By(inJ, TaggedLabelsApart))
		a.Show(
			"the tagged choice is a choice of the direct sum's "+
				"labels, where the coefficient is U's at its odd halves",
			SplitConj(
				Case(
					"it is λk. 0 off J and a label of the direct sum at each site of J",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef), Fwd(SiteDirectSumDef)),
					CondRewrite(),
					BySets(tagged[0])),
				Case(
					"it fails the first test and passes the second, so the coefficient is U's at w",
					Simp(Fwd(SiteDirectSumDef)),
					By(notFirst, tagged[0], tagged[1]))))
	}),
})}

// DirectSumMixedVanishes — the direct sum has coefficient zero at a choice
// that tags one site of J with 0 and another with 1. The site tagged 1
// fails the first test, which asks for the tag 0 at every site of J, and
// the site tagged 0 fails the second.
var DirectSumMixedVanishes = directSumMixedVanishesThm{family.Add(registry.ProofEntry{
	Name: "DirectSumMixedVanishes",
	Key:  "prop_7eae0e877b8b2cac",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀z:(B → num → num). " +
			"∀a b:B. " +
			"∀p q:(num → num).",
		Hypotheses: []string{
			"a ∈ J",
			"b ∈ J",
			"z(a) = label_pair(number_label(0), p)",
			"z(b) = label_pair(number_label(1), q)",
		},
		Conclusion: "site_direct_sum(R, J, T, U).coeff(z) = R.zero",
	}, func(
		arg *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		z *Arrow[B, Fun[Nat, Nat]],
		a, b *Expr[B],
		p, q *Arrow[Nat, Nat],
		aIn, bIn, firstTag, secondTag Fact,
	) {
		notFirst := arg.Have(
			"z fails the first test at b, where it carries a label tagged 1",
			"¬(∀s:B. s ∈ J ⇒ ∃u:(num → num). u ∈ T.labels(s) ∧ z(s) = label_pair(number_label(0), u))",
			By(secondTag, bIn, TaggedLabelsApart))
		notSecond := arg.Have(
			"and the second test at a, where it carries a label tagged 0",
			"¬(∀s:B. s ∈ J ⇒ ∃v:(num → num). v ∈ U.labels(s) ∧ z(s) = label_pair(number_label(1), v))",
			By(firstTag, aIn, TaggedLabelsApart))
		arg.Show(
			"both tests fail, so the coefficient is zero",
			Simp(Fwd(SiteDirectSumDef)),
			By(notFirst, notSecond))
	}),
})}

// SumBelowDirectSum — the sum of two tensors on a nonempty set of sites J
// with the same labels is a restriction of their direct sum on J. At each
// site of J the matrix «forget» sends both taggings of a label to the label
// itself (RestrictionByMatricesEverySite). At a choice y of T's labels the
// formula's term at a choice z of the direct sum's labels is the weight of
// z, one when every site of J carries one of the two taggings of y and zero
// otherwise, times the direct sum's coefficient at z. That term is T's
// coefficient at y when z tags y with 0 throughout, U's when it tags y with
// 1 throughout (DirectSumFirstBlock, DirectSumSecondBlock; the two differ, J
// being nonempty), and zero at every other z: such a z either mixes the two
// tags (DirectSumMixedVanishes) or carries neither tagging at some site,
// where its weight has a zero factor. So the formula sums to T's coefficient
// plus U's, the sum's coefficient.
var SumBelowDirectSum = sumBelowDirectSumThm{family.Add(registry.ProofEntry{
	Name: "SumBelowDirectSum",
	Key:  "prop_6d555152a124e5b8",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"T.labels = U.labels",
			"J ≠ ∅",
		},
		Conclusion: "site_restriction(R, J, site_sum(R, T, U), site_direct_sum(R, J, T, U))",
		Abbrev: Abbrev{
			{Name: "forget", Text: "λs:B. λv:(num → num). λu:(num → num). " +
				"    COND(u = label_pair(number_label(0), v) ∨ u = label_pair(number_label(1), v), R.one, R.zero)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		twoPoints := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀S:set(C). ∀a b:C. ∀F:(C → A).",
			Hypotheses: []string{
				"finite(S)",
				"a ∈ S",
				"b ∈ S",
				"a ≠ b",
				"∀x:C. x ∈ S ⇒ F(x) ∈ R.carrier",
				"∀x:C. x ∈ S ∧ x ≠ a ∧ x ≠ b ⇒ F(x) = R.zero",
			},
			Conclusion: "module_sum(R.add, R.zero, S, F) = F(a) + F(b)",
		}, func(
			arg *Argument,
			R comm_ring.CommRingFact[on.R],
			S *Expr[Set[C]],
			a, b *Expr[C],
			F *Arrow[C, A],
			finiteS, aIn, bIn, apart, inCarrier, vanish Fact,
		) {
			sums := comm_ring.AddMonoidOn.Read(R)
			pair, single := arg.TermAs[Set[C]]("{a, b}"), arg.TermAs[Set[C]]("{b}")
			arg.Show(
				"sum over {a, b}, split off a, and read the one term left",
				CalcEq(
					Leg(
						arg.TermAs[A]("module_sum(R.add, R.zero, {a, b}, F)"),
						"the terms off a and b vanish",
						By(
							finiteS,
							aIn,
							bIn,
							inCarrier,
							vanish,
							set_basic.InSing,
							set_basic.InInsert,
							set_basic.SubsetDef,
							finite_sum.ModuleSumSupport.Read(sums).At(S, pair, F))),
					Leg(
						arg.TermAs[A]("F(a) + module_sum(R.add, R.zero, {b}, F)"),
						"a is not b, so its term splits off the sum over {a, b}",
						By(
							aIn,
							bIn,
							apart,
							inCarrier,
							set_basic.InSing,
							finite_set.FiniteSing,
							finite_sum.ModuleSumInsert.Read(sums).At(single, a, F))),
					FinalLeg(
						"and the sum over {b} is F(b)",
						By(
							bIn,
							inCarrier,
							set_basic.InSing,
							set_order.SubsetRefl.At(single),
							finite_sum.ModuleSumSingle.Read(sums).At(single, b, F)))))
		})
		coefficients := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"site_tensor_on(R, J, U)",
				"T.labels = U.labels",
				"J ≠ ∅",
				"y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)",
			},
			Conclusion: "T.coeff(y) + U.coeff(y) = module_sum(R.add, R.zero, «choices», «term»)",
			Abbrev: Abbrev{
				{Name: "choices", Text: "indexed_functions(J, " +
					"    λs:B. λk:num. 0, " +
					"    site_direct_sum(R, J, T, U).labels)"},
				{Name: "weight", Text: "λz:(B → num → num). " +
					"    module_sum(R.mul, " +
					"        R.one, " +
					"        J, " +
					"        λs:B. " +
					"            COND(z(s) = label_pair(number_label(0), y(s)) ∨ " +
					"                z(s) = label_pair(number_label(1), y(s)), " +
					"                R.one, " +
					"                R.zero))"},
				{Name: "term", Text: "λz:(B → num → num). «weight»(z) * site_direct_sum(R, J, T, U).coeff(z)"},
				{Name: "first", Text: "λs:B. COND(s ∈ J, label_pair(number_label(0), y(s)), λk:num. 0)"},
				{Name: "second", Text: "λs:B. COND(s ∈ J, label_pair(number_label(1), y(s)), λk:num. 0)"},
			},
		}, func(
			arg *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			y *Arrow[B, Fun[Nat, Nat]],
			onT, onU, sameLabels, nonempty, isChoice Fact,
		) {
			ring := arg.TermAs[RingOps[A]]("R") // the ring_ops term R, for the members bound at ring_ops
			products := comm_ring.MulMonoidOn.Read(R)
			finiteJ := OnFinite.Read(onT)
			isChoiceU := arg.Have(
				"y is a choice of U's labels too, U having T's labels",
				"y ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)",
				By(Normalized, isChoice, sameLabels))
			first := arg.Conjuncts(
				GroupPremises(isChoice, At(DirectSumFirstBlock, ring, J, T, U, y)),
				"y tagged 0 on J is a choice of the direct sum's labels",
				"where the direct sum's coefficient is T's at y")
			second := arg.Conjuncts(
				GroupPremises(nonempty, isChoiceU, At(DirectSumSecondBlock, ring, J, T, U, y)),
				"y tagged 1 on J is a choice of the direct sum's labels",
				"where the direct sum's coefficient is U's at y")
			directSum := arg.Have(
				"the direct sum is a tensor on J",
				"site_tensor_on(R, J, site_direct_sum(R, J, T, U))",
				By(onT, onU, Read(DirectSumOn, R)))
			finiteLabels := OnLabelsFinite.Read(directSum)
			finiteChoices := arg.Have(
				"so it has finitely many choices of labels on J",
				"finite(«choices»)",
				By(finiteJ, finiteLabels, indexed_functions.IndexedFunctionsFinite))
			coefficients := arg.Have(
				"so every coefficient of the direct sum lies in the carrier",
				"∀w:(B → num → num). site_direct_sum(R, J, T, U).coeff(w) ∈ R.carrier",
				By(directSum, OnCoeffIn.Read(R)))
			weights := arg.Have(
				"both taggings of y have weight one: at every site of J the entry is one",
				"«weight»(«first») = R.one ∧ «weight»(«second») = R.one",
				By(finiteJ, finite_sum.ModuleSumIdentity.Read(products)))
			atFirst := arg.Have(
				"at y tagged 0 the term is T's coefficient at y",
				"«term»(«first») = T.coeff(y)",
				By(
					isChoice,
					weights,
					first[0],
					first[1],
					OnChoiceCoeff.Read(onT).At(y),
					comm_monoid.LeftIdentityOn.Read(products)))
			atSecond := arg.Have(
				"at y tagged 1 the term is U's coefficient at y",
				"«term»(«second») = U.coeff(y)",
				By(
					nonempty,
					isChoiceU,
					weights,
					second[0],
					second[1],
					OnChoiceCoeff.Read(onU).At(y),
					comm_monoid.LeftIdentityOn.Read(products)))
			site, siteIn := arg.ObtainAs[B](
				"J has a site a",
				"∃a:B. a ∈ J",
				By(nonempty, set_basic.MemberNotEmpty))
			apart := arg.Have(
				"the two taggings differ at a, as the tags do",
				"«first» ≠ «second»",
				By(siteIn, At(TaggedLabelsApart, y.Apply(site), y.Apply(site))))
			inCarrier := arg.Have(
				"every term lies in the carrier: a finite product of entries times a coefficient",
				"∀z:(B → num → num). z ∈ «choices» ⇒ «term»(z) ∈ R.carrier",
				By(
					finiteJ,
					coefficients,
					comm_ring.OneIn.Read(R),
					comm_ring.ZeroIn.Read(R),
					comm_ring.MulIn.Read(R),
					finite_sum.ModuleSumIn.Read(products)))
			labels := arg.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("site_direct_sum(R, J, T, U).labels")
			zeroLabel := arg.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. λk:num. 0")
			vanish := arg.Have(
				"off the two taggings of y every term vanishes",
				"∀z:(B → num → num). z ∈ «choices» ∧ z ≠ «first» ∧ z ≠ «second» ⇒ «term»(z) = R.zero",
				Derive(func(d *Argument) {
					z := d.FixAs[Fun[B, Fun[Nat, Nat]]]("z")
					given := d.Conjuncts(
						d.Assume(),
						"z is a choice of the direct sum's labels",
						"other than y tagged 0",
						"and other than y tagged 1")
					d.Cases(d.Term("∀s:B. " +
						"    s ∈ J ⇒ z(s) = label_pair(number_label(0), y(s)) ∨ z(s) = label_pair(number_label(1), y(s))"))
					d.When(
						"every site of J carries a tagging of y: z, being neither tagging throughout, mixes the two tags",
						func(e *Argument, tagged Fact) {
							siteB, notFirst := e.ObtainAs[B](
								"z is not y tagged 0, so at some site b of J it does not carry y's label tagged 0",
								"∃b:B. b ∈ J ∧ z(b) ≠ label_pair(number_label(0), y(b))",
								By(
									given[1],
									given[0],
									first[0],
									indexed_functions.IndexedFunctionsExtensional.At(
										J,
										zeroLabel,
										labels,
										z,
										e.TermAs[Fun[B, Fun[Nat, Nat]]]("«first»"))))
							siteC, notSecond := e.ObtainAs[B](
								"nor is it y tagged 1, so at some site c of J it does not carry y's label tagged 1",
								"∃c:B. c ∈ J ∧ z(c) ≠ label_pair(number_label(1), y(c))",
								By(
									given[2],
									given[0],
									second[0],
									indexed_functions.IndexedFunctionsExtensional.At(
										J,
										zeroLabel,
										labels,
										z,
										e.TermAs[Fun[B, Fun[Nat, Nat]]]("«second»"))))
							mixed := e.Have(
								"so z carries y's label tagged 1 at b and tagged 0 "+
									"at c, a mixed choice, where the coefficient is zero",
								"site_direct_sum(R, J, T, U).coeff(z) = R.zero",
								By(
									notFirst,
									notSecond,
									tagged.At(siteB),
									tagged.At(siteC),
									At(DirectSumMixedVanishes, ring, J, T, U, z, siteC, siteB, y.Apply(siteC), y.Apply(siteB))))
							weight := e.Have(
								"and the weight of z, a finite product of entries, lies in the carrier",
								"«weight»(z) ∈ R.carrier",
								By(
									finiteJ,
									comm_ring.OneIn.Read(R),
									comm_ring.ZeroIn.Read(R),
									finite_sum.ModuleSumIn.Read(products)))
							e.Show(
								"a carrier element times zero",
								ByArith(R, weight, mixed))
						})
					d.Otherwise(
						"some site of J carries neither tagging of y: the weight of z has a zero factor there",
						func(e *Argument, untagged Fact) {
							siteB, neither := e.ObtainAs[B](
								"a site b of J carrying neither tagging of y",
								"∃b:B. b ∈ J ∧ z(b) ≠ label_pair(number_label(0), y(b)) ∧ z(b) ≠ label_pair(number_label(1), y(b))",
								By(untagged))
							zeroWeight := e.Have(
								"the entry at b is zero, so the weight of z is zero",
								"«weight»(z) = R.zero",
								By(
									finiteJ,
									neither,
									comm_ring.OneIn.Read(R),
									comm_ring.ZeroIn.Read(R),
									comm_ring.MulLeftZeroOn.Read(R),
									finite_sum.ModuleSumAbsorbing.Read(products).At(
										J,
										siteB,
										e.TermAs[A]("R.zero"),
										e.TermAs[Fun[B, A]]("λi:B. "+
											"    COND(z(i) = label_pair(number_label(0), y(i)) ∨ z(i) = label_pair(number_label(1), y(i)), "+
											"        R.one, "+
											"        R.zero)"))))
							e.Show(
								"zero times a carrier element",
								ByArith(R, zeroWeight, coefficients.At(z)))
						})
				}))
			term, _ := arg.LetAs[Fun[Fun[B, Fun[Nat, Nat]], A]]("τ", "«term»")
			arg.Show(
				"the sum is supported on the two taggings of y, where its terms are T's and U's coefficients at y",
				By(
					finiteChoices,
					first[0],
					second[0],
					apart,
					inCarrier,
					vanish,
					atFirst,
					atSecond,
					Read(twoPoints, R).At(
						arg.TermAs[Set[Fun[B, Fun[Nat, Nat]]]]("«choices»"),
						arg.TermAs[Fun[B, Fun[Nat, Nat]]]("«first»"),
						arg.TermAs[Fun[B, Fun[Nat, Nat]]]("«second»"),
						term)))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			onT, onU, sameLabels, nonempty Fact,
		) {
			sumOn := arg.Have(
				"the sum is a tensor on J: T's labels, and coefficients "+
					"that are sums of two carrier elements, zero where both are",
				"site_tensor_on(R, J, site_sum(R, T, U))",
				Simp(Fwd(SiteSumDef), Fwd(SiteTensorOnDef), Fwd(function_module.FunAddDef)),
				By(
					arg.Unfolded(onT, SiteTensorOnDef),
					sameLabels,
					OnChoiceCoeff.Read(onU),
					OnOffChoiceZero.Read(onU),
					comm_ring.AddIn.Read(R),
					comm_ring.ZeroIn.Read(R),
					comm_monoid.LeftIdentityOn.Read(comm_ring.AddMonoidOn.Read(R))))
			entries := arg.Have(
				"the entries of the matrix that forgets the tags are one or zero, in the carrier either way",
				"∀s:B. ∀v u:(num → num). «forget»(s, v, u) ∈ R.carrier",
				By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R)))
			formula := arg.Have(
				"at a choice y of T's labels the sum's coefficient, T's plus U's, is the formula of that matrix",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)"},
					Conclusion: "site_sum(R, T, U).coeff(y) = " +
						"module_sum(R.add, " +
						"    R.zero, " +
						"    indexed_functions(J, λs:B. λk:num. 0, site_direct_sum(R, J, T, U).labels), " +
						"    λz:(B → num → num). " +
						"        module_sum(R.mul, R.one, J, λs:B. «forget»(s, y(s), z(s))) * " +
						"        site_direct_sum(R, J, T, U).coeff(z))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
					isChoice := b.Assume()
					b.Show(
						"the sum's coefficient at y is T's plus U's",
						By(
							onT,
							onU,
							sameLabels,
							nonempty,
							isChoice,
							Read(coefficients, R).At(J, T, U, y),
							SiteSumDef,
							function_module.FunAddDef.At(
								b.TermAs[Op[A]]("R.add"),
								b.TermAs[Fun[Fun[B, Fun[Nat, Nat]], A]]("T.coeff"),
								b.TermAs[Fun[Fun[B, Fun[Nat, Nat]], A]]("U.coeff"),
								y)))
				}))
			arg.Show(
				"so the matrix that forgets the tags, one at each site of J, takes the direct sum to the sum",
				By(
					entries,
					formula,
					onT,
					onU,
					sumOn,
					Read(DirectSumOn, R).At(J, T, U),
					Read(RestrictionByMatricesEverySite, R).At(
						J,
						arg.TermAs[SiteTensor[A, B]]("site_sum(R, T, U)"),
						arg.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)"),
						arg.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]]("«forget»"))))
		})
	}),
})}
