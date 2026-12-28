// tensors_on.go — the tensors on a set of sites: their finitely many words, which constructions are
// tensors on J — the unit, the diagonals, the one-site maps, the products and the direct sums — and
// how the set of sites may grow.
//
// A tensor on a set of indices keeps the format with wider labels.
//
// A tensor on J keeps its coefficients on finitely many wider labels; the support of a nonzero
// tensor on S is finite and not empty.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// OnFinite — the sites of a tensor on J are finitely many.
var OnFinite = onFiniteThm{family.Add(registry.ProofEntry{
	Name:       "OnFinite",
	Key:        "prop_f57ce71aff7370df",
	Structural: true,
	Build:      SiteTensorOnDef.Entry().Conjunct("finite(J)"),
})}

// OnLabelsFinite — a tensor on J has finitely many labels at each site.
var OnLabelsFinite = onLabelsFiniteThm{family.Add(registry.ProofEntry{
	Name:       "OnLabelsFinite",
	Key:        "prop_32ec03f53da3cece",
	Structural: true,
	Build:      SiteTensorOnDef.Entry().Conjunct("∀s:B. finite(T.labels(s))"),
})}

// OnOutside — a site outside J carries the one label λk. 0.
var OnOutside = onOutsideThm{family.Add(registry.ProofEntry{
	Name: "OnOutside",
	Key:  "prop_b8ee430b9daf9484",
	Build: SiteTensorOnDef.Entry().Conjunct(Statement{
		Binders:    "∀s:B.",
		Hypotheses: []string{"s ∉ J"},
		Conclusion: "T.labels(s) = {λk:num. 0}",
	}),
})}

// OnChoiceCoeff — at a choice of the tensor's labels its coefficient lies in
// the carrier.
var OnChoiceCoeff = onChoiceCoeffThm{family.Add(registry.ProofEntry{
	Name: "OnChoiceCoeff",
	Key:  "prop_8e9dfa334e0151d2",
	Build: SiteTensorOnDef.Entry().Conjunct(Statement{
		Binders:    "∀y:(B → num → num).",
		Hypotheses: []string{"y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)"},
		Conclusion: "T.coeff(y) ∈ R.carrier",
	}),
})}

// OnOffChoiceZero — at any other choice its coefficient is zero.
var OnOffChoiceZero = onOffChoiceZeroThm{family.Add(registry.ProofEntry{
	Name: "OnOffChoiceZero",
	Key:  "prop_e3215998b153c15e",
	Build: SiteTensorOnDef.Entry().Conjunct(Statement{
		Binders:    "∀y:(B → num → num).",
		Hypotheses: []string{"y ∉ indexed_functions(J, λs:B. λk:num. 0, T.labels)"},
		Conclusion: "T.coeff(y) = R.zero",
	}),
})}

// OnCoeffIn — over a commutative ring every coefficient of a tensor on J lies
// in the carrier: at a choice of its labels by OnChoiceCoeff, and elsewhere it
// is zero.
var OnCoeffIn = onCoeffInThm{family.Add(registry.ProofEntry{
	Name:       "OnCoeffIn",
	Key:        "prop_85833725c4954eec",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀y:(B → num → num).",
		Hypotheses: []string{"site_tensor_on(R, J, T)"},
		Conclusion: "T.coeff(y) ∈ R.carrier",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		onJ Fact,
	) {
		a.Show(
			"a choice of T's labels has its coefficient in the carrier, any other has zero",
			By(onJ, OnChoiceCoeff, OnOffChoiceZero, comm_ring.ZeroIn.Read(R)))
	}),
})}

// WordsOfFormat — a tensor on finitely many sites has finitely many words, and
// each word picks a label of the tensor at every site and is the padding word off
// the sites.
var WordsOfFormat = wordsOfFormatThm{family.Add(registry.ProofEntry{
	Name: "WordsOfFormat",
	Key:  "prop_49e00274574e6e11",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
		},
		Conclusion: "finite(indexed_functions(J, λs:B. λk:num. 0, T.labels)) ∧ " +
			"(∀w:(B → num → num). " +
			"    w ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ " +
			"    (∀s:B. w(s) ∈ T.labels(s)) ∧ (∀s:B. s ∉ J ⇒ w(s) = λk:num. 0))",
	}, func(a *Argument, R *Expr[RingOps[A]], J *Expr[Set[B]], T *Expr[SiteTensor[A, B]], onT Fact) {
		a.Show(
			"the words choose a label at each of finitely many sites, and are padded off J",
			SplitConj(
				Case(
					"finitely many sites with finitely many labels give finitely many words",
					ByIndex(
						onT,
						OnFinite.At(R, J, T),
						At(OnLabelsFinite.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, J, T))),
				Case(
					"a word picks a label at every site and is the padding word off J",
					Derive(func(b *Argument) {
						b.FixAs[Fun2[B, Nat, Nat]]("w")
						word := b.Assume()
						conditions := b.Simplified(word, Fwd(indexed_functions.IndexedFunctionsDef))
						b.Show(
							"read the two conditions off the word",
							SplitConj(
								Case(
									"w picks a label of T at every site, the padding label off J",
									Derive(func(c *Argument) {
										padded := c.Have(
											"off J the labels of T are the padding label",
											"∀s:B. s ∉ J ⇒ T.labels(s) = {λk:num. 0}",
											By(onT, At(OnOutside.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, J, T)))
										c.Show(
											"so w picks a label of T at every site",
											BySets(Normalized, conditions, padded))
									})),
								Case(
									"w is the padding word off J",
									BySets(Normalized, conditions))))
					}))))
	}),
})}

// OnMono — a tensor on J is a tensor on every finite set of sites
// containing J. A site of K outside J carries only the empty label, the
// label every choice over J takes there, so the label choices over J are
// those over K and the coefficient conditions carry over; a site outside
// K is outside J.
var OnMono = onMonoThm{family.Add(registry.ProofEntry{
	Name: "OnMono",
	Key:  "prop_1790ae46cac26437",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J K:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"J ⊆ K",
			"finite(K)",
		},
		Conclusion: "site_tensor_on(R, K, T)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J, K *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		onJ, inK, finiteK Fact,
	) {
		tensor := a.Unfolded(onJ, SiteTensorOnDef)
		sameChoices := a.Have(
			"a site of K outside J has only the empty label, the label every "+
				"choice over J takes there, so the choices over J are those over K",
			"indexed_functions(J, λs:B. λk:num. 0, T.labels) = indexed_functions(K, λs:B. λk:num. 0, T.labels)",
			By(inK, tensor, indexed_functions.IndexedFunctionsSingletonFactors))
		a.Show(
			"K is finite, the labels are T's, a site outside K is "+
				"outside J, and the coefficients are read on the same choices",
			Simp(Fwd(SiteTensorOnDef)),
			sameChoices.RwRev(),
			BySets(finiteK, inK, tensor))
	}),
})}

// EmptySiteRemovable — a site whose only label is the empty label carries no choice, so a tensor
// on a set of sites is a tensor on that set with the site removed.
var EmptySiteRemovable = emptySiteRemovableThm{family.Add(registry.ProofEntry{
	Name: "EmptySiteRemovable",
	Key:  "prop_5699a7fb72e81e20",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀s:B.",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"T.labels(s) = {λk:num. 0}",
		},
		Conclusion: "site_tensor_on(R, J ∖ {s}, T)",
		Abbrev: Abbrev{
			{Name: "words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λt:B. λk:num. 0, L)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		onT, emptyOnly Fact,
	) {
		remaining := a.TermAs[Set[B]]("J ∖ {s}")
		smaller := a.Have(
			"removing s leaves a part of J",
			"J ∖ {s} ⊆ J",
			BySets())
		removedSites := a.Have(
			"the one removed site has the empty label alone",
			"∀t:B. t ∈ J ∧ t ∉ J ∖ {s} ⇒ T.labels(t) = {λk:num. 0}",
			BySets(emptyOnly))
		sameWords := a.Have(
			"so the words on J ∖ {s} are the words on J",
			"«words»(J ∖ {s}, T.labels) = «words»(J, T.labels)",
			By(
				smaller,
				removedSites,
				indexed_functions.IndexedFunctionsSingletonFactors.At(
					remaining,
					J,
					a.TermAs[Fun2[B, Nat, Nat]]("λt:B. λk:num. 0"),
					a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels"))))
		parts := a.Conjuncts(
			a.Unfolded(onT, SiteTensorOnDef),
			"J is finite",
			"every label set is finite",
			"off J only the empty label",
			"coefficients on the words of J lie in the carrier",
			"coefficients off the words of J vanish")
		finiteJ, finiteLabels, outsideJ, wordCoefficients, otherCoefficients :=
			parts[0], parts[1], parts[2], parts[3], parts[4]
		a.Show(
			"each clause of a tensor on J ∖ {s} is a clause on J",
			Unfold(SiteTensorOnDef),
			Simp(Fwd(sameWords)),
			SplitConjAll(
				Case(
					"J ∖ {s} is finite",
					By(finiteJ, smaller, finite_set.FiniteSubset)),
				Case(
					"every label set is finite",
					By(finiteLabels)),
				Case(
					"off J ∖ {s} only the empty label",
					BySets(outsideJ, emptyOnly)),
				Case(
					"the coefficients on the words lie in the carrier",
					By(wordCoefficients)),
				Case(
					"the coefficients off the words vanish",
					By(otherCoefficients))))
	}),
})}

// MapOn — a linear map at a site of J takes a tensor on J to a tensor on J.
// The labels at s become the finitely many labels L and the others stay T's,
// so a site outside J, which is not s, keeps its one label λk. 0. The new
// coefficient at a choice y is zero unless y puts a label of L at s and T's
// labels elsewhere, and then it sums, over the finitely many labels u of T at
// s, an entry of M times T's coefficient at y with u put at s — a choice of
// T's labels — so it lies in the carrier. Such a y is a choice of labels of the
// mapped tensor, so at every other choice the coefficient is zero.
var MapOn = mapOnThm{family.Add(registry.ProofEntry{
	Name:       "MapOn",
	Key:        "prop_d9de2dbec02756f5",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"s ∈ J",
			"finite(L)",
			"∀v u:(num → num). M(v, u) ∈ R.carrier",
		},
		Conclusion: "site_tensor_on(R, J, site_map(R, s, L, M, T))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		s *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		T *Expr[SiteTensor[A, B]],
		onJ, sInJ, finiteL, entries Fact,
	) {
		finiteJ, finiteLabels, outside, coeffIn :=
			OnFinite.Read(onJ), OnLabelsFinite.Read(onJ), OnOutside.Read(onJ), OnChoiceCoeff.Read(onJ)
		shifted := a.Have(
			"a label u of T put at s into a choice of T's labels away from s gives a choice of labels for T",
			Statement{
				Binders: "∀y:(B → num → num). ∀u:(num → num).",
				Hypotheses: []string{
					"u ∈ T.labels(s)",
					"∀t:B. t ≠ s ⇒ y(t) ∈ T.labels(t)",
				},
				Conclusion: "(λt:B. COND(t = s, u, y(t))) ∈ indexed_functions(J, λt:B. λk:num. 0, T.labels)",
			},
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(outside))
		sums := a.Have(
			"at a choice of T's labels away from s the new coefficient is a finite sum of carrier elements",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"∀t:B. t ≠ s ⇒ y(t) ∈ T.labels(t)",
				},
				Conclusion: "module_sum(R.add, " +
					"    R.zero, " +
					"    T.labels(s), " +
					"    λu:(num → num). M(y(s), u) * T.coeff(λt:B. COND(t = s, u, y(t)))) ∈ " +
					"R.carrier",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				away := b.Assume()
				terms := b.Have(
					"each term is an entry of M times T's coefficient at a choice of T's labels",
					"∀u:(num → num). u ∈ T.labels(s) ⇒ M(y(s), u) * T.coeff(λt:B. COND(t = s, u, y(t))) ∈ R.carrier",
					Derive(func(c *Argument) {
						u := c.FixAs[Fun[Nat, Nat]]()
						label := c.Assume()
						c.Show(
							"a product of two carrier elements",
							By(comm_ring.MulIn.Read(R), label, away, shifted.At(y, u), coeffIn, entries))
					}))
				b.Show(
					"a finite sum of carrier elements lies in the carrier",
					By(finiteLabels, terms, finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R))))
			}))
		isChoice := a.Have(
			"a label of L at s and T's labels elsewhere make a choice "+
				"of labels for the mapped tensor: a site outside J is not s",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"y(s) ∈ L",
					"∀t:B. t ≠ s ⇒ y(t) ∈ T.labels(t)",
				},
				Conclusion: "y ∈ indexed_functions(J, λt:B. λk:num. 0, λt:B. COND(t = s, L, T.labels(t)))",
			},
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(outside, sInJ))
		a.Show(
			"the mapped tensor's labels and coefficients meet the five conditions on J",
			Simp(Fwd(SiteTensorOnDef), Fwd(SiteMapDef)),
			SplitConjAll(
				Case(
					"J is still finite",
					By(finiteJ)),
				Case(
					"the labels are L at s and T's elsewhere, finitely many either way",
					By(finiteL, finiteLabels)),
				Case(
					"a site outside J is not s, so it keeps T's one label λk. 0",
					By(outside, sInJ)),
				Case(
					"a coefficient is the finite sum or zero, in the carrier either way",
					a.ForEach(func(y *Expr[Fun[B, Fun[Nat, Nat]]]) Action {
						return By(sums.At(y), comm_ring.ZeroIn.Read(R))
					})),
				Case(
					"off the new choices of labels the condition fails, and the coefficient is zero",
					a.ForEach(func(y *Expr[Fun[B, Fun[Nat, Nat]]]) Action {
						return By(isChoice.At(y))
					})),
			))
	}),
})}

// UnitOn — the unit tensor is a tensor on every finite set of sites. Every
// site carries the one label λk. 0, a finite set, and a site outside J in
// particular. Its one choice of labels is λk. 0 at every site, where the
// coefficient is one, and every other coefficient is zero: both lie in the
// carrier. That choice is a choice of labels over J, so a choice that is
// not one differs from it, and its coefficient is zero.
var UnitOn = unitOnThm{family.Add(registry.ProofEntry{
	Name:       "UnitOn",
	Key:        "prop_bceaec6e9649bc48",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B).",
		Hypotheses: []string{"finite(J)"},
		Conclusion: "site_tensor_on(R, J, site_unit(R))",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], finiteJ Fact) {
		isChoice := a.Have(
			"λk. 0 at every site is a choice of the unit's labels over J",
			"(λs:B. λk:num. 0) ∈ indexed_functions(J, λs:B. λk:num. 0, λs:B. {λk:num. 0})",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets())
		a.Show(
			"the unit's labels and coefficients meet the five conditions on J",
			Simp(Fwd(SiteTensorOnDef), Fwd(SiteUnitDef)),
			SplitConjAll(
				Case(
					"J is finite",
					By(finiteJ)),
				Case(
					"every site has the one label λk. 0, a finite set",
					By(finite_set.FiniteSing)),
				Case(
					"a site outside J has the one label λk. 0 in particular",
					Basic()),
				Case(
					"a coefficient is one or zero, in the carrier either way",
					By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R))),
				Case(
					"a choice that is no choice of labels is not λk. 0 at every site, so its coefficient is zero",
					By(isChoice)),
			))
	}),
})}

// DiagonalOn — the diagonal on sites S inside J is a tensor on J. Its labels
// are L at the sites of S and the one label λk. 0 elsewhere, finitely many
// either way, and a site outside J is outside S. Its coefficient is one or
// zero, both in the carrier. The coefficient is one only at a choice that
// puts one label of L at every site of S and λk. 0 at the others, and such a
// choice is a choice of labels over J, so off those the coefficient is zero.
var DiagonalOn = diagonalOnThm{family.Add(registry.ProofEntry{
	Name:       "DiagonalOn",
	Key:        "prop_8c2e1887685cd0fa",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀L:set(num → num).",
		Hypotheses: []string{
			"finite(J)",
			"S ⊆ J",
			"finite(L)",
		},
		Conclusion: "site_tensor_on(R, J, site_diagonal(R, S, L))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		L *Expr[Set[Fun[Nat, Nat]]],
		finiteJ, inside, finiteL Fact,
	) {
		isChoice := a.Have(
			"one label of L at every site of S and λk. 0 elsewhere is a choice of the diagonal's labels over J",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"∃l:(num → num). l ∈ L ∧ y = λs:B. COND(s ∈ S, l, λk:num. 0)",
				},
				Conclusion: "y ∈ indexed_functions(J, λs:B. λk:num. 0, λs:B. COND(s ∈ S, L, {λk:num. 0}))",
			},
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			By(inside, set_basic.SubsetDef, set_basic.InSing))
		a.Show(
			"the diagonal's labels and coefficients meet the five conditions on J",
			Simp(Fwd(SiteTensorOnDef), Fwd(SiteDiagonalDef)),
			SplitConjAll(
				Case(
					"J is finite",
					By(finiteJ)),
				Case(
					"the labels are L at the sites of S and λk. 0 elsewhere, finitely many either way",
					By(finiteL, finite_set.FiniteSing)),
				Case(
					"a site outside J is outside S, so it has the one label λk. 0",
					By(inside, set_basic.SubsetDef)),
				Case(
					"a coefficient is one or zero, in the carrier either way",
					By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R))),
				Case(
					"off the choices of labels no one label of L sits at every site of S, so the coefficient is zero",
					By(isChoice)),
			))
	}),
})}

// NumberedDiagonalOn — the diagonal on all of a finite set of sites J with the first n numbered labels
// is a tensor on J: the numbered labels are finitely many, and J lies in itself.
var NumberedDiagonalOn = numberedDiagonalOnThm{family.Add(registry.ProofEntry{
	Name: "NumberedDiagonalOn",
	Key:  "prop_90831e8b4ce1e739",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀n:num.",
		Hypotheses: []string{"finite(J)"},
		Conclusion: "site_tensor_on(R, J, site_diagonal(R, J, number_labels(n)))",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], finiteJ Fact, n *Expr[Nat]) {
		a.Show(
			"the numbered labels are finitely many, and J lies in itself",
			By(
				finiteJ,
				NumberLabelsCard.At(n),
				set_order.SubsetRefl.At(J),
				DiagonalOn.Read(R).At(J, J, a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(n)"))))
	}),
})}

// ProductOn — the tensor product of two tensors on J is a tensor on J. Its
// labels at a site are the pairs of a label of T with one of U, finitely
// many, and outside J the one pair is that of λk. 0 with itself, λk. 0 again.
// A choice z passing the coefficient's test pairs at each site a label u of
// T with a label v of U, and the even and the odd places of that pair read u
// and v back; so the two halves of z are choices of T's and of U's labels,
// where both coefficients lie in the carrier, and so does their product. Such
// a z is also a choice of the product's labels over J, so at every other
// choice the test fails and the coefficient is zero.
var ProductOn = productOnThm{family.Add(registry.ProofEntry{
	Name:       "ProductOn",
	Key:        "prop_d6573c2f8dfb7251",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
		},
		Conclusion: "site_tensor_on(R, J, site_product(R, T, U))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onT, onU Fact,
	) {
		finiteJ, finiteT, outsideT, coeffT :=
			OnFinite.Read(onT), OnLabelsFinite.Read(onT), OnOutside.Read(onT), OnChoiceCoeff.Read(onT)
		finiteU, outsideU, coeffU := OnLabelsFinite.Read(onU), OnOutside.Read(onU), OnChoiceCoeff.Read(onU)
		isChoice := a.Have(
			"a choice pairing labels of T and of U at every site is a "+
				"choice of the product's labels over J: outside J it is λk. 0",
			Statement{
				Binders: "∀z:(B → num → num).",
				Hypotheses: []string{
					"∀s:B. ∃u v:(num → num). u ∈ T.labels(s) ∧ v ∈ U.labels(s) ∧ z(s) = label_pair(u, v)",
				},
				Conclusion: "z ∈ " +
					"indexed_functions(J, " +
					"    λs:B. λk:num. 0, " +
					"    λs:B. {label_pair(u, v) | u, v | u ∈ T.labels(s) ∧ v ∈ U.labels(s)})",
			},
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			By(outsideT, outsideU, LabelPairZero, set_basic.InSing))
		halves := a.Have(
			"the even and the odd halves of such a choice are choices of T's and of U's labels over J",
			Statement{
				Binders: "∀z:(B → num → num).",
				Hypotheses: []string{
					"∀s:B. ∃u v:(num → num). u ∈ T.labels(s) ∧ v ∈ U.labels(s) ∧ z(s) = label_pair(u, v)",
				},
				Conclusion: "(λs:B. λk:num. z(s)(2 * k)) ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ∧ " +
					"(λs:B. λk:num. z(s)(2 * k + 1)) ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)",
			},
			Derive(func(b *Argument) {
				b.Fix("z")
				paired := b.Assume()
				sites := b.Have(
					"at each site the halves of z(s) are the two labels it pairs",
					"∀s:B. (λk:num. z(s)(2 * k)) ∈ T.labels(s) ∧ (λk:num. z(s)(2 * k + 1)) ∈ U.labels(s)",
					Derive(func(c *Argument) {
						s := c.FixAs[B]()
						_, _, pair := c.Unpack2(paired.At(s), "u", "v")
						parts := c.Conjuncts(
							pair,
							"u is a label of T at s",
							"v is a label of U at s",
							"z(s) pairs u with v")
						c.Show(
							"the even places of the pair read u and the odd places v",
							parts[2].Rw(),
							Simp(Fwd(LabelPairEval)),
							By(parts[0], parts[1]))
					}))
				b.Show(
					"outside J the halves are the one label λk. 0 of T and of U",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(sites, outsideT, outsideU, set_basic.InSing))
			}))
		a.Show(
			"the product's labels and coefficients meet the five conditions on J",
			Simp(Fwd(SiteTensorOnDef), Fwd(SiteProductDef)),
			SplitConjAll(
				Case(
					"J is finite",
					By(finiteJ)),
				Case(
					"the pairs of finitely many labels with finitely many are finitely many",
					By(finiteT, finiteU, finite_set.FiniteProductDependent)),
				Case(
					"outside J both factors have the one label λk. 0, whose pair with itself is λk. 0",
					a.ForEach(func(s *Expr[B]) Action {
						return BySets(outsideT.At(s), outsideU.At(s), LabelPairZero)
					})),
				Case(
					"a coefficient is the product of a coefficient of "+
						"T and one of U or zero, in the carrier either way",
					Derive(func(b *Argument) {
						y := b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
						b.Cases(b.Term(
							"∀s:B. ∃u v:(num → num). u ∈ T.labels(s) ∧ v ∈ U.labels(s) ∧ y(s) = label_pair(u, v)"))
						b.When(
							"y passes the test: its halves are choices of T's and of U's labels",
							func(c *Argument, paired Fact) {
								c.Show(
									"so the coefficient is the product of two carrier elements",
									Simp(Fwd(paired)),
									By(paired, comm_ring.MulIn.Read(R), halves.At(y), coeffT, coeffU))
							})
						b.Otherwise(
							"y fails the test, and the coefficient is zero",
							func(c *Argument, unpaired Fact) {
								c.Show(
									"zero lies in the carrier",
									Simp(Fwd(unpaired)),
									By(comm_ring.ZeroIn.Read(R)))
							})
					})),
				Case(
					"off the product's choices of labels the test fails, so the coefficient is zero",
					a.ForEach(func(y *Expr[Fun[B, Fun[Nat, Nat]]]) Action {
						return By(isChoice.At(y))
					})),
			))
	}),
})}

// DirectSumOn — the direct sum on J of two tensors on J is a tensor on J.
// At a site of J its labels are T's tagged 0 and U's tagged 1, the images
// of two finite sets, and outside J the one label λk. 0. Every coefficient
// of a tensor on J lies in the carrier, at a choice of its labels and as
// zero elsewhere, so the direct sum's coefficient — T's, U's or zero — does
// too. A choice passing either of the coefficient's tests is a choice of the
// direct sum's labels over J, so at every other choice both tests fail and
// the coefficient is zero.
var DirectSumOn = directSumOnThm{family.Add(registry.ProofEntry{
	Name:       "DirectSumOn",
	Key:        "prop_c14fc481c469fd81",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
		},
		Conclusion: "site_tensor_on(R, J, site_direct_sum(R, J, T, U))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onT, onU Fact,
	) {
		finiteJ, finiteT, finiteU := OnFinite.Read(onT), OnLabelsFinite.Read(onT), OnLabelsFinite.Read(onU)
		coefficients := a.Have(
			"every coefficient of T and of U lies in the carrier",
			"∀y:(B → num → num). T.coeff(y) ∈ R.carrier ∧ U.coeff(y) ∈ R.carrier",
			By(onT, onU, OnCoeffIn.Read(R)))
		isChoice := a.Have(
			"a choice passing either of the coefficient's tests is a choice of the direct sum's labels over J",
			Statement{
				Binders: "∀z:(B → num → num).",
				Hypotheses: []string{
					"(∀s:B. s ∈ J ⇒ ∃u:(num → num). u ∈ T.labels(s) ∧ z(s) = label_pair(number_label(0), u)) ∨ " +
						"(∀s:B. s ∈ J ⇒ ∃v:(num → num). v ∈ U.labels(s) ∧ z(s) = label_pair(number_label(1), v))",
					"∀s:B. s ∉ J ⇒ z(s) = (λk:num. 0)",
				},
				Conclusion: "z ∈ " +
					"indexed_functions(J, " +
					"    λs:B. λk:num. 0, " +
					"    λs:B. " +
					"        COND(s ∈ J, " +
					"            {label_pair(number_label(0), u) | u | u ∈ T.labels(s)} ∪ " +
					"            {label_pair(number_label(1), v) | v | v ∈ U.labels(s)}, " +
					"            {λk:num. 0}))",
			},
			Derive(func(b *Argument) {
				b.Fix("z")
				tests := b.Assume()
				sites := b.Have(
					"at each site of J, z(s) is a label of T tagged 0 or a label of U tagged 1",
					Statement{
						Binders:    "∀s:B.",
						Hypotheses: []string{"s ∈ J"},
						Conclusion: "z(s) ∈ " +
							"{label_pair(number_label(0), u) | u | u ∈ T.labels(s)} ∪ " +
							"{label_pair(number_label(1), v) | v | v ∈ U.labels(s)}",
					},
					BySets(tests))
				b.Show(
					"so z takes the direct sum's labels at the sites of J and λk. 0 outside J",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(sites, tests))
			}))
		a.Show(
			"the direct sum's labels and coefficients meet the five conditions on J",
			Simp(Fwd(SiteTensorOnDef), Fwd(SiteDirectSumDef)),
			SplitConjAll(
				Case(
					"J is finite",
					By(finiteJ)),
				Case(
					"at a site of J the tagged labels of T and of U are images "+
						"of two finite sets, and elsewhere there is one label",
					Simp(Fwd(set_image.SimpleImage)),
					a.ForEach(func(s *Expr[B]) Action {
						return By(
							finiteT.At(s),
							finiteU.At(s),
							finite_set.FiniteUnion,
							finite_set.FiniteImage,
							finite_set.FiniteSing)
					})),
				Case(
					"a site outside J has the one label λk. 0",
					a.ForEach(func(_ *Expr[B]) Action {
						return Basic()
					})),
				Case(
					"a coefficient is one of T's, one of U's or zero, in the carrier either way",
					Derive(func(b *Argument) {
						b.Fix("y")
						b.Cases(b.Term("∀s:B. s ∉ J ⇒ y(s) = (λk:num. 0)"))
						b.When(
							"y is λk. 0 off J: the coefficient is T's or U's as y passes the first test or the second, or zero",
							func(c *Argument, outside Fact) {
								c.Show(
									"each of the three lies in the carrier",
									By(outside, coefficients, comm_ring.ZeroIn.Read(R)))
							})
						b.Otherwise(
							"y is not λk. 0 off J: it passes neither test, and the coefficient is zero",
							func(c *Argument, inside Fact) {
								c.Show(
									"zero lies in the carrier",
									Simp(Fwd(inside)),
									By(comm_ring.ZeroIn.Read(R)))
							})
					})),
				Case(
					"off the direct sum's choices of labels both tests fail, so the coefficient is zero",
					a.ForEach(func(y *Expr[Fun[B, Fun[Nat, Nat]]]) Action {
						return By(isChoice.At(y))
					})),
			))
	}),
})}

// NonzeroAtLabels — a tensor on J that does not vanish at y takes a label of
// its own at y at every site: a coefficient off the choices of labels over J is
// zero, so y is one of them, and a choice takes a label of T at a site of J and,
// off J, the label λk. 0, T's one label there.
var NonzeroAtLabels = nonzeroAtLabelsThm{family.Add(registry.ProofEntry{
	Name: "NonzeroAtLabels",
	Key:  "prop_7dc51b0d295f5699",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀y:(B → num → num). ∀s:B.",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"T.coeff(y) ≠ R.zero",
		},
		Conclusion: "y(s) ∈ T.labels(s)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		s *Expr[B],
		onJ, nonzero Fact,
	) {
		choice := a.Have(
			"a coefficient off the choices of labels over J is zero, so y is one of them",
			"y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)",
			By(nonzero, OnOffChoiceZero.Read(onJ).At(y)))
		a.Show(
			"a choice takes a label of T at a site of J, and off J the label λk. 0, T's one label there",
			BySets(a.Simplified(choice, Fwd(indexed_functions.IndexedFunctionsDef)), OnOutside.Read(onJ).At(s)))
	}),
})}

// NonzeroLabelled — a nonzero tensor on J carries at least one label at every
// site: a choice of labels at which it does not vanish picks one there.
var NonzeroLabelled = nonzeroLabelledThm{family.Add(registry.ProofEntry{
	Name: "NonzeroLabelled",
	Key:  "prop_4225c48103a75b2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀s:B.",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_nonzero(R, T)",
		},
		Conclusion: "1 ≤ card(T.labels(s))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		onT, nonzero Fact,
	) {
		y, atY := a.UnpackAs[Fun2[B, Nat, Nat]](a.Unfolded(nonzero, SiteNonzeroDef), "y")
		label := a.Have(
			"T does not vanish at y, so y(s) is a label of T at s",
			"y(s) ∈ T.labels(s)",
			By(onT, atY, At(NonzeroAtLabels, R, J, T, y, s)))
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)")
		a.Show(
			"T's labels at s are finitely many and not none, so they count at least 1",
			ByArith(
				Normalized,
				label,
				OnLabelsFinite.Read(onT).At(s),
				cardinality.CardEqZero.At(labels),
				set_basic.MemberNotEmpty.At(labels)))
	}),
})}

// LabelsWidenedOn — over a commutative ring, a tensor T on the indices J, its labels widened to
// finitely many labels W(j) holding T's at each index and only the empty label off J, its coefficients
// kept, is a tensor on J: its coefficients lie in the ring, and a choice off the wider labels is off
// T's, where T vanishes.
var LabelsWidenedOn = labelsWidenedOnThm{family.Add(registry.ProofEntry{
	Name: "LabelsWidenedOn",
	Key:  "prop_ac3bca9052943d39",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(num). ∀T:site_tensor(A, num). ∀W:(num → set(num → num)).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"∀j:num. T.labels(j) ⊆ W(j)",
			"∀j:num. finite(W(j))",
			"∀j:num. j ∉ J ⇒ W(j) = {λk:num. 0}",
		},
		Conclusion: "site_tensor_on(R, J, site_tensor_of(W, T.coeff))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[Nat]],
		T *Expr[SiteTensor[A, Nat]],
		W *Arrow[Nat, Set[Fun[Nat, Nat]]],
		onT, wider, finiteW, outside Fact,
	) {
		inCarrier := a.Have(
			"the coefficients of T lie in the ring",
			"∀y:(num → num → num). T.coeff(y) ∈ R.carrier",
			By(onT, OnCoeffIn.Read(R)))
		moreChoices := a.Have(
			"a choice of T's labels is a choice of the wider labels",
			Statement{
				Binders: "∀y:(num → num → num).",
				Hypotheses: []string{
					"y ∈ indexed_functions(J, λj:num. λk:num. 0, T.labels)",
				},
				Conclusion: "y ∈ indexed_functions(J, λj:num. λk:num. 0, W)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				ofT := b.Assume()
				b.Show(
					"index by index",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(wider, b.Simplified(ofT, Fwd(indexed_functions.IndexedFunctionsDef))))
			}))
		offChoices := a.Have(
			"so a choice off the wider labels is off T's, where T vanishes",
			"∀y:(num → num → num). y ∉ indexed_functions(J, λj:num. λk:num. 0, W) ⇒ T.coeff(y) = R.zero",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				off := b.Assume()
				b.Show(
					"where T vanishes",
					By(onT, off, moreChoices, At(OnOffChoiceZero, a.TermAs[RingOps[A]]("R"), J, T, y)))
			}))
		a.Show(
			"finitely many indices, finitely many labels, the empty "+
				"label off J, coefficients in R vanishing off the choices",
			Simp(Fwd(SiteTensorOnDef), Fwd(SiteLabelsDef), Fwd(SiteCoeffDef)),
			By(Normalized, onT, finiteW, outside, inCarrier, offChoices, OnFinite))
	}),
})}

// SiteSupportFinite — a nonzero tensor on a set of sites has finitely many nonzero coefficients,
// and at least one: they sit at its choices of labels, which are finitely many.
var SiteSupportFinite = siteSupportFiniteThm{family.Add(registry.ProofEntry{
	Name: "SiteSupportFinite",
	Key:  "prop_5cc8afd52983c9cb",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀S:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{"site_tensor_on(R, S, T)", "site_nonzero(R, T)"},
		Conclusion: "finite(«support») ∧ «support» ≠ ∅",
		Abbrev: Abbrev{
			{Name: "support", Text: "{y:(B → num → num) | T.coeff(y) ≠ R.zero}"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		on, nonzero Fact,
	) {
		words := a.Have(
			"T's choices of labels are finitely many, and T vanishes off them",
			"finite(indexed_functions(S, λs:B. λk:num. 0, T.labels)) ∧ "+
				"«support» ⊆ indexed_functions(S, λs:B. λk:num. 0, T.labels)",
			BySets(on, At(WordsOfFormat, R, S, T), At(OnOffChoiceZero, R, S, T)))
		a.Show(
			"so T has finitely many nonzero coefficients, and at least one, T being nonzero",
			BySets(words, nonzero, finite_set.FiniteSubset, SiteNonzeroDef))
	}),
})}
