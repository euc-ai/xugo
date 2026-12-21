package tensor_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// EmptyDiagonalIsZeroTensor — over a commutative ring the empty diagonal on a finite set of sites
// lies on the sites and is a zero tensor: no word selects a label of the empty set.
var EmptyDiagonalIsZeroTensor = emptyDiagonalIsZeroTensorThm{family.Add(registry.ProofEntry{
	Name: "EmptyDiagonalIsZeroTensor",
	Key:  "prop_a155f1a53ab0ab18",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B).",
		Hypotheses: []string{"finite(J)"},
		Conclusion: "site_tensor_on(R, J, site_diagonal(R, J, ∅)) ∧ " +
			"(∀y:(B → num → num). site_diagonal(R, J, ∅).coeff(y) = R.zero)",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], finiteJ Fact) {
		a.Show(
			"the empty diagonal is a diagonal on the sites, with no labels",
			SplitConj(
				Case(
					"a diagonal on all of a finite set of sites, with finitely many labels, lies on the sites",
					By(
						finiteJ,
						set_order.SubsetRefl.At(J),
						finite_set.FiniteRules.Inst[Fun[Nat, Nat]](),
						At(site_tensor.DiagonalOn.Read(R), J, J, a.TermAs[Set[Fun[Nat, Nat]]]("∅")))),
				Case(
					"no label of the empty set is selected",
					Derive(func(b *Argument) {
						b.FixAs[Fun2[B, Nat, Nat]]("y")
						b.Show(
							"the coefficient tests a label of the empty set",
							Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
							SetTacMembership())
					}))))
	}),
})}

// ProductWithZeroFactorIsZero — over a commutative ring a product of two tensors on the sites, one
// of which is a zero tensor, is a zero tensor: a coefficient of the product is a coefficient of the
// first factor times one of the second, and one of the two is zero.
var ProductWithZeroFactorIsZero = productWithZeroFactorIsZeroThm{family.Add(registry.ProofEntry{
	Name: "ProductWithZeroFactorIsZero",
	Key:  "prop_2d32625af749f8df",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"(∀x:(B → num → num). T.coeff(x) = R.zero) ∨ (∀x:(B → num → num). U.coeff(x) = R.zero)",
		},
		Conclusion: "site_product(R, T, U).coeff(y) = R.zero",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onT, onU, oneZero Fact,
		y *Arrow2[B, Nat, Nat],
	) {
		evens := a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. y(s, 2 * k)")
		odds := a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. y(s, 2 * k + 1)")
		a.Show(
			"the product's coefficient is the first factor's at "+
				"the even halves times the second's at the odd halves",
			Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteCoeffDef)),
			oneZero.SplitDisj(
				LeftHolds(
					"the first factor vanishes",
					Given(func(b *Argument, firstZero Fact) {
						b.Show(
							"zero times a coefficient is zero",
							By(
								firstZero.At(evens),
								onU,
								At(site_tensor.OnCoeffIn.Read(R), J, U, odds),
								At(
									comm_ring.MulLeftZeroOn.Read(R),
									b.TermAs[A]("U.coeff(λs:B. λk:num. y(s, 2 * k + 1))"))))
					})),
				RightHolds(
					"the second factor vanishes",
					Given(func(b *Argument, secondZero Fact) {
						b.Show(
							"a coefficient times zero is zero",
							By(
								secondZero.At(odds),
								onT,
								At(site_tensor.OnCoeffIn.Read(R), J, T, evens),
								At(
									comm_ring.MulRightZeroOn.Read(R),
									b.TermAs[A]("T.coeff(λs:B. λk:num. y(s, 2 * k))"))))
					}))))
	}),
})}

// DirectSumWithEmptyDiagonal — a tensor on a set of sites and its direct sum with the empty diagonal
// restrict to each other: the empty summand contributes no labels, so tagging is a bijection onto the
// labels of the sum, inverted by reading the payload.
var DirectSumWithEmptyDiagonal = directSumWithEmptyDiagonalThm{family.Add(registry.ProofEntry{
	Name: "DirectSumWithEmptyDiagonal",
	Key:  "prop_d1810c3427e90a69",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{"site_tensor_on(R, J, T)"},
		Conclusion: "site_restriction(R, J, T, site_direct_sum(R, J, T, site_diagonal(R, J, ∅))) ∧ " +
			"site_restriction(R, J, site_direct_sum(R, J, T, site_diagonal(R, J, ∅)), T)",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]], onT Fact) {
		ops := a.TermAs[RingOps[A]]("R")
		empty := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, ∅)")
		sumLabels := a.Have(
			"the labels of the sum are the tagged labels of the tensor",
			Statement{
				Binders:    "∀s:B. ∀w:(num → num).",
				Hypotheses: []string{"s ∈ J"},
				Conclusion: "w ∈ site_direct_sum(R, J, T, site_diagonal(R, J, ∅)).labels(s) ⇔ " +
					"∃u:(num → num). u ∈ T.labels(s) ∧ w = label_pair(number_label(0), u)",
			},
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				b.FixAs[Fun[Nat, Nat]]("w")
				b.Assume()
				b.Show(
					"the empty diagonal has no labels at an active site",
					Simp(
						Fwd(site_tensor.SiteDirectSumDef),
						Fwd(site_tensor.SiteDiagonalDef),
						Fwd(site_tensor.SiteLabelsDef)),
					SetTacMembership())
			}))
		tagged := a.Have(
			"tagging a label of the tensor gives a label of the sum",
			Statement{
				Binders:    "∀s:B. ∀w:(num → num).",
				Hypotheses: []string{"s ∈ J", "w ∈ T.labels(s)"},
				Conclusion: "label_pair(number_label(0), w) ∈ " +
					"site_direct_sum(R, J, T, site_diagonal(R, J, ∅)).labels(s)",
			},
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				b.FixAs[Fun[Nat, Nat]]("w")
				labelled := b.Assume()
				b.Show(
					"the tagged label is a label of the sum",
					By(sumLabels, labelled))
			}))
		payload := a.Have(
			"every label of the sum is the tagged payload",
			Statement{
				Binders:    "∀s:B. ∀w:(num → num).",
				Hypotheses: []string{"s ∈ J", "w ∈ site_direct_sum(R, J, T, site_diagonal(R, J, ∅)).labels(s)"},
				Conclusion: "«payload»(w) ∈ T.labels(s) ∧ label_pair(number_label(0), «payload»(w)) = w",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[B]("s")
				w := b.FixAs[Fun[Nat, Nat]]("w")
				labelled := b.Assume()
				u, tagging := b.ObtainAs[Fun[Nat, Nat]](
					"write the label as a tagged label of the tensor",
					"∃u:(num → num). u ∈ T.labels(s) ∧ w = label_pair(number_label(0), u)",
					By(sumLabels.At(s, w), labelled))
				b.Show(
					"the payload of the tagged label is the label, a label of the tensor that tags back to it",
					By(tagging, At(site_tensor.LabelPairEval, b.TermAs[Fun[Nat, Nat]]("number_label(0)"), u)))
			}))
		coefficients := a.Have(
			"the tagged word has the tensor's coefficient",
			Statement{
				Binders:    "∀w:(B → num → num).",
				Hypotheses: []string{"w ∈ «Words»(J, T.labels)"},
				Conclusion: "T.coeff(w) = " +
					"site_direct_sum(R, J, T, site_diagonal(R, J, ∅)).coeff( " +
					"    λs:B. COND(s ∈ J, label_pair(number_label(0), w(s)), λk:num. 0))",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[B, Fun[Nat, Nat]]]("w")
				word := b.Assume()
				b.Show(
					"read the first block of the sum",
					By(word, site_tensor.DirectSumFirstBlock.At(ops, J, T, empty, w)))
			}))
		onEmpty := a.Have(
			"the empty diagonal lies on the sites",
			"site_tensor_on(R, J, site_diagonal(R, J, ∅))",
			By(onT, site_tensor.OnFinite.At(ops, J, T), EmptyDiagonalIsZeroTensor.Read(R).At(J)))
		a.Show(
			"tag the labels of the tensor and read the payloads back",
			By(
				tagged,
				payload,
				coefficients,
				onT,
				onEmpty,
				At(site_tensor.DirectSumOn.Read(R), J, T, empty),
				At(
					site_tensor.RestrictionBothWays.Read(R),
					J,
					T,
					a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, site_diagonal(R, J, ∅))"),
					a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. λw:(num → num). label_pair(number_label(0), w)"),
					a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «payload»"))))
	}),
})}

// DirectSumZeroSummand — a direct sum with a zero summand, in either order, and its other
// summand are restrictions of each other: the zero summand restricts to the empty diagonal, so
// the sum restricts to the sum with the empty diagonal, which restricts to the other summand; that
// summand embeds in the sum; and the two orders of the sum restrict each other.
var DirectSumZeroSummand = directSumZeroSummandThm{family.Add(registry.ProofEntry{
	Name: "DirectSumZeroSummand",
	Key:  "prop_9fa9bccc8494e5e",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"∀y:(B → num → num). U.coeff(y) = R.zero",
		},
		Conclusion: "«mutualRestriction»(R, J, site_direct_sum(R, J, T, U), T) ∧ " +
			"«mutualRestriction»(R, J, site_direct_sum(R, J, U, T), T)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		nonempty, onT, onU, vanishes Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		empty := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, ∅)")
		sum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)")
		swapped := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, T)")
		finite := a.Have(
			"the sites are finitely many",
			"finite(J)",
			By(onT, site_tensor.OnFinite.At(ring, J, T)))
		zeroEmpty := EmptyDiagonalIsZeroTensor.Read(R).At(J)
		replaceZero := a.Have(
			"the zero summand restricts to the empty diagonal, a zero tensor on J",
			"site_restriction(R, J, U, site_diagonal(R, J, ∅))",
			By(finite, vanishes, onU, zeroEmpty, site_tensor.ZeroRestriction.Read(R).At(J, U, empty)))
		sumRestricts := a.Have(
			"so the sum restricts to the sum with the empty diagonal, and that to T",
			"site_restriction(R, J, site_direct_sum(R, J, T, U), T)",
			By(
				nonempty,
				onT,
				replaceZero,
				site_tensor.RestrictionRefl.At(ring, J, T),
				DirectSumPreservesBothRestrictions.Read(R).At(J, T, T, U, empty),
				DirectSumWithEmptyDiagonal.Read(R).At(J, T),
				site_tensor.RestrictionTrans.At(
					ring,
					J,
					sum,
					a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, site_diagonal(R, J, ∅))"),
					T)))
		a.Show(
			"T embeds in the sum, and the two orders of the sum restrict each other",
			By(
				nonempty,
				onT,
				onU,
				sumRestricts,
				LeftSummandRestricts.Read(R).At(J, T, U),
				DirectSumCommutativeUpToRestriction.Read(R).At(J, T, U),
				site_tensor.RestrictionTrans.At(ring, J, swapped, sum, T),
				site_tensor.RestrictionTrans.At(ring, J, T, sum, swapped)))
	}),
})}

// EmptyDiagonalRestricts — over a commutative ring the empty diagonal on a nonempty set of sites is a
// restriction of every tensor there: both it and the map emptying one site's labels are zero tensors,
// so each is a restriction of the other, and that map is a restriction of the tensor.
var EmptyDiagonalRestricts = emptyDiagonalRestrictsThm{family.Add(registry.ProofEntry{
	Name: "EmptyDiagonalRestricts",
	Key:  "prop_4447d2a44e9a7e0d",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(R, J, T)",
		},
		Conclusion: "site_restriction(R, J, site_diagonal(R, J, ∅), T)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		nonempty, onT Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		s, active := a.ObtainAs[B](
			"choose an active site",
			"∃s:B. s ∈ J",
			BySets(nonempty))
		empty := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, ∅)")
		emptied := a.TermAs[SiteTensor[A, B]]("site_map(R, s, ∅, λv u:(num → num). R.zero, T)")
		emptyDiagonal := GroupPremises(
			GroupPremises(onT, site_tensor.OnFinite.At(ops, J, T)), EmptyDiagonalIsZeroTensor.Read(R).At(J))
		emptiedZero := a.Have(
			"emptying the labels at the site gives a zero tensor",
			"∀y:(B → num → num). site_map(R, s, ∅, λv u:(num → num). R.zero, T).coeff(y) = R.zero",
			Derive(func(b *Argument) {
				b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
				b.Show(
					"no word has a label at the emptied site",
					Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef)),
					SetTacMembership())
			}))
		emptiedRestricts := a.Have(
			"emptying the labels at the site is a restriction of the tensor",
			"site_restriction(R, J, site_map(R, s, ∅, λv u:(num → num). R.zero, T), T)",
			By(
				comm_ring.ZeroIn.Read(R),
				active,
				onT,
				site_tensor.RestrictionMap.At(
					ops, J, s, a.TermAs[Set[Fun[Nat, Nat]]]("∅"),
					a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("λv u:(num → num). R.zero"), T, T),
				site_tensor.RestrictionRefl.At(ops, J, T),
				finite_set.FiniteRules.Inst[Fun[Nat, Nat]]()))
		a.Show(
			"two zero tensors restrict to each other, and the emptied tensor restricts to the tensor",
			By(
				emptyDiagonal,
				emptiedZero,
				emptiedRestricts,
				At(site_tensor.RestrictionOn.Read(R), J, emptied, T),
				At(site_tensor.ZeroRestriction.Read(R), J, empty, emptied),
				site_tensor.RestrictionTrans.At(ops, J, empty, emptied, T)))
	}),
})}

// ZeroTensorPowersRestrict — over a commutative ring every positive power of a zero tensor on a
// nonempty set of sites is a restriction of the same power of any tensor there: the power is again a
// zero tensor, hence a restriction of the empty diagonal, which is a restriction of every tensor.
var ZeroTensorPowersRestrict = zeroTensorPowersRestrictThm{family.Add(registry.ProofEntry{
	Name: "ZeroTensorPowersRestrict",
	Key:  "prop_452597c39bd6b3bf",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀n:num.",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"¬site_nonzero(R, T)",
			"0 < n",
		},
		Conclusion: "site_restriction(R, J, site_power(R, T, n), site_power(R, U, n))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		zeroPower := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀n:num. ∀y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"∀y:(B → num → num). T.coeff(y) = R.zero",
			},
			Conclusion: "site_power(R, T, suc(n)).coeff(y) = R.zero",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			n *Expr[Nat],
			onT, zero Fact,
			y *Arrow2[B, Nat, Nat],
		) {
			power := a.TermAs[SiteTensor[A, B]]("monoid_pow(site_product(R), site_unit(R), T, n)")
			a.Show(
				"a positive power has the zero tensor as its first factor",
				Simp(Fwd(SitePowerDef), Fwd(comm_monoid.MonoidPowDef)),
				By(
					zero,
					onT,
					At(site_tensor.PowerOn.Read(R), J, T, n),
					ProductWithZeroFactorIsZero.Read(R).At(J, T, power, y)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			n *Expr[Nat],
			nonempty, onT, onU, notNonzero, positive Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			zero := a.Have(
				"every coefficient of the tensor is zero",
				"∀x:(B → num → num). T.coeff(x) = R.zero",
				By(Normalized, notNonzero, site_tensor.SiteNonzeroDef.At(ops, T)))
			m, predecessor := a.ObtainAs[Nat](
				"the positive exponent is a successor",
				"∃m:num. n = suc(m)",
				ByArith(Normalized, positive, At(peano.Cases, n)))
			a.Do(predecessor.Rw())
			exponent := a.TermAs[Nat]("suc(m)")
			empty := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, ∅)")
			powerT := a.TermAs[SiteTensor[A, B]]("site_power(R, T, suc(m))")
			powerU := a.TermAs[SiteTensor[A, B]]("site_power(R, U, suc(m))")
			emptyDiagonal := GroupPremises(
				GroupPremises(onT, site_tensor.OnFinite.At(ops, J, T)), EmptyDiagonalIsZeroTensor.Read(R).At(J))
			onPowerT := a.Have(
				"the power of the zero tensor lies on the sites",
				"site_tensor_on(R, J, site_power(R, T, suc(m)))",
				By(onT, SitePowerDef.At(ops, T, exponent), At(site_tensor.PowerOn.Read(R), J, T, exponent)))
			onPowerU := a.Have(
				"the power of the other tensor lies on the sites",
				"site_tensor_on(R, J, site_power(R, U, suc(m)))",
				By(onU, SitePowerDef.At(ops, U, exponent), At(site_tensor.PowerOn.Read(R), J, U, exponent)))
			toEmpty := a.Have(
				"the zero power restricts to the empty diagonal",
				"site_restriction(R, J, site_power(R, T, suc(m)), site_diagonal(R, J, ∅))",
				By(
					emptyDiagonal,
					R,
					zero,
					onT,
					At(zeroPower, ops, J, T, m),
					onPowerT,
					At(site_tensor.ZeroRestriction.Read(R), J, powerT, empty)))
			a.Show(
				"pass through the empty diagonal",
				By(
					R,
					nonempty,
					onPowerU,
					toEmpty,
					EmptyDiagonalRestricts.At(ops, J, powerU),
					site_tensor.RestrictionTrans.At(ops, J, powerT, empty, powerU)))
		})
	}),
})}
