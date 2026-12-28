// label_same_coefficients.go — a tensor is a restriction of any tensor on the same sites with
// the same coefficients, whatever the labels the two carry beside their nonzero coefficients.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// SameCoefficientsRestriction — a tensor on J is a restriction of any tensor on J with the same
// coefficients. Where U has no choice of labels on J both tensors are zero (ZeroRestriction).
// Otherwise, w₀ one of U's choices, the map keeps each label of T that U has and sends the others
// to w₀'s, at the weight one or zero: a choice of T that leaves U's labels at a site is weighted
// zero, and there both coefficients vanish (RestrictionByWeightedLabelMap).
var SameCoefficientsRestriction = sameCoefficientsRestrictionThm{family.Add(registry.ProofEntry{
	Name: "SameCoefficientsRestriction",
	Key:  "prop_25d7be73305f93da",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"∀y:(B → num → num). T.coeff(y) = U.coeff(y)",
		},
		Conclusion: "site_restriction(R, J, T, U)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onT, onU, same Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		products := comm_ring.MulMonoidOn.Read(R)
		finiteSites := GroupPremises(onU, OnFinite.At(ring, J, U))
		a.Cases(a.TermAs[Bool]("∃w:(B → num → num). w ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)"))
		a.Otherwise(
			"U has no choice of labels on J, so U and T are zero",
			func(b *Argument, none Fact) {
				zero := b.Have(
					"every coefficient of U is zero",
					"∀y:(B → num → num). U.coeff(y) = R.zero",
					By(Normalized, none, onU, OnOffChoiceZero))
				b.Show(
					"and so is every coefficient of T",
					By(Normalized, same, zero, onT, onU, ZeroRestriction.Read(R).At(J, T, U)))
			})
		a.When(
			"U has a choice w₀ of labels on J",
			func(b *Argument, some Fact) {
				_, w0In := b.UnpackAs[Fun[B, Fun[Nat, Nat]]](some, "w₀")
				mapped := b.Have(
					"the map keeps the labels of T that U has and sends the others to w₀'s, labels of U",
					"∀s:B. ∀v:(num → num). s ∈ J ∧ v ∈ T.labels(s) ⇒ COND(v ∈ U.labels(s), v, w₀(s)) ∈ U.labels(s)",
					By(w0In, indexed_functions.IndexedFunctionsCoordinate))
				weights := b.Have(
					"the weights, one and zero, lie in the carrier",
					"∀s:B. ∀v:(num → num). COND(v ∈ U.labels(s), R.one, R.zero) ∈ R.carrier",
					By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R)))
				weighted := b.Have(
					"T's coefficient is U's at the mapped choice times the product of the weights",
					Statement{
						Binders:    "∀y:(B → num → num).",
						Hypotheses: []string{"y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)"},
						Conclusion: "T.coeff(y) = " +
							"module_sum(R.mul, R.one, J, λs:B. COND(y(s) ∈ U.labels(s), R.one, R.zero)) * " +
							"U.coeff(λs:B. COND(s ∈ J, COND(y(s) ∈ U.labels(s), y(s), w₀(s)), λk:num. 0))",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
						choice := c.Assume()
						weight := c.TermAs[Fun[B, A]]("λs:B. COND(y(s) ∈ U.labels(s), R.one, R.zero)")
						copied := c.TermAs[Fun[B, Fun[Nat, Nat]]](
							"λs:B. COND(s ∈ J, COND(y(s) ∈ U.labels(s), y(s), w₀(s)), λk:num. 0)")
						c.Cases(c.TermAs[Bool]("∀s:B. s ∈ J ⇒ y(s) ∈ U.labels(s)"))
						c.When(
							"y keeps to U's labels on J: every weight is one and the map keeps y",
							func(d *Argument, kept Fact) {
								one := d.Have(
									"the product of the weights is one",
									"module_sum(R.mul, R.one, J, λs:B. COND(y(s) ∈ U.labels(s), R.one, R.zero)) = R.one",
									By(kept, finiteSites, finite_sum.ModuleSumIdentity.Read(products).At(J, weight)))
								keeps := d.Have(
									"the mapped choice is y itself, which is λk. 0 off J",
									"(λs:B. COND(s ∈ J, COND(y(s) ∈ U.labels(s), y(s), w₀(s)), λk:num. 0)) = y",
									By(kept, choice, indexed_functions.IndexedFunctionsInactive))
								d.Show(
									"so the right side is U's coefficient at y, which is T's",
									keeps.Rw(),
									one.Rw(),
									ByArith(R, same.At(y), onT, onU, OnCoeffIn.Read(R).At(J, U, y), OnCoeffIn.Read(R).At(J, T, y)))
							})
						c.Otherwise(
							"y leaves U's labels at a site of J: the weight there is zero, and both coefficients vanish",
							func(d *Argument, leaves Fact) {
								s0, off := d.ObtainAs[B](
									"a site s₀ of J where y carries no label of U",
									"∃s:B. s ∈ J ∧ y(s) ∉ U.labels(s)",
									By(leaves))
								zero := d.Have(
									"the product of the weights is zero, the zero weight at s₀ absorbing the others",
									"module_sum(R.mul, R.one, J, λs:B. COND(y(s) ∈ U.labels(s), R.one, R.zero)) = R.zero",
									By(
										weights,
										off,
										finiteSites,
										comm_ring.MulLeftZeroOn.Read(R),
										finite_sum.ModuleSumAbsorbing.Read(products).At(J, s0, d.TermAs[A]("R.zero"), weight)))
								vanishes := d.Have(
									"y is no choice of U, so T's coefficient there is U's, zero",
									"T.coeff(y) = R.zero",
									By(
										same.At(y),
										off,
										OnOffChoiceZero.At(ring, J, U, y),
										indexed_functions.IndexedFunctionsCoordinate.At(
											J,
											d.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. λk:num. 0"),
											d.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("U.labels"),
											s0,
											y),
										onU))
								d.Show(
									"so both sides are zero",
									zero.Rw(),
									By(vanishes, onU, comm_ring.MulLeftZeroOn.Read(R), OnCoeffIn.Read(R).At(J, U, copied)))
							})
					}))
				b.Show(
					"so T is a restriction of U by the weighted label map",
					By(
						onT,
						onU,
						mapped,
						weights,
						weighted,
						RestrictionByWeightedLabelMap.Read(R).At(
							J,
							T,
							U,
							b.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. λv:(num → num). COND(v ∈ U.labels(s), v, w₀(s))"),
							b.TermAs[Fun2[B, Fun[Nat, Nat], A]]("λs:B. λv:(num → num). COND(v ∈ U.labels(s), R.one, R.zero)"))))
			})
	}),
})}
