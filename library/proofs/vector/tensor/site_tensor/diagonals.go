// diagonals.go — the laws of the diagonal tensors, which share one label among a set of sites: how
// a diagonal combines with other tensors, the diagonal every tensor restricts from, and, over a
// nonzero ring, that a diagonal with a label is nonzero, the unit tensor among them.
//
// The coefficient of a diagonal tensor at a choice of labels that is empty off the diagonal's legs.
//
// At a choice that is empty off L and carries a label of Λ at l, the diagonal reads one where the
// choice is constant on L and zero elsewhere.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// DiagonalProduct — the tensor product of two diagonals on the same sites
// is the diagonal on the pairs of their labels. At a site of S both sides
// carry the pairs of a label of L and a label of K, and off S the pair of
// λk. 0 with itself, which is λk. 0. At a choice z that pairs at each site
// a label of each factor, z is the site-by-site pairing of two families U
// and V, the product's coefficient is the two diagonals' coefficients at U
// and at V multiplied, and that product is the diagonal on the pairs read at
// the pairing; at any other choice both coefficients vanish, since the
// diagonal choice of a pair pairs at each site a label of each factor.
var DiagonalProduct = diagonalProductThm{family.Add(registry.ProofEntry{
	Name: "DiagonalProduct",
	Key:  "prop_2ab6e505df48386b",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S:set(B). ∀L K:set(num → num).",
		Conclusion: "site_product(R, site_diagonal(R, S, L), site_diagonal(R, S, K)) = " +
			"site_diagonal(R, S, «pairs»)",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{label_pair(u, v) | u, v | u ∈ L ∧ v ∈ K}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		pairOfChoices := ctx.Lemma("∀S:set(B). ∀u v:(num → num). ∀s:B. "+
			"    label_pair(COND(s ∈ S, u, λk:num. 0), COND(s ∈ S, v, λk:num. 0)) = "+
			"    COND(s ∈ S, label_pair(u, v), λk:num. 0)",
			func(a *Argument, S *Expr[Set[B]], u, v *Arrow[Nat, Nat], s *Expr[B]) {
				a.Show(
					"at a site of S both sides pair u with v, and elsewhere the pair of λk. 0 with itself is λk. 0",
					By(LabelPairZero))
			})
		pairingCoefficient := ctx.Lemma("∀R:comm_ring_on(A). "+
			"∀S:set(B). "+
			"∀L K:set(num → num). "+
			"∀U V:(B → num → num). "+
			"    site_diagonal(R, S, «pairs»).coeff(λs:B. label_pair(U(s), V(s))) = "+
			"    site_diagonal(R, S, L).coeff(U) * site_diagonal(R, S, K).coeff(V)",
			func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				S *Expr[Set[B]],
				L, K *Expr[Set[Fun[Nat, Nat]]],
				U, V *Arrow2[B, Nat, Nat],
			) {
				indicator := a.Have(
					"one or zero as a condition holds or fails: the product of two such is that of the conjunction",
					"∀a b:bool. COND(a, R.one, R.zero) * COND(b, R.one, R.zero) = COND(a ∧ b, R.one, R.zero)",
					By(
						comm_ring.MulLeftZeroOn.Read(R),
						comm_ring.MulRightZeroOn.Read(R),
						comm_ring.OneIn.Read(R),
						comm_ring.ZeroIn.Read(R),
						comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(R))))
				choices := a.Have(
					"the pairing of U and V is the diagonal choice of a pair of labels "+
						"exactly when U and V are diagonal choices of labels of L and of K",
					"(∃p:(num → num). p ∈ «pairs» ∧ ∀s:B. label_pair(U(s), V(s)) = COND(s ∈ S, p, λk:num. 0)) ⇔ "+
						"(∃l:(num → num). l ∈ L ∧ U = (λs:B. COND(s ∈ S, l, λk:num. 0))) ∧ "+
						"(∃l:(num → num). l ∈ K ∧ V = (λs:B. COND(s ∈ S, l, λk:num. 0)))",
					Derive(func(b *Argument) {
						b.Iff()
						b.Forward(
							"the pair is of labels u and v, and pairing is one-to-one at every site",
							func(c *Argument, diagonal Fact) {
								_, choice := c.Unpack(diagonal, "p")
								parts := c.Conjuncts(
									choice,
									"p is a pair of labels",
									"the pairing is p's diagonal choice")
								u, v, labels := c.Unpack2(parts[0], "u", "v")
								uv := c.Conjuncts(
									labels,
									"u is a label of L",
									"v is a label of K",
									"p pairs u with v")
								halves := c.Simplified(parts[1], Fwd(uv[2]), Rev(pairOfChoices), Fwd(LabelPairInjective))
								c.Show(
									"U and V are the diagonal choices of u and of v",
									SplitConj(
										Case(
											"U is the diagonal choice of u",
											Witness(u),
											By(halves, uv[0])),
										Case(
											"V is the diagonal choice of v",
											Witness(v),
											By(halves, uv[1]))))
							})
						b.Backward(
							"the diagonal choices of l and m pair to the diagonal choice of the pair of l and m",
							func(c *Argument, both Fact) {
								sides := c.Conjuncts(
									both,
									"U is the diagonal choice of a label of L",
									"V is the diagonal choice of a label of K")
								_, first := c.Unpack(sides[0], "l")
								_, second := c.Unpack(sides[1], "m")
								lParts := c.Conjuncts(
									first,
									"l is a label of L",
									"U is its diagonal choice")
								mParts := c.Conjuncts(
									second,
									"m is a label of K",
									"V is its diagonal choice")
								c.Take(c.Term("label_pair(l, m)"))
								c.Show(
									"the pair of l and m is a pair of labels, and its diagonal choice is the pairing",
									Simp(Fwd(lParts[1]), Fwd(mParts[1]), Fwd(pairOfChoices)),
									By(lParts[0], mParts[0]))
							})
					}))
				a.Show(
					"read by the definition each coefficient is one or zero as its "+
						"condition holds, and the conditions on the right together are the left's",
					Simp(Fwd(SiteDiagonalDef), Fwd(SiteCoeffDef)),
					Simp(Fwd(indicator), Rev(choices)),
					TrivialNormalized())
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			S *Expr[Set[B]],
			L, K *Expr[Set[Fun[Nat, Nat]]],
		) {
			labels := a.Have(
				"the two tensors have the same labels at every site",
				"∀s:B. "+
					"    site_product(R, site_diagonal(R, S, L), site_diagonal(R, S, K)).labels(s) = "+
					"    site_diagonal(R, S, «pairs»).labels(s)",
				Derive(func(b *Argument) {
					b.FixAs[B]()
					b.Do(Simp(Fwd(SiteProductDef), Fwd(SiteDiagonalDef), Fwd(SiteLabelsDef)))
					b.Cases(b.Term("s ∈ S"))
					b.When(
						"at a site of S both are the pairs of a label of L and a label of K",
						func(c *Argument, inS Fact) {
							c.Show(
								"the diagonals' labels there are L and K",
								By(inS))
						})
					b.Otherwise(
						"off S both factors have the one label λk. 0, whose pair with itself is λk. 0",
						func(c *Argument, offS Fact) {
							c.Show(
								"so the one pair is λk. 0, the diagonal's one label there",
								BySets(offS, LabelPairZero))
						})
				}))
			coefficients := a.Have(
				"the two tensors have the same coefficient at every choice of labels",
				"∀z:(B → num → num). "+
					"    site_product(R, site_diagonal(R, S, L), site_diagonal(R, S, K)).coeff(z) = "+
					"    site_diagonal(R, S, «pairs»).coeff(z)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[B, Fun[Nat, Nat]]]()
					b.Do(Simp(Fwd(SiteProductDef), Fwd(SiteDiagonalDef), Fwd(SiteCoeffDef)))
					b.Cases(b.Term("∀s:B. ∃u v:(num → num). " +
						"    u ∈ COND(s ∈ S, L, {λk:num. 0}) ∧ v ∈ COND(s ∈ S, K, {λk:num. 0}) ∧ z(s) = label_pair(u, v)"))
					b.When(
						"z pairs at each site a label of each diagonal",
						func(c *Argument, choice Fact) {
							_, _, families := c.Obtain2As[Fun[B, Fun[Nat, Nat]], Fun[B, Fun[Nat, Nat]]](
								"the labels z pairs form two families U and V, and z is their pairing",
								"∃U V:(B → num → num). "+
									"    (∀s:B. U(s) ∈ COND(s ∈ S, L, {λk:num. 0}) ∧ V(s) ∈ COND(s ∈ S, K, {λk:num. 0})) ∧ "+
									"    z = (λs:B. label_pair(U(s), V(s)))",
								By(choice))
							parts := c.Conjuncts(
								families,
								"U and V choose labels of the two diagonals",
								"z pairs U with V")
							c.Show(
								"z is a choice of pairs whose halves are U and V, and "+
									"the diagonal on the pairs at their pairing is the product",
								Simp(Fwd(choice), Fwd(parts[1]), Fwd(LabelPairEval)),
								By(R, pairingCoefficient))
						})
					b.Otherwise(
						"z does not pair a label of each diagonal at every site",
						func(c *Argument, noChoice Fact) {
							choiceOfPairs := c.Have(
								"the diagonal choice of a pair of labels pairs at each site a label of each diagonal",
								Statement{
									Hypotheses: []string{
										"∃p:(num → num). p ∈ «pairs» ∧ z = (λs:B. COND(s ∈ S, p, λk:num. 0))",
									},
									Conclusion: "∀s:B. ∃u v:(num → num). " +
										"    u ∈ COND(s ∈ S, L, {λk:num. 0}) ∧ v ∈ COND(s ∈ S, K, {λk:num. 0}) ∧ z(s) = label_pair(u, v)",
								},
								Derive(func(d *Argument) {
									diagonal := d.Assume()
									_, choice := d.Unpack(diagonal, "p")
									parts := d.Conjuncts(
										choice,
										"p is a pair of labels",
										"z is p's diagonal choice")
									_, _, labels := d.Unpack2(parts[0], "u", "v")
									uv := d.Conjuncts(
										labels,
										"u is a label of L",
										"v is a label of K",
										"p pairs u with v")
									d.Do(parts[1].Rw(), uv[2].Rw(), Simp(Rev(pairOfChoices)))
									d.FixAs[B]()
									d.Take(d.Term("COND(s ∈ S, u, λk:num. 0)"))
									d.Take(d.Term("COND(s ∈ S, v, λk:num. 0)"))
									d.Show(
										"at s, the diagonal choices of u and v, which lie among the labels of the two diagonals",
										BySets(uv[0], uv[1]))
								}))
							noDiagonal := c.Have(
								"so z is the diagonal choice of no pair of labels",
								"¬∃p:(num → num). p ∈ «pairs» ∧ z = (λs:B. COND(s ∈ S, p, λk:num. 0))",
								By(noChoice, choiceOfPairs))
							c.Show(
								"both coefficients are zero",
								Simp(Fwd(noChoice), Fwd(noDiagonal)),
								Basic())
						})
				}))
			a.Show(
				"tensors with the same labels and coefficients are equal",
				By(labels, coefficients, SiteTensorData.Ext))
		})
	}),
})}

// DiagonalDirectSum — on a nonempty set of sites, the direct sum of the
// diagonals with labels L and K is the diagonal whose labels are those of L
// tagged 0 and those of K tagged 1. Both tensors carry these tagged labels at
// each site of the set and λk. 0 elsewhere. At a choice z tagged 0 throughout,
// with labels of L, the direct sum's coefficient is the first diagonal's at the
// odd halves of z, and those halves are the diagonal choice of a label l of L
// exactly when z is the diagonal choice of l tagged 0; a choice the diagonal
// takes at a tagged label m carries m at a site of the set, so m is tagged 0
// there and its odd halves are a label of L. Tagged 1 likewise with K. At any
// other choice the direct sum's coefficient is zero, and so is the diagonal's:
// a diagonal choice of a label tagged 0 passes the first test, one tagged 1
// the second.
var DiagonalDirectSum = diagonalDirectSumThm{family.Add(registry.ProofEntry{
	Name: "DiagonalDirectSum",
	Key:  "prop_db64c8be62acd6ae",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀L K:set(num → num).",
		Hypotheses: []string{
			"J ≠ ∅",
		},
		Conclusion: "site_direct_sum(R, J, site_diagonal(R, J, L), site_diagonal(R, J, K)) = " +
			"site_diagonal(R, J, «tagged»)",
		Abbrev: Abbrev{
			{Name: "tagged", Text: "{label_pair(number_label(0), u) | u | u ∈ L} ∪ " +
				"{label_pair(number_label(1), v) | v | v ∈ K}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		halves := ctx.Lemma(Statement{
			Binders: "∀J:set(B). ∀t l:(num → num). ∀z:(B → num → num).",
			Hypotheses: []string{
				"∀s:B. s ∈ J ⇒ ∃u:(num → num). z(s) = label_pair(t, u)",
				"∀s:B. s ∉ J ⇒ z(s) = (λk:num. 0)",
			},
			Conclusion: "(λs:B. λk:num. z(s)(2 * k + 1)) = (λs:B. COND(s ∈ J, l, λk:num. 0)) ⇔ " +
				"z = (λs:B. COND(s ∈ J, label_pair(t, l), λk:num. 0))",
		}, func(
			a *Argument,
			J *Expr[Set[B]],
			t, l *Arrow[Nat, Nat],
			z *Arrow2[B, Nat, Nat],
			tagged, offJ Fact,
		) {
			a.Iff()
			a.Forward(
				"at a site of J, z carries t paired with the label its odd halves read, and that label is l",
				func(b *Argument, oddHalves Fact) {
					onJ := b.Have(
						"at each site of J, z carries the pair of t with l",
						"∀s:B. s ∈ J ⇒ z(s) = label_pair(t, l)",
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							inJ := c.Assume()
							_, at := c.UnpackAs[Fun[Nat, Nat]](GroupPremises(inJ, tagged.At(s)), "u")
							same := c.Have(
								"the odd places of the pair of t with u read u, and the odd halves of z read l there",
								"u = l",
								Funext(),
								By(Normalized, oddHalves, at, inJ, LabelPairEval))
							c.Show(
								"so z carries the pair of t with l at s",
								By(Normalized, same, at))
						}))
					b.Show(
						"site by site: the pair of t with l on J, and λk. 0 off J",
						Funext(),
						By(Normalized, onJ, offJ))
				})
			a.Backward(
				"the odd places of the pair of t with l read l, and those of λk. 0 read 0",
				func(b *Argument, diagonal Fact) {
					b.Show(
						"place by place, by the reading of a pair of labels",
						Funext(),
						By(diagonal, LabelPairEval))
				})
		})
		uniform := ctx.Lemma(Statement{
			Binders: "∀J:set(B). ∀L M:set(num → num). ∀t:(num → num). ∀z:(B → num → num).",
			Hypotheses: []string{
				"J ≠ ∅",
				"∀u:(num → num). u ∈ L ⇒ label_pair(t, u) ∈ M",
				"∀s:B. s ∈ J ⇒ ∃u:(num → num). u ∈ L ∧ z(s) = label_pair(t, u)",
				"∀s:B. s ∉ J ⇒ z(s) = (λk:num. 0)",
			},
			Conclusion: "(∃l:(num → num). " +
				"    l ∈ L ∧ (λs:B. λk:num. z(s)(2 * k + 1)) = (λs:B. COND(s ∈ J, l, λk:num. 0))) ⇔ " +
				"(∃m:(num → num). m ∈ M ∧ z = (λs:B. COND(s ∈ J, m, λk:num. 0)))",
		}, func(
			a *Argument,
			J *Expr[Set[B]],
			L, M *Expr[Set[Fun[Nat, Nat]]],
			t *Arrow[Nat, Nat],
			z *Arrow2[B, Nat, Nat],
			nonempty, into, labelled, offJ Fact,
		) {
			tagged := a.Have(
				"z carries a label paired after t at every site of J",
				"∀s:B. s ∈ J ⇒ ∃u:(num → num). z(s) = label_pair(t, u)",
				By(Normalized, labelled))
			a.Iff()
			a.Forward(
				"if the odd halves of z are the diagonal choice of "+
					"l, then z is the diagonal choice of l paired after t",
				func(b *Argument, found Fact) {
					l, picked := b.UnpackAs[Fun[Nat, Nat]](found, "l")
					b.Take(b.Term("label_pair(t, l)"))
					b.Show(
						"l paired after t lies in M, and z is its diagonal choice",
						By(into, picked, tagged, offJ, At(halves, J, t, l, z)))
				})
			a.Backward(
				"if z is the diagonal choice of m, then m is what z "+
					"carries at a site of J: a label u of L paired after t",
				func(b *Argument, found Fact) {
					_, picked := b.UnpackAs[Fun[Nat, Nat]](found, "m")
					diagonal := b.Conjuncts(
						picked,
						"m is a label of M",
						"z is its diagonal choice")[1]
					site, inJ := b.ObtainAs[B](
						"J has a site a",
						"∃a:B. a ∈ J",
						By(nonempty, set_basic.MemberNotEmpty))
					u, atSite := b.UnpackAs[Fun[Nat, Nat]](GroupPremises(inJ, labelled.At(site)), "u")
					carried := b.Conjuncts(
						atSite,
						"u is a label of L",
						"z carries u paired after t at a")
					pairing := b.Have(
						"so m, the label z carries at a, is u paired after t",
						"m = label_pair(t, u)",
						By(inJ, diagonal, carried[1]))
					b.Take(u)
					b.Show(
						"u lies in L, and the odd halves of z are its diagonal choice",
						By(carried[0], tagged, offJ, pairing, diagonal, At(halves, J, t, u, z)))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			L, K *Expr[Set[Fun[Nat, Nat]]],
			nonempty Fact,
		) {
			taggedLabels := a.TermAs[Set[Fun[Nat, Nat]]]("«tagged»")
			intoFirst := a.Have(
				"a label of L tagged 0 is a tagged label",
				"∀u:(num → num). u ∈ L ⇒ label_pair(number_label(0), u) ∈ «tagged»",
				BySets())
			intoSecond := a.Have(
				"and so is a label of K tagged 1",
				"∀v:(num → num). v ∈ K ⇒ label_pair(number_label(1), v) ∈ «tagged»",
				BySets())
			labels := a.Have(
				"the two tensors have the same labels at every site: "+
					"the tagged labels at a site of J, and λk. 0 elsewhere",
				"∀s:B. "+
					"    site_direct_sum(R, J, site_diagonal(R, J, L), site_diagonal(R, J, K)).labels(s) = "+
					"    site_diagonal(R, J, «tagged»).labels(s)",
				a.ForEach(func(_ *Expr[B]) Action {
					return Chain(Simp(Fwd(SiteDirectSumDef)), Basic())
				}))
			coefficients := a.Have(
				"the two tensors have the same coefficient at every choice of labels",
				"∀z:(B → num → num). "+
					"    site_direct_sum(R, J, site_diagonal(R, J, L), site_diagonal(R, J, K)).coeff(z) = "+
					"    site_diagonal(R, J, «tagged»).coeff(z)",
				Derive(func(b *Argument) {
					z := b.FixAs[Fun[B, Fun[Nat, Nat]]]("z")
					b.Do(Simp(Fwd(SiteDirectSumDef)))
					b.Cases(b.Term("(∀s:B. " +
						"    s ∈ J ⇒ " +
						"    ∃u:(num → num). u ∈ COND(s ∈ J, L, {λk:num. 0}) ∧ z(s) = label_pair(number_label(0), u)) ∧ " +
						"(∀s:B. s ∉ J ⇒ z(s) = (λk:num. 0))"))
					b.When(
						"z passes the first test: a label of L tagged 0 at every site of J, and λk. 0 elsewhere",
						func(c *Argument, first Fact) {
							labelled := c.Have(
								"at each site of J, z carries a label of L tagged 0",
								"∀s:B. s ∈ J ⇒ ∃u:(num → num). u ∈ L ∧ z(s) = label_pair(number_label(0), u)",
								By(first))
							conditions := c.Have(
								"the odd halves of z are the diagonal choice of a label of "+
									"L exactly when z is the diagonal choice of a tagged label",
								"(∃l:(num → num). l ∈ L ∧ (λs:B. λk:num. z(s)(2 * k + 1)) = (λs:B. COND(s ∈ J, l, λk:num. 0))) ⇔ "+
									"(∃m:(num → num). m ∈ «tagged» ∧ z = (λs:B. COND(s ∈ J, m, λk:num. 0)))",
								By(
									nonempty,
									intoFirst,
									labelled,
									first,
									At(uniform, J, L, taggedLabels, c.TermAs[Fun[Nat, Nat]]("number_label(0)"), z)))
							c.Show(
								"so the first diagonal's coefficient at the odd halves of z is the tagged diagonal's at z",
								Simp(Fwd(conditions)),
								Refl())
						})
					b.Otherwise(
						"z fails the first test",
						func(c *Argument, notFirst Fact) {
							c.Cases(c.Term("(∀s:B. " +
								"    s ∈ J ⇒ " +
								"    ∃v:(num → num). v ∈ COND(s ∈ J, K, {λk:num. 0}) ∧ z(s) = label_pair(number_label(1), v)) ∧ " +
								"(∀s:B. s ∉ J ⇒ z(s) = (λk:num. 0))"))
							c.When(
								"z passes the second test: a label of K tagged 1 at every site of J, and λk. 0 elsewhere",
								func(d *Argument, second Fact) {
									labelled := d.Have(
										"at each site of J, z carries a label of K tagged 1",
										"∀s:B. s ∈ J ⇒ ∃v:(num → num). v ∈ K ∧ z(s) = label_pair(number_label(1), v)",
										By(second))
									conditions := d.Have(
										"the odd halves of z are the diagonal choice of a label of "+
											"K exactly when z is the diagonal choice of a tagged label",
										"(∃l:(num → num). l ∈ K ∧ (λs:B. λk:num. z(s)(2 * k + 1)) = (λs:B. COND(s ∈ J, l, λk:num. 0))) ⇔ "+
											"(∃m:(num → num). m ∈ «tagged» ∧ z = (λs:B. COND(s ∈ J, m, λk:num. 0)))",
										By(
											nonempty,
											intoSecond,
											labelled,
											second,
											At(uniform, J, K, taggedLabels, d.TermAs[Fun[Nat, Nat]]("number_label(1)"), z)))
									d.Show(
										"so the second diagonal's coefficient at the odd halves of z is the tagged diagonal's at z",
										Simp(Fwd(conditions)),
										Refl())
								})
							c.Otherwise(
								"z fails the second test too",
								func(d *Argument, notSecond Fact) {
									d.Cases(d.Term("∃m:(num → num). m ∈ «tagged» ∧ z = (λs:B. COND(s ∈ J, m, λk:num. 0))"))
									d.When(
										"z cannot be the diagonal choice of a tagged label m",
										func(e *Argument, found Fact) {
											_, picked := e.UnpackAs[Fun[Nat, Nat]](found, "m")
											parts := e.Conjuncts(
												picked,
												"m is a tagged label",
												"z is its diagonal choice")
											notFirstBlock := e.Have(
												"m is no label of L tagged 0, for z would then pass the first test",
												"m ∉ {label_pair(number_label(0), u) | u | u ∈ L}",
												By(notFirst, parts[1]))
											notSecondBlock := e.Have(
												"nor a label of K tagged 1, for z would then pass the second",
												"m ∉ {label_pair(number_label(1), v) | v | v ∈ K}",
												By(notSecond, parts[1]))
											e.Show(
												"yet a tagged label is one or the other",
												By(parts[0], notFirstBlock, notSecondBlock, set_basic.InUnion))
										})
									d.Otherwise(
										"so both coefficients are zero",
										func(e *Argument, none Fact) {
											e.Show(
												"the direct sum's, z failing both tests, and the tagged diagonal's, z being no diagonal choice",
												Simp(Fwd(notFirst), Fwd(notSecond), Fwd(none)),
												Basic())
										})
								})
						})
				}))
			a.Show(
				"tensors with the same labels and coefficients are equal",
				By(labels, coefficients, SiteTensorData.Ext))
		})
	}),
})}

// UnitDiagonal — the unit tensor is the diagonal with the one label λk. 0, on
// any set of sites S: both carry that one label at every site, and the diagonal
// choice of λk. 0 is λk. 0 at every site, where both coefficients are one.
var UnitDiagonal = unitDiagonalThm{family.Add(registry.ProofEntry{
	Name: "UnitDiagonal",
	Key:  "prop_3be58117887b6186",
	Build: family.Theorem("∀R:ring_ops(A). ∀S:set(B). site_unit(R) = site_diagonal(R, S, {λk:num. 0})",
		func(a *Argument, R *Expr[RingOps[A]], S *Expr[Set[B]]) {
			a.Show(
				"the labels are λk. 0 at every site, and the one diagonal choice is λk. 0 at every site",
				Simp(Fwd(SiteUnitDef), Fwd(SiteDiagonalDef)),
				BySets())
		}),
})}

// DiagonalSingletonUnit — on a finite set of sites J containing S, the
// diagonal on S with the one label l and the unit tensor are restrictions of
// each other. The unit is the diagonal on S with the one label λk. 0
// (UnitDiagonal), and of two diagonals on S with one label each, each is a
// restriction of the other (DiagonalBelow, both ways).
var DiagonalSingletonUnit = diagonalSingletonUnitThm{family.Add(registry.ProofEntry{
	Name: "DiagonalSingletonUnit",
	Key:  "prop_76d93a40ba1aea3",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀l:(num → num).",
		Hypotheses: []string{
			"finite(J)",
			"S ⊆ J",
		},
		Conclusion: "site_restriction(R, J, site_diagonal(R, S, {l}), site_unit(R)) ∧ " +
			"site_restriction(R, J, site_unit(R), site_diagonal(R, S, {l}))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		l *Arrow[Nat, Nat],
		finiteJ, inside Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R") // the ring_ops term R, for the members bound at ring_ops
		one, zero := a.TermAs[Set[Fun[Nat, Nat]]]("{l}"), a.TermAs[Set[Fun[Nat, Nat]]]("{λk:num. 0}")
		singletons := a.Have(
			"{l} and {λk. 0} are finite and not empty, and each has as many labels as the other, one",
			"finite({l}) ∧ "+
				"finite({λk:num. 0}) ∧ "+
				"{l} ≠ ∅ ∧ "+
				"{λk:num. 0} ≠ ∅ ∧ "+
				"card({l}) ≤ card({λk:num. 0}) ∧ "+
				"card({λk:num. 0}) ≤ card({l})",
			By(finite_set.FiniteSing, cardinality.CardSing, set_algebra.InsertNotEmpty, nat_order.LessEqRefl))
		a.Show(
			"the unit is the diagonal with the one label λk. 0, and "+
				"two diagonals with one label each restrict to each other",
			By(
				Normalized,
				finiteJ,
				inside,
				singletons,
				At(UnitDiagonal, ring, S),
				Read(DiagonalBelow, R).At(J, S, one, zero),
				Read(DiagonalBelow, R).At(J, S, zero, one)))
	}),
})}

// DiagonalBelow — on a finite set of sites J containing S, the diagonal on S
// with the labels L is a restriction of the diagonal with the labels K when L
// is not empty and has no more labels than K. An injection ψ of L into K gives
// the label map of RestrictionByLabelMap: ψ at a site of S, λk. 0 at any other.
// A choice y of the smaller diagonal's labels is a diagonal choice exactly when
// its image is one. The image of the diagonal choice of l is that of ψ(l); and
// when the image is the diagonal choice of some m, ψ(y(s)) = m at every site s
// of S, so y, ψ being one-to-one on L, takes one label on S and is its diagonal
// choice — with S empty, the diagonal choice of any label of L, which is where
// L ≠ ∅ is needed. So the two coefficients, one or zero as the choice is
// diagonal or not, agree.
var DiagonalBelow = diagonalBelowThm{family.Add(registry.ProofEntry{
	Name: "DiagonalBelow",
	Key:  "prop_d56e47d93caf66f9",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀L K:set(num → num).",
		Hypotheses: []string{
			"finite(J)",
			"S ⊆ J",
			"finite(L)",
			"finite(K)",
			"L ≠ ∅",
			"card(L) ≤ card(K)",
		},
		Conclusion: "site_restriction(R, J, site_diagonal(R, S, L), site_diagonal(R, S, K))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		constantChoice := ctx.Lemma(Statement{
			Binders: "∀S:set(B). ∀L:set(num → num). ∀y:(B → num → num).",
			Hypotheses: []string{
				"L ≠ ∅",
				"∀s:B. s ∈ S ⇒ y(s) ∈ L",
				"∀s:B. s ∉ S ⇒ y(s) = λk:num. 0",
				"∀s t:B. s ∈ S ∧ t ∈ S ⇒ y(s) = y(t)",
			},
			Conclusion: "∃l:(num → num). l ∈ L ∧ y = λs:B. COND(s ∈ S, l, λk:num. 0)",
		}, func(
			a *Argument,
			S *Expr[Set[B]],
			L *Expr[Set[Fun[Nat, Nat]]],
			y *Arrow[B, Fun[Nat, Nat]],
			nonempty, onS, offS, constant Fact,
		) {
			a.Cases(a.Term("∃s:B. s ∈ S"))
			a.When(
				"S has a site s₀, and y takes its label y(s₀) at every site of S",
				func(b *Argument, site Fact) {
					s0, inS := b.UnpackAs[B](site, "s₀")
					b.Take(y.Apply(s0))
					b.Show(
						"y(s₀) is a label of L, and y is y(s₀) on S and λk. 0 elsewhere",
						By(inS, onS, offS, constant))
				})
			a.Otherwise(
				"S has no site, so y is λk. 0 at every site",
				func(b *Argument, noSite Fact) {
					l, inL := b.ObtainAs[Fun[Nat, Nat]](
						"L is not empty: it has a label l",
						"∃l:(num → num). l ∈ L",
						By(nonempty, set_basic.MemberNotEmpty))
					b.Take(l)
					b.Show(
						"y is the diagonal choice of l, which is λk. 0 at every site",
						By(Normalized, noSite, offS, inL))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J, S *Expr[Set[B]],
			L, K *Expr[Set[Fun[Nat, Nat]]],
			finiteJ, inside, finiteL, finiteK, nonempty, fewer Fact,
		) {
			ψ, injection := a.ObtainAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
				"L has no more labels than K: an injection ψ of L into K",
				"∃ψ:((num → num) → num → num). image(ψ, L) ⊆ K ∧ injective_on(L, ψ)",
				By(finiteL, finiteK, fewer, cardinality.CardLeInj.At(L, K)))
			parts := a.Conjuncts(
				injection,
				"ψ sends L into K",
				"ψ is one-to-one on L")
			intoK, injective := parts[0], parts[1]
			labels := a.Have(
				"a label u of the smaller diagonal goes to ψ(u) at a "+
					"site of S and to λk. 0 elsewhere, a label of the larger",
				Statement{
					Binders:    "∀s:B. ∀u:(num → num).",
					Hypotheses: []string{"u ∈ site_diagonal(R, S, L).labels(s)"},
					Conclusion: "COND(s ∈ S, ψ(u), λk:num. 0) ∈ site_diagonal(R, S, K).labels(s)",
				},
				Simp(Fwd(SiteDiagonalDef), Fwd(SiteLabelsDef)),
				Derive(func(b *Argument) {
					b.FixAs[B]()
					b.FixAs[Fun[Nat, Nat]]()
					b.Cases(b.Term("s ∈ S"))
					b.When(
						"at a site of S the labels are L and K, and ψ sends L into K",
						func(c *Argument, inS Fact) {
							c.Show(
								"ψ(u) is a label of K",
								By(inS, intoK, set_image.ImageSubsetIff))
						})
					b.Otherwise(
						"off S both diagonals have the one label λk. 0",
						func(c *Argument, offS Fact) {
							c.Show(
								"λk. 0 is the larger diagonal's label there",
								By(offS, set_basic.InSing))
						})
				}))
			coefficients := a.Have(
				"at a choice y of the smaller diagonal's labels its coefficient is the larger's at the image of y",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ indexed_functions(J, λs:B. λk:num. 0, site_diagonal(R, S, L).labels)"},
					Conclusion: "site_diagonal(R, S, L).coeff(y) = " +
						"site_diagonal(R, S, K).coeff(λs:B. COND(s ∈ J, COND(s ∈ S, ψ(y(s)), λk:num. 0), λk:num. 0))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[B, Fun[Nat, Nat]]]()
					choice := b.Unfolded(b.Assume(), indexed_functions.IndexedFunctionsDef)
					labelsOfY := b.Have(
						"y is a label of L at each site of S, which lies in J, and λk. 0 at every other site",
						"(∀s:B. s ∈ S ⇒ y(s) ∈ L) ∧ (∀s:B. s ∉ S ⇒ y(s) = λk:num. 0)",
						BySets(choice, inside))
					image := b.Have(
						"so the image of y is ψ(y(s)) at a site s of S and λk. 0 elsewhere",
						"(λs:B. COND(s ∈ J, COND(s ∈ S, ψ(y(s)), λk:num. 0), λk:num. 0)) = "+
							"(λs:B. COND(s ∈ S, ψ(y(s)), λk:num. 0))",
						BySets(inside))
					choices := b.Have(
						"y is the diagonal choice of a label of L exactly when its image is that of a label of K",
						"(∃l:(num → num). l ∈ L ∧ y = (λs:B. COND(s ∈ S, l, λk:num. 0))) ⇔ "+
							"(∃m:(num → num). "+
							"    m ∈ K ∧ (λs:B. COND(s ∈ S, ψ(y(s)), λk:num. 0)) = (λs:B. COND(s ∈ S, m, λk:num. 0)))",
						Derive(func(c *Argument) {
							c.Iff()
							c.Forward(
								"the image of the diagonal choice of l is the diagonal choice of ψ(l), a label of K",
								func(d *Argument, diagonal Fact) {
									_, choiceOfL := d.UnpackAs[Fun[Nat, Nat]](diagonal, "l")
									d.Take(d.TermAs[Fun[Nat, Nat]]("ψ(l)"))
									d.Show(
										"ψ(l) lies in K, and the image of y is ψ(l) at every site of S",
										By(intoK, choiceOfL, set_image.ImageSubsetIff))
								})
							c.Backward(
								"an image that is the diagonal choice of m makes y constant on S, a diagonal choice",
								func(d *Argument, imageDiagonal Fact) {
									_, choiceOfM := d.UnpackAs[Fun[Nat, Nat]](imageDiagonal, "m")
									constant := d.Have(
										"ψ(y(s)) = m at every site s of S, and ψ is one-to-one on L, so y takes one label on S",
										"∀s t:B. s ∈ S ∧ t ∈ S ⇒ y(s) = y(t)",
										By(injective, choiceOfM, labelsOfY, functions.InjectiveOnDef.At(L, ψ)))
									d.Show(
										"a choice of labels of L constant on S is a diagonal choice",
										By(constantChoice, nonempty, labelsOfY, constant))
								})
						}))
					b.Show(
						"each coefficient is one or zero as its choice is diagonal or not, and the two conditions agree",
						Simp(Fwd(SiteDiagonalDef), Fwd(SiteCoeffDef), Fwd(image), Fwd(choices)),
						Refl())
				}))
			a.Show(
				"the smaller diagonal is the larger with its labels renamed",
				By(
					finiteJ,
					inside,
					finiteL,
					finiteK,
					labels,
					coefficients,
					Read(DiagonalOn, R).At(J, S, L),
					Read(DiagonalOn, R).At(J, S, K),
					Read(RestrictionByLabelMap, R).At(
						J,
						a.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, L)"),
						a.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, K)"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. λu:(num → num). COND(s ∈ S, ψ(u), λk:num. 0)"))))
		})
	}),
})}

// DiagonalWordSum — a sum against the coefficients of a diagonal on finitely
// many sites, at least one, is a sum over its labels: only the constant words
// carry a coefficient, it is one, and a label is read back off its constant
// word at any site.
var DiagonalWordSum = diagonalWordSumThm{family.Add(registry.ProofEntry{
	Name: "DiagonalWordSum",
	Key:  "prop_e4415816ded0e169",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀L:set(num → num). ∀F:((B → num → num) → A).",
		Hypotheses: []string{
			"finite(J)",
			"J ≠ ∅",
			"finite(L)",
			"∀w:(B → num → num). F(w) ∈ R.carrier",
		},
		Conclusion: "module_sum(R.add, " +
			"    R.zero, " +
			"    «words»(site_diagonal(R, J, L)), " +
			"    λw:(B → num → num). F(w) * site_diagonal(R, J, L).coeff(w)) = " +
			"module_sum(R.add, R.zero, L, λu:(num → num). F(«constantWord»(u)))",
		Abbrev: Abbrev{
			{Name: "words", Text: "λX:site_tensor(A, B). indexed_functions(J, λs:B. λk:num. 0, X.labels)"},
			{Name: "constantWord", Text: "λu:(num → num). λs:B. COND(s ∈ J, u, λk:num. 0)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		L *Expr[Set[Fun[Nat, Nat]]],
		F *Arrow[Fun2[B, Nat, Nat], A],
		finiteJ, nonempty, finiteL, valuesIn Fact,
	) {
		constants := a.TermAs[Set[Fun2[B, Nat, Nat]]]("image(«constantWord», L)")
		summand := a.TermAs[Fun[Fun2[B, Nat, Nat], A]](
			"λw:(B → num → num). F(w) * site_diagonal(R, J, L).coeff(w)")
		diagonalOn := a.Have(
			"the diagonal is a tensor on J",
			"site_tensor_on(R, J, site_diagonal(R, J, L))",
			ByStructure(R, finiteJ, finiteL, set_order.SubsetRefl.At(J)))
		wordsFinite := a.Have(
			"the diagonal has finitely many words",
			"finite(«words»(site_diagonal(R, J, L)))",
			ByIndex(
				OnLabelsFinite.Read(diagonalOn),
				At(
					OnFinite.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
					a.TermAs[RingOps[A]]("R"),
					J,
					a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, L)"))))
		constantsAreWords := a.Have(
			"each constant word is a word of the diagonal",
			"image(«constantWord», L) ⊆ «words»(site_diagonal(R, J, L))",
			Simp(
				Fwd(SiteDiagonalDef),
				Fwd(SiteLabelsDef),
				Fwd(set_basic.SubsetDef.Inst[Fun2[B, Nat, Nat]]()),
				Fwd(set_basic.InImage.Inst(
					TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindB[Fun2[B, Nat, Nat]]())),
				Fwd(indexed_functions.IndexedFunctionsDef)),
			SetTacLegacy())
		summandsIn := a.Have(
			"each weighted coefficient lies in the ring",
			"∀w:(B → num → num). F(w) * site_diagonal(R, J, L).coeff(w) ∈ R.carrier",
			Derive(func(b *Argument) {
				w := b.FixAs[Fun2[B, Nat, Nat]]("w")
				b.Show(
					"a product of two elements of the ring",
					By(
						diagonalOn,
						At(valuesIn, w),
						OnCoeffIn.Read(R).At(J, b.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, L)"), w),
						At(comm_ring.MulIn.Read(R), b.TermAs[A]("F(w)"), b.TermAs[A]("site_diagonal(R, J, L).coeff(w)"))))
			}))
		vanishesOffConstants := a.Have(
			"a word of the diagonal that is no constant word contributes zero",
			Statement{
				Binders: "∀w:(B → num → num).",
				Hypotheses: []string{
					"w ∈ «words»(site_diagonal(R, J, L))",
					"w ∉ image(«constantWord», L)",
				},
				Conclusion: "F(w) * site_diagonal(R, J, L).coeff(w) = R.zero",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Fun2[B, Nat, Nat]]("w")
				outside := b.Assume()
				zero := b.Have(
					"its coefficient is zero",
					"site_diagonal(R, J, L).coeff(w) = R.zero",
					Simp(Fwd(SiteDiagonalDef), Fwd(SiteCoeffDef)),
					By(
						outside,
						set_basic.InImage.At(b.TermAs[Fun3[Fun[Nat, Nat], B, Nat, Nat]]("«constantWord»"), L, w)))
				b.Show(
					"and a zero coefficient makes the summand zero",
					By(zero, At(valuesIn, w), At(comm_ring.MulRightZeroOn.Read(R), b.TermAs[A]("F(w)"))))
			}))
		coefficientOne := a.Have(
			"the diagonal's coefficient at a constant word is one",
			"∀u:(num → num). u ∈ L ⇒ site_diagonal(R, J, L).coeff(«constantWord»(u)) = R.one",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("u")
				label := b.Assume()
				b.Show(
					"by the definition of the diagonal",
					Simp(Fwd(SiteDiagonalDef), Fwd(SiteCoeffDef)),
					By(label))
			}))
		constantWordInjective := a.Have(
			"a label is read back off its constant word at any site of J",
			"injective_on(L, «constantWord»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Fun[Nat, Nat]]("y")
				sameWord := b.Assume()
				_, site := b.ObtainAs[B](
					"J has a site",
					"∃s:B. s ∈ J",
					BySets(nonempty))
				b.Show(
					"the two words agree there, so the labels agree",
					By(site, sameWord))
			}))
		unitWeights := a.Have(
			"at a label the weighted coefficient is the value of F",
			Statement{
				Binders:    "∀u:(num → num).",
				Hypotheses: []string{"u ∈ L"},
				Conclusion: "F(«constantWord»(u)) * site_diagonal(R, J, L).coeff(«constantWord»(u)) = " +
					"F(«constantWord»(u))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Nat, Nat]]("u")
				label := b.Assume()
				b.Show(
					"the coefficient there is one",
					By(
						label,
						At(coefficientOne, u),
						At(valuesIn, b.TermAs[Fun2[B, Nat, Nat]]("«constantWord»(u)")),
						At(ring.MulOneOn.Read(comm_ring.RingOn.Read(R)), b.TermAs[A]("F(«constantWord»(u))"))))
			}))
		a.Show(
			"sum over the constant words, reindexed by their labels",
			CalcEq(
				Leg(
					a.TermAs[A]("module_sum(R.add, "+
						"    R.zero, "+
						"    image(«constantWord», L), "+
						"    λw:(B → num → num). F(w) * site_diagonal(R, J, L).coeff(w))"),
					"only the constant words carry a coefficient",
					By(
						wordsFinite,
						constantsAreWords,
						summandsIn,
						vanishesOffConstants,
						At(finite_sum.ModuleSumSupport.Read(comm_ring.AddMonoidOn.Read(R)),
							a.TermAs[Set[Fun2[B, Nat, Nat]]]("«words»(site_diagonal(R, J, L))"), constants, summand))),
				Leg(
					a.TermAs[A]("module_sum(R.add, "+
						"    R.zero, "+
						"    L, "+
						"    λu:(num → num). F(«constantWord»(u)) * site_diagonal(R, J, L).coeff(«constantWord»(u)))"),
					"the constant words are indexed one to one by their labels",
					By(
						finiteL,
						constantWordInjective,
						summandsIn,
						At(finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(R)),
							L, a.TermAs[Fun3[Fun[Nat, Nat], B, Nat, Nat]]("«constantWord»"), summand))),
				FinalLeg(
					"each constant word has coefficient one",
					ByModuleSum(unitWeights))))
	}),
})}

// RestrictsFromWordDiagonal — a tensor on finitely many sites, at least one,
// is a restriction of the diagonal with one label for each of its words. Enumerate
// the words of T by the labels; at a site s the matrix M sends a label u to
// the letter its word has at s, and at one chosen site c it also carries the
// coefficient of that word. The product of the entries along a label then
// picks out the one word it enumerates, with its coefficient.
var RestrictsFromWordDiagonal = restrictsFromWordDiagonalThm{family.Add(registry.ProofEntry{
	Name: "RestrictsFromWordDiagonal",
	Key:  "prop_8a8d76c3ca74de09",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(R, J, T)",
		},
		Conclusion: "site_restriction(R, J, T, site_diagonal(R, J, «labels»))",
		Abbrev: Abbrev{
			{Name: "words", Text: "λX:site_tensor(A, B). indexed_functions(J, λs:B. λk:num. 0, X.labels)"},
			{Name: "labels", Text: "number_labels(card(«words»(T)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The product over J of the local factors at two words x and y of T,
		// which match the letters of y against those of x and carry the
		// coefficient of x at the site a, is that coefficient when x = y and
		// zero otherwise.
		localProduct := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀a:B. ∀x y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"a ∈ J",
				"x ∈ «words»(T)",
				"y ∈ «words»(T)",
			},
			Conclusion: "module_sum(R.mul, R.one, J, «factor») = COND(x = y, T.coeff(y), R.zero)",
			Abbrev: Abbrev{
				{Name: "factor", Text: "λi:B. COND(y(i) = x(i), COND(i = a, T.coeff(x), R.one), R.zero)"},
			},
		}, func(
			arg *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			a *Expr[B],
			x, y *Arrow2[B, Nat, Nat],
			onT, aIn, xWord, yWord Fact,
		) {
			factor := arg.TermAs[Fun[B, A]]("«factor»")
			sitesFinite := arg.Have(
				"a tensor on J lives on finitely many sites",
				"finite(J)",
				ByStructure(onT))
			factorsIn := arg.Have(
				"each factor is one, zero or the coefficient of x, all in the ring",
				"∀i:B. «factor»(i) ∈ R.carrier",
				Derive(func(b *Argument) {
					b.FixAs[B]("i")
					b.Show(
						"by cases on the factor",
						By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R), onT, OnCoeffIn.Read(R).At(J, T, x)))
				}))
			arg.Cases(arg.TermAs[Bool]("x = y"))
			arg.When(
				"when x = y, every factor but the one at a is one",
				func(b *Argument, same Fact) {
					others := b.Have(
						"off a the letters agree and the factor is one",
						"∀i:B. i ∈ J ∧ i ≠ a ⇒ «factor»(i) = R.one",
						Derive(func(d *Argument) {
							d.FixAs[B]("i")
							offA := d.Assume()
							d.Show(
								"the factor reads one",
								By(Normalized, same, offA))
						}))
					atA := b.Have(
						"at a the factor is the coefficient of y",
						"«factor»(a) = T.coeff(y)",
						By(Normalized, same))
					b.Show(
						"so the product is the factor at a",
						By(
							sitesFinite,
							aIn,
							others,
							factorsIn,
							atA,
							same,
							At(finite_sum.ModuleSumAtOneIndex.Read(comm_ring.MulMonoidOn.Read(R)), J, a, factor)))
				})
			arg.Otherwise(
				"when x ≠ y, the two words differ at a site of J, where the factor is zero",
				func(b *Argument, different Fact) {
					i, differ := b.ObtainAs[B](
						"two different words of T differ at a site of J",
						"∃i:B. i ∈ J ∧ y(i) ≠ x(i)",
						ByIndex(different, xWord, yWord))
					zero := b.Have(
						"the factor at that site is zero",
						"«factor»(i) = R.zero",
						By(Normalized, differ))
					b.Show(
						"and zero absorbs the product",
						By(
							comm_ring.MulLeftZeroOn.Read(R),
							sitesFinite,
							differ,
							zero,
							factorsIn,
							different,
							At(finite_sum.ModuleSumAbsorbing.Read(comm_ring.MulMonoidOn.Read(R)),
								J, i, b.TermAs[A]("R.zero"), factor)))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			nonempty, onT Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			labels := a.TermAs[Set[Fun[Nat, Nat]]]("«labels»")
			diagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, «labels»)")
			sitesFinite := a.Have(
				"a tensor on J lives on finitely many sites",
				"finite(J)",
				ByStructure(onT))
			wordsFinite := a.Have(
				"T has finitely many words",
				"finite(«words»(T))",
				ByIndex(OnLabelsFinite.Read(onT), sitesFinite))
			labelCount := a.Have(
				"there are as many labels as words",
				"finite(«labels») ∧ card(«labels») = card(«words»(T))",
				By(At(NumberLabelsCard, a.TermAs[Nat]("card(«words»(T))"))))
			diagonalOn := a.Have(
				"the word diagonal is a tensor on J",
				"site_tensor_on(R, J, site_diagonal(R, J, «labels»))",
				ByStructure(R, sitesFinite, labelCount, set_order.SubsetRefl.At(J)))
			c, cIn := a.ObtainAs[B](
				"choose a site c of J to carry the coefficients",
				"∃c:B. c ∈ J",
				BySets(nonempty))
			e, enumerates := a.ObtainAs[Fun[Fun[Nat, Nat], Fun2[B, Nat, Nat]]](
				"enumerate the words of T by the labels, one to one",
				"∃e:((num → num) → B → num → num). "+
					"    (∀u:(num → num). u ∈ «labels» ⇒ e(u) ∈ «words»(T)) ∧ "+
					"    ((∀v:(B → num → num). v ∈ «words»(T) ⇒ ∃u:(num → num). u ∈ «labels» ∧ e(u) = v) ∧ "+
					"        injective_on(«labels», e))",
				By(
					wordsFinite,
					labelCount,
					At(
						cardinality.CardEqBijection.Inst(
							TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindB[Fun2[B, Nat, Nat]]()),
						labels,
						a.TermAs[Set[Fun2[B, Nat, Nat]]]("«words»(T)"))))
			M, matrices := a.LetAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
				"M",
				"λs:B. λv:(num → num). λu:(num → num). "+
					"    COND(v = e(u, s), COND(s = c, T.coeff(e(u)), R.one), R.zero)")
			entries := a.Have(
				"every entry of M is one, zero or a coefficient of T, all in the ring",
				"∀s:B. ∀v u:(num → num). M(s, v, u) ∈ R.carrier",
				Derive(func(b *Argument) {
					b.FixAs[B]("s")
					b.FixAs[Fun[Nat, Nat]]("v")
					b.FixAs[Fun[Nat, Nat]]("u")
					b.Show(
						"by cases on the entry",
						By(
							matrices,
							comm_ring.OneIn.Read(R),
							comm_ring.ZeroIn.Read(R),
							onT,
							OnCoeffIn.Read(R).At(J, T, b.TermAs[Fun2[B, Nat, Nat]]("e(u)"))))
				}))
			coefficients := a.Have(
				"each coefficient of T is the sum of the diagonal's "+
					"coefficients weighted by products of entries of M",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ «words»(T)"},
					Conclusion: "T.coeff(y) = " +
						"module_sum(R.add, " +
						"    R.zero, " +
						"    «words»(site_diagonal(R, J, «labels»)), " +
						"    λw:(B → num → num). " +
						"        module_sum(R.mul, R.one, J, λs:B. M(s, y(s), w(s))) * " +
						"        site_diagonal(R, J, «labels»).coeff(w))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					yWord := b.Assume()
					products := b.Have(
						"each product of entries lies in the ring",
						"∀w:(B → num → num). module_sum(R.mul, R.one, J, λs:B. M(s, y(s), w(s))) ∈ R.carrier",
						Derive(func(d *Argument) {
							d.FixAs[Fun2[B, Nat, Nat]]("w")
							d.Show(
								"a finite product of entries of M",
								ByModuleSum(comm_ring.MulMonoidOn.Read(R), sitesFinite, entries))
						}))
					atLabels := b.Have(
						"the product along a label is the coefficient of y if the label enumerates y, and zero otherwise",
						Statement{
							Binders:    "∀u:(num → num).",
							Hypotheses: []string{"u ∈ «labels»"},
							Conclusion: "module_sum(R.mul, R.one, J, λs:B. M(s, y(s), COND(s ∈ J, u, λk:num. 0))) = " +
								"COND(e(u) = y, T.coeff(y), R.zero)",
						},
						Derive(func(d *Argument) {
							d.FixAs[Fun[Nat, Nat]]("u")
							label := d.Assume()
							word := d.TermAs[Fun2[B, Nat, Nat]]("e(u)")
							onSites := d.Have(
								"on J the label of the constant word is u, so the entry compares y with the word e(u)",
								Statement{
									Binders:    "∀i:B.",
									Hypotheses: []string{"i ∈ J"},
									Conclusion: "M(i, y(i), COND(i ∈ J, u, λk:num. 0)) = " +
										"COND(y(i) = e(u, i), COND(i = c, T.coeff(e(u)), R.one), R.zero)",
								},
								Derive(func(g *Argument) {
									g.FixAs[B]("i")
									site := g.Assume()
									g.Show(
										"by the definition of M",
										By(Normalized, matrices, site))
								}))
							sameProduct := d.Have(
								"so the product along u is the local product of e(u) against y",
								"module_sum(R.mul, R.one, J, λs:B. M(s, y(s), COND(s ∈ J, u, λk:num. 0))) = "+
									"module_sum(R.mul, "+
									"    R.one, "+
									"    J, "+
									"    λi:B. COND(y(i) = e(u, i), COND(i = c, T.coeff(e(u)), R.one), R.zero))",
								ByModuleSum(onSites))
							enumerated := d.Have(
								"e(u) is a word of T",
								"e(u) ∈ «words»(T)",
								By(enumerates, label))
							d.Show(
								"which picks out the coefficient of y exactly when e(u) = y",
								By(
									R,
									sameProduct,
									cIn,
									yWord,
									enumerated,
									onT,
									At(
										ctx.AtTypeVars(localProduct, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
										ring,
										J,
										T,
										c,
										word,
										y)))
						}))
					m, enumeratesY := b.ObtainAs[Fun[Nat, Nat]](
						"y is enumerated by a label m",
						"∃m:(num → num). m ∈ «labels» ∧ e(m) = y",
						By(yWord, enumerates))
					weightsIn := b.Have(
						"each of these values lies in the ring",
						"∀v:(num → num). v ∈ «labels» ⇒ COND(e(v) = y, T.coeff(y), R.zero) ∈ R.carrier",
						Derive(func(d *Argument) {
							d.FixAs[Fun[Nat, Nat]]("v")
							d.Assume()
							d.Show(
								"it is zero or a coefficient of T",
								By(comm_ring.ZeroIn.Read(R), onT, OnCoeffIn.Read(R).At(J, T, y)))
						}))
					atM := b.Have(
						"at m the value is the coefficient of y",
						"COND(e(m) = y, T.coeff(y), R.zero) = T.coeff(y)",
						By(Normalized, enumeratesY))
					elsewhere := b.Have(
						"at any other label it is zero, e being one to one",
						"∀v:(num → num). v ∈ «labels» ∧ v ≠ m ⇒ COND(e(v) = y, T.coeff(y), R.zero) = R.zero",
						Derive(func(d *Argument) {
							d.FixAs[Fun[Nat, Nat]]("v")
							other := d.Assume()
							d.Show(
								"e(v) = y would make v the label m",
								By(
									other,
									enumeratesY,
									enumerates,
									At(
										functions.InjectiveOnDef.Inst(
											TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindB[Fun2[B, Nat, Nat]]()),
										labels,
										e)))
						}))
					b.Show(
						"sum over the labels, of which only m contributes",
						CalcEq(
							Leg(
								b.TermAs[A](
									"module_sum(R.add, R.zero, «labels», λu:(num → num). COND(e(u) = y, T.coeff(y), R.zero))"),
								"only the label m contributes, and it contributes the coefficient of y",
								By(
									weightsIn,
									elsewhere,
									atM,
									labelCount,
									enumeratesY,
									At(finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)),
										labels,
										m,
										b.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). COND(e(u) = y, T.coeff(y), R.zero)")))),
							Leg(
								b.TermAs[A]("module_sum(R.add, "+
									"    R.zero, "+
									"    «labels», "+
									"    λu:(num → num). module_sum(R.mul, R.one, J, λs:B. M(s, y(s), COND(s ∈ J, u, λk:num. 0))))"),
								"each value is the product of entries along its label",
								ByModuleSum(atLabels)),
							FinalLeg(
								"a sum against the diagonal's coefficients is the sum over its labels",
								By(
									sitesFinite,
									nonempty,
									labelCount,
									products,
									Read(DiagonalWordSum, R).At(
										J,
										labels,
										b.TermAs[Fun[Fun2[B, Nat, Nat], A]](
											"λw:(B → num → num). module_sum(R.mul, R.one, J, λs:B. M(s, y(s), w(s)))"))))))
				}))
			a.Show(
				"T restricts from the word diagonal by the local matrices M",
				By(
					entries,
					coefficients,
					onT,
					diagonalOn,
					RestrictionByMatricesEverySite.Read(R).At(J, T, diagonal, M)))
		})
	}),
})}

// DiagonalNonzero — over a nonzero ring a diagonal with at least one label is
// not zero: at the choice that puts one label l of L at every site of S, and
// λk. 0 at the other sites, its coefficient is one.
var DiagonalNonzero = diagonalNonzeroThm{family.Add(registry.ProofEntry{
	Name:       "DiagonalNonzero",
	Key:        "prop_d42a094d799a8b7f",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S:set(B). ∀L:set(num → num).",
		Hypotheses: []string{
			"R.one ≠ R.zero",
			"L ≠ ∅",
		},
		Conclusion: "site_nonzero(R, site_diagonal(R, S, L))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[Set[B]],
		L *Expr[Set[Fun[Nat, Nat]]],
		nontrivial, nonempty Fact,
	) {
		_, label := a.ObtainAs[Fun[Nat, Nat]](
			"L has a label l",
			"∃l:(num → num). l ∈ L",
			BySets(nonempty))
		a.Do(Simp(Fwd(SiteNonzeroDef)))
		a.Take(a.TermAs[Fun2[B, Nat, Nat]]("λs:B. COND(s ∈ S, l, λk:num. 0)"))
		a.Show(
			"there every site of S carries the one label l of L, so the coefficient is one, which is not zero",
			By(nontrivial, label))
	}),
})}

// UnitNonzero — over a ring whose one is not its zero the unit tensor is not zero: on any set
// of sites it is the diagonal with the one label λk. 0, and a diagonal with at least one label
// is not zero over such a ring.
var UnitNonzero = unitNonzeroThm{family.Add(registry.ProofEntry{
	Name:       "UnitNonzero",
	Key:        "prop_7ddd35f0e272295e",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A).",
		Hypotheses: []string{"R.one ≠ R.zero"},
		Conclusion: "site_nonzero(R, site_unit⟨A:A, B:B⟩(R))",
	}, func(a *Argument, R *Expr[RingOps[A]], nontrivial Fact) {
		sites := a.TermAs[Set[B]]("∅")
		zeroLabel := a.TermAs[Fun[Nat, Nat]]("λk:num. 0")
		a.Show(
			"the unit is the diagonal with the one label λk. 0, which makes a nonempty set of labels",
			By(
				nontrivial,
				UnitDiagonal.At(R, sites),
				DiagonalNonzero.At(R, sites, a.TermAs[Set[Fun[Nat, Nat]]]("{λk:num. 0}")),
				set_algebra.InsertNotEmpty.At(a.TermAs[Set[Fun[Nat, Nat]]]("∅"), zeroLabel)))
	}),
})}

// DiagonalCoefficientAtChoice — the diagonal of the labels Λ on the legs L has, at a choice w of
// labels that carries the empty label off L and a label of Λ on a leg l of L, the coefficient one
// where w carries on every leg of L the label it carries on l, and zero elsewhere. The diagonal's
// coefficient is one exactly at the choices constant on L at a label of Λ and empty off L; such a
// choice carries its label on l, and a choice constant on L at its label on l is one of them.
var DiagonalCoefficientAtChoice = diagonalCoefficientAtChoiceThm{family.Add(registry.ProofEntry{
	Name: "DiagonalCoefficientAtChoice",
	Key:  "prop_700f96a83bcfd468",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀L:set(num). ∀Λ:set(num → num). ∀w:(num → num → num). ∀l:num.",
		Hypotheses: []string{
			"l ∈ L",
			"w(l) ∈ Λ",
			"∀s:num. s ∉ L ⇒ w(s) = λk:num. 0",
		},
		Conclusion: "site_diagonal(R, L, Λ).coeff(w) = COND(∀j:num. j ∈ L ⇒ w(j) = w(l), R.one, R.zero)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		L *Expr[Set[Nat]],
		Λ *Expr[Set[Fun[Nat, Nat]]],
		w *Arrow2[Nat, Nat, Nat],
		l *Expr[Nat],
		onL, labelled, offL Fact,
	) {
		constant := a.Have(
			"w is the diagonal's choice of one label on L exactly when it carries on L its label on l",
			"(∃v:(num → num). v ∈ Λ ∧ w = (λs:num. COND(s ∈ L, v, λk:num. 0))) ⇔ (∀j:num. j ∈ L ⇒ w(j) = w(l))",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"a choice constant on L at a label v carries v on every leg of L",
					func(c *Argument, chosen Fact) {
						c.FixAs[Nat]("j")
						leg := c.Assume()
						_, diagonalChoice := c.UnpackAs[Fun[Nat, Nat]](chosen, "v")
						choice := c.Conjuncts(
							diagonalChoice,
							"v is a label of Λ",
							"and w carries it on L")
						c.Show(
							"w reads v at j and at l",
							choice[1].Rw(),
							By(leg, onL))
					})
				b.Backward(
					"one label on L is the label w carries on l",
					func(c *Argument, same Fact) {
						c.Take(c.TermAs[Fun[Nat, Nat]]("w(l)"))
						c.Show(
							"w(l) is a label of Λ, and w is it on L and the empty label elsewhere",
							SplitConj(
								Case(
									"w carries a label of Λ on l",
									By(labelled)),
								Case(
									"w agrees with the constant choice at every leg",
									Funext(),
									Derive(func(d *Argument) {
										s := d.FixAs[Nat]("s")
										d.FixAs[Nat]("k")
										d.Cases(d.TermAs[Bool]("s ∈ L"))
										d.When(
											"on a leg of L, w carries its label on l",
											func(f *Argument, on Fact) {
												f.Show(
													"by the constancy",
													By(Normalized, on, same.At(s)))
											})
										d.Otherwise(
											"elsewhere w carries the empty label",
											func(f *Argument, off Fact) {
												f.Show(
													"as w is empty off L",
													By(Normalized, off, offL.At(s)))
											})
									}))))
					})
			}))
		a.Show(
			"so the diagonal's coefficient at w is one where w carries one label on L and zero elsewhere",
			Simp(Fwd(SiteDiagonalDef), Fwd(SiteCoeffDef)),
			constant.Rw(),
			Basic())
	}),
})}
