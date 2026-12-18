package fock_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// OccupationEnergy — the energy of a finite set of occupied levels, each level i
// carrying i + 1/2, is half its Fock weight, the sum of the odd numbers 2i + 1.
var OccupationEnergy = occupationEnergyThm{family.Add(registry.ProofEntry{
	Name: "OccupationEnergy",
	Key:  "prop_30f5dae3d66c735b",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(num).",
		Hypotheses: []string{"finite(S)"},
		Conclusion: "Σ_{i∈S} (&i + &1 / &2) = &fock_weight(S) / &2",
	}, func(a *Argument, S *Expr[Set[Nat]], finite Fact) {
		a.Show(
			"each level contributes half of 2i + 1",
			ByArith(
				finite,
				At(FockWeightDef, S),
				At(real_sum.RealOfNatSum.Inst[Nat](), S, a.TermAs[Fun[Nat, Nat]]("λi:num. 2 * i + 1")),
				At(
					real_sum.ScalarLeft.Inst[Nat](),
					a.TermAs[Real]("&1 / &2"),
					a.TermAs[Fun[Nat, Real]]("λi:num. &(2 * i + 1)"),
					S),
				At(
					real_sum.CongruenceEverywhere.Inst[Nat](),
					S,
					a.TermAs[Fun[Nat, Real]]("λi:num. &1 / &2 * &(2 * i + 1)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. &i + &1 / &2"))))
	}),
})}

// OccupationWeight — a finite set of levels has energy at most x exactly when its
// weight is at most 2x, the energy being half the weight.
var OccupationWeight = occupationWeightThm{family.Add(registry.ProofEntry{
	Name: "OccupationWeight",
	Key:  "prop_c6ae989a3d4d80bf",
	Build: family.Theorem(
		"∀x:real. ∀S:set(num). S ∈ occupation_states(x) ⇔ finite(S) ∧ &fock_weight(S) ≤ &2 * x",
		func(a *Argument, x *Expr[Real], S *Expr[Set[Nat]]) {
			a.Iff()
			a.Forward(
				"energy at most x is weight at most 2x",
				func(b *Argument, held Fact) {
					parts := b.Conjuncts(
						held,
						"S is finite",
						"its energy is at most x")
					b.Show(
						"the energy is half the weight",
						ByArith(parts[0], parts[1], At(OccupationEnergy, S)))
				})
			a.Backward(
				"weight at most 2x is energy at most x",
				func(b *Argument, held Fact) {
					parts := b.Conjuncts(
						held,
						"S is finite",
						"its weight is at most 2x")
					b.Show(
						"the energy is half the weight",
						ByArith(parts[0], parts[1], At(OccupationEnergy, S)))
				})
		}),
})}

// FockWeightSites — the weight of a finite set of sites, the sum of the odd numbers
// 2i + 1, is twice the sum of its sites plus their count.
var FockWeightSites = fockWeightSitesThm{family.Add(registry.ProofEntry{
	Name: "FockWeightSites",
	Key:  "prop_3a2ba55767ad00c7",
	Build: family.Theorem(Statement{
		Binders:    "∀I:set(num).",
		Hypotheses: []string{"finite(I)"},
		Conclusion: "fock_weight(I) = 2 * Σ_{i∈I} i + card(I)",
	}, func(a *Argument, I *Expr[Set[Nat]], finite Fact) {
		a.Show(
			"split each term 2i + 1 and count the ones",
			ByArith(
				finite,
				At(FockWeightDef, I),
				At(
					nat_sum.Add.Inst[Nat](),
					a.TermAs[Fun[Nat, Nat]]("λi:num. 2 * i"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. 1"),
					I),
				At(nat_sum.ScalarLeft.Inst[Nat](), a.TermAs[Nat]("2"), a.TermAs[Fun[Nat, Nat]]("λi:num. i"), I),
				At(nat_sum.SumOfOnes.Inst[Nat](), I)))
	}),
})}

// FockWeightSquare — k occupied sites weigh at least k². By induction on k: a set of
// k + 1 sites does not fit below k, so it has a site z ≥ k, and taking z out leaves k
// sites and lowers the weight by 2z + 1 ≥ 2k + 1.
var FockWeightSquare = fockWeightSquareThm{family.Add(registry.ProofEntry{
	Name: "FockWeightSquare",
	Key:  "prop_622c8a9c288f5c4c",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(num).",
		Hypotheses: []string{"finite(S)"},
		Conclusion: "card(S) * card(S) ≤ fock_weight(S)",
	}, func(a *Argument, S *Expr[Set[Nat]], finite Fact) {
		byCount := a.Have(
			"n sites weigh at least n², for every n",
			"∀n:num. ∀T:set(num). finite(T) ∧ card(T) = n ⇒ n * n ≤ fock_weight(T)",
			Derive(func(d *Argument) {
				d.Induct("n")
				d.Base(
					"no sites",
					func(e *Argument) {
						e.Show(
							"0 · 0 = 0 is below every weight",
							ByArith(nat_arith.MulClauses))
					})
				d.Step(
					"n + 1 sites",
					func(e *Argument, fewer Fact) {
						T := e.FixAs[Set[Nat]]("T")
						held := e.Assume()
						n := e.TermAs[Nat]("n")
						below := e.TermAs[Set[Nat]]("{i:num | i < n}")
						counted := e.Have(
							"a set of sites below n has at most n of them",
							"T ⊆ {i:num | i < n} ⇒ card(T) ≤ n",
							By(
								At(num_segment.FiniteBelowStrict, n),
								At(num_segment.CardBelowStrict, n),
								At(cardinality.CardSubset, T, below)))
						z, high := e.ObtainAs[Nat](
							"a site z of T at or above n",
							"∃z:num. z ∈ T ∧ n ≤ z",
							BySets(
								e.Have(
									"T has n + 1 sites, so it does not lie below n",
									"¬(T ⊆ {i:num | i < n})",
									ByArith(counted, held)),
								nat_order.NotLessThan),
							Named("z"))
						e.Show(
							"taking z out leaves n sites and lowers the weight by 2z + 1 ≥ 2n + 1",
							ByArith(held, high, fewer.At(e.TermAs[Set[Nat]]("T ∖ {z}")), At(FockRemoveSite, T, z)))
					})
			}))
		a.Show(
			"read at the count of S",
			By(byCount.At(a.TermAs[Nat]("card(S)"), S), finite))
	}),
})}

// FockCutSubsets — the states below n are exactly the subsets of the sites below n: a
// subset of a finite set is finite.
var FockCutSubsets = fockCutSubsetsThm{family.Add(registry.ProofEntry{
	Name: "FockCutSubsets",
	Key:  "prop_489f952a6a565e5",
	Build: family.Theorem("∀n:num. fock_cut(n) = {S:set(num) | S ⊆ {i:num | i < n}}",
		func(a *Argument, n *Expr[Nat]) {
			sites := a.TermAs[Set[Nat]]("{i:num | i < n}")
			a.Do(Simp(Fwd(set_basic.Extension)))
			a.Show(
				"a finite set of sites below n is a subset of them, and every such subset is finite",
				a.ForEach(func(S *Expr[Set[Nat]]) Action {
					return BySets(
						At(FockCutDef, n),
						At(finite_set.FiniteSubset, S, sites),
						At(num_segment.FiniteBelowStrict, n))
				}))
		}),
})}

// FockCutFinite — there are finitely many states below a cutoff: each is a set of sites
// below n.
var FockCutFinite = fockCutFiniteThm{family.Add(registry.ProofEntry{
	Name: "FockCutFinite",
	Key:  "prop_531d53a702ddd2fd",
	Build: family.Theorem("∀n:num. finite(fock_cut(n))",
		func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"the states below n are subsets of the sites below n",
				By(
					At(FockCutSubsets, n),
					At(num_segment.FiniteBelowStrict, n),
					At(finite_set.FinitePowerset, a.TermAs[Set[Nat]]("{i:num | i < n}"))))
		}),
})}

// FockCutWeight — a finite set of sites of weight at most 2n is a state below n: a site
// i of it carries 2i + 1 of the weight, so 2i + 1 ≤ 2n and i < n.
var FockCutWeight = fockCutWeightThm{family.Add(registry.ProofEntry{
	Name: "FockCutWeight",
	Key:  "prop_b64c969364c15449",
	Build: family.Theorem(Statement{
		Binders:    "∀K:set(num). ∀n:num.",
		Hypotheses: []string{"finite(K)", "fock_weight(K) ≤ 2 * n"},
		Conclusion: "K ∈ fock_cut(n)",
	}, func(a *Argument, K *Expr[Set[Nat]], n *Expr[Nat], finite, light Fact) {
		sites := a.Have(
			"every site of K lies below n",
			"∀i:num. i ∈ K ⇒ i < n",
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				site := d.Assume()
				d.Show(
					"the site i alone weighs 2i + 1",
					ByArith(finite, site, light, At(FockRemoveSite, K, i)))
			}))
		a.Show(
			"so K is a finite set of sites below n",
			BySets(finite, sites, FockCutDef))
	}),
})}

// OccupationCut — the states of energy at most x are states below a cutoff n ≥ x: such a
// state weighs twice its energy, at most 2x ≤ 2n (FockCutWeight).
var OccupationCut = occupationCutThm{family.Add(registry.ProofEntry{
	Name: "OccupationCut",
	Key:  "prop_71f56d9f93505477",
	Build: family.Theorem(Statement{
		Binders:    "∀x:real. ∀n:num.",
		Hypotheses: []string{"x ≤ &n"},
		Conclusion: "occupation_states(x) ⊆ fock_cut(n)",
	}, func(a *Argument, x *Expr[Real], n *Expr[Nat], below Fact) {
		states := a.Have(
			"every state of energy at most x is a state below n",
			"∀S:set(num). S ∈ occupation_states(x) ⇒ S ∈ fock_cut(n)",
			Derive(func(d *Argument) {
				S := d.FixAs[Set[Nat]]("S")
				held := d.Assume()
				d.Show(
					"its weight is twice its energy, at most 2n",
					By(
						held,
						At(FockCutWeight, S, n),
						d.Have(
							"the weight of S is at most 2x ≤ 2n",
							"fock_weight(S) ≤ 2 * n",
							ByArith(below, held, At(OccupationEnergy, S)))))
			}))
		a.Show(
			"so the states of energy at most x lie below n",
			BySets(states))
	}),
})}

// OccupationFinite — there are finitely many finite sets of levels of energy at most
// H: every such set is a state below a cutoff n ≥ H (OccupationCut), and there are
// finitely many of those.
var OccupationFinite = occupationFiniteThm{family.Add(registry.ProofEntry{
	Name: "OccupationFinite",
	Key:  "prop_f0319484d27527ac",
	Build: family.Theorem("∀H:real. finite(occupation_states(H))",
		func(a *Argument, H *Expr[Real]) {
			n, above := a.Unpack(At(real_archimedean.ExistsNumAbove, H), "n")
			a.Show(
				"the sets of energy at most H are states below the cutoff n",
				By(At(OccupationCut, H, n), above, At(FockCutFinite, n), finite_set.FiniteSubset))
		}),
})}
