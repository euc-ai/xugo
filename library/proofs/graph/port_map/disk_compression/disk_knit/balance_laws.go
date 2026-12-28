package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskBalancedIndicator — a set S of the records R balances its sockets exactly when R does at the
// indicator of S: the sum over R weighted by the indicator of S is the sum over S.
var DiskBalancedIndicator = diskBalancedIndicatorThm{family.Add(registry.ProofEntry{
	Name: "DiskBalancedIndicator",
	Key:  "prop_2f0fc54abff749d5",
	Build: family.Theorem(Statement{
		Binders:    "∀R S:set(A). ∀κ:(A → num → prod(B, B)).",
		Hypotheses: []string{"S ⊆ R"},
		Conclusion: "disk_balanced(R, κ, λi:A. COND(i ∈ S, 1, 0)) ⇔ disk_balanced(S, κ, λi:A. 1)",
	}, func(a *Argument, R, S *Expr[Set[A]], κ *Arrow2[A, Nat, Prod[B, B]], inside Fact) {
		restricted := a.Have(
			"S is the set of the records of R that lie in S",
			"{i:A | i ∈ R ∧ i ∈ S} = S",
			BySets(inside))
		weighted := a.Have(
			"so a count summed over S is the count summed over R weighted by the indicator of S",
			"∀k:prod(B, B). "+
				"    Σ_{i∈R} COND(i ∈ S, 1, 0) * card({p:num | p < 4 ∧ κ(i, p) = k}) = "+
				"    Σ_{i∈S} 1 * card({p:num | p < 4 ∧ κ(i, p) = k})",
			Derive(func(b *Argument) {
				b.FixAs[Prod[B, B]]("k")
				count := b.TermAs[Fun[A, Nat]]("λi:A. 1 * card({p:num | p < 4 ∧ κ(i, p) = k})")
				pointwise := b.Have(
					"the indicator keeps the counts of the records of S",
					Statement{
						Binders:    "∀i:A.",
						Hypotheses: []string{"i ∈ R"},
						Conclusion: "COND(i ∈ S, 1, 0) * card({p:num | p < 4 ∧ κ(i, p) = k}) = " +
							"COND(i ∈ S, 1 * card({p:num | p < 4 ∧ κ(i, p) = k}), 0)",
					},
					ByArith())
				b.Show(
					"and the sum over R of the kept counts is the sum over S",
					By(
						pointwise,
						restricted,
						nat_sum.Congruence.At(
							R,
							b.TermAs[Fun[A, Nat]]("λi:A. COND(i ∈ S, 1, 0) * card({p:num | p < 4 ∧ κ(i, p) = k})"),
							b.TermAs[Fun[A, Nat]]("λi:A. COND(i ∈ S, 1 * card({p:num | p < 4 ∧ κ(i, p) = k}), 0)")),
						nat_sum.Restrict.At(R, b.TermAs[Fun[A, Bool]]("λi:A. i ∈ S"), count)))
			}))
		a.Show(
			"both balances compare the same sums",
			Simp(Fwd(DiskBalancedDef), Fwd(weighted)),
			Basic())
	}),
})}

// DiskConfigurationsFinite — a finite set of records has finitely many configurations: they are
// sets of its records.
var DiskConfigurationsFinite = diskConfigurationsFiniteThm{family.Add(registry.ProofEntry{
	Name: "DiskConfigurationsFinite",
	Key:  "prop_892634382332018a",
	Build: family.Theorem(Statement{
		Binders:    "∀R:set(A). ∀n:num. ∀t β:(A → num). ∀κ:(A → num → prod(B, B)). ∀y:(num → num).",
		Hypotheses: []string{"finite(R)"},
		Conclusion: "finite(disk_configurations(R, n, t, β, κ, y))",
	}, func(
		a *Argument,
		R *Expr[Set[A]],
		n *Expr[Nat],
		t, β *Arrow[A, Nat],
		κ *Arrow2[A, Nat, Prod[B, B]],
		y *Arrow[Nat, Nat],
		finite Fact,
	) {
		configurations := a.TermAs[Set[Set[A]]]("disk_configurations(R, n, t, β, κ, y)")
		subsets := a.TermAs[Set[Set[A]]]("{T:set(A) | T ⊆ R}")
		within := a.Have(
			"the configurations are sets of records of R",
			"disk_configurations(R, n, t, β, κ, y) ⊆ {T:set(A) | T ⊆ R}",
			BySets())
		a.Show(
			"and R has finitely many subsets",
			By(
				finite,
				within,
				finite_set.FinitePowerset.At(R),
				finite_set.FiniteSubset.At(configurations, subsets)))
	}),
})}
