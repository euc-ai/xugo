// joined_reads.go — a sequence f below m joined with a sequence g from m on, j ↦ COND(j < m, f(j),
// g(j - m)): below m it reads f, and at m + j it reads g at j.

package nat_monus

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// JoinedBelow — f joined with g at m reads f below m.
var JoinedBelow = joinedBelowThm{family.Add(registry.ProofEntry{
	Name: "JoinedBelow",
	Key:  "prop_e450aac11f991fd9",
	Build: family.Theorem(Statement{
		Binders:    "∀m j:num. ∀f g:(num → A).",
		Hypotheses: []string{"j < m"},
		Conclusion: "COND(j < m, f(j), g(j - m)) = f(j)",
	}, func(a *Argument, m, j *Expr[Nat], f, g *Arrow[Nat, A], below Fact) {
		a.Show(
			"below m the condition holds",
			By(below))
	}),
})}

// JoinedPast — f joined with g at m reads g at j on the index m + j: m + j is not below m, and
// m + j - m is j (AddSubLeftCancel).
var JoinedPast = joinedPastThm{family.Add(registry.ProofEntry{
	Name: "JoinedPast",
	Key:  "prop_8ef355f3761a1328",
	Build: family.Theorem(
		"∀m j:num. ∀f g:(num → A). COND(m + j < m, f(m + j), g(m + j - m)) = g(j)",
		func(a *Argument, m, j *Expr[Nat], f, g *Arrow[Nat, A]) {
			notBelow := a.Have(
				"m + j is not below m",
				"¬(m + j < m)",
				ByArith())
			a.Show(
				"so the joined sequence reads g at m + j - m, which is j",
				Simp(Fwd(AddSubLeftCancel)),
				By(notBelow))
		}),
})}
