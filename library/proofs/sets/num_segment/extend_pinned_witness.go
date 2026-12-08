package num_segment

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ExtendPinnedWitness — representing a test by extension of a finite
// coordinate tuple preserves a pin and a legality condition that depend
// only on the original coordinates.
var ExtendPinnedWitness = extendPinnedWitnessThm{family.Add(registry.ProofEntry{
	Name: "ExtendPinnedWitness",
	Key:  "prop_49330b025fbb6c6d",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "total", Text: "λu:(num→A). ∀j:num. u(j)∈k"},
		{Name: "agree", Text: "λu:(num→A). λv:(num→A). ∀i:num. i<n ⇒ u(i)=v(i)"},
	}, Binders: "∀k:set(A). ∀n:num. ∀W P T D:((num→A)→bool).", Hypotheses: []string{
		"∀u v:(num→A). «total»(u) ∧ «total»(v) ∧ «agree»(v,u) ⇒ ((W(u) ⇔ W(v)) ∧ (P(u) ⇔ P(v)))",
		"∀u:(num→A). «total»(u) ∧ W(u) ⇒ (T(u) ⇔ ∃v:(num→A). «total»(v) ∧ «agree»(v,u) ∧ D(v))"},
		Conclusion: "(∃u:(num→A). «total»(u) ∧ W(u) ∧ P(u) ∧ T(u)) ⇔ " +
			"∃v:(num→A). «total»(v) ∧ P(v) ∧ (W(v) ∧ D(v))",
	}, func(
		a *Argument,
		k *Expr[Set[A]],
		n *Expr[Nat],
		W, P, T, D *Arrow[Fun[Nat, A], Bool],
		local, rep Fact,
	) {
		type env = Fun[Nat, A]
		a.Iff()
		a.Forward(
			"extend a legal witness of the original test",
			func(z *Argument, exists Fact) {
				u, ok := z.UnpackAs[env](exists, "u")
				v, data := z.ObtainAs[env](
					"take additional coordinates realizing the test",
					"∃v:(num→A). «total»(v) ∧ «agree»(v,u) ∧ D(v)",
					By(ok, rep.At(u)),
					Named("v"))
				z.Take(v)
				z.Show(
					"the pin and legality survive on the original coordinates",
					By(ok, data, local.At(u, v)))
			})
		a.Backward(
			"use the extended witness itself on the original coordinates",
			func(z *Argument, exists Fact) {
				v, ok := z.UnpackAs[env](exists, "v")
				ex := z.Have(
					"this tuple is an extension of itself",
					"∃u:(num→A). «total»(u) ∧ «agree»(u,v) ∧ D(u)",
					Witness(v),
					By(ok))
				z.Take(v)
				z.Show(
					"the extension criterion recovers the original test",
					By(ok, ex, rep.At(v)))
			})
	}),
})}
