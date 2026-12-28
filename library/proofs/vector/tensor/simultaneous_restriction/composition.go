// composition.go — simultaneous restrictions compose, and a restriction of families over an index
// set holds over every smaller one.

package simultaneous_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionOnIndexSet — a simultaneous restriction reads its two
// families on the index set only: where X is a restriction of Y, any X₁ that
// agrees with X on E is a restriction of any Y₁ that agrees with Y there. A
// step that changes nothing on E carries X₁ to X and Y to Y₁, and the closure
// joins these two steps to the stretch from X to Y.
var SimultaneousRestrictionOnIndexSet = simultaneousRestrictionOnIndexSetThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionOnIndexSet",
	Key:  "prop_4f03294186a5182e",
	Reading: "Off the index set the families are not compared, so a family " +
		"may be replaced by any family agreeing with it on the index set.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y X₁ Y₁:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"simultaneous_restriction(K, ν, S, E, X, Y)",
			"∀e:D. e ∈ E ⇒ X₁(e) = X(e) ∧ Y₁(e) = Y(e)",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, E, X₁, Y₁)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y, X1, Y1 *Arrow[D, SiteTensor[A, B]],
		restriction, agree Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(restriction, SimultaneousRestrictionDef),
			"every Y(e) with e in E is a tensor on S",
			"steps of integral maps at sites of S carry Y to X")
		sourceOn, chain := parts[0], parts[1]
		into := a.Have(
			"X₁ agrees with X on E, which is one step",
			"reflexive_transitive_closure(«familyStep», X₁, X)",
			By(agree, closure.ReflexiveTransitiveClosureStep))
		out := a.Have(
			"Y agrees with Y₁ on E, which is one step",
			"reflexive_transitive_closure(«familyStep», Y, Y₁)",
			By(agree, closure.ReflexiveTransitiveClosureStep))
		a.Show(
			"Y₁ is Y on E, so a tensor on S, and the three stretches join X₁ to Y₁",
			Unfold(SimultaneousRestrictionDef),
			By(agree, sourceOn, chain, into, out, closure.ReflexiveTransitiveClosureTransitive))
	}),
})}

// SimultaneousRestrictionCompose — simultaneous restrictions compose: where X
// is a restriction of Y and Y one of Z, X is a restriction of Z. The Z(e) are
// tensors on the sites by the second restriction, and the steps carrying Z to
// Y followed by those carrying Y to X are a stretch of the closure from X to Z.
var SimultaneousRestrictionCompose = simultaneousRestrictionComposeThm{family.Add(registry.ProofEntry{
	Name:    "SimultaneousRestrictionCompose",
	Key:     "prop_d65388e21b121d16",
	Reading: "Simultaneous integral restrictions, on one set of sites and one index set, compose.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀E:set(D). ∀X Y Z:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"simultaneous_restriction(K, ν, S, E, X, Y)",
			"simultaneous_restriction(K, ν, S, E, Y, Z)",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, E, X, Z)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y, Z *Arrow[D, SiteTensor[A, B]],
		fromY, fromZ Fact,
	) {
		first := a.Conjuncts(
			a.Unfolded(fromY, SimultaneousRestrictionDef),
			"every Y(e) with e in E is a tensor on S",
			"steps of integral maps at sites of S carry Y to X")
		chainYX := first[1]
		second := a.Conjuncts(
			a.Unfolded(fromZ, SimultaneousRestrictionDef),
			"every Z(e) with e in E is a tensor on S",
			"steps of integral maps at sites of S carry Z to Y")
		sourceOn, chainZY := second[0], second[1]
		a.Show(
			"the Z(e) are tensors on S, and the two stretches of steps join X to Z",
			Unfold(SimultaneousRestrictionDef),
			By(sourceOn, chainYX, chainZY, closure.ReflexiveTransitiveClosureTransitive))
	}),
})}
