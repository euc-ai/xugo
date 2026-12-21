// truncation_restriction.go — simultaneous restriction and restriction
// through truncations: a simultaneous restriction reads its families on the
// index set only; for families with finite legs restriction through
// truncations is the simultaneous restriction; and both kinds of restriction
// compose.

package cone_value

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
		Abbrev: Abbrev{
			{Name: "step", Text: "λU:(D → site_tensor(A, B)). λV:(D → site_tensor(A, B)). " +
				"    (∀e:D. e ∈ E ⇒ U(e) = V(e)) ∨ " +
				"    (∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
				"        s ∈ S ∧ " +
				"        finite(L) ∧ " +
				"        (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
				"        (∀e:D. e ∈ E ⇒ U(e) = site_map(field_ring(K), s, L, M, V(e))))"},
		},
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
		into := a.Have(
			"X₁ agrees with X on E, which is one step",
			"reflexive_transitive_closure(«step», X₁, X)",
			By(agree, closure.ReflexiveTransitiveClosureStep))
		out := a.Have(
			"Y agrees with Y₁ on E, which is one step",
			"reflexive_transitive_closure(«step», Y, Y₁)",
			By(agree, closure.ReflexiveTransitiveClosureStep))
		a.Show(
			"Y₁ is Y on E, so a tensor on S, and the three stretches join X₁ to Y₁",
			Unfold(SimultaneousRestrictionDef),
			By(agree, parts[0], parts[1], into, out, closure.ReflexiveTransitiveClosureTransitive))
	}),
})}

// TruncationRestrictionFinite — for families of tensors whose legs have
// finitely many labels on the index set, restriction through truncations is
// the simultaneous restriction of the grouped tensors. There every truncation
// of X(e) and of Y(e) is the tensor itself, and a simultaneous restriction
// reads its families on the index set only, so the levels play no part: the
// target level zero, reached from some source level, gives the restriction of
// the tensors, and that restriction reaches every target level from the same
// level.
var TruncationRestrictionFinite = truncationRestrictionFiniteThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionFinite",
	Key:  "prop_c3f6501c48d0e834",
	Reading: "For families of tensors whose legs have finitely many labels, restriction through " +
		"truncations is the simultaneous integral restriction of the tensors grouped at their sites.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀v w:(num → B).",
		Hypotheses: []string{
			"∀e:D. ∀j:num. e ∈ E ⇒ finite(X(e).labels(j)) ∧ finite(Y(e).labels(j))",
		},
		Conclusion: "truncation_restriction(K, ν, S, E, X, v, Y, w) ⇔ " +
			"simultaneous_restriction(K, " +
			"    ν, " +
			"    S, " +
			"    E, " +
			"    λe:D. site_group(field_ring(K), X(e), v), " +
			"    λe:D. site_group(field_ring(K), Y(e), w))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, Nat]],
		v, w *Arrow[Nat, B],
		finiteLegs Fact,
	) {
		truncationsAreTensors := a.Have(
			"on the index set no leg is cut, so every truncation of X(e) and of Y(e) is the tensor itself",
			Statement{
				Binders:    "∀n:num. ∀e:D.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "site_truncate(field_ring(K), n, X(e)) = X(e) ∧ " +
					"site_truncate(field_ring(K), n, Y(e)) = Y(e)",
			},
			By(finiteLegs, SiteTruncateFinite))
		groupedX := a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), X(e), v)")
		groupedY := a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), Y(e), w)")
		a.Do(Unfold(TruncationRestrictionDef))
		a.Iff()
		a.Forward(
			"the restriction found at the target level zero is the restriction of the tensors",
			func(c *Argument, levels Fact) {
				_, atZero := c.ObtainAs[Nat](
					"some source level m reaches the target level zero",
					"∃m:num. "+
						"    simultaneous_restriction(K, "+
						"        ν, "+
						"        S, "+
						"        E, "+
						"        λe:D. site_group(field_ring(K), site_truncate(field_ring(K), 0, X(e)), v), "+
						"        λe:D. site_group(field_ring(K), site_truncate(field_ring(K), m, Y(e)), w))",
					By(levels.At(c.TermAs[Nat]("0"))))
				truncatedX := c.TermAs[Fun[D, SiteTensor[A, B]]](
					"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), 0, X(e)), v)")
				truncatedY := c.TermAs[Fun[D, SiteTensor[A, B]]](
					"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), m, Y(e)), w)")
				c.Show(
					"on E the truncations at zero and at m are the tensors themselves",
					By(
						truncationsAreTensors,
						atZero,
						SimultaneousRestrictionOnIndexSet.At(K, ν, S, E, truncatedX, truncatedY, groupedX, groupedY)))
			})
		a.Backward(
			"the restriction of the tensors reaches every target level from the same level",
			func(c *Argument, grouped Fact) {
				n := c.FixAs[Nat]()
				c.Take(n)
				truncatedX := c.TermAs[Fun[D, SiteTensor[A, B]]](
					"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), n, X(e)), v)")
				truncatedY := c.TermAs[Fun[D, SiteTensor[A, B]]](
					"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), n, Y(e)), w)")
				c.Show(
					"on E the truncations at n are the tensors themselves",
					By(
						truncationsAreTensors,
						grouped,
						SimultaneousRestrictionOnIndexSet.At(K, ν, S, E, groupedX, groupedY, truncatedX, truncatedY)))
			})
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
		second := a.Conjuncts(
			a.Unfolded(fromZ, SimultaneousRestrictionDef),
			"every Z(e) with e in E is a tensor on S",
			"steps of integral maps at sites of S carry Z to Y")
		a.Show(
			"the Z(e) are tensors on S, and the two stretches of steps join X to Z",
			Unfold(SimultaneousRestrictionDef),
			By(second[0], first[1], second[1], closure.ReflexiveTransitiveClosureTransitive))
	}),
})}

// TruncationRestrictionCompose — restrictions through truncations compose: for
// a target level n of X the first restriction gives a level m of Y, and for m
// as target level of Y the second gives a level k of Z; the truncations of X at
// n are a simultaneous restriction of those of Y at m, these of those of Z at
// k, and simultaneous restrictions compose.
var TruncationRestrictionCompose = truncationRestrictionComposeThm{family.Add(registry.ProofEntry{
	Name:    "TruncationRestrictionCompose",
	Key:     "prop_df513f492e362029",
	Reading: "Restrictions through truncations, on one set of sites and one index set, compose.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y Z:(D → site_tensor(A, num)). " +
			"∀u v w:(num → B).",
		Hypotheses: []string{
			"truncation_restriction(K, ν, S, E, X, u, Y, v)",
			"truncation_restriction(K, ν, S, E, Y, v, Z, w)",
		},
		Conclusion: "truncation_restriction(K, ν, S, E, X, u, Z, w)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y, Z *Arrow[D, SiteTensor[A, Nat]],
		u, v, w *Arrow[Nat, B],
		fromY, fromZ Fact,
	) {
		levelsY := a.Unfolded(fromY, TruncationRestrictionDef)
		levelsZ := a.Unfolded(fromZ, TruncationRestrictionDef)
		a.Do(Unfold(TruncationRestrictionDef))
		n := a.FixAs[Nat]()
		m, atN := a.UnpackAs[Nat](levelsY.At(n))
		k, atM := a.UnpackAs[Nat](levelsZ.At(m), "k")
		a.Take(k)
		a.Show(
			"the truncations of X at n restrict those of Y at m, which restrict those of Z at k",
			By(atN, atM, SimultaneousRestrictionCompose))
	}),
})}
