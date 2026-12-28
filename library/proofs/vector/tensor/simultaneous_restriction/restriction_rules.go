// restriction_rules.go — the rules of a simultaneous restriction, read off its definition: the
// family it starts from is one of tensors on S, a family that agrees on the index set with a family
// of tensors on S restricts from it, one integral map at a site of S applied to every member of a
// restriction is again a restriction, and a property of families that passes back along both passes
// back along every restriction.

package simultaneous_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionSourceOn — the family a simultaneous restriction on S starts from is a
// family of tensors on S over the index set: the first half of the definition.
var SimultaneousRestrictionSourceOn = simultaneousRestrictionSourceOnThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionSourceOn",
	Key:  "prop_a5a1c81cc410be22",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, B)). " +
			"∀e:D.",
		Hypotheses: []string{
			"simultaneous_restriction(K, ν, S, E, X, Y)",
			"e ∈ E",
		},
		Conclusion: "site_tensor_on(field_ring(K), S, Y(e))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		e *Expr[D],
		restricted, inE Fact,
	) {
		a.Show(
			"read by the definition",
			By(restricted, inE, SimultaneousRestrictionDef))
	}),
})}

// SimultaneousRestrictionRefl — a family restricts from every family of tensors on S that it agrees
// with on the index set, by no map at all: no change on the index set is one step of the chain. In
// particular a family of tensors on S restricts from itself.
var SimultaneousRestrictionRefl = simultaneousRestrictionReflThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionRefl",
	Key:  "prop_61efc2a6fcc18811",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀E:set(D). ∀X Y:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, Y(e))",
			"∀e:D. e ∈ E ⇒ X(e) = Y(e)",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, E, X, Y)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		onS, agree Fact,
	) {
		a.Show(
			"the members of Y are tensors on S, and no change on E is one step from Y to X",
			Unfold(SimultaneousRestrictionDef),
			By(
				onS,
				agree,
				At(
					closure.ReflexiveTransitiveClosureStep,
					a.TermAs[Fun2[Fun[D, SiteTensor[A, B]], Fun[D, SiteTensor[A, B]], Bool]]("«familyStep»"),
					X,
					Y)))
	}),
})}

// SimultaneousRestrictionMap — one integral map at a site of S applied to every member of a
// restriction of Z gives a restriction of Z: the map is one more step of the chain, its site,
// labels and entries the step's, and the members of Z are tensors on S as before.
var SimultaneousRestrictionMap = simultaneousRestrictionMapThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionMap",
	Key:  "prop_bc93a5d475fb8794",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀X Y Z:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"simultaneous_restriction(K, ν, S, E, Y, Z)",
			"s ∈ S",
			"finite(L)",
			"∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)",
			"∀e:D. e ∈ E ⇒ X(e) = site_map(field_ring(K), s, L, M, Y(e))",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, E, X, Z)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		s *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		X, Y, Z *Arrow[D, SiteTensor[A, B]],
		restricted, site, finiteL, integral, mapped Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(restricted, SimultaneousRestrictionDef),
			"the members of Z are tensors on S",
			"a chain of family steps runs from Z to Y")
		onS, chain := parts[0], parts[1]
		oneMap := a.Have(
			"the map at s, applied to every member of Y, is one family step from Y to X",
			"«familyStep»(X, Y)",
			Derive(func(b *Argument) {
				b.Do(Right())
				b.Take(s)
				b.Take(L)
				b.Take(M)
				b.Show(
					"its site, labels and entries are the step's",
					By(site, finiteL, integral, mapped))
			}))
		step := a.Have(
			"one step is a chain",
			"reflexive_transitive_closure(«familyStep», X, Y)",
			By(oneMap, closure.ReflexiveTransitiveClosureStep))
		a.Show(
			"the members of Z are tensors on S, and the chain from Z to Y followed by the step reaches X",
			Unfold(SimultaneousRestrictionDef),
			By(onS, step, chain, closure.ReflexiveTransitiveClosureTransitive))
	}),
})}

// SimultaneousRestrictionInduction — a property of families that reads a family on the index set
// only, and passes from a family to its image under one integral map at a site of S applied to
// every member, passes from Y to every restriction of Y: a step of the chain is no change on the
// index set or one such map, so the property passes back along each step and hence along the chain.
var SimultaneousRestrictionInduction = simultaneousRestrictionInductionThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionInduction",
	Key:  "prop_7e6e00097d8c6a51",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀P:((D → site_tensor(A, B)) → bool). " +
			"∀X Y:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"∀U V:(D → site_tensor(A, B)). (∀e:D. e ∈ E ⇒ U(e) = V(e)) ∧ P(V) ⇒ P(U)",
			"∀V:(D → site_tensor(A, B)). ∀s:B. ∀L:set(num → num). ∀M:((num → num) → (num → num) → A). " +
				"    s ∈ S ∧ " +
				"    finite(L) ∧ " +
				"    (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
				"    P(V) ⇒ " +
				"    P(λe:D. site_map(field_ring(K), s, L, M, V(e)))",
			"simultaneous_restriction(K, ν, S, E, X, Y)",
			"P(Y)",
		},
		Conclusion: "P(X)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		P *Expr[Set[Fun[D, SiteTensor[A, B]]]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		onIndexSet, passes, restricted, atY Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(restricted, SimultaneousRestrictionDef),
			"the members of Y are tensors on S",
			"a chain of family steps runs from Y to X")
		chain := parts[1]
		stepBack := a.Have(
			"the property passes back along a family step",
			"∀U V:(D → site_tensor(A, B)). «familyStep»(U, V) ∧ P(V) ⇒ P(U)",
			Derive(func(b *Argument) {
				U := b.FixAs[Fun[D, SiteTensor[A, B]]]("U")
				V := b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				given := b.Conjuncts(
					b.Assume(),
					"U is one family step from V",
					"V has the property")
				step, atV := given[0], given[1]
				b.Show(
					"the step is no change or one site map",
					step.SplitDisj(
						LeftHolds(
							"no change on E, and the property reads the family on E only",
							Given(func(c *Argument, same Fact) {
								c.Show(
									"U has the property with V",
									By(same, atV, onIndexSet.At(U, V)))
							})),
						RightHolds(
							"one integral site map at a site of S applied to every member",
							Given(func(c *Argument, mapped Fact) {
								s, L, M, local := c.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
									mapped, "s", "L", "M")
								image := c.TermAs[Fun[D, SiteTensor[A, B]]](
									"λe:D. site_map(field_ring(K), s, L, M, V(e))")
								atImage := c.Have(
									"the image of V under the map has the property",
									"P(λe:D. site_map(field_ring(K), s, L, M, V(e)))",
									By(local, atV, passes.At(V, s, L, M)))
								c.Show(
									"U is that image on E",
									By(local, atImage, onIndexSet.At(U, image)))
							}))))
			}))
		a.Show(
			"Y has the property, and it passes back along the chain from Y to X",
			By(
				stepBack,
				chain,
				atY,
				At(
					closure.ReflexiveTransitiveClosureReflects,
					a.TermAs[Fun2[Fun[D, SiteTensor[A, B]], Fun[D, SiteTensor[A, B]], Bool]]("«familyStep»"),
					P,
					X,
					Y)))
	}),
})}
