// composition.go — restrictions through truncations agree with simultaneous restrictions where the
// legs have finitely many labels, and compose.

package truncation_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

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
			By(finiteLegs, tensor_family.SiteTruncateFinite))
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
						simultaneous_restriction.SimultaneousRestrictionOnIndexSet.At(
							K, ν, S, E, truncatedX, truncatedY, groupedX, groupedY)))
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
						simultaneous_restriction.SimultaneousRestrictionOnIndexSet.At(
							K, ν, S, E, groupedX, groupedY, truncatedX, truncatedY)))
			})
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
			By(atN, atM, simultaneous_restriction.SimultaneousRestrictionCompose))
	}),
})}
