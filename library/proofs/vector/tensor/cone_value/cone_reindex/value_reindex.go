// value_reindex.go — reading the body of a context along a triangular change of variables keeps
// the value at every positive radius and the cone value.

package cone_reindex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeValueReindex — reading the body of a context along a triangular change of variables gives a
// context with the same value at every positive radius and the same cone value. The alphabets and
// sectors of the new context are assumed finite and nonempty, and of positive length: of the
// clauses of a context it is the one the change of variables does not supply. The new body is then
// a context (ConeReindexContext). Past a level at which both contexts are levels, their truncations
// are finite-legged contexts related by the same change (ConeTruncateReindex), so their tensors
// with rear taps take one value at every radius (ReindexBackedValue); the rear references agree
// (ConeReindexRearReference), hence the backed values do at every such level and radius, and so do
// the values at every positive radius and the cone values (cone_value.ConeValueLevelEqual).
var ConeValueReindex = coneValueReindexThm{family.Add(registry.ProofEntry{
	Name: "ConeValueReindex",
	Key:  "prop_486634b392914db0",
	Reading: "Reading the body of a context along a triangular change of variables gives " +
		"a context with the same value at every positive radius and the same cone value.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀σ:((num → num) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀i:num. " +
				"    i < D.arity ⇒ finite(D.alphabet(i)) ∧ D.alphabet(i) ≠ ∅ ∧ fst(D.sector(i)) < snd(D.sector(i))",
			"cone_triangular(C, D, σ)",
			"cone_reads_along(C, D, σ)",
		},
		Conclusion: "cone_context_on(K, ν, D) ∧ " +
			"(∀r:real. &0 < r ⇒ cone_rear_value(K, p, D, r) = cone_rear_value(K, p, C, r)) ∧ " +
			"cone_value(K, p, D) = cone_value(K, p, C)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D *Expr[ConeContext[A]],
		σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
		functional tensor_functional.TensorFunctionalFact[on.K],
		contextC cone_context.ConeContextFact[on.K],
		alphabetsD, triangular, reads Fact,
	) {
		contextD := a.Have(
			"reading the body of C along σ gives a context",
			"cone_context_on(K, ν, D)",
			By(contextC, alphabetsD, triangular, reads, ConeReindexContext))
		_, levelC := a.ObtainAs[Nat](
			"every n from some N₁ on is a level of C",
			"∃N:num. ∀n:num. N ≤ n ⇒ cone_level(K, C, n)",
			By(cone_context.ConeEventualLevel.Read(contextC)),
			Named("N₁"))
		_, levelD := a.ObtainAs[Nat](
			"and every n from some N₂ on a level of D",
			"∃N:num. ∀n:num. N ≤ n ⇒ cone_level(K, D, n)",
			By(cone_context.ConeEventualLevel.Read(contextD)),
			Named("N₂"))
		levelwise := a.Have(
			"from N₁ + N₂ on the truncations of D and C have one backed value at every radius",
			Statement{
				Binders: "∀n:num. ∀r:real.",
				Hypotheses: []string{
					"N₁ + N₂ ≤ n ∧ &0 < r",
				},
				Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, D), r) = " +
					"cone_backed_value(K, p, cone_truncate(K, n, C), r)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				r := b.FixAs[Real]("r")
				bounds := b.Assume()
				past := b.Have(
					"n is past both thresholds and r is positive",
					"N₁ ≤ n ∧ N₂ ≤ n ∧ &0 < r",
					ByArith(bounds))
				levels := b.Have(
					"so n is a level of C and of D",
					"cone_level(K, C, n) ∧ cone_level(K, D, n)",
					By(levelC.At(n), levelD.At(n), past))
				truncatedC := b.TermAs[ConeContext[A]]("cone_truncate(K, n, C)")
				truncatedD := b.TermAs[ConeContext[A]]("cone_truncate(K, n, D)")
				backed := b.Have(
					"the truncations are finite-legged contexts, D's read from "+
						"C's along σ, so their tensors with rear taps take one value",
					"p(cone_backed(K, cone_truncate(K, n, D), r)) = p(cone_backed(K, cone_truncate(K, n, C), r))",
					By(
						functional,
						contextC,
						contextD,
						levels,
						triangular,
						reads,
						past,
						At(ConeTruncateReindex, K, ν, C, D, σ, n),
						At(ReindexBackedValue, K, ν, p, truncatedC, truncatedD, σ, r)))
				b.Show(
					"and the rear references of C and D agree, so do the backed values",
					By(
						cone_context.ConeAlphabets.Read(contextC),
						alphabetsD,
						triangular,
						backed,
						cone_value.ConeBackedValueTruncation.At(K, p, D, n, r),
						cone_value.ConeBackedValueTruncation.At(K, p, C, n, r),
						At(ConeReindexRearReference, C, D, σ, r)))
			}))
		a.Show(
			"so D is a context whose values at every positive radius and cone value are those of C",
			By(
				functional,
				contextC,
				contextD,
				levelwise,
				At(cone_value.ConeValueLevelEqual, K, ν, p, C, D, a.TermAs[Nat]("N₁ + N₂"))))
	}),
})}

// ConeReindexedBody puts the legs of P on the variables of B. Their
// values are read along the triangular map from B to P. The result
// keeps the cone value of P, with no change in leg order.
var ConeReindexedBody = coneReindexedBodyThm{family.Add(registry.ProofEntry{
	Name: "ConeReindexedBody",
	Key:  "prop_334eabdd91f35690",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀P B:cone_context(A). " +
			"∀σ:((num → num) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"∀i:num. " +
				"    i < B.arity ⇒ finite(B.alphabet(i)) ∧ B.alphabet(i) ≠ ∅ ∧ fst(B.sector(i)) < snd(B.sector(i))",
			"cone_context_on(K, ν, P)",
			"cone_triangular(P, B, σ)",
		},
		Conclusion: "cone_context_on(K, ν, «reordered») ∧ " +
			"cone_value(K, p, «reordered») = cone_value(K, p, P) ∧ " +
			"«reordered».arity = B.arity ∧ " +
			"«reordered».alphabet = B.alphabet ∧ " +
			"«reordered».sector = B.sector ∧ " +
			"«reordered».legs = P.legs ∧ " +
			"«reordered».site = P.site ∧ " +
			"(∀x:(num → num). «reordered».body(x) = P.body(σ(x)))",
		Abbrev: Abbrev{{Name: "reordered", Text: "cone_context_of(B.arity, " +
			"    B.alphabet, " +
			"    B.sector, " +
			"    P.legs, " +
			"    P.site, " +
			"    λx:(num → num). P.body(σ(x)))"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			P, B *Expr[ConeContext[A]],
			σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
			functional, alphabets, validP, triangular Fact,
		) {

			fields := a.Have(
				"keep the variables of B and pull the bodies of P along the reindexing",
				"«reordered».arity = B.arity ∧ "+
					"«reordered».alphabet = B.alphabet ∧ "+
					"«reordered».sector = B.sector ∧ "+
					"«reordered».legs = P.legs ∧ "+
					"«reordered».site = P.site ∧ "+
					"(∀x:(num → num). «reordered».body(x) = P.body(σ(x)))",
				Simp(
					Fwd(cone_context.ConeArityDef),
					Fwd(cone_context.ConeAlphabetDef),
					Fwd(cone_context.ConeSectorDef),
					Fwd(cone_context.ConeLegsDef),
					Fwd(cone_context.ConeSiteDef),
					Fwd(cone_context.ConeBodyDef)),
				Basic())
			assignments := a.Have(
				"the admissible assignments are those of B",
				"cone_assignments(«reordered») = cone_assignments(B)",
				Simp(
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(cone_context.ConeArityDef),
					Fwd(cone_context.ConeAlphabetDef)),
				Basic())
			variables := a.Have(
				"the new context inherits its alphabets and sectors from B",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < «reordered».arity"},
					Conclusion: "finite(«reordered».alphabet(i)) ∧ " +
						"«reordered».alphabet(i) ≠ ∅ ∧ " +
						"fst(«reordered».sector(i)) < snd(«reordered».sector(i))",
				},
				By(fields, alphabets))
			mapOn := a.Have(
				"the same map is triangular on the reordered context",
				"cone_triangular(P, «reordered», σ)",
				Simp(Fwd(ConeTriangularDef), Fwd(assignments), Fwd(fields)),
				By(Normalized, triangular, ConeTriangularDef.At(P, B, σ)))
			reads := a.Have(
				"the reindexed context keeps the legs of P and reads its body along σ",
				"cone_reads_along(P, «reordered», σ)",
				Simp(Fwd(cone_context.ConeReadsAlongDef), Fwd(fields)),
				Basic())
			a.Show(
				"triangular reindexing preserves the cone value",
				By(
					variables,
					fields,
					functional,
					validP,
					reads,
					mapOn,
					ConeValueReindex.At(K, ν, p, P, a.TermAs[ConeContext[A]]("«reordered»"), σ)))
		}),
})}
