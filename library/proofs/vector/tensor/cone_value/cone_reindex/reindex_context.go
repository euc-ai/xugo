// reindex_context.go — a triangular change of variables: it is one-to-one on
// the assignments, and reading the body of a context along it gives a context.

package cone_reindex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTriangularInjective — a triangular change of variables is one-to-one on
// the assignments: two assignments of D with one image agree, read at the
// sector of a variable of D, on the variables of C within it, so they agree
// on the variables of D within it, that variable among them; and past the
// variables both are zero.
var ConeTriangularInjective = coneTriangularInjectiveThm{family.Add(registry.ProofEntry{
	Name: "ConeTriangularInjective",
	Key:  "prop_e5439d48a5bc28d3",
	Build: family.Theorem(Statement{
		Binders:    "∀C D:cone_context(A). ∀σ:((num → num) → num → num).",
		Hypotheses: []string{"cone_triangular(C, D, σ)"},
		Conclusion: "injective_on(cone_assignments(D), σ)",
	}, func(
		a *Argument,
		C, D *Expr[ConeContext[A]],
		σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
		triangular Fact,
	) {
		agreement := ConeTriangularAgreement.Read(triangular)
		a.Show(
			"so σ is one-to-one on the assignments of D",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				same := b.Assume()
				agree := b.Have(
					"x and y agree on every variable of D",
					"∀i:num. i < D.arity ⇒ x(i) = y(i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						variable := c.Assume()
						images := c.Have(
							"σ(x) and σ(y), one assignment, agree on the variables of C within the sector of i",
							"∀k:num. k < C.arity ∧ sector_within(C.sector(k), D.sector(i)) ⇒ σ(x, k) = σ(y, k)",
							By(Normalized, same))
						own := c.Have(
							"the sector of i lies within itself",
							"sector_within(D.sector(i), D.sector(i))",
							By(plane_sector.SectorWithinDef, real_order_ring.LessEqRefl))
						c.Show(
							"so x and y agree on the variables of D within it, i among them",
							By(images, agreement.At(c.TermAs[Prod[Real, Real]]("D.sector(i)"), x, y), variable, own, same))
					}))
				members := b.Simplified(same, Fwd(cone_context.ConeAssignmentsDef))
				b.Show(
					"and both are zero past the variables",
					By(
						agree,
						members,
						indexed_functions.IndexedFunctionsExtensional.At(
							b.TermAs[Set[Nat]]("{i:num | i < D.arity}"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
							b.TermAs[Fun2[Nat, Nat, Bool]]("D.alphabet"),
							x,
							y)))
			}))
	}),
})}

// ConeReindexContext — reading the body of a context along a triangular change of variables gives
// a context: the change sends the assignments of D to those of C (ConeTriangularInto) and is
// one-to-one on them (ConeTriangularInjective), and a context read along such a map is a context
// (cone_context.ConeEmbeddedContext).
var ConeReindexContext = coneReindexContextThm{family.Add(registry.ProofEntry{
	Name: "ConeReindexContext",
	Key:  "prop_e58f48f273637f2b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:cone_context(A). ∀σ:((num → num) → num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"∀i:num. " +
				"    i < D.arity ⇒ finite(D.alphabet(i)) ∧ D.alphabet(i) ≠ ∅ ∧ fst(D.sector(i)) < snd(D.sector(i))",
			"cone_triangular(C, D, σ)",
			"cone_reads_along(C, D, σ)",
		},
		Conclusion: "cone_context_on(K, ν, D)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C, D *Expr[ConeContext[A]],
		σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
		context cone_context.ConeContextFact[on.K],
		alphabets, triangular, reads Fact,
	) {
		a.Show(
			"σ sends the assignments of D one-to-one to those of "+
				"C, so D, reading the body of C along σ, is a context",
			By(
				context,
				alphabets,
				ConeTriangularInto.Read(triangular),
				triangular,
				ConeTriangularInjective.At(C, D, σ),
				reads,
				cone_context.ConeEmbeddedContext.At(K, ν, C, D, σ)))
	}),
})}
