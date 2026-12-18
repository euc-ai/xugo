package sigma_algebra

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SigmaFiniteOperations — a sigma algebra contains the empty set and is closed under
// binary unions, intersections and differences. A sequence taking two values gives
// the union; relative complements give the remaining operations.
var SigmaFiniteOperations = sigmaFiniteOperationsThm{family.Add(registry.ProofEntry{
	Name: "SigmaFiniteOperations",
	Key:  "prop_645f65a8171a9695",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)).",
		Hypotheses: []string{"sigma_algebra_on(Ω, S)"},
		Conclusion: "∅ ∈ S ∧ (∀s t:set(A). s ∈ S ∧ t ∈ S ⇒ s ∪ t ∈ S ∧ s ∩ t ∈ S ∧ s ∖ t ∈ S)",
	}, func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], sigma Fact) {
		laws := a.Conjuncts(
			a.Unfolded(sigma, SigmaAlgebraOnDef),
			"Every measurable set lies in the carrier",
			"The carrier is measurable",
			"Relative complements are measurable",
			"Countable unions are measurable")
		inside, carrier, complements, countable := laws[0], laws[1], laws[2], laws[3]
		unions := a.Have(
			"Two values of a sequence give a binary union",
			"∀s t:set(A). s ∈ S ∧ t ∈ S ⇒ s ∪ t ∈ S",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("s")
				b.FixAs[Set[A]]("t")
				members := b.Assume()
				q, qDef := b.LetAs[Fun[Nat, Set[A]]]("q", "λn:num. COND(n = 0, s, t)")
				terms := b.Have(
					"Each term is one of the two measurable sets",
					"∀n:num. q(n) ∈ S",
					By(qDef, members))
				union := b.Have(
					"The sequence has precisely the desired union",
					"⋃image(q, 𝕌) = s ∪ t",
					BySets(qDef, peano.SucNotZero.At(b.TermAs[Nat]("0"))))
				b.Show(
					"Countable union closure gives the binary union",
					By(Normalized, countable.At(q), terms, union))
			}))
		intersections := a.Have(
			"De Morgan gives binary intersections",
			"∀s t:set(A). s ∈ S ∧ t ∈ S ⇒ s ∩ t ∈ S",
			Derive(func(b *Argument) {
				s := b.FixAs[Set[A]]("s")
				t := b.FixAs[Set[A]]("t")
				members := b.Assume()
				deMorgan := b.Have(
					"Relative complements express the intersection",
					"s ∩ t = Ω ∖ ((Ω ∖ s) ∪ (Ω ∖ t))",
					BySets(inside, members))
				b.Show(
					"Complement the union of the two complements",
					By(
						members,
						complements.At(s),
						complements.At(t),
						unions.At(b.TermAs[Set[A]]("Ω ∖ s"), b.TermAs[Set[A]]("Ω ∖ t")),
						complements.At(b.TermAs[Set[A]]("(Ω ∖ s) ∪ (Ω ∖ t)")),
						deMorgan))
			}))
		a.Show(
			"The empty set and the three binary operations are measurable",
			SplitConj(
				Case(
					"The complement of the carrier is empty",
					By(Normalized, carrier, complements.At(Ω), set_algebra.DiffEqEmpty.At(Ω))),
				Case(
					"Difference is intersection with a relative complement",
					Derive(func(b *Argument) {
						s := b.FixAs[Set[A]]("s")
						t := b.FixAs[Set[A]]("t")
						members := b.Assume()
						difference := b.Have(
							"The relative complement removes exactly the points of t",
							"s ∖ t = s ∩ (Ω ∖ t)",
							BySets(inside, members))
						b.Show(
							"Union, intersection and difference stay in the sigma algebra",
							By(
								Normalized,
								members,
								unions.At(s, t),
								intersections.At(s, t),
								complements.At(t),
								intersections.At(s, b.TermAs[Set[A]]("Ω ∖ t")),
								difference))
					}))))
	}),
})}

// SigmaFiniteIntersection — a σ-algebra on Ω holds the intersection within Ω
// of finitely many of its sets. By induction on the finite index set: over no
// index the intersection within Ω is Ω itself, and one more index cuts it by
// one more set of the σ-algebra, which is closed under binary intersections.
var SigmaFiniteIntersection = sigmaFiniteIntersectionThm{family.Add(registry.ProofEntry{
	Name: "SigmaFiniteIntersection",
	Key:  "prop_16abf9bde0fcaddb",
	Reading: "The intersection is taken within Ω because the intersection over " +
		"an empty index set is the universal set: over M = ∅ the statement says Ω ∈ T.",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀T:set(set(A)). ∀M:set(I). ∀E:(I → set(A)).",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, T)",
			"finite(M)",
			"∀i:I. i ∈ M ⇒ E(i) ∈ T",
		},
		Conclusion: "Ω ∩ ⋂image(E, M) ∈ T",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		T *Expr[Set[Set[A]]],
		M *Expr[Set[I]],
		E *Arrow[I, Set[A]],
		sigma, finiteM, members Fact,
	) {
		a.Show(
			"a σ-algebra on Ω holds the intersection within Ω of finitely many of its sets",
			ByInduction(
				At(
					finite_set.FiniteInduct.Inst[I](),
					a.TermAs[Set[Set[I]]]("λN:set(I). (∀i:I. i ∈ N ⇒ E(i) ∈ T) ⇒ Ω ∩ ⋂image(E, N) ∈ T")),
				finiteM,
				members,
				Case(
					"over no index the intersection is Ω itself",
					Derive(func(b *Argument) {
						whole := b.Have(
							"the empty intersection leaves Ω",
							"Ω ∩ ⋂image(E, ∅) = Ω",
							BySets())
						b.Show(
							"and Ω lies in T",
							By(whole, sigma, SigmaAlgebraOnDef))
					})),
				Case(
					"one more index cuts the intersection by one more set of T",
					Derive(func(b *Argument) {
						x := b.FixAs[I]("x")
						b.FixAs[Set[I]]("s")
						hypothesis := b.Assume()
						inserted := b.Assume()
						rest := b.Have(
							"the intersection over s lies in T, by the induction hypothesis",
							"Ω ∩ ⋂image(E, s) ∈ T",
							BySets(inserted, hypothesis))
						split := b.Have(
							"the index x cuts it by E(x)",
							"Ω ∩ ⋂image(E, insert(x, s)) = E(x) ∩ (Ω ∩ ⋂image(E, s))",
							Simp(Fwd(set_image.ImageClauses), Fwd(set_algebra.IntersInsert)),
							// ⋂image(E, s) held as one set B, which the set driver would otherwise open.
							BySets(DenotedAs("B", b.TermAs[Set[A]]("⋂image(E, s)"))))
						b.Show(
							"T is closed under intersections",
							split.Rw(),
							By(inserted.At(x), rest, sigma, set_basic.InInsert, SigmaFiniteOperations.At(Ω, T)))
					}))))
	}),
})}

// SigmaCountableIntersection — a σ-algebra on Ω holds the intersection of a
// sequence of its sets. Every term lies in Ω, so the intersection is Ω less the
// union of the terms' complements in Ω: each complement lies in the σ-algebra,
// so does their countable union, and so does its complement.
var SigmaCountableIntersection = sigmaCountableIntersectionThm{family.Add(registry.ProofEntry{
	Name: "SigmaCountableIntersection",
	Key:  "prop_5e1409ff2bdcc8e3",
	Reading: "The index type num makes the family nonempty, so the intersection " +
		"lies inside a(0) ⊆ Ω. An empty family would give the universal set.",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀a:(num → set(A)).",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"∀n:num. a(n) ∈ S",
		},
		Conclusion: "⋂image(a, 𝕌) ∈ S",
	}, func(
		arg *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		a *Arrow[Nat, Set[A]],
		sigma, members Fact,
	) {
		laws := arg.Conjuncts(
			arg.Unfolded(sigma, SigmaAlgebraOnDef),
			"Every measurable set lies in the carrier",
			"The carrier is measurable",
			"Relative complements are measurable",
			"Countable unions are measurable")
		inside, complements, countable := laws[0], laws[2], laws[3]
		deMorgan := arg.Have(
			"Every term lies in Ω, so the intersection is Ω less the union of the complements",
			"⋂image(a, 𝕌) = Ω ∖ ⋃image(λn:num. Ω ∖ a(n), 𝕌)",
			BySets(inside, members))
		union := arg.Have(
			"The complements of the terms are measurable, and so is their countable union",
			"⋃image(λn:num. Ω ∖ a(n), 𝕌) ∈ S",
			By(countable, complements, members))
		arg.Show(
			"The complement of that union in Ω is measurable",
			deMorgan.Rw(),
			By(complements, union))
	}),
})}

// SigmaFiniteUnion — a σ-algebra holds the union of finitely many of its
// members. By induction on the finite index set: the empty union is the empty
// set, and one more index adds one more member to the union.
var SigmaFiniteUnion = sigmaFiniteUnionThm{family.Add(registry.ProofEntry{
	Name: "SigmaFiniteUnion",
	Key:  "prop_2ad1570b35743e1",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀E:(B → set(A)). ∀k:set(B).",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"finite(k)",
			"∀i:B. i ∈ k ⇒ E(i) ∈ S",
		},
		Conclusion: "⋃image(E, k) ∈ S",
	}, func(
		arg *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		E *Arrow[B, Set[A]],
		k *Expr[Set[B]],
		sigma, finiteK, members Fact,
	) {
		operations := SigmaFiniteOperations.At(Ω, S)
		arg.Show(
			"by induction on the finite index set",
			ByInduction(finite_set.FiniteInduct, finiteK, Generalizing(members),
				Case(
					"no index: the empty union is the empty set",
					Derive(func(b *Argument) {
						b.Assume()
						b.Show(
							"∅ lies in S",
							By(
								Normalized,
								b.Have(
									"the empty union is empty",
									"⋃image(E, ∅) = ∅",
									SetTac()),
								sigma,
								operations))
					})),
				Case(
					"one more index adds one more member to the union",
					Derive(func(b *Argument) {
						b.FixAs[B]("x")
						b.FixAs[Set[B]]("s")
						smaller := b.Assume()
						inserted := b.Assume()
						b.Show(
							"the union of two members is a member",
							By(
								Normalized,
								b.Have(
									"the union over insert(x, s) adds E(x) to the union over s",
									"⋃image(E, insert(x, s)) = E(x) ∪ ⋃image(E, s)",
									SetTac()),
								sigma,
								b.Have(
									"E(x) is a member, and so is the union over s",
									"E(x) ∈ S ∧ ⋃image(E, s) ∈ S",
									By(inserted, smaller, set_basic.InInsert)),
								operations))
					}))))
	}),
})}
