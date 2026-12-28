package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// RealSumTranspose — a weighted sum of finite linear forms in t is the linear
// form whose coefficients are the weighted column sums: each weight moves
// inside its row, the two finite sums exchange, and t(e) leaves each column.
var RealSumTranspose = realSumTransposeThm{family.Add(registry.ProofEntry{
	Name: "RealSumTranspose",
	Key:  "prop_4481c138f699c661",
	Build: family.Theorem(Statement{
		Binders:    "∀Q:set(A). ∀D:set(B). ∀w:(A → real). ∀H:(A → B → real). ∀t:(B → real).",
		Hypotheses: []string{"finite(Q)", "finite(D)"},
		Conclusion: "Σ_{q∈Q} w(q) * (Σ_{e∈D} H(q, e) * t(e)) = Σ_{e∈D} (Σ_{q∈Q} w(q) * H(q, e)) * t(e)",
	}, func(
		a *Argument,
		Q *Expr[Set[A]],
		D *Expr[Set[B]],
		w *Arrow[A, Real],
		H *Arrow2[A, B, Real],
		t *Arrow[B, Real],
		finiteQ, finiteD Fact,
	) {
		rows := a.Have(
			"each weight moves inside its row",
			"∀q:A. q ∈ Q ⇒ w(q) * (Σ_{e∈D} H(q, e) * t(e)) = Σ_{e∈D} (w(q) * H(q, e)) * t(e)",
			Derive(func(b *Argument) {
				b.FixAs[A]("q")
				b.Assume()
				b.Show(
					"distribute the weight over the row",
					Simp(Rev(real_construction.MulAssoc)),
					By(real_sum.ScalarLeft.At(
						b.TermAs[Real]("w(q)"), b.TermAs[Fun[B, Real]]("λe:B. H(q, e) * t(e)"), D)))
			}))
		columns := a.Have(
			"t(e) leaves each column",
			"∀e:B. e ∈ D ⇒ Σ_{q∈Q} (w(q) * H(q, e)) * t(e) = (Σ_{q∈Q} w(q) * H(q, e)) * t(e)",
			Derive(func(b *Argument) {
				b.FixAs[B]("e")
				b.Assume()
				b.Show(
					"factor t(e) out of the column",
					By(real_sum.ScalarRight.At(
						b.TermAs[Real]("t(e)"), b.TermAs[Fun[A, Real]]("λq:A. w(q) * H(q, e)"), Q)))
			}))
		a.Show(
			"exchange the two finite sums",
			By(
				rows,
				columns,
				finiteQ,
				finiteD,
				real_sum.Congruence.At(
					Q,
					a.TermAs[Fun[A, Real]]("λq:A. w(q) * (Σ_{e∈D} H(q, e) * t(e))"),
					a.TermAs[Fun[A, Real]]("λq:A. Σ_{e∈D} (w(q) * H(q, e)) * t(e)")),
				real_sum.Swap.At(Q, D, a.TermAs[Fun2[A, B, Real]]("λ(q:A) (e:B). (w(q) * H(q, e)) * t(e)")),
				real_sum.Congruence.At(
					D,
					a.TermAs[Fun[B, Real]]("λe:B. Σ_{q∈Q} (w(q) * H(q, e)) * t(e)"),
					a.TermAs[Fun[B, Real]]("λe:B. (Σ_{q∈Q} w(q) * H(q, e)) * t(e)"))))
	}),
})}

// FiniteSubsetOfImage — a set of values taken on a finite set is finite: it
// lies in the finite image.
var FiniteSubsetOfImage = finiteSubsetOfImageThm{family.Add(registry.ProofEntry{
	Name: "FiniteSubsetOfImage",
	Key:  "prop_5f3b3b652eca3d6c",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f:(A → B). ∀t:set(B).",
		Hypotheses: []string{"finite(s)", "t ⊆ image(f, s)"},
		Conclusion: "finite(t)",
	}, func(a *Argument, s *Expr[Set[A]], f *Arrow[A, B], t *Expr[Set[B]], finite, within Fact) {
		a.Show(
			"a subset of the finite image is finite",
			By(
				finite,
				within,
				finite_set.FiniteImage.At(f, s),
				finite_set.FiniteSubset.At(t, a.TermAs[Set[B]]("image(f, s)"))))
	}),
})}

// ListingInjective — a listing of a set by as many positions as it has
// elements repeats none: a map onto a set from a segment of its size is
// injective.
var ListingInjective = listingInjectiveThm{family.Add(registry.ProofEntry{
	Name: "ListingInjective",
	Key:  "prop_4ff8634f86231fd9",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f:(num → A).",
		Hypotheses: []string{"image(f, {i:num | i < card(s)}) = s"},
		Conclusion: "injective_on({i:num | i < card(s)}, f)",
	}, func(a *Argument, s *Expr[Set[A]], f *Arrow[Nat, A], onto Fact) {
		n := a.TermAs[Nat]("card(s)")
		a.Show(
			"the segment is finite and has the size of its image",
			By(
				onto,
				num_segment.FiniteBelowStrict.At(n),
				num_segment.CardBelowStrict.At(n),
				cardinality.ImageImpInjectiveGen.At(a.TermAs[Set[Nat]]("{i:num | i < card(s)}"), s, f)))
	}),
})}
