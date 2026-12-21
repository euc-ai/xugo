package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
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

// NatSumMonotone — a finite sum of natural numbers grows with its summand: the
// larger sum adds the pointwise differences to the smaller one.
var NatSumMonotone = natSumMonotoneThm{family.Add(registry.ProofEntry{
	Name: "NatSumMonotone",
	Key:  "prop_29acbc65b6fd78cd",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f g:(A → num).",
		Hypotheses: []string{"finite(s)", "∀x:A. x ∈ s ⇒ f(x) ≤ g(x)"},
		Conclusion: "Σ_{x∈s} f(x) ≤ Σ_{x∈s} g(x)",
	}, func(a *Argument, s *Expr[Set[A]], f, g *Arrow[A, Nat], finite, order Fact) {
		difference := a.TermAs[Fun[A, Nat]]("λx:A. g(x) - f(x)")
		addDifference := a.TermAs[Fun[A, Nat]]("λx:A. f(x) + (g(x) - f(x))")
		pointwise := a.Have(
			"adding the pointwise difference gives the larger summand",
			"∀x:A. x ∈ s ⇒ f(x) + (g(x) - f(x)) = g(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]()
				inS := b.Assume()
				b.Show(
					"the difference is taken from the larger value",
					ByArith(inS, order.At(x)))
			}))
		larger := a.Have(
			"sum the increased summands",
			"Σ_{x∈s} (f(x) + (g(x) - f(x))) = Σ_{x∈s} g(x)",
			By(pointwise, nat_sum.Congruence.At(s, addDifference, g)))
		a.Show(
			"the sum of the differences is nonnegative",
			ByArith(finite, larger, nat_sum.Add.At(f, difference, s)))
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

// CardProductDependent — the pairs (x, y) with x in a finite set s and y in a
// finite set t(x) number Σ_{x∈s} card(t(x)): the pairs over x are t(x) paired
// with x, and the first coordinate sorts every pair into exactly one of them.
var CardProductDependent = cardProductDependentThm{family.Add(registry.ProofEntry{
	Name: "CardProductDependent",
	Key:  "prop_1456c011838581ea",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀t:(A → set(B)).",
		Hypotheses: []string{"finite(s)", "∀x:A. x ∈ s ⇒ finite(t(x))"},
		Conclusion: "card({(x, y) | x:A, y:B | x ∈ s ∧ y ∈ t(x)}) = Σ_{x∈s} card(t(x))",
	}, func(a *Argument, s *Expr[Set[A]], t *Arrow[A, Set[B]], finiteS, finiteT Fact) {
		D, pairsDef := a.LetAs[Set[Prod[A, B]]]("D", "{(x, y) | x:A, y:B | x ∈ s ∧ y ∈ t(x)}")
		finite := a.Have(
			"the dependent product of finite rows is finite",
			"finite(D)",
			pairsDef.Rw(),
			By(
				finiteS,
				finiteT,
				finite_set.FiniteProductDependent.At(
					a.TermAs[Fun2[A, B, Prod[A, B]]]("λ(x:A) (y:B). (x, y)"), s, t)))
		first := a.Have(
			"each pair lies over exactly one point of s",
			"∀e:prod(A, B). e ∈ D ⇒ ∃!x:A. x ∈ s ∧ fst(e) = x",
			Derive(func(b *Argument) {
				b.FixAs[Prod[A, B]]("e")
				inD := b.Assume()
				b.Show(
					"its first coordinate is that point",
					BySets(b.Simplified(inD, Fwd(pairsDef)), pairs.Fst))
			}))
		fibres := a.Have(
			"the pairs over x are t(x) paired with x",
			"∀x:A. x ∈ s ⇒ has_size({e:prod(A, B) | e ∈ D ∧ fst(e) = x}, card(t(x)))",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inS := b.Assume()
				pairing := b.TermAs[Fun[B, Prod[A, B]]]("λy:B. (x, y)")
				row := b.TermAs[Set[B]]("t(x)")
				over := b.Have(
					"the second coordinate parametrizes the pairs over x",
					"{e:prod(A, B) | e ∈ D ∧ fst(e) = x} = image(λy:B. (x, y), t(x))",
					pairsDef.Rw(),
					Simp(Fwd(set_basic.Extension)),
					b.ForEach(func(e *Expr[Prod[A, B]]) Action {
						return BySets(inS, set_basic.InImage.At(pairing, row, e), pairs.PairEta.At(e), pairs.Fst, pairs.Snd)
					}))
				b.Show(
					"pairing with x is one-to-one on the row",
					over.Rw(),
					By(
						inS,
						finiteT.At(x),
						cardinality.FiniteHasSize.At(row),
						pairs.PairInjectiveRight.At(x, row),
						cardinality.HasSizeImageInj.At(pairing, row, b.TermAs[Nat]("card(t(x))"))))
			}))
		a.Show(
			"add the sizes of the fibres",
			By(
				pairsDef,
				finite,
				first,
				fibres,
				nat_sum.CardByFibres.At(
					D,
					s,
					a.TermAs[Fun2[Prod[A, B], A, Bool]]("λe:prod(A, B). λx:A. fst(e) = x"),
					a.TermAs[Fun[A, Nat]]("λx:A. card(t(x))"))))
	}),
})}
