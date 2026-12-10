// The elementary face identities for the tuples of a family of morphisms.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// OverlapSourceObject — Every overlap tuple lives over an object of its category.
var OverlapSourceObject = overlapSourceObjectThm{family.Add(registry.ProofEntry{
	Name: "OverlapSourceObject",
	Key:  "prop_b06dcc4d131617e8",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀S:set(M). ∀p:num. ∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{"category(C)", "t ∈ overlap_tuples(C, S, p)"},
		Conclusion: "overlap_source(C, t) ∈ C.objects",
	}, func(a *Argument, C *Expr[CategoryOps[A, M]], S *Expr[Set[M]], p *Expr[Nat],
		t *Expr[Prod[Nat, Fun[Nat, Prod[M, M]]]], cat, tuple Fact) {
		parts := a.Conjuncts(
			a.Unfolded(tuple, OverlapTuplesDef),
			"the degree is p",
			"the entries through p are compatible morphisms",
			"the tail is junk")
		first := a.TermAs[M]("snd(snd(t, 0))")
		a.Show(
			"the first leg is a morphism, so its source is an object",
			Unfold(OverlapSourceDef),
			By(
				parts[1].At(a.Ctx().Nat(0)),
				category.MorphismEnds.Read(cat).AsFact().At(first),
				nat_order.ZeroLessEq))
	}),
})}

// overlapTuplesAmongAll — a tuple of degree n records n as its degree, so
// the tuples of one degree are among the tuples of all degrees, the index
// set of the product the cochains live in.
var overlapTuplesAmongAll = overlapTuplesAmongAllThm{family.Add(registry.ProofEntry{
	Name: "overlapTuplesAmongAll",
	Key:  "prop_654a079c9e43960b",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀S:set(M). ∀n:num.",
		Conclusion: "overlap_tuples(C, S, n) ⊆ " +
			"{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}",
	}, func(a *Argument, C *Expr[CategoryOps[A, M]], S *Expr[Set[M]], n *Expr[Nat]) {
		a.Do(Simp(Fwd(set_basic.SubsetDef)))
		t := a.FixAs[overlapTuple]("t")
		tuple := a.Assume()
		a.Show(
			"the tuple records its degree",
			BySets(tuple, InOverlapTuples.At(C, S, n, t)))
	}),
})}

// OverlapDeleteTwice — Removing two entries shifts the later index down by
// one: the face identity d_i d_j = d_{j−1} d_i on the tuples of a family of
// morphisms. It is simplicial_set.SimplexFaceFace on another carrier, the
// pairs of a tuple with its degree beside them where simplex_face reads a
// sequence of numbers; the corpus has no face operation polymorphic in the
// entries, so each carrier proves its own.
var OverlapDeleteTwice = overlapDeleteTwiceThm{family.Add(registry.ProofEntry{
	Name: "OverlapDeleteTwice",
	Key:  "prop_41645860bcef9fde",
	Build: family.Theorem(Statement{
		Binders:    "∀t:prod(num, num → prod(M, M)). ∀i j:num.",
		Hypotheses: []string{"i < j"},
		Conclusion: "overlap_delete(overlap_delete(t, j), i) = overlap_delete(overlap_delete(t, i), j - 1)",
	}, func(a *Argument, t *Expr[Prod[Nat, Fun[Nat, Prod[M, M]]]], i, j *Expr[Nat], before Fact) {
		a.Show(
			"compare the degrees and then each entry of the two faces",
			Simp(
				Fwd(OverlapDeleteDef),
				Fwd(carrier.TupleTakeDef),
				Fwd(carrier.TupleDeleteDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())),
				Fwd(pairs.PairEq)),
			Funext(),
			SplitConj(
				Case(
					"both deletions lower the degree twice",
					Refl()),
				Case(
					"both orders skip precisely i and j",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("k")
						b.Cases(b.Term("k < fst(t) - 1"))
						b.When(
							"a retained entry has the same original index",
							func(c *Argument, inside Fact) {
								c.Show(
									"skipping i first shifts the later index to j − 1",
									ByArith(before, inside))
							})
						b.Otherwise(
							"both tails are junk",
							func(c *Argument, tail Fact) {
								c.Show(
									"the coordinate is past the last entry in either order",
									ByArith(before, tail))
							})
					}))))
	}),
})}

// OverlapDeletePull — Deleting a face of a positive-degree tuple commutes with precomposition.
var OverlapDeletePull = overlapDeletePullThm{family.Add(registry.ProofEntry{
	Name: "OverlapDeletePull",
	Key:  "prop_a516d54931ba2e30",
	Reading: "The positive degree is load-bearing. At degree 0, 0 − 1 = 0: deleting the one " +
		"entry leaves a tuple of degree 0 whose entries are all junk, and pulling that back " +
		"composes the second part of the junk entry 0 with h, where pulling first and then deleting " +
		"leaves it junk. The differential deletes entries of tuples of positive degree only.",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A, M). ∀t:prod(num, num → prod(M, M)). ∀i:num. ∀h:M.",
		Hypotheses: []string{"0 < fst(t)"},
		Conclusion: "overlap_delete(overlap_pull(C, t, h), i) = overlap_pull(C, overlap_delete(t, i), h)",
	}, func(a *Argument, C *Expr[CategoryOps[A, M]], t *Expr[Prod[Nat, Fun[Nat, Prod[M, M]]]],
		i *Expr[Nat], h *Expr[M], positive Fact) {
		a.Show(
			"precomposition reads each retained leg at its original index",
			Simp(
				Fwd(OverlapDeleteDef),
				Fwd(carrier.TupleTakeDef),
				Fwd(carrier.TupleDeleteDef),
				Fwd(OverlapPullDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())),
				Fwd(pairs.PairEq)),
			Funext(),
			SplitConj(
				Case(
					"only deletion changes the degree",
					Refl()),
				Case(
					"compare the retained entries and the tail",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("k")
						b.Cases(b.Term("k < fst(t)"))
						b.When(
							"a retained leg is composed with h",
							func(c *Argument, inside Fact) {
								c.Show(
									"the two orders precompose the same leg",
									ByArith(positive, inside))
							})
						b.Otherwise(
							"both tails are junk",
							func(c *Argument, tail Fact) {
								c.Show(
									"the position lies beyond the shortened tuple",
									ByArith(positive, tail))
							})
					}))))
	}),
})}
