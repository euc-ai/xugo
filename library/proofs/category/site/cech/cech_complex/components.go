// A decomposition prescribes one value on every overlap tuple.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// CechComponentsLift — A prescribed family on the components has a value on every tuple by restriction.
var CechComponentsLift = cechComponentsLiftThm{family.Add(registry.ProofEntry{
	Name: "CechComponentsLift",
	Key:  "prop_27297333163ee5a0",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀S:set(M). " +
			"∀p:num. " +
			"∀N:set(prod(num, num → prod(M, M))). " +
			"∀res:(M → D → D). " +
			"∀v z:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{"overlap_decomposition(C, S, p, N)"},
		Conclusion: "∃w:(prod(num, num → prod(M, M)) → D). " +
			"    (∀t c:prod(num, num → prod(M, M)). ∀k:M. " +
			"        t ∈ overlap_tuples(C, S, p) ∧ «factor»(t, c, k) ⇒ w(t) = res(k, v(c))) ∧ " +
			"    (∀t:prod(num, num → prod(M, M)). t ∉ overlap_tuples(C, S, p) ⇒ w(t) = z(t))",
		Abbrev: Abbrev{
			{Name: "factor", Text: "λt:prod(num, num → prod(M, M)). λc:prod(num, num → prod(M, M)). λk:M. " +
				"    c ∈ N ∧ " +
				"    k ∈ C.morphisms ∧ " +
				"    C.source(k) = overlap_source(C, t) ∧ " +
				"    C.target(k) = overlap_source(C, c) ∧ " +
				"    t = overlap_pull(C, c, k)"},
			{Name: "value", Text: "λt:prod(num, num → prod(M, M)). " +
				"λy:D. " +
				"∀c:prod(num, num → prod(M, M)). " +
				"∀k:M. " +
				"    «factor»(t, c, k) ⇒ y = res(k, v(c))"},
		},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		p *Expr[Nat],
		N *Expr[Set[overlapTuple]],
		res *Arrow2[M, D, D],
		v, z *Arrow[overlapTuple, D],
		decomposition Fact,
	) {
		components := a.Conjuncts(
			a.Unfolded(decomposition, OverlapDecompositionDef),
			"components belong to the degree",
			"each tuple has a unique component and factorization map")
		values := a.Have(
			"every factorization prescribes the same value",
			"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, p) ⇒ ∃y:D. «value»(t, y)",
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				valid := b.Assume()
				c, k, factor := b.Obtain2As[overlapTuple, M](
					"take the unique component and factorization map",
					"∃c:prod(num, num → prod(M, M)). ∃k:M. "+
						"    c ∈ N ∧ "+
						"    k ∈ C.morphisms ∧ "+
						"    C.source(k) = overlap_source(C, t) ∧ "+
						"    C.target(k) = overlap_source(C, c) ∧ "+
						"    t = overlap_pull(C, c, k) ∧ "+
						"    (∀c':prod(num, num → prod(M, M)). ∀k':M. «factor»(t, c', k') ⇒ c' = c ∧ k' = k)",
					By(components[1].At(t), valid))
				b.Take(res.Apply(k, v.Apply(c)))
				b.FixAs[overlapTuple]("otherComponent")
				b.FixAs[M]("otherMorphism")
				otherFactor := b.Assume()
				b.Show(
					"uniqueness identifies both inputs of the restriction",
					By(factor, otherFactor))
			}))
		a.Take(a.TermAs[Fun[overlapTuple, D]]("λt:prod(num, num → prod(M, M)). " +
			"    COND(t ∈ overlap_tuples(C, S, p), (εy:D. «value»(t, y)), z(t))"))
		a.Do(SplitConj(
			Case(
				"on an overlap tuple choose the prescribed value",
				Derive(func(b *Argument) {
					t := b.FixAs[overlapTuple]("t")
					c := b.FixAs[overlapTuple]("c")
					k := b.FixAs[M]("k")
					factor := b.Assume()
					_, selected := b.ObtainChosen(
						"select the value shared by all factorizations",
						"∃y:D. «value»(t, y)",
						values.At(t),
						factor)
					b.Show(
						"the chosen value is the restriction along this factorization",
						By(selected.At(c, k), factor))
				})),
			Case(
				"off the tuples use the specified normalization",
				Derive(func(b *Argument) {
					b.FixAs[overlapTuple]("t")
					b.Show(
						"the conditional returns the specified off-degree value",
						By(b.Assume()))
				}))))
	}),
})}
