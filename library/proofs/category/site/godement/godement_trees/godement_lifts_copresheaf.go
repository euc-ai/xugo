// godement_lifts_copresheaf.go — the lifts of the points of a family form a
// copresheaf: push-forward keeps the point index and applies the point
// functor to the lift.

package godement_trees

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementLiftsCopresheaf — Push-forward preserves the point index
// and applies the point functor to the second coordinate of a lift.
var GodementLiftsCopresheaf = godementLiftsCopresheafThm{family.Add(registry.ProofEntry{
	Name: "GodementLiftsCopresheaf",
	Key:  "prop_319136230ec9fa1a",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z).",
		Hypotheses: []string{"category(C)", "«sitePoints»"},
		Conclusion: "site_copresheaf(C, godement_lifts(X, P), «pushLift»)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the category",
			"the family consists of points")
		read := func(c *Argument, at Fact) (Fact, Fact, Fact) {
			index := c.TermAs[I]("fst(q)")
			guard := c.Have(
				"the lift belongs to one of the points",
				"fst(q) ∈ X",
				BySets(at, GodementLiftsDef))
			point := c.Have(
				"the indexed family member is a point",
				"site_point(C, J, P(fst(q)), a(fst(q)))",
				By(guard, hypotheses[1].At(index)))
			laws := c.Conjuncts(
				c.Unfolded(
					site_points.FilteringFunctor.Read(site_points.SitePointFiltering.Read(point)).AsFact(),
					site_points.SiteCopresheafDef),
				"category",
				"push-forward of lifts",
				"identity on lifts",
				"composition of push-forwards")
			return laws[1], laws[2], laws[3]
		}
		b.Do(Simp(Fwd(site_points.SiteCopresheafDef)), SplitConjAll(
			Case(
				"the underlying category",
				By(hypotheses[0])),
			Case(
				"morphisms push lifts into the target set of lifts",
				Derive(func(c *Argument) {
					f := c.FixAs[M]("f")
					c.FixAs[Prod[I, Z]]("q")
					at := c.Assume()
					carry, _, _ := read(c, at)
					c.Show(
						"push the second coordinate and retain the point index",
						BySets(at, GodementLiftsDef, pairs.Fst, pairs.Snd, carry.At(f, c.TermAs[Z]("snd(q)"))))
				})),
			Case(
				"identity morphisms fix the lifts",
				Derive(func(c *Argument) {
					U := c.FixAs[A]("U")
					c.FixAs[Prod[I, Z]]("q")
					at := c.Assume()
					_, fix, _ := read(c, at)
					c.Show(
						"the identity fixes the second coordinate",
						BySets(at, GodementLiftsDef, pairs.PairEta, fix.At(U, c.TermAs[Z]("snd(q)"))))
				})),
			Case(
				"the push-forward of a composite is the composite of the push-forwards",
				Derive(func(c *Argument) {
					f, g := c.FixAs[M]("f"), c.FixAs[M]("g")
					c.FixAs[Prod[I, Z]]("q")
					at := c.Assume()
					_, _, comp := read(c, at)
					c.Show(
						"the composition law of the indexed point holds for the second coordinate",
						BySets(at, GodementLiftsDef, pairs.Fst, pairs.Snd, comp.At(f, g, c.TermAs[Z]("snd(q)"))))
				})),
		))
	}),
})}
