// The common refinements of a finite family of the étale site of the
// geometric curve have a finite decomposition in every degree: the generated
// tuples meet the three conditions of cech_complex's criterion, which picks one
// of them from each class, and they are finitely many.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// etaleOverlapDecomposition — The common refinements of each degree of a finite family of morphisms of the étale site of the geometric curve have a finite decomposition.
var etaleOverlapDecomposition = etaleOverlapDecompositionThm{family.Add(registry.ProofEntry{
	Name: "etaleOverlapDecomposition",
	Key:  "prop_de59d97b1578330b",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num.",
		Hypotheses: []string{
			"finite(S)",
		},
		Conclusion: "∃N:set(prod(num, " +
			"            num → " +
			"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)))). " +
			"    finite(N) ∧ overlap_decomposition(«etaleSite», S, p, N)",
		Abbrev: Abbrev{
			// The tuples of a set that the choice of cech_complex's criterion keeps: one from each class.
			{Name: "picked", Text: "λR:set(prod(num, " +
				"            num → " +
				"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
				"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)))). " +
				"    {c:prod(num, " +
				"            num → " +
				"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
				"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) | " +
				"        c ∈ R ∧ " +
				"        (εe:prod(num, " +
				"                num → " +
				"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
				"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
				"            e ∈ " +
				"            {u:prod(num, " +
				"                    num → " +
				"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
				"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) | " +
				"                u ∈ R ∧ " +
				"                (∃h:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
				"                    «factor»(c, u, h))}) = " +
				"        c}"},
		},
	}, func(
		a *Argument,
		x Fact,
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		finite Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		ambient := curveX.Ambient
		C := a.TermAs[category.CategoryOps[etaleChart, etaleArrow]]("«etaleSite»")
		R, generatedTuples := a.LetAs[Set[etaleOverlap]](
			"R",
			"{c:prod(num, "+
				"        num → "+
				"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
				"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) | "+
				"    c ∈ overlap_tuples(«etaleSite», S, p) ∧ «W»(c) = «core»(c, p)}")
		inTuples := a.Have(
			"the generated tuples are tuples",
			"R ⊆ overlap_tuples(«etaleSite», S, p)",
			BySets(generatedTuples))
		reached := a.Have(
			"every tuple factors into a generated tuple, its core",
			Statement{
				Binders: "∀c:prod(num, " +
					"        num → " +
					"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))).",
				Hypotheses: []string{"c ∈ overlap_tuples(«etaleSite», S, p)"},
				Conclusion: "∃d:prod(num, " +
					"        num → " +
					"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
					"∃h:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"    d ∈ R ∧ «factor»(c, d, h)",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[etaleOverlap]("c")
				tuple := b.Assume()
				d, h, core := b.Obtain2As[etaleOverlap, etaleArrow](
					"take the generated core of c",
					"∃d:prod(num, "+
						"        num → "+
						"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
						"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). "+
						"∃h:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
						"    d ∈ overlap_tuples(«etaleSite», S, p) ∧ «W»(d) = «core»(d, p) ∧ «factor»(c, d, h)",
					By(ambient, tuple, etaleOverlapCore.Read(x).At(S, p, c)))
				b.Take(d)
				b.Take(h)
				b.Show(
					"the core is a generated tuple that c factors into",
					BySets(generatedTuples, core))
			}))
		unique := a.Have(
			"a factor into a generated tuple is unique",
			Statement{
				Binders: "∀c d:prod(num, " +
					"        num → " +
					"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
					"∀h l:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
				Hypotheses: []string{
					"c ∈ overlap_tuples(«etaleSite», S, p)",
					"d ∈ R",
					"«factor»(c, d, h)",
					"«factor»(c, d, l)",
				},
				Conclusion: "h = l",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[etaleOverlap]("c")
				d := b.FixAs[etaleOverlap]("d")
				h := b.FixAs[etaleArrow]("h")
				l := b.FixAs[etaleArrow]("l")
				given := b.Assume()
				generated := b.Have(
					"d is a generated tuple",
					"d ∈ overlap_tuples(«etaleSite», S, p) ∧ «W»(d) = «core»(d, p)",
					BySets(generatedTuples, given))
				b.Show(
					"the two factors agree on the generators",
					By(ambient, given, generated, etaleOverlapFactorUnique.Read(x).At(S, p, c, d, h, l)))
			}))
		linked := a.Have(
			"two generated tuples one tuple factors into are linked by a factor",
			Statement{
				Binders: "∀c d e:prod(num, " +
					"        num → " +
					"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
					"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
					"∀h l:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
				Hypotheses: []string{
					"c ∈ overlap_tuples(«etaleSite», S, p)",
					"d ∈ R",
					"e ∈ R",
					"«factor»(c, d, h)",
					"«factor»(c, e, l)",
				},
				Conclusion: "∃n:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). «factor»(d, e, n)",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[etaleOverlap]("c")
				d := b.FixAs[etaleOverlap]("d")
				e := b.FixAs[etaleOverlap]("e")
				h := b.FixAs[etaleArrow]("h")
				l := b.FixAs[etaleArrow]("l")
				given := b.Assume()
				generated := b.Have(
					"d and e are generated tuples",
					"d ∈ overlap_tuples(«etaleSite», S, p) ∧ "+
						"«W»(d) = «core»(d, p) ∧ "+
						"e ∈ overlap_tuples(«etaleSite», S, p) ∧ "+
						"«W»(e) = «core»(e, p)",
					BySets(generatedTuples, given))
				b.Show(
					"the inverse of the first factor after the second links them",
					By(ambient, given, generated, etaleOverlapFactorsLinked.Read(x).At(S, p, c, d, e, h, l)))
			}))
		cat := a.Have(
			"the site is a category",
			"category(«etaleSite»)",
			By(ambient, curve_etale_objects.EtaleSiteCategory.Read(x)))
		decomposition := a.Have(
			"cech_complex's criterion picks one generated tuple from each class",
			"overlap_decomposition(«etaleSite», S, p, «picked»(R))",
			By(
				cat,
				inTuples,
				reached,
				unique,
				linked,
				cech_complex.OverlapDecompositionCriterion.At(C, S, p, R)))
		small := a.Have(
			"the generated tuples are finitely many",
			"finite(R)",
			By(ambient, finite, generatedTuples, etaleOverlapGeneratedFinite.Read(x).At(S, p)))
		inside := a.Have(
			"the picked tuples are generated tuples",
			"«picked»(R) ⊆ R",
			BySets())
		picked := a.TermAs[Set[etaleOverlap]]("«picked»(R)")
		a.Take(picked)
		a.Show(
			"a set of generated tuples is finite, and the picked ones are a decomposition",
			By(small, inside, decomposition, finite_set.FiniteSubset.At(picked, R)))
	}),
})}
