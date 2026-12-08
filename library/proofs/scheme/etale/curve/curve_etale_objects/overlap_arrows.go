// The arrows of the étale site over a base, read off the hom data the
// category is built from.

package curve_etale_objects

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/registry"
)

type etaleChart = Prod[Set[A], Prod[Set[A], Set[A]]]
type etaleArrow = MorphismTriple[etaleChart, Fun[A, A]]

// EtaleSiteArrowIff — an arrow of the site is a triple whose ends are chart
// pairs and whose map is an embedding of the function field of its target
// in that of its source.
var EtaleSiteArrowIff = etaleSiteArrowIffThm{family.Add(registry.ProofEntry{
	Name: "EtaleSiteArrowIff",
	Key:  "prop_d4f8de7e2212de4f",
	Build: family.Theorem(
		"∀F:field_ops(A). "+
			"∀t:A. "+
			"∀X Y:set(A). "+
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
			"    f ∈ curve_etale_category(F, t, X, Y).morphisms ⇔ "+
			"    etale_chart_pair(F, t, X, Y, f.source) ∧ "+
			"    etale_chart_pair(F, t, X, Y, f.target) ∧ "+
			"    etale_chart_embedding(F, X, Y, f.source, f.target, f.map)",
		func(a *Argument, F *Expr[FieldOps[A]], t *Expr[A], X, Y *Expr[Set[A]], f *Expr[etaleArrow]) {
			a.Show(
				"unpack the object set and the hom set of the category built from hom data",
				Simp(Fwd(CurveEtaleCategoryDef), Fwd(category.CategoryFromHomDef)),
				BySets())
		}),
})}

// EtaleSiteCategory — The étale site of the geometric curve is a category.
var EtaleSiteCategory = etaleSiteCategoryThm{family.Add(registry.ProofEntry{
	Name: "EtaleSiteCategory",
	Key:  "prop_77970c1a9aa3e433",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). category(«etaleSite»)",
		func(a *Argument, curveFact Fact) {
			a.Show(
				"the site over any field and base is a category, and the separable field is a field",
				By(SeparableFieldOn.Read(curveFact), CurveEtaleCategory))
		}),
	Reading: "The category laws hold for every field and every base (CurveEtaleCategory); " +
		"the statement reads them at the separable field of the geometric curve.",
})}
