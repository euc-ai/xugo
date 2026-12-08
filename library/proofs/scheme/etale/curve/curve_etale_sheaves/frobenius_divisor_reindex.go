// frobenius_divisor_reindex.go — the divisors of an object read through a
// correspondence of closed points: a divisor read through a map of pairs that
// carries the closed points of one object exactly onto those of another is a
// divisor there; and an extension of the Frobenius carries the divisor of a
// function to the divisor of its image.

package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_automorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ReadFrobeniusActs reads what an extension p of the geometric Frobenius does
// on the étale site of the geometric curve: p is an automorphism of the
// separable closure, it maps the two charts onto themselves
// (FrobeniusExtensionKeepsCharts), so the transport it induces acts on the
// site (ChartAutomorphismActs) and is an isomorphism of sites
// (ChartAutomorphismSiteIsomorphism). It returns the automorphism, the ten
// conjuncts of the action in their order, and the isomorphism of sites.
func ReadFrobeniusActs(
	a *Argument,
	x Fact,
	p *Expr[symmetric_group.Permutation[A]],
	extends Fact,
) (automorphism Fact, acts []Fact, sites Fact) {
	automorphism = a.Conjuncts(
		extends,
		"p is an automorphism of the separable closure",
		"which is the Frobenius on the geometric function field")[0]
	keeps := a.Have(
		"p maps the two charts onto themselves",
		"image(permutation_map(p), «geometricChart0») = «geometricChart0» ∧ "+
			"image(permutation_map(p), «geometricChart1») = «geometricChart1»",
		By(extends, FrobeniusExtensionKeepsCharts.Read(x).At(p)))
	sites = GroupPremises(
		automorphism, keeps, curve_etale_automorphism.ChartAutomorphismSiteIsomorphism.Read(x).At(p))
	acts = a.Conjuncts(
		GroupPremises(automorphism, keeps, curve_etale_automorphism.ChartAutomorphismActs.Read(x).At(p)),
		"the transport is a functor of the site",
		"one-to-one on objects",
		"onto the objects",
		"one-to-one on morphisms",
		"onto the morphisms",
		"carrying covering families onto covering families",
		"fixing the curve",
		"carrying function fields, closed points and orders",
		"carrying images of points",
		"and geometric points")
	return automorphism, acts, sites
}

// SiteTransportClauses gives site_transport(R, C, J, F, res, C', J', F',
// res', Θ, θ) at the given terms together with the two definitions under
// it, the isomorphism of sites and the isomorphism of categories, so that
// one By reads a transport down to, or builds it up from, the functor, its
// bijections on objects and morphisms, the covering families, the section
// isomorphisms and their naturality.
func SiteTransportClauses(R, C, J, F, res, C2, J2, F2, res2, Θ, θ TermLike) Fact {
	return GroupPremises(
		At(category.IsomorphismOfCategoriesDef, C, C2, Θ),
		At(site_isomorphism.IsomorphismOfSitesDef, C, J, C2, J2, Θ),
		At(site_isomorphism.SiteTransportDef, R, C, J, F, res, C2, J2, F2, res2, Θ, θ))
}

// DivisorReindex — a divisor of an object U read through a map ψ of pairs of
// ideals is a divisor of an object V, when ψ carries the closed points of V
// exactly onto closed points of U and has a left inverse φ: off the closed
// points of V it reads U's divisor off U's closed points, where it vanishes,
// and its support is carried by φ from the support of the divisor.
var DivisorReindex = divisorReindexThm{family.Add(registry.ProofEntry{
	Name: "DivisorReindex",
	Key:  "prop_3d94192e779c0692",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀U V:prod(set(A), prod(set(A), set(A))). " +
			"∀φ ψ:(prod(set(A), set(A)) → prod(set(A), set(A))). " +
			"∀D:(prod(set(A), set(A)) → int).",
		Hypotheses: []string{
			"∀Q:prod(set(A), set(A)). φ(ψ(Q)) = Q",
			"∀Q:prod(set(A), set(A)). Q ∈ etale_chart_points(F, V) ⇔ ψ(Q) ∈ etale_chart_points(F, U)",
			"D ∈ etale_divisors(F, U).carrier",
		},
		Conclusion: "(λQ:prod(set(A), set(A)). D(ψ(Q))) ∈ etale_divisors(F, V).carrier",
	},
		func(
			a *Argument,
			F *Expr[FieldOps[A]],
			U, V *Expr[siteObject],
			φ, ψ *Arrow[pairClassPoint, pairClassPoint],
			D *Arrow[pairClassPoint, Int],
			inverse, points, divisor Fact,
		) {
			support := a.Have(
				"a point of V where the read divisor does not vanish "+
					"is the image under φ of a point of the support of D",
				"{x:prod(set(A), set(A)) | x ∈ etale_chart_points(F, V) ∧ D(ψ(x)) ≠ 0} ⊆ "+
					"image(φ, {x:prod(set(A), set(A)) | x ∈ etale_chart_points(F, U) ∧ D(x) ≠ 0})",
				BySets(points, inverse))
			coefficients := a.Simplified(
				divisor,
				Fwd(EtaleDivisorsDef),
				Fwd(indexed_functions.IndexedFunctionsDef))
			finiteSupport := a.Have(
				"so the read divisor has finite support",
				"finite({x:prod(set(A), set(A)) | x ∈ etale_chart_points(F, V) ∧ D(ψ(x)) ≠ 0})",
				By(
					coefficients,
					support,
					finite_set.FiniteImage.At(
						φ,
						a.TermAs[Set[pairClassPoint]](
							"{x:prod(set(A), set(A)) | x ∈ etale_chart_points(F, U) ∧ D(x) ≠ 0}")),
					finite_set.FiniteSubset.At(
						a.TermAs[Set[pairClassPoint]](
							"{x:prod(set(A), set(A)) | x ∈ etale_chart_points(F, V) ∧ D(ψ(x)) ≠ 0}"),
						a.TermAs[Set[pairClassPoint]](
							"image(φ, {x:prod(set(A), set(A)) | x ∈ etale_chart_points(F, U) ∧ D(x) ≠ 0})"))))
			a.Show(
				"off the closed points of V the read divisor vanishes, and its support is finite",
				Simp(Fwd(EtaleDivisorsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
				By(finiteSupport, points, coefficients))
		}),
})}

// FrobeniusDivisorMap — the divisor of the image under an extension p of the
// geometric Frobenius of a nonzero function g on an object is the divisor of g
// carried along p, on the image of the object: the closed points of the image
// are the images of the closed points (ChartAutomorphismActs), and p keeps the
// order of g at each of them.
var FrobeniusDivisorMap = frobeniusDivisorMapThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusDivisorMap",
	Key:  "prop_c5c53bec445cdddf",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀p:permutation(A). " +
			"∀W:prod(set(A), prod(set(A), set(A))). " +
			"∀g:A.",
		Hypotheses: []string{
			"«frobeniusExtends»(p)",
			"W ∈ «etaleSite».objects",
			"g ∈ etale_rational_units(«separableField», W).carrier",
		},
		Conclusion: "(λQ:prod(set(A), set(A)). " +
			"    etale_divisor_map(«separableField», " +
			"        W, " +
			"        g, " +
			"        lattice_pair_image(permutation_map(permutation_inverse(p)), Q))) = " +
			"etale_divisor_map(«separableField», " +
			"    curve_etale_automorphism(«separableField», p).obj(W), " +
			"    permutation_map(p, g))",
	}, func(
		a *Argument,
		x Fact,
		p *Expr[symmetric_group.Permutation[A]],
		extends Fact,
		W *Expr[siteObject],
		object Fact,
		g *Expr[A],
		function Fact,
	) {
		_, acts, _ := ReadFrobeniusActs(a, x, p, extends)
		nonzero := a.Have(
			"g is a nonzero function on W",
			"g ∈ etale_chart_field(«separableField», W) ∧ g ≠ X.ambient.zero",
			BySets(
				function,
				EtaleRationalUnitsDef,
				tate_module.GroupIntegerModuleDef,
				group.RestrictGroupDef,
				field.RestrictFieldDef))
		a.Do(Simp(Fwd(EtaleDivisorMapDef)), Funext())
		Q := a.FixAs[pairClassPoint]("Q")
		a.Show(
			"Q is a closed point of the image of W exactly when "+
				"its preimage is one of W, where p keeps the order of g",
			By(
				object,
				nonzero,
				acts[7].At(W),
				invertible_lattice_pair.LatticePairImageMember.At(
					p, a.TermAs[Set[pairClassPoint]]("etale_chart_points(«separableField», W)"), Q),
				invertible_lattice_pair.LatticePairImageInverse.At(p, Q),
				At(curve_etale_automorphism.TransportValues, a.TermAs[FieldOps[A]]("«separableField»"), p, W)))
	}),
})}
