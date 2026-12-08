// kummer_connecting_frobenius.go — an extension of the Frobenius acts on the
// Kummer sequence at the geometric curve: its transport keeps the first
// cohomology of the units and commutes with the connecting map into the
// second cohomology of the roots of unity.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

// godementCochain is a cochain of the Godement complex of a sheaf of the étale
// site of the curve: in each degree a set of trees.
type godementCochain = Fun[Nat, Set[godementTree]]

// KummerConnectingFrobenius — for n prime to the characteristic and an
// extension p of the Frobenius, the transport along p keeps the first
// cohomology of the units at the curve and commutes with the connecting map of
// the Kummer sequence into the second cohomology of the n-th roots of unity.
// The extension transports the units and the roots of unity
// (FrobeniusUnitsTransport, FrobeniusRootsOfUnityTransport), so it acts on
// their Godement complexes at the curve by cochain maps commuting with maps of
// sheaves (FrobeniusGodementTransport), here the inclusion and the n-th
// power, which p, linear on the units,
// carries to itself; and connecting maps commute with cochain maps of short
// exact sequences (CoconnectingNaturality).
var KummerConnectingFrobenius = kummerConnectingFrobeniusThm{family.Add(registry.ProofEntry{
	Name: "KummerConnectingFrobenius",
	Key:  "prop_b9fd18283e0f2767",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀n:num. " +
			"∀p:permutation(A). " +
			"∀κ:set(num → " +
			"        set(prod(num, num → prod(set(A), A → A)) → " +
			"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
		Hypotheses: []string{
			"«primeToCharacteristic»(n)",
			"«frobeniusExtends»(p)",
			"κ ∈ «unitsCohomology»(1).carrier",
		},
		Conclusion: "«transportOnCohomology»(p, etale_units(«separableField»), 1, κ) ∈ " +
			"«unitsCohomology»(1).carrier ∧ " +
			"«transportOnCohomology»(p, etale_roots_of_unity(«separableField», n), 2, «connecting»(n, κ)) = " +
			"«connecting»(n, «transportOnCohomology»(p, etale_units(«separableField»), 1, κ))",
	}, func(
		a *Argument,
		x Fact,
		n *Expr[Nat],
		prime Fact,
		p *Expr[symmetric_group.Permutation[A]],
		extends Fact,
		κ *Expr[godementClass],
		class Fact,
	) {
		curveSite := a.Conjuncts(
			curve_etale_site.CurveEtaleSite.Read(x),
			"the coverage of the site is decomposable",
			"the geometric base is an object",
			"every object maps to the base by its inclusion alone",
			"the function field of the base is the geometric field",
			"the points of the base are the geometric closed points")
		conservative := curve_etale_site.EtalePlacesConservative.Read(x)
		unitsTransport := a.Have(
			"p transports the units",
			"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    «transport»(p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
			By(extends, curve_etale_sheaves.FrobeniusUnitsTransport.Read(x).At(p)))
		rootsTransport := a.Have(
			"and the n-th roots of unity",
			"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    «transport»(p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
			By(extends, curve_etale_sheaves.FrobeniusRootsOfUnityTransport.Read(x).At(p, n)))
		units := a.TermAs[Fun[siteObject, ModuleOps[Int, A]]]("etale_units(«separableField»)")
		roots := a.TermAs[Fun[siteObject, ModuleOps[Int, A]]](
			"etale_roots_of_unity(«separableField», n)")
		unitsSide := a.Conjuncts(
			GroupPremises(
				curve_etale_sheaves.UnitsSheaf.Read(x),
				extends,
				unitsTransport,
				FrobeniusGodementTransport.Read(x).At(units, p)),
			"the transport of the units is a cochain map of their complex at the curve",
			"an automorphism of their cohomology in every degree",
			"sending the class of a section to the class of its image",
			"commuting with the comparison",
			"and with the maps of sheaves p respects")
		rootsSide := a.Conjuncts(
			GroupPremises(
				curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
				extends,
				rootsTransport,
				FrobeniusGodementTransport.Read(x).At(roots, p)),
			"the transport of the roots of unity is a cochain map of their complex at the curve",
			"an automorphism of their cohomology in every degree",
			"sending the class of a section to the class of its image",
			"commuting with the comparison",
			"and with the maps of sheaves p respects")
		kummer := a.Have(
			"the Kummer sequence gives a short exact sequence of the Godement complexes at the curve",
			"short_exact_cochain_complexes(int_ring, "+
				"    «godement»(etale_roots_of_unity(«separableField», n), «geometricBase»), "+
				"    «godement»(etale_units(«separableField»), «geometricBase»), "+
				"    «godement»(etale_units(«separableField»), «geometricBase»), "+
				"    «kummerInclusion», "+
				"    «kummerPower»(n))",
			By(
				prime,
				curveSite[0],
				curveSite[1],
				cech_complex.DecomposableCoverageDef,
				curve_etale_sheaves.KummerSequenceExact.Read(x).At(n),
				site_points.ConservativePointsArePoints.Read(conservative),
				sheaf_cohomology.SheafCohomologyLongExact))
		presheaf := a.Have(
			"the units are a presheaf of modules",
			"module_site_presheaf(int_ring, «etaleSite», etale_units(«separableField»), «pullback»)",
			By(curve_etale_sheaves.UnitsSheaf.Read(x), site.ModuleSiteSheafDef))
		inclusionSquare := a.Have(
			"the transports commute with the inclusion of the roots of unity into the units",
			Statement{
				Binders: "∀m:num. " +
					"∀γ:(num → " +
					"        set(prod(num, num → prod(set(A), A → A)) → " +
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
				Hypotheses: []string{
					"γ ∈ «godement»(etale_roots_of_unity(«separableField», n), «geometricBase»).terms(m)",
				},
				Conclusion: "«cochainTransport»(p, etale_units(«separableField»), m, «kummerInclusion»(m, γ)) = " +
					"«kummerInclusion»(m, «cochainTransport»(p, etale_roots_of_unity(«separableField», n), m, γ))",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				γ := b.FixAs[godementCochain]("γ")
				cochain := b.Assume()
				b.Show(
					"the inclusion is a map of sheaves, which the transport of sheaves along p respects",
					By(
						cochain,
						presheaf,
						unitsTransport,
						curve_etale_sheaves.RootsOfUnityInclusionSheafMap.Read(x).At(n),
						rootsSide[4].At(units, b.Term("λU:prod(set(A), prod(set(A), set(A))). λu:A. u"), m, γ)))
			}))
		separable := a.TermAs[FieldOps[A]]("«separableField»")
		powerCommutes := a.Have(
			"p commutes with the n-th power of units, being linear on them",
			Statement{
				Binders: "∀W:prod(set(A), prod(set(A), set(A))). ∀s:A.",
				Hypotheses: []string{
					"W ∈ «etaleSite».objects",
					"s ∈ etale_units(«separableField», W).carrier",
				},
				Conclusion: "permutation_map(p, monoid_pow(X.ambient.mul, X.ambient.one, s, n)) = " +
					"monoid_pow(X.ambient.mul, X.ambient.one, permutation_map(p, s), n)",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[siteObject]("W")
				s := b.FixAs[A]("s")
				given := b.Conjuncts(
					b.Assume(),
					"W is an object",
					"s is a unit over W")
				linear := b.Have(
					"p is an isomorphism of the units over W onto the units over its image",
					"module_isomorphism(int_ring, "+
						"    etale_units(«separableField», W), "+
						"    etale_units(«separableField», curve_etale_automorphism(«separableField», p).obj(W)), "+
						"    permutation_map(p))",
					By(given[0], unitsTransport, site_isomorphism.SiteTransportDef))
				linearParts := b.Conjuncts(
					b.Unfolded(linear, module_homomorphism.ModuleIsomorphismDef),
					"p is linear on the units over W",
					"p is one-to-one on them",
					"p maps them onto the units over the image")
				integer := b.TermAs[Int]("int_of_num(n)")
				b.Show(
					"so it carries n times s, its n-th power, to n times its image",
					By(
						given[1],
						int_real_lift.IntegerRingCarrierUniversal,
						module_homomorphism.HomSmul.Read(linearParts[0]).AsFact().At(integer, s),
						UnitsScalarPower.At(separable, W, n, s),
						At(
							UnitsScalarPower,
							separable,
							b.TermAs[siteObject]("curve_etale_automorphism(«separableField», p).obj(W)"),
							n,
							b.TermAs[A]("permutation_map(p, s)"))))
			}))
		powerSquare := a.Have(
			"the transport of the units commutes with their n-th power",
			Statement{
				Binders: "∀m:num. " +
					"∀γ:(num → " +
					"        set(prod(num, num → prod(set(A), A → A)) → " +
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
				Hypotheses: []string{
					"γ ∈ «godement»(etale_units(«separableField»), «geometricBase»).terms(m)",
				},
				Conclusion: "«cochainTransport»(p, etale_units(«separableField»), m, «kummerPower»(n, m, γ)) = " +
					"«kummerPower»(n, m, «cochainTransport»(p, etale_units(«separableField»), m, γ))",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				γ := b.FixAs[godementCochain]("γ")
				cochain := b.Assume()
				b.Show(
					"the n-th power is a map of sheaves that p respects",
					By(
						cochain,
						presheaf,
						unitsTransport,
						curve_etale_sheaves.UnitsPowerSheafMap.Read(x).At(n),
						powerCommutes,
						unitsSide[4].At(units, b.Term("«powerMap»(n)"), m, γ)))
			}))
		kept := a.Have(
			"the transport keeps the first cohomology of the units",
			"«transportOnCohomology»(p, etale_units(«separableField»), 1, κ) ∈ «unitsCohomology»(1).carrier",
			By(
				class,
				unitsSide[1].At(a.TermAs[Nat]("1")),
				module_homomorphism.ModuleIsomorphismDef,
				module_homomorphism.HomIn))
		// κ read as a class of the Godement complex of the units at the curve.
		cocycleClass := a.Simplified(
			class,
			Fwd(sheaf_cohomology.SheafCohomologyDef),
			Fwd(cochain_complex.CohomologyClassCarrier))
		complexes := []TermLike{
			a.Term("int_ring"),
			a.Term("«godement»(etale_roots_of_unity(«separableField», n), «geometricBase»)"),
			a.Term("«godement»(etale_units(«separableField»), «geometricBase»)"),
			a.Term("«godement»(etale_units(«separableField»), «geometricBase»)"),
			a.Term("«kummerInclusion»"),
			a.Term("«kummerPower»(n)"),
		}
		a.Show(
			"the connecting maps of the Kummer sequence commute with the transports",
			By(
				kept,
				kummer,
				rootsSide[0],
				unitsSide[0],
				inclusionSquare,
				powerSquare,
				cocycleClass,
				At(cohomology_long_exact.CoconnectingNaturality, append(append(complexes, complexes[1:]...),
					a.Term("«cochainTransport»(p, etale_roots_of_unity(«separableField», n))"),
					a.Term("«cochainTransport»(p, etale_units(«separableField»))"),
					a.Term("«cochainTransport»(p, etale_units(«separableField»))"),
					a.TermAs[Nat]("1"),
					κ)...)))
	}),
})}
