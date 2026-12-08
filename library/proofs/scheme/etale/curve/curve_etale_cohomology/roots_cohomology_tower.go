package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_first_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

// RootsCohomologyTower — the cohomology
// modules in a fixed degree d of the sheaves of l^j-th roots of unity, with
// the maps the l-th power induces, form a tower of ℤ-modules: each is a module
// as the cohomology of a complex of modules, and the l-th power is a map of
// sheaves from the l^(j+1)-th to the l^j-th roots of unity, so it induces a
// cochain map of the Godement complexes and a homomorphism in degree d.
var RootsCohomologyTower = rootsCohomologyTowerThm{family.Add(registry.ProofEntry{
	Name: "RootsCohomologyTower",
	Key:  "prop_9ce97cd8fc699d99",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A). ∀l d:num.",
		Conclusion: "tower(int_ring, «godementLevel»(l, d), «godementStep»(l, d))",
		Abbrev: Abbrev{
			// The cochain maps the l-th power induces from level j + 1 to level j.
			{Name: "powerMaps", Text: "λj:num. λm:num. " +
				"    godement_complex_map(int_ring, " +
				"        «etaleSite», " +
				"        «places», " +
				"        «placeLifts», " +
				"        «liftImage», " +
				"        «roots»(l, j), " +
				"        «pullback», " +
				"        «geometricBase», " +
				"        «powerMap»(l))"},
		},
	}, func(a *Argument, x Fact, l, d *Expr[Nat]) {
		base := a.Have(
			"the étale site is a coverage with the geometric base among its objects",
			"coverage(«etaleSite», «etaleCovers») ∧ «geometricBase» ∈ «etaleSite».objects",
			By(curve_etale_site.CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
		points := site_points.ConservativePointsArePoints.Read(
			curve_etale_site.EtalePlacesConservative.Read(x)).AsFact()
		complexes := a.Have(
			"the Godement sections of every sheaf of roots of unity form a cochain complex",
			"∀n:num. "+
				"    cochain_complex(int_ring, "+
				"        «godement»(etale_roots_of_unity(«separableField», n), «geometricBase»))",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				c.Show(
					"the roots of unity form a sheaf of modules",
					By(
						base,
						points,
						curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
						site.ModuleSiteSheafDef,
						At(
							godement_complex.GodementComplexes,
							c.Term("int_ring"),
							c.Term("«etaleSite»"),
							c.Term("«etaleCovers»"),
							c.Term("«places»"),
							c.Term("«placeLifts»"),
							c.Term("«liftImage»"),
							c.Term("etale_roots_of_unity(«separableField», n)"),
							c.Term("«pullback»"),
							c.Term("«geometricBase»"))))
			}))
		levels := a.Have(
			"each level is a module",
			"∀k:num. module_on(int_ring, «cohomology»(«roots»(l, k), d))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("k")
				complex := c.Have(
					"its Godement sections form a cochain complex",
					"cochain_complex(int_ring, «godement»(«roots»(l, k), «geometricBase»))",
					By(complexes.At(c.TermAs[Nat]("l ^ k"))))
				c.Show(
					"the cohomology of a cochain complex of modules is a module",
					By(
						sheaf_cohomology.SheafCohomologyDef,
						cochain_complex.CohomologyModuleOn.Read(complex).AsFact().At(d)))
			}))
		maps := a.Have(
			"each transition is a homomorphism",
			"∀k:num. "+
				"    module_homomorphism(int_ring, "+
				"        «cohomology»(«roots»(l, k + 1), d), "+
				"        «cohomology»(«roots»(l, k), d), "+
				"        cohomology_map(«godement»(«roots»(l, k), «geometricBase»), «powerMaps»(k), d))",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				level := c.TermAs[Nat]("l ^ k")
				next := c.TermAs[Nat]("l ^ (k + 1)")
				power := c.Have(
					"the next level is l times this one",
					"l ^ (k + 1) = l * l ^ k",
					By(Normalized, At(nat_arith.NatPow, l, k), nat_arith.Add1.At(k)))
				sheafMap := c.Have(
					"the l-th power maps the l^(k+1)-th roots of unity to the l^k-th",
					"site_sheaf_map(int_ring, "+
						"    «etaleSite», "+
						"    etale_roots_of_unity(«separableField», l ^ (k + 1)), "+
						"    «pullback», "+
						"    etale_roots_of_unity(«separableField», l ^ k), "+
						"    «pullback», "+
						"    «powerMap»(l))",
					By(power, curve_etale_first_cohomology.RootsOfUnityPowerSheafMap.Read(x).At(level, l)))
				cochainMap := c.Have(
					"so it induces a cochain map of the Godement complexes",
					"cochain_map(int_ring, "+
						"    «godement»(etale_roots_of_unity(«separableField», l ^ (k + 1)), «geometricBase»), "+
						"    «godement»(etale_roots_of_unity(«separableField», l ^ k), «geometricBase»), "+
						"    «powerMaps»(k))",
					By(
						base,
						points,
						sheafMap,
						curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(next),
						curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(level),
						site.ModuleSiteSheafDef,
						At(
							godement_coefficients.GodementCoefficientMap,
							c.Term("int_ring"),
							c.Term("«etaleSite»"),
							c.Term("«etaleCovers»"),
							c.Term("«places»"),
							c.Term("«placeLifts»"),
							c.Term("«liftImage»"),
							c.Term("etale_roots_of_unity(«separableField», l ^ (k + 1))"),
							c.Term("«pullback»"),
							c.Term("etale_roots_of_unity(«separableField», l ^ k)"),
							c.Term("«pullback»"),
							c.Term("«powerMap»(l)"),
							c.Term("«geometricBase»"))))
				c.Show(
					"a cochain map induces homomorphisms on cohomology",
					By(
						complexes.At(next),
						complexes.At(level),
						cochainMap,
						At(
							cochain_complex.CohomologyMapHom,
							c.Term("int_ring"),
							c.Term("«godement»(etale_roots_of_unity(«separableField», l ^ (k + 1)), «geometricBase»)"),
							c.Term("«godement»(etale_roots_of_unity(«separableField», l ^ k), «geometricBase»)"),
							c.Term("«powerMaps»(k)"),
							d),
						sheaf_cohomology.SheafCohomologyDef,
						cochain_complex.CohomologyModuleDef))
			}))
		a.Show(
			"the levels and transitions form a tower",
			By(levels, maps, derived_limit.TowerDef))
	}),
})}
