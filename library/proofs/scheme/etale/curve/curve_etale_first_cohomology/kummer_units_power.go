// kummer_units_power.go — the n-th power of the units acts on their first
// cohomology at the geometric curve as multiplication by n.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitsFirstPower — the map the n-th power of the units induces on their
// first cohomology at the geometric curve is multiplication by n: a class is the class of a cocycle on a covering
// family, the map sends it to the class of the cocycle's n-th power
// (FirstCohomologyMapClass), which coordinate by coordinate is n times the
// cocycle, the integers acting on a unit by its power, and the class of n
// times a cocycle is n times its class (FirstCechUnaryOperations).
var UnitsFirstPower = unitsFirstPowerThm{family.Add(registry.ProofEntry{
	Name: "UnitsFirstPower",
	Key:  "prop_1f1195626d6158c6",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀n:num. " +
			"∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"            prod(num, " +
			"                num → " +
			"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"            A)).",
		Hypotheses: []string{
			"γ ∈ «unitsFirst».carrier",
		},
		Conclusion: "«powerOnFirst»(n, γ) = «unitsFirst».smul(int_of_num(n), γ)",
	}, func(
		a *Argument,
		x Fact,
		n *Expr[Nat],
		γ *Expr[firstClass],
		class Fact,
	) {
		site := a.Have(
			"the site is a coverage with the curve among its objects, and "+
				"the n-th power is a map of the presheaf of units to itself",
			"coverage(«etaleSite», «etaleCovers») ∧ "+
				"«geometricBase» ∈ «etaleSite».objects ∧ "+
				"module_site_presheaf(int_ring, «etaleSite», etale_units(«separableField»), «pullback») ∧ "+
				"site_sheaf_map(int_ring, "+
				"    «etaleSite», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    «powerMap»(n))",
			By(
				curve_etale_site.CurveEtaleSite.Read(x),
				cech_complex.DecomposableCoverageDef,
				curve_etale_sheaves.UnitsSheaf.Read(x),
				curve_etale_sheaves.UnitsPowerSheafMap.Read(x).At(n),
				site.ModuleSiteSheafDef))
		S, c, represented := a.Obtain2As[Set[siteArrow], Fun[firstTuple, A]](
			"γ is the class of a cocycle c on a covering family S of the curve",
			"∃S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). "+
				"∃c:(prod(num, "+
				"            num → "+
				"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
				"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
				"        A). "+
				"    S ∈ «etaleCovers»(«geometricBase») ∧ "+
				"    c ∈ "+
				"    cocycles( "+
				"        site_cech_complex(int_ring, «etaleSite», etale_units(«separableField»), «pullback», S), "+
				"        1) ∧ "+
				"    γ = "+
				"    site_cech_class(int_ring, "+
				"        «etaleSite», "+
				"        «etaleCovers», "+
				"        etale_units(«separableField»), "+
				"        «pullback», "+
				"        «geometricBase», "+
				"        S, "+
				"        c)",
			BySets(class))
		cochains := a.Have(
			"coordinate by coordinate the n-th power of c is n "+
				"times c, an integer acting on a unit by its power",
			"site_cech_map(«etaleSite», etale_units(«separableField»), S, «powerMap»(n), c) = "+
				"site_cech_complex(int_ring, «etaleSite», etale_units(«separableField»), «pullback», S).smul( "+
				"    int_of_num(n), c)",
			Funext(),
			StripQuant(),
			Simp(
				Fwd(cech_complex.SiteCechMapDef),
				Fwd(cech_complex.SiteCechComplexDef),
				Fwd(function_module.IndexedProductModuleDef),
				Fwd(curve_etale_sheaves.EtaleUnitsDef),
				Fwd(tate_module.GroupIntegerModuleDef),
				Fwd(group.RestrictGroupDef),
				Fwd(field.FieldUnitsDef),
				Fwd(field.RestrictFieldDef)),
			By(int_embed.EmbedNonneg.At(n), int_embed.OfNumRetract.At(n)))
		a.Show(
			"so the image of the class of c is the class of n times c, which is n times the class of c",
			By(
				cochains,
				represented,
				site,
				int_real_lift.IntegerRingCarrierUniversal,
				At(
					first_cech.FirstCohomologyMapClass,
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("«geometricBase»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("«powerMap»(n)"),
					S,
					c),
				At(
					first_cech.FirstCechUnaryOperations,
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("«geometricBase»"),
					S,
					a.Term("int_of_num(n)"),
					c)))
	}),
})}
