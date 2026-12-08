// kummer_sequence.go — the Kummer sequence of the étale site of the geometric
// curve: for n prime to the characteristic, the n-th roots of unity, the units
// and the units are a short exact sequence of sheaves, the second map the n-th
// power, with the maps of sheaves it is built from.

package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_basis"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitsPowerSheafMap — for every l, the l-th power is a map of the sheaf of
// units of the étale site of the geometric curve to itself: it is
// multiplication by the integer l on a sheaf of modules over the integers, and
// an integer acts on a unit by its power.
var UnitsPowerSheafMap = unitsPowerSheafMapThm{family.Add(registry.ProofEntry{
	Name: "UnitsPowerSheafMap",
	Key:  "prop_666d1bd783f871d0",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Conclusion: "site_sheaf_map(int_ring, " +
			"    «etaleSite», " +
			"    etale_units(«separableField»), " +
			"    «pullback», " +
			"    etale_units(«separableField»), " +
			"    «pullback», " +
			"    «powerMap»(l))",
		Abbrev: Abbrev{
			// Multiplication by the integer l on the units of each object.
			{Name: "timesL", Text: "λU:prod(set(A), prod(set(A), set(A))). λs:A. " +
				"    etale_units(«separableField», U).smul(int_of_num(l), s)"},
		},
	}, func(a *Argument, x Fact, l *Expr[Nat]) {
		scaling := a.Have(
			"multiplication by the integer l is a map of the sheaf of units to itself",
			"site_sheaf_map(int_ring, "+
				"    «etaleSite», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    «timesL»)",
			By(
				UnitsSheaf.Read(x),
				site.ModuleSiteSheafDef,
				int_real_lift.IntegerRingCarrierUniversal,
				site.ScalingSheafMap))
		power := a.Have(
			"the integer l acts on a unit by its l-th power",
			"«timesL» = «powerMap»(l)",
			Funext(),
			Simp(Fwd(EtaleUnitsDef)),
			By(Normalized, int_embed.EmbedNonneg.At(l), int_embed.OfNumRetract.At(l)))
		a.Show(
			"so the l-th power is a map of the sheaf of units to itself",
			By(power, scaling))
	}),
})}

// RootsOfUnityInclusionSheafMap — the n-th roots of unity of the étale site of
// the geometric curve are a subsheaf of the units: over each object they are a
// submodule, so the inclusion is linear, and the restriction of a root of
// unity is its restriction as a unit.
var RootsOfUnityInclusionSheafMap = rootsOfUnityInclusionSheafMapThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityInclusionSheafMap",
	Key:  "prop_d0bddb39bbc30c2c",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n:num.",
		Conclusion: "site_sheaf_map(int_ring, " +
			"    «etaleSite», " +
			"    etale_roots_of_unity(«separableField», n), " +
			"    «pullback», " +
			"    etale_units(«separableField»), " +
			"    «pullback», " +
			"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u)",
	}, func(a *Argument, x Fact, n *Expr[Nat]) {
		presheaves := a.Have(
			"the units and the n-th roots of unity are presheaves of modules",
			"module_site_presheaf(int_ring, «etaleSite», etale_units(«separableField»), «pullback») ∧ "+
				"module_site_presheaf(int_ring, "+
				"    «etaleSite», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback»)",
			By(UnitsSheaf.Read(x), RootsOfUnitySheaf.Read(x).At(n), site.ModuleSiteSheafDef))
		linear := a.Have(
			"over each object the inclusion is linear",
			Statement{
				Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
				Hypotheses: []string{"U ∈ «etaleSite».objects"},
				Conclusion: "module_homomorphism(int_ring, " +
					"    etale_roots_of_unity(«separableField», n, U), " +
					"    etale_units(«separableField», U), " +
					"    λu:A. u)",
			},
			Derive(func(b *Argument) {
				b.FixAs[siteObject]("U")
				object := b.Assume()
				b.Show(
					"the roots of unity over U are a submodule of the units, with their operations",
					By(
						object,
						presheaves,
						site.ModuleSitePresheafDef,
						module_homomorphism.ModuleHomomorphismDef,
						EtaleRootsOfUnityDef,
						module_record.RestrictModuleDef))
			}))
		a.Show(
			"the inclusion commutes with restriction, so it is a map of sheaves",
			By(linear, site.SiteSheafMapDef))
	}),
})}

// UnitsInRationalUnits — the units of an object of the étale site of the
// geometric curve are nonzero functions of it: the functions regular on the
// object are a subring of its function field, whose units are a subgroup of
// the nonzero functions.
var UnitsInRationalUnits = unitsInRationalUnitsThm{family.Add(registry.ProofEntry{
	Name: "UnitsInRationalUnits",
	Key:  "prop_1347b3eadf28fe4b",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
		},
		Conclusion: "etale_units(«separableField», U).carrier ⊆ " +
			"etale_rational_units(«separableField», U).carrier",
	}, func(a *Argument, x Fact, U *Expr[siteObject], object Fact) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		ambient := a.TermAs[FieldOps[A]]("«separableField»")
		charts := a.Conjuncts(
			GroupPremises(object, curve_etale_objects.ObjectFunctionField.Read(x).At(U)),
			"the ambient field is a field",
			"a pair of charts over the base",
			"the function field is a subfield")
		a.Show(
			"the functions regular on U are a subring of its function "+
				"field, and their units a subgroup of the nonzero functions",
			By(
				charts[0],
				charts[1],
				curve_etale_objects.ChartRegularRing.At(
					ambient,
					curveX.Coordinate,
					a.TermAs[Set[A]]("«geometricChart0»"),
					a.TermAs[Set[A]]("«geometricChart1»"),
					U),
				field.SubringUnitsSubgroup.At(
					ambient,
					a.TermAs[Set[A]]("fst(U) ∩ fst(snd(U))"),
					a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")),
				group.SubgroupDef,
				EtaleUnitsDef,
				EtaleRationalUnitsDef))
	}),
})}

// KummerSequenceExact — For n prime to the characteristic, the n-th roots of
// unity, the units and the units form a short exact sequence of sheaves, the
// second map the n-th power: the n-th power is a map of sheaves whose kernel
// over each object is the n-th roots of unity by their definition, and it is
// locally onto because a unit has an n-th root in the algebraically closed
// field, and adjoining it gives an object that alone covers the one it lies
// over (KummerCoverChart).
var KummerSequenceExact = kummerSequenceExactThm{family.Add(registry.ProofEntry{
	Name: "KummerSequenceExact",
	Key:  "prop_3a2f895677895a54",
	Reading: "n prime to the characteristic is what makes the object with the root adjoined étale " +
		"over U; for n divisible by the characteristic the n-th power is not locally onto on this " +
		"site. It excludes n = 0. At n = 1 the first sheaf is trivial and the second map the identity.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n:num.",
		Hypotheses: []string{
			"«primeToCharacteristic»(n)",
		},
		Conclusion: "site_short_exact(int_ring, " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_roots_of_unity(«separableField», n), " +
			"    «pullback», " +
			"    etale_units(«separableField»), " +
			"    «pullback», " +
			"    etale_units(«separableField»), " +
			"    «pullback», " +
			"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u, " +
			"    «powerMap»(n))",
	}, func(a *Argument, x Fact, n *Expr[Nat], prime Fact) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		kernel := a.Have(
			"over every object the n-th power has kernel the n-th roots of unity",
			"∀U:prod(set(A), prod(set(A), set(A))). "+
				"    exact_at(etale_units(«separableField», U).zero, "+
				"        etale_roots_of_unity(«separableField», n, U).carrier, "+
				"        etale_units(«separableField», U).carrier, "+
				"        λu:A. u, "+
				"        «powerMap»(n, U))",
			Derive(func(b *Argument) {
				b.FixAs[siteObject]("U")
				b.Show(
					"the roots of unity are the units whose n-th power is one, the zero of the units",
					Simp(
						Fwd(module_homomorphism.ExactAtDef),
						Fwd(group_homomorphism.GroupKernelDef),
						Fwd(EtaleRootsOfUnityDef),
						Fwd(module_record.RestrictModuleDef)),
					BySets())
			}))
		onto := a.Have(
			"every unit is locally an n-th power",
			Statement{
				Binders: "∀U:prod(set(A), prod(set(A), set(A))). ∀s:A.",
				Hypotheses: []string{
					"U ∈ «etaleSite».objects",
					"s ∈ etale_units(«separableField», U).carrier",
				},
				Conclusion: "∃S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
					"    S ∈ «etaleCovers»(U) ∧ " +
					"    (∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"        f ∈ S ⇒ " +
					"        (∃u:A. " +
					"            u ∈ etale_units(«separableField», «etaleSite».source(f)).carrier ∧ " +
					"            «powerMap»(n, «etaleSite».source(f), u) = f.map(s)))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				s := b.FixAs[A]("s")
				given := b.Conjuncts(
					b.Assume(),
					"U is an object",
					"s is a unit of U")
				object, unit := given[0], given[1]
				nonzero := b.Have(
					"so s is a nonzero function of U, and a nonzero member of the ambient field",
					"s ∈ etale_chart_field(«separableField», U) ∧ s ∈ X.ambient.carrier ∧ s ≠ X.ambient.zero",
					BySets(
						unit,
						object,
						UnitsInRationalUnits.Read(x).At(U),
						curve_etale_objects.ObjectFunctionField.Read(x).At(U),
						curve_etale_objects.SeparableFieldOn.Read(x),
						field.SubfieldSubset,
						EtaleRationalUnitsDef,
						field.RestrictFieldDef))
				positive := b.Have(
					"n is positive, its multiple of one being nonzero",
					"0 < n",
					By(prime, comm_monoid.MonoidPowDef, nat_order.PosIffNonzero))
				θ, root := b.ObtainAs[A](
					"the ambient field is algebraically closed, so s has an n-th root θ there",
					"∃θ:A. θ ∈ X.ambient.carrier ∧ monoid_pow(X.ambient.mul, X.ambient.one, θ, n) = s",
					By(
						positive,
						nonzero,
						curveX.Closed,
						algebraic_closure.NthRootInClosedField.Read(curveX.Ambient).AsFact().At(s, n)))
				_, chart := b.ObtainAs[siteObject](
					"adjoining θ to U gives an object V that alone covers U and on which θ is a unit",
					"∃V:prod(set(A), prod(set(A), set(A))). "+
						"    V ∈ «etaleSite».objects ∧ "+
						"    {«inclusion»(V, U)} ∈ «etaleCovers»(U) ∧ "+
						"    ring_unit(restrict_ring(field_ring(«separableField»), fst(V) ∩ fst(snd(V))), θ)",
					By(
						prime,
						unit,
						EtaleUnitsDef,
						object,
						root,
						curve_etale_basis.KummerCoverChart.Read(x).At(U, s, θ, n)))
				inclusion := b.Have(
					"the inclusion of V has source V and fixes the functions of U",
					"«etaleSite».source(«inclusion»(V, U)) = V ∧ «inclusion»(V, U).map(s) = s",
					By(
						nonzero,
						curve_etale_objects.EtaleCategoryOperations,
						category.TripleSourceDef,
						category.TripleMapDef,
						functions.NormalizeOnIn))
				b.Show(
					"the inclusion of V alone covers U, and over V the unit s is the n-th power of θ",
					Witness(b.Term("{«inclusion»(V, U)}")),
					SplitConj(
						Case(
							"the inclusion of V alone covers U",
							By(chart)),
						Case(
							"its one member carries s to the n-th power of the unit θ of V",
							Derive(func(c *Argument) {
								c.FixAs[siteArrow]("f")
								member := c.Assume()
								same := c.Have(
									"the member is the inclusion of V",
									"f = «inclusion»(V, U)",
									BySets(member))
								c.Show(
									"θ is a unit of V whose n-th power is s",
									same.Rw(),
									Witness(θ),
									By(inclusion, root, chart, EtaleUnitsDef))
							}))))
			}))
		a.Show(
			"the roots of unity, the inclusion and the n-th power form a short exact sequence of sheaves",
			By(
				onto,
				kernel,
				UnitsSheaf.Read(x),
				RootsOfUnitySheaf.Read(x).At(n),
				At(Read(RootsOfUnityInclusionSheafMap, x), n),
				UnitsPowerSheafMap.Read(x).At(n),
				functions.InjectiveOnDef,
				site.SiteShortExactDef))
	}),
})}
