// divisor_sequence.go — the divisor sequence of the étale site of the
// geometric curve: the units, the nonzero functions and the divisors are a
// short exact sequence of sheaves, the second map sending a function to its
// divisor, with the maps of sheaves it is built from and the local
// principality of divisors that makes it exact on the right.

package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/signed_power"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_basis"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// DivisorsCarrier — a divisor of an object is an integer function on closed
// points that is zero off the closed points of the object and nonzero at only
// finitely many of them: the carrier of the finitely supported product, read
// pointwise.
var DivisorsCarrier = divisorsCarrierThm{family.Add(registry.ProofEntry{
	Name: "DivisorsCarrier",
	Key:  "prop_efbfb79ccce59f9f",
	Build: family.Theorem(
		"∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀s:(prod(set(A), set(A)) → int). "+
			"    s ∈ etale_divisors(F, U).carrier ⇔ "+
			"    (∀P:prod(set(A), set(A)). P ∉ etale_chart_points(F, U) ⇒ s(P) = &0) ∧ "+
			"    finite({P:prod(set(A), set(A)) | P ∈ etale_chart_points(F, U) ∧ s(P) ≠ &0})",
		func(a *Argument) {
			a.Show(
				"the finitely supported functions of the product, read at each closed point",
				Simp(
					Fwd(EtaleDivisorsDef),
					Fwd(module_record.RestrictModuleDef),
					Fwd(module_record.ModCarrierDef),
					Fwd(function_module.IndexedProductModuleDef),
					Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets())
		}),
})}

// UnitsInclusionSheafMap — the units of the étale site of the geometric curve
// are a subsheaf of its nonzero functions: over each object a unit is a
// nonzero function (UnitsInRationalUnits) and the two modules share the
// product and the powers, so the inclusion is linear and commutes with
// restriction.
var UnitsInclusionSheafMap = unitsInclusionSheafMapThm{family.Add(registry.ProofEntry{
	Name: "UnitsInclusionSheafMap",
	Key:  "prop_1e8df66e7b55a9cf",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "site_sheaf_map(int_ring, " +
			"    «etaleSite», " +
			"    etale_units(«separableField»), " +
			"    «pullback», " +
			"    etale_rational_units(«separableField»), " +
			"    «pullback», " +
			"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u)",
	}, func(a *Argument, x Fact) {
		units := a.Conjuncts(
			a.Unfolded(UnitsSheaf.Read(x), site.ModuleSiteSheafDef),
			"the units are a presheaf of modules",
			"whose carriers are a sheaf of sets")[0]
		modules := site.ModulePresheafModule.Read(units).AsFact()
		rational := site.ModulePresheafModule.Read(RationalUnitsPresheaf.Read(x)).AsFact()
		linear := a.Have(
			"over each object the inclusion of the units in the nonzero functions is linear",
			Statement{
				Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
				Hypotheses: []string{"U ∈ «etaleSite».objects"},
				Conclusion: "module_homomorphism(int_ring, " +
					"    etale_units(«separableField», U), " +
					"    etale_rational_units(«separableField», U), " +
					"    λu:A. u)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				object := b.Assume()
				b.Show(
					"a unit is a nonzero function, and the units take the sum and the action of the nonzero functions",
					Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
					BySets(object, modules.At(U), rational.At(U), UnitsInRationalUnits.Read(x).At(U)))
			}))
		a.Show(
			"the inclusion commutes with restriction, so it is a map of sheaves",
			By(linear, site.SiteSheafMapDef))
	}),
})}

// DivisorSheafMap — the divisor map is a map of sheaves from the nonzero
// functions to the divisors on the étale site of the geometric curve: over an
// object a nonzero function has finitely many zeros and poles, and the order
// at a closed point is a valuation, so the divisor map is additive and hence
// linear over the integers; a morphism sends closed points to closed points
// and keeps orders, so the divisor of the image of a function is the
// pullback of its divisor.
var DivisorSheafMap = divisorSheafMapThm{family.Add(registry.ProofEntry{
	Name: "DivisorSheafMap",
	Key:  "prop_ef0c8ad8d429e919",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "site_sheaf_map(int_ring, " +
			"    «etaleSite», " +
			"    etale_rational_units(«separableField»), " +
			"    «pullback», " +
			"    etale_divisors(«separableField»), " +
			"    «divisorPullback», " +
			"    etale_divisor_map(«separableField»))",
	}, func(a *Argument, x Fact) {
		rational := site.ModulePresheafModule.Read(RationalUnitsPresheaf.Read(x)).AsFact()
		divisors := site.ModulePresheafModule.Read(DivisorsPresheaf.Read(x)).AsFact()
		ambient := a.TermAs[FieldOps[A]]("«separableField»")
		linear := a.Have(
			"over each object the divisor map is linear",
			Statement{
				Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
				Hypotheses: []string{"U ∈ «etaleSite».objects"},
				Conclusion: "module_homomorphism(int_ring, " +
					"    etale_rational_units(«separableField», U), " +
					"    etale_divisors(«separableField», U), " +
					"    etale_divisor_map(«separableField», U))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				object := b.Assume()
				chart := b.Conjuncts(
					GroupPremises(object, curve_etale_objects.EtaleChartIsCurve.Read(x).At(U)),
					"the function field",
					"over the geometric function field",
					"a finite extension",
					"invertible ideals",
					"infinitely many points",
					"orders at the closed points",
					"finitely many zeros and poles")
				nonzero := b.Have(
					"a section of the nonzero functions is a nonzero function",
					Statement{
						Binders:    "∀g:A.",
						Hypotheses: []string{"g ∈ etale_rational_units(«separableField», U).carrier"},
						Conclusion: "g ∈ etale_chart_field(«separableField», U) ∧ g ≠ X.ambient.zero",
					},
					BySets(
						EtaleRationalUnitsDef,
						tate_module.GroupIntegerModuleDef,
						group.RestrictGroupDef,
						field.FieldUnitsDef,
						field.RestrictFieldDef))
				into := b.Have(
					"the divisor of a nonzero function is a divisor",
					Statement{
						Binders:    "∀g:A.",
						Hypotheses: []string{"g ∈ etale_rational_units(«separableField», U).carrier"},
						Conclusion: "etale_divisor_map(«separableField», U, g) ∈ " +
							"etale_divisors(«separableField», U).carrier",
					},
					Derive(func(c *Argument) {
						g := c.FixAs[A]("g")
						unit := c.Assume()
						zeroOff := c.Have(
							"the divisor is zero off the closed points",
							Statement{
								Binders:    "∀P:prod(set(A), set(A)).",
								Hypotheses: []string{"P ∉ etale_chart_points(«separableField», U)"},
								Conclusion: "etale_divisor_map(«separableField», U, g, P) = &0",
							},
							By(EtaleDivisorMapDef))
						support := c.Have(
							"at a closed point the divisor is the order",
							"{P:prod(set(A), set(A)) | "+
								"    P ∈ etale_chart_points(«separableField», U) ∧ "+
								"    etale_divisor_map(«separableField», U, g, P) ≠ &0} = "+
								"{P:prod(set(A), set(A)) | P ∈ etale_chart_points(«separableField», U) ∧ «orderAt»(U, P, g) ≠ &0}",
							BySets(EtaleDivisorMapDef))
						finiteSupport := c.Have(
							"g has finitely many zeros and poles",
							"finite({P:prod(set(A), set(A)) | "+
								"        P ∈ etale_chart_points(«separableField», U) ∧ "+
								"        etale_divisor_map(«separableField», U, g, P) ≠ &0})",
							By(support, unit, nonzero.At(g), chart[6].At(g)))
						c.Show(
							"so the divisor is zero off the closed points and nonzero at finitely many",
							By(
								zeroOff,
								finiteSupport,
								At(
									DivisorsCarrier,
									ambient,
									U,
									c.TermAs[Fun[Prod[Set[A], Set[A]], Int]]("etale_divisor_map(«separableField», U, g)"))))
					}))
				sum := b.Have(
					"the order of a product is the sum of the orders",
					Statement{
						Binders: "∀g h:A.",
						Hypotheses: []string{
							"g ∈ etale_rational_units(«separableField», U).carrier",
							"h ∈ etale_rational_units(«separableField», U).carrier",
						},
						Conclusion: "etale_divisor_map(«separableField», U, X.ambient.mul(g, h)) = " +
							"etale_divisors(«separableField», U).add(etale_divisor_map(«separableField», U, g), " +
							"    etale_divisor_map(«separableField», U, h))",
					},
					Derive(func(c *Argument) {
						g := c.FixAs[A]("g")
						h := c.FixAs[A]("h")
						given := c.Conjuncts(
							c.Assume(),
							"g is a nonzero function",
							"so is h")
						functions := c.Have(
							"g and h are nonzero functions",
							"g ∈ etale_chart_field(«separableField», U) ∧ "+
								"g ≠ X.ambient.zero ∧ "+
								"h ∈ etale_chart_field(«separableField», U) ∧ "+
								"h ≠ X.ambient.zero",
							By(given[0], given[1], nonzero.At(g), nonzero.At(h)))
						c.Show(
							"at each closed point the order is a valuation, and off them both sides are zero",
							Simp(
								Fwd(EtaleDivisorsDef),
								Fwd(module_record.RestrictModuleDef),
								Fwd(function_module.IndexedProductModuleDef),
								Fwd(module_record.RegularModuleDef),
								Fwd(int_real_lift.IntRingDef)),
							Funext(),
							c.ForEach(func(P *Expr[Prod[Set[A], Set[A]]]) Action {
								return By(
									functions,
									chart[5].At(P),
									EtaleDivisorMapDef,
									valuation_order.ValuationOrderDef,
									module_record.RestrictRingDef,
									field.FieldRingDef,
									field.RestrictFieldDef)
							}))
					}))
				modules := b.Conjuncts(
					b.Have(
						"the nonzero functions and the divisors of U are modules over the integers",
						"module_on(int_ring, etale_rational_units(«separableField», U)) ∧ "+
							"module_on(int_ring, etale_divisors(«separableField», U))",
						By(object, rational.At(U), divisors.At(U))),
					"the nonzero functions",
					"the divisors")
				additive := b.Have(
					"so the divisor map is a homomorphism of the additive groups",
					"group_homomorphism(module_additive_group(etale_rational_units(«separableField», U)), "+
						"    module_additive_group(etale_divisors(«separableField», U)), "+
						"    etale_divisor_map(«separableField», U))",
					By(
						into,
						sum,
						module.AddGroupOn.Read(modules[0]),
						module.AddGroupOn.Read(modules[1]),
						group_homomorphism.GroupHomomorphism,
						module_record.ModuleAdditiveGroupDef,
						EtaleRationalUnitsDef,
						tate_module.GroupIntegerModuleDef,
						group.RestrictGroupDef,
						field.FieldUnitsDef,
						field.RestrictFieldDef))
				b.Show(
					"an additive map of modules over the integers is linear",
					By(
						modules[0],
						modules[1],
						additive,
						int_lattice.IntegerLinearFromAdditive.At(
							b.TermAs[module_record.ModuleOps[Int, A]]("etale_rational_units(«separableField», U)"),
							b.TermAs[module_record.ModuleOps[Int, Fun[Prod[Set[A], Set[A]], Int]]](
								"etale_divisors(«separableField», U)"),
							b.TermAs[Fun[A, Fun[Prod[Set[A], Set[A]], Int]]]("etale_divisor_map(«separableField», U)"))))
			}))
		natural := a.Have(
			"the divisor of the image of a function along a morphism is the pullback of its divisor",
			Statement{
				Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀s:A.",
				Hypotheses: []string{
					"f ∈ «etaleSite».morphisms",
					"s ∈ etale_rational_units(«separableField», «etaleSite».target(f)).carrier",
				},
				Conclusion: "etale_divisor_map(«separableField», «etaleSite».source(f), «pullback»(f, s)) = " +
					"«divisorPullback»(f, etale_divisor_map(«separableField», «etaleSite».target(f), s))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[siteArrow]("f")
				b.FixAs[A]("s")
				given := b.Conjuncts(
					b.Assume(),
					"f is a morphism",
					"s is a nonzero function of its target")
				target := b.TermAs[siteObject]("f.target")
				frame := b.Have(
					"a morphism between two objects, read by its source and target",
					"f.source ∈ «etaleSite».objects ∧ "+
						"f.target ∈ «etaleSite».objects ∧ "+
						"«etaleSite».source(f) = f.source ∧ "+
						"«etaleSite».target(f) = f.target",
					By(
						given[0],
						curve_etale_objects.EtaleCategoryMorphismIff,
						curve_etale_objects.EtaleCategoryOperations))
				keeps := b.Conjuncts(
					GroupPremises(given[0], frame, curve_etale_objects.EtaleMorphismKeepsOrders.Read(x).At(target, f)),
					"f sends closed points to closed points and keeps the orders of nonzero functions",
					"with finite fibres",
					"missing finitely many closed points")[0]
				function := b.Have(
					"s is a nonzero function of the target",
					"s ∈ etale_chart_field(«separableField», f.target) ∧ s ≠ X.ambient.zero",
					BySets(
						given[1],
						frame,
						EtaleRationalUnitsDef,
						tate_module.GroupIntegerModuleDef,
						group.RestrictGroupDef,
						field.FieldUnitsDef,
						field.RestrictFieldDef))
				b.Show(
					"at a closed point of the source both sides are the "+
						"order of s at its image, and off them both are zero",
					Funext(),
					b.ForEach(func(Q *Expr[Prod[Set[A], Set[A]]]) Action {
						return By(
							frame,
							function,
							keeps.At(Q),
							EtaleDivisorMapDef,
							pointed_presheaf.CopresheafPullbackDef,
							module_record.RegularModuleDef,
							int_real_lift.IntRingDef)
					}))
			}))
		a.Show(
			"linear over each object and natural in morphisms, the divisor map is a map of sheaves",
			By(linear, natural, site.SiteSheafMapDef))
	}),
})}

// UnitsOrderZero — a nonzero function of an object of the étale site of the
// geometric curve is a unit of the functions regular on the object exactly
// when its order is zero at every closed point: a function is regular when it
// has no pole, a unit when it and its inverse are regular, and the order of
// the inverse is the negative of the order.
var UnitsOrderZero = unitsOrderZeroThm{family.Add(registry.ProofEntry{
	Name: "UnitsOrderZero",
	Key:  "prop_4d65e822b9f1443",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀g:A.",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"g ∈ etale_chart_field(«separableField», U)",
			"g ≠ X.ambient.zero",
		},
		Conclusion: "ring_unit(restrict_ring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))), g) ⇔ " +
			"(∀P:prod(set(A), set(A)). P ∈ etale_chart_points(«separableField», U) ⇒ «orderAt»(U, P, g) = &0)",
	}, func(a *Argument, x Fact, U *Expr[siteObject], g *Expr[A], object, function, nonzero Fact) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		ambient := a.TermAs[FieldOps[A]]("«separableField»")
		fieldU := a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
		regular := a.TermAs[Set[A]]("fst(U) ∩ fst(snd(U))")
		inverseG := a.TermAs[A]("«separableField».inv(g)")
		above := a.Conjuncts(
			GroupPremises(object, curve_etale_objects.ObjectFunctionField.Read(x).At(U)),
			"the ambient field is a field",
			"a pair of charts over the base",
			"the function field is a subfield")
		chart := a.Conjuncts(
			GroupPremises(object, curve_etale_objects.EtaleChartIsCurve.Read(x).At(U)),
			"the function field",
			"over the geometric function field",
			"a finite extension",
			"invertible ideals",
			"infinitely many points",
			"orders at the closed points",
			"finitely many zeros and poles")
		inField := a.Have(
			"the regular functions lie in the ambient field",
			"fst(U) ∩ fst(snd(U)) ⊆ «separableField».carrier",
			BySets(
				above[0],
				above[1],
				above[2],
				curve_etale_objects.ChartRegularRing.At(
					ambient,
					curveX.Coordinate,
					a.TermAs[Set[A]]("«geometricChart0»"),
					a.TermAs[Set[A]]("«geometricChart1»"),
					U),
				field.SubfieldSubset.At(ambient, fieldU)))
		inAmbient := a.Have(
			"g lies in the ambient field",
			"g ∈ «separableField».carrier",
			BySets(above[2], function, field.SubfieldSubset.At(ambient, fieldU)))
		inverse := a.Have(
			"the inverse of g is a nonzero function",
			"«separableField».inv(g) ∈ etale_chart_field(«separableField», U) ∧ "+
				"«separableField».inv(g) ≠ X.ambient.zero",
			By(
				above[0],
				above[2],
				function,
				nonzero,
				inAmbient,
				field.SubfieldInv.At(ambient, fieldU, g),
				field.InvEqZeroOn.At(ambient, g),
				field.RestrictFieldDef))
		functionField := a.Have(
			"the function field is a field",
			"field_on(restrict_field(«separableField», etale_chart_field(«separableField», U)))",
			By(above[0], above[2], field.SubfieldFieldOn.At(ambient, fieldU)))
		opposite := a.Have(
			"at every closed point the order of the inverse of g is the negative of the order of g",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"P ∈ etale_chart_points(«separableField», U)"},
				Conclusion: "«orderAt»(U, P, «separableField».inv(g)) = -«orderAt»(U, P, g)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				point := b.Assume()
				b.Show(
					"the order at P is a valuation of the function field",
					By(
						point,
						chart[5].At(P),
						functionField,
						function,
						nonzero,
						field.RestrictFieldRing.At(ambient, fieldU),
						field.RestrictFieldDef,
						valuation_order.InverseOrder.At(
							b.TermAs[FieldOps[A]]("restrict_field(«separableField», etale_chart_field(«separableField», U))"),
							b.TermAs[Fun[A, Int]]("«orderAt»(U, P)"))))
			}))
		units := a.Have(
			"g is a unit exactly when g and its inverse are regular",
			"ring_unit(restrict_ring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))), g) ⇔ "+
				"g ∈ fst(U) ∩ fst(snd(U)) ∧ «separableField».inv(g) ∈ fst(U) ∩ fst(snd(U))",
			By(
				above[0],
				inField,
				nonzero,
				field.RestrictFieldDef,
				At(field.SubringUnitIffInverse, ambient, regular, g)))
		a.Iff()
		a.Forward(
			"a unit and its inverse have no pole, so the order and its negative are at least zero",
			func(b *Argument, unit Fact) {
				noPoles := b.Have(
					"neither g nor its inverse has a pole",
					Statement{
						Binders:    "∀P:prod(set(A), set(A)).",
						Hypotheses: []string{"P ∈ etale_chart_points(«separableField», U)"},
						Conclusion: "&0 ≤ «orderAt»(U, P, g) ∧ &0 ≤ «orderAt»(U, P, «separableField».inv(g))",
					},
					By(unit, units, function, nonzero, inverse, chart[6].At(g), chart[6].At(inverseG)))
				b.Show(
					"so the order is zero",
					b.ForEach(func(P *Expr[Prod[Set[A], Set[A]]]) Action {
						return ByArith(noPoles.At(P), opposite.At(P))
					}))
			})
		a.Backward(
			"order zero everywhere leaves neither g nor its inverse a pole",
			func(b *Argument, zero Fact) {
				noPoles := b.Have(
					"neither g nor its inverse has a pole",
					Statement{
						Binders:    "∀P:prod(set(A), set(A)).",
						Hypotheses: []string{"P ∈ etale_chart_points(«separableField», U)"},
						Conclusion: "&0 ≤ «orderAt»(U, P, g) ∧ &0 ≤ «orderAt»(U, P, «separableField».inv(g))",
					},
					b.ForEach(func(P *Expr[Prod[Set[A], Set[A]]]) Action {
						return ByArith(zero.At(P), opposite.At(P))
					}))
				b.Show(
					"so g and its inverse are regular, and g is a unit",
					By(noPoles, units, function, nonzero, inverse, chart[6].At(g), chart[6].At(inverseG)))
			})
	}),
})}

// DivisorLocallyPrincipal — a divisor on an object of the étale site of the
// geometric curve is, near any closed point, the divisor of a function: with g
// of order one at P, a basic open neighbourhood of P that misses the rest of
// the support of the divisor and the other zeros and poles of g carries the
// divisor as the divisor of the power of g its multiplicity at P gives, and
// like every morphism it misses only finitely many closed points.
var DivisorLocallyPrincipal = divisorLocallyPrincipalThm{family.Add(registry.ProofEntry{
	Name: "DivisorLocallyPrincipal",
	Key:  "prop_d10dfe6d7c1ccceb",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀D:(prod(set(A), set(A)) → int). " +
			"∀P:prod(set(A), set(A)).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"D ∈ etale_divisors(«separableField», U).carrier",
			"P ∈ etale_chart_points(«separableField», U)",
		},
		Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"    f ∈ «etaleSite».morphisms ∧ " +
			"    f.target = U ∧ " +
			"    P ∈ «hit»(f) ∧ " +
			"    finite(etale_chart_points(«separableField», U) ∖ «hit»(f)) ∧ " +
			"    (∃g:A. " +
			"        g ∈ etale_rational_units(«separableField», f.source).carrier ∧ " +
			"        etale_divisor_map(«separableField», f.source, g) = «divisorPullback»(f, D))",
	}, func(
		a *Argument,
		x Fact,
		U *Expr[siteObject],
		D *Arrow[Prod[Set[A], Set[A]], Int],
		P *Expr[Prod[Set[A], Set[A]]],
		object, divisor, point Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("«separableField»")
		fieldU := a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
		above := a.Conjuncts(
			GroupPremises(object, curve_etale_objects.ObjectFunctionField.Read(x).At(U)),
			"the ambient field is a field",
			"a pair of charts over the base",
			"the function field is a subfield")
		chart := a.Conjuncts(
			GroupPremises(object, curve_etale_objects.EtaleChartIsCurve.Read(x).At(U)),
			"the function field",
			"over the geometric function field",
			"a finite extension",
			"invertible ideals",
			"infinitely many points",
			"orders at the closed points",
			"finitely many zeros and poles")
		support := a.Have(
			"D is nonzero at finitely many closed points of U",
			"finite({Q:prod(set(A), set(A)) | Q ∈ etale_chart_points(«separableField», U) ∧ D(Q) ≠ &0})",
			By(divisor, DivisorsCarrier.At(ambient, U, D)))
		g, uniformizer := a.ObtainAs[A](
			"a function g of order one at P",
			"∃g:A. g ∈ etale_chart_field(«separableField», U) ∧ g ≠ X.ambient.zero ∧ «orderAt»(U, P, g) = &1",
			By(point, chart[5].At(P)))
		T, TDef := a.LetAs[Set[Prod[Set[A], Set[A]]]](
			"T",
			"{Q:prod(set(A), set(A)) | "+
				"    Q ∈ etale_chart_points(«separableField», U) ∧ Q ≠ P ∧ (D(Q) ≠ &0 ∨ «orderAt»(U, Q, g) ≠ &0)}")
		zerosPoles := a.Have(
			"g has finitely many zeros and poles",
			"finite({Q:prod(set(A), set(A)) | "+
				"        Q ∈ etale_chart_points(«separableField», U) ∧ «orderAt»(U, Q, g) ≠ &0})",
			By(uniformizer, chart[6].At(g)))
		Z, ZDef := a.LetAs[Set[Prod[Set[A], Set[A]]]](
			"Z",
			"{Q:prod(set(A), set(A)) | Q ∈ etale_chart_points(«separableField», U) ∧ D(Q) ≠ &0} ∪ "+
				"{Q:prod(set(A), set(A)) | Q ∈ etale_chart_points(«separableField», U) ∧ «orderAt»(U, Q, g) ≠ &0}")
		inZ := a.Have(
			"T lies in the support of D together with the zeros and poles of g",
			"T ⊆ Z",
			BySets(TDef, ZDef))
		finiteT := a.Have(
			"both are finite, so T is finite",
			"finite(T)",
			By(inZ, ZDef, support, zerosPoles, finite_set.FiniteUnion, At(finite_set.FiniteSubset, T, Z)))
		separated := a.Have(
			"T is a set of closed points of U without P",
			"T ⊆ etale_chart_points(«separableField», U) ∧ P ∉ T",
			BySets(TDef))
		_, opens := a.UnpackAs[siteObject](
			GroupPremises(
				object,
				point,
				finiteT,
				separated,
				curve_etale_basis.BasicOpensSeparatePoints.Read(x).At(U, P, T)),
			"W")
		basic := a.Conjuncts(
			opens,
			"W is an object",
			"its inclusion into U is a morphism",
			"with the function field of U",
			"injective on closed points",
			"hitting P",
			"and missing T")
		f := a.TermAs[siteArrow]("«inclusion»(W, U)")
		frame := a.Have(
			"the inclusion goes from W to U and fixes the functions of U",
			"«inclusion»(W, U).source = W ∧ "+
				"«inclusion»(W, U).target = U ∧ "+
				"(∀y:A. y ∈ etale_chart_field(«separableField», U) ⇒ «inclusion»(W, U).map(y) = y)",
			By(
				category.TripleSourceDef,
				category.TripleTargetDef,
				category.TripleMapDef,
				functions.NormalizeOnIn))
		morphism := a.Conjuncts(
			GroupPremises(basic[1], frame, curve_etale_objects.EtaleMorphismKeepsOrders.Read(x).At(U, f)),
			"it sends closed points to closed points and keeps orders",
			"with finite fibres",
			"and misses finitely many closed points")
		_, hDef := a.LetAs[A](
			"h",
			"COND(&0 ≤ D(P), "+
				"    monoid_pow(«separableField».mul, «separableField».one, g, num_of_int(D(P))), "+
				"    monoid_pow(«separableField».mul, "+
				"        «separableField».one, "+
				"        «separableField».inv(g), "+
				"        num_of_int(-D(P))))")
		gInverse := a.TermAs[A]("«separableField».inv(g)")
		inAmbient := a.Have(
			"g lies in the ambient field",
			"g ∈ «separableField».carrier",
			BySets(above[2], uniformizer, field.SubfieldSubset.At(ambient, fieldU)))
		inverse := a.Have(
			"the inverse of g is a nonzero function",
			"«separableField».inv(g) ∈ etale_chart_field(«separableField», U) ∧ "+
				"«separableField».inv(g) ≠ X.ambient.zero",
			By(
				above[0],
				above[2],
				uniformizer,
				inAmbient,
				field.SubfieldInv.At(ambient, fieldU, g),
				field.InvEqZeroOn.At(ambient, g),
				field.RestrictFieldDef))
		inverseAmbient := a.Have(
			"so does its inverse",
			"«separableField».inv(g) ∈ «separableField».carrier",
			BySets(above[2], inverse, field.SubfieldSubset.At(ambient, fieldU)))
		power := a.Have(
			"h is a nonzero function of U, a power of g or of its inverse",
			"h ∈ etale_chart_field(«separableField», U) ∧ h ≠ X.ambient.zero",
			By(
				hDef,
				above[0],
				above[2],
				uniformizer,
				inverse,
				inAmbient,
				inverseAmbient,
				field.SubfieldPowerIn.At(ambient, fieldU, g, a.TermAs[Nat]("num_of_int(D(P))")),
				field.SubfieldPowerIn.At(ambient, fieldU, gInverse, a.TermAs[Nat]("num_of_int(-D(P))")),
				field.PowEqZeroOn.At(ambient, g, a.TermAs[Nat]("num_of_int(D(P))")),
				field.PowEqZeroOn.At(ambient, gInverse, a.TermAs[Nat]("num_of_int(-D(P))")),
				field.RestrictFieldDef))
		functionField := a.Have(
			"the function field of U is a field",
			"field_on(restrict_field(«separableField», etale_chart_field(«separableField», U)))",
			By(above[0], above[2], field.SubfieldFieldOn.At(ambient, fieldU)))
		orders := a.Have(
			"at a closed point of W the order of h is the multiplicity of D at its image",
			Statement{
				Binders:    "∀Q:prod(set(A), set(A)).",
				Hypotheses: []string{"Q ∈ etale_chart_points(«separableField», W)"},
				Conclusion: "«orderAt»(W, Q, h) = D(etale_point_image(«inclusion»(W, U), Q))",
			},
			Derive(func(b *Argument) {
				Q := b.FixAs[Prod[Set[A], Set[A]]]("Q")
				inW := b.Assume()
				image := b.TermAs[Prod[Set[A], Set[A]]]("etale_point_image(«inclusion»(W, U), Q)")
				kept := b.Have(
					"the image of Q is a closed point of U, where h has the order it has at Q",
					"etale_point_image(«inclusion»(W, U), Q) ∈ etale_chart_points(«separableField», U) ∧ "+
						"«orderAt»(W, Q, h) = «orderAt»(U, etale_point_image(«inclusion»(W, U), Q), h)",
					By(inW, frame, power, morphism[0].At(Q)))
				multiple := b.Have(
					"there the order of h is D(P) times the order of g",
					"«orderAt»(U, etale_point_image(«inclusion»(W, U), Q), h) = "+
						"D(P) * «orderAt»(U, etale_point_image(«inclusion»(W, U), Q), g)",
					By(
						kept,
						hDef,
						chart[5].At(image),
						functionField,
						uniformizer,
						field.RestrictFieldRing.At(ambient, fieldU),
						field.RestrictFieldDef,
						signed_power.SignedPowerOrder.At(
							b.TermAs[FieldOps[A]]("restrict_field(«separableField», etale_chart_field(«separableField», U))"),
							b.TermAs[Fun[A, Int]]("«orderAt»(U, etale_point_image(«inclusion»(W, U), Q))"),
							g,
							b.TermAs[Int]("D(P)"))))
				outside := b.Have(
					"the image of Q is hit by W, so it lies outside T",
					"etale_point_image(«inclusion»(W, U), Q) ∉ T",
					By(inW, basic[5], set_basic.InImage))
				b.Cases(b.Term("etale_point_image(«inclusion»(W, U), Q) = P"))
				b.When(
					"at P the order of g is one",
					func(c *Argument, atP Fact) {
						c.Show(
							"so the order of h is D(P)",
							atP.Rw(),
							ByArith(kept, multiple, uniformizer))
					})
				b.Otherwise(
					"off P and outside T, D vanishes and g has order zero",
					func(c *Argument, offP Fact) {
						vanish := c.Have(
							"D vanishes at the image and g has order zero there",
							"D(etale_point_image(«inclusion»(W, U), Q)) = &0 ∧ "+
								"«orderAt»(U, etale_point_image(«inclusion»(W, U), Q), g) = &0",
							BySets(offP, kept, outside, TDef))
						c.Show(
							"so both sides are zero",
							ByArith(kept, multiple, vanish))
					})
			}))
		misses := a.Have(
			"the closed points of U that W misses are those no closed point of W maps to",
			"etale_chart_points(«separableField», U) ∖ «hit»(«inclusion»(W, U)) = "+
				"{R:prod(set(A), set(A)) | "+
				"    R ∈ etale_chart_points(«separableField», U) ∧ "+
				"    ¬∃Q:prod(set(A), set(A)). "+
				"        Q ∈ etale_chart_points(«separableField», «inclusion»(W, U).source) ∧ "+
				"        etale_point_image(«inclusion»(W, U), Q) = R}",
			BySets(set_basic.InImage))
		unit := a.Have(
			"h is a nonzero function of W",
			"h ∈ etale_rational_units(«separableField», W).carrier",
			BySets(
				power,
				basic[2],
				EtaleRationalUnitsDef,
				tate_module.GroupIntegerModuleDef,
				group.RestrictGroupDef,
				field.FieldUnitsDef,
				field.RestrictFieldDef))
		principal := a.Have(
			"on W the divisor of h is the pullback of D",
			"etale_divisor_map(«separableField», W, h) = «divisorPullback»(«inclusion»(W, U), D)",
			Funext(),
			a.ForEach(func(Q *Expr[Prod[Set[A], Set[A]]]) Action {
				return By(
					frame,
					orders.At(Q),
					EtaleDivisorMapDef,
					pointed_presheaf.CopresheafPullbackDef,
					curve_etale_objects.EtaleCategoryOperations,
					module_record.RegularModuleDef,
					int_real_lift.IntRingDef)
			}))
		a.Take(f)
		a.Show(
			"the inclusion of W hits P, misses finitely many closed points, and carries D as the divisor of h",
			By(basic[1], basic[4], frame, misses, morphism[2], unit, principal))
	}),
})}

// DivisorSequenceExact — The units, the units of the function field and the
// divisors form a short exact sequence of sheaves, a function going to its
// divisor: the inclusion and the divisor map are maps of sheaves, over each
// object a nonzero function is a unit exactly when its divisor is zero
// (UnitsOrderZero), and a divisor is locally principal on morphisms that each
// miss finitely many closed points (DivisorLocallyPrincipal), so finitely
// many of them already cover.
var DivisorSequenceExact = divisorSequenceExactThm{family.Add(registry.ProofEntry{
	Name: "DivisorSequenceExact",
	Key:  "prop_646b422408f953d",
	Reading: "Exact on the left and in the middle over every object; on the right only after " +
		"passing to a covering family, here one of basic open subsets, which is why the next " +
		"term is cohomology. The first map is the inclusion of the units in the function field.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "site_short_exact(int_ring, " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_units(«separableField»), " +
			"    «pullback», " +
			"    etale_rational_units(«separableField»), " +
			"    «pullback», " +
			"    etale_divisors(«separableField»), " +
			"    «divisorPullback», " +
			"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u, " +
			"    etale_divisor_map(«separableField»))",
	}, func(a *Argument, x Fact) {
		exact := a.Have(
			"over every object the inclusion is injective and its image is the kernel of the divisor map",
			Statement{
				Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
				Hypotheses: []string{"U ∈ «etaleSite».objects"},
				Conclusion: "injective_on(etale_units(«separableField», U).carrier, λu:A. u) ∧ " +
					"exact_at(etale_divisors(«separableField», U).zero, " +
					"    etale_units(«separableField», U).carrier, " +
					"    etale_rational_units(«separableField», U).carrier, " +
					"    λu:A. u, " +
					"    etale_divisor_map(«separableField», U))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				object := b.Assume()
				kernel := b.Have(
					"a nonzero function is a unit exactly when its divisor is zero",
					Statement{
						Binders:    "∀g:A.",
						Hypotheses: []string{"g ∈ etale_rational_units(«separableField», U).carrier"},
						Conclusion: "g ∈ etale_units(«separableField», U).carrier ⇔ " +
							"etale_divisor_map(«separableField», U, g) = etale_divisors(«separableField», U).zero",
					},
					Derive(func(c *Argument) {
						g := c.FixAs[A]("g")
						nonzero := c.Have(
							"g is a nonzero function",
							"g ∈ etale_chart_field(«separableField», U) ∧ g ≠ X.ambient.zero",
							BySets(
								c.Assume(),
								EtaleRationalUnitsDef,
								tate_module.GroupIntegerModuleDef,
								group.RestrictGroupDef,
								field.FieldUnitsDef,
								field.RestrictFieldDef))
						orders := c.Have(
							"g is a unit exactly when its order is zero at every closed point",
							"g ∈ etale_units(«separableField», U).carrier ⇔ "+
								"(∀P:prod(set(A), set(A)). P ∈ etale_chart_points(«separableField», U) ⇒ «orderAt»(U, P, g) = &0)",
							By(
								object,
								nonzero,
								EtaleUnitsDef,
								tate_module.GroupIntegerModuleDef,
								group.RestrictGroupDef,
								UnitsOrderZero.Read(x).At(U, g)))
						zero := c.Have(
							"the divisor of g is zero exactly when its order is zero at every closed point",
							"etale_divisor_map(«separableField», U, g) = etale_divisors(«separableField», U).zero ⇔ "+
								"(∀P:prod(set(A), set(A)). P ∈ etale_chart_points(«separableField», U) ⇒ «orderAt»(U, P, g) = &0)",
							Simp(
								Fwd(EtaleDivisorsDef),
								Fwd(module_record.RestrictModuleDef),
								Fwd(function_module.IndexedProductModuleDef),
								Fwd(module_record.RegularModuleDef),
								Fwd(int_real_lift.IntRingDef)),
							By(EtaleDivisorMapDef))
						c.Show(
							"both say that g has order zero at every closed point",
							By(orders, zero))
					}))
				units := b.Have(
					"so the units are the nonzero functions whose divisor is zero",
					"etale_units(«separableField», U).carrier = "+
						"group_kernel(etale_divisors(«separableField», U).zero, "+
						"    etale_rational_units(«separableField», U).carrier, "+
						"    etale_divisor_map(«separableField», U))",
					Simp(Fwd(set_basic.Extension), Fwd(group_homomorphism.GroupKernelDef)),
					b.ForEach(func(g *Expr[A]) Action {
						return BySets(kernel, object, UnitsInRationalUnits.Read(x).At(U))
					}))
				b.Show(
					"an inclusion is injective, and its image is the kernel",
					By(units, set_image.ImageIdentity, functions.InjectiveOnDef, module_homomorphism.ExactAtDef))
			}))
		onto := a.Have(
			"every divisor is locally the divisor of a function",
			Statement{
				Binders: "∀U:prod(set(A), prod(set(A), set(A))). ∀s:(prod(set(A), set(A)) → int).",
				Hypotheses: []string{
					"U ∈ «etaleSite».objects",
					"s ∈ etale_divisors(«separableField», U).carrier",
				},
				Conclusion: "∃S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
					"    S ∈ «etaleCovers»(U) ∧ " +
					"    (∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"        f ∈ S ⇒ " +
					"        (∃u:A. " +
					"            u ∈ etale_rational_units(«separableField», «etaleSite».source(f)).carrier ∧ " +
					"            etale_divisor_map(«separableField», «etaleSite».source(f), u) = " +
					"            «divisorPullback»(f, s)))",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[siteObject]("U")
				s := b.FixAs[Fun[Prod[Set[A], Set[A]], Int]]("s")
				given := b.Conjuncts(
					b.Assume(),
					"U is an object",
					"s is a divisor of U")
				K, KDef := b.LetAs[Set[siteArrow]](
					"K",
					"{f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A) | "+
						"    f ∈ «etaleSite».morphisms ∧ "+
						"    f.target = U ∧ "+
						"    finite(etale_chart_points(«separableField», U) ∖ «hit»(f)) ∧ "+
						"    (∃u:A. "+
						"        u ∈ etale_rational_units(«separableField», f.source).carrier ∧ "+
						"        etale_divisor_map(«separableField», f.source, u) = «divisorPullback»(f, s))}")
				covered := b.Have(
					"every closed point of U is hit by a morphism of K",
					Statement{
						Binders:    "∀P:prod(set(A), set(A)).",
						Hypotheses: []string{"P ∈ etale_chart_points(«separableField», U)"},
						Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). f ∈ K ∧ P ∈ «hit»(f)",
					},
					Derive(func(c *Argument) {
						P := c.FixAs[Prod[Set[A], Set[A]]]("P")
						point := c.Assume()
						f, near := c.UnpackAs[siteArrow](
							GroupPremises(given[0], given[1], point, DivisorLocallyPrincipal.Read(x).At(U, s, P)),
							"f")
						c.Take(f)
						c.Show(
							"near P the divisor s is the divisor of a function",
							BySets(KDef, near))
					}))
				cofinite := b.Have(
					"a morphism of K misses only finitely many closed points of U",
					Statement{
						Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
						Hypotheses: []string{"f ∈ K"},
						Conclusion: "finite(etale_chart_points(«separableField», U) ∖ «hit»(f))",
					},
					BySets(KDef))
				C, subcover := b.ObtainAs[Set[siteArrow]](
					"so finitely many morphisms of K hit every closed point of U",
					"∃C:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). "+
						"    finite(C) ∧ "+
						"    C ⊆ K ∧ "+
						"    (∀P:prod(set(A), set(A)). "+
						"        P ∈ etale_chart_points(«separableField», U) ⇒ "+
						"        (∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). f ∈ C ∧ P ∈ «hit»(f)))",
					By(
						covered,
						cofinite,
						finite_set.CofiniteCoverFiniteSubcover.At(
							b.TermAs[Set[Prod[Set[A], Set[A]]]]("etale_chart_points(«separableField», U)"),
							K,
							b.TermAs[Fun2[siteArrow, Prod[Set[A], Set[A]], Bool]]("«hit»"))))
				parts := b.Conjuncts(
					subcover,
					"C is finite",
					"its morphisms lie in K",
					"and hit every closed point of U")
				members := b.Have(
					"each morphism of C is a morphism into U",
					Statement{
						Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
						Hypotheses: []string{"f ∈ C"},
						Conclusion: "f ∈ «etaleSite».morphisms ∧ f.target = U",
					},
					BySets(parts[1], KDef))
				onto := b.Have(
					"every closed point of U is the image of a closed point under a morphism of C",
					Statement{
						Binders:    "∀P:prod(set(A), set(A)).",
						Hypotheses: []string{"P ∈ etale_chart_points(«separableField», U)"},
						Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
							"∃Q:prod(set(A), set(A)). " +
							"    f ∈ C ∧ Q ∈ etale_chart_points(«separableField», f.source) ∧ etale_point_image(f, Q) = P",
					},
					BySets(parts[2]))
				cover := b.Have(
					"so C is a covering family of U",
					"C ∈ «etaleCovers»(U)",
					Unfold(curve_etale_objects.CurveEtaleCoverageDef),
					By(parts[0], members, onto))
				b.Take(C)
				b.Show(
					"over each of its morphisms s is the divisor of a function",
					BySets(cover, parts[1], KDef))
			}))
		a.Show(
			"three sheaves, two maps of sheaves, exact over each object and locally onto",
			By(
				UnitsSheaf.Read(x),
				RationalUnitsSheaf.Read(x),
				DivisorsSheaf.Read(x),
				UnitsInclusionSheafMap.Read(x),
				DivisorSheafMap.Read(x),
				exact,
				onto,
				site.SiteShortExactDef))
	}),
})}
