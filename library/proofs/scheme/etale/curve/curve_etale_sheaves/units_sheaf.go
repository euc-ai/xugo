package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// RegularFunctionsLocal — A function of an object of the étale site of the geometric curve whose images under the members of a covering family are regular is regular: its order at a closed point is the order of an image at a point above it, and a function is regular exactly when it has no pole.
var RegularFunctionsLocal = regularFunctionsLocalThm{family.Add(registry.ProofEntry{
	Name: "RegularFunctionsLocal",
	Key:  "prop_a93473e3fce7efc3",
	Reading: "The functions regular on an object are the common members of its two chart " +
		"rings. The covering family is used only as a family of morphisms into U that is onto " +
		"on closed points; the function zero is regular because the regular functions are a ring.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀s:A.",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"S ∈ «etaleCovers»(U)",
			"s ∈ etale_chart_field(«separableField», U)",
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
				"    f ∈ S ⇒ f.map(s) ∈ fst(f.source) ∩ fst(snd(f.source))",
		},
		Conclusion: "s ∈ fst(U) ∩ fst(snd(U))",
	},
		func(
			a *Argument,
			x Fact,
			U *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]],
			S Term,
			s *Expr[A],
			given Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			t := curveX.Coordinate
			ambient := a.TermAs[FieldOps[A]]("«separableField»")
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			facts := a.Conjuncts(
				given,
				"an object of the site",
				"a covering family of it",
				"a function of it",
				"regular on every member")
			object, function, regular := facts[0], facts[2], facts[3]
			site := a.Conjuncts(
				GroupPremises(object, curve_etale_objects.ObjectFunctionField.Read(x).At(U)),
				"the ambient field is a field",
				"a pair of charts over the base",
				"the function field is a subfield")
			curve := a.Conjuncts(
				GroupPremises(object, curve_etale_objects.EtaleChartIsCurve.Read(x).At(U)),
				"the function field",
				"over the geometric function field",
				"a finite extension",
				"invertible ideals",
				"infinitely many points",
				"orders at the closed points",
				"regular exactly when without poles")
			criterion := curve[6]
			a.Cases(a.Term("s = X.ambient.zero"))
			a.When(
				"the function zero is regular",
				func(b *Argument, zero Fact) {
					ring := b.Have(
						"the regular functions are a subring of the ambient field",
						"subring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))) ∧ "+
							"fst(U) ∩ fst(snd(U)) ⊆ etale_chart_field(«separableField», U)",
						By(site[0], site[1], curve_etale_objects.ChartRegularRing.At(ambient, t, chart0, chart1, U)))
					b.Show(
						"a subring holds zero",
						By(
							zero,
							ring,
							comm_ring.SubringZero.At(
								b.TermAs[module_record.RingOps[A]]("field_ring(«separableField»)"),
								b.TermAs[Set[A]]("fst(U) ∩ fst(snd(U))")),
							field.RestrictFieldDef))
				})
			a.Otherwise(
				"a nonzero function is regular once it has no pole",
				func(b *Argument, nonzero Fact) {
					cover := b.Conjuncts(
						b.Unfolded(facts[1], curve_etale_objects.CurveEtaleCoverageDef),
						"a finite family",
						"of morphisms into the object",
						"onto on closed points")
					noPole := b.Have(
						"the function has no pole",
						"∀P:prod(set(A), set(A)). P ∈ etale_chart_points(«separableField», U) ⇒ 0 ≤ «orderAt»(U, P, s)",
						Derive(func(c *Argument) {
							P := c.Fix("P")
							point := c.Assume()
							f, _, above := c.Unpack2(GroupPremises(point, cover[2].At(P)), "f", "Q")
							arrow := c.Have(
								"the member is a morphism into the object, with its map of functions",
								"f ∈ «etaleSite».morphisms ∧ "+
									"f.target = U ∧ "+
									"f.source ∈ «etaleSite».objects ∧ "+
									"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», f.source, U, f.map)",
								BySets(above, cover[1].At(f)))
							sameOrder := c.Have(
								"the order of the image at the point above is the order at the point",
								"«orderAt»(f.source, Q, f.map(s)) = «orderAt»(U, P, s)",
								By(arrow, above, function, nonzero, Read(curve_etale_objects.EtaleMorphismKeepsOrders, x).At(U, f)))
							image := c.Have(
								"the image is a nonzero function of the source",
								"f.map(s) ∈ etale_chart_field(«separableField», f.source) ∧ f.map(s) ≠ X.ambient.zero",
								By(
									site[0],
									arrow,
									site[2],
									function,
									nonzero,
									At(
										curve_etale_objects.FunctionMapKeepsInverses,
										ambient,
										chart0,
										chart1,
										c.Term("f.source"),
										U,
										c.Term("f.map"),
										s),
									field.RestrictFieldDef))
							source := c.Conjuncts(
								GroupPremises(arrow, curve_etale_objects.EtaleChartIsCurve.Read(x).At(
									c.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("f.source"))),
								"the function field",
								"over the geometric function field",
								"a finite extension",
								"invertible ideals",
								"infinitely many points",
								"orders at the closed points",
								"regular exactly when without poles")
							c.Show(
								"the image is regular on the source, so it has no pole at the point above",
								By(sameOrder, image, above, regular.At(f), source[6].At(c.TermAs[A]("f.map(s)"))))
						}))
					b.Show(
						"a nonzero function without poles is regular",
						By(noPole, function, nonzero, criterion.At(s)))
				})
		}),
})}

// UnitsLocal — A nonzero function of an object of the étale site of the geometric curve whose images under the members of a covering family are units is a unit: the function and its inverse are regular, the images of the inverse being the inverses of the images.
var UnitsLocal = unitsLocalThm{family.Add(registry.ProofEntry{
	Name: "UnitsLocal",
	Key:  "prop_ac09b9491d674b01",
	Reading: "A unit is a unit of the ring of functions regular on an object, the common members " +
		"of its two chart rings. The function is asked to be nonzero, which a function with a nonzero " +
		"image is; over a covering family, which is not empty, the hypothesis on the images implies it.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀s:A.",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"S ∈ «etaleCovers»(U)",
			"s ∈ etale_chart_field(«separableField», U)",
			"s ≠ X.ambient.zero",
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
				"    f ∈ S ⇒ " +
				"    ring_unit(restrict_ring(field_ring(«separableField»), fst(f.source) ∩ fst(snd(f.source))), " +
				"        f.map(s))",
		},
		Conclusion: "ring_unit(restrict_ring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))), s)",
	},
		func(
			a *Argument,
			x Fact,
			U *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]],
			S Term,
			s *Expr[A],
			given Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, t := curveX.Ambient, curveX.Coordinate
			ambient := a.TermAs[FieldOps[A]]("«separableField»")
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			facts := a.Conjuncts(
				given,
				"an object of the site",
				"a covering family of it",
				"a function of it",
				"not zero",
				"with a unit as image under every member")
			object := facts[0]
			covering, function, nonzero, units := facts[1], facts[2], facts[3], facts[4]
			site := a.Conjuncts(
				GroupPremises(object, curve_etale_objects.ObjectFunctionField.Read(x).At(U)),
				"the ambient field is a field",
				"a pair of charts over the base",
				"the function field is a subfield")
			cover := a.Conjuncts(
				a.Unfolded(covering, curve_etale_objects.CurveEtaleCoverageDef),
				"a finite family",
				"of morphisms into the object",
				"onto on closed points")
			images := a.Have(
				"the images of the function are regular",
				Statement{
					Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
					Hypotheses: []string{"f ∈ S"},
					Conclusion: "f.map(s) ∈ fst(f.source) ∩ fst(snd(f.source))",
				},
				Derive(func(b *Argument) {
					f := b.Fix("f")
					member := b.Assume()
					b.Show(
						"a unit of a ring is a member of it",
						By(member, units.At(f), ring_ideal.RingUnitDef))
				}))
			regular := a.Have(
				"the function is regular",
				"s ∈ fst(U) ∩ fst(snd(U))",
				By(M, object, covering, function, images, At(Read(RegularFunctionsLocal, x), U, S, s)))
			subfield := a.Unfolded(site[2], field.SubfieldDef)
			inverse := a.Have(
				"the inverse is a function of the object, and the function is a nonzero member of the field",
				"«separableField».inv(s) ∈ etale_chart_field(«separableField», U) ∧ "+
					"s ∈ «separableField».carrier ∧ "+
					"s ≠ «separableField».zero",
				BySets(function, nonzero, subfield))
			inverseImages := a.Have(
				"the images of the inverse are regular",
				Statement{
					Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
					Hypotheses: []string{"f ∈ S"},
					Conclusion: "f.map(«separableField».inv(s)) ∈ fst(f.source) ∩ fst(snd(f.source))",
				},
				Derive(func(b *Argument) {
					f := b.Fix("f")
					member := b.Assume()
					source := b.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("f.source")
					arrow := b.Have(
						"the member is a morphism into the object, with its map of functions",
						"f ∈ «etaleSite».morphisms ∧ "+
							"f.target = U ∧ "+
							"f.source ∈ «etaleSite».objects ∧ "+
							"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», f.source, U, f.map)",
						BySets(member, cover[1].At(f)))
					keeps := b.Have(
						"the map of functions carries the inverse to the inverse of the image",
						"f.map(s) ∈ etale_chart_field(«separableField», f.source) ∧ "+
							"f.map(s) ≠ «separableField».zero ∧ "+
							"f.map(«separableField».inv(s)) = «separableField».inv(f.map(s))",
						By(
							site[0],
							arrow,
							site[2],
							function,
							inverse,
							At(
								curve_etale_objects.FunctionMapKeepsInverses,
								ambient,
								chart0,
								chart1,
								source,
								U,
								b.Term("f.map"),
								s)))
					above := b.Conjuncts(
						GroupPremises(arrow, curve_etale_objects.ObjectFunctionField.Read(x).At(source)),
						"the ambient field is a field",
						"a pair of charts over the base",
						"the function field is a subfield")
					ring := b.Have(
						"the regular functions of the source are a subring inside its function field",
						"subring(field_ring(«separableField»), fst(f.source) ∩ fst(snd(f.source))) ∧ "+
							"fst(f.source) ∩ fst(snd(f.source)) ⊆ etale_chart_field(«separableField», f.source)",
						By(above[0], above[1], curve_etale_objects.ChartRegularRing.At(ambient, t, chart0, chart1, source)))
					unitGroup := b.Have(
						"the units of the source are a group under the product of the field",
						"subgroup(restrict_group(field_units(«separableField»), "+
							"        etale_chart_field(«separableField», f.source) ∖ {«separableField».zero}), "+
							"    {u:A | "+
							"        ring_unit( "+
							"            restrict_ring(field_ring(«separableField»), fst(f.source) ∩ fst(snd(f.source))), u)})",
						By(
							above[0],
							ring,
							field.SubringUnitsSubgroup.At(
								ambient,
								b.TermAs[Set[A]]("fst(f.source) ∩ fst(snd(f.source))"),
								b.TermAs[Set[A]]("etale_chart_field(«separableField», f.source)"))))
					laws := b.Conjuncts(
						b.Unfolded(unitGroup, group.SubgroupDef),
						"inside the nonzero functions",
						"one",
						"products",
						"inverses")
					unit := b.Have(
						"the inverse of the image is a unit of the source",
						"ring_unit(restrict_ring(field_ring(«separableField»), fst(f.source) ∩ fst(snd(f.source))), "+
							"    «separableField».inv(f.map(s)))",
						BySets(member, units.At(f), laws[3].At(b.TermAs[A]("f.map(s)"))))
					b.Show(
						"a unit is regular, and this one is the image of the inverse",
						By(unit, keeps, ring_ideal.RingUnitDef))
				}))
			inverseRegular := a.Have(
				"the inverse is regular",
				"«separableField».inv(s) ∈ fst(U) ∩ fst(snd(U))",
				By(
					M,
					object,
					covering,
					inverse,
					inverseImages,
					At(
						Read(RegularFunctionsLocal, x),
						U,
						S,
						a.TermAs[A]("«separableField».inv(s)"))))
			product := a.Have(
				"the function times its inverse is one",
				"s * «separableField».inv(s) = «separableField».one",
				ByArith(site[0], inverse))
			a.Show(
				"a regular function with a regular inverse is a unit",
				Simp(Fwd(ring_ideal.RingUnitDef)),
				BySets(regular, inverseRegular, product))
		}),
})}
