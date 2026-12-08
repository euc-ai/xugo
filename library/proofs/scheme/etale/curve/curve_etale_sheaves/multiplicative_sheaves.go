package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// RationalUnitsSheaf — The nonzero functions of the function fields are a sheaf of abelian groups on the étale site of the geometric curve: a presheaf of modules, separated because a map of functions is injective, and a compatible family of nonzero functions glues to a function that is not zero because its images are not.
var RationalUnitsSheaf = rationalUnitsSheafThm{family.Add(registry.ProofEntry{
	Name: "RationalUnitsSheaf",
	Key:  "prop_449fc87e353cd350",
	Reading: "A section over an object is a nonzero member of its function field, " +
		"and the restriction along a morphism is the morphism's map of functions. The " +
		"sheaf depends on an object only through its function field; it is a sheaf " +
		"because the covering families are not empty, an object having closed points.",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). "+
			"    module_site_sheaf(int_ring, "+
			"        «etaleSite», "+
			"        «etaleCovers», "+
			"        etale_rational_units(«separableField»), "+
			"        «pullback»)",
		func(
			a *Argument,
			curveFact Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
			M := curveX.Ambient
			presheaf := a.Have(
				"the nonzero functions are a presheaf of modules",
				"module_site_presheaf(int_ring, «etaleSite», etale_rational_units(«separableField»), «pullback»)",
				By(M, RationalUnitsPresheaf.Read(curveFact)))
			sets := a.Have(
				"their carriers are a presheaf of sets",
				"site_presheaf(«etaleSite», "+
					"    λU:prod(set(A), prod(set(A), set(A))). etale_rational_units(«separableField», U).carrier, "+
					"    «pullback»)",
				By(site.ModulePresheafSets.Read(presheaf)))
			carrier := a.Have(
				"a section over an object is a nonzero function of it",
				"∀U:prod(set(A), prod(set(A), set(A))). ∀x:A. "+
					"    x ∈ etale_rational_units(«separableField», U).carrier ⇔ "+
					"    x ∈ etale_chart_field(«separableField», U) ∧ x ≠ X.ambient.zero",
				Simp(
					Fwd(EtaleRationalUnitsDef),
					Fwd(tate_module.GroupIntegerModuleDef),
					Fwd(group.RestrictGroupDef),
					Fwd(field.FieldUnitsDef)),
				BySets())
			separated := a.Have(
				"two sections with the same restrictions to a covering family are equal",
				Statement{
					Binders: "∀U:prod(set(A), prod(set(A), set(A))). " +
						"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
						"∀x y:A.",
					Hypotheses: []string{
						"U ∈ «etaleSite».objects",
						"S ∈ «etaleCovers»(U)",
						"x ∈ etale_rational_units(«separableField», U).carrier",
						"y ∈ etale_rational_units(«separableField», U).carrier",
						"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
							"    f ∈ S ⇒ «pullback»(f, x) = «pullback»(f, y)",
					},
					Conclusion: "x = y",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("U")
					S := b.Fix("S")
					x := b.FixAs[A]("x")
					y := b.FixAs[A]("y")
					sections := b.Assume()
					b.Show(
						"functions are separated on a covering family",
						By(
							M,
							sections,
							carrier.At(U, x),
							carrier.At(U, y),
							At(Read(FunctionsSeparated, curveFact), U, S, x, y)))
				}))
			glue := a.Have(
				"a compatible family of sections on a covering family glues to a section",
				Statement{
					Binders: "∀U:prod(set(A), prod(set(A), set(A))). " +
						"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
						"∀σ:(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A) → A).",
					Hypotheses: []string{
						"U ∈ «etaleSite».objects",
						"S ∈ «etaleCovers»(U)",
						"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
							"    f ∈ S ⇒ σ(f) ∈ etale_rational_units(«separableField», «etaleSite».source(f)).carrier",
						"∀f f' g g':morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
							"    f ∈ S ∧ " +
							"    f' ∈ S ∧ " +
							"    g ∈ «etaleSite».morphisms ∧ " +
							"    g' ∈ «etaleSite».morphisms ∧ " +
							"    «etaleSite».target(g) = «etaleSite».source(f) ∧ " +
							"    «etaleSite».target(g') = «etaleSite».source(f') ∧ " +
							"    «etaleSite».source(g) = «etaleSite».source(g') ∧ " +
							"    «etaleSite».compose(f, g) = «etaleSite».compose(f', g') ⇒ " +
							"    «pullback»(g, σ(f)) = «pullback»(g', σ(f'))",
					},
					Conclusion: "∃s:A. " +
						"    s ∈ etale_rational_units(«separableField», U).carrier ∧ " +
						"    (∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
						"        f ∈ S ⇒ «pullback»(f, s) = σ(f))",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("U")
					S := b.Fix("S")
					σ := b.Fix("σ")
					family := b.Conjuncts(
						b.Assume(),
						"an object",
						"a covering family of it",
						"a nonzero function of each source",
						"compatible on common refinements")
					functions := b.Have(
						"the family consists of functions of the sources",
						Statement{
							Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
							Hypotheses: []string{"f ∈ S"},
							Conclusion: "σ(f) ∈ etale_chart_field(«separableField», «etaleSite».source(f))",
						},
						By(family[2], carrier))
					s, glued := b.Obtain(
						"a compatible family of functions comes from one function of the object",
						"∃s:A. "+
							"    s ∈ etale_chart_field(«separableField», U) ∧ "+
							"    (∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
							"        f ∈ S ⇒ «pullback»(f, s) = σ(f))",
						By(M, family[0], family[1], functions, family[3], At(Read(FunctionsGlue, curveFact), U, S, σ)))
					f, member := b.Obtain(
						"the covering family has a member",
						"∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
							"    f ∈ S ∧ f ∈ «etaleSite».morphisms ∧ f.target = U",
						By(M, family[0], family[1], At(Read(curve_etale_objects.CoveringFamilyNonempty, curveFact), U, S)))
					embedding := b.Have(
						"a morphism into the object, with its map of functions",
						"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», f.source, U, f.map)",
						BySets(member))
					ringMap := b.Conjuncts(
						b.Unfolded(embedding, curve_etale_objects.EtaleChartEmbeddingDef),
						"zero off the function field",
						"a ring homomorphism of function fields",
						"the base is fixed",
						"the first chart ring",
						"the second chart ring")[1]
					zero := b.Have(
						"a ring homomorphism keeps zero",
						"f.map(X.ambient.zero) = X.ambient.zero",
						By(group_homomorphism.MapOne.Read(ring_homomorphism.AdditiveHomomorphism.Read(ringMap))))
					nonzero := b.Have(
						"the glued function is not zero, its image under the member being a section",
						"s ≠ X.ambient.zero",
						By(
							zero,
							glued,
							member,
							family[2].At(f),
							carrier.At(b.Term("«etaleSite».source(f)"), b.Term("σ(f)"))))
					b.Show(
						"a nonzero function of the object, with the given restrictions",
						Witness(s),
						By(nonzero, glued, carrier.At(U, s)))
				}))
			a.Show(
				"a presheaf of modules whose carriers are a sheaf of sets",
				Unfold(site.ModuleSiteSheafDef),
				Unfold(site.SiteSheafDef),
				By(
					presheaf,
					sets,
					separated,
					glue,
					EtaleRationalUnitsDef,
					tate_module.GroupIntegerModuleDef,
					group.RestrictGroupDef,
					field.FieldUnitsDef))
		}),
})}

// UnitsSheaf — The units of the functions regular on the objects are a sheaf of abelian groups on the étale site of the geometric curve: over every object they are a subgroup of the nonzero functions, a map of functions keeps them, and a nonzero function that is a unit on a covering family is a unit.
var UnitsSheaf = unitsSheafThm{family.Add(registry.ProofEntry{
	Name: "UnitsSheaf",
	Key:  "prop_b357ee0e4fa23a83",
	Reading: "A section over an object is a unit of the ring of functions regular on it, " +
		"the common members of its two chart rings; this is the multiplicative group of the site.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "module_site_sheaf(int_ring, " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_units(«separableField»), " +
			"    «pullback»)",
		Abbrev: Abbrev{
			// The units of the ring of functions regular on an object.
			{Name: "units", Text: "λU:prod(set(A), prod(set(A), set(A))). " +
				"    {u:A | ring_unit(restrict_ring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))), u)}"},
		},
	},
		func(
			a *Argument,
			x Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, t := curveX.Ambient, curveX.Coordinate
			ambient := a.TermAs[FieldOps[A]]("«separableField»")
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			coverage := a.Have(
				"the étale site of the curve is a coverage",
				"coverage(«etaleSite», «etaleCovers»)",
				By(M, curve_etale_site.CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
			rational := a.Have(
				"the nonzero functions are a sheaf",
				"module_site_sheaf(int_ring, "+
					"    «etaleSite», "+
					"    «etaleCovers», "+
					"    etale_rational_units(«separableField»), "+
					"    «pullback»)",
				By(M, RationalUnitsSheaf.Read(x)))
			presheaf := a.Conjuncts(
				a.Unfolded(rational, site.ModuleSiteSheafDef),
				"the presheaf of modules",
				"the sheaf of carriers")[0]
			modules := site.ModulePresheafModule.Read(presheaf).AsFact()
			submodules := a.Have(
				"over every object the units are a submodule of the nonzero functions",
				Statement{
					Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{"U ∈ «etaleSite».objects"},
					Conclusion: "submodule(int_ring, etale_rational_units(«separableField», U), «units»(U))",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("U")
					object := b.Assume()
					above := b.Conjuncts(
						GroupPremises(object, curve_etale_objects.ObjectFunctionField.Read(x).At(U)),
						"the ambient field is a field",
						"a pair of charts over the base",
						"the function field is a subfield")
					ring := b.Have(
						"the regular functions are a subring inside the function field",
						"subring(field_ring(«separableField»), fst(U) ∩ fst(snd(U))) ∧ "+
							"fst(U) ∩ fst(snd(U)) ⊆ etale_chart_field(«separableField», U)",
						By(above[0], above[1], curve_etale_objects.ChartRegularRing.At(ambient, t, chart0, chart1, U)))
					unitGroup := b.Have(
						"their units are a subgroup of the nonzero functions under the product",
						"subgroup(restrict_group(field_units(«separableField»), "+
							"        etale_chart_field(«separableField», U) ∖ {«separableField».zero}), "+
							"    «units»(U))",
						By(
							above[0],
							ring,
							field.SubringUnitsSubgroup.At(
								ambient,
								b.TermAs[Set[A]]("fst(U) ∩ fst(snd(U))"),
								b.TermAs[Set[A]]("etale_chart_field(«separableField», U)"))))
					additive := b.Have(
						"that group is the additive group of the module of nonzero functions",
						"subgroup(module_additive_group(etale_rational_units(«separableField», U)), «units»(U))",
						Simp(
							Fwd(EtaleRationalUnitsDef),
							Fwd(tate_module.GroupIntegerModuleDef),
							Fwd(group.RestrictGroupDef),
							Fwd(field.FieldUnitsDef)),
						unitGroup.Simp(Fwd(group.RestrictGroupDef), Fwd(field.FieldUnitsDef)),
						Simp(Fwd(module_record.ModuleAdditiveGroupDef)),
						By(unitGroup))
					b.Show(
						"a subgroup of a module over the integers is a submodule",
						By(
							object,
							modules.At(U),
							additive,
							int_lattice.IntSubgroupSubmodule.At(
								b.TermAs[module_record.ModuleOps[Int, A]]("etale_rational_units(«separableField», U)"),
								b.TermAs[Set[A]]("«units»(U)"))))
				}))
			stable := a.Have(
				"a map of functions carries units to units",
				Statement{
					Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀s:A.",
					Hypotheses: []string{
						"f ∈ «etaleSite».morphisms",
						"s ∈ «units»(«etaleSite».target(f))",
					},
					Conclusion: "«pullback»(f, s) ∈ «units»(«etaleSite».source(f))",
				},
				Derive(func(b *Argument) {
					b.Fix("f")
					s := b.FixAs[A]("s")
					unit := b.Assume()
					target := b.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("f.target")
					arrow := b.Have(
						"a morphism between two objects, with its map of functions, and a unit of the target",
						"f.source ∈ «etaleSite».objects ∧ "+
							"f.target ∈ «etaleSite».objects ∧ "+
							"etale_chart_embedding(«separableField», "+
							"    «geometricChart0», "+
							"    «geometricChart1», "+
							"    f.source, "+
							"    f.target, "+
							"    f.map) ∧ "+
							"ring_unit(restrict_ring(field_ring(«separableField»), fst(f.target) ∩ fst(snd(f.target))), s)",
						BySets(unit))
					above := b.Conjuncts(
						GroupPremises(arrow, curve_etale_objects.ObjectFunctionField.Read(x).At(target)),
						"the ambient field is a field",
						"a pair of charts over the base",
						"the function field is a subfield")
					ring := b.Have(
						"the regular functions of the target are a subring inside its function field",
						"subring(field_ring(«separableField»), fst(f.target) ∩ fst(snd(f.target))) ∧ "+
							"fst(f.target) ∩ fst(snd(f.target)) ⊆ etale_chart_field(«separableField», f.target)",
						By(above[0], above[1], curve_etale_objects.ChartRegularRing.At(ambient, t, chart0, chart1, target)))
					b.Show(
						"the map keeps chart rings, products and one",
						By(
							arrow,
							ring,
							At(
								curve_etale_objects.FunctionMapKeepsUnits,
								ambient,
								chart0,
								chart1,
								b.Term("f.source"),
								target,
								b.Term("f.map"),
								s)))
				}))
			local := a.Have(
				"a nonzero function whose images under a covering family are units is a unit",
				Statement{
					Binders: "∀U:prod(set(A), prod(set(A), set(A))). " +
						"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
						"∀s:A.",
					Hypotheses: []string{
						"U ∈ «etaleSite».objects",
						"S ∈ «etaleCovers»(U)",
						"s ∈ etale_rational_units(«separableField», U).carrier",
						"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
							"    f ∈ S ⇒ «pullback»(f, s) ∈ «units»(«etaleSite».source(f))",
					},
					Conclusion: "s ∈ «units»(U)",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("U")
					S := b.Fix("S")
					s := b.FixAs[A]("s")
					family := b.Conjuncts(
						b.Assume(),
						"an object",
						"a covering family of it",
						"a nonzero function of it",
						"with units as images")
					function := b.Have(
						"a section of the nonzero functions is a nonzero function",
						"s ∈ etale_chart_field(«separableField», U) ∧ s ≠ X.ambient.zero",
						BySets(
							family[2],
							EtaleRationalUnitsDef,
							tate_module.GroupIntegerModuleDef,
							group.RestrictGroupDef,
							field.FieldUnitsDef,
							field.RestrictFieldDef))
					images := b.Have(
						"its images are units of the sources",
						Statement{
							Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
							Hypotheses: []string{"f ∈ S"},
							Conclusion: "ring_unit( " +
								"    restrict_ring(field_ring(«separableField»), fst(f.source) ∩ fst(snd(f.source))), f.map(s))",
						},
						BySets(family[3]))
					b.Show(
						"units are local on the site",
						BySets(family[0], family[1], function, images, At(Read(UnitsLocal, x), U, S, s)))
				}))
			subsheaf := a.Have(
				"submodules of a sheaf that restriction keeps, with membership local, are a sheaf",
				"module_site_sheaf(int_ring, "+
					"    «etaleSite», "+
					"    «etaleCovers», "+
					"    λU:prod(set(A), prod(set(A), set(A))). "+
					"        restrict_module(etale_rational_units(«separableField», U), «units»(U)), "+
					"    «pullback»)",
				By(
					coverage,
					rational,
					submodules,
					stable,
					local,
					At(
						site.SheafOfSubmodules,
						a.Term("int_ring"),
						a.Term("«etaleSite»"),
						a.Term("«etaleCovers»"),
						a.Term("etale_rational_units(«separableField»)"),
						a.Term("«pullback»"),
						a.Term("«units»"))))
			same := a.Have(
				"over every object that submodule is the module of units",
				"etale_units(«separableField») = "+
					"(λU:prod(set(A), prod(set(A), set(A))). "+
					"    restrict_module(etale_rational_units(«separableField», U), «units»(U)))",
				Funext(),
				Simp(
					Fwd(EtaleUnitsDef),
					Fwd(EtaleRationalUnitsDef),
					Fwd(tate_module.GroupIntegerModuleDef),
					Fwd(group.RestrictGroupDef),
					Fwd(field.FieldUnitsDef),
					Fwd(module_record.RestrictModuleDef)),
				Basic())
			a.Show(
				"the units are that sheaf",
				same.Rw(),
				By(subsheaf))
		}),
})}

// RootsOfUnityTorsion — The n-th roots of unity of an object are the n-torsion of its units as a module over the integers: the units that the integer n annihilates, with the operations of the units.
var RootsOfUnityTorsion = rootsOfUnityTorsionThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityTorsion",
	Key:  "prop_6aed299eda6d2635",
	Reading: "The integer n acts on a unit by its n-th power and the zero of the " +
		"module of units is the one of the field, so the units that n annihilates are " +
		"those with n-th power one. This is the one statement read off the definition of " +
		"the roots of unity; what else is proved of them is read off this and the units.",
	Build: family.Theorem("∀F:field_ops(A). ∀n:num. ∀U:prod(set(A), prod(set(A), set(A))). "+
		"    etale_roots_of_unity(F, n, U) = "+
		"    restrict_module(etale_units(F, U), "+
		"        {u:A | "+
		"            u ∈ etale_units(F, U).carrier ∧ "+
		"            etale_units(F, U).smul(int_of_num(n), u) = etale_units(F, U).zero})",
		func(a *Argument, F *Expr[FieldOps[A]], n *Expr[Nat], U *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]]) {
			a.Show(
				"a natural number acts on a unit by the power, and the zero of the units is one",
				Simp(
					Fwd(EtaleRootsOfUnityDef),
					Fwd(EtaleUnitsDef),
					Fwd(tate_module.GroupIntegerModuleDef),
					Fwd(group.RestrictGroupDef),
					Fwd(field.FieldUnitsDef),
					Fwd(module_record.RestrictModuleDef)),
				By(Normalized, int_embed.EmbedNonneg.At(n), int_embed.OfNumRetract.At(n)))
		}),
})}

// RootsOfUnitySheaf — The n-th roots of unity among the functions regular on the objects are a sheaf of abelian groups on the étale site of the geometric curve: they are the n-torsion of the sheaf of units.
var RootsOfUnitySheaf = rootsOfUnitySheafThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnitySheaf",
	Key:  "prop_6176ec209fb6f7a9",
	Reading: "n is any number: at n = 0 the roots of " +
		"unity are all the units, and at n = 1 only the one.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n:num.",
		Conclusion: "module_site_sheaf(int_ring, " +
			"    «etaleSite», " +
			"    «etaleCovers», " +
			"    etale_roots_of_unity(«separableField», n), " +
			"    «pullback»)",
		Abbrev: Abbrev{
			// The units of an object that the integer n annihilates, with the operations of the units.
			{Name: "torsion", Text: "λU:prod(set(A), prod(set(A), set(A))). " +
				"    restrict_module(etale_units(«separableField», U), " +
				"        {u:A | " +
				"            u ∈ etale_units(«separableField», U).carrier ∧ " +
				"            etale_units(«separableField», U).smul(int_of_num(n), u) = " +
				"            etale_units(«separableField», U).zero})"},
		},
	},
		func(
			a *Argument,
			x Fact,
			n *Expr[Nat],

		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M := curveX.Ambient
			coverage := a.Have(
				"the étale site of the curve is a coverage",
				"coverage(«etaleSite», «etaleCovers»)",
				By(M, curve_etale_site.CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
			units := a.Have(
				"the units are a sheaf",
				"module_site_sheaf(int_ring, "+
					"    «etaleSite», "+
					"    «etaleCovers», "+
					"    etale_units(«separableField»), "+
					"    «pullback»)",
				By(M, UnitsSheaf.Read(x)))
			torsion := a.Have(
				"the units that the integer n annihilates are a sheaf",
				"module_site_sheaf(int_ring, «etaleSite», «etaleCovers», «torsion», «pullback»)",
				By(
					coverage,
					units,
					At(
						site.ScalarTorsionSheaf,
						a.Term("int_ring"),
						a.Term("«etaleSite»"),
						a.Term("«etaleCovers»"),
						a.Term("etale_units(«separableField»)"),
						a.Term("«pullback»"),
						a.TermAs[Int]("int_of_num(n)")),
					int_real_lift.IntegerRingCarrierUniversal))
			roots := a.Have(
				"over every object they are the n-th roots of unity",
				"etale_roots_of_unity(«separableField», n) = «torsion»",
				Funext(),
				By(RootsOfUnityTorsion))
			a.Show(
				"the roots of unity are the torsion of the units",
				roots.Rw(),
				By(torsion))
		}),
})}

// DivisorsSheaf — The divisors are a sheaf of abelian groups on the étale site of the geometric curve.
var DivisorsSheaf = divisorsSheafThm{family.Add(registry.ProofEntry{
	Name: "DivisorsSheaf",
	Key:  "prop_925b512d77971ed3",
	Reading: "A divisor of an object is an integer function on its closed points, of " +
		"finite support and zero off them; it is pulled back along the map of closed points " +
		"of a morphism, with no multiplicity. A covering family is onto on closed points, " +
		"which separates divisors, and finite, which keeps a glued divisor of finite support.",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). "+
			"    module_site_sheaf(int_ring, "+
			"        «etaleSite», "+
			"        «etaleCovers», "+
			"        etale_divisors(«separableField»), "+
			"        «divisorPullback»)",
		func(
			a *Argument,
			curveFact Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
			M := curveX.Ambient
			etaleSite := a.Term("«etaleSite»")
			points := a.Term("etale_chart_points(«separableField»)")
			push := a.Term("etale_point_image⟨A:A⟩")
			pointModule := a.Term("λQ:prod(set(A), set(A)). regular_module(int_ring)")
			presheaf := a.Have(
				"the divisors are a presheaf of modules",
				"module_site_presheaf(int_ring, «etaleSite», etale_divisors(«separableField»), «divisorPullback»)",
				By(M, DivisorsPresheaf.Read(curveFact)))
			sets := a.Have(
				"their carriers are a presheaf of sets",
				"site_presheaf(«etaleSite», "+
					"    λU:prod(set(A), prod(set(A), set(A))). etale_divisors(«separableField», U).carrier, "+
					"    «divisorPullback»)",
				By(site.ModulePresheafSets.Read(presheaf)))
			copresheaf := a.Have(
				"closed points have images along morphisms",
				"site_copresheaf(«etaleSite», etale_chart_points(«separableField»), etale_point_image)",
				By(M, curve_etale_objects.DivisorPointsCopresheaf.Read(curveFact)))
			carrier := a.Have(
				"a divisor of an object is an integer function, zero "+
					"off its closed points and nonzero at finitely many",
				"∀U:prod(set(A), prod(set(A), set(A))). ∀s:(prod(set(A), set(A)) → int). "+
					"    s ∈ etale_divisors(«separableField», U).carrier ⇔ "+
					"    (∀P:prod(set(A), set(A)). P ∉ etale_chart_points(«separableField», U) ⇒ s(P) = &0) ∧ "+
					"    finite({P:prod(set(A), set(A)) | P ∈ etale_chart_points(«separableField», U) ∧ s(P) ≠ &0})",
				By(DivisorsCarrier))
			separated := a.Have(
				"two divisors with the same pullbacks to a covering family are equal",
				Statement{
					Binders: "∀U:prod(set(A), prod(set(A), set(A))). " +
						"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
						"∀x y:(prod(set(A), set(A)) → int).",
					Hypotheses: []string{
						"U ∈ «etaleSite».objects",
						"S ∈ «etaleCovers»(U)",
						"x ∈ etale_divisors(«separableField», U).carrier",
						"y ∈ etale_divisors(«separableField», U).carrier",
						"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
							"    f ∈ S ⇒ «divisorPullback»(f, x) = «divisorPullback»(f, y)",
					},
					Conclusion: "x = y",
				},
				Derive(func(b *Argument) {
					U := b.Fix("U")
					S := b.Fix("S")
					x := b.Fix("x")
					y := b.Fix("y")
					sections := b.Conjuncts(
						b.Assume(),
						"an object",
						"a covering family of it",
						"the first divisor",
						"the second divisor",
						"equal pullbacks")
					cover := b.Conjuncts(
						b.Unfolded(sections[1], curve_etale_objects.CurveEtaleCoverageDef),
						"a finite family",
						"of morphisms into the object",
						"onto on closed points")
					agreeOff := b.Have(
						"both are zero off the closed points of the object",
						"∀P:prod(set(A), set(A)). P ∉ etale_chart_points(«separableField», U) ⇒ x(P) = y(P)",
						By(sections[2], sections[3], carrier.At(U, x), carrier.At(U, y)))
					b.Show(
						"functions on the closed points are separated by a family that is onto on them",
						By(
							cover[2],
							agreeOff,
							sections[4],
							At(pointed_presheaf.PointedFunctionsSeparated, etaleSite, points, push, pointModule, U, S, x, y)))
				}))
			glue := a.Have(
				"a compatible family of divisors on a covering family glues to a divisor",
				Statement{
					Binders: "∀U:prod(set(A), prod(set(A), set(A))). " +
						"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
						"∀σ:(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A) → prod(set(A), set(A)) → int).",
					Hypotheses: []string{
						"U ∈ «etaleSite».objects",
						"S ∈ «etaleCovers»(U)",
						"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
							"    f ∈ S ⇒ σ(f) ∈ etale_divisors(«separableField», «etaleSite».source(f)).carrier",
						"∀f f' g g':morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
							"    f ∈ S ∧ " +
							"    f' ∈ S ∧ " +
							"    g ∈ «etaleSite».morphisms ∧ " +
							"    g' ∈ «etaleSite».morphisms ∧ " +
							"    «etaleSite».target(g) = «etaleSite».source(f) ∧ " +
							"    «etaleSite».target(g') = «etaleSite».source(f') ∧ " +
							"    «etaleSite».source(g) = «etaleSite».source(g') ∧ " +
							"    «etaleSite».compose(f, g) = «etaleSite».compose(f', g') ⇒ " +
							"    «divisorPullback»(g, σ(f)) = «divisorPullback»(g', σ(f'))",
					},
					Conclusion: "∃s:(prod(set(A), set(A)) → int). " +
						"    s ∈ etale_divisors(«separableField», U).carrier ∧ " +
						"    (∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
						"        f ∈ S ⇒ «divisorPullback»(f, s) = σ(f))",
				},
				Derive(func(b *Argument) {
					U := b.Fix("U")
					S := b.Fix("S")
					σ := b.Fix("σ")
					family := b.Conjuncts(
						b.Assume(),
						"an object",
						"a covering family of it",
						"a divisor of each source",
						"compatible on common refinements")
					cover := b.Conjuncts(
						b.Unfolded(family[1], curve_etale_objects.CurveEtaleCoverageDef),
						"a finite family",
						"of morphisms into the object",
						"onto on closed points")
					N, components := b.Obtain(
						"the pairs of closed points with one image lie over finitely many components",
						"∃N:set(prod(num, "+
							"            num → "+
							"            prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
							"                morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)))). "+
							"    finite(N) ∧ "+
							"    overlap_fibre_decomposition(«etaleSite», "+
							"        etale_chart_points(«separableField»), "+
							"        etale_point_image, "+
							"        S, "+
							"        1, "+
							"        N)",
						By(
							M,
							cover[0],
							cover[1],
							At(Read(curve_etale_site.OverlapComponents, curveFact), U, S, b.Term("1"))))
					decomposition := b.Conjuncts(
						components,
						"finitely many components",
						"the decomposition in degree one")[1]
					zeroOff := b.Have(
						"each divisor of the family is zero off the closed points of its source",
						Statement{
							Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
								"∀Q:prod(set(A), set(A)).",
							Hypotheses: []string{
								"f ∈ S",
								"Q ∉ etale_chart_points(«separableField», «etaleSite».source(f))",
							},
							Conclusion: "σ(f, Q) = &0",
						},
						Derive(func(c *Argument) {
							f := c.Fix("f")
							c.Fix("Q")
							member := c.Assume()
							c.Show(
								"a divisor is zero off the closed points",
								By(member, family[2].At(f), carrier.At(c.Term("«etaleSite».source(f)"), c.Term("σ(f)"))))
						}))
					supports := b.Have(
						"and nonzero at finitely many of them",
						Statement{
							Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
							Hypotheses: []string{"f ∈ S"},
							Conclusion: "finite({Q:prod(set(A), set(A)) | " +
								"        Q ∈ etale_chart_points(«separableField», «etaleSite».source(f)) ∧ σ(f, Q) ≠ &0})",
						},
						Derive(func(c *Argument) {
							f := c.Fix("f")
							member := c.Assume()
							c.Show(
								"a divisor has finite support",
								By(member, family[2].At(f), carrier.At(c.Term("«etaleSite».source(f)"), c.Term("σ(f)"))))
						}))
					s, glued := b.Obtain(
						"the family glues as a function on the closed points of the object",
						"∃s:(prod(set(A), set(A)) → int). "+
							"    (∀P:prod(set(A), set(A)). P ∉ etale_chart_points(«separableField», U) ⇒ s(P) = &0) ∧ "+
							"    (∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
							"        f ∈ S ⇒ «divisorPullback»(f, s) = σ(f)) ∧ "+
							"    (∀P:prod(set(A), set(A)). "+
							"        P ∈ etale_chart_points(«separableField», U) ⇒ "+
							"        ∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∃Q:prod(set(A), set(A)). "+
							"            f ∈ S ∧ "+
							"            Q ∈ etale_chart_points(«separableField», «etaleSite».source(f)) ∧ "+
							"            etale_point_image(f, Q) = P ∧ "+
							"            s(P) = σ(f, Q))",
						By(
							copresheaf,
							cover[1],
							cover[2],
							decomposition,
							zeroOff,
							family[3],
							At(pointed_presheaf.PointedFunctionsGlue, etaleSite, points, push, pointModule, U, S, σ, N)))
					parts := b.Conjuncts(
						glued,
						"zero off the closed points",
						"the given pullbacks",
						"each value is a value of a divisor of the family at a point above")
					finiteSupport := b.Have(
						"the glued function is nonzero at finitely many closed points",
						"finite({P:prod(set(A), set(A)) | P ∈ etale_chart_points(«separableField», U) ∧ s(P) ≠ &0})",
						Derive(func(c *Argument) {
							supportDef := c.Let(
								"T",
								c.Term("{P:prod(set(A), set(A)) | P ∈ etale_chart_points(«separableField», U) ∧ s(P) ≠ &0}"))
							supportsDef := c.Let(
								"W",
								c.Term("λf:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
									"    {Q:prod(set(A), set(A)) | "+
									"        Q ∈ etale_chart_points(«separableField», «etaleSite».source(f)) ∧ σ(f, Q) ≠ &0}"))
							covered := c.Have(
								"its support lies in the images of the supports of the family",
								Statement{
									Binders:    "∀P:prod(set(A), set(A)).",
									Hypotheses: []string{"P ∈ T"},
									Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
										"∃Q:prod(set(A), set(A)). " +
										"    f ∈ S ∧ Q ∈ W(f) ∧ etale_point_image(f, Q) = P",
								},
								BySets(supportDef, supportsDef, parts[2]))
							c.Show(
								"finitely many finite supports cover it",
								By(
									cover[0],
									supports,
									covered,
									At(finite_set.FiniteCoverByImages, S, c.Term("W"), push, c.Term("T"))))
						}))
					b.Show(
						"the glued function is a divisor with the given pullbacks",
						Witness(s),
						By(finiteSupport, parts[0], parts[1], carrier.At(U, s)))
				}))
			a.Show(
				"a presheaf of modules whose sections are separated and glue",
				Unfold(site.ModuleSiteSheafDef),
				Unfold(site.SiteSheafDef),
				By(presheaf, sets, separated, glue))
		}),
})}

// MultiplicativeSheaves — The units, the n-th roots of unity, the units of the function field and the divisors are sheaves of abelian groups on the étale site of the geometric curve.
var MultiplicativeSheaves = multiplicativeSheavesThm{family.Add(registry.ProofEntry{
	Name: "MultiplicativeSheaves",
	Key:  "prop_db2da15ffcf63f33",
	Reading: "The restriction of a sheaf of functions is the map of functions of the morphism, " +
		"zero off the function field of its target; the restriction of divisors is the pullback along " +
		"the map of closed points, with no multiplicities. n is any number: at n = 0 the roots of " +
		"unity are all the units. The rational units are a sheaf although they depend only on the " +
		"function field: the covering families are finite and not empty, an object having closed points.",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). ∀n:num. "+
			"    module_site_sheaf(int_ring, "+
			"        «etaleSite», "+
			"        «etaleCovers», "+
			"        etale_units(«separableField»), "+
			"        «pullback») ∧ "+
			"    module_site_sheaf(int_ring, "+
			"        «etaleSite», "+
			"        «etaleCovers», "+
			"        etale_roots_of_unity(«separableField», n), "+
			"        «pullback») ∧ "+
			"    module_site_sheaf(int_ring, "+
			"        «etaleSite», "+
			"        «etaleCovers», "+
			"        etale_rational_units(«separableField»), "+
			"        «pullback») ∧ "+
			"    module_site_sheaf(int_ring, "+
			"        «etaleSite», "+
			"        «etaleCovers», "+
			"        etale_divisors(«separableField»), "+
			"        «divisorPullback»)",
		func(
			a *Argument,
			x Fact,
			n *Expr[Nat],

		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M := curveX.Ambient
			a.Show(
				"each of the four is a sheaf of modules over the integers",
				By(
					M,
					UnitsSheaf.Read(x),
					RootsOfUnitySheaf.Read(x).At(n),
					RationalUnitsSheaf.Read(x),
					DivisorsSheaf.Read(x)))
		}),
})}
