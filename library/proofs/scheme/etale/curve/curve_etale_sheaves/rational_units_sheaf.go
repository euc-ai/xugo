package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RationalUnitsPresheaf — The nonzero functions of the function fields are a presheaf of modules over the integers on the étale site of the geometric curve: over an object they are the multiplicative group of a field, and the map of functions of a morphism is a homomorphism of these groups, the identity for an identity and the composite of the maps for a composite.
var RationalUnitsPresheaf = rationalUnitsPresheafThm{family.Add(registry.ProofEntry{
	Name: "RationalUnitsPresheaf",
	Key:  "prop_ce4c24d4d633e679",
	Reading: "The module over an object is the multiplicative group of its function " +
		"field read as a module over the integers, an integer acting by the power; the " +
		"restriction along a morphism is its map of functions. No covering family is read.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "module_site_presheaf(int_ring, " +
			"    «etaleSite», " +
			"    etale_rational_units(«separableField»), " +
			"    «pullback»)",
		Abbrev: Abbrev{
			// The nonzero functions of an object, as a group under the product of the ambient field.
			{Name: "nonzero", Text: "λU:prod(set(A), prod(set(A), set(A))). " +
				"    restrict_group(field_units(«separableField»), " +
				"        etale_chart_field(«separableField», U) ∖ {«separableField».zero})"},
		},
	},
		func(
			a *Argument,
			curveFact Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
			M := curveX.Ambient
			ambient := a.TermAs[FieldOps[A]]("«separableField»")
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			coverage := a.Have(
				"the étale site of the curve is a coverage",
				"coverage(«etaleSite», «etaleCovers»)",
				By(M, curve_etale_site.CurveEtaleSite.Read(curveFact), cech_complex.DecomposableCoverageDef))
			cat := a.Conjuncts(
				a.Unfolded(coverage, site.CoverageDef),
				"the category",
				"covering arrows",
				"identities",
				"pullbacks",
				"composite coverings")[0]
			groups := a.Have(
				"over every object the nonzero functions are an abelian group under the product",
				"∀U:prod(set(A), prod(set(A), set(A))). U ∈ «etaleSite».objects ⇒ abelian_group_on(«nonzero»(U))",
				Derive(func(b *Argument) {
					U := b.FixAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("U")
					object := b.Assume()
					above := b.Conjuncts(
						GroupPremises(object, curve_etale_objects.ObjectFunctionField.Read(curveFact).At(U)),
						"the ambient field is a field",
						"a pair of charts over the base",
						"the function field is a subfield")
					functionField := b.Have(
						"the function field is a field",
						"field_on(restrict_field(«separableField», etale_chart_field(«separableField», U)))",
						By(
							above[0],
							above[2],
							field.SubfieldFieldOn.At(ambient, b.TermAs[Set[A]]("etale_chart_field(«separableField», U)"))))
					units := b.Have(
						"the nonzero members of a field are an abelian group",
						"abelian_group_on( "+
							"    field_units(restrict_field(«separableField», etale_chart_field(«separableField», U))))",
						By(field.FieldUnitsAbelianGroupOn.Read(functionField)))
					b.Show(
						"that group is the nonzero functions under the product of the ambient field",
						Simp(Fwd(group.RestrictGroupDef), Fwd(field.FieldUnitsDef), Fwd(field.RestrictFieldDef)),
						units.Simp(Fwd(field.FieldUnitsDef), Fwd(field.RestrictFieldDef)),
						By(units))
				}))
			keeps := a.Have(
				"a map of functions carries a nonzero function to a nonzero function",
				Statement{
					Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀x:A.",
					Hypotheses: []string{
						"f ∈ «etaleSite».morphisms",
						"x ∈ etale_chart_field(«separableField», f.target)",
						"x ≠ X.ambient.zero",
					},
					Conclusion: "f.map(x) ∈ etale_chart_field(«separableField», f.source) ∧ f.map(x) ≠ X.ambient.zero",
				},
				Derive(func(b *Argument) {
					b.Fix("f")
					x := b.FixAs[A]("x")
					function := b.Assume()
					target := b.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("f.target")
					arrow := b.Have(
						"a morphism between two objects, with its map of functions",
						"f.source ∈ «etaleSite».objects ∧ "+
							"f.target ∈ «etaleSite».objects ∧ "+
							"etale_chart_embedding(«separableField», "+
							"    «geometricChart0», "+
							"    «geometricChart1», "+
							"    f.source, "+
							"    f.target, "+
							"    f.map)",
						BySets(function))
					above := b.Conjuncts(
						GroupPremises(arrow, curve_etale_objects.ObjectFunctionField.Read(curveFact).At(target)),
						"the ambient field is a field",
						"a pair of charts over the base",
						"the function field is a subfield")
					b.Show(
						"a ring homomorphism from a field keeps nonzero members",
						By(
							function,
							arrow,
							above[0],
							above[2],
							At(
								curve_etale_objects.FunctionMapKeepsInverses,
								ambient,
								chart0,
								chart1,
								b.Term("f.source"),
								target,
								b.Term("f.map"),
								x),
							field.RestrictFieldDef))
				}))
			a.Show(
				"the integers, a presheaf of sets, a module over every object and linear restrictions",
				Unfold(site.ModuleSitePresheafDef),
				SplitConjAll(
					Case(
						"the integers are a commutative ring",
						By(int_real_lift.CommRingOn)),
					Case(
						"the nonzero functions are a presheaf of sets under the maps of functions",
						Unfold(site.SitePresheafDef),
						SplitConjAll(
							Case(
								"the site is a category",
								By(cat)),
							Case(
								"a map of functions keeps nonzero functions",
								Derive(func(b *Argument) {
									f := b.Fix("f")
									s := b.FixAs[A]("s")
									section := b.Assume()
									b.Show(
										"a nonzero function of the target goes to one of the source",
										BySets(section, keeps.At(f, s)))
								})),
							Case(
								"the map of an identity is the identity on the function field",
								Derive(func(b *Argument) {
									b.Fix("U")
									b.Fix("s")
									section := b.Assume()
									b.Show(
										"the identity of the field, cut off outside it",
										BySets(section, functions.NormalizeOnDef))
								})),
							Case(
								"the map of a composite is the composite of the maps",
								Derive(func(b *Argument) {
									b.Fix("f")
									b.Fix("g")
									b.Fix("s")
									b.Assume()
									b.Show(
										"the composite applies the map of the second morphism first",
										Simp(Fwd(functions.ComposeApply)),
										Refl())
								})))),
					Case(
						"the group of nonzero functions is a module over the integers",
						Derive(func(b *Argument) {
							U := b.FixAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("U")
							object := b.Assume()
							abelian := b.Have(
								"the nonzero functions of the object are an abelian group",
								"abelian_group_on(«nonzero»(U))",
								BySets(object, groups.At(U)))
							b.Show(
								"an abelian group is a module over the integers, an integer acting by the power",
								Simp(Fwd(EtaleRationalUnitsDef)),
								By(tate_module.GroupIntegerModuleOn.Read(abelian)))
						})),
					Case(
						"the map of functions of a morphism is linear",
						Derive(func(b *Argument) {
							f := b.Fix("f")
							morphism := b.Assume()
							source := b.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("f.source")
							target := b.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("f.target")
							arrow := b.Have(
								"a morphism between two objects, with its map of functions",
								"f.source ∈ «etaleSite».objects ∧ "+
									"f.target ∈ «etaleSite».objects ∧ "+
									"etale_chart_embedding(«separableField», "+
									"    «geometricChart0», "+
									"    «geometricChart1», "+
									"    f.source, "+
									"    f.target, "+
									"    f.map)",
								BySets(morphism))
							abelian := b.Have(
								"the nonzero functions of its two ends are abelian groups",
								"abelian_group_on(«nonzero»(f.target)) ∧ abelian_group_on(«nonzero»(f.source))",
								By(arrow, groups.At(target), groups.At(source)))
							ringMap := b.Unfolded(
								b.Unfolded(arrow, curve_etale_objects.EtaleChartEmbeddingDef),
								ring_homomorphism.RingHomomorphism)
							products := b.Have(
								"the map of functions keeps products",
								Statement{
									Binders: "∀x y:A.",
									Hypotheses: []string{
										"x ∈ etale_chart_field(«separableField», f.target)",
										"y ∈ etale_chart_field(«separableField», f.target)",
									},
									Conclusion: "f.map(x * y) = f.map(x) * f.map(y)",
								},
								BySets(ringMap))
							nonzeroImages := b.Have(
								"and nonzero functions",
								Statement{
									Binders: "∀x:A.",
									Hypotheses: []string{
										"x ∈ etale_chart_field(«separableField», f.target)",
										"x ≠ X.ambient.zero",
									},
									Conclusion: "f.map(x) ∈ etale_chart_field(«separableField», f.source) ∧ f.map(x) ≠ X.ambient.zero",
								},
								BySets(morphism, keeps.At(f)))
							homomorphism := b.Have(
								"the map of functions is a homomorphism of the groups of nonzero functions",
								"group_homomorphism(«nonzero»(f.target), «nonzero»(f.source), f.map)",
								Simp(Fwd(group_homomorphism.GroupHomomorphism)),
								BySets(
									abelian,
									products,
									nonzeroImages,
									abelian_group.AbelianGroupOn,
									group.RestrictGroupDef,
									field.FieldUnitsDef,
									field.RestrictFieldDef))
							b.Show(
								"a homomorphism of abelian groups is linear over the integers",
								Simp(Fwd(EtaleRationalUnitsDef)),
								By(
									homomorphism,
									abelian,
									tate_module.GroupIntegerModuleHom.At(
										b.TermAs[group.GroupOps[A]]("«nonzero»(f.target)"),
										b.TermAs[group.GroupOps[A]]("«nonzero»(f.source)"),
										b.TermAs[Fun[A, A]]("f.map"))))
						}))))
		}),
})}

// FunctionsSeparated — Two functions of an object of the étale site of the geometric curve with the same images under the members of a covering family are equal: the family has a member, and its map of functions is injective.
var FunctionsSeparated = functionsSeparatedThm{family.Add(registry.ProofEntry{
	Name: "FunctionsSeparated",
	Key:  "prop_e06cc4ef17d7fe24",
	Reading: "This is the separation clause of a sheaf of sets for the " +
		"function fields with the maps of functions. One member of the family " +
		"is enough; the family has one because an object has closed points.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀x y:A.",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"S ∈ «etaleCovers»(U)",
			"x ∈ etale_chart_field(«separableField», U)",
			"y ∈ etale_chart_field(«separableField», U)",
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). f ∈ S ⇒ f.map(x) = f.map(y)",
		},
		Conclusion: "x = y",
	},
		func(
			a *Argument,
			curveFact Fact,
			U *Expr[Prod[Set[A], Prod[Set[A], Set[A]]]],
			S Term,
			x, y *Expr[A],
			given Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
			M := curveX.Ambient
			ambient := a.TermAs[FieldOps[A]]("«separableField»")
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			facts := a.Conjuncts(
				given,
				"an object of the site",
				"a covering family of it",
				"a function of it",
				"a second function of it",
				"with the same image under every member")
			f, member := a.Obtain(
				"the covering family has a member",
				"∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
					"    f ∈ S ∧ f ∈ «etaleSite».morphisms ∧ f.target = U",
				By(M, facts[0], facts[1], At(Read(curve_etale_objects.CoveringFamilyNonempty, curveFact), U, S)))
			embedding := a.Have(
				"a morphism into the object, with its map of functions",
				"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», f.source, U, f.map)",
				BySets(member))
			site := a.Conjuncts(
				GroupPremises(facts[0], curve_etale_objects.ObjectFunctionField.Read(curveFact).At(U)),
				"the ambient field is a field",
				"a pair of charts over the base",
				"the function field is a subfield")
			injective := a.Have(
				"the map of functions is injective on the function field of the object",
				"injective_on(etale_chart_field(«separableField», U), f.map)",
				By(
					embedding,
					site[0],
					site[2],
					At(
						curve_etale_objects.FunctionMapInjective,
						ambient,
						chart0,
						chart1,
						a.Term("f.source"),
						U,
						a.Term("f.map"))))
			a.Show(
				"two functions with one image under it are equal",
				BySets(injective, facts[2], facts[3], member, facts[4].At(f), functions.InjectiveOnDef))
		}),
})}

// FunctionsGlue — A compatible family of functions on a covering family of an object of the étale site of the geometric curve comes from one function of the object: read on the étale site of the geometric function field through a choice of members over the arrows of the image family, the family is compatible there, where the fields are a sheaf of sets; the function so glued restricts to each member's function, since two members with one arrow have one function.
var FunctionsGlue = functionsGlueThm{family.Add(registry.ProofEntry{
	Name: "FunctionsGlue",
	Key:  "prop_d20f1602ef42b8a8",
	Reading: "This is the gluing clause of a sheaf of sets for the function fields " +
		"with the maps of functions, on one covering family; the compatibility is the " +
		"site's, on every pair of morphisms from one object with one composite. Nothing " +
		"is asked of σ off the family. A covering family is not empty, an object having " +
		"closed points, which the gluing needs: on the empty family every σ is compatible.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀σ:(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A) → A).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"S ∈ «etaleCovers»(U)",
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
				"    f ∈ S ⇒ σ(f) ∈ etale_chart_field(«separableField», «etaleSite».source(f))",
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
			"    s ∈ etale_chart_field(«separableField», U) ∧ " +
			"    (∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"        f ∈ S ⇒ «pullback»(f, s) = σ(f))",
	}, func(
		a *Argument,
		curveFact Fact,
		U *Expr[siteObject],
		S *Expr[Set[siteArrow]],
		σ *Arrow[siteArrow, A],
		object, covering, sections, compatible Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
		M := curveX.Ambient
		base := a.TermAs[Set[A]]("«geometricField»")
		functionField := a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
		images := a.TermAs[Set[fieldArrow]]("image(«generic».map, S)")
		cover := a.Conjuncts(
			a.Unfolded(covering, curve_etale_objects.CurveEtaleCoverageDef),
			"a finite family",
			"of morphisms into the object",
			"onto on closed points")
		generic := a.Conjuncts(
			a.Have(
				"the generic fibre is a functor to the field's site, under "+
					"which S becomes a covering family of the function field of U",
				"functor(«etaleSite», «fieldSite», «generic») ∧ "+
					"image(«generic».map, S) ∈ "+
					"field_etale_coverage(X.ambient, «geometricField», etale_chart_field(«separableField», U))",
				By(
					object,
					covering,
					curve_etale_site.EtaleGenericFibreDef,
					At(Read(curve_etale_site.GenericFibreCovers, curveFact), U, S))),
			"the generic fibre is a functor",
			"the image family covers the function field of U")
		functor := a.Conjuncts(
			a.Unfolded(generic[0], category.FunctorDef),
			"the étale site is a category",
			"so is the field's site",
			"objects go to objects",
			"morphisms go to morphisms",
			"identities go to identities",
			"composites go to composites")
		sheaf := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"the fields of the field's site are a sheaf of sets",
					"site_sheaf(«fieldSite», "+
						"    field_etale_coverage(X.ambient, «geometricField»), "+
						"    λE:set(A). E, "+
						"    λh:morphism_triple(set(A), A → A). h.map)",
					By(
						curveX.Closed,
						geometric_curve.GeometricCurveNormal.Read(curveFact),
						At(Read(field_etale_site.FieldStructureSheaf, M), base))),
				site.SiteSheafDef),
			"a presheaf",
			"separated",
			"its compatible families glue")
		oneValue := a.Have(
			"two members with one image under the generic fibre have one function",
			Statement{
				Binders: "∀f f':morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
				Hypotheses: []string{
					"f ∈ S",
					"f' ∈ S",
					"«generic».map(f) = «generic».map(f')",
				},
				Conclusion: "σ(f) = σ(f')",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[siteArrow]("f")
				fPrime := b.FixAs[siteArrow]("f'")
				given := b.Conjuncts(
					b.Assume(),
					"f is a member",
					"so is f'",
					"with one image")
				sourceField := b.TermAs[Set[A]]("etale_chart_field(«separableField», f.source)")
				identity := b.TermAs[fieldArrow](
					"«fieldSite».identity(etale_chart_field(«separableField», f.source))")
				inSite := b.Have(
					"the function field of the source of f is an object of the field's site",
					"etale_chart_field(«separableField», f.source) ∈ «fieldSite».objects",
					By(
						given[0],
						cover[1].At(f),
						functor[2].At(b.TermAs[siteObject]("f.source")),
						curve_etale_site.EtaleGenericFibreDef))
				arrow := b.Have(
					"its identity is a morphism of the field's site",
					"«fieldSite».identity(etale_chart_field(«separableField», f.source)) ∈ «fieldSite».morphisms ∧ "+
						"«fieldSite».target(«fieldSite».identity(etale_chart_field(«separableField», f.source))) = "+
						"etale_chart_field(«separableField», f.source)",
					By(inSite, category.IdentityMorphism.Read(functor[1]).AsFact().At(sourceField)))
				sameSource := b.Have(
					"f and f' have sources with one function field",
					"etale_chart_field(«separableField», f'.source) = etale_chart_field(«separableField», f.source)",
					Derive(func(c *Argument) {
						images := c.Conjuncts(
							c.Simplified(
								given[2],
								Fwd(curve_etale_site.EtaleGenericFibreDef),
								Fwd(field_etale_site.FieldEtaleMorphismDef),
								Fwd(category.MorphismTripleData.Inj)),
							"the two images have one source",
							"one target",
							"and one map")
						c.Show(
							"the source of an image is the function field of the member's source",
							By(images[0]))
					}))
				image := b.TermAs[fieldArrow]("«generic».map(f)")
				target := b.Have(
					"the identity arrives at the source of the image of f",
					"«fieldSite».target(«fieldSite».identity(etale_chart_field(«separableField», f.source))) = "+
						"«fieldSite».source(«generic».map(f))",
					By(arrow, curve_etale_site.EtaleGenericFibreDef, field_etale_site.FieldEtaleMorphismDef))
				values := b.Have(
					"the family is compatible along the identity of that field",
					"«fieldSite».identity(etale_chart_field(«separableField», f.source)).map(σ(f)) = "+
						"«fieldSite».identity(etale_chart_field(«separableField», f.source)).map(σ(f'))",
					By(
						covering,
						sections,
						compatible,
						given[0],
						given[1],
						given[2],
						arrow,
						target,
						At(
							Read(functionsCompatibleOnFieldSite, curveFact),
							U,
							S,
							σ,
							f,
							fPrime,
							image,
							image,
							identity,
							identity)))
				junk := b.TermAs[A]("junk")
				same := b.TermAs[Fun[A, A]]("λx:A. x")
				b.Show(
					"the identity of the field fixes both functions",
					By(
						values,
						given[0],
						given[1],
						sameSource,
						sections.At(f),
						sections.At(fPrime),
						functions.NormalizeOnIn.At(sourceField, junk, same, b.TermAs[A]("σ(f)")),
						functions.NormalizeOnIn.At(sourceField, junk, same, b.TermAs[A]("σ(f')"))))
			}))
		members := a.Have(
			"every arrow of the image family is the image of a member",
			Statement{
				Binders:    "∀φ:morphism_triple(set(A), A → A).",
				Hypotheses: []string{"φ ∈ image(«generic».map, S)"},
				Conclusion: "∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
					"    f ∈ S ∧ «generic».map(f) = φ",
			},
			BySets())
		_, choice := a.ObtainAs[Fun[fieldArrow, siteArrow]](
			"choose a member over each arrow of the image family",
			"∃c:(morphism_triple(set(A), A → A) → "+
				"        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). "+
				"∀φ:morphism_triple(set(A), A → A). "+
				"    φ ∈ image(«generic».map, S) ⇒ c(φ) ∈ S ∧ «generic».map(c(φ)) = φ",
			By(members))
		chosen := a.Have(
			"the chosen function over an arrow lies in its source",
			"∀φ:morphism_triple(set(A), A → A). φ ∈ image(«generic».map, S) ⇒ σ(c(φ)) ∈ «fieldSite».source(φ)",
			Derive(func(b *Argument) {
				φ := b.FixAs[fieldArrow]("φ")
				arrow := b.Assume()
				over := b.Conjuncts(
					GroupPremises(arrow, choice.At(φ)),
					"the chosen member is in S",
					"over φ")
				image := b.Simplified(
					over[1],
					Fwd(curve_etale_site.EtaleGenericFibreDef),
					Fwd(field_etale_site.FieldEtaleMorphismDef))
				source := b.Have(
					"the source of φ is the function field of the source of the chosen member",
					"«fieldSite».source(φ) = etale_chart_field(«separableField», c(φ).source)",
					Simp(Fwd(field_etale_site.FieldEtaleSiteDef)),
					By(
						Normalized,
						image,
						category.TripleSourceDef.At(
							b.TermAs[Set[A]]("etale_chart_field(«separableField», c(φ).source)"),
							b.TermAs[Set[A]]("etale_chart_field(«separableField», c(φ).target)"),
							b.TermAs[Fun[A, A]](
								"normalize_on(etale_chart_field(«separableField», c(φ).target), junk, c(φ).map)"))))
				b.Show(
					"the function of the chosen member lies in the function field of its source",
					By(
						source,
						over[0],
						sections.At(b.TermAs[siteArrow]("c(φ)")),
						curve_etale_objects.EtaleCategoryOperations))
			}))
		compatibleOnField := a.Have(
			"the chosen functions are compatible on the field's site",
			Statement{
				Binders: "∀φ φ' h h':morphism_triple(set(A), A → A).",
				Hypotheses: []string{
					"φ ∈ image(«generic».map, S)",
					"φ' ∈ image(«generic».map, S)",
					"h ∈ «fieldSite».morphisms",
					"h' ∈ «fieldSite».morphisms",
					"«fieldSite».target(h) = «fieldSite».source(φ)",
					"«fieldSite».target(h') = «fieldSite».source(φ')",
					"«fieldSite».source(h) = «fieldSite».source(h')",
					"«fieldSite».compose(φ, h) = «fieldSite».compose(φ', h')",
				},
				Conclusion: "h.map(σ(c(φ))) = h'.map(σ(c(φ')))",
			},
			Derive(func(b *Argument) {
				φ := b.FixAs[fieldArrow]("φ")
				φPrime := b.FixAs[fieldArrow]("φ'")
				h := b.FixAs[fieldArrow]("h")
				hPrime := b.FixAs[fieldArrow]("h'")
				given := b.Conjuncts(
					b.Assume(),
					"φ is an arrow of the image family",
					"so is φ'",
					"h is a morphism of the field's site",
					"so is h'",
					"into the source of φ",
					"h' into the source of φ'",
					"from one object",
					"with one composite")
				over := b.Conjuncts(
					GroupPremises(given[0], choice.At(φ)),
					"the member over φ is in S",
					"over φ")
				overPrime := b.Conjuncts(
					GroupPremises(given[1], choice.At(φPrime)),
					"the member over φ' is in S",
					"over φ'")
				b.Show(
					"the family read on the field's site is compatible",
					By(
						covering,
						sections,
						compatible,
						over[0],
						overPrime[0],
						over[1],
						overPrime[1],
						given[2],
						given[3],
						given[4],
						given[5],
						given[7],
						At(
							Read(functionsCompatibleOnFieldSite, curveFact),
							U,
							S,
							σ,
							b.TermAs[siteArrow]("c(φ)"),
							b.TermAs[siteArrow]("c(φ')"),
							φ,
							φPrime,
							h,
							hPrime)))
			}))
		s, glued := a.ObtainAs[A](
			"the chosen functions glue to a function of U",
			"∃s:A. "+
				"    s ∈ etale_chart_field(«separableField», U) ∧ "+
				"    (∀φ:morphism_triple(set(A), A → A). φ ∈ image(«generic».map, S) ⇒ φ.map(s) = σ(c(φ)))",
			By(
				object,
				functor[2].At(U),
				curve_etale_site.EtaleGenericFibreDef,
				generic[1],
				chosen,
				compatibleOnField,
				sheaf[2].At(
					functionField,
					images,
					a.TermAs[Fun[fieldArrow, A]]("λφ:morphism_triple(set(A), A → A). σ(c(φ))"))))
		function := a.Conjuncts(
			glued,
			"s is a function of U",
			"it restricts to the chosen functions")
		restricts := a.Have(
			"s restricts along each member to its function",
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). f ∈ S ⇒ f.map(s) = σ(f)",
			Derive(func(b *Argument) {
				f := b.FixAs[siteArrow]("f")
				member := b.Assume()
				φ := b.TermAs[fieldArrow]("«generic».map(f)")
				inImage := b.Have(
					"the image of f is an arrow of the image family",
					"«generic».map(f) ∈ image(«generic».map, S)",
					BySets(member))
				over := b.Conjuncts(
					GroupPremises(inImage, choice.At(φ)),
					"the member chosen over it is in S",
					"with the image of f")
				into := b.Have(
					"f is a morphism into U",
					"f ∈ «etaleSite».morphisms ∧ f.target = U",
					BySets(member, cover[1].At(f)))
				alongImage := b.Have(
					"along the image of f, s restricts as along f",
					"«generic».map(f).map(s) = f.map(s)",
					Simp(Fwd(curve_etale_site.EtaleGenericFibreDef), Fwd(field_etale_site.FieldEtaleMorphismDef)),
					By(into, function[0], functions.NormalizeOnIn))
				b.Show(
					"along f, s restricts as along its image, to the function of the chosen member, which is that of f",
					By(
						alongImage,
						inImage,
						function[1].At(φ),
						member,
						over[0],
						over[1],
						oneValue.At(f, b.TermAs[siteArrow]("c(«generic».map(f))"))))
			}))
		a.Take(s)
		a.Show(
			"s is the function the family glues to",
			By(function[0], restricts))
	}),
})}
