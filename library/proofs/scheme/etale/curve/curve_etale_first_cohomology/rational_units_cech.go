// rational_units_cech.go — the Čech cohomology of the rational units on a
// covering family of the curve's site, read on the étale site of the
// geometric function field through the generic fibre.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RationalUnitsCechExact — where the units on the étale site of the geometric
// function field have no Čech cohomology in degree n on any covering family,
// the rational units on the étale site of the geometric curve have none in
// degree n on any covering family either. The generic fibre carries a
// covering family S of an object U to one of the function field of U with the
// same Čech cohomology of the units (GenericFibreCovers); over every object
// the rational units are the units of its function field, and the map of a
// morphism and that of its generic fibre agree on them, so the identity
// identifies the two presheaves and carries exactness across
// (CechExactTransport).
var RationalUnitsCechExact = rationalUnitsCechExactThm{family.Add(registry.ProofEntry{
	Name: "RationalUnitsCechExact",
	Key:  "prop_f814667a0ec0f9a5",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀n:num. " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)).",
		Hypotheses: []string{
			"∀V:set(A). ∀T:set(morphism_triple(set(A), A → A)). " +
				"    V ∈ «fieldSite».objects ∧ T ∈ field_etale_coverage(X.ambient, «geometricField», V) ⇒ " +
				"    cocycles(«fieldCech»(T), n) = coboundaries(«fieldCech»(T), n)",
			"U ∈ «etaleSite».objects",
			"S ∈ «etaleCovers»(U)",
		},
		Conclusion: "cocycles(«rationalCech»(S), n) = coboundaries(«rationalCech»(S), n)",
		Abbrev: Abbrev{
			// The units of the function fields read through the generic fibre.
			{Name: "pulledBack", Text: "λW:prod(set(A), prod(set(A), set(A))). " +
				"    «fieldUnits»(etale_chart_field(«separableField», W))"},
			{Name: "pulledRestriction", Text: "λf:morphism_triple(prod(set(A), prod(set(A), set(A))), " +
				"        A → A). " +
				"    «fieldRestriction»(«generic».map(f))"},
			{Name: "curveCech", Text: "λS:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
				"    site_cech_complex(int_ring, «etaleSite», «pulledBack», «pulledRestriction», S)"},
		},
	}, func(
		a *Argument,
		x Fact,
		n *Expr[Nat],
		U *Expr[siteObject],
		S *Expr[Set[siteArrow]],
		fieldExactness, object, covers Fact,
	) {
		type chart = siteObject
		type chartArrow = siteArrow
		type fieldArrow = MorphismTriple[Set[A], Fun[A, A]]
		type fieldOverlap = Prod[Nat, Fun[Nat, Prod[fieldArrow, fieldArrow]]]
		type chartOverlap = Prod[Nat, Fun[Nat, Prod[chartArrow, chartArrow]]]
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M := curveX.Ambient
		geometricField := a.TermAs[Set[A]]("«geometricField»")
		intRing := a.TermAs[RingOps[Int]]("int_ring")
		etaleSite := a.TermAs[category.CategoryOps[chart, chartArrow]]("«etaleSite»")
		fieldSite := a.TermAs[category.CategoryOps[Set[A], fieldArrow]]("«fieldSite»")
		fieldCovers := a.TermAs[Fun2[Set[A], Set[fieldArrow], Bool]](
			"field_etale_coverage(X.ambient, «geometricField»)")
		etaleCovers := a.TermAs[Fun2[chart, Set[chartArrow], Bool]]("«etaleCovers»")
		generic := a.TermAs[category.FunctorOps[chart, chartArrow, Set[A], fieldArrow]]("«generic»")
		fieldUnits := a.TermAs[Fun[Set[A], ModuleOps[Int, A]]]("«fieldUnits»")
		fieldRestriction := a.TermAs[Fun2[fieldArrow, A, A]]("«fieldRestriction»")
		rationalUnits := a.TermAs[Fun[chart, ModuleOps[Int, A]]]("etale_rational_units(«separableField»)")
		pullback := a.TermAs[Fun2[chartArrow, A, A]]("«pullback»")
		pulledBack := a.TermAs[Fun[chart, ModuleOps[Int, A]]]("«pulledBack»")
		pulledRestriction := a.TermAs[Fun2[chartArrow, A, A]]("«pulledRestriction»")
		identity := a.TermAs[Fun2[chart, A, A]]("λW:prod(set(A), prod(set(A), set(A))). λu:A. u")
		normal := a.Conjuncts(
			geometric_curve.GeometricCurveNormal.Read(x),
			"the geometric function field is a subfield of M",
			"it is a curve over the line of the coordinate, over the algebraic constants",
			"its first chart is integrally closed",
			"so is its second",
			"its genus is the curve's")
		fieldPresheaf := a.Have(
			"and a presheaf of modules there",
			"module_site_presheaf(int_ring, «fieldSite», «fieldUnits», «fieldRestriction»)",
			By(
				curveX.Closed,
				normal[0],
				site.ModuleSiteSheafDef,
				field_etale_cohomology.FieldUnitsSheaf.Read(M).At(geometricField)))
		fieldCoverage := a.Have(
			"the families of the field's site are a coverage",
			"coverage(«fieldSite», field_etale_coverage(X.ambient, «geometricField»))",
			By(
				curveX.Closed,
				normal[0],
				field_etale_site.FieldEtaleSite.Read(M).At(geometricField),
				cech_complex.DecomposableCoverageDef))
		curveCoverage := a.Have(
			"and so are those of the curve's site",
			"coverage(«etaleSite», «etaleCovers»)",
			By(curve_etale_site.CurveEtaleSite.Read(x), cech_complex.DecomposableCoverageDef))
		rationalPresheaf := curve_etale_sheaves.RationalUnitsPresheaf.Read(x)
		sameUnits := a.Have(
			"over each object the rational units are the units of its function field",
			"∀W:prod(set(A), prod(set(A), set(A))). "+
				"    etale_rational_units(«separableField», W) = «pulledBack»(W)",
			Simp(
				Fwd(curve_etale_sheaves.EtaleRationalUnitsDef),
				Fwd(field.RestrictFieldUnits),
				Fwd(field.FieldUnitsDef),
				Fwd(field.RestrictFieldDef)),
			Basic())
		identityIsomorphism := a.Have(
			"so the identity is an isomorphism of the rational "+
				"units with the units read through the generic fibre",
			"site_sheaf_isomorphism(int_ring, "+
				"    «etaleSite», "+
				"    etale_rational_units(«separableField»), "+
				"    «pullback», "+
				"    «pulledBack», "+
				"    «pulledRestriction», "+
				"    λW:prod(set(A), prod(set(A), set(A))). λu:A. u)",
			Unfold(site.SiteSheafIsomorphismDef),
			Unfold(site.SiteSheafMapDef),
			Derive(func(b *Argument) {
				identities := b.Have(
					"over each object the identity is an isomorphism of the units of its function field",
					Statement{
						Binders:    "∀W:prod(set(A), prod(set(A), set(A))).",
						Hypotheses: []string{"W ∈ «etaleSite».objects"},
						Conclusion: "module_isomorphism(int_ring, «pulledBack»(W), «pulledBack»(W), λu:A. u)",
					},
					Derive(func(c *Argument) {
						W := c.FixAs[chart]("W")
						object := c.Assume()
						module := c.Have(
							"the units of the function field of W are a module",
							"module_on(int_ring, «pulledBack»(W))",
							By(object, sameUnits, site.ModulePresheafModule.Read(rationalPresheaf).AsFact().At(W)))
						linear := c.Simplified(
							GroupPremises(
								module,
								module_homomorphism.HomIdentity.At(intRing, c.TermAs[ModuleOps[Int, A]]("«pulledBack»(W)"))),
							Fwd(functions.IdentityApply))
						c.Show(
							"the identity of a module is linear, one-to-one and onto",
							Unfold(module_homomorphism.ModuleIsomorphismDef),
							BySets(linear, functions.InjectiveOnDef))
					}))
				restrictions := b.Have(
					"along a morphism the map of functions and the map of the generic fibre agree on the units",
					Statement{
						Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∀s:A.",
						Hypotheses: []string{
							"f ∈ «etaleSite».morphisms",
							"s ∈ etale_rational_units(«separableField», «etaleSite».target(f)).carrier",
						},
						Conclusion: "«pullback»(f, s) = «pulledRestriction»(f, s)",
					},
					Derive(func(c *Argument) {
						c.FixAs[chartArrow]("f")
						s := c.FixAs[A]("s")
						given := c.Assume()
						c.Show(
							"the generic fibre of f is its map of functions normalized off the function field of its target",
							BySets(
								given,
								curve_etale_site.EtaleGenericFibreDef.At(c.TermAs[FieldOps[A]]("«separableField»")),
								field_etale_site.FieldEtaleMorphismDef,
								curve_etale_sheaves.EtaleRationalUnitsDef,
								field.RestrictFieldUnits,
								functions.NormalizeOnIn.At(
									c.TermAs[Set[A]]("etale_chart_field(«separableField», f.target)"),
									c.TermAs[A]("junk"),
									c.TermAs[Fun[A, A]]("f.map"),
									s)))
					}))
				b.Show(
					"the identity is linear over every object, commutes with the restrictions and is bijective",
					By(sameUnits, identities, restrictions, module_homomorphism.ModuleIsomorphismDef))
			}))
		fibre := a.Conjuncts(
			curve_etale_site.GenericFibreCovers.Read(x).At(U, S, intRing, fieldUnits, fieldRestriction),
			"the generic fibre is a functor",
			"it carries S to a covering family, overlaps to overlaps, and compares the Čech complexes")
		image := a.TermAs[Set[fieldArrow]]("image(«generic».map, S)")
		imageCovers := a.Have(
			"the image of S covers the function field of U",
			"image(«generic».map, S) ∈ field_etale_coverage(X.ambient, «geometricField», «generic».obj(U))",
			By(object, covers, fibre[1]))
		pulledPresheaf := a.Have(
			"the units read through the generic fibre are a presheaf",
			"module_site_presheaf(int_ring, «etaleSite», «pulledBack», «pulledRestriction»)",
			By(object, covers, fieldPresheaf, fibre[1]))
		comparison := a.Have(
			"the Čech cohomology of the image is that of S",
			"module_isomorphic(int_ring, "+
				"    cohomology_module(«fieldCech»(image(«generic».map, S)), n), "+
				"    cohomology_module(«curveCech»(S), n))",
			By(object, covers, fieldPresheaf, fibre[1], module_homomorphism.IsomorphicOfIsomorphism))
		fieldObjectTerm := a.TermAs[Set[A]]("«generic».obj(U)")
		fieldObject := a.Have(
			"the function field of U is an object of the field's site",
			"«generic».obj(U) ∈ «fieldSite».objects",
			By(fibre[0], object, category.FunctorObjectImage.At(etaleSite, fieldSite, generic, U)))
		fieldExact := a.Have(
			"so the Čech complex of the image is exact in degree n",
			"cocycles(«fieldCech»(image(«generic».map, S)), n) = "+
				"coboundaries(«fieldCech»(image(«generic».map, S)), n)",
			By(fieldObject, imageCovers, fieldExactness.At(fieldObjectTerm, image)))
		fieldMembers := a.Have(
			"the members of the image are morphisms of the field's site",
			"image(«generic».map, S) ⊆ «fieldSite».morphisms",
			By(
				fieldCoverage,
				fieldObject,
				imageCovers,
				site.CoveringFamilyArrows.At(fieldSite, fieldCovers, fieldObjectTerm, image)))
		curveMembers := a.Have(
			"the members of S are morphisms of the curve's site",
			"S ⊆ «etaleSite».morphisms",
			By(curveCoverage, object, covers, site.CoveringFamilyArrows.At(etaleSite, etaleCovers, U, S)))
		fieldComplex := a.Have(
			"the Čech cochains of the image form a complex",
			"cochain_complex(int_ring, «fieldCech»(image(«generic».map, S)))",
			By(
				fieldPresheaf,
				fieldMembers,
				At(cech_complex.SiteCechComplex, intRing, fieldSite, fieldUnits, fieldRestriction, image)))
		curveComplex := a.Have(
			"and so do those of S",
			"cochain_complex(int_ring, «curveCech»(S))",
			By(
				pulledPresheaf,
				curveMembers,
				At(cech_complex.SiteCechComplex, intRing, etaleSite, pulledBack, pulledRestriction, S)))
		curveExact := a.Have(
			"so the Čech complex of S of the units read through the generic fibre is exact in degree n",
			"cocycles(«curveCech»(S), n) = coboundaries(«curveCech»(S), n)",
			By(
				fieldComplex,
				curveComplex,
				comparison,
				fieldExact,
				At(
					cochain_complex.IsomorphicCohomologyExact,
					intRing,
					a.TermAs[chain_complex.ComplexOps[Int, Fun[fieldOverlap, A]]](
						"«fieldCech»(image(«generic».map, S))"),
					a.TermAs[chain_complex.ComplexOps[Int, Fun[chartOverlap, A]]]("«curveCech»(S)"),
					n)))
		a.Show(
			"and so is that of the rational units, which the identity identifies with them",
			By(
				rationalPresheaf,
				pulledPresheaf,
				identityIsomorphism,
				curveMembers,
				curveExact,
				At(
					cech_complex.CechExactTransport,
					intRing,
					etaleSite,
					rationalUnits,
					pullback,
					pulledBack,
					pulledRestriction,
					identity,
					S,
					n)))
	}),
})}
