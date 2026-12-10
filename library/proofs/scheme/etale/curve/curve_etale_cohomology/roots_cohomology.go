// roots_cohomology.go — the cohomology of the n-th roots of unity on the
// geometric curve, n prime to the characteristic: the sections are the n-th
// roots of unity of the closed constants, a cyclic group of order n; the
// second cohomology is the classes of pairs modulo n-th powers, compatibly
// with the Frobenius; and the cohomology vanishes from degree three on.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleCohomologyOfRootsOfUnity — For n prime to the characteristic, the n-th roots of unity on the geometric curve have the n-th roots of unity of the constants as sections, a cyclic group of order n; their second cohomology is the classes of pairs modulo n-th powers, compatibly with the Frobenius; and their cohomology vanishes in degrees three and above.
//
// The units over the curve are the nonzero closed constants
// (GeometricBaseUnits), an algebraically closed field, whose n-th roots of
// unity are n in number and cyclic (RootsOfUnityCyclic, CyclicIsomorphicResidues).
// The Kummer sequence gives a short exact sequence of Godement complexes at
// the curve (KummerSequenceExact, SheafCohomologyLongExact). The units having
// no second cohomology (EtaleCohomologyOfUnits), the connecting map from their
// first cohomology is onto the second of the roots of unity, its kernel the
// image of the n-th power (CoconnectingOnto, CoLongExactQuotient), which is
// multiplication by n (SheafCohomologyScaling). An isomorphism Φ of the first
// cohomology of the units with the classes (UnitsGodementFirstCohomology)
// carries multiples by n to n-th powers, so the connecting map and the class
// of Φ modulo n-th powers have one kernel, and a common isomorphism ψ
// (CommonKernelIsomorphism). The Frobenius commutes with the connecting map,
// its extensions keeping the two charts (FrobeniusExtensionKeepsCharts,
// KummerConnectingTransport), and with Φ, and carries cosets of the n-th
// powers to cosets (ImageLeftCoset). In degree i ≥ 3 the roots of unity sit
// between the units in degrees i − 1 and i, both without cohomology
// (SubcomplexVanishing).
var EtaleCohomologyOfRootsOfUnity = etaleCohomologyOfRootsOfUnityThm{family.Add(registry.ProofEntry{
	Name: "EtaleCohomologyOfRootsOfUnity",
	Key:  "prop_69f0bec88d1f731c",
	Reading: "The quotient is of the group of all classes of invertible pairs by its n-th " +
		"powers, a group of cosets; the Frobenius acts on a coset through its members. The degree " +
		"identifies that quotient with the integers modulo n once the classes of degree zero are " +
		"divisible by n, which is not used here. At n = 1 every group in the statement is trivial.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n:num.",
		Hypotheses: []string{
			"«primeToCharacteristic»(n)",
		},
		Conclusion: "etale_roots_of_unity(«separableField», n, «geometricBase»).carrier = " +
			"{u:A | " +
			"    u ∈ algebraic_elements(X.ambient, X.constants) ∧ " +
			"    monoid_pow(X.ambient.mul, X.ambient.one, u, n) = X.ambient.one} ∧ " +
			"group_isomorphic( " +
			"    module_additive_group(etale_roots_of_unity(«separableField», n, «geometricBase»)), " +
			"    cyclic_power_group(n, 1)) ∧ " +
			"(∃ψ:(set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))) → " +
			"        set(set(prod(set(A), set(A))))). " +
			"    module_isomorphism(int_ring, " +
			"        «cohomology»(etale_roots_of_unity(«separableField», n), 2), " +
			"        group_integer_module(quotient_group(«geometricPic», «picPowers»)), " +
			"        ψ) ∧ " +
			"    (∀p:permutation(A). " +
			"    ∀κ:set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). " +
			"        «frobeniusExtends»(p) ∧ " +
			"        κ ∈ «cohomology»(etale_roots_of_unity(«separableField», n), 2).carrier ⇒ " +
			"        ψ(«transportOnCohomology»(p, etale_roots_of_unity(«separableField», n), 2, κ)) = " +
			"        image(«frobeniusOnClasses», ψ(κ)))) ∧ " +
			"(∀i:num. " +
			"    3 ≤ i ⇒ " +
			"    «cohomology»(etale_roots_of_unity(«separableField», n), i).carrier = " +
			"    {«cohomology»(etale_roots_of_unity(«separableField», n), i).zero})",
		Abbrev: Abbrev{
			// The n-th powers in the group of classes of invertible pairs of the geometric curve.
			{Name: "picPowers", Text: "{monoid_pow(«geometricPic».mul, «geometricPic».one, C, n) | " +
				"    C:set(prod(set(A), set(A))) | " +
				"    C ∈ «geometricPic».carrier}"},
			// The closed constants as a field, and its n-th roots of unity.
			{Name: "constantField", Text: "restrict_field(X.ambient, " +
				"    algebraic_elements(X.ambient, X.constants))"},
			{Name: "constantRoots", Text: "{u:A | " +
				"    u ∈ «constantField».carrier ∧ " +
				"    monoid_pow(«constantField».mul, «constantField».one, u, n) = «constantField».one}"},
			// The classes modulo n-th powers.
			{Name: "classes", Text: "quotient_group(«geometricPic», «picPowers»)"},
			// The second cohomology of the roots of unity at the curve.
			{Name: "rootsSecond", Text: "«cohomology»(etale_roots_of_unity(«separableField», n), 2)"},
		},
	}, func(a *Argument, x Fact, n *Expr[Nat], prime Fact) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		curveSite := a.Conjuncts(
			curve_etale_site.CurveEtaleSite.Read(x),
			"the coverage of the site is decomposable",
			"the geometric base is an object",
			"every object maps to the base by its inclusion alone",
			"the function field of the base is the geometric field",
			"the points of the base are the geometric closed points")
		coverage := curve_etale_site.EtaleSiteCoverage.Read(x)
		conservative := curve_etale_site.EtalePlacesConservative.Read(x)
		base := a.TermAs[siteObject]("«geometricBase»")
		one := a.TermAs[Nat]("1")

		// The sections: the n-th roots of unity among the nonzero closed constants.
		positive := a.Have(
			"n is positive, its multiple of one being nonzero",
			"0 < n",
			By(prime, comm_monoid.MonoidPowDef, nat_order.PosIffNonzero))
		zeroNoRoot := a.Have(
			"zero is no n-th root of unity",
			"monoid_pow(X.ambient.mul, X.ambient.one, X.ambient.zero, n) = X.ambient.zero ∧ "+
				"X.ambient.one ≠ X.ambient.zero",
			By(positive, comm_ring.ZeroPowOn.Read(field.RingOn.Read(M)).At(n), field.OneNotZeroOn.Read(M)))
		sections := a.Have(
			"the sections over the curve are the n-th roots of unity among the closed constants",
			"etale_roots_of_unity(«separableField», n, «geometricBase»).carrier = "+
				"{u:A | "+
				"    u ∈ algebraic_elements(X.ambient, X.constants) ∧ "+
				"    monoid_pow(X.ambient.mul, X.ambient.one, u, n) = X.ambient.one}",
			Simp(Fwd(curve_etale_sheaves.EtaleRootsOfUnityDef), Fwd(module_record.RestrictModuleFields)),
			BySets(zeroNoRoot, curve_etale_sheaves.GeometricBaseUnits.Read(x)))

		// They are cyclic of order n, the closed constants being algebraically closed.
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		fields := a.Conjuncts(
			a.Have(
				"k and the closed constants are subfields of M, the closed constants a field",
				"subfield(X.ambient, X.constants) ∧ "+
					"subfield(X.ambient, algebraic_elements(X.ambient, X.constants)) ∧ "+
					"field_on(«constantField»)",
				By(
					curveX.Subfield,
					curveX.Smooth,
					curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
					algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
					field.SubfieldFieldOn.Read(M).At(constants))),
			"k is a subfield",
			"so are the closed constants",
			"which form a field")
		closedConstants := a.Have(
			"the closed constants are an algebraically closed field",
			"algebraically_closed_field(«constantField»)",
			By(
				curveX.Closed,
				fields[0],
				algebraic_closure.AlgebraicElementsClosed.Read(M).AsFact().At(k),
				algebraic_closure.AlgebraicallyClosedDef.At(a.TermAs[FieldOps[A]]("«constantField»")),
				field.RestrictFieldDef))
		additive := a.Have(
			"the additive group of the sections is the group of n-th roots of unity of the closed constants",
			"module_additive_group(etale_roots_of_unity(«separableField», n, «geometricBase»)) = "+
				"restrict_group(field_units(«constantField»), «constantRoots»)",
			Simp(Fwd(module_record.ModuleAdditiveGroupDef)),
			sections.Rw(),
			Simp(Fwd(group.RestrictGroupDef), Fwd(field.FieldUnitsDef), Fwd(field.RestrictFieldDef)),
			Refl())
		cyclic := a.Have(
			"those are n in number and cyclic, so the sections are cyclic of order n",
			"group_isomorphic( "+
				"    module_additive_group(etale_roots_of_unity(«separableField», n, «geometricBase»)), "+
				"    cyclic_power_group(n, 1))",
			By(
				additive,
				prime,
				closedConstants,
				roots_of_unity.RootsOfUnityCyclic.Read(fields[2]).At(n),
				abelian_torsion.CyclicIsomorphicResidues.At(
					a.TermAs[GroupOps[A]]("restrict_group(field_units(«constantField»), «constantRoots»)"), n),
				group.RestrictGroupDef,
				field.RestrictFieldDef))

		// The Kummer sequence at the curve and its connecting map.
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
				coverage,
				curveSite[1],
				curve_etale_sheaves.KummerSequenceExact.Read(x).At(n),
				site_points.ConservativePointsArePoints.Read(conservative),
				sheaf_cohomology.SheafCohomologyLongExact))
		unitsExact := a.Have(
			"the complex of the units at the curve is exact "+
				"from degree two on, their cohomology vanishing there",
			Statement{
				Binders: "∀m:num.",
				Hypotheses: []string{
					"2 ≤ m",
				},
				Conclusion: "cocycles(«godement»(etale_units(«separableField»), «geometricBase»), m) = " +
					"coboundaries(«godement»(etale_units(«separableField»), «geometricBase»), m)",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				two := b.Assume()
				b.Show(
					"the cohomology of the units vanishes in degree m",
					By(
						two,
						curveSite[1],
						curve_etale_sheaves.UnitsSheaf.Read(x),
						EtaleCohomologyOfUnits.Read(x).At(base, m),
						CurveCohomologyTrivialIffExact.Read(x).At(
							b.TermAs[Fun[siteObject, ModuleOps[Int, A]]]("etale_units(«separableField»)"),
							base,
							m)))
			}))
		unitsSecond := a.Have(
			"the units have no second cohomology at the curve",
			"cocycles(«godement»(etale_units(«separableField»), «geometricBase»), 2) = "+
				"coboundaries(«godement»(etale_units(«separableField»), «geometricBase»), 2)",
			By(unitsExact.At(a.TermAs[Nat]("2"))))
		connectingLinear := a.Have(
			"the connecting map is linear",
			"module_homomorphism(int_ring, «unitsCohomology»(1), «rootsSecond», «connecting»(n))",
			Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
			By(Read(cohomology_long_exact.CoconnectingHom, kummer).At(one)))
		connectingOnto := a.Have(
			"and onto, the units having no second cohomology",
			"image(«connecting»(n), «unitsCohomology»(1).carrier) = «rootsSecond».carrier",
			Simp(Fwd(sheaf_cohomology.SheafCohomologyDef), Fwd(cochain_complex.CohomologyClassCarrier)),
			By(unitsSecond, Read(cohomology_long_exact.CoconnectingOnto, kummer).At(one)))
		exact := a.Have(
			"its kernel is the image of the n-th power",
			"exact_at( "+
				"    coboundaries(«godement»(etale_roots_of_unity(«separableField», n), «geometricBase»), 2), "+
				"    «unitsCohomology»(1).carrier, "+
				"    «unitsCohomology»(1).carrier, "+
				"    cohomology_map(«godement»(etale_units(«separableField»), «geometricBase»), "+
				"        «kummerPower»(n), "+
				"        1), "+
				"    «connecting»(n))",
			Simp(Fwd(sheaf_cohomology.SheafCohomologyDef), Fwd(cochain_complex.CohomologyClassCarrier)),
			By(Read(cohomology_long_exact.CoLongExactQuotient, kummer).At(one)))
		exactParts := a.Conjuncts(
			a.Simplified(
				exact,
				Fwd(module_homomorphism.ExactAtElementwise.Inst(
					TypeBinder.BindH[godementClass](),
					TypeBinder.BindD[godementClass](),
					TypeBinder.BindE[godementClass]()))),
			"the n-th power of a first class is a first class",
			"which the connecting map kills",
			"a first class the connecting map kills is the n-th power of one")
		separable := a.TermAs[FieldOps[A]]("«separableField»")
		powerIsScalar := a.Have(
			"on the units over an object the n-th power is multiplication by n",
			"∀V:prod(set(A), prod(set(A), set(A))). ∀s:A. "+
				"    «powerMap»(n, V, s) = etale_units(«separableField», V).smul(int_of_num(n), s)",
			Derive(func(b *Argument) {
				V := b.FixAs[siteObject]("V")
				s := b.FixAs[A]("s")
				b.Show(
					"an integer acts on a unit by its power",
					By(At(Inst(UnitsScalarPower, TypeBinder.BindA[A]()), separable, V, n, s)))
			}))
		scaling := a.Have(
			"the n-th power acts on the first cohomology of the units as multiplication by n",
			Statement{
				Binders: "∀κ:set(num → " +
					"        set(prod(num, num → prod(set(A), A → A)) → " +
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
				Hypotheses: []string{
					"κ ∈ «unitsCohomology»(1).carrier",
				},
				Conclusion: "cohomology_map(«godement»(etale_units(«separableField»), «geometricBase»), " +
					"    «kummerPower»(n), " +
					"    1, " +
					"    κ) = " +
					"«unitsCohomology»(1).smul(int_of_num(n), κ)",
			},
			By(
				coverage,
				curveSite[1],
				site_points.ConservativePointsArePoints.Read(conservative),
				site.ModuleSheafPresheaf.Read(curve_etale_sheaves.UnitsSheaf.Read(x)),
				int_ring.IntegerRingCarrierUniversal,
				powerIsScalar,
				sheaf_cohomology.SheafCohomologyScaling.Inst(
					TypeBinder.BindB[Int](),
					TypeBinder.BindA[siteObject](),
					TypeBinder.BindM[siteArrow](),
					TypeBinder.BindI[Set[A]](),
					TypeBinder.BindZ[Fun[A, A]](),
					TypeBinder.BindD[A]()).At(
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("«places»"),
					a.Term("«placeLifts»"),
					a.Term("«liftImage»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("«powerMap»(n)"),
					a.Term("int_of_num(n)"),
					base,
					one)))

		// The first cohomology of the units is the classes, through Φ.
		_, phiFacts := a.UnpackAs[Fun[godementClass, pairClassClass]](
			UnitsGodementFirstCohomology.Read(x), "Φ")
		phi := a.Conjuncts(
			phiFacts,
			"Φ is an isomorphism of the first cohomology of the units onto the integer module of the classes",
			"Φ carries each transport along a Frobenius extension to the Frobenius on classes")
		phiParts := a.Conjuncts(
			a.Unfolded(phi[0], module_homomorphism.ModuleIsomorphismDef),
			"Φ is linear",
			"Φ is one-to-one on the first cohomology",
			"Φ is onto the classes")
		phiPower := a.Have(
			"Φ carries the n-th power on the first cohomology to the n-th power of classes",
			Statement{
				Binders: "∀y:set(num → " +
					"        set(prod(num, num → prod(set(A), A → A)) → " +
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
				Hypotheses: []string{
					"y ∈ «unitsCohomology»(1).carrier",
				},
				Conclusion: "Φ(y) ∈ «geometricPic».carrier ∧ " +
					"Φ(cohomology_map(«godement»(etale_units(«separableField»), «geometricBase»), " +
					"        «kummerPower»(n), " +
					"        1, " +
					"        y)) = " +
					"monoid_pow(«geometricPic».mul, «geometricPic».one, Φ(y), n)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[godementClass]("y")
				yIn := b.Assume()
				phiY := b.TermAs[pairClassClass]("Φ(y)")
				b.Show(
					"Φ is linear, and an integer acts on a class by its power",
					By(
						yIn,
						int_ring.IntegerRingCarrierUniversal,
						scaling.At(y),
						module_homomorphism.HomIn.Read(phiParts[0]).AsFact().At(y),
						module_homomorphism.HomSmul.Read(phiParts[0]).AsFact().At(b.TermAs[Int]("int_of_num(n)"), y),
						tate_module.GroupIntegerModuleNaturalPower.At(
							b.TermAs[GroupOps[pairClassClass]]("«geometricPic»"), phiY, n),
						tate_module.GroupIntegerModuleDef))
			}))

		// The n-th powers of classes, and the classes modulo them.
		picGroup := a.Conjuncts(
			geometric_curve.GeometricPicZeroGroup.Read(x),
			"the classes form an abelian group",
			"so do those of degree zero",
			"which are a subgroup",
			"the Frobenius is an automorphism of the classes",
			"and of those of degree zero",
			"the Frobenius keeps invertible pairs and their degrees")
		powers := a.TermAs[Set[pairClassClass]]("«picPowers»")
		powersSubgroup := a.Have(
			"the n-th powers of classes are a subgroup",
			"subgroup(«geometricPic», «picPowers»)",
			By(
				group_homomorphism.PowerHomomorphism.Read(picGroup[0]).At(n),
				group_homomorphism.ImageSubgroup,
				set_image.SimpleImage))
		projection := a.Conjuncts(
			a.Have(
				"taking classes modulo n-th powers is linear and onto",
				"module_homomorphism(int_ring, "+
					"    group_integer_module(«geometricPic»), "+
					"    group_integer_module(«classes»), "+
					"    coset_map(«geometricPic».mul, «picPowers»)) ∧ "+
					"image(coset_map(«geometricPic».mul, «picPowers»), «geometricPic».carrier) = «classes».carrier",
				By(
					picGroup[0],
					powersSubgroup,
					abelian_group.SubgroupNormal.Read(picGroup[0]).At(powers),
					quotient_group.QuotientAbelianGroupOn.Read(picGroup[0]).At(powers),
					quotient_group.QuotientProjectionOn.Read(abelian_group.GroupOn.Read(picGroup[0])).At(powers),
					tate_module.GroupIntegerModuleHom)),
			"taking classes modulo n-th powers is linear",
			"and onto")
		classLinear := a.Have(
			"so is the class of Φ modulo n-th powers",
			"module_homomorphism(int_ring, "+
				"    «unitsCohomology»(1), "+
				"    group_integer_module(«classes»), "+
				"    coset_map(«geometricPic».mul, «picPowers») ∘ Φ)",
			By(phiParts[0], projection[0], module_homomorphism.HomCompose))
		classOnto := a.Have(
			"which is onto the classes modulo n-th powers",
			"image(coset_map(«geometricPic».mul, «picPowers») ∘ Φ, «unitsCohomology»(1).carrier) = "+
				"group_integer_module(«classes»).carrier",
			By(phiParts[2], projection[1], set_image.ImageCompose, tate_module.GroupIntegerModuleDef))

		// The connecting map kills a first class exactly when Φ of it is an n-th power.
		kernelReading := a.Have(
			"the connecting map kills a first class exactly when Φ of it is an n-th power",
			Statement{
				Binders: "∀x:set(num → " +
					"        set(prod(num, num → prod(set(A), A → A)) → " +
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
				Hypotheses: []string{
					"x ∈ «unitsCohomology»(1).carrier",
				},
				Conclusion: "«connecting»(n, x) = " +
					"coboundaries(«godement»(etale_roots_of_unity(«separableField», n), «geometricBase»), 2) ⇔ " +
					"Φ(x) ∈ «picPowers»",
			},
			Derive(func(b *Argument) {
				first := b.FixAs[godementClass]("x")
				firstIn := b.Assume()
				b.Iff()
				b.Forward(
					"a class the connecting map kills is the n-th power of a first class y, and Φ of it is Φ(y)ⁿ",
					func(c *Argument, killed Fact) {
						root, preimage := c.ObtainAs[godementClass](
							"x is the n-th power of a first class y",
							"∃y:set(num → "+
								"        set(prod(num, num → prod(set(A), A → A)) → "+
								"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). "+
								"    y ∈ «unitsCohomology»(1).carrier ∧ "+
								"    cohomology_map(«godement»(etale_units(«separableField»), «geometricBase»), "+
								"        «kummerPower»(n), "+
								"        1, "+
								"        y) = "+
								"    x",
							By(firstIn, killed, exactParts[2].At(first)))
						c.Show(
							"Φ(x) is the n-th power of the class Φ(y)",
							By(preimage, phiPower.At(root)))
					})
				b.Backward(
					"an n-th power Cⁿ of classes is Φ of the n-th power "+
						"of a first class, which the connecting map kills",
					func(c *Argument, power Fact) {
						class, classPower := c.UnpackAs[pairClassClass](power, "C")
						root, found := c.ObtainAs[godementClass](
							"C is Φ of a first class y",
							"∃y:set(num → "+
								"        set(prod(num, num → prod(set(A), A → A)) → "+
								"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). "+
								"    y ∈ «unitsCohomology»(1).carrier ∧ Φ(y) = C",
							By(
								classPower,
								phiParts[2],
								tate_module.GroupIntegerModuleDef,
								set_basic.InImage.At(
									c.TermAs[Fun[godementClass, pairClassClass]]("Φ"),
									c.TermAs[Set[godementClass]]("«unitsCohomology»(1).carrier"),
									class)))
						equal := c.Have(
							"Φ takes the n-th power of y to Cⁿ, which is Φ(x)",
							"Φ(cohomology_map(«godement»(etale_units(«separableField»), «geometricBase»), "+
								"        «kummerPower»(n), "+
								"        1, "+
								"        y)) = "+
								"Φ(x)",
							By(found, classPower, phiPower.At(root)))
						same := c.Have(
							"Φ being one-to-one, x is the n-th power of y",
							"x = "+
								"cohomology_map(«godement»(etale_units(«separableField»), «geometricBase»), "+
								"    «kummerPower»(n), "+
								"    1, "+
								"    y)",
							By(firstIn, found, exactParts[0].At(root), equal, phiParts[1], functions.InjectiveOnDef))
						c.Show(
							"so the connecting map kills x",
							same.Rw(),
							By(found, exactParts[1].At(root)))
					})
			}))
		pic := a.TermAs[GroupOps[pairClassClass]]("«geometricPic»")
		cosetReading := a.Have(
			"the class of Φ of a first class modulo n-th powers "+
				"is trivial exactly when Φ of it is an n-th power",
			Statement{
				Binders: "∀x:set(num → " +
					"        set(prod(num, num → prod(set(A), A → A)) → " +
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
				Hypotheses: []string{
					"x ∈ «unitsCohomology»(1).carrier",
				},
				Conclusion: "(coset_map(«geometricPic».mul, «picPowers») ∘ Φ)(x) = «picPowers» ⇔ " +
					"Φ(x) ∈ «picPowers»",
			},
			Derive(func(b *Argument) {
				first := b.FixAs[godementClass]("x")
				firstIn := b.Assume()
				b.Show(
					"a coset of a subgroup is the subgroup exactly when its representative lies in it",
					By(
						firstIn,
						phiPower.At(first),
						powersSubgroup,
						abelian_group.GroupOn.Read(picGroup[0]),
						quotient_group.LeftCosetIsSubgroupIffIn.At(pic, b.TermAs[pairClassClass]("Φ(x)"), powers),
						functions.ComposeApply,
						group.CosetMapDef))
			}))
		rootsZero := a.Have(
			"the zero of the second cohomology is the class of the coboundaries",
			"«rootsSecond».zero = "+
				"coboundaries(«godement»(etale_roots_of_unity(«separableField», n), «geometricBase»), 2)",
			Simp(Fwd(sheaf_cohomology.SheafCohomologyDef)),
			By(cochain_complex.CohomologyClassCarrier))
		classesZero := a.Have(
			"the zero of the classes modulo n-th powers is the n-th powers",
			"group_integer_module(«classes»).zero = «picPowers»",
			Simp(Fwd(tate_module.GroupIntegerModuleDef), Fwd(quotient_group.QuotientGroupDef)),
			Refl())
		kernels := a.Have(
			"the connecting map and the class of Φ modulo n-th powers have one kernel",
			"group_kernel(«rootsSecond».zero, «unitsCohomology»(1).carrier, «connecting»(n)) = "+
				"group_kernel(group_integer_module(«classes»).zero, "+
				"    «unitsCohomology»(1).carrier, "+
				"    coset_map(«geometricPic».mul, «picPowers») ∘ Φ)",
			Derive(func(b *Argument) {
				pointwise := b.Have(
					"a first class lies in the one kernel exactly when it lies in the other",
					"∀x:set(num → "+
						"        set(prod(num, num → prod(set(A), A → A)) → "+
						"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). "+
						"    x ∈ group_kernel(«rootsSecond».zero, «unitsCohomology»(1).carrier, «connecting»(n)) ⇔ "+
						"    x ∈ "+
						"    group_kernel(group_integer_module(«classes»).zero, "+
						"        «unitsCohomology»(1).carrier, "+
						"        coset_map(«geometricPic».mul, «picPowers») ∘ Φ)",
					By(
						kernelReading,
						cosetReading,
						rootsZero,
						classesZero,
						group_homomorphism.InKernel.Inst(
							TypeBinder.BindB[godementClass](), TypeBinder.BindA[godementClass]()),
						group_homomorphism.InKernel.Inst(
							TypeBinder.BindB[Set[pairClassClass]](), TypeBinder.BindA[godementClass]())))
				b.Show(
					"set extensionality identifies the kernels",
					By(pointwise, set_basic.Extension.Inst[godementClass]()))
			}))
		ψ, psiFacts := a.UnpackAs[Fun[godementClass, Set[pairClassClass]]](
			GroupPremises(
				connectingLinear,
				classLinear,
				connectingOnto,
				classOnto,
				kernels,
				At(
					module_homomorphism.CommonKernelIsomorphism,
					a.Term("int_ring"),
					a.Term("«unitsCohomology»(1)"),
					a.Term("«rootsSecond»"),
					a.Term("group_integer_module(«classes»)"),
					a.Term("«connecting»(n)"),
					a.Term("coset_map(«geometricPic».mul, «picPowers») ∘ Φ"))),
			"ψ")
		psi := a.Conjuncts(
			psiFacts,
			"ψ is an isomorphism of the second cohomology onto the classes modulo n-th powers",
			"ψ takes the connecting image of a first class to the class of Φ of it")

		// The Frobenius on the second cohomology.
		frobenius := a.Conjuncts(
			a.Unfolded(picGroup[3], group_homomorphism.GroupIsomorphismDef),
			"the Frobenius is a homomorphism of classes",
			"it is one-to-one",
			"it is onto the classes")
		frobeniusPowers := a.Have(
			"the Frobenius, a homomorphism onto the classes, carries the n-th powers onto themselves",
			"image(«frobeniusOnClasses», «picPowers») = «picPowers»",
			By(frobenius[2], group_homomorphism.ImagePowers.Read(frobenius[0]).At(n)))
		frobeniusOnSecond := a.Have(
			"ψ carries the transport along a Frobenius extension to the Frobenius on classes",
			Statement{
				Binders: "∀p:permutation(A). " +
					"∀κ:set(num → " +
					"        set(prod(num, num → prod(set(A), A → A)) → " +
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
				Hypotheses: []string{
					"«frobeniusExtends»(p)",
					"κ ∈ «rootsSecond».carrier",
				},
				Conclusion: "ψ(«transportOnCohomology»(p, etale_roots_of_unity(«separableField», n), 2, κ)) = " +
					"image(«frobeniusOnClasses», ψ(κ))",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[symmetric_group.Permutation[A]]("p")
				κ := b.FixAs[godementClass]("κ")
				given := b.Conjuncts(
					b.Assume(),
					"p is an automorphism of the separable closure",
					"p is the Frobenius on the geometric field",
					"κ is a second class of the roots of unity")
				chart := b.Simplified(
					GroupPremises(given[0], given[1], curve_etale_sheaves.FrobeniusExtensionKeepsCharts.Read(x).At(p)))
				first, lift := b.ObtainAs[godementClass](
					"κ is the connecting image of a first class x of the units",
					"∃x:set(num → "+
						"        set(prod(num, num → prod(set(A), A → A)) → "+
						"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). "+
						"    κ = «connecting»(n, x) ∧ x ∈ «unitsCohomology»(1).carrier",
					By(
						given[2],
						connectingOnto,
						set_basic.InImage.At(
							b.TermAs[Fun[godementClass, godementClass]]("«connecting»(n)"),
							b.TermAs[Set[godementClass]]("«unitsCohomology»(1).carrier"),
							κ)))
				lifted := b.Conjuncts(
					lift,
					"κ is the connecting image of x",
					"x is a first class")
				natural := b.Conjuncts(
					GroupPremises(
						prime,
						chart,
						lifted[1],
						KummerConnectingTransport.Read(x).At(n, p, first)),
					"the transport of x is a first class",
					"the connecting map commutes with the transport")
				transported := b.Have(
					"ψ of the transported κ is the class of the Frobenius of Φ(x)",
					"ψ(«transportOnCohomology»(p, etale_roots_of_unity(«separableField», n), 2, κ)) = "+
						"left_coset(«geometricPic».mul, «frobeniusOnClasses»(Φ(x)), «picPowers»)",
					By(
						lifted[0],
						natural[1],
						natural[0],
						psi[1].At(
							b.TermAs[godementClass]("«transportOnCohomology»(p, etale_units(«separableField»), 1, x)")),
						given[0],
						given[1],
						lifted[1],
						phi[1].At(p, first),
						functions.ComposeApply,
						group.CosetMapDef))
				phiFirst := b.Conjuncts(
					GroupPremises(lifted[1], phiPower.At(first)),
					"Φ(x) is a class",
					"Φ carries the n-th power of x to Φ(x)ⁿ")
				cosetImage := b.Have(
					"the Frobenius carries the coset of Φ(x) to the coset of its Frobenius",
					"image(«frobeniusOnClasses», left_coset(«geometricPic».mul, Φ(x), «picPowers»)) = "+
						"left_coset(«geometricPic».mul, «frobeniusOnClasses»(Φ(x)), «picPowers»)",
					By(
						phiFirst[0],
						powersSubgroup,
						group.SubgroupSubset,
						frobeniusPowers,
						Read(quotient_group.ImageLeftCoset, frobenius[0]).At(
							powers, b.TermAs[pairClassClass]("Φ(x)"))))
				classOfKappa := b.Have(
					"ψ(κ) is the coset of Φ(x)",
					"ψ(κ) = left_coset(«geometricPic».mul, Φ(x), «picPowers»)",
					By(lifted[0], lifted[1], psi[1].At(first), functions.ComposeApply, group.CosetMapDef))
				b.Show(
					"so both sides are the coset of the Frobenius of Φ(x)",
					By(transported, cosetImage, classOfKappa))
			}))

		// From degree three on the roots of unity sit between units without cohomology.
		vanishing := a.Have(
			"the roots of unity have no cohomology in degrees three and above",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"3 ≤ i",
				},
				Conclusion: "cocycles(«godement»(etale_roots_of_unity(«separableField», n), «geometricBase»), " +
					"    i) = " +
					"coboundaries(«godement»(etale_roots_of_unity(«separableField», n), «geometricBase»), i)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				three := b.Assume()
				m, mDef := b.LetAs[Nat]("m", "i - 1")
				degree := b.Have(
					"i is m + 1 with m at least two",
					"i = m + 1 ∧ 2 ≤ m ∧ 2 ≤ m + 1",
					ByArith(three, mDef))
				unitsBelow := b.Have(
					"the units have no cohomology in degree m",
					"cocycles(«godement»(etale_units(«separableField»), «geometricBase»), m) = "+
						"coboundaries(«godement»(etale_units(«separableField»), «geometricBase»), m)",
					By(degree, unitsExact.At(m)))
				unitsAt := b.Have(
					"nor in degree m + 1",
					"cocycles(«godement»(etale_units(«separableField»), «geometricBase»), m + 1) = "+
						"coboundaries(«godement»(etale_units(«separableField»), «geometricBase»), m + 1)",
					By(degree, unitsExact.At(b.TermAs[Nat]("m + 1"))))
				b.Show(
					"so the roots of unity have none in degree m + 1, which is i",
					By(degree, unitsBelow, unitsAt, Read(cohomology_long_exact.SubcomplexVanishing, kummer).At(m)))
			}))
		a.Do(SplitConjAll(
			Case(
				"the sections are the n-th roots of unity of the closed constants",
				By(sections)),
			Case(
				"they are cyclic of order n",
				By(cyclic)),
			Case(
				"ψ identifies the second cohomology with the classes "+
					"modulo n-th powers, compatibly with the Frobenius",
				Derive(func(b *Argument) {
					b.Take(ψ)
					b.Show(
						"ψ is the isomorphism",
						By(psi[0], frobeniusOnSecond))
				})),
			Case(
				"the roots of unity have no cohomology from degree three on",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					three := b.Assume()
					b.Show(
						"their complex at the curve being exact in degree i",
						By(
							three,
							vanishing.At(i),
							curveSite[1],
							curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
							CurveCohomologyTrivialIffExact.Read(x).At(
								b.TermAs[Fun[siteObject, ModuleOps[Int, A]]]("etale_roots_of_unity(«separableField», n)"),
								base,
								i)))
				}))))
	}),
})}
