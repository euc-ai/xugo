// curve_cohomology.go — the étale cohomology of the geometric curve with
// coefficients the roots of unity of order a power of a prime other than the
// characteristic, in every degree and in the limit, with the Frobenius on it.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/category/site/acyclic_resolution"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_kummer_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_tate_module"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_automorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_first_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleCohomologyOfCurve — the étale cohomology of a curve over the algebraic closure of a finite
// field, with coefficients the ℓ^r-th roots of unity for ℓ a prime other than the characteristic: it
// is a product of 1, 2g and 1 cyclic groups of order ℓ^r in degrees 0, 1 and 2 and vanishes above;
// the first cohomology is the ℓ^r-torsion of the classes of degree zero, compatibly with the
// Frobenius, which multiplies by the number of constants in degree 0 and is the identity in degree
// 2; and the ℓ-adic limits are free of ranks 1, 2g and 1, the first being the Tate module.
//
// It is the Kummer cohomology of a site with points (SiteAdicKummerCohomology) read at the étale site
// of the curve, the coefficients the roots of unity of order a power of ℓ, the classes of pairs with
// their degree, and each extension of the Frobenius as a compatible automorphism of the tower. The
// classes of degree zero have finite ℓ-torsion and a Tate module of rank 2g (GeometricPicZeroTateRank)
// and are ℓ-divisible (GeometricPicZeroDivisible), and the units have no cohomology above degree one
// by the divisor sequence (AcyclicResolutionVanishing).
var EtaleCohomologyOfCurve = etaleCohomologyOfCurveThm{family.Add(registry.ProofEntry{
	Name: "EtaleCohomologyOfCurve",
	Key:  "prop_844cd9ca78d91b07",
	Build: family.Sections(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
		},
		Conclusion: "(∀r:num. " +
			"    group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 0)), " +
			"        cyclic_power_group(l ^ r, 1)) ∧ " +
			"    group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 1)), " +
			"        cyclic_power_group(l ^ r, 2 * «genus»)) ∧ " +
			"    group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 2)), " +
			"        cyclic_power_group(l ^ r, 1)) ∧ " +
			"    (∀i:num. " +
			"        3 ≤ i ⇒ " +
			"        «cohomology»(«roots»(l, r), i).carrier = {«cohomology»(«roots»(l, r), i).zero}) ∧ " +
			"    (∃ψ:(set(num → " +
			"                set(prod(num, num → prod(set(A), A → A)) → " +
			"                    prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))) → " +
			"            set(prod(set(A), set(A)))). " +
			"        group_isomorphism(module_additive_group(«cohomology»(«roots»(l, r), 1)), " +
			"            «geometricPicZeroTorsion»(l ^ r), " +
			"            ψ) ∧ " +
			"        (∀p:permutation(A). " +
			"        ∀κ:set(num → " +
			"                set(prod(num, num → prod(set(A), A → A)) → " +
			"                    prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). " +
			"            «frobeniusExtends»(p) ∧ κ ∈ «cohomology»(«roots»(l, r), 1).carrier ⇒ " +
			"            ψ(«transportOnCohomology»(p, «roots»(l, r), 1, κ)) = «frobeniusOnClasses»(ψ(κ)))) ∧ " +
			"    (∀p:permutation(A). " +
			"    ∀κ:set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). " +
			"        «frobeniusExtends»(p) ⇒ " +
			"        (κ ∈ «cohomology»(«roots»(l, r), 0).carrier ⇒ " +
			"            «transportOnCohomology»(p, «roots»(l, r), 0, κ) = " +
			"            «cohomology»(«roots»(l, r), 0).smul(int_of_num(card(X.constants)), κ)) ∧ " +
			"        (κ ∈ «cohomology»(«roots»(l, r), 2).carrier ⇒ " +
			"            «transportOnCohomology»(p, «roots»(l, r), 2, κ) = κ))) ∧ " +
			"(∃e:(num → " +
			"        num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adicCohomology»(l, 0), 1, e)) ∧ " +
			"(∃e:(num → " +
			"        num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adicCohomology»(l, 1), 2 * «genus», e)) ∧ " +
			"(∃e:(num → " +
			"        num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adicCohomology»(l, 2), 1, e)) ∧ " +
			"(∃ψ:((num → " +
			"            set(num → " +
			"                set(prod(num, num → prod(set(A), A → A)) → " +
			"                    prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))) → " +
			"        num → " +
			"        set(prod(set(A), set(A)))). " +
			"    module_isomorphism(adic_integer_ring(l), " +
			"        «adicCohomology»(l, 1), " +
			"        tate_module(«geometricPicZero», l), " +
			"        ψ) ∧ " +
			"    (∀p:permutation(A). " +
			"    ∀s:(num → " +
			"            set(num → " +
			"                set(prod(num, num → prod(set(A), A → A)) → " +
			"                    prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"        «frobeniusExtends»(p) ∧ s ∈ «adicCohomology»(l, 1).carrier ⇒ " +
			"        «transportOnAdicCohomology»(p, l, 1, s) ∈ «adicCohomology»(l, 1).carrier ∧ " +
			"        ψ(«transportOnAdicCohomology»(p, l, 1, s)) = «frobeniusOnTate»(ψ(s)))) ∧ " +
			"(∀p:permutation(A). " +
			"∀s:(num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    «frobeniusExtends»(p) ⇒ " +
			"    (s ∈ «adicCohomology»(l, 0).carrier ⇒ " +
			"        «transportOnAdicCohomology»(p, l, 0, s) = " +
			"        «adicCohomology»(l, 0).smul( " +
			"            integer_map(adic_integer_ring(l), int_of_num(card(X.constants))), s)) ∧ " +
			"    (s ∈ «adicCohomology»(l, 2).carrier ⇒ «transportOnAdicCohomology»(p, l, 2, s) = s))",
		Abbrev: Abbrev{
			// The closed constants as a field, and its n-th roots of unity.
			{Name: "constantField", Text: "restrict_field(X.ambient, " +
				"    algebraic_elements(X.ambient, X.constants))"},
			{Name: "constantRoots", Text: "λn:num. " +
				"    {u:A | " +
				"        u ∈ «constantField».carrier ∧ " +
				"        monoid_pow(«constantField».mul, «constantField».one, u, n) = «constantField».one}"},
			// The degree of classes of pairs.
			{Name: "classDegree", Text: "curve_class_degree(«geometricRing», " +
				"    algebraic_elements(X.ambient, X.constants), " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    «geometricOverlap»)"},
			// The complex of the divisors over the curve and its cohomology.
			{Name: "divisorCohomology", Text: "λm:num. " +
				"    sheaf_cohomology(int_ring, " +
				"        «etaleSite», " +
				"        «places», " +
				"        «placeLifts», " +
				"        «liftImage», " +
				"        etale_divisors(«separableField»), " +
				"        «divisorPullback», " +
				"        «geometricBase», " +
				"        m)"},
			// The inclusion of a subsheaf of functions: the identity on sections.
			{Name: "subsheafInclusion", Text: "λU:prod(set(A), prod(set(A), set(A))). λu:A. u"},
			// An automorphism p of the separable closure acting on sections, on points and on lifts.
			{Name: "unitsMap", Text: "λp:permutation(A). λU:prod(set(A), prod(set(A), set(A))). " +
				"    permutation_map(p)"},
			{Name: "pointMap", Text: "λp:permutation(A). λV:set(A). image(permutation_map(p), V)"},
			{Name: "liftMap", Text: "λp:permutation(A). " +
				"λV:set(A). " +
				"λW:prod(set(A), prod(set(A), set(A))). " +
				"λι:(A → A). " +
				"    permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The n-th roots of unity over the curve, n prime to the characteristic, are the n-th roots of
		// unity of the closed constants, an algebraically closed field: cyclic of order n.
		rootsCyclic := ctx.Lemma(Statement{
			Binders:    "∀X:geometric_curve_on(A). ∀n:num.",
			Hypotheses: []string{"«primeToCharacteristic»(n)"},
			Conclusion: "group_isomorphic( " +
				"    module_additive_group(etale_roots_of_unity(«separableField», n, «geometricBase»)), " +
				"    cyclic_power_group(n, 1))",
		}, func(a *Argument, x Fact, n *Expr[Nat], char Fact) {
			ambient := smooth_curve.GeometricCurveAmbientField.Read(x)
			positive := a.Have(
				"n is positive, its multiple of one being nonzero",
				"0 < n",
				By(char, comm_monoid.MonoidPowDef, nat_order.PosIffNonzero))
			zeroNoRoot := a.Have(
				"zero is no n-th root of unity",
				"monoid_pow(X.ambient.mul, X.ambient.one, X.ambient.zero, n) = X.ambient.zero ∧ "+
					"X.ambient.one ≠ X.ambient.zero",
				By(
					positive,
					At(comm_ring.ZeroPowOn.Read(field.RingOn.Read(ambient)), n),
					field.OneNotZeroOn.Read(ambient)))
			sections := a.Have(
				"the sections over the curve are the n-th roots of unity among the closed constants",
				"etale_roots_of_unity(«separableField», n, «geometricBase»).carrier = "+
					"{u:A | "+
					"    u ∈ algebraic_elements(X.ambient, X.constants) ∧ "+
					"    monoid_pow(X.ambient.mul, X.ambient.one, u, n) = X.ambient.one}",
				Simp(Fwd(curve_etale_sheaves.EtaleRootsOfUnityDef), Fwd(module_record.RestrictModuleFields)),
				BySets(zeroNoRoot, curve_etale_sheaves.GeometricBaseUnits.Read(x)))
			fields := a.Have(
				"the constants and the closed constants are subfields, the closed constants a field",
				"subfield(X.ambient, X.constants) ∧ "+
					"subfield(X.ambient, algebraic_elements(X.ambient, X.constants)) ∧ "+
					"field_on(«constantField»)",
				By(
					smooth_curve.GeometricCurveFunctionsSubfield.Read(x),
					smooth_curve.GeometricCurveSmooth.Read(x),
					At(curve_constant_extension.CurveChartsInField.Read(ambient),
						a.Term("X.functions"), a.Term("X.constants"), a.Term("X.chart0"), a.Term("X.chart1"),
						a.Term("X.overlap"), a.Term("X.coordinate")),
					At(algebraic_element.AlgebraicElementsSubfield.Read(ambient), a.Term("X.constants")),
					At(field.SubfieldFieldOn.Read(ambient), a.Term("algebraic_elements(X.ambient, X.constants)"))))
			closed := a.Have(
				"the closed constants are an algebraically closed field",
				"algebraically_closed_field(«constantField»)",
				By(
					fields,
					smooth_curve.GeometricCurveAmbientClosed.Read(x),
					At(algebraic_closure.AlgebraicElementsClosed.Read(ambient), a.Term("X.constants")),
					At(algebraic_closure.AlgebraicallyClosedDef, a.Term("«constantField»")),
					field.RestrictFieldDef))
			additive := a.Have(
				"the additive group of the sections is the group of n-th roots of unity of the closed constants",
				"module_additive_group(etale_roots_of_unity(«separableField», n, «geometricBase»)) = "+
					"restrict_group(field_units(«constantField»), «constantRoots»(n))",
				Simp(Fwd(module_record.ModuleAdditiveGroupDef)),
				By(sections, group.RestrictGroupDef, field.FieldUnitsDef, field.RestrictFieldDef))
			a.Show(
				"those are n in number and cyclic",
				By(
					additive,
					char,
					closed,
					fields,
					At(roots_of_unity.RootsOfUnityCyclic, a.Term("«constantField»"), n),
					At(
						abelian_torsion.CyclicIsomorphicResidues,
						a.Term("restrict_group(field_units(«constantField»), «constantRoots»(n))"),
						n),
					group.RestrictGroupDef,
					field.RestrictFieldDef))
		})

		// The units have no cohomology above degree one at the curve: the divisor sequence resolves them
		// by the rational units and the divisors, which have no cohomology in positive degree.
		unitsVanish := ctx.Lemma(Statement{
			Binders:    "∀X:geometric_curve_on(A). ∀i:num.",
			Hypotheses: []string{"2 ≤ i"},
			Conclusion: "«unitsCohomology»(i).carrier = {«unitsCohomology»(i).zero}",
		}, func(a *Argument, x Fact, i *Expr[Nat], two Fact) {
			points := site_points.ConservativePointsArePoints.Read(
				curve_etale_site.EtalePlacesConservative.Read(x))
			complexes := a.Conjuncts(
				a.Have(
					"the sections over the curve of the Godement resolutions "+
						"of the rational units and of the divisors are complexes",
					"cochain_complex(int_ring, "+
						"    «godement»(etale_rational_units(«separableField»), «geometricBase»)) ∧ "+
						"cochain_complex(int_ring, "+
						"    godement_complex(int_ring, "+
						"        «etaleSite», "+
						"        «places», "+
						"        «placeLifts», "+
						"        «liftImage», "+
						"        etale_divisors(«separableField»), "+
						"        «divisorPullback», "+
						"        «geometricBase»))",
					By(
						curve_etale_site.EtaleSiteCoverage.Read(x),
						curve_etale_site.CurveEtaleSite.Read(x),
						points,
						curve_etale_sheaves.RationalUnitsPresheaf.Read(x),
						curve_etale_sheaves.DivisorsPresheaf.Read(x),
						godement_complex.GodementComplexes)),
				"the complex of the rational units",
				"and that of the divisors")
			acyclic := a.Have(
				"the rational units have no cohomology from degree "+
					"two on, and the divisors none in positive degree",
				"(∀m:num. "+
					"    2 ≤ m ⇒ "+
					"    «cohomology»(etale_rational_units(«separableField»), m).carrier = "+
					"    {«cohomology»(etale_rational_units(«separableField»), m).zero}) ∧ "+
					"(∀m:num. 1 ≤ m ⇒ «divisorCohomology»(m).carrier = {«divisorCohomology»(m).zero})",
				SplitConj(
					Case(
						"the rational units, Tsen's theorem on the function field",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							positive := b.Have(
								"m is positive",
								"0 < m",
								ByArith(b.Assume()))
							b.Show(
								"their complex is exact in degree m",
								Simp(Fwd(sheaf_cohomology.SheafCohomologyDef), Fwd(cochain_complex.CohomologyClassCarrier)),
								By(
									positive,
									curve_etale_site.CurveEtaleSite.Read(x),
									RationalUnitsAcyclic.Read(x),
									sheaf_cohomology.SheafAcyclicDef,
									b.Unfolded(
										cochain_complex.CohomologyTrivialIffExact.Read(complexes[0]).AsFact().At(m),
										cochain_complex.CochainExactAtDef)))
						})),
					Case(
						"and the divisors",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							positive := b.Have(
								"m is positive",
								"0 < m",
								ByArith(b.Assume()))
							b.Show(
								"their complex is exact in degree m",
								Simp(Fwd(sheaf_cohomology.SheafCohomologyDef), Fwd(cochain_complex.CohomologyClassCarrier)),
								By(
									positive,
									curve_etale_site.CurveEtaleSite.Read(x),
									DivisorsAcyclic.Read(x),
									sheaf_cohomology.SheafAcyclicDef,
									b.Unfolded(
										cochain_complex.CohomologyTrivialIffExact.Read(complexes[1]).AsFact().At(m),
										cochain_complex.CochainExactAtDef)))
						}))))
			a.Show(
				"the divisor sequence is an acyclic resolution of the units",
				By(
					two,
					acyclic,
					curve_etale_site.EtaleSiteCoverage.Read(x),
					curve_etale_site.CurveEtaleSite.Read(x),
					points,
					curve_etale_sheaves.DivisorSequenceExact.Read(x),
					At(
						acyclic_resolution.AcyclicResolutionVanishing,
						a.Term("int_ring"),
						a.Term("«etaleSite»"),
						a.Term("«etaleCovers»"),
						a.Term("«places»"),
						a.Term("«placeLifts»"),
						a.Term("«liftImage»"),
						a.Term("etale_units(«separableField»)"),
						a.Term("«pullback»"),
						a.Term("etale_rational_units(«separableField»)"),
						a.Term("«pullback»"),
						a.Term("etale_divisors(«separableField»)"),
						a.Term("«divisorPullback»"),
						a.Term("«subsheafInclusion»"),
						a.Term("etale_divisor_map(«separableField»)"),
						a.Term("«geometricBase»"),
						i)))
		})

		// An extension p of the Frobenius to the separable closure is a compatible automorphism of the
		// Kummer tower: it keeps the charts, so transports the site, its points, the units and the roots
		// of unity; it commutes with powers; and on the roots of unity over the curve, closed constants, it
		// is the power by the number of constants.
		frobeniusTower := ctx.Lemma(Statement{
			Binders:    "∀X:geometric_curve_on(A). ∀l:num. ∀p:permutation(A).",
			Hypotheses: []string{"«frobeniusExtends»(p)"},
			Conclusion: "«transport»(p).obj(«geometricBase») = «geometricBase» ∧ " +
				"site_transport(int_ring, " +
				"    «etaleSite», " +
				"    «etaleCovers», " +
				"    etale_units(«separableField»), " +
				"    «pullback», " +
				"    «etaleSite», " +
				"    «etaleCovers», " +
				"    etale_units(«separableField»), " +
				"    «pullback», " +
				"    «transport»(p), " +
				"    «unitsMap»(p)) ∧ " +
				"(∀r:num. " +
				"    site_transport(int_ring, " +
				"        «etaleSite», " +
				"        «etaleCovers», " +
				"        «roots»(l, r), " +
				"        «pullback», " +
				"        «etaleSite», " +
				"        «etaleCovers», " +
				"        «roots»(l, r), " +
				"        «pullback», " +
				"        «transport»(p), " +
				"        «unitsMap»(p))) ∧ " +
				"site_points_transport(«etaleSite», " +
				"    «places», " +
				"    «placeLifts», " +
				"    «liftImage», " +
				"    «places», " +
				"    «placeLifts», " +
				"    «liftImage», " +
				"    «transport»(p), " +
				"    «pointMap»(p), " +
				"    «liftMap»(p)) ∧ " +
				"(∀r:num. ∀V:prod(set(A), prod(set(A), set(A))). ∀s:A. " +
				"    V ∈ «etaleSite».objects ∧ s ∈ «roots»(l, r, V).carrier ⇒ " +
				"    permutation_map(p, «subsheafInclusion»(V, s)) = " +
				"    «subsheafInclusion»(«transport»(p).obj(V), permutation_map(p, s))) ∧ " +
				"(∀r:num. ∀V:prod(set(A), prod(set(A), set(A))). ∀s:A. " +
				"    V ∈ «etaleSite».objects ∧ s ∈ etale_units(«separableField», V).carrier ⇒ " +
				"    permutation_map(p, «powerMap»(l ^ r, V, s)) = " +
				"    «powerMap»(l ^ r, «transport»(p).obj(V), permutation_map(p, s))) ∧ " +
				"(∀r:num. ∀V:prod(set(A), prod(set(A), set(A))). ∀s:A. " +
				"    V ∈ «etaleSite».objects ∧ s ∈ «roots»(l, r + 1, V).carrier ⇒ " +
				"    permutation_map(p, «powerMap»(l, V, s)) = " +
				"    «powerMap»(l, «transport»(p).obj(V), permutation_map(p, s))) ∧ " +
				"(∀r:num. ∀s:A. " +
				"    s ∈ «roots»(l, r, «geometricBase»).carrier ⇒ " +
				"    permutation_map(p, s) = " +
				"    «roots»(l, r, «geometricBase»).smul(int_of_num(card(X.constants)), s))",
		}, func(a *Argument, x Fact, l *Expr[Nat], p *Expr[symmetric_group.Permutation[A]], extends Fact) {
			ambient := smooth_curve.GeometricCurveAmbientField.Read(x)
			separable := a.TermAs[FieldOps[A]]("«separableField»")
			chart := a.Have(
				"p keeps the two charts",
				"«chartAutomorphism»(p)",
				By(extends, curve_etale_sheaves.FrobeniusExtensionKeepsCharts.Read(x).At(p)))
			units := a.Have(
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
					"    «unitsMap»(p))",
				By(chart, curve_etale_sheaves.ChartAutomorphismUnitsTransport.Read(x).At(p)))
			powers := a.Have(
				"p commutes with the powers of units, being linear on them",
				Statement{
					Binders: "∀n:num. ∀V:prod(set(A), prod(set(A), set(A))). ∀s:A.",
					Hypotheses: []string{
						"V ∈ «etaleSite».objects",
						"s ∈ etale_units(«separableField», V).carrier",
					},
					Conclusion: "permutation_map(p, monoid_pow(X.ambient.mul, X.ambient.one, s, n)) = " +
						"monoid_pow(X.ambient.mul, X.ambient.one, permutation_map(p, s), n)",
				},
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					V := b.FixAs[siteObject]("V")
					s := b.FixAs[A]("s")
					given := b.Assume()
					linear := b.Have(
						"p is an isomorphism of the units over V onto the units over its image",
						"module_isomorphism(int_ring, "+
							"    etale_units(«separableField», V), "+
							"    etale_units(«separableField», «transport»(p).obj(V)), "+
							"    permutation_map(p))",
						By(given, units, site_isomorphism.SiteTransportDef))
					parts := b.Conjuncts(
						b.Unfolded(linear, module_homomorphism.ModuleIsomorphismDef),
						"p is linear on the units over V",
						"one-to-one",
						"and onto the units over the image")
					b.Show(
						"so it carries n times s, its n-th power, to n times its image",
						By(
							given,
							int_ring.IntegerRingCarrierUniversal,
							module_homomorphism.HomSmul.Read(parts[0]).AsFact().At(b.TermAs[Int]("int_of_num(n)"), s),
							UnitsScalarPower.At(separable, V, n, s),
							At(UnitsScalarPower, separable, b.TermAs[siteObject]("«transport»(p).obj(V)"), n,
								b.TermAs[A]("permutation_map(p, s)"))))
				}))
			constantsIn := a.Have(
				"the closed constants lie in the geometric function field",
				"algebraic_elements(X.ambient, X.constants) ⊆ «geometricField»",
				By(
					smooth_curve.GeometricCurveFunctionsSubfield.Read(x),
					smooth_curve.GeometricCurveSmooth.Read(x),
					At(curve_constant_extension.CurveChartsInField.Read(ambient),
						a.Term("X.functions"), a.Term("X.constants"), a.Term("X.chart0"), a.Term("X.chart1"),
						a.Term("X.overlap"), a.Term("X.coordinate")),
					At(algebraic_element.AlgebraicElementsSubfield.Read(ambient), a.Term("X.constants")),
					At(constant_composite.ConstantCompositeSubfield.Read(ambient), a.Term("X.functions"),
						a.Term("algebraic_elements(X.ambient, X.constants)"))))
			frobenius := a.Have(
				"on the roots of unity over the curve p is the power by the number of constants",
				Statement{
					Binders:    "∀n:num. ∀s:A.",
					Hypotheses: []string{"s ∈ etale_roots_of_unity(«separableField», n, «geometricBase»).carrier"},
					Conclusion: "permutation_map(p, s) = " +
						"etale_roots_of_unity(«separableField», n, «geometricBase»).smul(int_of_num(card(X.constants)), s)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					s := b.FixAs[A]("s")
					root := b.Assume()
					constant := b.Have(
						"s is a closed constant",
						"s ∈ algebraic_elements(X.ambient, X.constants)",
						BySets(root, curve_etale_sheaves.GeometricBaseUnits.Read(x)))
					inField := b.Have(
						"so it lies in the geometric function field",
						"s ∈ «geometricField»",
						BySets(constant, constantsIn))
					power := b.Have(
						"where p is the Frobenius",
						"permutation_map(p, s) = monoid_pow(X.ambient.mul, X.ambient.one, s, card(X.constants))",
						By(extends, inField, constant, geometric_curve.GeometricFrobenius.Read(x)))
					b.Show(
						"and that power is the multiple by the number of constants",
						By(
							power,
							curve_etale_sheaves.EtaleRootsOfUnityDef,
							module_record.RestrictModuleFields,
							UnitsScalarPower.At(
								separable, b.TermAs[siteObject]("«geometricBase»"), b.TermAs[Nat]("card(X.constants)"), s),
							field.RestrictFieldDef))
				}))
			a.Do(SplitConjAll(
				Case(
					"p keeps the curve",
					By(chart, curve_etale_automorphism.ChartAutomorphismActs.Read(x).At(p))),
				Case(
					"transports the units",
					By(units)),
				Case(
					"and the roots of unity of every level",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("r")
						b.Show(
							"p keeps the charts",
							By(
								chart,
								At(curve_etale_sheaves.ChartAutomorphismRootsOfUnityTransport.Read(x), p, b.Term("l ^ r"))))
					})),
				Case(
					"and the points",
					By(chart, curve_etale_automorphism.ChartAutomorphismPointsTransport.Read(x).At(p))),
				Case(
					"it commutes with the inclusion of the roots of unity in the units",
					Basic()),
				Case(
					"it commutes with the power by ℓ^r",
					By(powers)),
				Case(
					"and with the ℓ-th power on roots of unity",
					By(powers, curve_etale_sheaves.EtaleRootsOfUnityDef, module_record.RestrictModuleFields)),
				Case(
					"and is the power by the number of constants on the roots of unity over the curve",
					By(frobenius))))
		})

		return ctx.Theorem(headline, func(a *Argument, x Fact, l *Expr[Nat], prime, coprime Fact) {
			Φ, units := a.UnpackAs[Fun[godementClass, pairClassClass]](
				UnitsGodementFirstCohomology.Read(x), "Φ")
			unitsParts := a.Conjuncts(
				units,
				"Φ is an isomorphism of the first cohomology of the units onto the classes of pairs",
				"carrying each extension of the Frobenius to the Frobenius on the classes")
			// The Kummer tower of the roots of unity of order a power of ℓ.
			powers := a.Have(
				"every power of ℓ is prime to the characteristic",
				"∀r:num. «primeToCharacteristic»(l ^ r)",
				a.ForEach(func(r *Expr[Nat]) Action {
					return By(
						prime,
						coprime,
						curve_etale_first_cohomology.PrimePowerPrimeToCharacteristic.Read(x).At(l, r))
				}))
			kummerSequences := a.Have(
				"at every level the Kummer sequence is exact",
				"∀r:num. "+
					"    site_short_exact(int_ring, "+
					"        «etaleSite», "+
					"        «etaleCovers», "+
					"        «roots»(l, r), "+
					"        «pullback», "+
					"        etale_units(«separableField»), "+
					"        «pullback», "+
					"        etale_units(«separableField»), "+
					"        «pullback», "+
					"        «subsheafInclusion», "+
					"        «powerMap»(l ^ r))",
				By(powers, curve_etale_sheaves.KummerSequenceExact.Read(x)))
			scalar := a.Have(
				"on the units over an object the power by ℓ^r is multiplication by ℓ^r",
				Statement{
					Binders: "∀r:num. ∀V:prod(set(A), prod(set(A), set(A))). ∀s:A.",
					Hypotheses: []string{
						"V ∈ «etaleSite».objects",
						"s ∈ etale_units(«separableField», V).carrier",
					},
					Conclusion: "«powerMap»(l ^ r, V, s) = etale_units(«separableField», V).smul(int_of_num(l ^ r), s)",
				},
				By(UnitsScalarPower, field.RestrictFieldDef))
			step := a.Have(
				"the ℓ-th power takes the ℓ^(r+1)-th roots of unity to the ℓ^r-th, as multiplication by ℓ",
				Statement{
					Binders: "∀r:num. ∀V:prod(set(A), prod(set(A), set(A))). ∀s:A.",
					Hypotheses: []string{
						"V ∈ «etaleSite».objects",
						"s ∈ «roots»(l, r + 1, V).carrier",
					},
					Conclusion: "«powerMap»(l, V, s) ∈ «roots»(l, r, V).carrier ∧ " +
						"«powerMap»(l, V, s) = etale_units(«separableField», V).smul(int_of_num(l), s)",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					V := b.FixAs[siteObject]("V")
					s := b.FixAs[A]("s")
					given := b.Assume()
					b.Show(
						"ℓ^(r+1) is ℓ·ℓ^r, and the power is the multiple",
						By(
							given,
							site.ModulePresheafModule.Read(
								site.ModuleSheafPresheaf.Read(curve_etale_sheaves.UnitsSheaf.Read(x))).AsFact().At(
								V),
							nat_arith.NatPow,
							nat_arith.Add1.At(r),
							curve_etale_first_cohomology.RootsOfUnityPowerIn.At(b.TermAs[FieldOps[A]]("«separableField»"), V,
								b.TermAs[Nat]("l ^ r"), l, s),
							UnitsScalarPower,
							field.RestrictFieldDef))
				}))
			roots := a.Have(
				"the units over the curve have every ℓ^r-th root",
				Statement{
					Binders:    "∀r:num. ∀s:A.",
					Hypotheses: []string{"s ∈ etale_units(«separableField», «geometricBase»).carrier"},
					Conclusion: "∃t:A. " +
						"    t ∈ etale_units(«separableField», «geometricBase»).carrier ∧ " +
						"    «powerMap»(l ^ r, «geometricBase», t) = s",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("r")
					s := b.FixAs[A]("s")
					unit := b.Assume()
					positive := b.Have(
						"ℓ^r is positive",
						"0 < l ^ r",
						ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
					b.Show(
						"the closed constants being algebraically closed",
						By(
							positive,
							unit,
							curve_etale_first_cohomology.GeometricBaseUnitRoots.Read(x).At(b.TermAs[Nat]("l ^ r"), s)))
				}))
			cyclic := a.Have(
				"the ℓ^r-th roots of unity over the curve are cyclic of order ℓ^r",
				"∀r:num. "+
					"    group_isomorphic(module_additive_group(«roots»(l, r, «geometricBase»)), "+
					"        cyclic_power_group(l ^ r, 1))",
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					b.Show(
						"ℓ^r is prime to the characteristic",
						By(powers.At(r), At(Read(rootsCyclic, x), b.Term("l ^ r"))))
				}))
			// The classes of pairs with their degree, and those of degree zero.
			frobeniusHom := a.Have(
				"the Frobenius is an endomorphism of the classes of pairs",
				"group_homomorphism(«geometricPic», «geometricPic», «frobeniusOnClasses»)",
				By(geometric_curve.GeometricPicZeroGroup.Read(x), group_homomorphism.GroupIsomorphismDef))
			degreeOnto := a.Have(
				"every integer is the degree of a class",
				"∀z:int. ∃x:set(prod(set(A), set(A))). x ∈ «geometricPic».carrier ∧ «classDegree»(x) = z",
				BySets(geometric_curve.GeometricClassDegree.Read(x)))
			degreeZero := a.Have(
				"the classes of degree zero are the kernel of the degree",
				"«geometricPicZero».carrier = "+
					"{x:set(prod(set(A), set(A))) | x ∈ «geometricPic».carrier ∧ «classDegree»(x) = &0}",
				By(
					geometric_curve.GeometricClassDegree.Read(x),
					At(
						group_homomorphism.GroupKernelDef,
						a.Term("int_of_num(0)"),
						a.Term("«geometricPic».carrier"),
						a.Term("«classDegree»"))))
			picZero := a.Have(
				"the group of classes of degree zero is the restriction of the group of classes",
				"restrict_group(«geometricPic», «geometricPicZero».carrier) = «geometricPicZero»",
				By(group.RestrictGroupDef, curve_degree.CurvePicGroupDef, curve_degree.CurvePicZeroGroupDef))
			tate := a.Have(
				"they have finite ℓ-torsion, are ℓ-divisible, and have a Tate module of rank 2g",
				"finite(group_torsion(restrict_group(«geometricPic», «geometricPicZero».carrier), l)) ∧ "+
					"(∀x:set(prod(set(A), set(A))). "+
					"    x ∈ «geometricPicZero».carrier ⇒ "+
					"    ∃y:set(prod(set(A), set(A))). "+
					"        y ∈ «geometricPicZero».carrier ∧ "+
					"        monoid_pow(«geometricPic».mul, «geometricPic».one, y, l) = x) ∧ "+
					"(∃e:(num → num → set(prod(set(A), set(A)))). "+
					"    indexed_module_basis(adic_integer_ring(l), "+
					"        tate_module(restrict_group(«geometricPic», «geometricPicZero».carrier), l), "+
					"        2 * «genus», "+
					"        e))",
				By(
					picZero,
					prime,
					coprime,
					curve_tate_module.GeometricPicZeroTateRank.Read(x).At(l),
					curve_tate_module.GeometricPicZeroDivisible.Read(x).At(l)))
			// The Kummer cohomology of the étale site at the curve.
			kummer := a.Conjuncts(
				GroupPremises(
					prime,
					curve_etale_site.CurveEtaleSite.Read(x),
					curve_etale_site.EtalePlacesConservative.Read(x),
					kummerSequences,
					scalar,
					step,
					roots,
					cyclic,
					Read(unitsVanish, x),
					geometric_curve.GeometricPicZeroGroup.Read(x),
					frobeniusHom,
					geometric_curve.GeometricClassDegree.Read(x),
					degreeOnto,
					degreeZero,
					tate,
					unitsParts[0],
					At(
						site_kummer_cohomology.SiteAdicKummerCohomology,
						a.Term("«etaleSite»"),
						a.Term("«etaleCovers»"),
						a.Term("«places»"),
						a.Term("«placeLifts»"),
						a.Term("«liftImage»"),
						a.Term("etale_units(«separableField»)"),
						a.Term("«pullback»"),
						a.Term("λr:num. «roots»(l, r)"),
						a.Term("λr:num. «pullback»"),
						a.Term("λr:num. «subsheafInclusion»"),
						a.Term("λr:num. «powerMap»(l ^ r)"),
						a.Term("«powerMap»(l)"),
						a.Term("«geometricBase»"),
						l,
						a.Term("card(X.constants)"),
						a.Term("2 * «genus»"),
						a.Term("«geometricPic»"),
						a.Term("«geometricPicZero».carrier"),
						a.Term("«classDegree»"),
						Φ,
						a.Term("«frobeniusOnClasses»"))),
				"at each level: degrees zero to two, nothing above, "+
					"and the first the ℓ^r-torsion with its Frobenius",
				"the ℓ-adic cohomology in degree zero is free of rank one",
				"in degree one of rank 2g",
				"in degree two of rank one",
				"the ℓ-adic first cohomology is the Tate module with its Frobenius",
				"the ℓ-adic Frobenius in degrees zero and two")
			// An extension p of the Frobenius, as a compatible automorphism of the tower.
			tower := func(b *Argument) (Term, Term, Term, Term) {
				return b.Term("«transport»(p)"),
					b.Term("«unitsMap»(p)"),
					b.Term("«pointMap»(p)"),
					b.Term("«liftMap»(p)")
			}
			// What the tower asks of an extension p of the Frobenius: it is a compatible automorphism, and Φ
			// carries its transport on the first cohomology of the units to the Frobenius on the classes.
			extension := func(b *Argument, p *Expr[symmetric_group.Permutation[A]], extends Fact) (Fact, Fact) {
				automorphism := b.Simplified(GroupPremises(extends, Read(frobeniusTower, x).At(l, p)))
				onClasses := b.Have(
					"Φ carries the transport by p to the Frobenius on the classes",
					Statement{
						Binders: "∀κ:set(num → " +
							"        set(prod(num, num → prod(set(A), A → A)) → " +
							"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
						Hypotheses: []string{"κ ∈ «unitsCohomology»(1).carrier"},
						Conclusion: "Φ(«transportOnCohomology»(p, etale_units(«separableField»), 1, κ)) = " +
							"«frobeniusOnClasses»(Φ(κ))",
					},
					By(extends, unitsParts[1].At(p)))
				return automorphism, onClasses
			}
			a.Do(SplitConjAll(
				Case(
					"at each level",
					Derive(func(b *Argument) {
						r := b.FixAs[Nat]("r")
						level := b.Conjuncts(
							kummer[0].At(r),
							"degree zero is cyclic of order ℓ^r",
							"degree one a product of 2g such",
							"degree two cyclic",
							"nothing above two",
							"degree one is the ℓ^r-torsion, compatibly with the Frobenius",
							"the Frobenius in degrees zero and two")
						ψ, torsion := b.UnpackAs[Fun[godementClass, pairClassClass]](level[4], "ψ")
						torsionParts := b.Conjuncts(
							torsion,
							"ψ is an isomorphism onto the ℓ^r-torsion",
							"carrying the Frobenius")
						b.Do(SplitConjAll(
							Case(
								"degree zero",
								By(level[0])),
							Case(
								"degree one",
								By(level[1])),
							Case(
								"degree two",
								By(level[2])),
							Case(
								"nothing above",
								By(level[3])),
							Case(
								"the first cohomology is the ℓ^r-torsion of the classes of degree zero",
								Derive(func(c *Argument) {
									c.Take(ψ)
									c.Do(SplitConj(
										Case(
											"ψ is an isomorphism onto it",
											By(picZero, torsionParts[0])),
										Case(
											"carrying each extension of the Frobenius to the Frobenius on classes",
											Derive(func(d *Argument) {
												p := d.FixAs[symmetric_group.Permutation[A]]("p")
												d.FixAs[godementClass]("κ")
												given := d.Assume()
												Θ, θ, β, ν := tower(d)
												d.Show(
													"the extension is a compatible automorphism of the tower",
													By(given, Read(frobeniusTower, x).At(l, p), unitsParts[1].At(p), torsionParts[1].At(Θ, θ, β, ν)))
											}))))
								})),
							Case(
								"the Frobenius in degrees zero and two",
								Derive(func(c *Argument) {
									p := c.FixAs[symmetric_group.Permutation[A]]("p")
									κ := c.FixAs[godementClass]("κ")
									extends := c.Assume()
									automorphism, onClasses := extension(c, p, extends)
									Θ, θ, β, ν := tower(c)
									degrees := c.Conjuncts(
										GroupPremises(automorphism, onClasses, level[5].At(Θ, θ, β, ν, κ)),
										"in degree zero the transport of κ is its multiple by the number of constants",
										"in degree two it is κ")
									c.Do(SplitConj(
										Case(
											"in degree zero the number of constants",
											By(degrees[0])),
										Case(
											"in degree two the identity",
											By(degrees[1]))))
								}))))
					})),
				Case(
					"the ℓ-adic cohomology in degree zero",
					By(kummer[1])),
				Case(
					"in degree one",
					By(kummer[2])),
				Case(
					"in degree two",
					By(kummer[3])),
				Case(
					"the ℓ-adic first cohomology is the Tate module",
					Derive(func(b *Argument) {
						ψ, iso := b.UnpackAs[Fun[adicClass, Fun[Nat, pairClassClass]]](kummer[4], "ψ")
						isoParts := b.Conjuncts(
							iso,
							"ψ is an isomorphism onto the Tate module",
							"carrying the Frobenius")
						b.Take(ψ)
						b.Do(SplitConj(
							Case(
								"of the classes of degree zero",
								By(picZero, isoParts[0])),
							Case(
								"carrying each extension of the Frobenius to the Frobenius on the Tate module",
								Derive(func(c *Argument) {
									p := c.FixAs[symmetric_group.Permutation[A]]("p")
									c.FixAs[adicClass]("s")
									given := c.Assume()
									Θ, θ, β, ν := tower(c)
									c.Show(
										"the extension is a compatible automorphism of the tower",
										By(given, Read(frobeniusTower, x).At(l, p), unitsParts[1].At(p), isoParts[1].At(Θ, θ, β, ν)))
								}))))
					})),
				Case(
					"the ℓ-adic Frobenius in degrees zero and two",
					Derive(func(b *Argument) {
						p := b.FixAs[symmetric_group.Permutation[A]]("p")
						s := b.FixAs[adicClass]("s")
						extends := b.Assume()
						automorphism, onClasses := extension(b, p, extends)
						Θ, θ, β, ν := tower(b)
						degrees := b.Conjuncts(
							GroupPremises(automorphism, onClasses, kummer[5].At(Θ, θ, β, ν, s)),
							"in degree zero the transport of s is its multiple by the number of constants",
							"in degree two it is s")
						b.Do(SplitConj(
							Case(
								"in degree zero the number of constants",
								By(degrees[0])),
							Case(
								"in degree two the identity",
								By(degrees[1]))))
					}))))
		})
	}),

	Reading: "Everything here is proved by counting and on the curve: no Jacobian enters, " +
		"and the statement does not depend on the trace of the Frobenius on the Tate module. " +
		"The coefficients are the roots of unity and the Frobenius the arithmetic one, which " +
		"is the form the proof produces; with constant coefficients and the geometric " +
		"Frobenius the degrees zero and two exchange their roles. The genus is that of the " +
		"curve over its finite field of constants. The cohomology is the cohomology of the " +
		"Godement resolution along the geometric points, at the terminal object of the site, " +
		"whose objects are a basis of the étale schemes over the curve and not all of them.",
})}
