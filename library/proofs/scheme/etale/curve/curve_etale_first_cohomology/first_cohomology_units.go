// first_cohomology_units.go — the first cohomology of the units on the
// geometric curve: the group of classes of invertible pairs, a divisor going
// to the class of its pair, compatibly with every extension of the
// Frobenius.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FrobeniusDivisorPair — the pair of the divisor carried along an extension
// of the geometric Frobenius is the image under the Frobenius of the pair of
// the divisor. On the points of the divisor's support, pairs of ideals of the
// charts inside the geometric function field, p transports as the Frobenius
// does, so the carried divisor is the divisor carried along the Frobenius, a
// chart automorphism of the geometric curve (GeometricFrobeniusChartAutomorphism),
// which carries pairs of divisors as it carries divisors (DivisorPairImage).
var FrobeniusDivisorPair = frobeniusDivisorPairThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusDivisorPair",
	Key:  "prop_ff7b609f868ef864",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A). ∀D:(prod(set(A), set(A)) → int).",
		Hypotheses: []string{
			"«frobeniusExtends»(p)",
			"«geometricDivisor»(D)",
		},
		Conclusion: "«geometricDivisorPair»(λQ:prod(set(A), set(A)). " +
			"        D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))) = " +
			"lattice_pair_image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), " +
			"    «geometricDivisorPair»(D))",
	}, func(
		a *Argument,
		x Fact,
		p *Expr[symmetric_group.Permutation[A]],
		extends Fact,
		D *Arrow[pairClassPoint, Int],
		divisor Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		sub := curveX.Subfield
		curve := curveX.Smooth
		functionField := a.TermAs[FieldOps[A]]("restrict_field(X.ambient, «geometricField»)")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		chart0, chart1, overlap :=
			a.TermAs[Set[A]]("«geometricChart0»"),
			a.TermAs[Set[A]]("«geometricChart1»"),
			a.TermAs[Set[A]]("«geometricOverlap»")
		frobenius := a.TermAs[Fun[A, A]](
			"permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants))")
		carried := a.TermAs[Fun[pairClassPoint, Int]](
			"λQ:prod(set(A), set(A)). D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))")
		geo := a.Conjuncts(
			GroupPremises(sub, curve, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
			"the geometric field is a subfield of M",
			"the geometric function field is a field",
			"over it the geometric curve lies over its line",
			"the overlap lies in the geometric field",
			"the overlap is biaffine")
		fieldG, overLine := geo[1], geo[2]
		ring := a.Have(
			"the ring of the geometric function field is the geometric ring",
			"field_ring(restrict_field(X.ambient, «geometricField»)) = «geometricRing»",
			By(field.RestrictFieldRing.At(
				a.TermAs[FieldOps[A]]("X.ambient"), a.TermAs[Set[A]]("«geometricField»"))))
		automorphism := a.Have(
			"the Frobenius is a chart automorphism of the geometric curve",
			"chart_automorphism(restrict_field(X.ambient, «geometricField»), "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    «geometricOverlap», "+
				"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)))",
			By(geometric_curve.GeometricFrobeniusChartAutomorphism.Read(x)))
		frobeniusOn := a.Conjuncts(
			extends,
			"p is an automorphism of the separable closure",
			"which is the Frobenius on the geometric function field")[1]
		agree := a.Have(
			"at a point of the support of D, p transports as the Frobenius does",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"P ∈ fun_support(int_of_num(0), D)"},
				Conclusion: "lattice_pair_image(permutation_map(p), P) = " +
					"lattice_pair_image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), P)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[pairClassPoint]("P")
				point := b.Assume()
				geometricRing := b.TermAs[RingOps[A]]("«geometricRing»")
				invertible := b.Have(
					"the point is a regular point of the geometric curve, so an invertible pair",
					"invertible_lattice_pair(«geometricRing», "+
						"    «geometricChart0», "+
						"    «geometricChart1», "+
						"    «geometricOverlap», "+
						"    P)",
					By(
						point,
						divisor,
						functions.FunSupportDef,
						curve_degree.CurveDivisorDef.At(geometricRing, constants, chart0, chart1, overlap, D),
						lattice_pair_twist.BiaffineRegularPointDef.At(
							geometricRing, constants, chart0, chart1, overlap, P)))
				inField := b.Have(
					"so its ideals lie in the geometric function field",
					"fst(P) ⊆ «geometricField» ∧ snd(P) ⊆ «geometricField»",
					By(
						invertible,
						ring,
						invertible_lattice_pair.InvertibleChartsInField.Read(fieldG).At(chart0, chart1, overlap, P),
						field.RestrictFieldDef.At(
							b.TermAs[FieldOps[A]]("X.ambient"), b.TermAs[Set[A]]("«geometricField»"))))
				images := b.Have(
					"there p is the Frobenius, so the two images of each ideal agree",
					"image(permutation_map(p), fst(P)) = "+
						"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), fst(P)) ∧ "+
						"image(permutation_map(p), snd(P)) = "+
						"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), snd(P))",
					BySets(inField, frobeniusOn))
				b.Show(
					"a transport is the pair of the images",
					By(
						images,
						invertible_lattice_pair.LatticePairImageDef.At(b.TermAs[Fun[A, A]]("permutation_map(p)"), P),
						invertible_lattice_pair.LatticePairImageDef.At(frobenius, P)))
			}))
		values := a.Have(
			"the carried divisor takes at the Frobenius image of "+
				"a point of D's support the multiplicity of D there",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"P ∈ fun_support(int_of_num(0), D)"},
				Conclusion: "D(lattice_pair_image(permutation_map(permutation_inverse(p)), " +
					"        lattice_pair_image( " +
					"            permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), P))) = " +
					"D(P)",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[pairClassPoint]("P")
				point := b.Assume()
				b.Show(
					"the Frobenius image is the transport along p, which the inverse undoes",
					By(Normalized, point, agree.At(P), invertible_lattice_pair.LatticePairImageInverse.At(p, P)))
			}))
		support := a.Have(
			"the support of the carried divisor is the Frobenius image of D's support",
			"fun_support(int_of_num(0), "+
				"    λQ:prod(set(A), set(A)). "+
				"        D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))) = "+
				"image(lattice_pair_image( "+
				"        permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants))), "+
				"    fun_support(int_of_num(0), D))",
			BySets(
				agree,
				functions.FunSupportDef,
				At(
					invertible_lattice_pair.LatticePairImageMember,
					p,
					a.TermAs[Set[pairClassPoint]]("fun_support(int_of_num(0), D)")),
				At(invertible_lattice_pair.LatticePairImageInverse, p)))
		over := a.Have(
			"D is a divisor of the geometric curve over its line",
			"curve_divisor(field_ring(restrict_field(X.ambient, «geometricField»)), "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    «geometricOverlap», "+
				"    D)",
			By(divisor, ring))
		a.Show(
			"the Frobenius, a chart automorphism, carries the pair of D to the pair of D carried along it",
			By(
				fieldG,
				overLine,
				automorphism,
				over,
				support,
				values,
				ring,
				curve_degree.DivisorPairImage.At(
					functionField, constants, chart0, chart1, overlap, t, frobenius, D, carried)))
	}),
})}

// FrobeniusDivisorConnecting — the action of an extension of the geometric
// Frobenius on the first cohomology of the units carries the connecting image
// of a divisor of the curve to the connecting image of the divisor carried
// along it. This is CechTransport's clause for connecting maps, read at the
// divisor sequence on both sides with the transports of the units, the
// rational units and the divisors along p, at the curve, which the transport
// fixes: the inclusion of the units commutes with p, and the divisor of the
// image of a function is the carried divisor (FrobeniusDivisorMap).
var FrobeniusDivisorConnecting = frobeniusDivisorConnectingThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusDivisorConnecting",
	Key:  "prop_797dc567e9511b93",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A). ∀D:(prod(set(A), set(A)) → int).",
		Hypotheses: []string{
			"«frobeniusExtends»(p)",
			"D ∈ etale_divisors(«separableField», «geometricBase»).carrier",
		},
		Conclusion: "«carried» ∈ etale_divisors(«separableField», «geometricBase»).carrier ∧ " +
			"«transportOnFirst»(p, etale_units(«separableField»), «divisorConnecting»(D)) = " +
			"«divisorConnecting»(«carried»)",
		Abbrev: Abbrev{
			// D carried along p.
			{Name: "carried", Text: "λQ:prod(set(A), set(A)). " +
				"    D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))"},
		},
	}, func(
		a *Argument,
		x Fact,
		p *Expr[symmetric_group.Permutation[A]],
		extends Fact,
		D *Arrow[pairClassPoint, Int],
		divisor Fact,
	) {
		_, acts, _ := curve_etale_sheaves.ReadFrobeniusActs(a, x, p, extends)
		fixed := acts[6]
		site := a.Have(
			"the site is a coverage, the curve one of its objects, and the units a presheaf of modules",
			"coverage(«etaleSite», «etaleCovers») ∧ "+
				"«geometricBase» ∈ «etaleSite».objects ∧ "+
				"module_site_presheaf(int_ring, «etaleSite», etale_units(«separableField»), «pullback»)",
			By(
				curve_etale_site.CurveEtaleSite.Read(x),
				cech_complex.DecomposableCoverageDef,
				curve_etale_sheaves.MultiplicativeSheaves.Read(x).At(a.TermAs[Nat]("0")),
				site.ModuleSiteSheafDef))
		transports := a.Have(
			"p transports the units, the rational units and the divisors",
			"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    curve_etale_automorphism(«separableField», p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)) ∧ "+
				"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_rational_units(«separableField»), "+
				"    «pullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_rational_units(«separableField»), "+
				"    «pullback», "+
				"    curve_etale_automorphism(«separableField», p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)) ∧ "+
				"site_transport(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_divisors(«separableField»), "+
				"    «divisorPullback», "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_divisors(«separableField»), "+
				"    «divisorPullback», "+
				"    curve_etale_automorphism(«separableField», p), "+
				"    λU:prod(set(A), prod(set(A), set(A))). "+
				"    λD:(prod(set(A), set(A)) → int). "+
				"    λQ:prod(set(A), set(A)). "+
				"        D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q)))",
			By(
				extends,
				curve_etale_sheaves.FrobeniusUnitsTransport.Read(x).At(p),
				curve_etale_sheaves.FrobeniusRationalUnitsTransport.Read(x).At(p),
				curve_etale_sheaves.FrobeniusDivisorsTransport.Read(x).At(p)))
		exact := a.Have(
			"the divisor sequence is exact",
			"site_short_exact(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    etale_rational_units(«separableField»), "+
				"    «pullback», "+
				"    etale_divisors(«separableField»), "+
				"    «divisorPullback», "+
				"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u, "+
				"    etale_divisor_map(«separableField»))",
			By(curve_etale_sheaves.DivisorSequenceExact.Read(x)))
		divisorMap := a.Have(
			"the divisor of the image of a function is its divisor carried along p",
			Statement{
				Binders: "∀W:prod(set(A), prod(set(A), set(A))). ∀s:A.",
				Hypotheses: []string{
					"W ∈ «etaleSite».objects",
					"s ∈ etale_rational_units(«separableField», W).carrier",
				},
				Conclusion: "(λQ:prod(set(A), set(A)). " +
					"    etale_divisor_map(«separableField», " +
					"        W, " +
					"        s, " +
					"        lattice_pair_image(permutation_map(permutation_inverse(p)), Q))) = " +
					"etale_divisor_map(«separableField», " +
					"    curve_etale_automorphism(«separableField», p).obj(W), " +
					"    permutation_map(p, s))",
			},
			By(extends, At(Read(curve_etale_sheaves.FrobeniusDivisorMap, x), p)))
		cech := a.Conjuncts(
			GroupPremises(
				site,
				transports,
				At(
					cech_transport.CechTransport.Inst(
						TypeBinder.BindB[Int](),
						TypeBinder.BindA[siteObject](),
						TypeBinder.BindM[siteArrow](),
						TypeBinder.BindD[A](),
						TypeBinder.BindE[A](),
						TypeBinder.BindH[A](),
						TypeBinder.BindI[A](),
						TypeBinder.BindZ[A](),
						TypeBinder.BindN[pairClassDivisor](),
						TypeBinder.BindG[pairClassDivisor]()),
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("curve_etale_automorphism(«separableField», p)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"),
					a.Term("«geometricBase»"))),
			"the transport is an isomorphism of the first cohomology of the units",
			"compatible with composites",
			"with maps of presheaves",
			"and with connecting maps",
			"and trivial along a natural transformation from the identity")
		connecting := a.Have(
			"so the transport of the connecting image of D is the connecting image of D carried along p",
			"«transportOnFirst»(p, etale_units(«separableField»), «divisorConnecting»(D)) = "+
				"«divisorConnecting»(«carried»)",
			By(
				divisor,
				fixed,
				exact,
				transports,
				divisorMap,
				cech[3].At(
					a.Term("etale_rational_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("etale_divisors(«separableField»)"),
					a.Term("«divisorPullback»"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). λu:A. u"),
					a.Term("etale_divisor_map(«separableField»)"),
					a.Term("etale_rational_units(«separableField»)"),
					a.Term("«pullback»"),
					a.Term("etale_divisors(«separableField»)"),
					a.Term("«divisorPullback»"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). λu:A. u"),
					a.Term("etale_divisor_map(«separableField»)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). permutation_map(p)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). "+
						"λD:(prod(set(A), set(A)) → int). "+
						"λQ:prod(set(A), set(A)). "+
						"    D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))"),
					D)))
		divisors := a.Have(
			"the carrying is an isomorphism of the divisors of the curve, which the transport fixes",
			"module_isomorphism(int_ring, "+
				"    etale_divisors(«separableField», «geometricBase»), "+
				"    etale_divisors(«separableField», «geometricBase»), "+
				"    λD:(prod(set(A), set(A)) → int). λQ:prod(set(A), set(A)). "+
				"        D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q)))",
			By(
				fixed,
				site,
				transports,
				curve_etale_sheaves.SiteTransportClauses(
					a.Term("int_ring"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_divisors(«separableField»)"),
					a.Term("«divisorPullback»"),
					a.Term("«etaleSite»"),
					a.Term("«etaleCovers»"),
					a.Term("etale_divisors(«separableField»)"),
					a.Term("«divisorPullback»"),
					a.Term("curve_etale_automorphism(«separableField», p)"),
					a.Term("λU:prod(set(A), prod(set(A), set(A))). "+
						"λD:(prod(set(A), set(A)) → int). "+
						"λQ:prod(set(A), set(A)). "+
						"    D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))"))))
		a.Show(
			"the carried divisor is a divisor of the curve, and the connecting images correspond",
			By(
				connecting,
				divisor,
				divisors,
				At(
					module_homomorphism.ModuleIsomorphismDef,
					a.Term("int_ring"),
					a.Term("etale_divisors(«separableField», «geometricBase»)"),
					a.Term("etale_divisors(«separableField», «geometricBase»)"),
					a.Term(
						"λE:(prod(set(A), set(A)) → int). λQ:prod(set(A), set(A)). "+
							"    E(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))")),
				At(
					module_homomorphism.ModuleHomomorphismDef,
					a.Term("int_ring"),
					a.Term("etale_divisors(«separableField», «geometricBase»)"),
					a.Term("etale_divisors(«separableField», «geometricBase»)"),
					a.Term(
						"λE:(prod(set(A), set(A)) → int). λQ:prod(set(A), set(A)). "+
							"    E(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))"))))
	}),
})}

// FirstCohomologyOfUnits — On the geometric curve the units have the nonzero constants as sections, and their first cohomology is the group of classes of invertible lattice pairs, the class of the pair of a divisor being the image of the divisor, compatibly with the Frobenius.
var FirstCohomologyOfUnits = firstCohomologyOfUnitsThm{family.Add(registry.ProofEntry{
	Name: "FirstCohomologyOfUnits",
	Key:  "prop_cb1ad17ceea78ae2",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "etale_units(«separableField», «geometricBase»).carrier = " +
			"algebraic_elements(X.ambient, X.constants) ∖ {X.ambient.zero} ∧ " +
			"(∃ψ:(set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                prod(num, " +
			"                    num → " +
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                A)) → " +
			"        set(prod(set(A), set(A)))). " +
			"    module_isomorphism(int_ring, " +
			"        «firstCohomology»(etale_units(«separableField»), «geometricBase»), " +
			"        group_integer_module(«geometricPic»), " +
			"        ψ) ∧ " +
			"    (∀D:(prod(set(A), set(A)) → int). " +
			"        D ∈ etale_divisors(«separableField», «geometricBase»).carrier ⇒ " +
			"        ψ(«divisorConnecting»(D)) = " +
			"        «geometricClass»(curve_divisor_pair(«geometricRing», " +
			"                «geometricChart0», " +
			"                «geometricChart1», " +
			"                «geometricOverlap», " +
			"                D))) ∧ " +
			"    (∀p:permutation(A). " +
			"    ∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                prod(num, " +
			"                    num → " +
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                A)). " +
			"        «frobeniusExtends»(p) ∧ " +
			"        γ ∈ «firstCohomology»(etale_units(«separableField»), «geometricBase»).carrier ⇒ " +
			"        ψ(«transportOnFirst»(p, etale_units(«separableField»), γ)) = «frobeniusOnClasses»(ψ(γ))))",
	}, func(
		a *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		sub := curveX.Subfield
		curve := curveX.Smooth
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		chart0, chart1, overlap :=
			a.TermAs[Set[A]]("«geometricChart0»"),
			a.TermAs[Set[A]]("«geometricChart1»"),
			a.TermAs[Set[A]]("«geometricOverlap»")
		geo := a.Conjuncts(
			GroupPremises(sub, curve, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
			"the geometric field is a subfield of M",
			"the geometric function field is a field",
			"over it the geometric curve lies over its line",
			"the overlap lies in the geometric field",
			"the overlap is biaffine")
		fieldG, overLine := geo[1], geo[2]
		ringG := a.Have(
			"the ring of the geometric function field is the geometric ring",
			"field_ring(«geometricFunctionField») = «geometricRing»",
			By(field.RestrictFieldRing.At(
				a.TermAs[FieldOps[A]]("X.ambient"), a.TermAs[Set[A]]("«geometricField»"))))
		units := a.Have(
			"the units over the curve are the nonzero closed constants",
			"etale_units(«separableField», «geometricBase»).carrier = "+
				"algebraic_elements(X.ambient, X.constants) ∖ {X.ambient.zero}",
			By(curve_etale_sheaves.GeometricBaseUnits.Read(x)))
		connecting := a.Conjuncts(
			GroupPremises(DivisorConnectingOnto.Read(x)),
			"the connecting map is a homomorphism",
			"onto the first cohomology of the units",
			"whose kernel is the divisors of functions")
		onto := a.Have(
			"every class of the units is the connecting image of a divisor",
			"image(«divisorConnecting», etale_divisors(«separableField», «geometricBase»).carrier) = "+
				"«firstCohomology»(etale_units(«separableField»), «geometricBase»).carrier",
			By(connecting[1]))
		classes := a.Conjuncts(
			GroupPremises(DivisorPairClassMap.Read(x)),
			"the class of the pair is a homomorphism",
			"onto the classes of invertible pairs",
			"whose kernel is the divisors of functions")
		members := a.Conjuncts(
			GroupPremises(curve_etale_sheaves.GeometricBaseDivisors.Read(x)),
			"the divisors of the curve as an object are its divisors",
			"which add coefficient by coefficient",
			"the divisor of a function is its divisor on the curve",
			"the rational units are the nonzero functions")[0]
		isomorphism := a.Have(
			"the two maps induce an isomorphism ψ, which commutes with the Frobenius",
			"∃ψ:(set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
				"                prod(num, "+
				"                    num → "+
				"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
				"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
				"                A)) → "+
				"        set(prod(set(A), set(A)))). "+
				"    module_isomorphism(int_ring, "+
				"        «firstCohomology»(etale_units(«separableField»), «geometricBase»), "+
				"        group_integer_module(«geometricPic»), "+
				"        ψ) ∧ "+
				"    (∀D:(prod(set(A), set(A)) → int). "+
				"        D ∈ etale_divisors(«separableField», «geometricBase»).carrier ⇒ "+
				"        ψ(«divisorConnecting»(D)) = «geometricClass»(«geometricDivisorPair»(D))) ∧ "+
				"    (∀p:permutation(A). "+
				"    ∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
				"                prod(num, "+
				"                    num → "+
				"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
				"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
				"                A)). "+
				"        «frobeniusExtends»(p) ∧ "+
				"        γ ∈ «firstCohomology»(etale_units(«separableField»), «geometricBase»).carrier ⇒ "+
				"        ψ(«transportOnFirst»(p, etale_units(«separableField»), γ)) = «frobeniusOnClasses»(ψ(γ)))",
			Derive(func(b *Argument) {
				psi, induced := b.Obtain(
					"two homomorphisms onto, from the divisors, with one kernel, induce an isomorphism ψ",
					"∃ψ:(set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), "+
						"                prod(num, "+
						"                    num → "+
						"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), "+
						"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → "+
						"                A)) → "+
						"        set(prod(set(A), set(A)))). "+
						"    module_isomorphism(int_ring, "+
						"        «firstCohomology»(etale_units(«separableField»), «geometricBase»), "+
						"        group_integer_module(«geometricPic»), "+
						"        ψ) ∧ "+
						"    (∀D:(prod(set(A), set(A)) → int). "+
						"        D ∈ etale_divisors(«separableField», «geometricBase»).carrier ⇒ "+
						"        ψ(«divisorConnecting»(D)) = «geometricClass»(«geometricDivisorPair»(D)))",
					By(
						connecting[0],
						connecting[1],
						connecting[2],
						classes[0],
						classes[1],
						classes[2],
						At(
							module_homomorphism.CommonKernelIsomorphism,
							b.Term("int_ring"),
							b.Term("etale_divisors(«separableField», «geometricBase»)"),
							b.Term("«firstCohomology»(etale_units(«separableField»), «geometricBase»)"),
							b.Term("group_integer_module(«geometricPic»)"),
							b.Term("«divisorConnecting»"),
							b.Term("λD:(prod(set(A), set(A)) → int). «geometricClass»(«geometricDivisorPair»(D))"))))
				parts := b.Conjuncts(
					induced,
					"ψ is an isomorphism",
					"carrying the connecting image of a divisor to the class of its pair")
				frobenius := b.Have(
					"ψ commutes with every extension of the Frobenius",
					Statement{
						Binders: "∀p:permutation(A). " +
							"∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
							"            prod(num, " +
							"                num → " +
							"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
							"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
							"            A)).",
						Hypotheses: []string{
							"«frobeniusExtends»(p)",
							"γ ∈ «firstCohomology»(etale_units(«separableField»), «geometricBase»).carrier",
						},
						Conclusion: "ψ(«transportOnFirst»(p, etale_units(«separableField»), γ)) = " +
							"«frobeniusOnClasses»(ψ(γ))",
					},
					Derive(func(c *Argument) {
						p := c.FixAs[symmetric_group.Permutation[A]]("p")
						c.Fix("γ")
						given := c.Assume()
						extends := c.Have(
							"p extends the Frobenius",
							"«frobeniusExtends»(p)",
							By(given))
						class := c.Have(
							"γ is a class of the units",
							"γ ∈ «firstCohomology»(etale_units(«separableField»), «geometricBase»).carrier",
							By(given))
						D, divisor := c.ObtainAs[pairClassDivisor](
							"γ is the connecting image of a divisor D",
							"∃D:(prod(set(A), set(A)) → int). "+
								"    D ∈ etale_divisors(«separableField», «geometricBase»).carrier ∧ γ = «divisorConnecting»(D)",
							By(c.Simplified(class, Rev(onto)), set_basic.InImage))
						carried := c.Term("λQ:prod(set(A), set(A)). " +
							"    D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))")
						moved := c.Have(
							"p carries the connecting image of D to the connecting image of D carried along p",
							"(λQ:prod(set(A), set(A)). D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))) ∈ "+
								"etale_divisors(«separableField», «geometricBase»).carrier ∧ "+
								"«transportOnFirst»(p, etale_units(«separableField»), «divisorConnecting»(D)) = "+
								"«divisorConnecting»( "+
								"    λQ:prod(set(A), set(A)). D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q)))",
							By(extends, divisor, FrobeniusDivisorConnecting.Read(x).At(p, D)))
						invertible := c.Have(
							"D is a divisor of the curve, whose pair is invertible",
							"«geometricDivisor»(D) ∧ «geometricInvertible»(«geometricDivisorPair»(D))",
							By(
								divisor,
								members.At(D),
								overLine,
								fieldG,
								ringG,
								curve_degree.DivisorLatticeInvertible.Read(fieldG).At(constants, chart0, chart1, overlap, t, D)))
						pair := c.Have(
							"the pair of D carried along p is the image under the Frobenius of the pair of D",
							"«geometricDivisorPair»(λQ:prod(set(A), set(A)). "+
								"        D(lattice_pair_image(permutation_map(permutation_inverse(p)), Q))) = "+
								"lattice_pair_image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), "+
								"    «geometricDivisorPair»(D))",
							By(extends, invertible, FrobeniusDivisorPair.Read(x).At(p, D)))
						c.Show(
							"so ψ takes the transported class to the class of the Frobenius "+
								"image of the pair, which is the Frobenius image of the class",
							By(
								divisor,
								moved,
								pair,
								invertible,
								parts[1].At(D),
								parts[1].At(carried),
								geometric_curve.GeometricPicZeroGroup.Read(x)))
					}))
				b.Take(psi)
				b.Show(
					"ψ is that isomorphism",
					By(parts[0], parts[1], frobenius))
			}))
		a.Show(
			"the units and the isomorphism",
			By(units, isomorphism))
	}),
})}
