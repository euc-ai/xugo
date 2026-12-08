// object_dedekind_pair.go — the geometric curve over its line, read in the
// ambient field of the site, and the chart rings of an object as a Dedekind
// pair over the closed constants: the data regular_point's theorems read.

package curve_etale_objects

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// baseOverLine — the geometric curve lies over the line in the ambient field
// of its site: its function field is a subfield there, made of the fractions
// of its first chart, its charts are subrings, its coordinate t is
// transcendental over the closed constants k, its first chart is generated
// over k[t] by a finite set, and its function field is finite over k(t). In
// the geometric function field the curve lies over its line
// (GeometricCurveNormal), the first chart has a finite basis over k[t]
// (algebraic_curve.CurveOverLineFirstChart), which generates it as a ring
// (algebraic_element.SpanGeneratesSubring), and the field is finite over k(t)
// (algebraic_curve.FiniteOverRationalFunctions); each reading moves to the
// larger field unchanged.
var baseOverLine = baseOverLineThm{family.Add(registry.ProofEntry{
	Name: "baseOverLine",
	Key:  "prop_d407c9cca4c9173d",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "subfield(«separableField», «geometricField») ∧ " +
			"fraction_field_carrier(restrict_ring(field_ring(«separableField»), «geometricField»), " +
			"    «geometricChart0») ∧ " +
			"subring(field_ring(«separableField»), «geometricChart0») ∧ " +
			"subring(field_ring(«separableField»), «geometricChart1») ∧ " +
			"¬algebraic_over(«separableField», algebraic_elements(X.ambient, X.constants), X.coordinate) ∧ " +
			"«closedLine» ⊆ «geometricChart0» ∧ " +
			"(∃G:set(A). " +
			"    finite(G) ∧ " +
			"    «geometricChart0» = generated_subring(field_ring(«separableField»), «closedLine», G)) ∧ " +
			"subfield(X.ambient, «closedRational») ∧ " +
			"«closedRational» ⊆ «geometricField» ∧ " +
			"finite_extension(X.ambient, «closedRational», «geometricField»)",
	}, func(a *Argument, x Fact) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		G := a.TermAs[Set[A]]("«geometricField»")
		closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		overlap := a.TermAs[Set[A]]("«geometricOverlap»")
		line := a.TermAs[Set[A]]("«closedLine»")
		site := a.Conjuncts(
			SeparableFieldOn.Read(x),
			"the ambient field of the site is a field",
			"the separable closure is a subfield of M")
		normal := a.Conjuncts(
			geometric_curve.GeometricCurveNormal.Read(x),
			"the geometric function field is a subfield of M",
			"the geometric curve lies over its line",
			"its first chart is integrally closed",
			"so is its second",
			"its genus is that of the curve")
		geometricInSite := a.Have(
			"the geometric function field is a subfield of the ambient field of the site",
			"subfield(«separableField», «geometricField»)",
			By(
				curveX.Closed,
				normal[0],
				separable_closure.SeparableClosureUnion.Read(M).At(G),
				field.SubfieldRestrict.At(ambient, closure, G)))
		overLine := a.Have(
			"read in the ambient field of the site, the curve lies over its line",
			"curve_over_line(restrict_field(«separableField», «geometricField»), "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    X.coordinate, "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    «geometricOverlap»)",
			By(normal[1], field.RestrictFieldTwice.At(ambient, closure, G)))
		first := a.Conjuncts(
			GroupPremises(
				geometricInSite,
				overLine,
				algebraic_curve.CurveOverLineFirstChart.Read(site[0]).At(G, constants, chart0, chart1, overlap, t)),
			"the first chart is a subring",
			"so is the overlap ring",
			"the first chart lies in the geometric function field",
			"so does the overlap ring",
			"the first chart holds the closed constants",
			"it lies in the overlap ring",
			"it holds t",
			"a power of t carries the overlap ring into it",
			"the polynomials in t are a subring",
			"they lie in the first chart",
			"the first chart has a finite basis over them",
			"its fractions are the geometric function field")
		B, basis := a.UnpackAs[Set[A]](first[10], "B")
		basisParts := a.Conjuncts(
			basis,
			"B is finite",
			"B is a basis of the first chart over k[t]")
		generated := a.Have(
			"spanning the first chart over k[t], B generates it as a ring",
			"«geometricChart0» = generated_subring(field_ring(«separableField»), «closedLine», B)",
			By(
				first[0],
				first[8],
				first[9],
				a.Unfolded(basisParts[1], linear_independence.ModuleBasisDef),
				linear_independence.BasisInCarrier.Read(basisParts[1]),
				algebraic_element.SpanGeneratesSubring.Read(site[0]).At(line, chart0, B)))
		lineDef := a.Unfolded(normal[1], algebraic_curve.CurveOverLineDef)
		transcendental := a.Have(
			"t is transcendental over the closed constants, in either field",
			"¬algebraic_over(«separableField», algebraic_elements(X.ambient, X.constants), X.coordinate)",
			By(
				lineDef,
				algebraic_element.RestrictFieldReadings.At(ambient, G, constants, t),
				algebraic_element.RestrictFieldReadings.At(ambient, closure, constants, t)))
		functionField := a.Have(
			"the geometric function field is a field",
			"field_on(«geometricFunctionField»)",
			By(normal[0], field.SubfieldFieldOn.Read(M).At(G)))
		overRational := a.Have(
			"it is finite over k(t), read in M",
			"finite_extension(X.ambient, "+
				"    field_adjoin(«geometricFunctionField», "+
				"        algebraic_elements(X.ambient, X.constants), "+
				"        {X.coordinate}), "+
				"    «geometricFunctionField».carrier)",
			By(
				normal[1],
				algebraic_curve.FiniteOverRationalFunctions.Read(functionField).At(
					constants, chart0, chart1, overlap, t),
				field_extension.RestrictedFieldExtension.At(
					ambient,
					G,
					a.TermAs[Set[A]](
						"field_adjoin(«geometricFunctionField», "+
							"    algebraic_elements(X.ambient, X.constants), "+
							"    {X.coordinate})"),
					a.TermAs[Set[A]]("«geometricFunctionField».carrier"))))
		within := a.Have(
			"the closed constants and t lie in the geometric function field",
			"algebraic_elements(X.ambient, X.constants) ⊆ «geometricField» ∧ {X.coordinate} ⊆ «geometricField»",
			BySets(first[2], first[4], first[6]))
		tIn := a.Have(
			"t lies in M",
			"X.coordinate ∈ X.ambient.carrier",
			BySets(within, normal[0], field.SubfieldSubset.At(ambient, G)))
		rationalIn := a.Have(
			"k(t) is a subfield of M inside the geometric function field",
			"subfield(X.ambient, «closedRational») ∧ «closedRational» ⊆ «geometricField»",
			By(
				normal[0],
				lineDef,
				within,
				tIn,
				field.SubfieldTrans.At(ambient, G, constants),
				Read(algebraic_element.AdjoinElementSubfield, M).At(constants, t),
				algebraic_element.AdjoinLeast.Read(M).At(constants, a.TermAs[Set[A]]("{X.coordinate}"), G)))
		rational := a.Have(
			"k(t) is the same field read in M",
			"finite_extension(X.ambient, «closedRational», «geometricField»)",
			By(
				normal[0],
				within,
				overRational,
				algebraic_element.AdjoinInSubfield.Read(M).At(G, constants, a.TermAs[Set[A]]("{X.coordinate}"))))
		secondChart := a.Have(
			"the second chart is a subring of the ambient field of the site",
			"subring(field_ring(«separableField»), «geometricChart1»)",
			By(
				GeometricBaseBiaffine.Read(x),
				invertible_lattice_pair.ChartRingsInField.Read(site[0]).At(chart0, chart1, overlap, t)))
		a.Show(
			"each part is in hand",
			By(
				geometricInSite,
				first[11],
				first[0],
				secondChart,
				transcendental,
				first[9],
				basisParts[0],
				generated,
				rationalIn,
				rational))
	}),
})}

// objectDedekindPair — the chart rings of an object U of the étale site of the
// geometric curve form a Dedekind pair over the closed constants k: the
// function field of U is a finite extension of the geometric function field
// and of k(t), the fractions of the overlap ring; the charts glue at t,
// contain the geometric charts, are Dedekind charts over k, unramified over the
// geometric charts, and the first is generated over k[t] by a finite set; and
// the closed points of U are the regular points of the pair. The charts are
// towers of standard étale extensions of the geometric charts, which are
// Dedekind over k (BaseChartsRegular), so they are, unramified over them
// (StandardEtaleChartRegular). Each is generated over its base by a finite
// set (StandardEtaleTowerFinitelyGenerated), lying in a finite Galois
// extension of the geometric function field (SeparableFiniteGalois), which
// then holds the function field of U (EtaleChartFieldLeast); with the
// geometric first chart finitely generated over k[t] and its field finite over
// k(t) (baseOverLine) the finiteness follows by the tower law. So the first
// chart is not a field (DedekindPairChartNotField), and the closed points are
// the regular points (DedekindClosedPointsRegular).
var objectDedekindPair = objectDedekindPairThm{family.Add(registry.ProofEntry{
	Name: "objectDedekindPair",
	Key:  "prop_da10b24a76ad474c",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
		},
		Conclusion: "subfield(X.ambient, «fieldOfU») ∧ " +
			"«geometricField» ⊆ «fieldOfU» ∧ " +
			"finite_extension(X.ambient, «geometricField», «fieldOfU») ∧ " +
			"finite_extension(«separableField», " +
			"    field_adjoin(«separableField», algebraic_elements(X.ambient, X.constants), {X.coordinate}), " +
			"    «fieldOfU») ∧ " +
			"fraction_field_carrier(«functionRing»(U), snd(snd(U))) ∧ " +
			"biaffine(restrict_ring(field_ring(«separableField»), snd(snd(U))), " +
			"    fst(U), " +
			"    fst(snd(U)), " +
			"    X.coordinate, " +
			"    «separableField».inv(X.coordinate)) ∧ " +
			"«geometricChart0» ⊆ fst(U) ∧ " +
			"«geometricChart1» ⊆ fst(snd(U)) ∧ " +
			"algebraic_elements(X.ambient, X.constants) ⊆ fst(U) ∧ " +
			"algebraic_elements(X.ambient, X.constants) ⊆ fst(snd(U)) ∧ " +
			"dedekind_chart(«separableField», algebraic_elements(X.ambient, X.constants), fst(U)) ∧ " +
			"dedekind_chart(«separableField», algebraic_elements(X.ambient, X.constants), fst(snd(U))) ∧ " +
			"«unramified»(«geometricChart0», fst(U)) ∧ " +
			"«unramified»(«geometricChart1», fst(snd(U))) ∧ " +
			"(∃G:set(A). " +
			"    finite(G) ∧ fst(U) = generated_subring(field_ring(«separableField»), «closedLine», G)) ∧ " +
			"(∀P:prod(set(A), set(A)). " +
			"    P ∈ «pointsOfU» ⇔ " +
			"    biaffine_regular_point(«functionRing»(U), " +
			"        algebraic_elements(X.ambient, X.constants), " +
			"        fst(U), " +
			"        fst(snd(U)), " +
			"        snd(snd(U)), " +
			"        P))",
		Abbrev: Abbrev{
			// Every nonzero maximal ideal of the chart B is unramified over S.
			{Name: "unramified", Text: "λS:set(A). λB:set(A). ∀m:set(A). " +
				"    maximal_ideal(restrict_ring(field_ring(«separableField»), B), m) ∧ " +
				"    m ≠ {«separableField».zero} ⇒ " +
				"    unramified_over(«separableField», S, B, m)"},
		},
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		object Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		site := a.TermAs[FieldOps[A]]("«separableField»")
		ring := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		G := a.TermAs[Set[A]]("«geometricField»")
		closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		line := a.TermAs[Set[A]]("«closedLine»")
		first := a.TermAs[Set[A]]("fst(U)")
		second := a.TermAs[Set[A]]("fst(snd(U))")
		overlap := a.TermAs[Set[A]]("snd(snd(U))")
		K := a.TermAs[Set[A]]("«fieldOfU»")
		rational := a.TermAs[Set[A]](
			"field_adjoin(X.ambient, algebraic_elements(X.ambient, X.constants), {X.coordinate})")
		siteField := a.Conjuncts(
			SeparableFieldOn.Read(x),
			"the ambient field of the site is a field",
			"the separable closure is a subfield of M")
		base := a.Conjuncts(
			BaseChartsRegular.Read(x),
			"the closed constants are a subfield of the ambient field",
			"they are algebraically closed",
			"the first geometric chart holds them",
			"so does the second",
			"the first geometric chart is a Dedekind chart over them",
			"so is the second")
		overLine := a.Conjuncts(
			baseOverLine.Read(x),
			"the geometric function field is a subfield of the ambient field",
			"made of the fractions of the first geometric chart",
			"the first geometric chart is a subring",
			"so is the second",
			"t is transcendental over the closed constants",
			"the polynomials in t lie in the first geometric chart",
			"which they generate with a finite set",
			"k(t) is a subfield of M",
			"inside the geometric function field",
			"which is finite over it")
		rings := a.Conjuncts(
			GroupPremises(object, PlaceChartRings.Read(x).At(U)),
			"the ambient field is a field",
			"the first chart ring is a subring",
			"the second chart ring is a subring",
			"the overlap ring is a subring",
			"the first chart ring holds the first geometric chart",
			"the second chart ring holds the second geometric chart",
			"the first chart ring lies in the overlap ring",
			"the second chart ring lies in the overlap ring",
			"t lies in the first chart ring",
			"its inverse lies in the second chart ring",
			"the two are inverse to one another",
			"the overlap ring is the first chart ring with t inverted",
			"the overlap ring is the second chart ring with the inverse of t inverted",
			"the function field is a subfield of the ambient field",
			"the function field holds the overlap ring")
		towers := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"an object is a chart pair over the base",
					"etale_chart_pair(«separableField», X.coordinate, «geometricChart0», «geometricChart1», U)",
					By(object, EtaleCategoryObjectIff.At(site, t, chart0, chart1, U))),
				EtaleChartPairDef),
			"the overlap ring lies in the ambient field",
			"it is biaffine at t",
			"the first chart ring is a tower of standard étale extensions of the first geometric chart",
			"the second chart ring is one of the second geometric chart")
		constantsIn := a.Have(
			"both chart rings hold the closed constants",
			"algebraic_elements(X.ambient, X.constants) ⊆ fst(U) ∧ "+
				"algebraic_elements(X.ambient, X.constants) ⊆ fst(snd(U))",
			BySets(base[2], base[3], rings[4], rings[5]))
		regular0 := a.Conjuncts(
			GroupPremises(
				rings[0],
				base[0],
				base[2],
				towers[2],
				base[4],
				etale_algebra.StandardEtaleChartRegular.At(site, constants, chart0, first)),
			"the first chart ring is a Dedekind chart over the closed constants",
			"it is integrally closed in its fractions",
			"its nonzero maximal ideals are unramified over the first geometric chart")
		regular1 := a.Conjuncts(
			GroupPremises(
				rings[0],
				base[0],
				base[3],
				towers[3],
				base[5],
				etale_algebra.StandardEtaleChartRegular.At(site, constants, chart1, second)),
			"the second chart ring is a Dedekind chart over the closed constants",
			"it is integrally closed in its fractions",
			"its nonzero maximal ideals are unramified over the second geometric chart")
		fractions := a.Have(
			"the function field is made of the fractions of the overlap ring",
			"fraction_field_carrier(«functionRing»(U), snd(snd(U)))",
			By(
				rings[3],
				EtaleChartFieldDef.At(site, U),
				subring_localization.SubringLocalizationAtZero.Read(rings[0]).At(overlap),
				integral_element.SubringFractionField.Read(rings[0]).At(overlap)))
		// The first chart ring over k[t], and the function field over k(t).
		E, generators := a.UnpackAs[Set[A]](
			GroupPremises(
				towers[2], etale_algebra.StandardEtaleTowerFinitelyGenerated.Read(rings[0]).At(chart0, first)),
			"E")
		gen := a.Conjuncts(
			generators,
			"E is finite",
			"E lies in the ambient field",
			"the first chart ring is generated over the first geometric chart by E")
		G0, baseGenerators := a.UnpackAs[Set[A]](overLine[6], "G₀")
		baseGen := a.Conjuncts(
			baseGenerators,
			"G₀ is finite",
			"the first geometric chart is generated over k[t] by G₀")
		finiteType := a.Have(
			"so the first chart ring is generated over k[t] by the finite set G₀ ∪ E",
			"∃G:set(A). finite(G) ∧ fst(U) = generated_subring(field_ring(«separableField»), «closedLine», G)",
			By(
				gen[0],
				gen[2],
				baseGen[0],
				baseGen[1],
				finite_set.FiniteUnion.At(G0, E),
				algebraic_element.GeneratedSubringNested.At(ring, line, G0, E)))
		subfieldG := a.Have(
			"the geometric function field is a subfield of M",
			"subfield(X.ambient, «geometricField»)",
			By(siteField[1], overLine[0], field.SubfieldTrans.At(ambient, closure, G)))
		N, galois := a.UnpackAs[Set[A]](
			GroupPremises(
				curveX.Closed,
				gen[0],
				subfieldG,
				gen[1],
				separable_closure.SeparableFiniteGalois.Read(M).At(G, E)),
			"N")
		galoisParts := a.Conjuncts(
			galois,
			"N is a subfield of M",
			"it holds the geometric function field",
			"and E",
			"it is Galois over the geometric function field",
			"it lies in the separable closure")
		subfieldN := a.Have(
			"N is a subfield of the ambient field of the site",
			"subfield(«separableField», N)",
			By(galoisParts[0], galoisParts[4], field.SubfieldRestrict.At(ambient, closure, N)))
		inN := a.Have(
			"the first chart ring lies in N, which holds its generators",
			"fst(U) ⊆ N",
			BySets(
				gen[2],
				overLine[1],
				galoisParts[1],
				galoisParts[2],
				field.FractionFieldCarrierDef.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), «geometricField»)"), chart0),
				field.SubfieldSubring.Read(rings[0]).At(N),
				subfieldN,
				algebraic_element.GeneratedSubringLeast.At(ring, chart0, E, N)))
		inside := a.Have(
			"so the function field of U lies in N, and holds the geometric function field",
			"«fieldOfU» ⊆ N ∧ «geometricField» ⊆ «fieldOfU»",
			By(
				object,
				subfieldN,
				inN,
				EtaleChartFieldLeast.Read(x).At(U, N),
				overLine[0],
				overLine[1],
				rings[13],
				a.Have(
					"the first geometric chart lies in the function field of U",
					"«geometricChart0» ⊆ «fieldOfU»",
					BySets(rings[4], rings[6], rings[14])),
				field.FractionFieldInSubfield.Read(rings[0]).At(G, K, chart0)))
		subfieldK := a.Have(
			"the function field of U is a subfield of M",
			"subfield(X.ambient, «fieldOfU»)",
			By(siteField[1], rings[13], field.SubfieldTrans.At(ambient, closure, K)))
		overG := a.Have(
			"inside N, finite over the geometric function field, it is finite over that field",
			"finite_extension(X.ambient, «geometricField», «fieldOfU»)",
			By(
				subfieldG,
				galoisParts[0],
				subfieldK,
				inside,
				a.Unfolded(galoisParts[3], galois_correspondence.GaloisOverDef),
				field_extension.TowerFinite.Read(M).At(G, K, N)))
		overRational := a.Have(
			"so it is finite over k(t), by the tower law",
			"finite_extension(X.ambient, "+
				"    field_adjoin(X.ambient, algebraic_elements(X.ambient, X.constants), {X.coordinate}), "+
				"    «fieldOfU»)",
			By(
				overLine[7],
				overLine[8],
				overLine[9],
				subfieldG,
				subfieldK,
				inside,
				overG,
				field_extension.TowerLaw.Read(M).At(rational, G, K)))
		overRationalSite := a.Have(
			"read in the ambient field of the site",
			"finite_extension(«separableField», "+
				"    field_adjoin(«separableField», algebraic_elements(X.ambient, X.constants), {X.coordinate}), "+
				"    «fieldOfU»)",
			By(
				siteField[1],
				a.Have(
					"the closed constants and t lie in the separable closure",
					"algebraic_elements(X.ambient, X.constants) ⊆ separable_closure(X.ambient, «geometricField») ∧ "+
						"{X.coordinate} ⊆ separable_closure(X.ambient, «geometricField»)",
					BySets(base[0], field.SubfieldSubset.At(site, constants), rings[8], rings[6], towers[0])),
				overRational,
				field_extension.RestrictedFieldExtension.At(ambient, closure, rational, K),
				algebraic_element.AdjoinInSubfield.Read(M).At(
					closure, constants, a.TermAs[Set[A]]("{X.coordinate}"))))
		notField := a.Have(
			"so the first chart ring is not a field",
			"¬maximal_ideal(restrict_ring(field_ring(«separableField»), fst(U)), {«separableField».zero})",
			By(
				base[0],
				base[1],
				rings[13],
				fractions,
				towers[1],
				constantsIn,
				regular0[0],
				regular1[0],
				overLine[4],
				finiteType,
				overRationalSite,
				regular_point.DedekindPairChartNotField.Read(rings[0]).At(
					constants, K, first, second, overlap, t)))
		closedPoints := a.Have(
			"the closed points of U are the regular points of the pair",
			"∀P:prod(set(A), set(A)). "+
				"    P ∈ «pointsOfU» ⇔ "+
				"    biaffine_regular_point(«functionRing»(U), "+
				"        algebraic_elements(X.ambient, X.constants), "+
				"        fst(U), "+
				"        fst(snd(U)), "+
				"        snd(snd(U)), "+
				"        P)",
			Simp(Fwd(EtaleChartPointsDef)),
			a.ForEach(func(P *Expr[etalePoint]) Action {
				return By(
					base[0],
					base[1],
					rings[13],
					rings[14],
					towers[1],
					constantsIn,
					notField,
					regular0[0],
					regular1[0],
					smooth_curve.DedekindClosedPointsRegular.Read(rings[0]).At(
						constants, K, first, second, overlap, t, P))
			}))
		a.Show(
			"each part is in hand",
			By(
				subfieldK,
				inside,
				overG,
				overRationalSite,
				fractions,
				towers[1],
				rings[4],
				rings[5],
				constantsIn,
				regular0[0],
				regular1[0],
				regular0[2],
				regular1[2],
				finiteType,
				closedPoints))
	}),
})}
