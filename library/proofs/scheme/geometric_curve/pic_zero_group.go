package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricClassDegree — on the geometric curve the degree of classes is a
// homomorphism from the classes of invertible pairs onto the integers, sending
// the class of a pair to the pair's degree, whose kernel is the classes of
// degree zero, and the Frobenius keeps it. The geometric curve lies over its
// line, where the degree of classes is such a homomorphism
// (curve_degree.ClassDegreeHomomorphism); it is onto because every integer is
// the degree of an invertible pair (GeometricDivisorClasses), whose class lies
// in the Picard group; and the Frobenius carries the class of a pair N to the
// class of its image, of N's degree (GeometricPicZeroGroup).
var GeometricClassDegree = geometricClassDegreeThm{family.Add(registry.ProofEntry{
	Name: "GeometricClassDegree",
	Key:  "prop_d9fdb2c988484de3",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "(∀N:prod(set(A), set(A)). " +
			"    «geometricInvertible»(N) ⇒ «classDegree»(«geometricClass»(N)) = «geometricDegree»(N)) ∧ " +
			"group_homomorphism(«geometricPic», additive_group(int_ring), «classDegree») ∧ " +
			"image(«classDegree», «geometricPic».carrier) = 𝕌 ∧ " +
			"group_kernel(&0, «geometricPic».carrier, «classDegree») = «geometricPicZero».carrier ∧ " +
			"(∀C:set(prod(set(A), set(A))). " +
			"    C ∈ «geometricPic».carrier ⇒ «classDegree»(«frobeniusOnClasses»(C)) = «classDegree»(C))",
		Abbrev: Abbrev{
			{Name: "classDegree", Text: "curve_class_degree(«geometricRing», " +
				"    algebraic_elements(X.ambient, X.constants), " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    «geometricOverlap»)"},
		},
	}, func(
		a *Argument,
		x Fact,
	) {
		t := smooth_curve.ReadGeometricCurve(a, x).Coordinate
		data := readGeometricCurve(a, x)
		fieldG, overLine := data.field, data.line
		kG, S0, S1, U := data.constants, data.chart0, data.chart1, data.overlap
		degree := a.TermAs[Fun[Set[Prod[Set[A], Set[A]]], Int]]("«classDegree»")
		picCarrier := a.TermAs[Set[Set[Prod[Set[A], Set[A]]]]]("«geometricPic».carrier")
		general := a.Conjuncts(
			a.Simplified(
				GroupPremises(overLine, At(Read(curve_degree.ClassDegreeHomomorphism, fieldG), kG, S0, S1, U, t)),
				data.inGeometricRing...),
			"the class of a pair has the pair's degree",
			"the degree of classes is a homomorphism to the integers",
			"whose kernel is Pic⁰")
		classes := a.Have(
			"the Picard group is the set of classes of the invertible pairs",
			"image(«geometricClass», {P:prod(set(A), set(A)) | «geometricInvertible»(P)}) = "+
				"«geometricPic».carrier",
			By(
				overLine,
				data.ring,
				algebraic_curve.CurveLatticeData.Read(fieldG).At(kG, S0, S1, U, t),
				curve_degree.PairClassHomomorphism.Read(fieldG).At(S0, S1, U, t)))
		divisors := a.Conjuncts(
			GeometricDivisorClasses.Read(x),
			"each invertible pair is the pair of one divisor",
			"the divisor of a function has the pair of its inverse multiples",
			"every integer is the degree of an invertible pair")
		onto := a.Have(
			"every integer is the degree of a class, the class of a pair of that degree",
			"image(«classDegree», «geometricPic».carrier) = 𝕌",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				z := b.FixAs[Int]("x")
				N, ofN := b.ObtainAs[Prod[Set[A], Set[A]]](
					"some invertible pair N has degree x",
					"∃N:prod(set(A), set(A)). «geometricInvertible»(N) ∧ «geometricDegree»(N) = x",
					By(divisors[2].At(z)))
				invertiblePairs := b.TermAs[Set[Prod[Set[A], Set[A]]]](
					"{P:prod(set(A), set(A)) | «geometricInvertible»(P)}")
				b.Show(
					"x is the degree of the class of N, a point of the Picard group",
					By(
						ofN,
						classes,
						general[0].At(N),
						set_image.FunInImage.At(
							b.TermAs[Fun[Prod[Set[A], Set[A]], Set[Prod[Set[A], Set[A]]]]]("«geometricClass»"),
							invertiblePairs,
							N),
						set_basic.InImage.At(degree, picCarrier, z),
						set_basic.InUniv.At(z)))
			}))
		pairs := a.Conjuncts(
			GeometricPicZeroGroup.Read(x),
			"the classes form an abelian group",
			"those of degree zero form an abelian group",
			"a subgroup",
			"the Frobenius is an automorphism of the classes",
			"and of those of degree zero",
			"it keeps invertible pairs and their degree, and carries a class to the class of the image")
		frobenius := a.Have(
			"the Frobenius keeps the degree of a class",
			Statement{
				Binders:    "∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"C ∈ «geometricPic».carrier"},
				Conclusion: "«classDegree»(«frobeniusOnClasses»(C)) = «classDegree»(C)",
			},
			Derive(func(b *Argument) {
				C := b.FixAs[Set[Prod[Set[A], Set[A]]]]("C")
				inPic := b.Assume()
				N, ofN := b.ObtainAs[Prod[Set[A], Set[A]]](
					"C is the class of an invertible pair N",
					"∃N:prod(set(A), set(A)). «geometricInvertible»(N) ∧ C = «geometricClass»(N)",
					By(
						inPic,
						classes,
						set_basic.InImage.At(
							b.TermAs[Fun[Prod[Set[A], Set[A]], Set[Prod[Set[A], Set[A]]]]]("«geometricClass»"),
							b.TermAs[Set[Prod[Set[A], Set[A]]]]("{P:prod(set(A), set(A)) | «geometricInvertible»(P)}"),
							C)))
				image := b.TermAs[Prod[Set[A], Set[A]]](
					"lattice_pair_image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), N)")
				b.Show(
					"σ(C) is the class of σ(N), whose degree is N's",
					By(ofN, pairs[5].At(N), general[0].At(N), general[0].At(image)))
			}))
		a.Show(
			"the degree of classes on the curve over the line, onto the integers and kept by the Frobenius",
			By(general[0], general[1], onto, general[2], frobenius))
	}),
})}

// GeometricPicZeroGroup — the classes of invertible pairs of the geometric
// curve form an abelian group, those of degree zero a subgroup, and the
// Frobenius acts on both by automorphisms, keeping invertibility and the
// degree and carrying the class of each pair to the class of its image.
// The geometric charts are a curve over the line of the algebraic
// constants (GeometricCurveOverLine), whose classes form these groups
// (curve_degree.PicGroups); the Frobenius is a chart automorphism of it
// (GeometricFrobeniusChartAutomorphism), and a chart automorphism of a
// curve over the line acts on its pairs and their classes in this way
// (curve_degree.ChartAutomorphismAction).
var GeometricPicZeroGroup = geometricPicZeroGroupThm{family.Add(registry.ProofEntry{
	Name: "GeometricPicZeroGroup",
	Key:  "prop_dbc3b3c0ac7e9d4a",
	Reading: "The action is by transport: the image of each chart module. On a " +
		"class it is the image of the set of pairs, with no representative chosen, " +
		"and the last conjunct says that image is the class of the transported pair.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "abelian_group_on(«geometricPic») ∧ " +
			"abelian_group_on(«geometricPicZero») ∧ " +
			"subgroup(«geometricPic», «geometricPicZero».carrier) ∧ " +
			"group_isomorphism(«geometricPic», «geometricPic», «frobeniusOnClasses») ∧ " +
			"group_isomorphism(«geometricPicZero», «geometricPicZero», «frobeniusOnClasses») ∧ " +
			"(∀N:prod(set(A), set(A)). " +
			"    «geometricInvertible»(N) ⇒ " +
			"    «geometricInvertible»(lattice_pair_image(«frobenius», N)) ∧ " +
			"    «geometricDegree»(lattice_pair_image(«frobenius», N)) = «geometricDegree»(N) ∧ " +
			"    «frobeniusOnClasses»(«geometricClass»(N)) = " +
			"    «geometricClass»(lattice_pair_image(«frobenius», N)))",
		Abbrev: Abbrev{
			{Name: "frobenius", Text: "permutation_map( " +
				"    geometric_frobenius(X.ambient, X.functions, X.constants))"},
		},
	},
		func(
			a *Argument,
			x Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			t := curveX.Coordinate
			closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
			constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			overlap := a.TermAs[Set[A]]("«geometricOverlap»")
			frobenius := a.TermAs[Fun[A, A]]("«frobenius»")
			data := readGeometricCurve(a, x)
			fieldG, ringG, overLine := data.field, data.ring, data.line
			a.Show(
				"the classes of the curve form these groups, and the "+
					"Frobenius, a chart automorphism of the curve, acts on them",
				By(
					fieldG,
					ringG,
					overLine,
					closed,
					fieldK,
					smooth,
					GeometricFrobeniusChartAutomorphism.Read(x),
					curve_degree.PicGroups.Read(fieldG).At(constants, chart0, chart1, overlap, t),
					curve_degree.ChartAutomorphismAction.Read(fieldG).At(
						constants, chart0, chart1, overlap, t, frobenius)))
		}),
})}
