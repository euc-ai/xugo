// frobenius_fixed_pair.go — an invertible pair of the geometric curve that the
// Frobenius fixes comes from an invertible pair of the curve.

package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// FrobeniusFixedPairDescends — an invertible pair N of the geometric curve that
// the Frobenius fixes is the extension of the pair of its traces on K, an
// invertible pair of the curve. The Frobenius maps each component of N, and of
// its inverse (fractional_ideal.InvertibleImage), onto itself, so each is the
// closed span of its trace on K (GeometricChartDescent). The traces of a
// component and of the matching component of the inverse are ideals of a chart
// whose closed spans multiply to the closed chart, so the trace is invertible
// (InvertibleDescends), and the two traces glue on the overlap
// (DescendedPairInvertible).
var FrobeniusFixedPairDescends = frobeniusFixedPairDescendsThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusFixedPairDescends",
	Key:  "prop_851906b981dbef74",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀N:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«geometricInvertible»(N)",
			"lattice_pair_image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), " +
				"    N) = " +
				"N",
		},
		Conclusion: "invertible_lattice_pair(restrict_ring(field_ring(X.ambient), X.functions), " +
			"    X.chart0, " +
			"    X.chart1, " +
			"    X.overlap, " +
			"    «traces») ∧ " +
			"«toGeometricPair»(«traces») = N",
		Abbrev: Abbrev{
			{Name: "traces", Text: "(fst(N) ∩ X.functions, snd(N) ∩ X.functions)"},
			{Name: "inverse", Text: "lattice_pair_inverse(«geometricRing», " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    N)"},
		},
	}, func(
		a *Argument,
		x Fact,
		N *Expr[Prod[Set[A], Set[A]]],
		invertible, fixed Fact,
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
		closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		ops := a.TermAs[FieldOps[A]]("X.ambient")
		ring := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
		closure := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		geometric := a.TermAs[Set[A]]("«geometricField»")
		geometricOps := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
		geometricRing := a.TermAs[RingOps[A]]("«geometricRing»")
		chart0, chart1, overlap :=
			a.TermAs[Set[A]]("«geometricChart0»"),
			a.TermAs[Set[A]]("«geometricChart1»"),
			a.TermAs[Set[A]]("«geometricOverlap»")
		frobenius := a.TermAs[symmetric_group.Permutation[A]](
			"geometric_frobenius(X.ambient, X.functions, X.constants)")
		sigma := a.TermAs[Fun[A, A]](
			"permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants))")
		fstN, sndN := a.TermAs[Set[A]]("fst(N)"), a.TermAs[Set[A]]("snd(N)")
		fstInverse, sndInverse := a.TermAs[Set[A]]("fst(«inverse»)"), a.TermAs[Set[A]]("snd(«inverse»)")
		traces := a.TermAs[Prod[Set[A], Set[A]]]("«traces»")
		fstTrace, sndTrace :=
			a.TermAs[Set[A]]("fst(N) ∩ X.functions"), a.TermAs[Set[A]]("snd(N) ∩ X.functions")
		fstInverseTrace, sndInverseTrace :=
			a.TermAs[Set[A]]("fst(«inverse») ∩ X.functions"), a.TermAs[Set[A]]("snd(«inverse») ∩ X.functions")
		curve := a.Have(
			"K is regular over its finite constants, and its charts are subrings of K holding k",
			"regular_function_field(X.ambient, X.constants, X.functions) ∧ "+
				"finite(X.constants) ∧ "+
				"subfield(X.ambient, algebraic_elements(X.ambient, X.constants)) ∧ "+
				"subring(field_ring(X.ambient), X.chart0) ∧ "+
				"subring(field_ring(X.ambient), X.chart1) ∧ "+
				"X.constants ⊆ X.chart0 ∧ "+
				"X.constants ⊆ X.chart1 ∧ "+
				"X.chart0 ⊆ X.functions ∧ "+
				"X.chart1 ⊆ X.functions",
			By(
				fieldK,
				smooth,
				curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t),
				curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				smooth_curve.SmoothFiniteFieldCurveDef.At(
					a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
				algebraic_curve.CurveOverLineChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				algebraic_element.AlgebraicElementsSubfield.Read(M).At(k)))
		geometricCharts := a.Have(
			"the geometric field is a field under the operations "+
				"of M, its charts subrings holding the closed constants",
			"subfield(X.ambient, «geometricField») ∧ "+
				"field_on(«geometricFunctionField») ∧ "+
				"field_ring(«geometricFunctionField») = «geometricRing» ∧ "+
				"subring(field_ring(X.ambient), «geometricChart0») ∧ "+
				"subring(field_ring(X.ambient), «geometricChart1») ∧ "+
				"algebraic_elements(X.ambient, X.constants) ⊆ «geometricChart0» ∧ "+
				"algebraic_elements(X.ambient, X.constants) ⊆ «geometricChart1» ∧ "+
				"«geometricChart0» ⊆ «geometricField» ∧ "+
				"«geometricChart1» ⊆ «geometricField»",
			By(
				fieldK,
				smooth,
				GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
				field.RestrictFieldRing.At(ops, geometric),
				algebraic_curve.CurveOverLineChartsInField.Read(M).At(
					geometric, closure, chart0, chart1, overlap, t)))
		inGeometric := a.Have(
			"the geometric charts are subrings of the geometric field",
			"subring(«geometricRing», «geometricChart0») ∧ subring(«geometricRing», «geometricChart1»)",
			By(
				geometricCharts,
				field.RestrictFieldRing.At(ops, geometric),
				comm_ring.SubringRestrict.At(ring, chart0, geometric),
				comm_ring.SubringRestrict.At(ring, chart1, geometric)))
		frob := a.Have(
			"σ is a ring map of the geometric field mapping the geometric charts onto themselves",
			"ring_homomorphism(«geometricRing», "+
				"    «geometricRing», "+
				"    permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants))) ∧ "+
				"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), "+
				"    «geometricChart0») = "+
				"«geometricChart0» ∧ "+
				"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), "+
				"    «geometricChart1») = "+
				"«geometricChart1»",
			By(
				closed,
				fieldK,
				smooth,
				geometricCharts,
				GeometricFrobenius.Read(x),
				field_automorphism.AutomorphismRingHomomorphism.Read(M).At(K, geometric, frobenius)))
		components := a.Have(
			"the components of N are invertible ideals of the "+
				"geometric charts, and those of its inverse their inverses",
			"invertible_fractional(«geometricRing», «geometricChart0», fst(N)) ∧ "+
				"invertible_fractional(«geometricRing», «geometricChart1», snd(N)) ∧ "+
				"fst(«inverse») = fractional_inverse(«geometricRing», «geometricChart0», fst(N)) ∧ "+
				"snd(«inverse») = fractional_inverse(«geometricRing», «geometricChart1», snd(N))",
			By(
				invertible,
				geometricCharts,
				invertible_lattice_pair.InvertibleLatticePairDef.At(geometricRing, chart0, chart1, overlap, N),
				invertible_lattice_pair.LatticePairInverseDef.At(geometricRing, chart0, chart1, N),
				pairs.Fst.At(
					a.TermAs[Set[A]]("fractional_inverse(«geometricRing», «geometricChart0», fst(N))"),
					a.TermAs[Set[A]]("fractional_inverse(«geometricRing», «geometricChart1», snd(N))")),
				pairs.Snd.At(
					a.TermAs[Set[A]]("fractional_inverse(«geometricRing», «geometricChart0», fst(N))"),
					a.TermAs[Set[A]]("fractional_inverse(«geometricRing», «geometricChart1», snd(N))"))))
		stableN := a.Have(
			"σ maps each component of N onto itself",
			"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), fst(N)) = "+
				"fst(N) ∧ "+
				"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), snd(N)) = snd(N)",
			By(fixed, invertible_lattice_pair.LatticePairImageComponents.At(sigma, N)))
		stable := a.Have(
			"so it maps each component of the inverse of N onto itself",
			"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), "+
				"    fst(«inverse»)) = "+
				"fst(«inverse») ∧ "+
				"image(permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants)), "+
				"    snd(«inverse»)) = "+
				"snd(«inverse»)",
			By(
				stableN,
				components,
				geometricCharts,
				frob,
				inGeometric,
				fractional_ideal.InvertibleImage.At(geometricOps, sigma, chart0, fstN),
				fractional_ideal.InvertibleImage.At(geometricOps, sigma, chart1, sndN)))
		inM := a.Have(
			"in M the components of N are invertible ideals of the geometric charts, with the same inverses",
			"invertible_fractional(field_ring(X.ambient), «geometricChart0», fst(N)) ∧ "+
				"invertible_fractional(field_ring(X.ambient), «geometricChart1», snd(N)) ∧ "+
				"fractional_inverse(field_ring(X.ambient), «geometricChart0», fst(N)) = fst(«inverse») ∧ "+
				"fractional_inverse(field_ring(X.ambient), «geometricChart1», snd(N)) = snd(«inverse»)",
			By(
				components,
				geometricCharts,
				fractional_ideal.InvertibleFieldExtension.Read(M).At(geometric, chart0, fstN),
				fractional_ideal.InvertibleFieldExtension.Read(M).At(geometric, chart1, sndN)))
		products := a.Have(
			"each component of N times the matching component of the inverse "+
				"is its chart, and each component of the inverse is invertible",
			"fractional_mul(field_ring(X.ambient), «geometricChart0», fst(N), fst(«inverse»)) = "+
				"«geometricChart0» ∧ "+
				"fractional_mul(field_ring(X.ambient), «geometricChart1», snd(N), snd(«inverse»)) = "+
				"«geometricChart1» ∧ "+
				"invertible_fractional(field_ring(X.ambient), «geometricChart0», fst(«inverse»)) ∧ "+
				"invertible_fractional(field_ring(X.ambient), «geometricChart1», snd(«inverse»))",
			By(
				inM,
				geometricCharts,
				fractional_ideal.InvertibleFractionalDef.At(ring, chart0, fstN),
				fractional_ideal.InvertibleFractionalDef.At(ring, chart1, sndN),
				fractional_ideal.InvertibleInverse.Read(M).At(chart0, fstN),
				fractional_ideal.InvertibleInverse.Read(M).At(chart1, sndN)))
		modules := a.Have(
			"the four components are fractional ideals of the geometric charts in M",
			"submodule(restrict_ring(field_ring(X.ambient), «geometricChart0»), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    fst(N)) ∧ "+
				"submodule(restrict_ring(field_ring(X.ambient), «geometricChart1»), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    snd(N)) ∧ "+
				"submodule(restrict_ring(field_ring(X.ambient), «geometricChart0»), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    fst(«inverse»)) ∧ "+
				"submodule(restrict_ring(field_ring(X.ambient), «geometricChart1»), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    snd(«inverse»))",
			By(
				inM,
				products,
				fractional_ideal.InvertibleFractionalDef.At(ring, chart0, fstN),
				fractional_ideal.InvertibleFractionalDef.At(ring, chart1, sndN),
				fractional_ideal.InvertibleFractionalDef.At(ring, chart0, fstInverse),
				fractional_ideal.InvertibleFractionalDef.At(ring, chart1, sndInverse)))
		inField := a.Have(
			"the four components lie in the geometric field",
			"fst(N) ⊆ «geometricField» ∧ "+
				"snd(N) ⊆ «geometricField» ∧ "+
				"fst(«inverse») ⊆ «geometricField» ∧ "+
				"snd(«inverse») ⊆ «geometricField»",
			By(
				components,
				invertible,
				geometricCharts,
				field.RestrictFieldDef.At(ops, geometric),
				invertible_lattice_pair.InvertibleChartsInField.At(geometricOps, chart0, chart1, overlap, N),
				fractional_ideal.FractionalInverseSubset.At(geometricOps, chart0, fstN),
				fractional_ideal.FractionalInverseSubset.At(geometricOps, chart1, sndN)))
		closedScalars := a.TermAs[RingOps[A]](
			"restrict_ring(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants))")
		ambient := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(X.ambient))")
		carriers := a.Have(
			"the closed constants lie in both geometric charts, as carriers of rings",
			"restrict_ring(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants)).carrier ⊆ "+
				"restrict_ring(field_ring(X.ambient), «geometricChart0»).carrier ∧ "+
				"restrict_ring(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants)).carrier ⊆ "+
				"restrict_ring(field_ring(X.ambient), «geometricChart1»).carrier",
			By(
				geometricCharts,
				module_record.RestrictRingDef.At(ring, closure),
				module_record.RestrictRingDef.At(ring, chart0),
				module_record.RestrictRingDef.At(ring, chart1)))
		spaces := a.Have(
			"so the four components are subspaces over the closed constants",
			"submodule(restrict_ring(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants)), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    fst(N)) ∧ "+
				"submodule(restrict_ring(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants)), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    snd(N)) ∧ "+
				"submodule(restrict_ring(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants)), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    fst(«inverse»)) ∧ "+
				"submodule(restrict_ring(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants)), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    snd(«inverse»))",
			By(
				modules,
				carriers,
				submodule.SubmoduleRestrictScalars.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), «geometricChart0»)"),
					ambient,
					fstN,
					closedScalars),
				submodule.SubmoduleRestrictScalars.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), «geometricChart1»)"),
					ambient,
					sndN,
					closedScalars),
				submodule.SubmoduleRestrictScalars.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), «geometricChart0»)"),
					ambient,
					fstInverse,
					closedScalars),
				submodule.SubmoduleRestrictScalars.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), «geometricChart1»)"),
					ambient,
					sndInverse,
					closedScalars)))
		descended := a.Have(
			"each of the four is the closed span of its trace on K",
			"«closedSpan»(fst(N) ∩ X.functions) = fst(N) ∧ "+
				"«closedSpan»(snd(N) ∩ X.functions) = snd(N) ∧ "+
				"«closedSpan»(fst(«inverse») ∩ X.functions) = fst(«inverse») ∧ "+
				"«closedSpan»(snd(«inverse») ∩ X.functions) = snd(«inverse»)",
			By(
				M,
				closed,
				fieldK,
				smooth,
				inField,
				spaces,
				stableN,
				stable,
				set_order.SubsetRefl,
				GeometricChartDescent.Read(x).At(fstN),
				GeometricChartDescent.Read(x).At(sndN),
				GeometricChartDescent.Read(x).At(fstInverse),
				GeometricChartDescent.Read(x).At(sndInverse)))
		chartTraces := a.Have(
			"the trace on K of an ideal of the closed span of a chart of K is an ideal of that chart",
			Statement{
				Binders: "∀S C:set(A).",
				Hypotheses: []string{
					"subring(field_ring(X.ambient), S)",
					"S ⊆ X.functions",
					"submodule(restrict_ring(field_ring(X.ambient), «closedSpan»(S)), " +
						"    regular_module(field_ring(X.ambient)), " +
						"    C)",
				},
				Conclusion: "submodule(restrict_ring(field_ring(X.ambient), S), " +
					"    regular_module(field_ring(X.ambient)), " +
					"    C ∩ X.functions)",
			},
			Derive(func(b *Argument) {
				S := b.FixAs[Set[A]]("S")
				C := b.FixAs[Set[A]]("C")
				given := b.Assume()
				scalars := b.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), S)")
				inSpan := b.Have(
					"S lies in its closed span, as carriers of rings, and K is a module over S",
					"restrict_ring(field_ring(X.ambient), S).carrier ⊆ "+
						"restrict_ring(field_ring(X.ambient), «closedSpan»(S)).carrier ∧ "+
						"submodule(restrict_ring(field_ring(X.ambient), S), "+
						"    regular_module(field_ring(X.ambient)), "+
						"    X.functions)",
					By(
						M,
						given,
						fieldK,
						curve,
						constant_field_extension.ConstantChartSubring.Read(M).At(closure, S),
						module_record.RestrictRingDef.At(ring, S),
						module_record.RestrictRingDef.At(ring, b.TermAs[Set[A]]("«closedSpan»(S)")),
						field.SubfieldSubring.At(ops, K),
						fractional_ideal.SubringSubmodule.At(ops, S, K)))
				b.Show(
					"restrict the scalars to S and meet K",
					By(
						given,
						inSpan,
						submodule.SubmoduleRestrictScalars.At(
							b.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), «closedSpan»(S))"), ambient, C, scalars),
						submodule.SubmoduleInter.At(scalars, ambient, C, K)))
			}))
		traceIdeals := a.Have(
			"so the four traces are ideals of the charts of K",
			"submodule(restrict_ring(field_ring(X.ambient), X.chart0), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    fst(N) ∩ X.functions) ∧ "+
				"submodule(restrict_ring(field_ring(X.ambient), X.chart1), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    snd(N) ∩ X.functions) ∧ "+
				"submodule(restrict_ring(field_ring(X.ambient), X.chart0), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    fst(«inverse») ∩ X.functions) ∧ "+
				"submodule(restrict_ring(field_ring(X.ambient), X.chart1), "+
				"    regular_module(field_ring(X.ambient)), "+
				"    snd(«inverse») ∩ X.functions)",
			By(
				curve,
				modules,
				chartTraces.At(A0, fstN),
				chartTraces.At(A1, sndN),
				chartTraces.At(A0, fstInverse),
				chartTraces.At(A1, sndInverse)))
		inK := a.Have(
			"the four traces lie in K",
			"fst(N) ∩ X.functions ⊆ X.functions ∧ "+
				"snd(N) ∩ X.functions ⊆ X.functions ∧ "+
				"fst(«inverse») ∩ X.functions ⊆ X.functions ∧ "+
				"snd(«inverse») ∩ X.functions ⊆ X.functions",
			BySets())
		invertibleFirst := a.Have(
			"the trace of the first component is an invertible ideal of A₀",
			"invertible_fractional(restrict_ring(field_ring(X.ambient), X.functions), "+
				"    X.chart0, "+
				"    fst(N) ∩ X.functions)",
			By(
				M,
				closed,
				curve,
				inK,
				traceIdeals,
				descended,
				products,
				InvertibleDescends.Read(M).At(K, k, A0, fstTrace, fstInverseTrace)))
		invertibleSecond := a.Have(
			"the trace of the second component is an invertible ideal of A₁",
			"invertible_fractional(restrict_ring(field_ring(X.ambient), X.functions), "+
				"    X.chart1, "+
				"    snd(N) ∩ X.functions)",
			By(
				M,
				closed,
				curve,
				inK,
				traceIdeals,
				descended,
				products,
				InvertibleDescends.Read(M).At(K, k, A1, sndTrace, sndInverseTrace)))
		pair := a.Have(
			"the two traces glue to an invertible pair of the curve",
			"invertible_lattice_pair(restrict_ring(field_ring(X.ambient), X.functions), "+
				"    X.chart0, "+
				"    X.chart1, "+
				"    X.overlap, "+
				"    «traces»)",
			By(
				M,
				closed,
				fieldK,
				smooth,
				invertible,
				descended,
				invertibleFirst,
				invertibleSecond,
				inK,
				DescendedPairInvertible.Read(x).At(N, fstTrace, sndTrace)))
		a.Show(
			"whose extension is N",
			By(
				pair,
				descended,
				curve_constant_extension.LatticePairConstantExtensionDef.At(ring, closure, traces),
				pairs.Fst.At(fstTrace, sndTrace),
				pairs.Snd.At(fstTrace, sndTrace),
				pairs.PairEta.At(N)))
	}),
})}
