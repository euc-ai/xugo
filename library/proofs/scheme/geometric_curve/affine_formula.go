package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	ac "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	qe "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraically_closed_quantifier_elimination"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	fo "github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricAffineFormulaDichotomy — any condition on geometric closed points
// expressed on chart zero by a ring formula in regular coordinates holds at
// finitely many points or at all but finitely many points. At a point of chart
// zero the residue map is a character of the chart into the closed constants
// (regular_point.AffineChartResidue), an algebraically closed field, and the
// zeros of a nonzero regular function are finitely many
// (GeometricFiniteRegularZeros); so quantifier elimination over the closed
// constants gives the dichotomy on chart zero
// (algebraically_closed_quantifier_elimination.FormulaOnRationalPoints), and
// the points off chart zero are finitely many (FiniteChartComplement).
var GeometricAffineFormulaDichotomy = geometricAffineFormulaDichotomyThm{family.Add(registry.ProofEntry{
	Name: "GeometricAffineFormulaDichotomy",
	Key:  "prop_6fc198f874d6a2be",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "chartRing", Text: "restrict_ring(«geometricRing», «geometricChart0»)"},
			{Name: "env", Text: "λξ:(num → A). λP:prod(set(A), set(A)). λi:num. «pointValue»(P, ξ(i))"},
		},
		Binders: "∀X:geometric_curve_on(A). " +
			"∀ξ:(num → A). " +
			"∀φ:fo_formula((num → num) → int). " +
			"∀D:(prod(set(A), set(A)) → bool).",
		Hypotheses: []string{
			"∀i:num. ξ(i) ∈ «geometricChart0»",
			"polynomial_formula_wf(φ)",
			"∀P:prod(set(A), set(A)). " +
				"    P ∈ «chartPoints» ⇒ (D(P) ⇔ ring_formula_eval(«closedConstantField», «env»(ξ, P), φ))",
		},
		Conclusion: "finite_or_cofinite_in(«geometricClosedPoints», D)",
	}, func(
		a *Argument,
		x Fact,
		ξ *Arrow[Nat, A],
		φ *Expr[fo.Formula[IntegerPolynomial]],
		D *Arrow[Prod[Set[A], Set[A]], Bool],
		coords, wf, agrees Fact,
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
		closed, sub, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		type pt = Prod[Set[A], Set[A]]
		m := a.TermAs[FieldOps[A]]("X.ambient")
		E := a.TermAs[Set[A]]("«geometricField»")
		L := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
		F := a.TermAs[FieldOps[A]]("«closedConstantField»")
		l := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		R := a.TermAs[RingOps[A]]("«geometricRing»")
		S := a.TermAs[RingOps[A]]("«chartRing»")
		C0 := a.TermAs[Set[A]]("«geometricChart0»")
		C1 := a.TermAs[Set[A]]("«geometricChart1»")
		C01 := a.TermAs[Set[A]]("«geometricOverlap»")
		T := a.TermAs[Set[pt]]("«chartPoints»")
		ev := a.TermAs[Fun[pt, Fun[A, A]]]("«pointValue»")
		data := readGeometricCurve(a, x)
		Lfield, presentation := data.field, data.line
		points := data.regularPoints(a)
		constants := a.Have(
			"the geometric constants form an algebraically closed field",
			"algebraically_closed_field_on(«closedConstantField»)",
			By(
				M,
				closed,
				sub,
				smooth,
				curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				Lfield,
				presentation,
				algebraic_curve.CurveLatticeData.Read(Lfield).At(l, C0, C1, C01, t),
				ac.AlgebraicElementsClosed.Read(M).AsFact().At(k),
				field.SubfieldFieldOn.Read(Lfield).At(l),
				ac.AlgebraicallyClosedFieldOn.At(F),
				field.RestrictFieldDef))
		rings := a.Have(
			"the local and chart rings use the geometric field operations",
			"field_ring(«closedConstantField») = "+
				"restrict_ring(«geometricRing», algebraic_elements(X.ambient, X.constants)) ∧ "+
				"«closedConstantField».zero = X.ambient.zero ∧ "+
				"«geometricFunctionField».carrier = «geometricField» ∧ "+
				"«chartRing».carrier = «geometricChart0» ∧ "+
				"«chartRing».zero = X.ambient.zero",
			By(
				data.ring,
				field.RestrictFieldRing.At(L, l),
				field.RestrictFieldDef,
				module_record.RestrictRingDef.At(R, C0),
				module_record.RestrictRingDef.At(a.TermAs[RingOps[A]]("field_ring(X.ambient)"), E),
				field.FieldRingDef.At(m)))
		chart := a.Have(
			"chart zero is a subring of the function field",
			"comm_ring_on(«chartRing») ∧ «geometricChart0» ⊆ «geometricField»",
			BySets(
				presentation,
				Lfield,
				data.ring,
				rings,
				field.RingOn.Read(Lfield),
				algebraic_curve.CurveOverItsLine.Read(Lfield).At(l, C0, C1, C01, t),
				comm_ring.SubringRingOn.At(R, C0),
				comm_ring.SubringSubset.At(R, C0)))
		residue := a.Have(
			"at every point of chart zero the residue map is a chart character",
			Statement{
				Binders: "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"P ∈ «chartPoints»",
				},
				Conclusion: "«geometricClosedPoint»(P) ∧ " +
					"«geometricChart0» ⊆ «pointLocalRing»(P) ∧ " +
					"ring_homomorphism(«chartRing», field_ring(«closedConstantField»), «pointValue»(P))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[pt]("P")
				p := b.Assume()
				member := b.Have(
					"the point is closed and belongs to chart zero",
					"«geometricClosedPoint»(P) ∧ fst(P) ≠ «geometricChart0»",
					BySets(p))
				regular := b.Have(
					"a geometric closed point is regular",
					"biaffine_regular_point(«geometricRing», "+
						"    algebraic_elements(X.ambient, X.constants), "+
						"    «geometricChart0», "+
						"    «geometricChart1», "+
						"    «geometricOverlap», "+
						"    P)",
					By(member, points.regular.At(P)))
				proper := b.Have(
					"the first component is proper",
					"fst(P) ≠ «geometricChart0»",
					By(member))
				raw := b.Have(
					"use regularity in the ring of the restricted function field",
					"biaffine_regular_point(field_ring(«geometricFunctionField»), "+
						"    algebraic_elements(X.ambient, X.constants), "+
						"    «geometricChart0», "+
						"    «geometricChart1», "+
						"    «geometricOverlap», "+
						"    P)",
					By(regular, data.ring))
				atPoint := GroupPremises(
					Lfield,
					presentation,
					raw,
					proper,
					At(regular_point.AffineChartResidue.Inst[A](), L, l, C0, C1, C01, t, P))
				b.Show(
					"restrict the residue map to its chart",
					By(member, data.ring, rings, atPoint))
			}))
		zeros := a.Have(
			"the zero condition of every regular chart function is finite or cofinite",
			Statement{
				Binders: "∀f:A.",
				Hypotheses: []string{
					"f ∈ «chartRing».carrier",
				},
				Conclusion: "finite_or_cofinite_in(«chartPoints», " +
					"    λP:prod(set(A), set(A)). «pointValue»(P, f) = «closedConstantField».zero)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[A]("f")
				member := b.Assume()
				b.Do(Simp(Fwd(finite_set.FiniteOrCofiniteInDef)))
				b.Cases(b.TermAs[Bool]("f = X.ambient.zero"))
				b.When(
					"zero has empty nonvanishing locus",
					func(c *Argument, isZero Fact) {
						holds := c.Have(
							"every residue map takes zero to zero",
							"∀P:prod(set(A), set(A)). P ∈ «chartPoints» ⇒ «pointValue»(P, f) = «closedConstantField».zero",
							Derive(func(d *Argument) {
								P := d.FixAs[pt]("P")
								p := d.Assume()
								d.Show(
									"a chart character preserves zero",
									By(
										rings,
										residue.At(P),
										p,
										isZero,
										field.FieldRingDef.At(F),
										ring_homomorphism.MapZero.At(
											S,
											d.TermAs[RingOps[A]]("field_ring(«closedConstantField»)"),
											d.TermAs[Fun[A, A]]("«pointValue»(P)"))))
							}))
						empty := c.Have(
							"there are no nonzero values",
							"{P:prod(set(A), set(A)) | "+
								"    P ∈ «chartPoints» ∧ ¬(«pointValue»(P, f) = «closedConstantField».zero)} = "+
								"∅",
							Simp(Fwd(set_basic.Extension)),
							BySets(holds))
						c.Show(
							"the complement is finite",
							By(empty, finite_set.FiniteRules))
					})
				b.Otherwise(
					"a nonzero function has finitely many zeros",
					func(c *Argument, nonzero Fact) {
						reg := c.Have(
							"the function is regular at every point of the chart",
							"∀P:prod(set(A), set(A)). P ∈ «chartPoints» ⇒ «geometricClosedPoint»(P) ∧ f ∈ «pointLocalRing»(P)",
							BySets(rings, residue, member))
						inField := c.Have(
							"the function belongs to the geometric field",
							"f ∈ «geometricField»",
							BySets(chart, member))
						c.Show(
							"the finite support of the principal divisor bounds the zeros",
							By(closed, sub, smooth, nonzero, inField, rings, reg, GeometricFiniteRegularZeros.Read(x).At(f, T)))
					})
			}))
		affine := a.Have(
			"quantifier elimination gives the dichotomy on the chart",
			"finite_or_cofinite_in(«chartPoints», "+
				"    λP:prod(set(A), set(A)). ring_formula_eval(«closedConstantField», «env»(ξ, P), φ))",
			By(
				constants,
				chart,
				wf,
				residue,
				coords,
				rings,
				zeros,
				At(qe.FormulaOnRationalPoints, F, S, T, ev, ξ, φ)))
		restricted := a.Have(
			"the given predicate agrees with the formula on the chart, so it has the same dichotomy there",
			"finite_or_cofinite_in(«chartPoints», D)",
			By(
				agrees,
				affine,
				finite_set.FiniteOrCofiniteCongruence.At(
					T,
					D,
					a.TermAs[Fun[pt, Bool]](
						"λP:prod(set(A), set(A)). ring_formula_eval(«closedConstantField», «env»(ξ, P), φ)"))))
		a.Show(
			"adding the finitely many points off chart zero preserves finite or cofinite",
			By(
				restricted,
				GroupPremises(FiniteChartComplement.Read(x)),
				At(finite_set.DichotomyOnCofiniteSubset, a.TermAs[Set[pt]]("«geometricClosedPoints»"), T, D)))
	}),
})}

// GeometricAffineFormulaUnionDichotomy — a condition on geometric closed points that
// agrees on chart zero with a union of finitely many cases, each a ring
// formula in regular coordinates of its own, holds at finitely many points or
// at all but finitely many: each case has the dichotomy
// (GeometricAffineFormulaDichotomy), and so has their finite union.
var GeometricAffineFormulaUnionDichotomy = geometricAffineFormulaUnionDichotomyThm{family.Add(registry.ProofEntry{
	Name: "GeometricAffineFormulaUnionDichotomy",
	Key:  "prop_dc5fb8889f00ca56",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "env", Text: "λξ:(num → A). λP:prod(set(A), set(A)). λj:num. «pointValue»(P, ξ(j))"},
		{Name: "models", Text: "λi:B. λξ:(num → A). λφ:fo_formula((num → num) → int). " +
			"    (∀j:num. ξ(j) ∈ «geometricChart0») ∧ " +
			"    polynomial_formula_wf(φ) ∧ " +
			"    (∀P:prod(set(A), set(A)). " +
			"        P ∈ «chartPoints» ⇒ " +
			"        (C(i, P) ⇔ ring_formula_eval(«closedConstantField», «env»(ξ, P), φ)))"},
		{Name: "anyCase", Text: "λP:prod(set(A), set(A)). ∃i:B. i ∈ I ∧ C(i, P)"},
	}, Binders: "∀X:geometric_curve_on(A). " +
		"∀I:set(B). " +
		"∀C:(B → prod(set(A), set(A)) → bool). " +
		"∀D:(prod(set(A), set(A)) → bool).",
		Hypotheses: []string{
			"finite(I)",
			"∀i:B. i ∈ I ⇒ ∃ξ:(num → A). ∃φ:fo_formula((num → num) → int). «models»(i, ξ, φ)",
			"∀P:prod(set(A), set(A)). P ∈ «chartPoints» ⇒ (D(P) ⇔ «anyCase»(P))",
		},
		Conclusion: "finite_or_cofinite_in(«geometricClosedPoints», D)",
	}, func(
		a *Argument,
		x Fact,
		I *Expr[Set[B]],
		C *Arrow[B, Fun[Prod[Set[A], Set[A]], Bool]],
		D *Arrow[Prod[Set[A], Set[A]], Bool],
		finite, data, agrees Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		closed, sub, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		type pt = Prod[Set[A], Set[A]]
		type formula = fo.Formula[IntegerPolynomial]
		all := a.TermAs[Set[pt]]("«geometricClosedPoints»")
		chart := a.TermAs[Set[pt]]("«chartPoints»")
		union := a.TermAs[Fun[pt, Bool]]("«anyCase»")
		slices := a.Have(
			"each individual branch has the dichotomy",
			"∀i:B. i ∈ I ⇒ finite_or_cofinite_in(«geometricClosedPoints», C(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[B]("i")
				inside := b.Assume()
				xi, phi, model := b.Unpack2As[Fun[Nat, A], formula](GroupPremises(inside, data.At(i)), "ξ", "φ")
				b.Show(
					"apply the chart dichotomy to the chosen presentation",
					By(closed, sub, smooth, model, GeometricAffineFormulaDichotomy.Read(x).At(xi, phi, C.Apply(i))))
			}))
		united := a.Have(
			"the union of the finitely many cases has the dichotomy",
			"finite_or_cofinite_in(«geometricClosedPoints», «anyCase»)",
			By(finite, slices, At(finite_set.FiniteOrCofiniteUnion, all, I, C)))
		empty := a.Have(
			"all points on the chart are closed points of the curve",
			"«chartPoints» ∖ «geometricClosedPoints» = ∅",
			Simp(Fwd(set_basic.Extension)),
			BySets())
		small := a.Have(
			"the chart has no additional points",
			"finite(«chartPoints» ∖ «geometricClosedPoints»)",
			By(empty, finite_set.FiniteRules))
		onChart := a.Have(
			"so has the union of the cases on the chart",
			"finite_or_cofinite_in(«chartPoints», «anyCase»)",
			By(small, united, At(finite_set.DichotomyOnCofiniteSubset, chart, all, union)))
		affine := a.Have(
			"the given locus agrees with the union on the chart, so it has the same dichotomy there",
			"finite_or_cofinite_in(«chartPoints», D)",
			By(agrees, onChart, finite_set.FiniteOrCofiniteCongruence.At(chart, D, union)))
		a.Show(
			"add back the finite complement of the first chart",
			By(
				GroupPremises(FiniteChartComplement.Read(x)),
				affine,
				At(finite_set.DichotomyOnCofiniteSubset, all, chart, D)))
	}),
})}
