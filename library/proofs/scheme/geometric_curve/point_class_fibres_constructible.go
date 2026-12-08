package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	fo "github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	l "github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_point_formula"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	ns "github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// PointClassFibresConstructible — on the geometric curve, for a base point Q,
// a class C of degree zero and any n, the closed points P whose class of P
// minus Q lies in the coset of C modulo n-th powers are finitely many or all
// but finitely many. One effective divisor and two words of slots decide
// membership at every closed point (EffectiveCosetComparisonWords). On chart
// zero, over the chart bases of GeometricComparisonChartData, a labeling of the
// slots is read through finitely many parameters, so the coset locus is a
// finite union of signature branches
// (curve_point_formula.CurvePointParameterSignatures, PinnedSignatureWitnesses),
// each a ring formula in the regular coordinates of the point
// (ChartPointSignatureFormula); such a union is finite or cofinite
// (GeometricAffineFormulaUnionDichotomy).
var PointClassFibresConstructible = pointClassFibresConstructibleThm{family.Add(registry.ProofEntry{
	Name: "PointClassFibresConstructible",
	Key:  "prop_583919dc280de19c",
	Build: family.Sections(Statement{Abbrev: Abbrev{
		{Name: "fixedSlots", Text: "{z:num | " +
			"    z = 1 ∨ (2 + «geometricGenus» ≤ z ∧ z < 2 + «geometricGenus» + «geometricGenus»)}"},
		{Name: "fieldClosedPoint", Text: "λp:prod(set(A), set(A)). " +
			"    curve_closed_point(field_ring(«geometricFunctionField»), " +
			"        «geometricChart0», " +
			"        «geometricChart1», " +
			"        «geometricOverlap», " +
			"        p)"},
		{Name: "aff", Text: "λp:prod(set(A), set(A)). «fieldClosedPoint»(p) ∧ fst(p) ≠ «geometricChart0»"},
		{Name: "ev", Text: "regular_point_evaluation(field_ring(«geometricFunctionField»), " +
			"    algebraic_elements(X.ambient, X.constants), " +
			"    «geometricChart0», " +
			"    «geometricChart1»)"},
		{Name: "total", Text: "λρ:(num → A). ∀j:num. ρ(j) ∈ algebraic_elements(X.ambient, X.constants)"},
		{Name: "formulaHolds", Text: "λζ:(num → A). " +
			"λψ:fo_formula((num → num) → int). " +
			"λP:prod(set(A), set(A)). " +
			"    ring_formula_eval(«closedConstantField», " +
			"        λj:num. " +
			"            regular_point_evaluation(«geometricRing», " +
			"                algebraic_elements(X.ambient, X.constants), " +
			"                «geometricChart0», " +
			"                «geometricChart1», " +
			"                P, " +
			"                ζ(j)), " +
			"        ψ)"},
	},
		Binders: "∀X:geometric_curve_on(A). " +
			"∀Q:prod(set(A), set(A)). " +
			"∀C:set(prod(set(A), set(A))). " +
			"∀n:num.",
		Hypotheses: []string{
			"«geometricClosedPoint»(Q)",
			"C ∈ «geometricPicZero».carrier",
		},
		Conclusion: "finite_or_cofinite_in(«geometricClosedPoints», «classInCoset»)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		cosetBranches := cosetBranchesOnChartProof(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			x Fact,
			Q *Expr[Prod[Set[A], Set[A]]],
			C *Expr[Set[Prod[Set[A], Set[A]]]],
			n *Expr[Nat],
			qClosed, cDegreeZero Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			t := curveX.Coordinate
			closed, sub, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
			type pt = Prod[Set[A], Set[A]]
			type word = l.List[pt]
			type tags = l.List[Nat]
			type lab = Fun[Nat, pt]
			type env = Fun[Nat, A]
			type sig = Fun[Nat, Prod[Bool, Prod[Bool, pt]]]
			type pred = Fun[env, Bool]
			type labelingAt = Fun[env, lab]
			type form = fo.Formula[IntegerPolynomial]
			m := a.TermAs[FieldOps[A]]("X.ambient")
			L := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
			kbar := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
			C0 := a.TermAs[Set[A]]("«geometricChart0»")
			C1 := a.TermAs[Set[A]]("«geometricChart1»")
			C01 := a.TermAs[Set[A]]("«geometricOverlap»")
			slots := a.TermAs[Set[Nat]]("«slots»")
			fixedSlots := a.TermAs[Set[Nat]]("«fixedSlots»")
			zero := a.TermAs[Nat]("0")
			divisor, u, v, words := a.Unpack3As[word, tags, tags](
				GroupPremises(
					qClosed,
					cDegreeZero,
					EffectiveCosetComparisonWords.Read(x).At(Q, C, n)),
				"d",
				"u",
				"v")
			comparison := a.Conjuncts(
				words,
				"d has g entries",
				"its entries are closed points",
				"u and v use only slots",
				"u has length 1 + g + g·n",
				"v has that length",
				"at each closed point the two words decide the coset")
			dLength, dClosed, inSlots, uLength, vLength, atPoint :=
				comparison[0], comparison[1], comparison[2], comparison[3], comparison[4], comparison[5]
			E0, E1, geometry := a.Unpack2As[Set[A], Set[A]](
				GroupPremises(GeometricComparisonChartData.Read(x)),
				"E₀",
				"E₁")
			ringsAgree := a.Have(
				"the parameters read the chart data over the function field's ring, which is the geometric ring",
				"«geometricRing» = field_ring(«geometricFunctionField»)",
				By(field.RestrictFieldRing.At(m, a.TermAs[Set[A]]("«geometricField»"))))
			chartData := a.Conjuncts(
				a.Simplified(geometry, Fwd(ringsAgree)),
				"the basis E₀ of chart zero is finite",
				"the basis E₁ of chart one is finite",
				"E₀ lies in chart zero",
				"t lies in chart zero",
				"the geometric function field is a field",
				"the closed constants form a field",
				"the closed constants are algebraically closed",
				"the closed constants are the algebraic closure of k in M",
				"their zero is the function field's",
				"the geometric curve lies over its line",
				"every closed point is regular",
				"finitely many closed points lie off chart zero",
				"chart zero is a module over the polynomials in t",
				"E₀ is a basis of it",
				"chart one is a module over the polynomials in 1/t",
				"E₁ is a basis of it")
			e0Finite, e1Finite, e0InChart, tInChart, isField :=
				chartData[0], chartData[1], chartData[2], chartData[3], chartData[4]
			overLine, pointsRegular, offChartFinite := chartData[9], chartData[10], chartData[11]
			module0, basis0, module1, basis1 := chartData[12], chartData[13], chartData[14], chartData[15]
			same := a.Have(
				"read closed points in the geometric function field",
				"∀P:prod(set(A), set(A)). "+
					"    (P ∈ «geometricClosedPoints» ⇔ «fieldClosedPoint»(P)) ∧ "+
					"    («geometricClosedPoint»(P) ⇔ «fieldClosedPoint»(P))",
				Simp(Fwd(ringsAgree)),
				BySets())
			q := a.Have(
				"the base point is closed",
				"Q ∈ «geometricClosedPoints» ∧ «fieldClosedPoint»(Q)",
				By(qClosed, same.At(Q)))
			fixedLabels := a.Conjuncts(
				GroupPremises(
					q,
					dLength,
					dClosed,
					ComparisonWordFixedLabels.At(a.TermAs[smooth_curve.CurveModel[A]]("X"), Q, divisor)),
				"the fixed slots are finite",
				"the fixed slots are slots",
				"slot 0 is a slot",
				"slot 0 is not fixed",
				"one assignment gives the fixed slots their points")
			prescribedActive, baseActive, baseFree, prescribedValues :=
				fixedLabels[1], fixedLabels[2], fixedLabels[3], fixedLabels[4]
			finiteSlots := ns.FiniteBelowStrict.At(a.TermAs[Nat]("2 + «geometricGenus» + «geometricGenus»"))
			fixed, assignment := a.UnpackAs[lab](prescribedValues, "fixed")
			assign := a.Conjuncts(
				assignment,
				"fixed labels have closed values",
				"the assignments encode precisely the two words")
			fixedClosed, encodesWords := assign[0], assign[1]
			allowed := a.Have(
				"the fixed values are closed points of the geometric curve",
				"∀z:num. z ∈ «fixedSlots» ⇒ «fieldClosedPoint»(fixed(z))",
				Derive(func(b *Argument) {
					slot := b.FixAs[Nat]("z")
					hit := b.Assume()
					b.Show(
						"use the prescribed point at this label",
						By(hit, fixedClosed.At(slot), same.At(b.TermAs[pt]("fixed(z)"))))
				}))
			r, i0, h, built := a.Unpack3As[Nat, Nat, Fun[A, Nat]](
				GroupPremises(
					isField,
					overLine,
					pointsRegular,
					e0Finite,
					e1Finite,
					module0,
					basis0,
					module1,
					basis1,
					offChartFinite,
					q,
					finiteSlots,
					prescribedActive,
					baseActive,
					baseFree,
					allowed,
					curve_point_formula.CurvePointParameterSignatures.At(
						L, kbar, C0, C1, C01, E0, E1, t, slots, fixedSlots, zero, Q, fixed)),
				"r",
				"i₀",
				"h")
			first := a.Conjuncts(
				built,
				"the distinguished coordinate lies in the prefix",
				"basis addresses are injective",
				"basis addresses are in the prefix and distinct from the distinguished address",
				"the signature presentations")
			distinguishedInPrefix, addressesInjective, addressesInPrefix, signatures :=
				first[0], first[1], first[2], first[3]
			cases, valid, rows, signatureFacts := a.Unpack3As[Set[sig], Fun[sig, pred], Fun[sig, labelingAt]](
				signatures, "Cases", "valid", "rows")
			presented := a.Conjuncts(
				signatureFacts,
				"only finitely many signatures occur",
				"the signatures cover all admissible assignments",
				"pinning reads the chosen point",
				"each signature has polynomial chart data")
			finitelyManySignatures, signaturesCover, pinningReads, signatureData :=
				presented[0], presented[1], presented[2], presented[3]
			pins := a.Conjuncts(
				GroupPremises(
					e0Finite,
					e0InChart,
					tInChart,
					distinguishedInPrefix,
					addressesInjective,
					addressesInPrefix,
					At(ns.ChartPinCoordinates, C0, E0, t, r, i0, h)),
				"the pins are finite",
				"every pin lies in the prefix",
				"a chart-valued coordinate lookup")
			pinsInPrefix, lookupExists := pins[1], pins[2]
			xi, coordinates := a.UnpackAs[env](lookupExists, "ξ")
			coord := a.Conjuncts(
				coordinates,
				"the lookup takes chart values",
				"the lookup expresses all the prescribed evaluations")
			lookupInChart, lookupEvaluates := coord[0], coord[1]
			type locus = Fun[pt, Bool]
			branch, branchDef := a.LetAs[Fun[sig, locus]](
				"branch",
				"λθ:(num → prod(bool, prod(bool, prod(set(A), set(A))))). λp:prod(set(A), set(A)). ∃ρ:(num → A). "+
					"    «total»(ρ) ∧ "+
					"    valid(θ, ρ) ∧ "+
					"    (∀j:num. j ∈ insert(i₀, image(h, E₀)) ⇒ ρ(j) = «ev»(p, ξ(j))) ∧ "+
					"    «geometricClass»(«labelProduct»(rows(θ, ρ), u)) = "+
					"    «geometricClass»(«labelProduct»(rows(θ, ρ), v))")
			chartUnion := a.Simplified(GroupPremises(
				same,
				atPoint,
				inSlots,
				encodesWords,
				baseActive,
				signaturesCover,
				pinningReads,
				lookupEvaluates,
				At(
					cosetBranches,
					a.TermAs[smooth_curve.CurveModel[A]]("X"),
					Q,
					C,
					n,
					divisor,
					u,
					v,
					fixed,
					cases,
					valid,
					rows,
					i0,
					h,
					E0,
					xi)))
			onChart := a.Have(
				"on chart zero the coset is the union of the branches",
				Statement{
					Binders: "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"P ∈ «chartPoints»",
					},
					Conclusion: "«classInCoset»(P) ⇔ " +
						"∃θ:(num → prod(bool, prod(bool, prod(set(A), set(A))))). θ ∈ Cases ∧ branch(θ, P)",
				},
				Simp(Fwd(branchDef)),
				By(chartUnion))
			lengths := a.Have(
				"the comparison words have equal length",
				"list_length(u) = list_length(v)",
				By(uLength, vLength))
			used := a.Have(
				"each label of the appended comparison is a slot",
				"∀z:num. list_member(z, list_append(u, v)) ⇒ z ∈ «slots»",
				Derive(func(b *Argument) {
					slot := b.FixAs[Nat]("z")
					hit := b.Assume()
					b.Show(
						"read a label from either comparison word",
						By(hit, l.MemberAppend.At(slot, u, v), inSlots))
				}))
			models := a.Have(
				"each signature is defined by a projected chart formula",
				Statement{
					Binders: "∀θ:(num → prod(bool, prod(bool, prod(set(A), set(A))))).",
					Hypotheses: []string{
						"θ ∈ Cases",
					},
					Conclusion: "∃ζ:(num → A). ∃ψ:fo_formula((num → num) → int). " +
						"    (∀j:num. ζ(j) ∈ «geometricChart0») ∧ " +
						"    polynomial_formula_wf(ψ) ∧ " +
						"    (∀P:prod(set(A), set(A)). P ∈ «chartPoints» ⇒ (branch(θ, P) ⇔ «formulaHolds»(ζ, ψ, P)))",
				},
				Derive(func(b *Argument) {
					theta := b.FixAs[sig]("θ")
					included := b.Assume()
					rowsAt := b.TermAs[labelingAt]("rows(θ)")
					legal := b.TermAs[pred]("valid(θ)")
					J := b.TermAs[Set[Nat]]("insert(i₀, image(h, E₀))")
					presentation := b.Simplified(GroupPremises(included, signatureData.At(theta)))
					lookup := b.Have(
						"the parameter prefix reads chart functions",
						"∀j:num. j < r ⇒ ξ(j) ∈ «geometricChart0»",
						By(lookupInChart))
					zeta, psi, model := b.Unpack2As[env, form](
						GroupPremises(
							isField,
							overLine,
							pointsRegular,
							lengths,
							used,
							lookup,
							pinsInPrefix,
							presentation,
							curve_point_formula.ChartPointSignatureFormula.At(
								L, kbar, C0, C1, C01, t, slots, r, u, v, rowsAt, legal, J, xi)),
						"ζ",
						"ψ")
					modelParts := b.Conjuncts(
						model,
						"the chart functions take chart values",
						"the formula is well formed",
						"its evaluation detects the comparison")
					chartValued, wellFormed, detects := modelParts[0], modelParts[1], modelParts[2]
					branches := b.Have(
						"the evaluations of the chart formula describe the branch",
						"∀P:prod(set(A), set(A)). P ∈ «chartPoints» ⇒ (branch(θ, P) ⇔ «formulaHolds»(ζ, ψ, P))",
						Derive(func(c *Argument) {
							p := c.FixAs[pt]("P")
							in := c.Assume()
							affine := c.Have(
								"the point lies in the affine chart",
								"«aff»(P)",
								BySets(in, same.At(p)))
							c.Show(
								"the branch is the comparison the formula detects",
								// The formula is read over the function field's ring, the
								// branch over the geometric ring: the two are one ring.
								Simp(Fwd(branchDef), Fwd(ringsAgree)),
								By(affine, detects.At(p)))
						}))
					b.Take(zeta)
					b.Take(psi)
					b.Show(
						"the chart functions and the formula present the signature on the chart",
						By(chartValued, wellFormed, branches))
				}))
			coset := a.TermAs[locus]("«classInCoset»")
			a.Show(
				"the finite union of signature loci is finite or cofinite",
				By(
					closed,
					sub,
					smooth,
					finitelyManySignatures,
					models,
					onChart,
					GeometricAffineFormulaUnionDichotomy.Read(x).At(cases, branch, coset)))
		})
	}),
	Reading: "The class of P minus Q is curve_point_class at the pair of Q: the class of " +
		"the pair of P inverted times the pair of Q. The group of classes of degree zero is in " +
		"fact divisible, so every closed point lies in the coset; the statement is the step " +
		"that proof of divisibility takes, and asks nothing of n, the characteristic included.",
})}

// cosetBranchesOnChartProof: on chart zero the coset locus is the union of the
// signature branches. The data are those PointClassFibresConstructible
// obtains: the word d and the label words u, v of EffectiveCosetComparisonWords,
// the assignment fixed of ComparisonWordFixedLabels, the signatures
// Cases, valid and rows of curve_point_formula.CurvePointParameterSignatures,
// its pin i₀, h, E₀, and the coordinate lookup ξ of
// num_segment.ChartPinCoordinates. On chart zero a labeling of the slots that
// compares the two words is an admissible labeling with the point at slot 0,
// and those are the signature witnesses pinned at the point
// (curve_point_formula.PinnedSignatureWitnesses); ξ reads the pin.
func cosetBranchesOnChartProof(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Abbrev: Abbrev{
			{Name: "allow", Text: "λγ:(num → prod(set(A), set(A))). ∀z:num. " +
				"    z ∈ «slots» ⇒ " +
				"    «fieldClosedPoint»(γ(z)) ∧ (z ∈ «fixedSlots» ⇒ γ(z) = fixed(z)) ∧ (z = 0 ⇒ «aff»(γ(z)))"},
			{Name: "sameLabeledClass", Text: "λγ:(num → prod(set(A), set(A))). " +
				"    «geometricClass»(«labelProduct»(γ, u)) = «geometricClass»(«labelProduct»(γ, v))"},
			{Name: "pin", Text: "λp:prod(set(A), set(A)). λρ:(num → A). " +
				"    «ev»(p, X.coordinate) = ρ(i₀) ∧ (∀e:A. e ∈ E₀ ⇒ «ev»(p, e) = ρ(h(e)))"},
			{Name: "coordPin", Text: "λp:prod(set(A), set(A)). λρ:(num → A). ∀j:num. " +
				"    j ∈ insert(i₀, image(h, E₀)) ⇒ ρ(j) = «ev»(p, ξ(j))"},
			{Name: "branch", Text: "λθ:(num → prod(bool, prod(bool, prod(set(A), set(A))))). " +
				"λp:prod(set(A), set(A)). " +
				"∃ρ:(num → A). " +
				"    «total»(ρ) ∧ valid(θ, ρ) ∧ «coordPin»(p, ρ) ∧ «sameLabeledClass»(rows(θ, ρ))"},
		},
		Binders: "∀X:curve_model(A). " +
			"∀Q:prod(set(A), set(A)). " +
			"∀C:set(prod(set(A), set(A))). " +
			"∀n:num. " +
			"∀d:list(prod(set(A), set(A))). " +
			"∀u v:list(num). " +
			"∀fixed:(num → prod(set(A), set(A))). " +
			"∀Cases:set(num → prod(bool, prod(bool, prod(set(A), set(A))))). " +
			"∀valid:((num → prod(bool, prod(bool, prod(set(A), set(A))))) → (num → A) → bool). " +
			"∀rows:((num → prod(bool, prod(bool, prod(set(A), set(A))))) → " +
			"        (num → A) → " +
			"        num → " +
			"        prod(set(A), set(A))). " +
			"∀i₀:num. " +
			"∀h:(A → num). " +
			"∀E₀:set(A). " +
			"∀ξ:(num → A).",
		Hypotheses: []string{
			"∀P:prod(set(A), set(A)). " +
				"    (P ∈ «geometricClosedPoints» ⇔ «fieldClosedPoint»(P)) ∧ " +
				"    («geometricClosedPoint»(P) ⇔ «fieldClosedPoint»(P))",
			"∀p:prod(set(A), set(A)). " +
				"    «geometricClosedPoint»(p) ⇒ " +
				"    («classInCoset»(p) ⇔ " +
				"        ∃γ:(num → prod(set(A), set(A))). «labels»(p, d, γ) ∧ «sameLabeledClass»(γ))",
			"∀z:num. list_member(z, u) ∨ list_member(z, v) ⇒ z ∈ «slots»",
			"∀p:prod(set(A), set(A)). " +
				"∀onChart:(prod(set(A), set(A)) → bool). " +
				"∀γ:(num → prod(set(A), set(A))). " +
				"    onChart(p) ⇒ " +
				"    («labels»(p, d, γ) ⇔ " +
				"        (∀z:num. " +
				"            z ∈ «slots» ⇒ " +
				"            γ(z) ∈ «geometricClosedPoints» ∧ " +
				"            (z ∈ «fixedSlots» ⇒ γ(z) = fixed(z)) ∧ " +
				"            (z = 0 ⇒ onChart(γ(z)))) ∧ " +
				"        γ(0) = p)",
			"0 ∈ «slots»",
			"∀γ:(num → prod(set(A), set(A))). " +
				"    «allow»(γ) ⇔ " +
				"    ∃θ:(num → prod(bool, prod(bool, prod(set(A), set(A))))). ∃ρ:(num → A). " +
				"        θ ∈ Cases ∧ " +
				"        «total»(ρ) ∧ " +
				"        valid(θ, ρ) ∧ " +
				"        (∀z:num. z ∈ «slots» ⇒ rows(θ, ρ, z) = γ(z) ∧ (z = 0 ⇒ «pin»(γ(z), ρ)))",
			"∀θ:(num → prod(bool, prod(bool, prod(set(A), set(A))))). ∀ρ:(num → A). ∀P:prod(set(A), set(A)). " +
				"    θ ∈ Cases ∧ «total»(ρ) ∧ valid(θ, ρ) ∧ «aff»(P) ∧ «pin»(P, ρ) ⇒ rows(θ, ρ, 0) = P",
			"∀ρ:(num → A). ∀ev:(A → A). " +
				"    ev(X.coordinate) = ρ(i₀) ∧ (∀e:A. e ∈ E₀ ⇒ ev(e) = ρ(h(e))) ⇔ " +
				"    ∀j:num. j ∈ insert(i₀, image(h, E₀)) ⇒ ρ(j) = ev(ξ(j))",
		},
		Conclusion: "∀p:prod(set(A), set(A)). " +
			"    p ∈ «chartPoints» ⇒ " +
			"    («classInCoset»(p) ⇔ " +
			"        ∃θ:(num → prod(bool, prod(bool, prod(set(A), set(A))))). θ ∈ Cases ∧ «branch»(θ, p))",
	}, func(
		a *Argument,
		X *Expr[smooth_curve.CurveModel[A]],
		Q *Expr[Prod[Set[A], Set[A]]],
		C *Expr[Set[Prod[Set[A], Set[A]]]],
		n *Expr[Nat],
		d *Expr[l.List[Prod[Set[A], Set[A]]]],
		u, v *Expr[l.List[Nat]],
		fixed *Expr[Fun[Nat, Prod[Set[A], Set[A]]]],
		Cases *Expr[Set[Fun[Nat, Prod[Bool, Prod[Bool, Prod[Set[A], Set[A]]]]]]],
		valid *Expr[Fun[Fun[Nat, Prod[Bool, Prod[Bool, Prod[Set[A], Set[A]]]]], Fun[Fun[Nat, A], Bool]]],
		rows *Expr[Fun[Fun[Nat, Prod[Bool, Prod[Bool, Prod[Set[A], Set[A]]]]], Fun[Fun[Nat, A], Fun[Nat, Prod[Set[A], Set[A]]]]]],
		i0 *Expr[Nat],
		h *Expr[Fun[A, Nat]],
		E0 *Expr[Set[A]],
		ξ *Expr[Fun[Nat, A]],
		given Fact,
	) {
		type pt = Prod[Set[A], Set[A]]
		type lab = Fun[Nat, pt]
		type env = Fun[Nat, A]
		type sig = Fun[Nat, Prod[Bool, Prod[Bool, pt]]]
		facts := a.Conjuncts(
			given,
			"a closed point is closed over the function field's ring",
			"at each closed point the two words decide the coset",
			"u and v use only slots",
			"a labeling naming d is one with the fixed points",
			"slot 0 is a slot",
			"the signatures cover the admissible labelings",
			"pinning reads the chosen point",
			"ξ reads the pin")
		same, atPoint, inSlots, encodesWords, baseActive, signaturesCover, pinningReads, lookupEvaluates :=
			facts[0], facts[1], facts[2], facts[3], facts[4], facts[5], facts[6], facts[7]
		slots := a.TermAs[Set[Nat]]("«slots»")
		zero := a.TermAs[Nat]("0")
		kbar := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		aff := a.TermAs[Fun[pt, Bool]]("«aff»")
		pinsAgree := a.Have(
			"the pin and its reading through ξ agree",
			"∀P:prod(set(A), set(A)). ∀ρ:(num → A). «pin»(P, ρ) ⇔ «coordPin»(P, ρ)",
			Derive(func(b *Argument) {
				b.FixAs[pt]("P")
				rho := b.FixAs[env]("ρ")
				b.Show(
					"use the point evaluation as the lookup function",
					By(lookupEvaluates.At(rho, b.TermAs[Fun[A, A]]("«ev»(P)"))))
			}))
		loc := a.Have(
			"the comparison depends only on the points at the slots",
			Statement{
				Binders: "∀γ δ:(num → prod(set(A), set(A))).",
				Hypotheses: []string{
					"∀z:num. z ∈ «slots» ⇒ γ(z) = δ(z)",
				},
				Conclusion: "«sameLabeledClass»(γ) ⇔ «sameLabeledClass»(δ)",
			},
			Derive(func(b *Argument) {
				gamma := b.FixAs[lab]("γ")
				delta := b.FixAs[lab]("δ")
				agree := b.Assume()
				onU := b.Have(
					"the labelings agree at each label of u",
					"∀z:num. list_member(z, u) ⇒ γ(z) = δ(z)",
					b.ForEach(func(slot *Expr[Nat]) Action {
						return By(inSlots.At(slot), agree.At(slot))
					}))
				onV := b.Have(
					"the labelings agree at each label of v",
					"∀z:num. list_member(z, v) ⇒ γ(z) = δ(z)",
					b.ForEach(func(slot *Expr[Nat]) Action {
						return By(inSlots.At(slot), agree.At(slot))
					}))
				wordsAgree := b.Have(
					"the corresponding words carry equal point labels",
					"list_map(γ, u) = list_map(δ, u) ∧ list_map(γ, v) = list_map(δ, v)",
					By(onU, onV, l.MapCongruence.At(gamma, delta, u), l.MapCongruence.At(gamma, delta, v)))
				b.Show(
					"equal products have equal classes",
					By(wordsAgree))
			}))
		encoded := a.Have(
			"on the affine chart an admissible labeling with the "+
				"prescribed point is exactly a pinned signature witness",
			Statement{
				Binders: "∀p:prod(set(A), set(A)).",
				Hypotheses: []string{
					"«aff»(p)",
				},
				Conclusion: "(∃γ:(num → prod(set(A), set(A))). «allow»(γ) ∧ γ(0) = p ∧ «sameLabeledClass»(γ)) ⇔ " +
					"∃θ:(num → prod(bool, prod(bool, prod(set(A), set(A))))). ∃ρ:(num → A). " +
					"    θ ∈ Cases ∧ «total»(ρ) ∧ valid(θ, ρ) ∧ «pin»(p, ρ) ∧ «sameLabeledClass»(rows(θ, ρ))",
			},
			By(
				baseActive,
				signaturesCover,
				pinningReads,
				loc,
				At(
					curve_point_formula.PinnedSignatureWitnesses,
					slots,
					zero,
					kbar,
					Cases,
					valid,
					rows,
					a.TermAs[Fun[lab, Bool]]("«allow»"),
					a.TermAs[Fun[lab, Bool]]("«sameLabeledClass»"),
					aff,
					a.TermAs[Fun[pt, Fun[env, Bool]]]("«pin»"))))
		p := a.FixAs[pt]("p")
		in := a.Assume()
		onChart := a.Have(
			"the point is closed and lies on the first chart",
			"«geometricClosedPoint»(p) ∧ «aff»(p)",
			BySets(in, same.At(p)))
		letters := a.Have(
			"at this point a labeling naming d is an admissible labeling with p at slot 0",
			"∀γ:(num → prod(set(A), set(A))). «labels»(p, d, γ) ⇔ «allow»(γ) ∧ γ(0) = p",
			Derive(func(b *Argument) {
				gamma := b.FixAs[lab]("γ")
				closedSlots := b.Have(
					"a point at a slot is closed in either reading",
					"∀z:num. γ(z) ∈ «geometricClosedPoints» ⇔ «fieldClosedPoint»(γ(z))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("z")
						c.Show(
							"specialize at this label",
							By(same.At(c.TermAs[pt]("γ(z)"))))
					}))
				b.Show(
					"use the prescribed part of the assignment, each slot read as a closed point of the function field",
					Simp(Fwd(closedSlots)),
					By(b.Simplified(GroupPremises(onChart, encodesWords.At(p, aff, gamma)), Fwd(closedSlots))))
			}))
		a.Iff()
		a.Forward(
			"choose the labeling supplied by the coset criterion",
			func(b *Argument, member Fact) {
				gamma, compared := b.ObtainAs[lab](
					"take its comparison labeling",
					"∃γ:(num → prod(set(A), set(A))). «labels»(p, d, γ) ∧ «sameLabeledClass»(γ)",
					By(onChart, atPoint.At(p), member),
					Named("γ"))
				admissible := b.Have(
					"the labeling is admissible with the prescribed point",
					"∃δ:(num → prod(set(A), set(A))). «allow»(δ) ∧ δ(0) = p ∧ «sameLabeledClass»(δ)",
					Witness(gamma),
					By(compared, letters.At(gamma)))
				theta, rho, pinned := b.Obtain2As[sig, env](
					"choose its signature and tuple",
					"∃θ:(num → prod(bool, prod(bool, prod(set(A), set(A))))). ∃ρ:(num → A). "+
						"    θ ∈ Cases ∧ «total»(ρ) ∧ valid(θ, ρ) ∧ «pin»(p, ρ) ∧ «sameLabeledClass»(rows(θ, ρ))",
					By(onChart, admissible, encoded.At(p)),
					Named("θ", "ρ"))
				b.Take(theta)
				branch := b.Have(
					"the tuple, read through ξ, witnesses this branch",
					"«branch»(θ, p)",
					Witness(rho),
					By(pinned, pinsAgree.At(p, rho)))
				b.Show(
					"include its branch",
					By(pinned, branch))
			})
		a.Backward(
			"recover the effective divisor comparison",
			func(b *Argument, union Fact) {
				theta, inBranch := b.UnpackAs[sig](union, "θ")
				rho, legal := b.ObtainAs[env](
					"take a legal tuple in this branch",
					"∃ρ:(num → A). «total»(ρ) ∧ valid(θ, ρ) ∧ «coordPin»(p, ρ) ∧ «sameLabeledClass»(rows(θ, ρ))",
					By(inBranch),
					Named("ρ"))
				pinned := b.Have(
					"the signature and tuple jointly represent the pinned comparison",
					"∃θ:(num → prod(bool, prod(bool, prod(set(A), set(A))))). ∃ρ:(num → A). "+
						"    θ ∈ Cases ∧ «total»(ρ) ∧ valid(θ, ρ) ∧ «pin»(p, ρ) ∧ «sameLabeledClass»(rows(θ, ρ))",
					Witness(theta),
					Witness(rho),
					By(inBranch, legal, pinsAgree.At(p, rho)))
				gamma, admissible := b.ObtainAs[lab](
					"decode the tuple as an admissible labeling",
					"∃γ:(num → prod(set(A), set(A))). «allow»(γ) ∧ γ(0) = p ∧ «sameLabeledClass»(γ)",
					By(onChart, pinned, encoded.At(p)),
					Named("γ"))
				compared := b.Have(
					"this labeling satisfies the effective comparison",
					"∃γ:(num → prod(set(A), set(A))). «labels»(p, d, γ) ∧ «sameLabeledClass»(γ)",
					Witness(gamma),
					By(admissible, letters.At(gamma)))
				b.Show(
					"apply the effective comparison at the closed point",
					By(onChart, compared, atPoint.At(p)))
			})
	})
}
