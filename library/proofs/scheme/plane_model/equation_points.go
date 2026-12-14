// equation_points.go — a solution of the plane equation is a point of the chart.
// The chart is k[t][z], and the point is the inclusion of k lifted twice: to k[t],
// t being transcendental, and on to k[t][z], the solution being a root of the moved
// minimal polynomial of z, whose coefficients lie in k[t].

package plane_model

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/algebra_points"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaneModelOverPolynomials — the polynomial of an integral plane model lies over k[t]:
// below its degree the weight clause writes each coefficient as a polynomial in t, at its
// degree the coefficient is one, the minimal polynomial being monic, and above it zero.
var PlaneModelOverPolynomials = planeModelOverPolynomialsThm{family.Add(registry.ProofEntry{
	Name: "PlaneModelOverPolynomials",
	Key:  "prop_a36046fde5eb732b",
	Build: family.Theorem(Statement{
		Binders:    "∀P:integral_plane_model(A).",
		Conclusion: "polynomial_over(«pmPolynomialsInK», P.equation)",
	}, func(a *Argument, model Fact) {
		P := ReadPlaneModel(a, model)
		inField := PlaneModelFunctionsSubfield.Read(model).AsFact()
		function := a.TermAs[FieldOps[A]]("restrict_field(P.ambient, P.functions)")
		functionRing := a.TermAs[RingOps[A]]("field_ring(restrict_field(P.ambient, P.functions))")
		zero, one := a.TermAs[A]("P.ambient.zero"), a.TermAs[A]("P.ambient.one")
		polynomials := a.TermAs[Set[A]]("«pmPolynomialsInK»")
		rational := a.TermAs[Set[A]]("«pmRationalInK»")
		functionField := a.Have(
			"K is a field under the operations of M",
			"field_on(restrict_field(P.ambient, P.functions))",
			By(inField, field.SubfieldFieldOn.Read(P.Ambient).At(P.Functions)))
		data := a.Conjuncts(
			a.Unfolded(model, IntegralPlaneModel),
			"the ambient field is a field",
			"K is a subfield of it",
			"K is regular over k",
			"t lies in K",
			"t is transcendental over k",
			"z lies in K",
			"z generates K over k(t)",
			"F is the minimal polynomial of z over k(t)",
			"F is separable over k(t)",
			"F has positive degree",
			"the weight is positive",
			"the lower coefficients of F are polynomials in t")
		regular, tInK, transcendental, zInK, minimal, lower :=
			data[2], data[3], data[4], data[5], data[7], data[11]
		tMember := a.MemberOf[on.Any](P.Parameter, tInK)
		zMember := a.MemberOf[on.Any](P.Generator, zInK)
		kField := a.Have(
			"k is a subfield of K",
			"subfield(restrict_field(P.ambient, P.functions), P.constants)",
			By(regular, function_field.RegularFunctionFieldDef.At(function, P.Constants, P.Functions)))
		rationalField := a.Have(
			"k(t) is a subfield of K",
			"subfield(restrict_field(P.ambient, P.functions), «pmRationalInK»)",
			By(
				kField,
				tInK,
				algebraic_element.AdjoinElementSubfield.Read(functionField).At(P.Constants, tMember)))
		polynomialRing := a.Have(
			"k[t] is a subring of K",
			"subring(field_ring(restrict_field(P.ambient, P.functions)), «pmPolynomialsInK»)",
			By(
				kField,
				tInK,
				algebraic_element.PolynomialImageRing.Read(functionField).At(P.Constants, tMember)))
		algebraic := a.Have(
			"z is algebraic over k(t), K being algebraic over "+
				"the rational functions of any transcendental element",
			"algebraic_over(restrict_field(P.ambient, P.functions), «pmRationalInK», P.generator)",
			By(
				regular,
				tInK,
				transcendental,
				zInK,
				rational_function_field.AlgebraicOverAnyTranscendental.Read(functionField).At(
					P.Constants, P.Functions, P.Parameter, P.Generator)))
		spec := a.Conjuncts(
			a.Have(
				"so F is a monic polynomial over k(t)",
				"polynomial_over(«pmRationalInK», P.equation) ∧ polynomial_monic(P.equation)",
				minimal.Rw(),
				By(
					rationalField,
					algebraic,
					algebraic_element.MinimalPolynomialSpec.Read(functionField).At(rational, zMember))),
			"F is a polynomial over k(t)",
			"it is monic")
		overRational, monic := spec[0], spec[1]
		values := a.Have(
			"k[t] is the set of the values at t of the polynomials over k",
			"∀u:A. "+
				"    u ∈ «pmPolynomialsInK» ⇔ "+
				"    ∃p:(num → A). polynomial_over(P.constants, p) ∧ u = polynomial_eval(p, P.parameter)",
			Unfold(algebraic_element.PolynomialImageDef),
			SetTac())
		coefficients := a.Have(
			"every coefficient of F lies in k[t]",
			"∀i:num. P.equation(i) ∈ «pmPolynomialsInK»",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Cases(c.TermAs[Bool]("i < polynomial_degree(P.equation)"))
				c.When(
					"below the degree the weight clause writes it as a polynomial in t",
					func(d *Argument, below Fact) {
						d.Show(
							"so it lies in k[t]",
							By(below, lower.At(i), values.At(d.TermAs[A]("P.equation(i)"))))
					})
				c.Otherwise(
					"at or above the degree it is one or zero",
					func(d *Argument, notBelow Fact) {
						d.Cases(d.TermAs[Bool]("i = polynomial_degree(P.equation)"))
						d.When(
							"at the degree F is monic",
							func(e *Argument, at Fact) {
								e.Show(
									"and k[t] holds one",
									By(
										monic,
										polynomialRing,
										at,
										polynomial.PolynomialMonicDef.At(zero, one, P.Equation),
										comm_ring.SubringOne.At(functionRing, polynomials)))
							})
						d.Otherwise(
							"above the degree the coefficient of a polynomial is zero",
							func(e *Argument, notAt Fact) {
								above := e.Have(
									"i lies past the degree",
									"suc(polynomial_degree(P.equation)) ≤ i",
									ByArith(notBelow, notAt))
								e.Show(
									"and k[t] holds zero",
									By(
										above,
										overRational,
										polynomialRing,
										comm_ring.SubringZero.At(functionRing, polynomials),
										polynomial.DegreeVec.At(zero, rational, P.Equation),
										vec_space.VecDef.At(
											zero, e.VecAt[A](e.TermAs[Nat]("suc(polynomial_degree(P.equation))"), "P.equation"))))
							})
					})
			}))
		a.Show(
			"F has finite support, being over k(t), and its coefficients lie in k[t]",
			By(
				coefficients,
				overRational,
				polynomial.PolynomialOverDef.At(zero, rational, P.Equation),
				polynomial.PolynomialOverDef.At(zero, polynomials, P.Equation)))
	}),
})}

// PlaneSolutionPoint — for a plane model whose equation is a plane equation F read at t,
// a solution (x, y) of F in a field l over k is a point of the chart k[t][z] over k,
// sending t to x and z to y: the point is the identity of k lifted to k[t] at x, t being
// transcendental, and then to k[t][z] at y, y being a root of the minimal polynomial of z
// moved to the coefficients F(i)(x).
var PlaneSolutionPoint = planeSolutionPointThm{family.Add(registry.ProofEntry{
	Name: "PlaneSolutionPoint",
	Key:  "prop_9a67b7b9cdcd55d7",
	Build: family.Theorem(Statement{
		Binders: "∀P:integral_plane_model(A). ∀l:set(A). ∀F:(num → num → A). ∀x y:A.",
		Hypotheses: []string{
			"absolute_plane_equation(P.ambient, P.constants, F)",
			"P.equation = «f»",
			"subfield(P.ambient, l)",
			"P.constants ⊆ l",
			"x ∈ l",
			"y ∈ l",
			"polynomial_eval(λi:num. polynomial_eval(F(i), x), y) = P.ambient.zero",
		},
		Conclusion: "∃φ:(A → A). " +
			"    φ ∈ algebra_points(«chartRing», «T», P.constants, λu:A. u) ∧ " +
			"    φ(P.parameter) = x ∧ " +
			"    φ(P.generator) = y",
		Abbrev: Abbrev{
			{Name: "f", Text: "λi:num. polynomial_eval(F(i), P.parameter)"},
			{Name: "chartRing", Text: "restrict_ring(field_ring(P.ambient), «pmChart0»)"},
			{Name: "T", Text: "restrict_ring(field_ring(P.ambient), l)"},
			{Name: "Pk", Text: "polynomial_ring(restrict_ring(field_ring(P.ambient), P.constants))"},
			{Name: "minimal", Text: "minimal_polynomial(restrict_field(P.ambient, P.functions), " +
				"    «pmRationalInK», " +
				"    P.generator)"},
			{Name: "zeroed", Text: "λw:A. COND(w ∈ «chartRing».carrier, ψ(w), «T».zero)"},
		},
	}, func(
		a *Argument,
		model Fact,
		l *Expr[Set[A]],
		F *Arrow2[Nat, Nat, A],
		x, y *Expr[A],
		equation, link, lField, kInL, xIn, yIn, root Fact,
	) {
		P := ReadPlaneModel(a, model)
		inField := PlaneModelFunctionsSubfield.Read(model).AsFact()
		function := a.TermAs[FieldOps[A]]("restrict_field(P.ambient, P.functions)")
		target := a.TermAs[RingOps[A]]("«T»")
		polynomials := a.TermAs[Set[A]]("«pmPolynomialsInK»")
		rational := a.TermAs[Set[A]]("«pmRationalInK»")
		identity := a.TermAs[Fun[A, A]]("λu:A. u")
		zero := a.TermAs[A]("P.ambient.zero")
		functionField := a.Have(
			"K is a field under the operations of M",
			"field_on(restrict_field(P.ambient, P.functions))",
			By(inField, field.SubfieldFieldOn.Read(P.Ambient).At(P.Functions)))
		data := a.Conjuncts(
			a.Unfolded(model, IntegralPlaneModel),
			"the ambient field is a field",
			"K is a subfield of it",
			"K is a regular function field over k",
			"t lies in K",
			"t is transcendental over k",
			"z lies in K",
			"t and z generate K",
			"f is the minimal polynomial of z over k(t)",
			"f is separable",
			"f has positive degree",
			"the weight is positive",
			"the coefficients of f have bounded degree")
		regular, tInK, transcendental, zInK, isMinimal := data[2], data[3], data[4], data[5], data[7]
		kField := a.Have(
			"k is a subfield of K",
			"subfield(restrict_field(P.ambient, P.functions), P.constants)",
			By(
				regular,
				function_field.RegularFunctionFieldDef.At(
					function, P.Constants, a.TermAs[Set[A]]("restrict_field(P.ambient, P.functions).carrier"))))
		algebraic := a.Have(
			"z is algebraic over k(t), K being algebraic over "+
				"the rational functions of any transcendental element",
			"algebraic_over(restrict_field(P.ambient, P.functions), «pmRationalInK», P.generator)",
			By(
				regular,
				tInK,
				transcendental,
				zInK,
				rational_function_field.AlgebraicOverAnyTranscendental.Read(functionField).At(
					P.Constants, P.Functions, P.Parameter, P.Generator)))
		rationalField := a.Have(
			"k(t) is a subfield of K",
			"subfield(restrict_field(P.ambient, P.functions), «pmRationalInK»)",
			By(
				kField,
				tInK,
				algebraic_element.AdjoinElementSubfield.Read(functionField).AsFact().At(P.Constants, P.Parameter)))
		polynomialFacts := a.Conjuncts(
			a.Have(
				"k[t] is a subring of K between k and k(t)",
				"subring(field_ring(restrict_field(P.ambient, P.functions)), «pmPolynomialsInK») ∧ "+
					"P.constants ⊆ «pmPolynomialsInK» ∧ "+
					"P.parameter ∈ «pmPolynomialsInK» ∧ "+
					"«pmPolynomialsInK» ⊆ «pmRationalInK»",
				By(
					kField,
					tInK,
					algebraic_element.PolynomialImageRing.Read(functionField).AsFact().At(P.Constants, P.Parameter))),
			"k[t] is a subring of K",
			"holding k",
			"and t",
			"inside k(t)")
		polynomialsSubring, kInPolynomials, tInPolynomials, polynomialsInRational :=
			polynomialFacts[0], polynomialFacts[1], polynomialFacts[2], polynomialFacts[3]
		equationData := a.Conjuncts(
			a.Unfolded(equation, AbsolutePlaneEquationDef),
			"F is a polynomial over k[X]",
			"F is monic",
			"F has positive degree",
			"F is absolutely irreducible",
			"F is separable in Z")
		rowsOverK := equationData[0]
		coefficients := a.Have(
			"each coefficient of F is a polynomial over k",
			"∀i:num. polynomial_over(P.constants, F(i))",
			By(
				rowsOverK,
				polynomial.PolynomialOverDef.At(
					a.TermAs[Fun[Nat, A]]("«Pk».zero"), a.TermAs[Set[Fun[Nat, A]]]("«Pk».carrier"), F)))
		minimalOver := a.Have(
			"the minimal polynomial of z over k(t) is f, so it is over k[t]",
			"polynomial_over(restrict_field(P.ambient, P.functions).zero, «pmPolynomialsInK», «minimal»)",
			isMinimal.RwRev(),
			By(Read(PlaneModelOverPolynomials, model)))
		scalarRing := a.Have(
			"k is a ring under the operations of M",
			"comm_ring_on(restrict_ring(field_ring(restrict_field(P.ambient, P.functions)), P.constants))",
			By(kField, field.SubfieldCommRing.Read(functionField).AsFact().At(P.Constants)))
		targetRing := a.Have(
			"l is a ring under the operations of M",
			"comm_ring_on(«T»)",
			By(lField, field.SubfieldCommRing.Read(P.Ambient).At(l)))
		inclusion := a.Have(
			"k includes into l",
			"ring_homomorphism( "+
				"    restrict_ring(field_ring(restrict_field(P.ambient, P.functions)), P.constants), «T», λu:A. u)",
			Unfold(ring_homomorphism.RingHomomorphism),
			BySets(scalarRing, targetRing, kInL))
		φ, firstLift := a.ObtainAs[Fun[A, A]](
			"the inclusion of k lifts to k[t], sending t to x",
			"∃φ:(A → A). "+
				"    ring_homomorphism( "+
				"        restrict_ring(field_ring(restrict_field(P.ambient, P.functions)), «pmPolynomialsInK»), "+
				"        «T», "+
				"        φ) ∧ "+
				"    (∀c:A. c ∈ P.constants ⇒ φ(c) = c) ∧ "+
				"    φ(P.parameter) = x",
			By(
				functionField,
				kField,
				field.SubfieldSubring.Read(functionField).AsFact().At(P.Constants),
				tInK,
				transcendental,
				inclusion,
				xIn,
				algebraic_element.TranscendentalLift.At(function, target, P.Constants, identity, P.Parameter, x)))
		first := a.Conjuncts(
			firstLift,
			"φ is a ring map on k[t]",
			"φ fixes k",
			"φ sends t to x")
		φMap, φFixes, φAtT := first[0], first[1], first[2]
		polynomialScalars := a.TermAs[RingOps[A]](
			"restrict_ring(field_ring(restrict_field(P.ambient, P.functions)), «pmPolynomialsInK»)")
		moved := a.Have(
			"φ moves each coefficient of f to the value of F(i) at x",
			"∀i:num. φ(polynomial_eval(F(i), P.parameter)) = polynomial_eval(F(i), x)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				row := c.TermAs[Fun[Nat, A]]("F(i)")
				fixed := c.Have(
					"φ fixes the coefficients of F(i), which lie in k",
					"(λj:num. φ(F(i, j))) = F(i)",
					Derive(func(d *Argument) {
						d.Do(Funext())
						d.FixAs[Nat]("j")
						d.Show(
							"a coefficient of F(i) lies in k",
							By(
								coefficients.At(i),
								polynomial.PolynomialOverDef.At(zero, P.Constants, row),
								φFixes.At(d.TermAs[A]("F(i, j)"))))
					}))
				overPolynomials := c.Have(
					"F(i) is a polynomial over k[t]",
					"polynomial_over(«pmPolynomialsInK», F(i))",
					By(
						kInPolynomials,
						coefficients.At(i),
						polynomial.PolynomialOverMono.At(zero, P.Constants, polynomials, row)))
				c.Show(
					"a ring map carries the value at t to the value at its image x",
					By(
						fixed,
						φMap,
						φAtT,
						overPolynomials,
						tInPolynomials,
						polynomial_evaluation.EvalAlongHomomorphism.At(polynomialScalars, target, φ, row, P.Parameter)))
			}))
		rootMoved := a.Have(
			"y is a root of the minimal polynomial moved along φ",
			"polynomial_eval(λi:num. φ(«minimal»(i)), y) = P.ambient.zero",
			Derive(func(c *Argument) {
				pointwise := c.Have(
					"the moved coefficients are the coefficients of the equation at x",
					"(λi:num. φ(«minimal»(i))) = λi:num. polynomial_eval(F(i), x)",
					Derive(func(d *Argument) {
						d.Do(Funext())
						d.FixAs[Nat]("i")
						d.Show(
							"the minimal polynomial is f",
							By(isMinimal, link, moved))
					}))
				c.Show(
					"which is the equation at (x, y)",
					By(pointwise, root))
			}))
		spec := a.Conjuncts(
			a.Have(
				"the minimal polynomial is monic and vanishes at z, and no "+
					"nonzero polynomial over k(t) vanishing at z has smaller degree",
				"polynomial_monic(restrict_field(P.ambient, P.functions).zero, "+
					"    restrict_field(P.ambient, P.functions).one, "+
					"    «minimal») ∧ "+
					"polynomial_eval(restrict_field(P.ambient, P.functions).add, "+
					"    restrict_field(P.ambient, P.functions).zero, "+
					"    restrict_field(P.ambient, P.functions).mul, "+
					"    restrict_field(P.ambient, P.functions).one, "+
					"    «minimal», "+
					"    P.generator) = "+
					"restrict_field(P.ambient, P.functions).zero ∧ "+
					"(∀q:(num → A). "+
					"    polynomial_over(restrict_field(P.ambient, P.functions).zero, «pmRationalInK», q) ∧ "+
					"    q ≠ vec_zero(restrict_field(P.ambient, P.functions).zero) ∧ "+
					"    polynomial_eval(restrict_field(P.ambient, P.functions).add, "+
					"        restrict_field(P.ambient, P.functions).zero, "+
					"        restrict_field(P.ambient, P.functions).mul, "+
					"        restrict_field(P.ambient, P.functions).one, "+
					"        q, "+
					"        P.generator) = "+
					"    restrict_field(P.ambient, P.functions).zero ⇒ "+
					"    polynomial_degree(restrict_field(P.ambient, P.functions).zero, «minimal») ≤ "+
					"    polynomial_degree(restrict_field(P.ambient, P.functions).zero, q))",
				By(
					rationalField,
					algebraic,
					algebraic_element.MinimalPolynomialSpec.Read(functionField).At(
						rational, a.MemberOf[on.Any](P.Generator, zInK)))),
			"it is monic",
			"it vanishes at z",
			"it has least degree over k(t)")
		monic, minimalRoot, leastOverRational := spec[0], spec[1], spec[2]
		least := a.Have(
			"so no nonzero polynomial over k[t] vanishing at z has smaller degree, k[t] lying in k(t)",
			Statement{
				Binders: "∀q:(num → A).",
				Hypotheses: []string{
					"polynomial_over(restrict_field(P.ambient, P.functions).zero, «pmPolynomialsInK», q)",
					"q ≠ vec_zero(restrict_field(P.ambient, P.functions).zero)",
					"polynomial_eval(restrict_field(P.ambient, P.functions).add, " +
						"    restrict_field(P.ambient, P.functions).zero, " +
						"    restrict_field(P.ambient, P.functions).mul, " +
						"    restrict_field(P.ambient, P.functions).one, " +
						"    q, " +
						"    P.generator) = " +
						"restrict_field(P.ambient, P.functions).zero",
				},
				Conclusion: "polynomial_degree(restrict_field(P.ambient, P.functions).zero, «minimal») ≤ " +
					"polynomial_degree(restrict_field(P.ambient, P.functions).zero, q)",
			},
			By(leastOverRational, polynomialsInRational, polynomial.PolynomialOverMono))
		ψ, secondLift := a.ObtainAs[Fun[A, A]](
			"φ lifts to k[t][z], sending z to y",
			"∃ψ:(A → A). "+
				"    ring_homomorphism(restrict_ring(field_ring(restrict_field(P.ambient, P.functions)), "+
				"            polynomial_image(field_ring(restrict_field(P.ambient, P.functions)), "+
				"                «pmPolynomialsInK», "+
				"                P.generator)), "+
				"        «T», "+
				"        ψ) ∧ "+
				"    (∀c:A. c ∈ «pmPolynomialsInK» ⇒ ψ(c) = φ(c)) ∧ "+
				"    ψ(P.generator) = y",
			By(
				functionField,
				polynomialsSubring,
				zInK,
				minimalOver,
				monic,
				minimalRoot,
				least,
				φMap,
				yIn,
				rootMoved,
				algebraic_element.HomomorphismExtendsAtRoot.Read(field.RingOn.Read(functionField)).AsFact().At(
					target, polynomials, φ, a.TermAs[Fun[Nat, A]]("«minimal»"), P.Generator, y)))
		second := a.Conjuncts(
			secondLift,
			"ψ is a ring map on k[t][z]",
			"ψ extends φ",
			"ψ sends z to y")
		ψMap, ψExtends, ψAtZ := second[0], second[1], second[2]
		chartIs := a.Have(
			"the chart is k[t][z]",
			"«pmChart0» = "+
				"polynomial_image(field_ring(restrict_field(P.ambient, P.functions)), "+
				"    «pmPolynomialsInK», "+
				"    P.generator)",
			Simp(Fwd(PlaneChartZeroDef), Fwd(field.RestrictFieldRing)),
			Refl())
		chartRing := a.TermAs[RingOps[A]]("«chartRing»")
		inAmbient := a.Simplified(ψMap, Rev(field.RestrictFieldRing), Fwd(module_record.RestrictRingTwice))
		pointMap := a.Have(
			"ψ is a ring map on the chart, restriction from K being restriction from M",
			"ring_homomorphism(«chartRing», «T», ψ)",
			Simp(Fwd(PlaneChartZeroDef)),
			By(inAmbient))
		inChart := a.Conjuncts(
			a.Have(
				"the chart holds k[t] and z",
				"«pmPolynomialsInK» ⊆ «pmChart0» ∧ P.generator ∈ «pmChart0»",
				By(
					chartIs,
					polynomialsSubring,
					zInK,
					algebraic_element.PolynomialImageSubring.Read(functionField).AsFact().At(
						polynomials, P.Generator))),
			"the chart holds k[t]",
			"the chart holds z")
		polynomialsInChart, zInChart := inChart[0], inChart[1]
		kInChart := a.Have(
			"k lies in the chart",
			"P.constants ⊆ «chartRing».carrier",
			BySets(kInPolynomials, polynomialsInChart))
		fixesK := a.Have(
			"ψ fixes k, extending φ",
			"∀c:A. c ∈ P.constants ⇒ ψ(c) = c",
			Derive(func(d *Argument) {
				c := d.FixAs[A]("c")
				inScalars := d.Assume()
				inPolynomials := d.Have(
					"c lies in k[t]",
					"c ∈ «pmPolynomialsInK»",
					BySets(kInPolynomials, inScalars))
				d.Show(
					"ψ extends φ, and φ fixes k",
					By(inPolynomials, inScalars, ψExtends.At(c), φFixes.At(c)))
			}))
		zeroed := a.Conjuncts(
			a.Have(
				"set to zero off the chart, ψ is a point of the chart",
				"«zeroed» ∈ algebra_points(«chartRing», «T», P.constants, λu:A. u) ∧ "+
					"(∀w:A. w ∈ «chartRing».carrier ⇒ «zeroed»(w) = ψ(w))",
				By(
					pointMap,
					kInChart,
					fixesK,
					algebra_points.AlgebraPointsOfRingMap.At(chartRing, target, P.Constants, identity, ψ))),
			"it is a point of the chart",
			"it is ψ on the chart")
		point, agreesWithψ := zeroed[0], zeroed[1]
		onChart := a.Have(
			"the chart holds t and z",
			"P.parameter ∈ «chartRing».carrier ∧ P.generator ∈ «chartRing».carrier",
			BySets(polynomialsInChart, zInChart, tInPolynomials))
		a.Take(a.TermAs[Fun[A, A]]("«zeroed»"))
		a.Show(
			"it sends t to x and z to y",
			By(
				point,
				onChart,
				agreesWithψ.At(P.Parameter),
				agreesWithψ.At(P.Generator),
				tInPolynomials,
				ψExtends.At(P.Parameter),
				ψAtZ,
				φAtT))
	}),
})}
