package chart_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	rfc "github.com/euc-ai/xugo/library/proofs/algebra/field/ring_formula_combinators"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	fo "github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartParameterCoordinate lifts one basis coordinate of a chart parameter
// polynomial into k[t]: the lift is a polynomial in t over the polynomials
// in the parameters, and at parameters in k it specializes to the lift of
// the coordinate of the specialized polynomial.
var ChartParameterCoordinate = chartParameterCoordinateThm{family.Add(registry.ProofEntry{
	Name: "ChartParameterCoordinate",
	Key:  "prop_22f4b54a7f51ff49",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "coord", Text: "λz:A. module_basis_coordinates(«lineRing», «chartModule», E, z, e)"},
		{Name: "pLine", Text: "λm:(num → num). «coord»(Y(m))"},
		{Name: "coeff", Text: "λj:num. λm:(num → num). «lift»(«coord»(Y(m)), j)"},
		{Name: "univar", Text: "λθ:(num → A). λj:num. polynomial_value(«constants», «coeff»(j), θ)"},
	},
		Binders: "∀L:field_on(A). ∀k S E:set(A). ∀t e:A. ∀T:set(num). ∀Y:((num → num) → A).",
		Hypotheses: []string{
			"chart_over_line(L, k, t, S, E)",
			"e ∈ E",
			"Y ∈ polynomial_algebra(«chart», T)",
		},
		Conclusion: "«coeff» ∈ polynomial_ring(polynomial_algebra_ring(«constants», T)).carrier ∧ " +
			"(∀θ:(num → A). " +
			"    (∀i:num. i ∈ T ⇒ θ(i) ∈ k) ⇒ " +
			"    «univar»(θ) ∈ «polynomials».carrier ∧ " +
			"    «eval»(«univar»(θ)) = «coord»(polynomial_value(«chart», Y, θ)))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, S, E *Expr[Set[A]],
		t, e *Expr[A],
		T *Expr[Set[Nat]],
		Y *Expr[Fun[Fun[Nat, Nat], A]],
		chart, eIn, yPoly Fact,
	) {
		LL := a.TermAs[field.FieldOps[A]]("L")
		R := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		B := a.TermAs[module_record.RingOps[A]]("«lineRing»")
		line := a.TermAs[Set[A]]("«line»")
		P := a.TermAs[module_record.RingOps[Fun[Nat, A]]]("«polynomials»")
		lift := a.TermAs[Fun[A, Fun[Nat, A]]]("«lift»")
		ring := field.RingOn.Read(L)
		base := a.Simplified(GroupPremises(chart, ChartOverItsLine.Read(L).At(k, S, E, t)))
		constants := a.Have(
			"the constants form a subring",
			"subring(field_ring(L), k)",
			By(L, base, field.SubfieldSubring.At(LL, k)))
		baseRing := a.Have(
			"the line operations form a commutative ring",
			"comm_ring_on(«lineRing»)",
			By(ring, base, comm_ring.SubringRingOn.At(R, line)))
		coord := a.Have(
			"taking a basis coordinate commutes with parameter evaluation",
			"«pLine» ∈ polynomial_algebra(«lineRing», T) ∧ "+
				"(∀θ:(num → A). "+
				"    (∀i:num. i ∈ T ⇒ θ(i) ∈ k) ⇒ "+
				"    «coord»(polynomial_value(«chart», Y, θ)) = polynomial_value(«lineRing», «pLine», θ))",
			By(
				ring,
				constants,
				base,
				eIn,
				yPoly,
				pe.BasisCoordinateOfParametricPolynomial.At(R, k, line, S, E, e, T, Y)))
		inv := a.Have(
			"the polynomial lift is a ring homomorphism and preserves constants",
			"ring_homomorphism(«lineRing», «polynomials», «lift») ∧ "+
				"(∀z:A. z ∈ «line» ⇒ «eval»(«lift»(z)) = z) ∧ "+
				"(∀c:A. "+
				"    c ∈ k ⇒ "+
				"    «lift»(c) = "+
				"    vec_scalar_mul(field_ring(L).mul, c, basis_vector(field_ring(L).zero, field_ring(L).one, 0)))",
			By(
				ring,
				constants,
				base,
				polynomial_evaluation.InverseLineLift.At(R, k, line, t),
				field.FieldRingDef.At(LL)))
		coeff := a.Have(
			"lifting the coefficients gives a polynomial over the scalar parameter polynomials",
			"«coeff» ∈ polynomial_ring(polynomial_algebra_ring(«constants», T)).carrier ∧ "+
				"(∀θ:(num → A). ∀j:num. "+
				"    (∀i:num. i ∈ T ⇒ θ(i) ∈ k) ⇒ "+
				"    polynomial_value(«constants», «coeff»(j), θ) = "+
				"    «lift»(polynomial_value(«lineRing», «pLine», θ), j))",
			By(
				ring,
				constants,
				base,
				fractional_ideal.SubringModuleOn.Read(L).At(k, line),
				inv,
				coord,
				pe.ParameterCoefficientFamily.At(R, k, line, lift, T, a.TermAs[Fun[Fun[Nat, Nat], A]]("«pLine»"))))
		parts := a.Conjuncts(
			coeff,
			"the lift is a polynomial over the parameter polynomials",
			"evaluating its coefficients gives the polynomial lift")
		evals := a.Have(
			"the evaluated univariate polynomial represents the chart coordinate",
			Statement{
				Binders: "∀θ:(num → A).",
				Hypotheses: []string{
					"∀i:num. i ∈ T ⇒ θ(i) ∈ k",
				},
				Conclusion: "«univar»(θ) ∈ «polynomials».carrier ∧ " +
					"«eval»(«univar»(θ)) = «coord»(polynomial_value(«chart», Y, θ))",
			},
			Derive(func(b *Argument) {
				th := b.FixAs[Fun[Nat, A]]("θ")
				scalars := b.Assume()
				z := b.TermAs[A]("polynomial_value(«lineRing», «pLine», θ)")
				inputs := b.Have(
					"the parameters take their values in the polynomial line",
					"∀i:num. i ∈ T ⇒ θ(i) ∈ «lineRing».carrier",
					BySets(scalars, base))
				in := b.Have(
					"the value of the coordinate polynomial belongs to the line",
					"polynomial_value(«lineRing», «pLine», θ) ∈ «line»",
					By(
						baseRing,
						inputs,
						coord,
						pe.PolynomialValueIn.At(B, th, T, b.TermAs[Fun[Fun[Nat, Nat], A]]("«pLine»"))))
				matches := b.Have(
					"the coefficient values give the whole lifted univariate polynomial",
					"«univar»(θ) = «lift»(polynomial_value(«lineRing», «pLine», θ))",
					Funext(),
					b.ForEach(func(j *Expr[Nat]) Action { return By(scalars, parts[1].At(th, j)) }))
				b.Show(
					"evaluate the recovered polynomial in the chart",
					By(in, matches, inv, scalars, coord, ring_homomorphism.MapIn.At(B, P, lift, z)))
			}))
		a.Show(
			"use the lifted parameter coefficients for this basis coordinate",
			By(parts[0], evals))
	})})}

type chartParameterPolynomial = Fun[Fun[Nat, Nat], A]
type chartParameterVector = Fun[Nat, chartParameterPolynomial]

// ParametricChartIdealMembership — membership in an ideal of a chart finite
// free over k[t], with generators, target and modulus polynomial in
// parameters, is definable over the constants on the environments whose
// decoded parameters make the modulus nonzero and carry the chart into the
// ideal: the bounded system of coordinate rows (ChartIdealUniformMembership)
// compiles to one formula with one block of constants after the parameters
// (ParametricBoundedRows).
var ParametricChartIdealMembership = parametricChartIdealMembershipThm{family.Add(registry.ProofEntry{
	Name: "ParametricChartIdealMembership",
	Key:  "prop_3c5771a77f8d9894",
	Build: family.Theorem(
		Statement{
			Abbrev: Abbrev{
				{Name: "gens", Text: "λρ:(num → A). λg:B. polynomial_value(«chart», H(g), «decoded»(ρ))"},
				{Name: "test", Text: "λρ:(num → A). polynomial_value(«chart», Y, «decoded»(ρ))"},
				{Name: "modulus", Text: "λρ:(num → A). λj:num. polynomial_value(«constants», Q(j), «decoded»(ρ))"},
				{Name: "J", Text: "λρ:(num → A). ideal_span(«chart», image(«gens»(ρ), U))"},
				{Name: "validModulus", Text: "λρ:(num → A). " +
					"    «modulus»(ρ) ≠ «polynomials».zero ∧ " +
					"    (∀a:A. a ∈ S ⇒ L.mul(polynomial_eval(«modulus»(ρ), t), a) ∈ «J»(ρ))"},
				{Name: "coef", Text: "λe:A. λp:((num → num) → A). λj:num. λm:(num → num). " +
					"    «lift»(«coords»(p(m), e), j)"},
				{Name: "prodPoly", Text: "λi:prod(A, B). " +
					"    polynomial_algebra_mul(«chart», polynomial_algebra_const(«chart», fst(i)), H(snd(i)))"},
				{Name: "mat", Text: "λi:prod(A, B). λe:A. «coef»(e, «prodPoly»(i))"},
				{Name: "rhs", Text: "λe:A. «coef»(e, Y)"},
				{Name: "entries", Text: "λp:prod(prod(A, B), A). «mat»(fst(p), snd(p))"},
				{Name: "W", Text: "{Q} ∪ (image(«rhs», E) ∪ image(«entries», set_cross(set_cross(E, U), E)))"},
				{Name: "at", Text: "λρ:(num → A). λp:(num → (num → num) → A). λj:num. " +
					"    polynomial_value(«constants», p(j), «decoded»(ρ))"},
				{Name: "parametricPolynomials", Text: "polynomial_ring( " +
					"    polynomial_algebra_ring(«constants», «vars»))"},
				{Name: "all", Text: "λρ:(num → A). ∀i:num. ρ(i) ∈ k"},
				{Name: "match", Text: "λc:num. λb:num. λσ:(num → A). λρ:(num → A). ∀i:num. " +
					"    c ≤ i ∧ i < b ⇒ ρ(i) = σ(i)"},
				{Name: "row", Text: "λρ:(num → A). λu:(prod(A, B) → num → A). λe:A. λv:(num → A). " +
					"    «at»(ρ, «rhs»(e)) = " +
					"    «polynomials».add(module_sum(«polynomials».add, " +
					"            «polynomials».zero, " +
					"            set_cross(E, U), " +
					"            λg:prod(A, B). «polynomials».mul(u(g), «at»(ρ, «mat»(g, e)))), " +
					"        «polynomials».mul(«modulus»(ρ), v))"},
				{Name: "weights", Text: "λD:num. λu:(prod(A, B) → num → A). ∀g:prod(A, B). " +
					"    g ∈ set_cross(E, U) ⇒ «short»(D, u(g))"},
				{Name: "solves", Text: "λρ:(num → A). λD:num. ∃u:(prod(A, B) → num → A). ∃v:(A → num → A). " +
					"    «weights»(D, u) ∧ (∀e:A. e ∈ E ⇒ «short»(suc(D + D), v(e)) ∧ «row»(ρ, u, e, v(e)))"},
			}, Binders: "∀L:field_on(A). " +
				"∀k S E:set(A). " +
				"∀t:A. " +
				"∀U:set(B). " +
				"∀n x:num. " +
				"∀H:(B → (num → num) → A). " +
				"∀Y:((num → num) → A). " +
				"∀Q:(num → (num → num) → A).",
			Hypotheses: []string{
				"chart_over_line(L, k, t, S, E)",
				"finite(U)",
				"∀g:B. g ∈ U ⇒ H(g) ∈ polynomial_algebra(«chart», «vars»)",
				"Y ∈ polynomial_algebra(«chart», «vars»)",
				"Q ∈ «parametricPolynomials».carrier",
			},
			Conclusion: "ring_definable(restrict_field(L, k), " +
				"    x + n, " +
				"    «validModulus», " +
				"    λρ:(num → A). «test»(ρ) ∈ «J»(ρ))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, S, E *Expr[Set[A]],
			t *Expr[A],
			U *Expr[Set[B]],
			n, x *Expr[Nat],
			H *Expr[Fun[B, chartParameterPolynomial]],
			Y *Expr[chartParameterPolynomial],
			Q *Expr[chartParameterVector],
			isChart, uFinite, hPoly, yPoly, qPoly Fact,
		) {
			a.Do(Unfold(rfc.RingDefinableDef))
			c := a.FixAs[Nat]("c")
			blockAfter := a.Assume()
			// Evaluation and products in the chart parameter algebra, read at a
			// tuple of constants.
			R := a.TermAs[mr.RingOps[A]]("field_ring(L)")
			chart := a.TermAs[mr.RingOps[A]]("«chart»")
			vars := a.TermAs[Set[Nat]]("«vars»")
			chartData := a.Simplified(GroupPremises(isChart, ChartOverItsLine.Read(L).At(k, S, E, t)))
			constIn := a.Have(
				"constants from the chart are chart parameter polynomials",
				"∀z:A. z ∈ S ⇒ polynomial_algebra_const(«chart», z) ∈ polynomial_algebra(«chart», «vars»)",
				a.ForEach(func(z *Expr[A]) Action {
					return By(chartData, pa.PolynomialAlgebraConstIn.At(chart, vars, z))
				}))
			projected := a.Have(
				"each column index gives a basis vector and a generator index",
				"∀g:prod(A, B). g ∈ set_cross(E, U) ⇒ fst(g) ∈ E ∧ snd(g) ∈ U",
				a.ForEach(
					func(g *Expr[Prod[A, B]]) Action { return By(set_product.InCrossProjections.At(E, U, g)) }))
			products := a.Have(
				"products of basis constants and generators are chart parameter polynomials",
				"∀g:prod(A, B). g ∈ set_cross(E, U) ⇒ «prodPoly»(g) ∈ polynomial_algebra(«chart», «vars»)",
				Derive(func(b *Argument) {
					g := b.FixAs[Prod[A, B]]("g")
					in := b.Assume()
					z := b.TermAs[A]("fst(g)")
					i := b.TermAs[B]("snd(g)")
					both := b.Have(
						"the constant and the indicated generator are parameter polynomials",
						"polynomial_algebra_const(«chart», fst(g)) ∈ polynomial_algebra(«chart», «vars») ∧ "+
							"H(snd(g)) ∈ polynomial_algebra(«chart», «vars»)",
						BySets(in, projected.At(g), chartData, constIn.At(z), hPoly.At(i)))
					b.Show(
						"multiply the parameter polynomials",
						By(
							chartData,
							both,
							pa.PolynomialAlgebraMulIn.At(
								chart,
								vars,
								b.TermAs[chartParameterPolynomial]("polynomial_algebra_const(«chart», fst(g))"),
								b.TermAs[chartParameterPolynomial]("H(snd(g))"))))
				}))
			values := a.Have(
				"chart parameter polynomials specialize to chart elements",
				Statement{
					Binders: "∀θ:(num → A). ∀p:((num → num) → A).",
					Hypotheses: []string{
						"∀i:num. i ∈ «vars» ⇒ θ(i) ∈ k",
						"p ∈ polynomial_algebra(«chart», «vars»)",
					},
					Conclusion: "polynomial_value(«chart», p, θ) ∈ S",
				},
				Derive(func(b *Argument) {
					th := b.FixAs[Fun[Nat, A]]("θ")
					p := b.FixAs[chartParameterPolynomial]("p")
					given := b.Assume()
					inside := b.Have(
						"the scalar parameters lie in the chart carrier",
						"∀i:num. i ∈ «vars» ⇒ θ(i) ∈ «chart».carrier",
						BySets(given, chartData))
					b.Show(
						"evaluation is carrier-valued",
						By(given, chartData, inside, pe.PolynomialValueIn.At(chart, th, vars, p)))
				}))
			productValues := a.Have(
				"each product polynomial specializes to the corresponding ideal column",
				Statement{
					Binders: "∀g:prod(A, B). ∀θ:(num → A).",
					Hypotheses: []string{
						"g ∈ set_cross(E, U)",
						"∀i:num. i ∈ «vars» ⇒ θ(i) ∈ k",
					},
					Conclusion: "polynomial_value(«chart», «prodPoly»(g), θ) = " +
						"L.mul(fst(g), polynomial_value(«chart», H(snd(g)), θ))",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[Prod[A, B]]("g")
					th := b.FixAs[Fun[Nat, A]]("θ")
					given := b.Assume()
					z := b.TermAs[A]("fst(g)")
					i := b.TermAs[B]("snd(g)")
					constPoly := b.TermAs[chartParameterPolynomial]("polynomial_algebra_const(«chart», fst(g))")
					p := b.TermAs[chartParameterPolynomial]("H(snd(g))")
					active := b.Have(
						"the selected scalar and generator are active",
						"fst(g) ∈ «chart».carrier ∧ snd(g) ∈ U",
						BySets(given, projected.At(g), chartData))
					theta := b.Have(
						"the parameters take values in the chart",
						"∀i:num. i ∈ «vars» ⇒ θ(i) ∈ «chart».carrier",
						BySets(given, chartData))
					constant := b.Have(
						"evaluating the constant gives the basis vector",
						"polynomial_value(«chart», polynomial_algebra_const(«chart», fst(g)), θ) = fst(g)",
						By(chartData, active, pe.PolynomialValueConst.At(chart, th, z)))
					product := b.Have(
						"evaluation of the product is the product of its evaluations",
						"polynomial_value(«chart», «prodPoly»(g), θ) = "+
							"«chart».mul(polynomial_value(«chart», polynomial_algebra_const(«chart», fst(g)), θ), "+
							"    polynomial_value(«chart», H(snd(g)), θ))",
						By(
							active,
							theta,
							hPoly.At(i),
							constIn.At(z),
							chartData,
							pe.PolynomialValueMul.At(chart, th, vars, constPoly, p)))
					b.Show(
						"use the chart multiplication inherited from L",
						By(product, constant, mr.RestrictRingDef.At(R, S), field.FieldRingDef))
				}))
			// The coordinate polynomials of every product column and of the target.
			LL := a.TermAs[field.FieldOps[A]]("L")
			general := a.Have(
				"each chart polynomial and basis vector give a bounded parameter vector for its coordinate",
				Statement{
					Binders: "∀p:((num → num) → A). ∀e:A.",
					Hypotheses: []string{
						"p ∈ polynomial_algebra(«chart», «vars»)",
						"e ∈ E",
					},
					Conclusion: "«coef»(e, p) ∈ «parametricPolynomials».carrier ∧ " +
						"(∀θ:(num → A). " +
						"    (∀i:num. i ∈ «vars» ⇒ θ(i) ∈ k) ⇒ " +
						"    (λj:num. polynomial_value(«constants», «coef»(e, p, j), θ)) ∈ «polynomials».carrier ∧ " +
						"    «eval»(λj:num. polynomial_value(«constants», «coef»(e, p, j), θ)) = " +
						"    «coords»(polynomial_value(«chart», p, θ), e))",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[chartParameterPolynomial]("p")
					e := b.FixAs[A]("e")
					input := b.Assume()
					b.Show(
						"lift this coordinate through the polynomial line",
						By(L, input, isChart, ChartParameterCoordinate.At(LL, k, S, E, t, e, vars, p)))
				}))
			rhsPolys := a.Have(
				"the target coordinates are polynomials over the parameter polynomials",
				"∀e:A. e ∈ E ⇒ «rhs»(e) ∈ «parametricPolynomials».carrier",
				a.ForEach(func(e *Expr[A]) Action { return By(yPoly, general.At(Y, e)) }))
			matPolys := a.Have(
				"so is every matrix entry",
				"∀g:prod(A, B). ∀e:A. g ∈ set_cross(E, U) ∧ e ∈ E ⇒ «mat»(g, e) ∈ «parametricPolynomials».carrier",
				Derive(func(b *Argument) {
					g := b.FixAs[Prod[A, B]]("g")
					e := b.FixAs[A]("e")
					in := b.Assume()
					b.Show(
						"use this basis coordinate of the generator product",
						By(in, products.At(g), general.At(b.TermAs[chartParameterPolynomial]("«prodPoly»(g)"), e)))
				}))
			G := a.TermAs[Set[Prod[A, B]]]("set_cross(E, U)")
			cross := a.TermAs[Set[Prod[Prod[A, B], A]]]("set_cross(set_cross(E, U), E)")
			entries := a.TermAs[Fun[Prod[Prod[A, B], A], chartParameterVector]]("«entries»")
			rhs := a.TermAs[Fun[A, chartParameterVector]]("«rhs»")
			cproj := a.Have(
				"matrix index projections are an active column and basis vector",
				"∀p:prod(prod(A, B), A). p ∈ set_cross(set_cross(E, U), E) ⇒ fst(p) ∈ set_cross(E, U) ∧ snd(p) ∈ E",
				a.ForEach(func(p *Expr[Prod[Prod[A, B], A]]) Action {
					return By(set_product.InCrossProjections.At(G, E, p))
				}))
			carrier := a.TermAs[Set[chartParameterVector]]("«parametricPolynomials».carrier")
			entriesPolys := a.Have(
				"so is the entry at every active position",
				Statement{
					Binders: "∀p:prod(prod(A, B), A).",
					Hypotheses: []string{
						"p ∈ set_cross(set_cross(E, U), E)",
					},
					Conclusion: "«entries»(p) ∈ «parametricPolynomials».carrier",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[Prod[Prod[A, B], A]]("p")
					input := b.Assume()
					b.Show(
						"take the indexed matrix coordinate",
						By(input, cproj.At(p), matPolys.At(b.TermAs[Prod[A, B]]("fst(p)"), b.TermAs[A]("snd(p)"))))
				}))
			W := a.TermAs[Set[chartParameterVector]]("«W»")
			images := a.TermAs[Set[chartParameterVector]](
				"image(«rhs», E) ∪ image(«entries», set_cross(set_cross(E, U), E))")
			rhsImage := a.Have(
				"the target coordinates form a set of them",
				"image(«rhs», E) ⊆ «parametricPolynomials».carrier",
				BySets(rhsPolys, set_image.ImageSubsetIff.At(rhs, E, carrier)))
			matImage := a.Have(
				"and so do the matrix entries",
				"image(«entries», set_cross(set_cross(E, U), E)) ⊆ «parametricPolynomials».carrier",
				BySets(entriesPolys, set_image.ImageSubsetIff.At(entries, cross, carrier)))
			each := a.Have(
				"so the modulus, the targets and the matrix entries are polynomials over the parameter polynomials",
				"∀p:(num → (num → num) → A). p ∈ «W» ⇒ p ∈ «parametricPolynomials».carrier",
				By(
					qPoly,
					rhsImage,
					matImage,
					set_order.SingSubset.At(carrier, Q),
					set_order.UnionSubset.At(a.TermAs[Set[chartParameterVector]]("image(«rhs», E)"),
						a.TermAs[Set[chartParameterVector]]("image(«entries», set_cross(set_cross(E, U), E))"), carrier),
					set_order.UnionSubset.At(a.TermAs[Set[chartParameterVector]]("{Q}"), images, carrier),
					set_basic.SubsetDef.At(W, carrier)))
			coefficientRing := a.TermAs[mr.RingOps[chartParameterPolynomial]](
				"polynomial_algebra_ring(«constants», «vars»)")
			F := a.TermAs[field.FieldOps[A]]("restrict_field(L, k)")
			K := a.TermAs[mr.RingOps[A]]("«constants»")
			modulusCoefficients := a.Have(
				"the coefficients of the modulus are scalar parameter polynomials",
				"∀j:num. Q(j) ∈ polynomial_algebra(«constants», «vars»)",
				By(
					qPoly,
					polynomial.PolynomialRingCarrier.At(coefficientRing, Q),
					pa.PolynomialAlgebraRingDef.At(K, vars)))
			mat := a.TermAs[Fun[Prod[A, B], Fun[A, chartParameterVector]]]("«mat»")
			intrinsic := a.Have(
				"the constants carry their induced field structure",
				"field_on(restrict_field(L, k)) ∧ "+
					"field_ring(restrict_field(L, k)) = «constants» ∧ "+
					"restrict_field(L, k).carrier = k ∧ "+
					"restrict_field(L, k).zero = L.zero",
				By(chartData, field.RestrictFieldRing.At(LL, k), field.RestrictFieldDef))
			finiteG := a.Have(
				"the product columns have a finite index set",
				"finite(set_cross(E, U))",
				By(chartData, uFinite, finite_set.FiniteProduct.At(E, U)))
			finiteCross := a.Have(
				"the matrix coordinate indices are finite",
				"finite(set_cross(set_cross(E, U), E))",
				By(finiteG, chartData, finite_set.FiniteProduct.At(G, E)))
			finite := a.Have(
				"there are finitely many distinct input polynomial vectors",
				"finite(«W»)",
				BySets(
					chartData,
					finiteCross,
					finite_set.FiniteImage.At(rhs, E),
					finite_set.FiniteImage.At(entries, cross),
					finite_set.FiniteUnion,
					finite_set.FiniteSing))
			qInFamily := a.Have(
				"the family contains the modulus",
				"Q ∈ «W»",
				BySets())
			rhsInFamily := a.Have(
				"the family contains each target coordinate",
				"∀e:A. e ∈ E ⇒ «rhs»(e) ∈ «W»",
				a.ForEach(func(e *Expr[A]) Action { return BySets(set_image.FunInImage.At(rhs, E, e)) }))
			matInFamily := a.Have(
				"the family contains every matrix entry",
				"∀g:prod(A, B). ∀e:A. g ∈ set_cross(E, U) ∧ e ∈ E ⇒ «mat»(g, e) ∈ «W»",
				Derive(func(b *Argument) {
					g := b.FixAs[Prod[A, B]]("g")
					e := b.FixAs[A]("e")
					in := b.Assume()
					pair := b.TermAs[Prod[Prod[A, B], A]]("(g, e)")
					member := b.Have(
						"the column and row form an active matrix position",
						"(g, e) ∈ set_cross(set_cross(E, U), E)",
						By(in, set_product.InCross.At(G, E, g, e)))
					eq := b.Have(
						"the entry at this position is the given matrix coefficient",
						"«entries»((g, e)) = «mat»(g, e)",
						By(pairs.Fst.At(g, e), pairs.Snd.At(g, e)))
					b.Show(
						"include its indexed value in the matrix family",
						BySets(member, eq, set_image.FunInImage.At(entries, cross, pair)))
				}))
			fieldData := a.Conjuncts(
				intrinsic,
				"the constants form a field",
				"its underlying ring is the chosen scalar ring",
				"its carrier is the constant subfield",
				"its zero is the ambient zero")
			systemLaw := a.Simplified(
				GroupPremises(fieldData[0], At(rfc.ParametricBoundedRows, F, n, x, c, W, E, G, mat, rhs, Q)),
				Fwd(fieldData[1]),
				Fwd(fieldData[2]),
				Fwd(fieldData[3]),
				Fwd(fo.EnvOKUniverse))
			end, D, sigma, phi, compiled := a.Obtain4As[Nat, Nat, Fun[Nat, A], fo.Formula[IntegerPolynomial]](
				"compile the finite polynomial row system with a shared fixed coefficient block",
				"∃b D:num. ∃σ:(num → A). ∃φ:fo_formula((num → num) → int). "+
					"    c ≤ b ∧ "+
					"    «all»(σ) ∧ "+
					"    polynomial_formula_wf(φ) ∧ "+
					"    (∀ρ:(num → A). "+
					"        «all»(ρ) ∧ «match»(c, b, σ, ρ) ⇒ "+
					"        (∀p:(num → (num → num) → A). p ∈ «W» ⇒ vec⟨D⟩(L.zero, «at»(ρ, p))) ∧ "+
					"        (ring_formula_eval(restrict_field(L, k), ρ, φ) ⇔ «solves»(ρ, D)))",
				By(blockAfter, finite, chartData, finiteG, each, qInFamily, rhsInFamily, matInFamily, systemLaw))
			compiledAt := a.Conjuncts(
				compiled,
				"the fixed block ends after its origin",
				"the fixed assignment lies in the constants",
				"the compiled formula is well formed",
				"the formula tests bounded polynomial solvability")
			paramValues := a.Have(
				"the decoded free parameters belong to the constants",
				"∀ρ:(num → A). «all»(ρ) ⇒ ∀i:num. i ∈ «vars» ⇒ «decoded»(ρ, i) ∈ k",
				Derive(func(z *Argument) {
					rho := z.FixAs[Fun[Nat, A]]("ρ")
					legal := z.Assume()
					z.Show(
						"each active coordinate is read from the field assignment",
						z.ForEach(func(i *Expr[Nat]) Action {
							return BySets(legal, pe.DecodeTupleDef.At(K, n, x, rho, i))
						}))
				}))
			result := a.Have(
				"on the domain of the modulus the compiled formula is chart ideal membership",
				Statement{
					Binders: "∀ρ:(num → A).",
					Hypotheses: []string{
						"«all»(ρ)",
						"«match»(c, b, σ, ρ)",
						"«validModulus»(ρ)",
					},
					Conclusion: "ring_formula_eval(restrict_field(L, k), ρ, φ) ⇔ «test»(ρ) ∈ «J»(ρ)",
				},
				Derive(func(z *Argument) {
					rho := z.FixAs[Fun[Nat, A]]("ρ")
					given := z.Assume()
					th := z.TermAs[Fun[Nat, A]]("«decoded»(ρ)")
					qq := z.TermAs[Fun[Nat, A]]("«modulus»(ρ)")
					test := z.TermAs[A]("«test»(ρ)")
					domain := z.Conjuncts(
						given,
						"the free assignment is field-valued",
						"the fixed slots have their prescribed values",
						"the evaluated modulus is nonzero",
						"its chart multiples lie in the ideal")
					decodedIn := z.Have(
						"the decoded free parameters are legal",
						"∀i:num. i ∈ «vars» ⇒ «decoded»(ρ, i) ∈ k",
						By(domain[0], paramValues.At(rho)))
					sys := GroupPremises(domain[0], domain[1], compiledAt[3].At(rho))
					sysParts := z.Conjuncts(
						sys,
						"the actual input polynomials share the cutoff",
						"the formula is equivalent to their bounded system")
					zero, next := z.TermAs[A]("L.zero"), z.TermAs[Nat]("suc(D)")
					wider := z.Have(
						"the input vectors vanish from suc(D) on as well",
						"∀p:(num → (num → num) → A). p ∈ «W» ⇒ vec⟨suc(D)⟩(L.zero, «at»(ρ, p))",
						Derive(func(v *Argument) {
							p := v.FixAs[chartParameterVector]("p")
							inside := v.Assume()
							v.Show(
								"enlarge the common cutoff by one",
								ByArith(
									inside,
									sysParts[0].At(p),
									vec_space.VecMono.At(zero, D, next, v.TermAs[Fun[Nat, A]]("«at»(ρ, p)"))))
						}))
					deg := z.Have(
						"the modulus degree is at most the uniform polynomial cutoff",
						"polynomial_degree(L.zero, «modulus»(ρ)) ≤ D",
						By(qInFamily, wider.At(Q), polynomial.DegreeLeast.At(zero, qq, D)))
					qOver := z.Have(
						"the evaluated modulus belongs to the univariate polynomial ring",
						"«modulus»(ρ) ∈ «polynomials».carrier",
						Derive(func(v *Argument) {
							scalar := v.Have(
								"the constants form a commutative ring",
								"comm_ring_on(«constants»)",
								By(Normalized, intrinsic, field.RingOn.At(F)))
							inputs := v.Have(
								"the decoded parameters lie in the scalar ring carrier",
								"∀i:num. i ∈ «vars» ⇒ «decoded»(ρ, i) ∈ «constants».carrier",
								By(decodedIn, mr.RestrictRingDef.At(R, k)))
							all := v.Have(
								"each coefficient value of the modulus belongs to the constants",
								"∀j:num. «modulus»(ρ, j) ∈ k",
								Derive(func(l *Argument) {
									j := l.FixAs[Nat]("j")
									l.Show(
										"evaluate the parameter polynomial for this coefficient",
										By(
											scalar,
											inputs,
											modulusCoefficients.At(j),
											pe.PolynomialValueIn.At(K, th, vars, l.TermAs[chartParameterPolynomial]("Q(j)"))))
								}))
							v.Show(
								"combine the scalar values and common cutoff",
								BySets(
									all,
									qInFamily,
									sysParts[0].At(Q),
									polynomial.PolynomialOverDef.At(v.TermAs[A]("L.zero"), k, qq)))
						}))
					generators := z.Have(
						"every specialized generator is a chart element",
						"∀i:B. i ∈ U ⇒ «gens»(ρ, i) ∈ S",
						Derive(func(v *Argument) {
							i := v.FixAs[B]("i")
							inside := v.Assume()
							v.Show(
								"evaluate this chart parameter polynomial",
								By(inside, decodedIn, hPoly.At(i), values.At(th, v.TermAs[chartParameterPolynomial]("H(i)"))))
						}))
					yIn := z.Have(
						"the specialized target belongs to the chart",
						"«test»(ρ) ∈ S",
						By(decodedIn, yPoly, values.At(th, Y)))
					targets := z.Have(
						"the actual target polynomials represent the chart coordinates",
						Statement{
							Binders: "∀e:A.",
							Hypotheses: []string{
								"e ∈ E",
							},
							Conclusion: "«at»(ρ, «rhs»(e)) ∈ «polynomials».carrier ∧ " +
								"«eval»(«at»(ρ, «rhs»(e))) = «coords»(«test»(ρ), e)",
						},
						z.ForEach(func(e *Expr[A]) Action { return By(decodedIn, yPoly, general.At(Y, e)) }))
					columns := z.Have(
						"the actual column polynomials represent the generator product coordinates",
						Statement{
							Binders: "∀g:prod(A, B). ∀e:A.",
							Hypotheses: []string{
								"g ∈ set_cross(E, U)",
								"e ∈ E",
							},
							Conclusion: "«at»(ρ, «mat»(g, e)) ∈ «polynomials».carrier ∧ " +
								"«eval»(«at»(ρ, «mat»(g, e))) = «coords»(L.mul(fst(g), «gens»(ρ, snd(g))), e)",
						},
						Derive(func(v *Argument) {
							g := v.FixAs[Prod[A, B]]("g")
							e := v.FixAs[A]("e")
							active := v.Assume()
							v.Show(
								"evaluate the coordinate of the product polynomial",
								By(
									decodedIn,
									active,
									products.At(g),
									general.At(v.TermAs[chartParameterPolynomial]("«prodPoly»(g)"), e),
									productValues.At(g, th)))
						}))
					matrix := z.TermAs[Fun[Prod[A, B], Fun[A, Fun[Nat, A]]]](
						"λg:prod(A, B). λe:A. «at»(ρ, «mat»(g, e))")
					target := z.TermAs[Fun[A, Fun[Nat, A]]]("λe:A. «at»(ρ, «rhs»(e))")
					gens := z.TermAs[Fun[B, A]]("«gens»(ρ)")
					matWidth := z.Have(
						"every specialized matrix entry vanishes from suc(D) on",
						"∀g:prod(A, B). ∀e:A. g ∈ set_cross(E, U) ∧ e ∈ E ⇒ vec⟨suc(D)⟩(L.zero, «at»(ρ, «mat»(g, e)))",
						By(matInFamily, wider))
					rhsWidth := z.Have(
						"and so does every specialized target coordinate",
						"∀e:A. e ∈ E ⇒ vec⟨suc(D)⟩(L.zero, «at»(ρ, «rhs»(e)))",
						By(rhsInFamily, wider))
					criterion := z.Have(
						"the chart membership criterion gives the bounded coordinate rows",
						"«test»(ρ) ∈ «J»(ρ) ⇔ «solves»(ρ, D)",
						By(
							L,
							isChart,
							uFinite,
							generators,
							yIn,
							columns,
							targets,
							qOver,
							domain[2],
							domain[3],
							matWidth,
							rhsWidth,
							deg,
							At(ChartIdealUniformMembership, LL, k, S, E, t, U, gens, test, matrix, target, qq, D, D)))
					z.Show(
						"identify chart membership with truth of the compiled formula",
						By(criterion, sysParts[1]))
				}))
			a.Show(
				"choose the constant block and the compiled chart membership formula",
				Simp(Fwd(fieldData[2]), Fwd(fo.EnvOKUniverse)),
				Witness(end),
				Witness(sigma),
				Witness(phi),
				By(compiledAt[0], compiledAt[1], compiledAt[2], result))
		})})}

// ParametricChartIdealInclusion — the inclusion of two scaled chart ideals
// whose generators and scalars are chart polynomials in parameters, read
// at the tuple an environment decodes to, is definable over the constants
// on the environments whose decoded tuple satisfies W, when W makes a
// modulus with polynomial coefficients admissible for the scaled target.
// There the inclusion is the finite conjunction of the membership tests of
// the scaled source generators (ParametricChartIdealMembership).
var ParametricChartIdealInclusion = parametricChartIdealInclusionThm{family.Add(registry.ProofEntry{
	Name: "ParametricChartIdealInclusion",
	Key:  "prop_c5774975da15c07d",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). " +
			"∀k S E:set(A). " +
			"∀t:A. " +
			"∀U:set(B). " +
			"∀V:set(C). " +
			"∀n x:num. " +
			"∀G:(B → (num → num) → A). " +
			"∀H:(C → (num → num) → A). " +
			"∀α β:((num → num) → A). " +
			"∀Q:(num → (num → num) → A). " +
			"∀W:((num → A) → bool).",
		Hypotheses: []string{
			"chart_over_line(L, k, t, S, E)",
			"finite(U)",
			"finite(V)",
			"∀i:B. i ∈ U ⇒ G(i) ∈ polynomial_algebra(«chart», «vars»)",
			"∀j:C. j ∈ V ⇒ H(j) ∈ polynomial_algebra(«chart», «vars»)",
			"α ∈ polynomial_algebra(«chart», «vars»)",
			"β ∈ polynomial_algebra(«chart», «vars»)",
			"Q ∈ polynomial_ring(polynomial_algebra_ring(«constants», «vars»)).carrier",
			"∀θ:(num → A). " +
				"    (∀j:num. θ(j) ∈ k) ∧ W(θ) ⇒ " +
				"    «q»(θ) ≠ «polynomials».zero ∧ (∀z:A. z ∈ S ⇒ L.mul(polynomial_eval(«q»(θ), t), z) ∈ «J»(θ))",
		},
		Conclusion: "ring_definable(restrict_field(L, k), " +
			"    x + n, " +
			"    λρ:(num → A). W(«decoded»(ρ)), " +
			"    λρ:(num → A). «I»(«decoded»(ρ)) ⊆ «J»(«decoded»(ρ)))",
		Abbrev: Abbrev{
			// At a tuple θ: the two scaled ideals, and the coefficients of the modulus.
			{Name: "val", Text: "λθ:(num → A). λp:((num → num) → A). polynomial_value(«chart», p, θ)"},
			{Name: "I", Text: "λθ:(num → A). " +
				"    image(L.mul(«val»(θ, α)), ideal_span(«chart», image(λi:B. «val»(θ, G(i)), U)))"},
			{Name: "J", Text: "λθ:(num → A). " +
				"    image(L.mul(«val»(θ, β)), ideal_span(«chart», image(λj:C. «val»(θ, H(j)), V)))"},
			{Name: "q", Text: "λθ:(num → A). λj:num. polynomial_value(«constants», Q(j), θ)"},
			// At the tuple an environment ρ decodes to: the generators, the
			// ideal of the scaled target generators, and the membership of one
			// scaled source generator in it.
			{Name: "left", Text: "λρ:(num → A). λi:B. «val»(«decoded»(ρ), G(i))"},
			{Name: "right", Text: "λρ:(num → A). λj:C. «val»(«decoded»(ρ), H(j))"},
			{Name: "X", Text: "λρ:(num → A). image(«left»(ρ), U)"},
			{Name: "Z", Text: "λρ:(num → A). image(«right»(ρ), V)"},
			{Name: "mulP", Text: "polynomial_algebra_mul(«chart»)"},
			{Name: "targetProduct", Text: "λj:C. «mulP»(β, H(j))"},
			{Name: "scaled", Text: "λρ:(num → A). λj:C. «val»(«decoded»(ρ), «targetProduct»(j))"},
			{Name: "ideal", Text: "λρ:(num → A). ideal_span(«chart», image(«scaled»(ρ), V))"},
			{Name: "single", Text: "λi:B. λρ:(num → A). «val»(«decoded»(ρ), «mulP»(α, G(i))) ∈ «ideal»(ρ)"},
			// A modulus admissible for an ideal M at ρ; an environment of
			// constants; one carrying σ on the block from c to d.
			{Name: "admissible", Text: "λρ:(num → A). λM:set(A). " +
				"    «q»(«decoded»(ρ)) ≠ «polynomials».zero ∧ " +
				"    (∀z:A. z ∈ S ⇒ L.mul(polynomial_eval(«q»(«decoded»(ρ)), t), z) ∈ M)"},
			{Name: "legal", Text: "λρ:(num → A). ∀j:num. ρ(j) ∈ k"},
			{Name: "fixed", Text: "λc:num. λd:num. λσ:(num → A). λρ:(num → A). ∀j:num. " +
				"    c ≤ j ∧ j < d ⇒ ρ(j) = σ(j)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, S, E *Expr[Set[A]],
		t *Expr[A],
		U *Expr[Set[B]],
		V *Expr[Set[C]],
		n, x *Expr[Nat],
		G *Expr[Fun[B, chartParameterPolynomial]],
		H *Expr[Fun[C, chartParameterPolynomial]],
		α, β *Expr[chartParameterPolynomial],
		Q *Expr[chartParameterVector],
		W *Arrow[Fun[Nat, A], Bool],
		isChart, uFinite, vFinite, gPoly, hPoly, αPoly, βPoly, qPoly, wAdmissible Fact,
	) {
		type env = Fun[Nat, A]
		LL := a.TermAs[field.FieldOps[A]]("L")
		F := a.TermAs[field.FieldOps[A]]("restrict_field(L, k)")
		K := a.TermAs[mr.RingOps[A]]("«constants»")
		chart := a.TermAs[mr.RingOps[A]]("«chart»")
		vars := a.TermAs[Set[Nat]]("«vars»")
		targetProducts := a.TermAs[Fun[C, chartParameterPolynomial]]("«targetProduct»")
		chartData := a.Simplified(GroupPremises(isChart, ChartOverItsLine.Read(L).At(k, S, E, t)))
		sourceProductPolys := a.Have(
			"the scaled source generators are chart parameter polynomials",
			"∀i:B. i ∈ U ⇒ «mulP»(α, G(i)) ∈ polynomial_algebra(«chart», «vars»)",
			Derive(func(b *Argument) {
				i := b.FixAs[B]("i")
				in := b.Assume()
				b.Show(
					"multiply the two chart parameter polynomials",
					By(
						chartData,
						αPoly,
						in,
						gPoly.At(i),
						pa.PolynomialAlgebraMulIn.At(chart, vars, α, b.TermAs[chartParameterPolynomial]("G(i)"))))
			}))
		targetProductPolys := a.Have(
			"the scaled target generators are chart parameter polynomials",
			"∀j:C. j ∈ V ⇒ «targetProduct»(j) ∈ polynomial_algebra(«chart», «vars»)",
			Derive(func(b *Argument) {
				j := b.FixAs[C]("j")
				in := b.Assume()
				b.Show(
					"multiply the two chart parameter polynomials",
					By(
						chartData,
						βPoly,
						in,
						hPoly.At(j),
						pa.PolynomialAlgebraMulIn.At(chart, vars, β, b.TermAs[chartParameterPolynomial]("H(j)"))))
			}))
		inDomain := a.TermAs[Fun[env, Bool]]("λρ:(num → A). «admissible»(ρ, «ideal»(ρ))")
		singles := a.TermAs[Fun[B, Fun[env, Bool]]]("«single»")
		last := a.TermAs[Nat]("x + n")
		members := a.Have(
			"each scaled source generator is definable on the admissible environments",
			Statement{
				Binders: "∀i:B.",
				Hypotheses: []string{
					"i ∈ U",
				},
				Conclusion: "ring_definable(restrict_field(L, k), " +
					"    x + n, " +
					"    λρ:(num → A). «admissible»(ρ, «ideal»(ρ)), " +
					"    «single»(i))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[B]("i")
				in := b.Assume()
				b.Show(
					"it is membership in the ideal of the scaled target generators",
					By(
						L,
						isChart,
						vFinite,
						targetProductPolys,
						in,
						sourceProductPolys.At(i),
						qPoly,
						ParametricChartIdealMembership.At(
							LL,
							k,
							S,
							E,
							t,
							V,
							n,
							x,
							targetProducts,
							b.TermAs[chartParameterPolynomial]("«mulP»(α, G(i))"),
							Q)))
			}))
		all := a.Have(
			"so is the conjunction over the source generators",
			"ring_definable(restrict_field(L, k), "+
				"    x + n, "+
				"    λρ:(num → A). «admissible»(ρ, «ideal»(ρ)), "+
				"    λρ:(num → A). ∀i:B. i ∈ U ⇒ «single»(i, ρ))",
			By(chartData, uFinite, members, At(rfc.DefinableFiniteConjunction, F, last, inDomain, U, singles)))
		opened := a.Unfolded(all, rfc.RingDefinableDef)
		evaluation := a.Have(
			"legal parameter values belong to the chart",
			"∀ρ:(num → A). «legal»(ρ) ⇒ ∀i:num. i ∈ «vars» ⇒ «decoded»(ρ, i) ∈ «chart».carrier",
			Derive(func(b *Argument) {
				rho := b.FixAs[env]("ρ")
				legal := b.Assume()
				b.Show(
					"read the free parameters from the field assignment",
					b.ForEach(func(i *Expr[Nat]) Action {
						return BySets(legal, chartData, pe.DecodeTupleDef.At(K, n, x, rho, i))
					}))
			}))
		a.Do(Simp(Fwd(rfc.RingDefinableDef)))
		constants := a.Have(
			"the constants as a field have carrier k, as a ring L's zero, which lies in k",
			"restrict_field(L, k).carrier = k ∧ «constants».zero = L.zero ∧ L.zero ∈ k",
			By(
				chartData,
				field.RestrictFieldDef,
				field.FieldCarrierDef,
				mr.RestrictRingDef,
				field.FieldRingDef,
				mr.RingZeroDef,
				field.SubfieldZero.At(LL, k)))
		c := a.FixAs[Nat]("c")
		above := a.Assume()
		d, sigma, phi, compiled := a.Unpack3As[Nat, env, fo.Formula[IntegerPolynomial]](
			GroupPremises(above, opened.At(c)), "d", "σ", "φ")
		cs := a.Conjuncts(
			compiled,
			"the block starts at c",
			"its parameters are constants",
			"φ is well formed",
			"φ tests all the scaled source generators where the modulus is admissible for their ideal")
		tests := a.Have(
			"on environments of constants carrying σ whose decoded tuple satisfies W, φ tests the inclusion",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"fo_env_ok(restrict_field(L, k).carrier, 𝕌, ρ)",
					"«fixed»(c, d, σ, ρ)",
					"W(«decoded»(ρ))",
				},
				Conclusion: "ring_formula_eval(restrict_field(L, k), ρ, φ) ⇔ «I»(«decoded»(ρ)) ⊆ «J»(«decoded»(ρ))",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[env]("ρ")
				domain := b.Conjuncts(
					b.Assume(),
					"ρ takes values in the constants",
					"it carries σ",
					"W holds at its decoded tuple")
				legal := b.Have(
					"ρ takes values in k",
					"«legal»(ρ)",
					BySets(
						domain[0],
						fo.EnvOKDef.At(b.TermAs[Set[A]]("restrict_field(L, k).carrier"), b.TermAs[Set[Nat]]("𝕌"), rho)))
				decoded := b.Have(
					"so does the decoded tuple, its entries those of ρ or zero",
					"∀j:num. «decoded»(ρ, j) ∈ k",
					Derive(func(z *Argument) {
						j := z.FixAs[Nat]("j")
						z.Cases(z.TermAs[Bool]("j < n"))
						z.When(
							"inside the block the entry is one of ρ",
							func(y *Argument, inside Fact) {
								y.Show(
									"ρ takes values in k",
									By(inside, legal, pe.DecodeTupleDef.At(K, n, x, rho, j)))
							})
						z.Otherwise(
							"past it the entry is zero",
							func(y *Argument, outside Fact) {
								y.Show(
									"zero lies in k",
									By(outside, constants, pe.DecodeTupleDef.At(K, n, x, rho, j)))
							})
					}))
				admissible := b.Have(
					"so W makes the modulus admissible for the scaled target ideal there",
					"«admissible»(ρ, «J»(«decoded»(ρ)))",
					By(decoded, domain[2], wAdmissible.At(b.TermAs[env]("«decoded»(ρ)"))))
				theta := b.TermAs[env]("«decoded»(ρ)")
				u := b.TermAs[A]("«val»(«decoded»(ρ), α)")
				v := b.TermAs[A]("«val»(«decoded»(ρ), β)")
				lf := b.TermAs[Fun[B, A]]("«left»(ρ)")
				rt := b.TermAs[Fun[C, A]]("«right»(ρ)")
				X := b.TermAs[Set[A]]("«X»(ρ)")
				Z := b.TermAs[Set[A]]("«Z»(ρ)")
				inChart := b.Simplified(GroupPremises(legal, evaluation.At(rho)))
				carrier := b.Have(
					"chart parameter polynomial values belong to the chart",
					"∀p:((num → num) → A). p ∈ polynomial_algebra(«chart», «vars») ⇒ «val»(«decoded»(ρ), p) ∈ S",
					Derive(func(z *Argument) {
						p := z.FixAs[chartParameterPolynomial]("p")
						inside := z.Assume()
						z.Show(
							"evaluation is carrier-valued",
							By(inside, chartData, inChart, pe.PolynomialValueIn.At(chart, theta, vars, p)))
					}))
				products := b.Have(
					"chart parameter evaluation preserves multiplication",
					Statement{
						Binders: "∀p q:((num → num) → A).",
						Hypotheses: []string{
							"p ∈ polynomial_algebra(«chart», «vars»)",
							"q ∈ polynomial_algebra(«chart», «vars»)",
						},
						Conclusion: "«val»(«decoded»(ρ), «mulP»(p, q)) = " +
							"L.mul(«val»(«decoded»(ρ), p), «val»(«decoded»(ρ), q))",
					},
					Derive(func(z *Argument) {
						p := z.FixAs[chartParameterPolynomial]("p")
						q := z.FixAs[chartParameterPolynomial]("q")
						inside := z.Assume()
						z.Show(
							"evaluate the product in the induced chart ring",
							By(inside, chartData, inChart, pe.PolynomialValueMul.At(chart, theta, vars, p, q)))
					}))
				leftIn := b.Have(
					"the source generators specialize in the chart",
					"∀i:B. i ∈ U ⇒ «left»(ρ, i) ∈ S",
					Derive(func(z *Argument) {
						i := z.FixAs[B]("i")
						inside := z.Assume()
						z.Show(
							"evaluate this generator",
							By(inside, gPoly.At(i), carrier.At(z.TermAs[chartParameterPolynomial]("G(i)"))))
					}))
				rightIn := b.Have(
					"the target generators specialize in the chart",
					"∀j:C. j ∈ V ⇒ «right»(ρ, j) ∈ S",
					Derive(func(z *Argument) {
						j := z.FixAs[C]("j")
						inside := z.Assume()
						z.Show(
							"evaluate this generator",
							By(inside, hPoly.At(j), carrier.At(z.TermAs[chartParameterPolynomial]("H(j)"))))
					}))
				Xsub := b.Have(
					"the source generator image lies in the chart",
					"«X»(ρ) ⊆ S",
					By(leftIn, set_image.ImageSubsetIff.At(lf, U, S)))
				Zsub := b.Have(
					"the target generator image lies in the chart",
					"«Z»(ρ) ⊆ S",
					By(rightIn, set_image.ImageSubsetIff.At(rt, V, S)))
				uv := b.Have(
					"the two scalar values lie in the chart",
					"«val»(«decoded»(ρ), α) ∈ S ∧ «val»(«decoded»(ρ), β) ∈ S",
					By(αPoly, βPoly, carrier.At(α), carrier.At(β)))
				rightEq := b.Have(
					"the evaluated target products are the scaled generators",
					"∀j:C. j ∈ V ⇒ «scaled»(ρ, j) = L.mul(«val»(«decoded»(ρ), β), «right»(ρ, j))",
					Derive(func(z *Argument) {
						j := z.FixAs[C]("j")
						inside := z.Assume()
						z.Show(
							"evaluate this target product",
							By(inside, hPoly.At(j), βPoly, products.At(β, z.TermAs[chartParameterPolynomial]("H(j)"))))
					}))
				leftEq := b.Have(
					"the evaluated source products are the scaled generators",
					"∀i:B. i ∈ U ⇒ «val»(«decoded»(ρ), «mulP»(α, G(i))) = L.mul(«val»(«decoded»(ρ), α), «left»(ρ, i))",
					Derive(func(z *Argument) {
						i := z.FixAs[B]("i")
						inside := z.Assume()
						z.Show(
							"evaluate this source product",
							By(inside, gPoly.At(i), αPoly, products.At(α, z.TermAs[chartParameterPolynomial]("G(i)"))))
					}))
				im := b.Have(
					"the target product image is the image under the target multiplier",
					"image(«scaled»(ρ), V) = image(L.mul(«val»(«decoded»(ρ), β)), «Z»(ρ))",
					BySets(
						rightEq,
						set_image.ImageCongruence.At(
							b.TermAs[Fun[C, A]]("«scaled»(ρ)"),
							b.TermAs[Fun[C, A]]("λj:C. L.mul(«val»(«decoded»(ρ), β), «right»(ρ, j))"),
							V)))
				scaledTarget := b.Have(
					"the ideal of target products is the scaled target ideal",
					"«ideal»(ρ) = «J»(«decoded»(ρ))",
					By(L, chartData, Zsub, uv, im, At(fractional_ideal.ScaleGeneratedIdeal, LL, S, Z, v)))
				accepted := b.Have(
					"the common modulus is admissible for the ideal of target products",
					"«admissible»(ρ, «ideal»(ρ))",
					By(admissible, scaledTarget))
				tested := b.Simplified(GroupPremises(domain[0], domain[1], accepted, cs[3].At(rho)))
				criterion := b.Have(
					"scaled inclusion is membership on the unscaled source generator image",
					"«I»(«decoded»(ρ)) ⊆ «J»(«decoded»(ρ)) ⇔ "+
						"∀z:A. "+
						"    z ∈ «X»(ρ) ⇒ "+
						"    L.mul(«val»(«decoded»(ρ), α), z) ∈ "+
						"    ideal_span(«chart», image(L.mul(«val»(«decoded»(ρ), β)), «Z»(ρ)))",
					By(L, chartData, Xsub, Zsub, uv, At(fractional_ideal.ScaledGeneratorInclusion, LL, S, X, Z, u, v)))
				indices := b.Have(
					"the image test can be read on its source indices",
					"«I»(«decoded»(ρ)) ⊆ «J»(«decoded»(ρ)) ⇔ "+
						"∀i:B. "+
						"    i ∈ U ⇒ "+
						"    L.mul(«val»(«decoded»(ρ), α), «left»(ρ, i)) ∈ "+
						"    ideal_span(«chart», image(L.mul(«val»(«decoded»(ρ), β)), «Z»(ρ)))",
					By(
						criterion,
						set_image.ForallInImage.At(
							lf,
							U,
							b.TermAs[Fun[A, Bool]](
								"λz:A. "+
									"    L.mul(«val»(«decoded»(ρ), α), z) ∈ "+
									"    ideal_span(«chart», image(L.mul(«val»(«decoded»(ρ), β)), «Z»(ρ)))"))))
				terms := b.Have(
					"at each source index the formula tests precisely the scaled element",
					Statement{
						Binders: "∀i:B.",
						Hypotheses: []string{
							"i ∈ U",
						},
						Conclusion: "«single»(i, ρ) ⇔ " +
							"L.mul(«val»(«decoded»(ρ), α), «left»(ρ, i)) ∈ " +
							"ideal_span(«chart», image(L.mul(«val»(«decoded»(ρ), β)), «Z»(ρ)))",
					},
					b.ForEach(func(i *Expr[B]) Action { return By(im, leftEq.At(i)) }))
				b.Show(
					"identify the finite conjunction with scaled inclusion",
					By(tested, indices, terms))
			}))
		a.Take(d)
		a.Take(sigma)
		a.Take(phi)
		a.Show(
			"the formula and parameters of the conjunction",
			By(cs[0], cs[1], cs[2], tests))
	}),
})}
