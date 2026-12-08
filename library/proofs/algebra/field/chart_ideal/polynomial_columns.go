package chart_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_division"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartIdealPolynomialColumns converts an ideal membership test on a chart
// finite free over k[t] into polynomial equations in its basis coordinates.
// The columns are indexed by pairs of a basis vector and a generator index.
var ChartIdealPolynomialColumns = chartIdealPolynomialColumnsThm{family.Add(registry.ProofEntry{
	Name: "ChartIdealPolynomialColumns",
	Key:  "prop_f3c127aa2f6ee6ab",
	Build: family.Theorem(
		Statement{
			Abbrev: Abbrev{
				{Name: "column", Text: "λi:prod(A, B). L.mul(fst(i), h(snd(i)))"},
				{Name: "J", Text: "ideal_span(«chart», image(h, U))"},
				{Name: "row", Text: "λa:(prod(A, B) → num → A). λe:A. " +
					"    module_sum(«polynomials».add, " +
					"        «polynomials».zero, " +
					"        set_cross(E, U), " +
					"        λi:prod(A, B). «polynomials».mul(a(i), T(i, e)))"},
				{Name: "coordSum", Text: "λb:(prod(A, B) → A). λe:A. " +
					"    module_sum(«lineRing».add, " +
					"        «lineRing».zero, " +
					"        set_cross(E, U), " +
					"        λi:prod(A, B). «lineRing».mul(b(i), «coords»(«column»(i), e)))"},
				{Name: "valueSum", Text: "λb:(prod(A, B) → A). λe:A. " +
					"    module_sum(«lineRing».add, " +
					"        «lineRing».zero, " +
					"        set_cross(E, U), " +
					"        λi:prod(A, B). «lineRing».mul(b(i), «eval»(T(i, e))))"},
			},
			Binders: "∀L:field_on(A). " +
				"∀k S E:set(A). " +
				"∀t:A. " +
				"∀U:set(B). " +
				"∀h:(B → A). " +
				"∀y:A. " +
				"∀T:(prod(A, B) → A → num → A). " +
				"∀w:(A → num → A).",
			Hypotheses: []string{
				"chart_over_line(L, k, t, S, E)",
				"finite(U)",
				"∀i:B. i ∈ U ⇒ h(i) ∈ S",
				"y ∈ S",
				"∀i:prod(A, B). ∀e:A. " +
					"    i ∈ set_cross(E, U) ∧ e ∈ E ⇒ " +
					"    T(i, e) ∈ «polynomials».carrier ∧ «eval»(T(i, e)) = «coords»(«column»(i), e)",
				"∀e:A. e ∈ E ⇒ w(e) ∈ «polynomials».carrier ∧ «eval»(w(e)) = «coords»(y, e)",
			},
			Conclusion: "y ∈ «J» ⇔ " +
				"∃a:(prod(A, B) → num → A). " +
				"    (∀i:prod(A, B). i ∈ set_cross(E, U) ⇒ a(i) ∈ «polynomials».carrier) ∧ " +
				"    (∀e:A. e ∈ E ⇒ w(e) = «row»(a, e))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, S, E *Expr[Set[A]],
			t *Expr[A],
			U *Expr[Set[B]],
			h *Arrow[B, A],
			y *Expr[A],
			T *Arrow2[Prod[A, B], A, Fun[Nat, A]],
			w *Arrow[A, Fun[Nat, A]],
			isChart, uFinite, hInS, yInS, columnCoords, targetCoords Fact,
		) {
			LR := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			line, base :=
				a.TermAs[Set[A]]("«line»"),
				a.TermAs[module_record.RingOps[A]]("«lineRing»")
			ambient, V :=
				a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))"),
				a.TermAs[module_record.ModuleOps[A, A]]("«chartModule»")
			chartData := a.Simplified(GroupPremises(isChart, ChartOverItsLine.Read(L).At(k, S, E, t)))
			fieldMod := a.Have(
				"the field is a module over the affine line",
				"module_on(«lineRing», regular_module(field_ring(L)))",
				By(chartData, fractional_ideal.FieldModuleOn.Read(L).At(line)))
			sub := a.Have(
				"the chart, a subring holding the affine line, is a submodule over it",
				"submodule(«lineRing», regular_module(field_ring(L)), S)",
				By(chartData, fractional_ideal.SubringSubmodule.Read(L).At(line, S)))
			basis := a.Have(
				"the basis spans the chart",
				"module_span(«lineRing», «chartModule», E) = S",
				BySets(chartData, linear_independence.ModuleBasisDef.At(base, V, E)))
			H, J := a.TermAs[Set[A]]("image(h, U)"), a.TermAs[Set[A]]("«J»")
			gen := a.Have(
				"the generator set lies in the chart",
				"image(h, U) ⊆ S",
				BySets(hInS))
			idealSpan := a.Have(
				"the ideal is the chart-linear span of the generators",
				"module_span(«chart», regular_module(field_ring(L)), image(h, U)) = «J»",
				By(gen, chartData, fractional_ideal.SpanInSubringIsIdealSpan.Read(L).At(S, H)))
			genInField := a.Have(
				"the generators are field elements",
				"image(h, U) ⊆ L.carrier",
				BySets(gen, chartData, comm_ring.SubringSubset.At(LR, S)))
			productSpan := a.Have(
				"products with the basis span the ideal on the affine line",
				"module_span(«lineRing», "+
					"    regular_module(field_ring(L)), "+
					"    {L.mul(e, z) | e:A, z:A | e ∈ E ∧ z ∈ image(h, U)}) = "+
					"«J»",
				By(
					chartData,
					genInField,
					basis,
					idealSpan,
					fractional_ideal.SubringTowerSpan.Read(L).At(line, S, J, E, H)))
			G, col := a.TermAs[Set[Prod[A, B]]]("set_cross(E, U)"), a.TermAs[Fun[Prod[A, B], A]]("«column»")
			cols := a.TermAs[Set[A]]("image(«column», set_cross(E, U))")
			pull := a.Have(
				"the components of each column index belong to the corresponding sets",
				"∀p:prod(A, B). p ∈ set_cross(E, U) ⇒ fst(p) ∈ E ∧ snd(p) ∈ U",
				a.ForEach(
					func(p *Expr[Prod[A, B]]) Action { return By(set_product.InCrossProjections.At(E, U, p)) }))
			finite := a.Have(
				"the product of the two index sets is finite",
				"finite(set_cross(E, U))",
				By(chartData, uFinite, finite_set.FiniteProduct.At(E, U)))
			in := a.Have(
				"each indexed column belongs to the chart",
				"∀i:prod(A, B). i ∈ set_cross(E, U) ⇒ «column»(i) ∈ S",
				BySets(chartData, hInS, pull, comm_ring.SubringMul.AsFact().At(LR, S)))
			subset := a.Have(
				"the set of columns lies in the chart",
				"image(«column», set_cross(E, U)) ⊆ S",
				BySets(in))
			span := a.Have(
				"the ideal is also the span inside the restricted chart module",
				"module_span(«lineRing», «chartModule», image(«column», set_cross(E, U))) = «J»",
				By(
					fieldMod,
					sub,
					subset,
					productSpan,
					set_product.ImageCrossPairwise.At(a.TermAs[Fun2[A, A, A]]("L.mul"), h, E, U),
					linear_independence.SpanRestrict.At(base, ambient, S, cols)))
			rows := a.Have(
				"the chart module gives one affine-line equality per basis vector",
				"y ∈ «J» ⇔ "+
					"∃b:(prod(A, B) → A). "+
					"    (∀i:prod(A, B). i ∈ set_cross(E, U) ⇒ b(i) ∈ «lineRing».carrier) ∧ "+
					"    (∀e:A. e ∈ E ⇒ «coords»(y, e) = «coordSum»(b, e))",
				By(
					span,
					chartData,
					finite,
					in,
					yInS,
					module_dimension.SpanCoordinateMembership.At(base, V, E, G, col, y),
					module_record.RestrictModuleDef))
			poly := a.TermAs[module_record.RingOps[Fun[Nat, A]]]("«polynomials»")
			ev := a.TermAs[Fun[Fun[Nat, A], A]]("«eval»")
			actual := a.Have(
				"the coordinate rows can use the chosen polynomial representatives of the entries",
				"∀b:(prod(A, B) → A). ∀e:A. e ∈ E ⇒ «coordSum»(b, e) = «valueSum»(b, e)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Prod[A, B], A]]("b")
					e := b.FixAs[A]("e")
					he := b.Assume()
					lhs := b.TermAs[Fun[Prod[A, B], A]]("λi:prod(A, B). «lineRing».mul(b(i), «coords»(«column»(i), e))")
					rhs := b.TermAs[Fun[Prod[A, B], A]]("λi:prod(A, B). «lineRing».mul(b(i), «eval»(T(i, e)))")
					eq := b.Have(
						"at each column the evaluation gives the coordinate entry",
						Statement{
							Binders: "∀i:prod(A, B).",
							Hypotheses: []string{
								"i ∈ set_cross(E, U)",
							},
							Conclusion: "«lineRing».mul(b(i), «coords»(«column»(i), e)) = " +
								"«lineRing».mul(b(i), «eval»(T(i, e)))",
						},
						b.ForEach(func(i *Expr[Prod[A, B]]) Action { return By(he, columnCoords.At(i, e)) }))
					b.Show(
						"congruent summands give the same coordinate sum",
						By(
							eq,
							finite_sum.ModuleSumCongruence.At(
								b.TermAs[Op[A]]("«lineRing».add"), b.TermAs[A]("«lineRing».zero"), G, lhs, rhs)))
				}))
			rowValues := a.Have(
				"for fixed column weights the coordinate and evaluation equations are equivalent",
				"∀b:(prod(A, B) → A). "+
					"    (∀e:A. e ∈ E ⇒ «coords»(y, e) = «coordSum»(b, e)) ⇔ "+
					"    ∀e:A. e ∈ E ⇒ «eval»(w(e)) = «valueSum»(b, e)",
				Derive(func(b *Argument) {
					weights := b.FixAs[Fun[Prod[A, B], A]]("b")
					b.Iff()
					b.Forward(
						"replace each coordinate by its representative",
						func(c *Argument, coords Fact) {
							c.Show(
								"use the target value and the row sum at this basis vector",
								c.ForEach(func(e *Expr[A]) Action {
									return By(coords.At(e), targetCoords.At(e), actual.At(weights, e))
								}))
						})
					b.Backward(
						"recover each basis coordinate from its representative",
						func(c *Argument, values Fact) {
							c.Show(
								"read the same target and row sum in the chart",
								c.ForEach(func(e *Expr[A]) Action {
									return By(values.At(e), targetCoords.At(e), actual.At(weights, e))
								}))
						})
				}))
			same := a.Have(
				"the same weights solve the two systems over the affine line",
				"(∃b:(prod(A, B) → A). "+
					"    (∀i:prod(A, B). i ∈ set_cross(E, U) ⇒ b(i) ∈ «lineRing».carrier) ∧ "+
					"    (∀e:A. e ∈ E ⇒ «coords»(y, e) = «coordSum»(b, e))) ⇔ "+
					"∃b:(prod(A, B) → A). "+
					"    (∀i:prod(A, B). i ∈ set_cross(E, U) ⇒ b(i) ∈ «lineRing».carrier) ∧ "+
					"    (∀e:A. e ∈ E ⇒ «eval»(w(e)) = «valueSum»(b, e))",
				Derive(func(b *Argument) {
					b.Iff()
					b.Forward(
						"retain the original weights",
						func(c *Argument, rep Fact) {
							weights, eq := c.UnpackAs[Fun[Prod[A, B], A]](rep, "b")
							c.Show(
								"use them in the evaluated rows",
								Witness(weights),
								By(eq, rowValues.At(weights)))
						})
					b.Backward(
						"retain the evaluated weights",
						func(c *Argument, rep Fact) {
							weights, eq := c.UnpackAs[Fun[Prod[A, B], A]](rep, "b")
							c.Show(
								"use them in the coordinate rows",
								Witness(weights),
								By(eq, rowValues.At(weights)))
						})
				}))
			transported := a.Have(
				"the evaluation isomorphism transports solvability of the column equations",
				"(∃b:(prod(A, B) → A). "+
					"    (∀i:prod(A, B). i ∈ set_cross(E, U) ⇒ b(i) ∈ «lineRing».carrier) ∧ "+
					"    (∀e:A. e ∈ E ⇒ «eval»(w(e)) = «valueSum»(b, e))) ⇔ "+
					"∃a:(prod(A, B) → num → A). "+
					"    (∀i:prod(A, B). i ∈ set_cross(E, U) ⇒ a(i) ∈ «polynomials».carrier) ∧ "+
					"    (∀e:A. e ∈ E ⇒ w(e) = «row»(a, e))",
				By(
					chartData,
					finite,
					columnCoords,
					targetCoords,
					At(ring_homomorphism.IsomorphicColumnEquations, poly, base, ev, E, G, T, w)))
			a.Show(
				"identify ideal membership with polynomial solvability",
				By(rows, same, transported))
		}),
})}

// ChartIdealUniformMembership — when the column and target coordinates have
// degree at most D and the chart multiples of a nonzero polynomial q of degree
// at most H lie in a chart ideal, membership in that ideal is solvability of
// its column equations with weights of degree below H and a residual
// multiplied by q of degree at most D + H, all polynomials over k: division
// by q truncates the weights.
var ChartIdealUniformMembership = chartIdealUniformMembershipThm{family.Add(registry.ProofEntry{
	Name: "ChartIdealUniformMembership",
	Key:  "prop_df424826ba6d78ce",
	Build: family.Theorem(
		Statement{
			Abbrev: Abbrev{
				{Name: "column", Text: "λi:prod(A, B). L.mul(fst(i), h(snd(i)))"},
				{Name: "J", Text: "ideal_span(«chart», image(h, U))"},
				{Name: "row", Text: "λa:(prod(A, B) → num → A). λe:A. " +
					"    module_sum(«polynomials».add, " +
					"        «polynomials».zero, " +
					"        set_cross(E, U), " +
					"        λi:prod(A, B). «polynomials».mul(a(i), T(i, e)))"},
				{Name: "uOver", Text: "λa:(prod(A, B) → num → A). ∀i:prod(A, B). " +
					"    i ∈ set_cross(E, U) ⇒ a(i) ∈ «polynomials».carrier"},
				{Name: "vOver", Text: "λv:(A → num → A). ∀e:A. e ∈ E ⇒ v(e) ∈ «polynomials».carrier"},
			},
			Binders: "∀L:field_on(A). " +
				"∀k S E:set(A). " +
				"∀t:A. " +
				"∀U:set(B). " +
				"∀h:(B → A). " +
				"∀y:A. " +
				"∀T:(prod(A, B) → A → num → A). " +
				"∀w:(A → num → A). " +
				"∀q:(num → A). " +
				"∀D H:num.",
			Hypotheses: []string{
				"chart_over_line(L, k, t, S, E)",
				"finite(U)",
				"∀i:B. i ∈ U ⇒ h(i) ∈ S",
				"y ∈ S",
				"∀i:prod(A, B). ∀e:A. " +
					"    i ∈ set_cross(E, U) ∧ e ∈ E ⇒ " +
					"    T(i, e) ∈ «polynomials».carrier ∧ «eval»(T(i, e)) = «coords»(«column»(i), e)",
				"∀e:A. e ∈ E ⇒ w(e) ∈ «polynomials».carrier ∧ «eval»(w(e)) = «coords»(y, e)",
				"q ∈ «polynomials».carrier",
				"q ≠ «polynomials».zero",
				"∀z:A. z ∈ S ⇒ L.mul(«eval»(q), z) ∈ «J»",
				"∀i:prod(A, B). ∀e:A. i ∈ set_cross(E, U) ∧ e ∈ E ⇒ vec⟨suc(D)⟩(L.zero, T(i, e))",
				"∀e:A. e ∈ E ⇒ vec⟨suc(D)⟩(L.zero, w(e))",
				"polynomial_degree(L.zero, q) ≤ H",
			},
			Conclusion: "y ∈ «J» ⇔ " +
				"∃u:(prod(A, B) → num → A). ∃v:(A → num → A). " +
				"    (∀i:prod(A, B). i ∈ set_cross(E, U) ⇒ «short»(H, u(i))) ∧ " +
				"    (∀e:A. " +
				"        e ∈ E ⇒ " +
				"        «short»(suc(D + H), v(e)) ∧ " +
				"        w(e) = «polynomials».add(«row»(u, e), «polynomials».mul(q, v(e))))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, S, E *Expr[Set[A]],
			t *Expr[A],
			U *Expr[Set[B]],
			h *Arrow[B, A],
			y *Expr[A],
			T *Arrow2[Prod[A, B], A, Fun[Nat, A]],
			w *Arrow[A, Fun[Nat, A]],
			q *Expr[Fun[Nat, A]],
			D, H *Expr[Nat],
			isChart, uFinite, hInS, yInS, columnCoords, targetCoords, qPoly, qNonzero, qMultiples, columnDegrees,
			targetDegrees, qDegree Fact,
		) {
			LL := a.TermAs[field.FieldOps[A]]("L")
			LR := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			base := a.TermAs[module_record.RingOps[A]]("«lineRing»")
			V := a.TermAs[module_record.ModuleOps[A, A]]("«chartModule»")
			P := a.TermAs[module_record.RingOps[Fun[Nat, A]]]("«polynomials»")
			ev := a.TermAs[Fun[Fun[Nat, A], A]]("«eval»")
			chartData := a.Simplified(GroupPremises(isChart, ChartOverItsLine.Read(L).At(k, S, E, t)))
			finite := a.Have(
				"there are finitely many columns",
				"finite(set_cross(E, U))",
				By(chartData, uFinite, finite_set.FiniteProduct.At(E, U)))
			mod := a.Have(
				"the chart is a module over the line",
				"module_on(«lineRing», «chartModule»)",
				By(chartData))
			hom := a.Have(
				"evaluation preserves the coefficient ring operations",
				"ring_homomorphism(«polynomials», «lineRing», «eval»)",
				By(chartData, ring_homomorphism.RingIsomorphismDef.At(P, base, ev)))
			rin := a.Have(
				"polynomial products and their evaluations are in the respective rings",
				"(∀p:(num → A). p ∈ «polynomials».carrier ⇒ «eval»(p) ∈ «lineRing».carrier) ∧ "+
					"(∀p r:(num → A). "+
					"    p ∈ «polynomials».carrier ∧ r ∈ «polynomials».carrier ⇒ "+
					"    «polynomials».mul(p, r) ∈ «polynomials».carrier)",
				By(
					hom,
					ring_homomorphism.MapIn.AsFact().At(P, base, ev),
					ring_homomorphism.Source.At(P, base, ev),
					comm_ring.MulIn.AsFact().At(P)))
			qValue := a.TermAs[A]("«eval»(q)")
			qIn := a.Have(
				"the value of the modulus is a scalar",
				"«eval»(q) ∈ «lineRing».carrier",
				By(qPoly, rin))
			columnsAt := a.Have(
				"at any chart element, ideal membership is solvability of the polynomial column equations",
				Statement{
					Binders: "∀z:A. ∀b:(A → num → A).",
					Hypotheses: []string{
						"z ∈ S",
						"∀e:A. e ∈ E ⇒ b(e) ∈ «polynomials».carrier ∧ «eval»(b(e)) = «coords»(z, e)",
					},
					Conclusion: "z ∈ «J» ⇔ ∃a:(prod(A, B) → num → A). «uOver»(a) ∧ (∀e:A. e ∈ E ⇒ b(e) = «row»(a, e))",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[A]("z")
					coeff := b.FixAs[Fun[A, Fun[Nat, A]]]("b")
					in := b.Assume()
					b.Show(
						"apply the polynomial coordinate description of the ideal",
						By(
							L,
							in,
							isChart,
							uFinite,
							hInS,
							columnCoords,
							ChartIdealPolynomialColumns.At(LL, k, S, E, t, U, h, z, T, coeff)))
				}))
			scaledMultiples := a.Have(
				"all modulus multiples of polynomial coordinate vectors are in the column span",
				Statement{
					Binders: "∀v:(A → num → A).",
					Hypotheses: []string{
						"«vOver»(v)",
					},
					Conclusion: "∃a:(prod(A, B) → num → A). " +
						"    «uOver»(a) ∧ (∀e:A. e ∈ E ⇒ «polynomials».mul(q, v(e)) = «row»(a, e))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[A, Fun[Nat, A]]]("v")
					over := b.Assume()
					z, vector := b.ObtainAs[A](
						"realize the unscaled polynomial coordinates",
						"∃z:A. z ∈ S ∧ (∀e:A. e ∈ E ⇒ «coords»(z, e) = «eval»(v(e)))",
						By(
							over,
							rin,
							chartData,
							module_record.RestrictModuleDef,
							Read(module_dimension.BasisCoordinatesRealized, mod).At(
								E, b.TermAs[Fun[A, A]]("λe:A. «eval»(v(e))"))))
					target := b.TermAs[A]("L.mul(«eval»(q), z)")
					coeff := b.TermAs[Fun[A, Fun[Nat, A]]]("λe:A. «polynomials».mul(q, v(e))")
					in := b.Have(
						"the scalar multiple is a chart element",
						"L.mul(«eval»(q), z) ∈ S",
						BySets(vector, qIn, chartData, comm_ring.SubringMul.AsFact().At(LR, S)))
					into := b.Have(
						"the scalar multiple lies in the ideal",
						"L.mul(«eval»(q), z) ∈ «J»",
						By(vector, qMultiples.At(z)))
					scale := b.Have(
						"multiplication by the value of q scales the basis coordinates",
						"∀e:A. «coords»(L.mul(«eval»(q), z), e) = «lineRing».mul(«eval»(q), «coords»(z, e))",
						By(
							vector,
							chartData,
							qIn,
							module_dimension.BasisCoordinatesSmul.At(base, V, E, qValue, z),
							module_record.RestrictModuleDef,
							module_record.RegularModuleDef,
							field.FieldRingDef))
					evals := b.Have(
						"the coordinate polynomials for this product are q times the chosen family",
						Statement{
							Binders: "∀e:A.",
							Hypotheses: []string{
								"e ∈ E",
							},
							Conclusion: "«polynomials».mul(q, v(e)) ∈ «polynomials».carrier ∧ " +
								"«eval»(«polynomials».mul(q, v(e))) = «coords»(L.mul(«eval»(q), z), e)",
						},
						b.ForEach(func(e *Expr[A]) Action {
							return By(
								over,
								qPoly,
								rin,
								hom,
								vector,
								scale.At(e),
								ring_homomorphism.MapMul.AsFact().At(P, base, ev))
						}))
					b.Show(
						"membership supplies polynomial column coefficients",
						By(in, into, evals, columnsAt.At(target, coeff)))
				}))
			sameRing := a.Have(
				"the field of constants uses the coefficient ring of the chart",
				"field_ring(restrict_field(L, k)) = restrict_ring(field_ring(L), k)",
				By(field.RestrictFieldRing.At(LL, k)))
			F := a.TermAs[field.FieldOps[A]]("restrict_field(L, k)")
			G := a.TermAs[Set[Prod[A, B]]]("set_cross(E, U)")
			truncated := a.Have(
				"truncate the coefficients of an ordinary polynomial representation modulo q",
				"y ∈ «J» ⇔ "+
					"∃u:(prod(A, B) → num → A). ∃v:(A → num → A). "+
					"    «uOver»(u) ∧ "+
					"    «vOver»(v) ∧ "+
					"    (∀i:prod(A, B). i ∈ set_cross(E, U) ⇒ vec⟨H⟩(L.zero, u(i))) ∧ "+
					"    (∀e:A. e ∈ E ⇒ vec⟨suc(D + H)⟩(L.zero, v(e))) ∧ "+
					"    (∀e:A. e ∈ E ⇒ w(e) = «polynomials».add(«row»(u, e), «polynomials».mul(q, v(e))))",
				By(
					chartData,
					sameRing,
					yInS,
					targetCoords,
					qPoly,
					qNonzero,
					columnDegrees,
					targetDegrees,
					finite,
					columnCoords,
					scaledMultiples,
					columnsAt.At(y, w),
					At(polynomial_division.UniformPolynomialCombination, F, E, G, T, w, q, D, H),
					qDegree,
					field.RestrictFieldDef))
			over := a.Have(
				"a member of the polynomials over the constants is a polynomial with coefficients in k",
				"∀p:(num → A). p ∈ «polynomials».carrier ⇔ polynomial_over(L.zero, k, p)",
				BySets())
			a.Show(
				"read the weights and the residuals as polynomials over k",
				By(truncated, over))
		}),
})}
