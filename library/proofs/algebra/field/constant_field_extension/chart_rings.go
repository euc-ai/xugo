// chart_rings.go — the charts of the rings a function field is built from.
// The chart of the constants is l, the chart of k[t] is l[t], the chart of S
// with t inverted is the chart of S with t inverted, and when K is the
// fraction field of S the composite is the fraction field of the chart of S.

package constant_field_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantChartOfConstants — the chart over l of a subfield k of l is l: l is a
// submodule over itself holding k, so it holds the chart, and the chart of the
// subring k is a ring holding l (ConstantChartSubring).
var ConstantChartOfConstants = constantChartOfConstantsThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartOfConstants",
	Key:  "prop_4804830df33b81a9",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k l:set(A).",
		Hypotheses: []string{
			"subfield(M, k)",
			"subfield(M, l)",
			"k ⊆ l",
		},
		Conclusion: "«chart»(k) = l",
	}, func(a *Argument, M field.FieldFact[on.M], k, l *Expr[Set[A]], kSubfield, lSubfield, kInL Fact) {
		ops := a.TermAs[FieldOps[A]]("M")
		ring := a.TermAs[RingOps[A]]("field_ring(M)")
		chartInL := a.Have(
			"the chart of k lies in l, a submodule over itself holding k",
			"«chart»(k) ⊆ l",
			By(
				M,
				lSubfield,
				kInL,
				field_extension.SubfieldScalars.Read(M).At(l),
				set_order.SubsetRefl.At(l),
				fractional_ideal.SubringSubmodule.At(ops, l, l),
				ConstantChartLeast.At(ring, l, k, l)))
		a.Show(
			"and the chart of the subring k holds l",
			By(
				M,
				kSubfield,
				lSubfield,
				chartInL,
				field_extension.SubfieldScalars.Read(M).At(k),
				ConstantChartSubring.Read(M).At(l, k),
				set_order.SubsetAntisym.At(a.TermAs[Set[A]]("«chart»(k)"), l)))
	}),
})}

// ConstantPolynomialChart — the polynomials in t over l are the chart of the
// polynomials in t over k: the chart is a ring holding l and t, so it holds
// l[t], and l[t] is a submodule over l holding k[t], so it holds the chart.
var ConstantPolynomialChart = constantPolynomialChartThm{family.Add(registry.ProofEntry{
	Name: "ConstantPolynomialChart",
	Key:  "prop_cd6f6b0767af7113",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "over", Text: "λX:set(A). polynomial_image(field_ring(M), X, t)"},
		},
		Binders: "∀M:field_on(A). ∀K k l:set(A). ∀t:A.",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"finite_extension(M, k, l)",
			"t ∈ K",
		},
		Conclusion: "«over»(l) = «chart»(«over»(k))",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l *Expr[Set[A]],
			t *Expr[A],
			regular, lSubfield, kInL, finiteExtension, tInK Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("M")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
			ringM := field.RingOn.Read(M)
			overK, overL := a.TermAs[Set[A]]("«over»(k)"), a.TermAs[Set[A]]("«over»(l)")
			chart := a.TermAs[Set[A]]("«chart»(«over»(k))")
			regularData := a.Conjuncts(
				a.Unfolded(regular, function_field.RegularFunctionFieldDef),
				"k is a subfield",
				"K is a subfield",
				"k lies in K",
				"k is perfect",
				"K is finitely generated over k",
				"K has a parameter over k",
				"k is algebraically closed in K")
			KSubfield, kInK := regularData[1], regularData[2]
			tm := a.MemberOf[on.M](t, a.Have(
				"t lies in the field",
				"t ∈ M.carrier",
				BySets(tInK, KSubfield, field.SubfieldSubset.At(ops, K))))
			ringK := a.Conjuncts(
				GroupPremises(regularData[0], algebraic_element.PolynomialImageRing.Read(M).At(k, tm)),
				"k[t] is a subring",
				"it holds k",
				"it holds t",
				"it lies in k(t)")
			ringL := a.Conjuncts(
				GroupPremises(lSubfield, algebraic_element.PolynomialImageRing.Read(M).At(l, tm)),
				"l[t] is a subring",
				"it holds l",
				"it holds t",
				"it lies in l(t)")
			imageInK := a.Have(
				"K is a ring holding k and t, so it holds k[t]",
				"«over»(k) ⊆ K",
				By(
					kInK,
					tInK,
					KSubfield,
					field_extension.SubfieldScalars.Read(M).At(K),
					comm_ring.SubringRingOn.Read(ringM).At(K),
					algebraic_element.PolynomialImageLeast.Read(M).AsFact().At(k, K, t)))
			chartData := a.Conjuncts(
				GroupPremises(
					ringK[0],
					ringK[1],
					M,
					regular,
					lSubfield,
					kInL,
					finiteExtension,
					imageInK,
					ConstantChartRing.At(ops, K, k, l, overK)),
				"the chart of k[t] is a subring",
				"it holds l",
				"it holds k[t]",
				"it carries ideals to ideals")
			tInChart := a.Have(
				"t lies in the chart, as k[t] does",
				"t ∈ «chart»(«over»(k))",
				BySets(chartData[2], ringK[2]))
			overLInChart := a.Have(
				"the chart is a ring holding l and t, so it holds l[t]",
				"«over»(l) ⊆ «chart»(«over»(k))",
				By(
					chartData[0],
					chartData[1],
					tInChart,
					comm_ring.SubringRingOn.Read(ringM).At(chart),
					algebraic_element.PolynomialImageLeast.Read(M).AsFact().At(l, chart, t)))
			kInOverL := a.Have(
				"k lies in l, inside l[t]",
				"k ⊆ «over»(l)",
				BySets(kInL, ringL[1]))
			overKInOverL := a.Have(
				"l[t] is a ring holding k and t, so it holds k[t]",
				"«over»(k) ⊆ «over»(l)",
				By(
					ringL[0],
					kInOverL,
					ringL[2],
					comm_ring.SubringRingOn.Read(ringM).At(overL),
					algebraic_element.PolynomialImageLeast.Read(M).AsFact().At(k, overL, t)))
			chartInOverL := a.Have(
				"l[t] is a submodule over l holding k[t], so it holds the chart",
				"«chart»(«over»(k)) ⊆ «over»(l)",
				By(
					M,
					ringL[0],
					ringL[1],
					fractional_ideal.SubringSubmodule.At(ops, l, overL),
					overKInOverL,
					ConstantChartLeast.At(fieldRing, l, overK, overL)))
			a.Show(
				"so the two sets are one",
				By(overLInChart, chartInOverL, set_order.SubsetAntisym.At(overL, chart)))
		}),
})}

// ConstantChartAway — when a power of t carries each member of T into S, the
// chart of T is the chart of S with t inverted, read inside the chart of T:
// inverting t in the chart of S gives a subring holding l and T, so a submodule
// over l holding the chart of T.
var ConstantChartAway = constantChartAwayThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartAway",
	Key:  "prop_2f1235dc5ddc1ce5",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "chartAway", Text: "ring_away(field_ring(M), «chart»(S), t)"},
		},
		Binders: "∀M:field_on(A). ∀l S T:set(A). ∀t:A.",
		Hypotheses: []string{
			"subring(field_ring(M), «chart»(S))",
			"l ⊆ «chart»(S)",
			"S ⊆ «chart»(S)",
			"t ∈ «chart»(S)",
			"T ⊆ M.carrier",
			"∀x:A. x ∈ T ⇒ ∃n:num. monoid_pow(M.mul, M.one, t, n) * x ∈ S",
		},
		Conclusion: "«chart»(T) = ring_away(restrict_ring(field_ring(M), «chart»(T)), «chart»(S), t)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			l, S, T *Expr[Set[A]],
			t *Expr[A],
			subringChart, lInChart, SInChart, tInChart, TInField, clears Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("M")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
			chartS, away := a.TermAs[Set[A]]("«chart»(S)"), a.TermAs[Set[A]]("«chartAway»")
			awayRing := a.Conjuncts(
				a.Have(
					"inverting t in the chart of S gives a subring holding it",
					"«chart»(S) ⊆ «chartAway» ∧ subring(field_ring(M), «chartAway»)",
					By(
						tInChart,
						subringChart,
						field.RingOn.Read(M),
						ring_away.RingAwaySubring.At(fieldRing, chartS, t))),
				"it holds the chart of S",
				"it is a subring")
			TInAway := a.Have(
				"T lies in it, a power of t carrying each member into S",
				"T ⊆ «chartAway»",
				BySets(clears, SInChart, TInField, ring_away.RingAwayDef.At(fieldRing, chartS, t)))
			lInAway := a.Have(
				"so it holds l",
				"l ⊆ «chartAway»",
				BySets(lInChart, awayRing[0]))
			chartTInAway := a.Have(
				"so the chart of T lies in it, a submodule over l",
				"«chart»(T) ⊆ «chartAway»",
				By(
					M,
					awayRing[1],
					lInAway,
					fractional_ideal.SubringSubmodule.At(ops, l, away),
					TInAway,
					ConstantChartLeast.At(fieldRing, l, T, away)))
			a.Show(
				"read inside the chart of T, under the same operations, that is the claim",
				BySets(
					chartTInAway,
					ring_away.RingAwayDef.At(
						a.TermAs[RingOps[A]]("restrict_ring(field_ring(M), «chart»(T))"), chartS, t),
					ring_away.RingAwayDef.At(fieldRing, chartS, t)))
		}),
})}

// ConstantChartFractions — when K is the fraction field of S, the composite of
// K and l is the fraction field of the chart of S: the subfield the chart
// generates is its fraction field, it lies in the composite, which holds the
// chart, and it holds every fraction of S, so all of K, and l, so all of the
// composite.
var ConstantChartFractions = constantChartFractionsThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartFractions",
	Key:  "prop_6e6889993bba5808",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "generated", Text: "field_adjoin(M, «chart»(S), ∅)"},
		},
		Binders: "∀M:field_on(A). ∀K l S:set(A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"subfield(M, l)",
			"subring(field_ring(M), S)",
			"fraction_field_carrier(restrict_ring(field_ring(M), K), S)",
		},
		Conclusion: "fraction_field_carrier(restrict_ring(field_ring(M), constant_composite(M, K, l)), " +
			"    «chart»(S))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, l, S *Expr[Set[A]],
		KSubfield, lSubfield, subringS, fractions Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("M")
		ring := a.TermAs[RingOps[A]]("field_ring(M)")
		chart := a.TermAs[Set[A]]("«chart»(S)")
		comp := a.TermAs[Set[A]]("constant_composite(M, K, l)")
		generated := a.TermAs[Set[A]]("«generated»")
		empty := a.TermAs[Set[A]]("∅")
		fractionField := a.Simplified(a.Unfolded(fractions, field.FractionFieldCarrierDef))
		data := a.Conjuncts(
			GroupPremises(lSubfield, subringS, ConstantChartSubring.Read(M).At(l, S)),
			"the chart is a subring",
			"it contains l",
			"it contains S")
		chartSubring, lInChart, SInChart := data[0], data[1], data[2]
		gen := a.Conjuncts(
			GroupPremises(chartSubring, integral_element.SubringFractionField.Read(M).At(chart)),
			"the generated field is a subfield",
			"it contains the chart",
			"it is the fraction field of the chart")
		generatedSubfield, chartInGenerated, generatedFractions := gen[0], gen[1], gen[2]
		fields := a.Conjuncts(
			GroupPremises(KSubfield, lSubfield, constant_composite.ConstantCompositeSubfield.Read(M).At(K, l)),
			"the composite is a subfield",
			"it contains K",
			"it contains l")
		compositeSubfield, KInComposite, lInComposite := fields[0], fields[1], fields[2]
		chartInComposite := a.Have(
			"the composite contains the chart",
			"«chart»(S) ⊆ constant_composite(M, K, l)",
			By(
				M,
				compositeSubfield,
				lInComposite,
				field_extension.SubfieldScalars.Read(M).At(comp),
				fractional_ideal.SubringSubmodule.At(ops, l, comp),
				a.Have(
					"the composite contains S",
					"S ⊆ constant_composite(M, K, l)",
					BySets(fractionField, KInComposite)),
				ConstantChartLeast.At(ring, l, S, comp)))
		oneWay := a.Have(
			"the generated field lies in the composite",
			"«generated» ⊆ constant_composite(M, K, l)",
			BySets(
				chartInComposite,
				compositeSubfield,
				algebraic_element.AdjoinLeast.Read(M).At(chart, empty, comp)))
		KInGenerated := a.Have(
			"the generated field holds K, whose members are fractions of S",
			"K ⊆ «generated»",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inK := b.Assume()
				n, d, rep := b.Unpack2As[A, A](GroupPremises(inK, b.Conjuncts(
					fractionField,
					"S lies in K",
					"members of K are fractions")[1].At(x)), "n", "d")
				ambient := b.Have(
					"the fraction and its denominator lie in M",
					"x ∈ M.carrier ∧ d ∈ M.carrier",
					BySets(fractionField, inK, rep, KSubfield, field.SubfieldSubset.At(ops, K)))
				inGenerated := b.Have(
					"both numerator and denominator lie in the generated field",
					"n ∈ «generated» ∧ d ∈ «generated»",
					BySets(rep, SInChart, chartInGenerated))
				inv := b.TermAs[A]("M.inv(d)")
				equation := b.Have(
					"multiplying by the inverse denominator recovers x",
					"x = n * M.inv(d)",
					ByArith(M, rep, ambient, field.MulRightInverseOn.At(ops, d), field.InvIn.At(ops, d)))
				b.Show(
					"the generated field contains this quotient",
					equation.Rw(),
					By(
						inGenerated,
						generatedSubfield,
						rep,
						field.SubfieldInv.At(ops, generated, d),
						field.SubfieldMul.At(ops, generated, n, inv)))
			}))
		otherWay := a.Have(
			"the generated field contains both generators of the composite",
			"constant_composite(M, K, l) ⊆ «generated»",
			Unfold(constant_composite.ConstantCompositeDef),
			BySets(
				KInGenerated,
				lInChart,
				chartInGenerated,
				generatedSubfield,
				algebraic_element.AdjoinLeast.Read(M).At(K, l, generated)))
		same := a.Have(
			"the generated field is the composite",
			"constant_composite(M, K, l) = «generated»",
			By(oneWay, otherWay, set_order.SubsetAntisym.At(comp, generated)))
		a.Show(
			"the composite is the fraction field of the chart",
			same.Rw(),
			By(generatedFractions))
	}),
})}

// ConstantChartOfAway — the chart over l of S with f inverted is the chart of S
// with f inverted. ConstantChartAway gives one inclusion; for the other, a
// power of inv(f) carries S into S[1/f], so it carries the chart of S into the
// chart of S[1/f], and it undoes the power of f clearing the member.
var ConstantChartOfAway = constantChartOfAwayThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartOfAway",
	Key:  "prop_b28ec95b866bbfc0",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "away", Text: "ring_away(field_ring(M), S, f)"},
		},
		Binders: "∀M:field_on(A). ∀K k l S:set(A). ∀f:A.",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"finite_extension(M, k, l)",
			"subring(field_ring(M), S)",
			"S ⊆ K",
			"k ⊆ S",
			"f ∈ S",
			"f ≠ M.zero",
		},
		Conclusion: "«chart»(«away») = ring_away(field_ring(M), «chart»(S), f)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k, l, S *Expr[Set[A]],
		f *Expr[A],
		regular, lSubfield, kInL, finiteExtension, subringS, SInK, kInS, fInS, nonzero Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("M")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
		ring := field.RingOn.Read(M)
		powers := comm_ring.MulMonoidOn.Read(ring)
		away := a.TermAs[Set[A]]("«away»")
		chartT := a.TermAs[Set[A]]("«chart»(«away»)")
		chartRing := a.Conjuncts(
			GroupPremises(
				M,
				regular,
				lSubfield,
				kInL,
				finiteExtension,
				subringS,
				SInK,
				kInS,
				ConstantChartRing.At(ops, K, k, l, S)),
			"the chart of S is a subring",
			"it holds l",
			"it holds S",
			"it carries ideals to ideals")
		subringChart, lInChart, SInChart := chartRing[0], chartRing[1], chartRing[2]
		SInField := a.Have(
			"S lies in M",
			"S ⊆ M.carrier",
			By(comm_ring.SubringSubset.Read(subringS)))
		fm := a.MemberOf[on.M](f, a.Have(
			"f lies in M",
			"f ∈ M.carrier",
			BySets(fInS, SInField)))
		inverse := field.InvIn.Read(M).At(fm)
		awayData := a.Have(
			"S[1/f] lies in M, a power of f clearing each of its members",
			"«away» ⊆ M.carrier ∧ (∀x:A. x ∈ «away» ⇒ ∃n:num. monoid_pow(M.mul, M.one, f, n) * x ∈ S)",
			BySets(ring_away.RingAwayDef.At(fieldRing, S, f)))
		fInChart := a.Have(
			"f lies in the chart of S",
			"f ∈ «chart»(S)",
			BySets(fInS, SInChart))
		chartAway := a.Have(
			"the chart of S[1/f] is the set of its members a power of f brings into the chart of S",
			"«chart»(«away») = ring_away(restrict_ring(field_ring(M), «chart»(«away»)), «chart»(S), f)",
			By(
				subringChart,
				lInChart,
				SInChart,
				fInChart,
				awayData,
				ConstantChartAway.Read(M).At(l, S, away, f)))
		chartData := a.Conjuncts(
			GroupPremises(lSubfield, awayData, ConstantChartSubmodule.Read(M).At(l, away)),
			"M is a module over l",
			"the chart of S[1/f] is a submodule over l",
			"it holds S[1/f]")
		chartInField := a.Have(
			"the chart of S[1/f] lies in M",
			"«chart»(«away») ⊆ M.carrier",
			By(submodule.SubmoduleSubset.Read(chartData[1])))
		a.Do(Simp(Fwd(set_basic.Extension)))
		x := a.FixAs[A]("x")
		a.Iff()
		a.Forward(
			"a member of the chart of S[1/f] is cleared by a power of f",
			func(c *Argument, inChart Fact) {
				cleared := c.Have(
					"some power of f brings it into the chart of S",
					"x ∈ ring_away(restrict_ring(field_ring(M), «chart»(«away»)), «chart»(S), f)",
					By(inChart, chartAway))
				opened := c.Simplified(cleared, Fwd(ring_away.RingAwayMember))
				c.Show(
					"and it lies in M",
					Simp(Fwd(ring_away.RingAwayMember)),
					BySets(opened, chartInField))
			})
		a.Backward(
			"a power of inv(f) undoes the clearing",
			func(c *Argument, inAway Fact) {
				parts := c.Conjuncts(
					c.Simplified(inAway, Fwd(ring_away.RingAwayMember)),
					"x lies in M",
					"a power of f brings x into the chart of S")
				n, clearing := c.UnpackAs[Nat](parts[1], "n")
				xm := c.MemberOf[on.M](x, parts[0])
				h, hIs := c.LetAs[A]("h", "monoid_pow(M.mul, M.one, f, n)")
				e, eIs := c.LetAs[A]("e", "monoid_pow(M.mul, M.one, M.inv(f), n)")
				hm := c.MemberOf[on.M](h, c.Have(
					"the power of f lies in M",
					"h ∈ M.carrier",
					By(Normalized, hIs, comm_monoid.PowIn.Read(powers).At(fm, n))))
				em := c.MemberOf[on.M](e, c.Have(
					"so does the power of inv(f)",
					"e ∈ M.carrier",
					By(Normalized, eIs, comm_monoid.PowIn.Read(powers).At(inverse, n))))
				cancels := c.Have(
					"the two powers cancel",
					"h * e = M.one",
					By(
						Normalized,
						hIs,
						eIs,
						nonzero,
						field.MulRightInverseOn.Read(M).At(fm),
						comm_monoid.PowInverseOn.Read(powers).At(fm, inverse, n)))
				carries := c.Have(
					"the power of inv(f) carries S into S[1/f], the power of f clearing it",
					"∀s:A. s ∈ S ⇒ e * s ∈ «chart»(«away»)",
					Derive(func(d *Argument) {
						y := d.FixAs[A]("y")
						yInS := d.Assume()
						ym := d.MemberOf[on.M](y, d.Have(
							"y lies in M",
							"y ∈ M.carrier",
							BySets(yInS, SInField)))
						product := comm_ring.MulIn.Read(ring).At(em, ym)
						undone := d.Have(
							"h undoes e on y",
							"h * (e * y) = y",
							ByArith(ring, Scaled(y, cancels), hm, em, ym))
						cleared := d.Have(
							"so a power of f brings e · y into S",
							"∃m:num. monoid_pow(M.mul, M.one, f, m) * (e * y) ∈ S",
							Witness(n),
							By(Normalized, hIs, undone, yInS))
						inAway := d.Have(
							"e · y lies in S[1/f]",
							"e * y ∈ «away»",
							By(product, cleared, ring_away.RingAwayMember.At(fieldRing, S, f, d.TermAs[A]("e * y"))))
						d.Show(
							"which lies in its chart",
							BySets(inAway, chartData[2]))
					}))
				moved := c.Have(
					"the power of inv(f) carries the chart of S into the chart of S[1/f]",
					"e * (h * x) ∈ «chart»(«away»)",
					By(
						carries,
						clearing,
						lSubfield,
						chartData[1],
						SInField,
						em,
						ConstantChartMultiplier.Read(M).At(l, S, chartT, em, c.TermAs[A]("h * x"))))
				undone := c.Have(
					"and e undoes h on x",
					"e * (h * x) = x",
					ByArith(ring, Scaled(x, cancels), hm, em, xm))
				c.Show(
					"so x lies in the chart of S[1/f]",
					By(moved, undone))
			})
	}),
})}
