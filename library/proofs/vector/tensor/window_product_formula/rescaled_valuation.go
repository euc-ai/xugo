// rescaled_valuation.go — the rescaled valuation of a scalar of a rescaled
// limit system is well defined, and that of the constant one is zero.

package window_product_formula

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// RescaledScalarUnique — a scalar of a rescaled system has one rescaled
// valuation, when the outer filter is an ultrafilter and so is the inner
// filter at almost every rescaling index b. A rescaled valuation k of c is
// the limit along the outer ultrafilter of b · κ(b), where at almost every b
// the sequence c(b, ·) is a scalar of Z(b) of valuation κ(b). Given k with κ
// and k' with κ', the valuations κ(b) and κ'(b) agree at almost every b: each
// is the valuation of c(b, i) at almost every inner index i, and two large
// sets of an ultrafilter meet. So b · κ(b) has the class of both constants k
// and k', and a sequence has at most one constant class.
var RescaledScalarUnique = rescaledScalarUniqueThm{family.Add(registry.ProofEntry{
	Name: "RescaledScalarUnique",
	Key:  "prop_deda79d022a183b9",
	Build: family.Sections(Statement{
		Binders: "∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀c:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀k k':real.",
		Hypotheses: []string{
			"ultra_on(V)",
			"{b:num | ultra_on(Z(b).filter)} ∈ V",
			"rescaled_scalar(V, Z, c, k)",
			"rescaled_scalar(V, Z, c, k')",
		},
		Conclusion: "k = k'",
		Abbrev: Abbrev{
			{Name: "scalars", Text: "λκ:(num → real). {b:num | window_scalar(Z(b), λn:D. c((b, n)), κ(b))}"},
			{Name: "valued", Text: "λb:num. λs:real. " +
				"    {i:D | " +
				"        c((b, i)) ∈ window_field(Z(b), i).carrier ∧ " +
				"        c((b, i)) ≠ window_field(Z(b), i).zero ∧ " +
				"        window_valuation(Z(b), i, c((b, i))) = -s}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		meet := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). ∀A B:set(D).",
			Hypotheses: []string{
				"ultra_on(U)",
				"A ∈ U",
				"B ∈ U",
			},
			Conclusion: "∃i:D. i ∈ A ∧ i ∈ B",
		}, func(a *Argument, U *Expr[Set[Set[D]]], A, B *Expr[Set[D]], ultra, inA, inB Fact) {
			both := a.Have(
				"the meet of two large sets is large",
				"A ∩ B ∈ U",
				By(ultra, inA, inB, ultrafilter.UltraOnDef))
			nonempty := a.Have(
				"so it is not empty",
				"A ∩ B ≠ ∅",
				By(ultra, both, ultrafilter.UltraOnDef))
			a.Show(
				"and a member of it lies in both",
				By(nonempty, set_basic.MemberNotEmpty, set_basic.InInter))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[D]],
			c *Arrow[Prod[Nat, D], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			k, kPrime *Expr[Real],
			ultra, innerUltra, first, second Fact,
		) {
			_, firstValuations := a.UnpackAs[Fun[Nat, Real]](
				a.Unfolded(first, tensor_window.RescaledScalarDef), "κ")
			firstParts := a.Conjuncts(
				firstValuations,
				"at almost every b, c(b, ·) is a scalar of Z(b) of valuation κ(b)",
				"and b · κ(b) tends to k along V")
			firstScalars, firstLimit := firstParts[0], firstParts[1]
			_, secondValuations := a.UnpackAs[Fun[Nat, Real]](
				a.Unfolded(second, tensor_window.RescaledScalarDef), "κ'")
			secondParts := a.Conjuncts(
				secondValuations,
				"at almost every b, c(b, ·) is a scalar of Z(b) of valuation κ'(b)",
				"and b · κ'(b) tends to k' along V")
			secondScalars, secondLimit := secondParts[0], secondParts[1]
			agree := a.Have(
				"at an index b whose inner filter is an ultrafilter, "+
					"c(b, ·) is a scalar of Z(b) of one valuation only",
				Statement{
					Binders: "∀b:num.",
					Hypotheses: []string{
						"ultra_on(Z(b).filter)",
						"window_scalar(Z(b), λn:D. c((b, n)), κ(b))",
						"window_scalar(Z(b), λn:D. c((b, n)), κ'(b))",
					},
					Conclusion: "κ(b) = κ'(b)",
				},
				Derive(func(d *Argument) {
					d.FixAs[Nat]("b")
					atIndex := d.Conjuncts(
						d.Assume(),
						"the inner filter at b is an ultrafilter",
						"c(b, ·) is a scalar of Z(b) of valuation κ(b)",
						"and of valuation κ'(b)")
					innerAt, scalarAt, scalarAtPrime := atIndex[0], atIndex[1], atIndex[2]
					firstValues := d.Have(
						"at almost every inner index i, c(b, i) is a nonzero "+
							"scalar of the field of the index whose valuation is κ(b)",
						"«valued»(b, κ(b)) ∈ Z(b).filter",
						By(scalarAt, tensor_window.WindowScalarDef, tensor_window.WindowMultiplierDef))
					secondValues := d.Have(
						"and at almost every inner index one whose valuation is κ'(b)",
						"«valued»(b, κ'(b)) ∈ Z(b).filter",
						By(scalarAtPrime, tensor_window.WindowScalarDef, tensor_window.WindowMultiplierDef))
					_, values := d.Obtain(
						"two large sets of an ultrafilter meet, so at some inner index c(b, i) has both valuations",
						"∃i:D. "+
							"    window_valuation(Z(b), i, c((b, i))) = -κ(b) ∧ window_valuation(Z(b), i, c((b, i))) = -κ'(b)",
						By(
							innerAt,
							firstValues,
							secondValues,
							At(
								meet,
								d.TermAs[Set[Set[D]]]("Z(b).filter"),
								d.TermAs[Set[D]]("«valued»(b, κ(b))"),
								d.TermAs[Set[D]]("«valued»(b, κ'(b))"))))
					d.Show(
						"so κ(b) is κ'(b)",
						ByArith(values))
				}))
			together := a.Have(
				"at almost every b the inner filter is an ultrafilter "+
					"and c(b, ·) is a scalar of Z(b) of both valuations",
				"{b:num | ultra_on(Z(b).filter)} ∩ «scalars»(κ) ∩ «scalars»(κ') ∈ V",
				By(ultra, innerUltra, firstScalars, secondScalars, ultrafilter.UltraOnDef))
			there := a.Have(
				"and there the two rescaled sequences agree",
				"{b:num | ultra_on(Z(b).filter)} ∩ «scalars»(κ) ∩ «scalars»(κ') ⊆ {b:num | &b * κ(b) = &b * κ'(b)}",
				BySets(agree))
			agreeLarge := a.Have(
				"so b · κ(b) is b · κ'(b) at almost every b",
				"{b:num | &b * κ(b) = &b * κ'(b)} ∈ V",
				By(ultra, together, there, ultrafilter.UltraOnDef))
			firstSequence := a.TermAs[Fun[Nat, Real]]("λb:num. &b * κ(b)")
			secondSequence := a.TermAs[Fun[Nat, Real]]("λb:num. &b * κ'(b)")
			otherLimit := a.Have(
				"hence b · κ(b) tends to k' along V too",
				"ultra_equal(V, λb:num. &b * κ(b), λb:num. k')",
				By(
					ultra,
					agreeLarge,
					secondLimit,
					probe_limit.UltraEqualTransfer.At(
						V,
						firstSequence,
						secondSequence,
						a.TermAs[Fun[Nat, Real]]("λb:num. k'"))))
			a.Show(
				"and a sequence has at most one constant class",
				By(ultra, firstLimit, otherLimit, At(probe_limit.UltraLimitUnique, V, firstSequence, k, kPrime)))
		})
	}),
})}

// RescaledValuationOne — the rescaled valuation of the constant one in a
// rescaled limit system is zero. The constant one lies in every valuation
// ring above p with the value zero, so at almost every index of the system
// it lies in the place of the index with the value zero, and
// momentum_profile.RescaledConstantValuation makes the constant one a scalar
// of rescaled valuation κ · 0 = 0 at the scale κ of the system, the limit
// along V of the bounded sequence b · t(b). The rescaled valuation of one is
// the chosen rescaled valuation of that scalar, and a scalar has one rescaled
// valuation.
var RescaledValuationOne = rescaledValuationOneThm{family.Add(registry.ProofEntry{
	Name: "RescaledValuationOne",
	Key:  "prop_4a0d741fbc8d903a",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
		},
		Conclusion: "rescaled_valuation(V, Z, complex_of_real(&1)) = &0",
		Abbrev: Abbrev{
			{Name: "one", Text: "λz:prod(num, D). " +
				"    window_constant(rescaled_system(V, Z), z, complex_of_real(&1))"},
			{Name: "placed", Text: "{z:prod(num, D) | " +
				"    algebraic_valuation_ring(p, window_place(p, rescaled_system(V, Z).point(z))) ∧ " +
				"    (∀K:field_ops(complex). " +
				"        nf_host(K) ⇒ " +
				"        place_ideal(window_place(p, rescaled_system(V, Z).point(z))) ∩ nf_integers(K).carrier = " +
				"        fst(rescaled_system(V, Z).point(z)) ∩ K.carrier)}"},
			{Name: "unit", Text: "{z:prod(num, D) | " +
				"    complex_of_real(&1) ∈ window_place(p, rescaled_system(V, Z).point(z)) ∧ " +
				"    place_value(p, window_place(p, rescaled_system(V, Z).point(z)), complex_of_real(&1)) = &0}"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		system Fact,
	) {
		zero := a.TermAs[Real]("&0")
		complexOne := a.TermAs[Complex]("complex_of_real(&1)")
		sequence := a.TermAs[Fun[Nat, Real]]("λb:num. &b * t(b)")
		parts := a.Conjuncts(
			a.Unfolded(system, tensor_window.RescaledLimitSystemDef),
			"the outer filter is an ultrafilter",
			"it holds every tail of the integers",
			"almost every inner system is a local limit system",
			"and the rescaled sequence is bounded")
		ultra, localSystems, boundedAbove := parts[0], parts[2], parts[3]
		M, bounded := a.UnpackAs[Real](boundedAbove, "M")
		between := a.Have(
			"at an index whose system is a local limit system the rescaled sequence lies between 0 and M",
			"∀b:num. local_limit_system(H, p, t(b), Z(b)) ⇒ &0 ≤ &b * t(b) ∧ &b * t(b) ≤ M",
			Derive(func(d *Argument) {
				index := d.FixAs[Nat]()
				local := d.Assume()
				positive := d.Have(
					"the scale of a local limit system is positive",
					"&0 < t(b)",
					By(local, tensor_window.LocalLimitSystemDef))
				d.Show(
					"so b · t(b) lies between 0 and the bound",
					ByArith(bounded.At(index), positive))
			}))
		inBand := a.Have(
			"so the indices of local limit systems lie among those where the sequence is between 0 and M",
			"{b:num | local_limit_system(H, p, t(b), Z(b))} ⊆ {b:num | &0 ≤ &b * t(b) ∧ &b * t(b) ≤ M}",
			BySets(between))
		bandLarge := a.Have(
			"and the latter are large",
			"{b:num | &0 ≤ &b * t(b) ∧ &b * t(b) ≤ M} ∈ V",
			By(ultra, localSystems, inBand, ultrafilter.UltraOnDef))
		κ, limit := a.UnpackAs[Real](
			GroupPremises(ultra, bandLarge, probe_limit.UltraClassBounded.At(V, sequence, zero, M)), "κ")
		limitParts := a.Conjuncts(
			limit,
			"the limit κ of b · t(b) along V is at least 0",
			"and at most M",
			"and b · t(b) has the class of the constant κ")
		scaleLimit := limitParts[2]
		scale := a.Have(
			"so the system has the scale κ",
			"rescaled_scale(V, t, κ)",
			By(scaleLimit, tensor_window.RescaledScaleDef))
		placedLarge := a.Have(
			"at almost every index the place is a valuation "+
				"ring above p cutting each number field in its prime",
			"«placed» ∈ rescaled_system(V, Z).filter",
			By(system, tensor_window.RescaledSystemPlace.At(H, p, t, V, Z)))
		ultraSystem := a.Have(
			"the filter of the system is an ultrafilter",
			"ultra_on(rescaled_system(V, Z).filter)",
			By(
				system,
				tensor_window.RescaledSystemOn,
				tensor_window.WindowSystemLimit,
				probe_limit.ProbeLimitSystemDef))
		unitValue := a.Have(
			"one lies in every valuation ring above p with the value zero",
			Statement{
				Binders:    "∀O:set(complex).",
				Hypotheses: []string{"algebraic_valuation_ring(p, O)"},
				Conclusion: "complex_of_real(&1) ∈ O ∧ place_value(p, O, complex_of_real(&1)) = &0",
			},
			Derive(func(d *Argument) {
				O := d.FixAs[Set[Complex]]()
				ring := d.Assume()
				power := d.Simplified(
					GroupPremises(ring, valuation_tilt.AlgebraicValuationPrimePower.At(p, O, d.TermAs[Nat]("0"))),
					Fwd(real_pow.PowExpZeroClause))
				d.Show(
					"the zeroth power of p is one, with the value 0 · log p",
					ByArith(power))
			}))
		placedUnit := a.Have(
			"so at every placed index one lies in the place with the value zero",
			"«placed» ⊆ «unit»",
			BySets(unitValue))
		unitLarge := a.Have(
			"and those indices are large",
			"«unit» ∈ rescaled_system(V, Z).filter",
			By(ultraSystem, placedLarge, placedUnit, ultrafilter.UltraOnDef))
		nonzero := a.Have(
			"one is not zero",
			"complex_of_real(&1) ≠ &0",
			ByArith())
		scaled := a.Have(
			"so the constant one is a scalar of rescaled valuation κ · 0",
			"rescaled_scalar(V, Z, «one», κ * &0)",
			By(
				system,
				scale,
				nonzero,
				unitLarge,
				momentum_profile.RescaledConstantValuation.At(H, p, t, V, Z, κ, zero, complexOne)))
		vanishes := a.Have(
			"which is zero",
			"κ * &0 = &0",
			ByArith())
		scalarZero := a.Simplified(scaled, Fwd(vanishes))
		chosen := a.Have(
			"the chosen value is a rescaled valuation of the constant one",
			"rescaled_scalar(V, Z, «one», εk:real. rescaled_scalar(V, Z, «one», k))",
			By(HilbertDenoted, scalarZero))
		innerWithin := a.Have(
			"the inner filter of a local limit system is an ultrafilter",
			"{b:num | local_limit_system(H, p, t(b), Z(b))} ⊆ {b:num | ultra_on(Z(b).filter)}",
			BySets(tensor_window.LocalLimitSystemDef, tensor_window.WindowSystemOnDef))
		innerUltra := a.Have(
			"so the inner filter is an ultrafilter at almost every b",
			"{b:num | ultra_on(Z(b).filter)} ∈ V",
			By(ultra, localSystems, innerWithin, ultrafilter.UltraOnDef))
		a.Show(
			"the rescaled valuation of one is the chosen value, "+
				"and a scalar has one rescaled valuation, so it is zero",
			Simp(Fwd(RescaledValuationDef)),
			By(
				ultra,
				innerUltra,
				chosen,
				scalarZero,
				At(
					RescaledScalarUnique,
					V, Z,
					a.TermAs[Fun[Prod[Nat, D], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]](
						"«one»"),
					a.TermAs[Real]("εk:real. rescaled_scalar(V, Z, «one», k)"),
					zero)))
	}),
})}
