package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitSuppliedExchange — attaching a supplied probe preserves the
// limiting increment of an extension along the identity. On a common large
// set, substituting the attached value for Y expresses the change in the
// increment as a difference of two vanishing probe costs.
var ProbeLimitSuppliedExchange = probeLimitSuppliedExchangeThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitSuppliedExchange",
	Key:  "prop_a8aaa2ec8f7e20a4",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀Y:(D → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∈ U",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_supplied(U, K, ν, p, C, F, f)",
			"probe_limit_extension(U, K, ν, C, E, «identity»)",
			"{i:D | Y(i) = «value»(i)} ∈ U",
		},
		Conclusion: "ultra_equal(U, «after», «before»)",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "carried", Text: "λi:D. λx:(num → num). " +
				"    f(i, cone_assignment_pull(C(i).arity, «identity»(i), x))"},
			{Name: "value", Text: "λi:D. cone_value(K(i), p(i), probe_attach(K(i), E(i), F(i), «carried»(i)))"},
			{Name: "before", Text: "λi:D. cone_value(K(i), p(i), E(i)) - cone_value(K(i), p(i), C(i))"},
			{Name: "after", Text: "λi:D. Y(i) - cone_value(K(i), p(i), probe_attach(K(i), C(i), F(i), f(i)))"},
			{Name: "cost", Text: "λT:(D → cone_context(A)). λi:D. " +
				"    probe_cost(K(i), p(i), T(i), F(i), «carried»(i))"},
			{Name: "base", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), C(i))}"},
			{Name: "joint", Text: "«base» ∩ " +
				"{i:D | probe_on(K(i), ν(i), X(i), I(i), F(i))} ∩ " +
				"{i:D | probe_argument(C(i), X(i), I(i), f(i))} ∩ " +
				"{i:D | Y(i) = «value»(i)}"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C, E *Arrow[D, ConeContext[A]],
			Y *Arrow[D, Real],
			X *Arrow[D, GroupOps[Nat]],
			I *Arrow[D, Prod[Real, Real]],
			F *Arrow[D, ConeProbe[A]],
			f *Arrow2[D, Fun[Nat, Nat], Nat],
			ultra, functional, probe, argument, supplied, extension, value Fact,
		) {
			laws := a.Conjuncts(
				a.Unfolded(ultra, ultrafilter.UltraOnDef),
				"The empty set is not large",
				"Large sets are closed under intersection",
				"Supersets of large sets are large",
				"The filter decides every set")
			upward, intersect := laws[2], laws[1]
			identity := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			context := a.Have(
				"The extension is defined over a context on a large set",
				"probe_limit_context(U, K, ν, C)",
				By(ultra, extension, ProbeLimitExtensionSource.At(U, K, ν, C, E, identity)))
			base := a.Have(
				"The functional and context are valid together",
				"«base» ∈ U",
				By(intersect, functional, a.Unfolded(context, ProbeLimitContextDef)))
			self := a.Have(
				"The identity gives an extension to the original context",
				"«base» ⊆ {i:D | cone_extension(K(i), ν(i), C(i), C(i), «identity»(i))}",
				BySets(
					tensor_functional.TensorFunctionalValuation,
					ultrametric_log_abs.LogAbsField,
					cone_context.ConeExtensionSelf))
			trivial := a.Have(
				"The original context extends itself on a large set",
				"probe_limit_extension(U, K, ν, C, C, «identity»)",
				Simp(Fwd(ProbeLimitExtensionDef)),
				By(upward, base, self))

			supply := a.Unfolded(a.Unfolded(supplied, ProbeLimitSuppliedDef), ProbeLimitCarryDef)
			originalCost := a.Have(
				"The carried reading has vanishing cost in the original context",
				"ultra_equal(U, «cost»(C), λi:D. &0)",
				By(trivial, supply.At(C, identity)))
			extendedCost := a.Have(
				"Its cost also vanishes in the extension",
				"ultra_equal(U, «cost»(E), λi:D. &0)",
				By(extension, supply.At(E, identity)))

			joint := a.Have(
				"Restrict to indices where the reading is valid and Y gives the attached value",
				"«joint» ∈ U",
				By(
					intersect,
					base,
					a.Unfolded(probe, ProbeLimitOnDef),
					a.Unfolded(argument, ProbeLimitArgumentDef),
					value))
			change := a.Have(
				"The extension increment changes by the difference of the carried costs",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"tensor_functional(K(i), ν(i), p(i))",
						"cone_context_on(K(i), ν(i), C(i))",
						"probe_on(K(i), ν(i), X(i), I(i), F(i))",
						"probe_argument(C(i), X(i), I(i), f(i))",
						"Y(i) = «value»(i)",
					},
					Conclusion: "«after»(i) - «before»(i) = «cost»(E, i) - «cost»(C, i)",
				},
				Derive(func(d *Argument) {
					i := d.FixAs[D]("i")
					valid := d.Assume()
					agree := d.Have(
						"The identity pullback preserves f on assignments",
						"∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ «carried»(i, x) = f(i, x)",
						By(cone_context.ConeAssignmentPullIdentity))

					field, original, sensor := K.Apply(i), C.Apply(i), F.Apply(i)
					valuation := d.TermAs[Fun[A, Real]]("ν(i)")
					price := d.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)")
					reading := d.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)")
					carried := d.TermAs[Fun[Fun[Nat, Nat], Nat]]("«carried»(i)")
					sameCost := d.Have(
						"In the original context the carried reading costs exactly what f costs",
						"«cost»(C, i) = probe_cost(K(i), p(i), C(i), F(i), f(i))",
						By(
							valid,
							agree,
							cone_probe.ProbeCostCongruence.At(
								field, valuation, price, X.Apply(i), I.Apply(i), original, sensor, reading, carried)))
					d.Show(
						"Substitute Y and cancel the common seed value",
						ByArith(
							valid,
							sameCost,
							cone_probe.ProbeCostDef.At(field, price, original, sensor, reading),
							cone_probe.ProbeCostDef.At(field, price, E.Apply(i), sensor, carried)))
				}))

			a.Do(Simp(Fwd(UltraEqualDef)))
			a.FixAs[Real]("e")
			positive := a.Have(
				"Half the tolerance is positive",
				"&0 < e / &2",
				ByArith(a.Assume()))
			estimate := a.Have(
				"Two costs smaller in magnitude than half the tolerance control the change",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"«after»(i) - «before»(i) = «cost»(E, i) - «cost»(C, i)",
						"|«cost»(C, i) - &0| < e / &2",
						"|«cost»(E, i) - &0| < e / &2",
					},
					Conclusion: "|«after»(i) - «before»(i)| < e",
				},
				Derive(func(d *Argument) {
					d.FixAs[D]("i")
					d.Show(
						"Add the two error bounds",
						ByArith(d.Assume()))
				}))
			inside := a.Have(
				"Apply the estimate where both bounds and the increment identity hold",
				"«joint» ∩ {i:D | |«cost»(C, i) - &0| < e / &2} ∩ {i:D | |«cost»(E, i) - &0| < e / &2} ⊆ "+
					"{i:D | |«after»(i) - «before»(i)| < e}",
				BySets(estimate, change))
			half := a.TermAs[Real]("e / &2")
			smallOriginal := a.Unfolded(originalCost, UltraEqualDef)
			smallExtended := a.Unfolded(extendedCost, UltraEqualDef)
			a.Show(
				"Intersect the two sets of small costs with the common domain",
				By(upward, intersect, joint, positive, smallOriginal.At(half), smallExtended.At(half), inside))
		}),
})}

// ProbeLimitCostBelowTap bounds the original probe cost by the value gained
// from a tap that supplies the reading. Interchange the tap and attachment
// to bound the excess by the cost in the tapped context, which tends to zero.
var ProbeLimitCostBelowTap = probeLimitCostBelowTapThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitCostBelowTap",
	Key:  "prop_65e8f61c1aef6c01",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f g:(D → (num → num) → num). " +
			"∀b:(D → num → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∈ U",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_supplied(U, K, ν, p, «tap», F, f)",
			"{i:D | b(i) ∈ vec_plane} ∈ U",
		},
		Conclusion: "ultra_below(U, «cost», «gain»)",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "tap", Text: "λi:D. cone_tap(K(i), C(i), g(i), b(i))"},
			{Name: "attached", Text: "λi:D. probe_attach(K(i), C(i), F(i), f(i))"},
			{Name: "lifted", Text: "λi:D. λx:(num → num). " +
				"    g(i, cone_assignment_pull(C(i).arity, «identity»(i), x))"},
			{Name: "carried", Text: "probe_limit_carry(«tap», «identity», f)"},
			{Name: "cost", Text: "λi:D. probe_cost(K(i), p(i), C(i), F(i), f(i))"},
			{Name: "gain", Text: "λi:D. cone_value(K(i), p(i), «tap»(i)) - cone_value(K(i), p(i), C(i))"},
			{Name: "error", Text: "λi:D. probe_cost(K(i), p(i), «tap»(i), F(i), «carried»(i))"},
			{Name: "joint", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), C(i))} ∩ " +
				"{i:D | probe_on(K(i), ν(i), X(i), I(i), F(i))} ∩ " +
				"{i:D | probe_argument(C(i), X(i), I(i), f(i))} ∩ " +
				"{i:D | b(i) ∈ vec_plane}"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			X *Arrow[D, GroupOps[Nat]],
			I *Arrow[D, Prod[Real, Real]],
			F *Arrow[D, ConeProbe[A]],
			f, g *Arrow2[D, Fun[Nat, Nat], Nat],
			b *Arrow2[D, Nat, Real],
			ultra, functionals, context, probe, argument, supplied, sites Fact,
		) {
			laws := a.Conjuncts(
				a.Unfolded(ultra, ultrafilter.UltraOnDef),
				"The empty set is not large",
				"Large sets are closed under intersection",
				"Supersets of large sets are large",
				"The filter decides every set")
			upward, intersect := laws[2], laws[1]
			joint := a.Have(
				"The functional, context, probe, reading and tap site are valid together",
				"«joint» ∈ U",
				By(
					intersect,
					functionals,
					a.Unfolded(context, ProbeLimitContextDef),
					a.Unfolded(probe, ProbeLimitOnDef),
					a.Unfolded(argument, ProbeLimitArgumentDef),
					sites))

			tapped := a.Have(
				"The tap preserves the context over the field of the functional",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"tensor_functional(K(i), ν(i), p(i))",
						"cone_context_on(K(i), ν(i), C(i))",
						"b(i) ∈ vec_plane",
					},
					Conclusion: "field_on(K(i)) ∧ cone_context_on(K(i), ν(i), «tap»(i))",
				},
				Derive(func(d *Argument) {
					i := d.FixAs[D]("i")
					field, valuation := K.Apply(i), d.TermAs[Fun[A, Real]]("ν(i)")
					d.Show(
						"The valuation supplies the field laws needed for the tap",
						By(
							d.Assume(),
							tensor_functional.TensorFunctionalValuation.At(
								field, valuation, d.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)")),
							ultrametric_log_abs.LogAbsField.At(field, valuation),
							cone_tap.ConeTapStructure.At(
								field,
								valuation,
								C.Apply(i),
								d.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(i)"),
								d.TermAs[Fun[Nat, Real]]("b(i)"))))
				}))
			self := a.Have(
				"The identity extends each tapped context to itself",
				"«joint» ⊆ {i:D | cone_extension(K(i), ν(i), «tap»(i), «tap»(i), «identity»(i))}",
				BySets(tapped, cone_context.ConeExtensionSelf))
			extension := a.Have(
				"The identity extension holds on a large set",
				"probe_limit_extension(U, K, ν, «tap», «tap», «identity»)",
				Simp(Fwd(ProbeLimitExtensionDef)),
				By(upward, joint, self))
			supply := a.Unfolded(supplied, ProbeLimitSuppliedDef)
			zero := a.Have(
				"The carried reading has vanishing cost in the tapped context",
				"ultra_equal(U, «error», λi:D. &0)",
				By(
					extension,
					supply.At(a.TermAs[Fun[D, ConeContext[A]]]("«tap»"), a.TermAs[Fun2[D, Nat, Nat]]("«identity»"))))

			bound := a.Have(
				"The original cost is at most the gain of the tap plus the remaining cost",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"tensor_functional(K(i), ν(i), p(i))",
						"cone_context_on(K(i), ν(i), C(i))",
						"b(i) ∈ vec_plane",
						"probe_on(K(i), ν(i), X(i), I(i), F(i))",
						"probe_argument(C(i), X(i), I(i), f(i))",
					},
					Conclusion: "«cost»(i) ≤ «gain»(i) + «error»(i)",
				},
				Derive(func(d *Argument) {
					i := d.FixAs[D]("i")
					valid := d.Assume()
					tap := d.TermAs[ConeContext[A]]("«tap»(i)")
					agree := d.Have(
						"The identity preserves the reading on tapped assignments",
						"∀x:(num → num). x ∈ cone_assignments(«tap»(i)) ⇒ «carried»(i, x) = f(i, x)",
						Simp(Fwd(ProbeLimitCarryDef)),
						Derive(func(r *Argument) {
							x := r.FixAs[Fun[Nat, Nat]]("x")
							r.Show(
								"Pulling back fixes the assignment",
								By(Normalized, r.Assume(), cone_context.ConeAssignmentPullIdentity.At(tap, x)))
						}))
					sameCost := d.Have(
						"The remaining cost can be computed with f itself",
						"«error»(i) = probe_cost(K(i), p(i), «tap»(i), F(i), f(i))",
						By(valid, tapped.At(i), agree, cone_probe.ProbeArgumentTap, cone_probe.ProbeCostCongruence))

					field, original, sensor := K.Apply(i), C.Apply(i), F.Apply(i)
					valuation := d.TermAs[Fun[A, Real]]("ν(i)")
					price := d.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)")
					reading := d.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)")
					site := d.TermAs[Fun[Nat, Real]]("b(i)")
					attached := d.TermAs[ConeContext[A]]("«attached»(i)")
					validAttachment := d.Have(
						"Attaching the probe gives a context by extension",
						"cone_context_on(K(i), ν(i), «attached»(i))",
						By(
							valid,
							tensor_functional.TensorFunctionalValuation.At(field, valuation, price),
							cone_probe.ProbeAttachExtension.At(
								field, valuation, X.Apply(i), I.Apply(i), original, sensor, reading),
							cone_context.ConeExtensionDef.At(
								field, valuation, original, attached, d.TermAs[Fun[Nat, Nat]]("«identity»(i)"))))
					monotone := d.Have(
						"Tap after attachment and interchange the operations",
						"cone_value(K(i), p(i), «attached»(i)) ≤ "+
							"cone_value(K(i), p(i), probe_attach(K(i), «tap»(i), F(i), f(i)))",
						By(
							valid,
							validAttachment,
							cone_tap.ConeTapMonotone.At(
								field, valuation, price, attached, d.TermAs[Fun[Fun[Nat, Nat], Nat]]("«lifted»(i)"), site),
							cone_probe.ProbeAttachTapSwap.At(
								field,
								valuation,
								price,
								X.Apply(i),
								I.Apply(i),
								original,
								sensor,
								reading,
								d.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(i)"),
								site)))
					d.Show(
						"Subtract the two base values and cancel the common seed value",
						ByArith(
							monotone,
							sameCost,
							cone_probe.ProbeCostDef.At(field, price, original, sensor, reading),
							cone_probe.ProbeCostDef.At(field, price, tap, sensor, reading)))
				}))

			a.Do(Simp(Fwd(UltraBelowDef)))
			e := a.FixAs[Real]("e")
			positive := a.Assume()
			estimate := a.Have(
				"A remaining cost smaller in magnitude than the tolerance suffices",
				"∀i:D. «cost»(i) ≤ «gain»(i) + «error»(i) ∧ |«error»(i) - &0| < e ⇒ «cost»(i) < «gain»(i) + e",
				Derive(func(d *Argument) {
					d.FixAs[D]("i")
					d.Show(
						"Use the upper bound from the absolute value",
						ByArith(d.Assume()))
				}))
			inside := a.Have(
				"Apply the estimate where the comparison and the error bound hold together",
				"«joint» ∩ {i:D | |«error»(i) - &0| < e} ⊆ {i:D | «cost»(i) < «gain»(i) + e}",
				BySets(bound, estimate))
			small := a.Unfolded(zero, UltraEqualDef)
			a.Show(
				"The comparison holds within every positive tolerance on a large set",
				By(upward, intersect, joint, positive, small.At(e), inside))
		}),
})}
