package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitTapDeterminedCost — tapping a value determined by a supplied
// reading adds at most zero in the limit. On the identity extension the
// reading still determines the value, and its cost tends to zero.
var ProbeLimitTapDeterminedCost = probeLimitTapDeterminedCostThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapDeterminedCost",
	Key:  "prop_d5e55c89aa749ca6",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀f g:(D → (num → num) → num). " +
			"∀b:(D → num → real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «data»(i)} ∈ U",
			"probe_limit_argument(U, C, X, I, f)",
			"{i:D | «determines»(i, f(i))} ∈ U",
			"probe_limit_supplied(U, K, ν, p, C, «tap», f)",
		},
		Conclusion: "ultra_below(U, «gain», λi:D. &0)",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "carried", Text: "probe_limit_carry(C, «identity», f)"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), I(i), b(i))"},
			{Name: "cost", Text: "λi:D. probe_cost(K(i), p(i), C(i), «tap»(i), «carried»(i))"},
			{Name: "gain", Text: "λi:D. " +
				"    cone_value(K(i), p(i), cone_tap(K(i), C(i), g(i), b(i))) - cone_value(K(i), p(i), C(i))"},
			{Name: "data", Text: "λi:D. " +
				"    abelian_group_on(X(i)) ∧ finite(X(i).carrier) ∧ fst(I(i)) < snd(I(i)) ∧ b(i) ∈ vec_plane"},
			{Name: "valid", Text: "λi:D. probe_argument(C(i), X(i), I(i), «carried»(i))"},
			{Name: "determines", Text: "λi:D. λh:((num → num) → num). ∀x y:(num → num). " +
				"    x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ∧ h(x) = h(y) ⇒ g(i, x) = g(i, y)"},
			{Name: "base", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), C(i))}"},
			{Name: "joint", Text: "«base» ∩ " +
				"{i:D | «data»(i)} ∩ " +
				"{i:D | «valid»(i)} ∩ " +
				"{i:D | «determines»(i, f(i))}"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		X *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		f, g *Arrow2[D, Fun[Nat, Nat], Nat],
		b *Arrow2[D, Nat, Real],
		system, context, data, argument, determines, supplied Fact,
	) {
		limit := a.Conjuncts(
			a.Unfolded(system, ProbeLimitSystemDef),
			"The filter is an ultrafilter",
			"A sequence tends to infinity along it",
			"The tensor functionals are valid on a large set")
		laws := a.Conjuncts(
			a.Unfolded(limit[0], ultrafilter.UltraOnDef),
			"The empty set is not large",
			"Large sets are closed under intersection",
			"Supersets of large sets are large",
			"The filter decides every set")
		ultra, functionals := limit[0], limit[2]
		upward, intersect := laws[2], laws[1]
		base := a.Have(
			"The context and functional are valid together",
			"«base» ∈ U",
			By(intersect, functionals, a.Unfolded(context, ProbeLimitContextDef)))
		self := a.Have(
			"The identity extends each valid context over its field",
			"«base» ⊆ {i:D | cone_extension(K(i), ν(i), C(i), C(i), «identity»(i))}",
			BySets(
				tensor_functional.TensorFunctionalValuation,
				ultrametric_log_abs.LogAbsField,
				cone_context.ConeExtensionSelf))
		extension := a.Have(
			"The original contexts give a limit extension",
			"probe_limit_extension(U, K, ν, C, C, «identity»)",
			Simp(Fwd(ProbeLimitExtensionDef)),
			By(upward, base, self))

		identity := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
		valid := a.Have(
			"The argument carried by the identity is valid on a large set",
			"{i:D | «valid»(i)} ∈ U",
			Simp(Rev(ProbeLimitArgumentDef)),
			By(ultra, extension, argument, ProbeLimitArgumentCarry.At(U, K, ν, C, C, identity, X, I, f)))
		joint := a.Have(
			"All conditions for the comparison hold together",
			"«joint» ∈ U",
			By(intersect, base, data, valid, determines))
		fibres := a.Have(
			"Pulling assignments back by the identity preserves determination of g",
			"∀i:D. («determines»(i, f(i))) ⇒ «determines»(i, «carried»(i))",
			Derive(func(d *Argument) {
				d.FixAs[D]("i")
				determined := d.Assume()
				d.Do(Simp(Fwd(ProbeLimitCarryDef)))
				x, y := d.FixAs[Fun[Nat, Nat]]("x"), d.FixAs[Fun[Nat, Nat]]("y")
				pair := d.Conjuncts(
					d.Assume(),
					"x is an assignment",
					"y is an assignment",
					"The pulled assignments agree under f")
				same := d.Simplified(pair[2], Fwd(cone_context.ConeAssignmentPullIdentity))
				d.Show(
					"Apply determination to the original assignments",
					By(pair[0], pair[1], same, determined.At(x, y)))
			}))
		bound := a.Have(
			"The increase in value is bounded by the cost of the carried reading",
			"«joint» ⊆ {i:D | «gain»(i) ≤ «cost»(i)}",
			Derive(func(d *Argument) {
				d.Do(Simp(Fwd(set_basic.SubsetDef), Fwd(set_basic.InInter)))
				i := d.FixAs[D]("i")
				d.Show(
					"Use the pointwise comparison for the carried argument",
					BySets(
						fibres.At(i),
						probe_lattice.ProbeTapDeterminedCost.At(
							K.Apply(i),
							d.TermAs[Fun[A, Real]]("ν(i)"),
							d.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							X.Apply(i), I.Apply(i), C.Apply(i),
							d.TermAs[Fun[Fun[Nat, Nat], Nat]]("«carried»(i)"),
							d.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(i)"),
							d.TermAs[Fun[Nat, Real]]("b(i)"))))
			}))

		supply := a.Unfolded(supplied, ProbeLimitSuppliedDef)
		zero := a.Have(
			"The cost tends to zero in the identity extension",
			"ultra_equal(U, «cost», λi:D. &0)",
			By(extension, supply.At(C, identity)))
		a.Do(Simp(Fwd(UltraBelowDef)))
		e := a.FixAs[Real]("e")
		positive := a.Assume()
		small := a.Unfolded(zero, UltraEqualDef)
		estimate := a.Have(
			"A small cost bounds the increase by the same tolerance",
			"∀i:D. «gain»(i) ≤ «cost»(i) ∧ |«cost»(i) - &0| < e ⇒ «gain»(i) < &0 + e",
			Derive(func(d *Argument) {
				d.FixAs[D]("i")
				d.Show(
					"Use the upper bound from the absolute value",
					ByArith(d.Assume()))
			}))
		inside := a.Have(
			"The estimate holds wherever the comparison and the cost bound both hold",
			"«joint» ∩ {i:D | |«cost»(i) - &0| < e} ⊆ {i:D | «gain»(i) < &0 + e}",
			BySets(bound, estimate))
		a.Show(
			"Intersect the two large sets at this tolerance",
			By(upward, intersect, joint, positive, small.At(e), inside))
	}),
})}
