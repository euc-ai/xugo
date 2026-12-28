// window_probe_order.go — the probes of a window system under its order: a
// tap is a window probe and so is a join of two; supply passes down the order
// of window probes, and a join is supplied exactly where both its parts are.

package tensor_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTapProbeOn — the tap of a window system at a site of the plane is a
// probe of its limit: on the large set where the price is a tensor functional
// and the group a finite abelian group, the tap is a probe.
var WindowTapProbeOn = windowTapProbeOnThm{family.Add(registry.ProofEntry{
	Name: "WindowTapProbeOn",
	Key:  "prop_8224a890b0c1515e",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀A:(num → real).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"A ∈ vec_plane",
		},
		Conclusion: "window_probe_on(S, I, window_tap(S, I, A))",
		Abbrev: Abbrev{
			{Name: "functional", Text: "{i:D | " +
				"    tensor_functional(window_field(S, i), window_valuation(S, i), window_price(S, i))}"},
			{Name: "groups", Text: "{i:D | " +
				"    abelian_group_on(window_group(S, i)) ∧ " +
				"    finite(window_group(S, i).carrier) ∧ " +
				"    power_lift_on(window_field(S, i), " +
				"        window_valuation(S, i), " +
				"        window_group(S, i), " +
				"        S.modulus(i), " +
				"        S.lift(i))}"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		S *Expr[WindowSystem[D]],
		I *Expr[Prod[Real, Real]],
		A *Arrow[Nat, Real],
		system, sector, plane Fact,
	) {
		limit := a.Conjuncts(
			GroupPremises(system, WindowSystemLimit.At(H, p, S)),
			"the filter carries a probe limit of the fields",
			"almost every group is a finite abelian group with a power lift")
		probeLimit, groups := limit[0], limit[1]
		functional := a.Have(
			"the filter is an ultrafilter, and almost every price is a tensor functional",
			"ultra_on(S.filter) ∧ «functional» ∈ S.filter",
			By(probeLimit, probe_limit.ProbeLimitSystemDef))
		tap := a.Have(
			"where the price is a tensor functional and the group finite abelian, the tap is a probe",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"tensor_functional(window_field(S, i), window_valuation(S, i), window_price(S, i))",
					"abelian_group_on(window_group(S, i))",
					"finite(window_group(S, i).carrier)",
				},
				Conclusion: "probe_on(window_field(S, i), " +
					"    window_valuation(S, i), " +
					"    window_group(S, i), " +
					"    I, " +
					"    window_tap(S, I, A, i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				there := b.Assume()
				b.Show(
					"the tap of a finite abelian group across a sector is a probe",
					By(there, sector, plane, cone_probe.ProbeTapOn, WindowTapDef))
			}))
		both := a.Have(
			"both hold on one large set",
			"«functional» ∩ «groups» ∈ S.filter",
			By(functional, groups, ultrafilter.UltraOnDef))
		inside := a.Have(
			"which lies in the set where the tap is a probe",
			"«functional» ∩ «groups» ⊆ "+
				"{i:D | "+
				"    probe_on(window_field(S, i), "+
				"        window_valuation(S, i), "+
				"        window_group(S, i), "+
				"        I, "+
				"        window_tap(S, I, A, i))}",
			BySets(tap))
		large := a.Have(
			"so the tap is a probe on a large set",
			"{i:D | "+
				"    probe_on(window_field(S, i), "+
				"        window_valuation(S, i), "+
				"        window_group(S, i), "+
				"        I, "+
				"        window_tap(S, I, A, i))} ∈ "+
				"S.filter",
			By(functional, both, inside, ultrafilter.UltraOnDef))
		a.Show(
			"which makes it a probe of the limit",
			By(large, WindowProbeOnDef, probe_limit.ProbeLimitOnDef))
	}),
})}

// WindowJoinProbeOn — the join of two probes of a window system is a probe of
// it: on the large set where the price is a tensor functional and both are
// probes, their join is one.
var WindowJoinProbeOn = windowJoinProbeOnThm{family.Add(registry.ProofEntry{
	Name: "WindowJoinProbeOn",
	Key:  "prop_3780f389d4f954fc",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀F G:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"window_probe_on(S, I, F)",
			"window_probe_on(S, I, G)",
		},
		Conclusion: "window_probe_on(S, I, window_join(S, F, G))",
		Abbrev: Abbrev{
			{Name: "functional", Text: "{i:D | " +
				"    tensor_functional(window_field(S, i), window_valuation(S, i), window_price(S, i))}"},
			{Name: "onF", Text: "{i:D | " +
				"    probe_on(window_field(S, i), window_valuation(S, i), window_group(S, i), I, F(i))}"},
			{Name: "onG", Text: "{i:D | " +
				"    probe_on(window_field(S, i), window_valuation(S, i), window_group(S, i), I, G(i))}"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		S *Expr[WindowSystem[D]],
		I *Expr[Prod[Real, Real]],
		F, G *Arrow[D, ConeProbe[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		system, onF, onG Fact,
	) {
		limit := a.Conjuncts(
			GroupPremises(system, WindowSystemLimit.At(H, p, S)),
			"the filter carries a probe limit of the fields",
			"almost every group is a finite abelian group with a power lift")
		functional := a.Have(
			"the filter is an ultrafilter, and almost every price is a tensor functional",
			"ultra_on(S.filter) ∧ «functional» ∈ S.filter",
			By(limit[0], probe_limit.ProbeLimitSystemDef))
		largeF := a.Unfolded(a.Unfolded(onF, WindowProbeOnDef), probe_limit.ProbeLimitOnDef)
		largeG := a.Unfolded(a.Unfolded(onG, WindowProbeOnDef), probe_limit.ProbeLimitOnDef)
		join := a.Have(
			"where the price is a tensor functional and F and G are probes, so is their join",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"tensor_functional(window_field(S, i), window_valuation(S, i), window_price(S, i))",
					"probe_on(window_field(S, i), window_valuation(S, i), window_group(S, i), I, F(i))",
					"probe_on(window_field(S, i), window_valuation(S, i), window_group(S, i), I, G(i))",
				},
				Conclusion: "probe_on(window_field(S, i), " +
					"    window_valuation(S, i), " +
					"    window_group(S, i), " +
					"    I, " +
					"    window_join(S, F, G, i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				there := b.Assume()
				b.Show(
					"the join of two probes is a probe",
					By(there, probe_lattice.ProbeJoinOn, WindowJoinDef))
			}))
		all := a.Have(
			"the three hold on one large set",
			"«functional» ∩ «onF» ∩ «onG» ∈ S.filter",
			By(functional, largeF, largeG, ultrafilter.UltraOnDef))
		inside := a.Have(
			"which lies in the set where the join is a probe",
			"«functional» ∩ «onF» ∩ «onG» ⊆ "+
				"{i:D | "+
				"    probe_on(window_field(S, i), "+
				"        window_valuation(S, i), "+
				"        window_group(S, i), "+
				"        I, "+
				"        window_join(S, F, G, i))}",
			BySets(join))
		large := a.Have(
			"so the join is a probe on a large set",
			"{i:D | "+
				"    probe_on(window_field(S, i), "+
				"        window_valuation(S, i), "+
				"        window_group(S, i), "+
				"        I, "+
				"        window_join(S, F, G, i))} ∈ "+
				"S.filter",
			By(functional, all, inside, ultrafilter.UltraOnDef))
		a.Show(
			"which makes it a probe of the limit",
			By(large, WindowProbeOnDef, probe_limit.ProbeLimitOnDef))
	}),
})}

// WindowOrderSupplied — supply passes down the order of the probes of a window
// system: a probe below one the context supplies on a value is supplied on it.
// Read in the limit of the fields, this is the order of probes of a probe limit.
var WindowOrderSupplied = windowOrderSuppliedThm{family.Add(registry.ProofEntry{
	Name: "WindowOrderSupplied",
	Key:  "prop_42395f2ee1fb472d",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀x:(D → (num → num) → num). " +
			"∀F G:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"window_context(S, C)",
			"window_value(S, C, I, x)",
			"window_probe_on(S, I, F)",
			"window_probe_on(S, I, G)",
			"window_below(S, G, F)",
			"window_supplied(S, C, F, x)",
		},
		Conclusion: "window_supplied(S, C, G, x)",
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		S *Expr[WindowSystem[D]],
		C *Arrow[D, ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		I *Expr[Prod[Real, Real]],
		x *Arrow2[D, Fun[Nat, Nat], Nat],
		F, G *Arrow[D, ConeProbe[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		system, context, value, onF, onG, below, supplied Fact,
	) {
		limitContext := a.Unfolded(context, WindowContextDef)
		limitValue := a.Unfolded(value, WindowValueDef)
		limitF := a.Unfolded(onF, WindowProbeOnDef)
		limitG := a.Unfolded(onG, WindowProbeOnDef)
		limitBelow := a.Unfolded(below, WindowBelowDef)
		limitSupplied := a.Unfolded(supplied, WindowSuppliedDef)
		a.Show(
			"in the probe limit of the fields a probe below a supplied one is supplied",
			Unfold(WindowSuppliedDef),
			By(
				system,
				WindowSystemLimit,
				limitContext,
				limitValue,
				limitF,
				limitG,
				limitBelow,
				limitSupplied,
				probe_limit.ProbeLimitOrderSupply))
	}),
})}

// WindowJoinSupplied — the join of two probes of a window system is supplied on
// a value exactly where both are: the join of probes of a probe limit.
var WindowJoinSupplied = windowJoinSuppliedThm{family.Add(registry.ProofEntry{
	Name: "WindowJoinSupplied",
	Key:  "prop_c69ecf2e57665478",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀x:(D → (num → num) → num). " +
			"∀F G:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"window_context(S, C)",
			"window_value(S, C, I, x)",
			"window_probe_on(S, I, F)",
			"window_probe_on(S, I, G)",
		},
		Conclusion: "window_supplied(S, C, window_join(S, F, G), x) ⇔ " +
			"window_supplied(S, C, F, x) ∧ window_supplied(S, C, G, x)",
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		S *Expr[WindowSystem[D]],
		C *Arrow[D, ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		I *Expr[Prod[Real, Real]],
		x *Arrow2[D, Fun[Nat, Nat], Nat],
		F, G *Arrow[D, ConeProbe[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		system, context, value, onF, onG Fact,
	) {
		limitContext := a.Unfolded(context, WindowContextDef)
		limitValue := a.Unfolded(value, WindowValueDef)
		limitF := a.Unfolded(onF, WindowProbeOnDef)
		limitG := a.Unfolded(onG, WindowProbeOnDef)
		a.Show(
			"in the probe limit of the fields a join is supplied exactly where both parts are",
			Unfold(WindowSuppliedDef),
			Unfold(WindowJoinDef),
			By(
				system,
				WindowSystemLimit,
				limitContext,
				limitValue,
				limitF,
				limitG,
				probe_limit.ProbeLimitJoinSupply))
	}),
})}
