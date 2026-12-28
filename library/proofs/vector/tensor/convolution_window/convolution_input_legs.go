package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

// InputLegs — the input list of a block has conv_leg_count legs,
// and the middle leg of its query i, the power index, sits at the depth of
// the line rem(i, s + 1): each query adds three legs, by induction on the
// length of the list.
var InputLegs = inputLegsThm{family.Add(registry.ProofEntry{
	Name: "InputLegs",
	Key:  "prop_53edf64a6bea43d2",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real.",
		Conclusion: "conv_inputs(S, z, U, I₁, I₂, k, s, g).legs = conv_leg_count(k, s) ∧ " +
			"(∀i:num. " +
			"    i < conv_query_count(k, s) ⇒ " +
			"    conv_inputs(S, z, U, I₁, I₂, k, s, g).site(2 * k + 3 * i + 1) = conv_depth(g, rem(i, s + 1)))",
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U *Arrow2[Nat, D, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g *Expr[Real],
	) {
		prefix := a.Have(
			"Each successive query contributes three legs with the middle leg at its depth",
			"∀a:num. "+
				"    probe_list_attach(window_field(S, z), "+
				"        fresh_context(window_field(S, z), "+
				"            2 * k, "+
				"            λx:num. window_group(S, z).carrier, "+
				"            conv_sector(k, I₁, I₂)), "+
				"        λq:num. "+
				"            power_query(window_field(S, z), "+
				"                window_group(S, z), "+
				"                conv_sector(k, I₁, I₂, div(q, s + 1)), "+
				"                S.lift(z), "+
				"                U(rem(q, s + 1), z), "+
				"                S.modulus(z), "+
				"                depth_site(&0), "+
				"                depth_site(&(rem(q, s + 1) + 1) * g)), "+
				"        λq:num. λx:(num → num). x(div(q, s + 1)), "+
				"        a).legs = "+
				"    2 * k + 3 * a ∧ "+
				"    (∀i:num. "+
				"        i < a ⇒ "+
				"        probe_list_attach(window_field(S, z), "+
				"            fresh_context(window_field(S, z), "+
				"                2 * k, "+
				"                λx:num. window_group(S, z).carrier, "+
				"                conv_sector(k, I₁, I₂)), "+
				"            λq:num. "+
				"                power_query(window_field(S, z), "+
				"                    window_group(S, z), "+
				"                    conv_sector(k, I₁, I₂, div(q, s + 1)), "+
				"                    S.lift(z), "+
				"                    U(rem(q, s + 1), z), "+
				"                    S.modulus(z), "+
				"                    depth_site(&0), "+
				"                    depth_site(&(rem(q, s + 1) + 1) * g)), "+
				"            λq:num. λx:(num → num). x(div(q, s + 1)), "+
				"            a).site(2 * k + 3 * i + 1) = "+
				"        depth_site(&(rem(i, s + 1) + 1) * g))",
			Derive(func(a *Argument) {
				a.Fix()
				a.Induct("a")
				a.Base(
					"Begin with the fresh context",
					func(a *Argument) {
						a.Do(Simp(
							Fwd(probe_lattice.ProbeListAttachDef),
							Fwd(FreshContextDef),
							Fwd(cone_context.ConeArityDef),
							Fwd(cone_context.ConeSectorDef),
							Fwd(cone_context.ConeLegsDef),
							Fwd(cone_context.ConeSiteDef)))
						a.Do(ByArith())
					})
				a.Step(
					"Append one more three leg probe",
					func(a *Argument, previous Fact) {
						a.Do(Simp(
							Fwd(probe_lattice.ProbeListAttachDef),
							Fwd(cone_probe.ProbeAttachDef),
							Fwd(power_query.PowerQueryDef),
							Fwd(cone_probe.ProbeContextDef),
							Fwd(cone_context.ConeArityDef),
							Fwd(cone_context.ConeSectorDef),
							Fwd(cone_context.ConeLegsDef),
							Fwd(cone_context.ConeSiteDef)))
						reduced := a.Simplified(previous, Fwd(power_query.PowerQueryDef))
						before := a.Conjuncts(
							reduced,
							"Count the earlier legs",
							"Locate the earlier middle legs")
						a.Do(SplitConj(Case(
							"Count the legs",
							ByArith(before[0])), Case(
							"Locate the middle legs",
							Derive(func(a *Argument) {
								a.Fix()
								bound := a.Assume()
								a.Do(before[0].Rw())
								a.Cases(a.TermAs[Bool]("i < a"))
								a.When(
									"The earlier probes keep their sites",
									func(a *Argument, position Fact) {
										a.Do(ByArith(position, At(before[1], a.Term("i"))))
									})
								a.Otherwise(
									"Read the new middle leg",
									func(a *Argument, position Fact) {
										a.Do(ByArith(bound, position))
									})
							}))))
					})
			}))
		a.Do(Simp(
			Fwd(ConvInputsDef),
			Fwd(FreshQueriesDef),
			Fwd(ConvLegCountDef),
			Fwd(ConvQueryCountDef),
			Fwd(ConvDepthDef)))
		a.Do(By(At(prefix, a.Term("2 * k * (s + 1)"))))
	}),
})}
