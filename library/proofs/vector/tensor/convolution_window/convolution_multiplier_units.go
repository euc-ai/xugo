package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

// InputArity — the input list of a block has the 2k inputs as
// its variables: the fresh context has 2k, and each input query attached
// to it is a power query, which brings no variable of its own.
var InputArity = inputArityThm{family.Add(registry.ProofEntry{
	Name: "InputArity",
	Key:  "prop_14debdcc1c1ca510",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real.",
		Conclusion: "conv_inputs(S, z, U, I₁, I₂, k, s, g).arity = 2 * k",
		Abbrev: Abbrev{
			{Name: "fresh", Text: "fresh_context(window_field(S, z), " +
				"    2 * k, " +
				"    λx:num. window_group(S, z).carrier, " +
				"    conv_sector(k, I₁, I₂))"},
			{Name: "probe", Text: "λq:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        conv_sector(k, I₁, I₂, div(q, s + 1)), " +
				"        S.lift(z), " +
				"        U(rem(q, s + 1), z), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        depth_site(&(rem(q, s + 1) + 1) * g))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U *Arrow2[Nat, D, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g *Expr[Real],
	) {
		attached := a.Have(
			"The input list is the list of input queries attached to the fresh context",
			"conv_inputs(S, z, U, I₁, I₂, k, s, g) = "+
				"probe_list_attach(window_field(S, z), "+
				"    «fresh», "+
				"    «probe», "+
				"    λq:num. λx:(num → num). x(div(q, s + 1)), "+
				"    2 * k * (s + 1))",
			By(ConvInputsDef, FreshQueriesDef))
		variables := a.Have(
			"Attaching input queries preserves the number of variables",
			"∀n:num. "+
				"    probe_list_attach(window_field(S, z), "+
				"        «fresh», "+
				"        «probe», "+
				"        λq:num. λx:(num → num). x(div(q, s + 1)), "+
				"        n).arity = "+
				"    2 * k",
			Derive(func(a *Argument) {
				a.Fix()
				a.Induct("n")
				a.Base(
					"The fresh context has the 2k inputs as its variables",
					func(a *Argument) {
						a.Do(Simp(
							Fwd(probe_lattice.ProbeListAttachDef),
							Fwd(FreshContextDef),
							Fwd(cone_probe.ProbeAttachDef),
							Fwd(power_query.PowerQueryDef),
							Fwd(cone_probe.ProbeContextDef),
							Fwd(cone_context.ConeArityDef)))
						a.Do(ByArith())
					})
				a.Step(
					"A power query introduces no variable",
					func(a *Argument, previous Fact) {
						a.Do(Simp(
							Fwd(probe_lattice.ProbeListAttachDef),
							Fwd(FreshContextDef),
							Fwd(cone_probe.ProbeAttachDef),
							Fwd(power_query.PowerQueryDef),
							Fwd(cone_probe.ProbeContextDef),
							Fwd(cone_context.ConeArityDef)))
						reduced := a.Simplified(
							previous,
							Fwd(FreshContextDef),
							Fwd(cone_probe.ProbeAttachDef),
							Fwd(power_query.PowerQueryDef),
							Fwd(cone_probe.ProbeContextDef),
							Fwd(cone_context.ConeArityDef))
						a.Do(ByArith(reduced))
					})
			}))
		a.Do(By(attached, At(variables, a.Term("2 * k * (s + 1)"))))
	}),
})}

// MultiplierUnits — the modulus of a block and the lifts of
// the letters of an assignment of its input list are scalars of the window
// field: an assignment of the input list is one of the fresh context, so
// its letters lie in the residue group, which the lifts of the block carry
// into the field with the modulus.
var MultiplierUnits = multiplierUnitsThm{family.Add(registry.ProofEntry{
	Name: "MultiplierUnits",
	Key:  "prop_40eef18b3af10e82",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀e:(num → num).",
		Hypotheses: []string{
			"power_lift_on(window_field(S, z), " +
				"    window_valuation(S, z), " +
				"    window_group(S, z), " +
				"    S.modulus(z), " +
				"    S.lift(z))",
			"e ∈ cone_assignments(«inputs»)",
		},
		Conclusion: "S.modulus(z) ∈ window_field(S, z).carrier ∧ " +
			"(∀i:num. i < 2 * k ⇒ S.lift(z, e(i)) ∈ window_field(S, z).carrier)",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "fresh", Text: "fresh_context(window_field(S, z), " +
				"    2 * k, " +
				"    λx:num. window_group(S, z).carrier, " +
				"    conv_sector(k, I₁, I₂))"},
			{Name: "probe", Text: "λq:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        conv_sector(k, I₁, I₂, div(q, s + 1)), " +
				"        S.lift(z), " +
				"        U(rem(q, s + 1), z), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        depth_site(&(rem(q, s + 1) + 1) * g))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U *Arrow2[Nat, D, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g *Expr[Real],
		e *Arrow[Nat, Nat],
		validLift, word Fact,
	) {
		attached := a.Have(
			"The input list is the list of input queries attached to the fresh context",
			"«inputs» = "+
				"probe_list_attach(window_field(S, z), "+
				"    «fresh», "+
				"    «probe», "+
				"    λq:num. λx:(num → num). x(div(q, s + 1)), "+
				"    2 * k * (s + 1))",
			By(ConvInputsDef, FreshQueriesDef))
		zero := a.Have(
			"An assignment vanishes outside the 2k inputs",
			"∀i:num. ¬(i < 2 * k) ⇒ e(i) = 0",
			Derive(func(a *Argument) {
				a.Fix()
				outside := a.Assume()
				a.Do(By(
					word,
					At(InputArity, S, z, U, I1, I2, k, s, g),
					outside,
					At(cone_context.ConeAssignmentsDef, a.Term("«inputs»")),
					At(
						indexed_functions.IndexedFunctionsInactive,
						a.Term("{i:num | i < «inputs».arity}"),
						a.Term("λi:num. 0"),
						a.Term("«inputs».alphabet"),
						a.Term("i"),
						a.Term("e"))))
			}))
		pull := a.Have(
			"The assignment is its own pullback along the identity of the fresh context",
			"cone_assignment_pull(«fresh».arity, λi:num. i, e) = e",
			Derive(func(a *Argument) {
				a.Do(Simp(
					Fwd(cone_context.ConeAssignmentPullDef),
					Fwd(FreshContextDef),
					Fwd(cone_context.ConeArityDef)))
				a.Do(By(zero))
			}))
		fresh := a.Have(
			"The same word is an assignment of the fresh context",
			"e ∈ cone_assignments(«fresh»)",
			By(
				word,
				pull,
				attached,
				At(
					probe_lattice.ProbeListAttachOldVariables,
					a.Term("window_field(S, z)"),
					a.Term("«fresh»"),
					a.Term("«probe»"),
					a.Term("λq:num. λx:(num → num). x(div(q, s + 1))"),
					a.Term("2 * k * (s + 1)"))))
		residue := a.Have(
			"Each input letter lies in the residue group",
			"∀i:num. i < 2 * k ⇒ e(i) ∈ window_group(S, z).carrier",
			Derive(func(a *Argument) {
				reduced := a.Simplified(
					fresh,
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(FreshContextDef),
					Fwd(cone_context.ConeArityDef),
					Fwd(cone_context.ConeAlphabetDef))
				a.Fix()
				bound := a.Assume()
				index := a.Have(
					"This coordinate is one of the inputs",
					"i ∈ {j:num | j < 2 * k}",
					BySets(bound))
				a.Do(By(
					reduced,
					index,
					At(
						indexed_functions.IndexedFunctionsCoordinate,
						a.Term("{j:num | j < 2 * k}"),
						a.Term("λi:num. 0"),
						a.Term("λx:num. S.ring(z).carrier"),
						a.Term("i"),
						a.Term("e"))))
			}))
		a.Do(By(
			validLift,
			residue,
			At(
				power_query.PowerLiftOnDef,
				a.Term("window_field(S, z)"),
				a.Term("window_valuation(S, z)"),
				a.Term("window_group(S, z)"),
				a.Term("S.modulus(z)"),
				a.Term("S.lift(z)"))))
	}),
})}
