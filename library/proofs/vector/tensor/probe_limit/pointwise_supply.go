// pointwise_supply.go — facts of almost every index passed to the limit:
// supply in the limit carried to an argument that agrees with a supplied one
// on the assignments of the contexts, and probes below each other at almost
// every index below each other in the limit.

package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitSuppliedCongruence — supply in the limit sees an argument only
// at the assignments of the contexts: if g agrees with f there on a large set
// of indices and the contexts supply F on f, they supply F on g. An extension
// reads both through the old part of its assignments, which is an assignment of
// the context, so at every index where the probe is one and f an argument the
// extension reads g at the cost at which it reads f; those indices form a
// large set, and the costs of f have the class zero.
var ProbeLimitSuppliedCongruence = probeLimitSuppliedCongruenceThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitSuppliedCongruence",
	Key:  "prop_f3a085fcf2d6299d",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀C:(D → cone_context(A)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f g:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_argument(U, C, X, I, f)",
			"{i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)} ∈ U",
			"probe_limit_supplied(U, K, ν, p, C, F, f)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, F, g)",
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		X *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		C *Arrow[D, ConeContext[A]],
		F *Arrow[D, ConeProbe[A]],
		f, g *Arrow2[D, Fun[Nat, Nat], Nat],
		system, on, argument, agree, supplied Fact,
	) {
		ultra := a.Have(
			"the indices carry an ultrafilter",
			"ultra_on(U)",
			By(system, ProbeLimitSystemDef))
		large := a.Have(
			"almost every index carries a tensor functional, the "+
				"probe and the argument, and there g agrees with f",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
				"{i:D | probe_on(K(i), ν(i), X(i), I(i), F(i))} ∩ "+
				"{i:D | probe_argument(C(i), X(i), I(i), f(i))} ∩ "+
				"{i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)} ∈ "+
				"U",
			By(
				ultra,
				system,
				on,
				argument,
				agree,
				ProbeLimitSystemDef,
				ProbeLimitOnDef,
				ProbeLimitArgumentDef,
				ultrafilter.UltraOnDef))
		a.Show(
			"every sequence of extensions reads g at a cost of class zero",
			Unfold(ProbeLimitSuppliedDef),
			Derive(func(d *Argument) {
				E := d.FixAs[Fun[D, ConeContext[A]]]("E")
				u := d.FixAs[Fun[D, Fun[Nat, Nat]]]("u")
				extension := d.Assume()
				same := d.Have(
					"at an index that carries all of these, an extension reads g at the cost at which it reads f",
					Statement{
						Binders: "∀i:D.",
						Hypotheses: []string{
							"tensor_functional(K(i), ν(i), p(i))",
							"probe_on(K(i), ν(i), X(i), I(i), F(i))",
							"probe_argument(C(i), X(i), I(i), f(i))",
							"∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)",
							"cone_extension(K(i), ν(i), C(i), E(i), u(i))",
						},
						Conclusion: "probe_cost(K(i), p(i), E(i), F(i), probe_limit_carry(C, u, g, i)) = " +
							"probe_cost(K(i), p(i), E(i), F(i), probe_limit_carry(C, u, f, i))",
					},
					Derive(func(e *Argument) {
						e.FixAs[D]("i")
						facts := e.Conjuncts(
							e.Assume(),
							"the functional",
							"the probe",
							"the argument",
							"the agreement",
							"the extension")
						functional, probe, argumentAt, agreeAt, extends := facts[0], facts[1], facts[2], facts[3], facts[4]
						context := e.Have(
							"the extension is a context",
							"cone_context_on(K(i), ν(i), E(i))",
							By(extends, cone_context.ConeExtensionDef))
						carried := e.Have(
							"f read through the old part of the assignments is an argument of the extension",
							"probe_argument(E(i), X(i), I(i), probe_limit_carry(C, u, f, i))",
							Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(ProbeLimitCarryDef)),
							SplitConj(
								Case(
									"it keeps the sector type of f",
									By(argumentAt, extends, cone_probe.ProbeArgumentDef, cone_context.ConeExtensionType)),
								Case(
									"and its values, the old part of an assignment being an assignment of the context",
									By(argumentAt, extends, cone_probe.ProbeArgumentDef, cone_context.ConeExtensionPull))))
						agreeE := e.Have(
							"g and f read through the old part agree at the assignments of the extension",
							Statement{
								Binders: "∀x:(num → num).",
								Hypotheses: []string{
									"x ∈ cone_assignments(E(i))",
								},
								Conclusion: "probe_limit_carry(C, u, g, i, x) = probe_limit_carry(C, u, f, i, x)",
							},
							Derive(func(b *Argument) {
								b.FixAs[Fun[Nat, Nat]]("x")
								assignment := b.Assume()
								b.Show(
									"the old part of x is an assignment of the context",
									Simp(Fwd(ProbeLimitCarryDef)),
									By(agreeAt, assignment, extends, cone_context.ConeExtensionPull))
							}))
						e.Show(
							"the cost depends on the argument at the assignments alone",
							By(agreeE, context, functional, carried, probe, cone_probe.ProbeCostCongruence))
					}))
				meet := d.Have(
					"with the extension the index set is still large",
					"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
						"{i:D | probe_on(K(i), ν(i), X(i), I(i), F(i))} ∩ "+
						"{i:D | probe_argument(C(i), X(i), I(i), f(i))} ∩ "+
						"{i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)} ∩ "+
						"{i:D | cone_extension(K(i), ν(i), C(i), E(i), u(i))} ∈ "+
						"U",
					By(ultra, large, extension, ProbeLimitExtensionDef, ultrafilter.UltraOnDef))
				inside := d.Have(
					"it lies in the set where the two costs agree",
					"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
						"{i:D | probe_on(K(i), ν(i), X(i), I(i), F(i))} ∩ "+
						"{i:D | probe_argument(C(i), X(i), I(i), f(i))} ∩ "+
						"{i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)} ∩ "+
						"{i:D | cone_extension(K(i), ν(i), C(i), E(i), u(i))} ⊆ "+
						"{i:D | "+
						"    probe_cost(K(i), p(i), E(i), F(i), probe_limit_carry(C, u, g, i)) = "+
						"    probe_cost(K(i), p(i), E(i), F(i), probe_limit_carry(C, u, f, i))}",
					BySets(same))
				equal := d.Have(
					"so the two costs agree on a large set",
					"{i:D | "+
						"    probe_cost(K(i), p(i), E(i), F(i), probe_limit_carry(C, u, g, i)) = "+
						"    probe_cost(K(i), p(i), E(i), F(i), probe_limit_carry(C, u, f, i))} ∈ "+
						"U",
					By(ultra, meet, inside, ultrafilter.UltraOnDef))
				d.Show(
					"and the costs of g have the class of the costs of f, which is zero",
					By(
						supplied.At(E, u),
						extension,
						ultra,
						equal,
						At(
							UltraEqualTransfer,
							U,
							d.TermAs[Fun[D, Real]]("λi:D. probe_cost(K(i), p(i), E(i), F(i), probe_limit_carry(C, u, g, i))"),
							d.TermAs[Fun[D, Real]]("λi:D. probe_cost(K(i), p(i), E(i), F(i), probe_limit_carry(C, u, f, i))"),
							d.TermAs[Fun[D, Real]]("λi:D. &0"))))
			}))
	}),
})}

// ProbeLimitBelowPointwise — a probe below another at almost every index is
// below it in the limit: where G is below F the directed defect is zero, so
// it lies within every positive tolerance of zero on a large set.
var ProbeLimitBelowPointwise = probeLimitBelowPointwiseThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitBelowPointwise",
	Key:  "prop_89de19be5f6d64a4",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀G F:(D → cone_probe(A)).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | probe_below(K(i), p(i), G(i), F(i))} ∈ U",
		},
		Conclusion: "probe_limit_below(U, K, p, G, F)",
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		G, F *Arrow[D, ConeProbe[A]],
		ultra, below Fact,
	) {
		arg.Show(
			"the defect lies within every positive tolerance of zero on a large set",
			Unfold(ProbeLimitBelowDef),
			Unfold(UltraEqualDef),
			Derive(func(d *Argument) {
				d.FixAs[Real]("ε")
				positive := d.Assume()
				zero := d.Have(
					"where G is below F the defect is zero, within ε of zero",
					"∀i:D. probe_below(K(i), p(i), G(i), F(i)) ⇒ |probe_defect(K(i), p(i), G(i), F(i)) - &0| < ε",
					Derive(func(e *Argument) {
						e.FixAs[D]("i")
						atI := e.Assume()
						e.Show(
							"the defect at i is zero",
							ByArith(positive, atI, probe_lattice.ProbeBelowDef))
					}))
				inside := d.Have(
					"so the indices where G is below F are indices where the defect is within ε of zero",
					"{i:D | probe_below(K(i), p(i), G(i), F(i))} ⊆ "+
						"{i:D | |probe_defect(K(i), p(i), G(i), F(i)) - &0| < ε}",
					BySets(zero))
				d.Show(
					"which form a large set with them",
					By(ultra, below, inside, ultrafilter.UltraOnDef))
			}))
	}),
})}
