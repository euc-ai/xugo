package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitSameAritySupply — a supplied reading stays supplied under
// an identity extension of the same arity. Each further extension tests
// the same reading because the pullback uses only the original arity.
var ProbeLimitSameAritySupply = probeLimitSameAritySupplyThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitSameAritySupply",
	Key:  "prop_bcf6db9fe8a39151",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"∀i:D. C(i).arity = E(i).arity",
			"probe_limit_extension(U, K, ν, C, E, λi:D. λv:num. v)",
			"probe_limit_supplied(U, K, ν, p, C, F, f)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, E, F, f)",
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C, E *Arrow[D, ConeContext[A]],
			F *Arrow[D, ConeProbe[A]],
			f *Arrow2[D, Fun[Nat, Nat], Nat],
			system, sameArity, extension, supplied Fact,
		) {
			a.Do(Simp(Fwd(ProbeLimitSuppliedDef)))
			B := a.FixAs[Fun[D, ConeContext[A]]]("B")
			u := a.FixAs[Fun2[D, Nat, Nat]]("u")
			further := a.Assume()

			inside := a.Have(
				"Where the functional and both extensions are valid, "+
					"composing with the identity leaves u unchanged",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
					"{i:D | cone_extension(K(i), ν(i), C(i), E(i), λv:num. v)} ∩ "+
					"{i:D | cone_extension(K(i), ν(i), E(i), B(i), u(i))} ⊆ "+
					"{i:D | cone_extension(K(i), ν(i), C(i), B(i), u(i))}",
				BySets(
					tensor_functional.TensorFunctionalValuation,
					ultrametric_log_abs.LogAbsField,
					cone_context.ConeExtensionCompose))
			composite := a.Have(
				"Thus u extends C to B on a large set",
				"probe_limit_extension(U, K, ν, C, B, u)",
				Simp(Fwd(ProbeLimitExtensionDef)),
				By(
					a.Unfolded(system, ProbeLimitSystemDef),
					a.Unfolded(extension, ProbeLimitExtensionDef),
					a.Unfolded(further, ProbeLimitExtensionDef),
					inside,
					ultrafilter.UltraOnDef.At(U)))

			supply := a.Unfolded(a.Unfolded(supplied, ProbeLimitSuppliedDef), ProbeLimitCarryDef)
			a.Show(
				"Equal arities give the same pullback, so supply in C makes this cost vanish",
				Simp(Fwd(ProbeLimitCarryDef), Rev(sameArity)),
				By(composite, supply.At(B, u)))
		}),
})}
