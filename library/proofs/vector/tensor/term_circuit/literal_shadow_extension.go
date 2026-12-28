package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// LiteralShadowExtension — a shadow keeps its precision when an extension
// preserves every variable and adds none. Equal arities give the same
// pullback on all assignments. Every further extension tests the original
// shadow by composition on a large set of indices.
var LiteralShadowExtension = literalShadowExtensionThm{family.Add(registry.ProofEntry{
	Name: "LiteralShadowExtension",
	Key:  "prop_4fd2709a19c9a12a",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀γ:(num → num → num → int). " +
			"∀d:num. " +
			"∀S:(num → prod(real, real)). " +
			"∀v:(num → D → (num → num) → num → int). " +
			"∀t:literal_term(D). " +
			"∀w:(D → (num → num) → num → int). " +
			"∀h:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"literal_shadow(U, K, ν, p, C, γ, d, S, v, t, w, h)",
			"probe_limit_extension(U, K, ν, C, E, λi:D. λn:num. n)",
			"∀i:D. E(i).arity = C(i).arity",
		},
		Conclusion: "literal_shadow(U, K, ν, p, E, γ, d, S, v, t, w, h)",
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C, E *Arrow[D, ConeContext[A]],
			γ *Expr[Fun3[Nat, Nat, Nat, Int]],
			d *Expr[Nat],
			S *Arrow[Nat, Prod[Real, Real]],
			v *Arrow[Nat, Fun3[D, Fun[Nat, Nat], Nat, Int]],
			t *Expr[LiteralTerm[D]],
			w *Expr[Fun3[D, Fun[Nat, Nat], Nat, Int]],
			h *Expr[Real],
			system, shadow, extension, arity Fact,
		) {
			a.Do(Simp(Fwd(LiteralShadowDef)))
			X := a.FixAs[Fun[D, GroupOps[Nat]]]("X")
			φ := a.FixAs[Fun2[D, Fun[Nat, Int], Nat]]("φ")
			μ := a.FixAs[Fun3[D, Nat, Nat, Nat]]("μ")
			F := a.FixAs[Fun[D, ConeContext[A]]]("F")
			u := a.FixAs[Fun2[D, Nat, Nat]]("u")
			r := a.FixAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]]("r")

			carry := a.Have(
				"The pullback along u uses only the arity of its source",
				"∀g:(D → (num → num) → num). probe_limit_carry(E, u, g) = probe_limit_carry(C, u, g)",
				Simp(Fwd(probe_limit.ProbeLimitCarryDef), Fwd(arity)),
				Basic())
			a.Do(Simp(Fwd(carry)))
			test := a.Conjuncts(
				a.Assume(),
				"The reductions are finite quotients on a large set",
				"F extends E along u",
				"The reduced term is realized in F on the inputs carried from C")

			data := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"U is an ultrafilter",
				"The system admits an unbounded scale",
				"The tensor functionals are valid on a large set")
			included := a.Have(
				"Where the functional and both extensions are valid, the composite extends C along u",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
					"{i:D | cone_extension(K(i), ν(i), C(i), E(i), λn:num. n)} ∩ "+
					"{i:D | cone_extension(K(i), ν(i), E(i), F(i), u(i))} ⊆ "+
					"{i:D | cone_extension(K(i), ν(i), C(i), F(i), u(i))}",
				BySets(
					tensor_functional.TensorFunctionalValuation,
					ultrametric_log_abs.LogAbsField,
					cone_context.ConeExtensionCompose))
			composite := a.Have(
				"The three large sets have large intersection",
				"probe_limit_extension(U, K, ν, C, F, u)",
				Simp(Fwd(probe_limit.ProbeLimitExtensionDef)),
				By(
					a.Unfolded(data[0], ultrafilter.UltraOnDef),
					data[2],
					a.Unfolded(extension, probe_limit.ProbeLimitExtensionDef),
					a.Unfolded(test[1], probe_limit.ProbeLimitExtensionDef),
					included))
			a.Show(
				"The original shadow agrees with this realization in F to precision h",
				By(test[0], composite, test[2], a.Unfolded(shadow, LiteralShadowDef).At(X, φ, μ, F, u, r)))
		}),
})}
