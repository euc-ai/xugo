package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeChainPrefix — the original variables keep their alphabets and sectors
// throughout a chain of attachments. Each step appends its fresh variables
// after the whole preceding context.
var ProbeChainPrefix = probeChainPrefixThm{family.Add(registry.ProofEntry{
	Name: "ProbeChainPrefix",
	Key:  "prop_36e69a519a608553",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀P:(num → cone_probe(A)). " +
			"∀g:(num → (num → num) → num). " +
			"∀n:num.",
		Conclusion: "C.arity ≤ «chain»(n).arity ∧ " +
			"(∀j:num. " +
			"    j < C.arity ⇒ «chain»(n).alphabet(j) = C.alphabet(j) ∧ «chain»(n).sector(j) = C.sector(j))",
		Abbrev: Abbrev{
			{Name: "chain", Text: "probe_chain(K, C, P, g)"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C *Expr[ConeContext[A]],
			P *Arrow[Nat, ConeProbe[A]],
			g *Arrow2[Nat, Fun[Nat, Nat], Nat],
			n *Expr[Nat],
		) {
			a.Induct(n)
			a.Base(
				"The empty chain is the original context",
				Simp(Fwd(ProbeChainDef)),
				ByArith())
			a.Step(
				"Attaching a probe retains the preceding variables",
				func(b *Argument, prefix Fact) {
					b.Show(
						"Every original index lies below the preceding arity and keeps both fields",
						Simp(
							Fwd(ProbeChainDef),
							Fwd(cone_probe.ProbeAttachDef),
							Fwd(cone_context.ConeArityDef),
							Fwd(cone_context.ConeAlphabetDef),
							Fwd(cone_context.ConeSectorDef)),
						ByArith(prefix))
				})
		}),
})}
