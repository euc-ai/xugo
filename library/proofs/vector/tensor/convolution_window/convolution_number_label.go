package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// NumberLabel recovers a numerical label from its first entry,
// including the zero label outside the legs.
var NumberLabel = numberLabelThm{family.Add(registry.ProofEntry{
	Name: "NumberLabel",
	Key:  "prop_82b169831550e3da",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). ∀z:D. ∀N:num. ∀w:(num → num).",
		Hypotheses: []string{
			"(w ∈ {number_label(a) | a:num | a ∈ S.ring(z).carrier} ∨ w ∈ number_labels(N) ∨ w ∈ {λk:num. 0})",
		},
		Conclusion: "w = number_label(w(0))",
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		N *Expr[Nat],
		w *Arrow[Nat, Nat],
		possible Fact,
	) {
		label := a.Have(
			"Each kind of admissible label comes from one number",
			"∃a:num. w = number_label(a)",
			Derive(func(a *Argument) {
				zero := a.Have(
					"The constant zero label represents zero",
					"number_label(0) = λk:num.0",
					Derive(func(a *Argument) {
						a.Do(Simp(Fwd(site_tensor.NumberLabelDef)))
						a.Do(Funext())
						a.Fix()
						a.Do(ByArith())
					}))
				a.Do(BySets(zero, possible, At(site_tensor.NumberLabelsDef, N)))
			}))
		_, represents := a.Unpack(label)
		a.Do(By(represents, At(site_tensor.NumberLabelDef, a.Term("a"), a.Term("0"))))
	}),
})}
