package cyclic_zero_lift

import (
	"github.com/euc-ai/xugo/library/registry"
)

var NfMarksDef = nfMarksDefThm{family.Define(registry.DefEntry{
	Name:  "NfMarksDef",
	Key:   "prop_dd5f8986dd06623",
	Deps:  []registry.EntryLike{},
	Const: "nf_marks",
	Type:  "field_ops(complex) → set(permutation(complex)) → permutation(complex) → num",
	Equations: []string{
		"∀K:field_ops(complex). ∀H:set(permutation(complex)). ∀g:permutation(complex). " +
			"    nf_marks(K, H, g) = " +
			"    card({X:set(permutation(complex)) | " +
			"            X ∈ left_cosets(nf_group(K).mul, nf_group(K).carrier, H) ∧ " +
			"            image(nf_group(K).mul(g), X) = X})",
	},
})}
