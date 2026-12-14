package frobenius_primes

import (
	"github.com/euc-ai/xugo/library/registry"
)

var FrobMassDef = frobMassDefThm{family.Define(registry.DefEntry{
	Name:  "FrobMassDef",
	Key:   "prop_24996f2ebaf8fa51",
	Deps:  []registry.EntryLike{},
	Const: "frob_mass",
	Type:  "field_ops(complex) → permutation(complex) → num → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀g:permutation(complex). ∀p:num. " +
			"    frob_mass(K, g, p) = nf_frob_weight(K, g, p) * (real_of_num(p) - &1) * log(&p) / &p ^ 2",
	},
})}

var FrobContinuationDef = frobContinuationDefThm{family.Define(registry.DefEntry{
	Name: "FrobContinuationDef",
	Key:  "prop_b2df215f956cb8d7",
	Deps: []registry.EntryLike{
		FrobMassDef,
	},
	Const: "frob_continuation",
	Type: "field_ops(complex) → " +
		"permutation(complex) → " +
		"(complex → complex) → " +
		"(complex → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀g:permutation(complex). ∀f:(complex → complex). ∀r:(complex → complex). " +
			"    frob_continuation(K, g, f, r) ⇔ " +
			"    simple_residues(f, r) ∧ " +
			"    (∀s:complex. " +
			"        &1 < re(s) ⇒ dirichlet_sums(λp:num. complex_of_real(&p * frob_mass(K, g, p)), s, f(s)))",
	},
})}

var FrobSeriesDef = frobSeriesDefThm{family.Define(registry.DefEntry{
	Name: "FrobSeriesDef",
	Key:  "prop_f68580b9172d7b23",
	Deps: []registry.EntryLike{
		FrobContinuationDef,
	},
	Const: "frob_series",
	Type:  "field_ops(complex) → permutation(complex) → (complex → complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀g:permutation(complex). " +
			"    frob_series(K, g) = " +
			"    εf:(complex → complex). ∃r:(complex → complex). frob_continuation(K, g, f, r)",
	},
})}

var FrobResidueDef = frobResidueDefThm{family.Define(registry.DefEntry{
	Name: "FrobResidueDef",
	Key:  "prop_fc01218b0a62cb10",
	Deps: []registry.EntryLike{
		FrobContinuationDef,
		FrobSeriesDef,
	},
	Const: "frob_residue",
	Type:  "field_ops(complex) → permutation(complex) → (complex → complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀g:permutation(complex). " +
			"    frob_residue(K, g) = εr:(complex → complex). frob_continuation(K, g, frob_series(K, g), r)",
	},
})}
