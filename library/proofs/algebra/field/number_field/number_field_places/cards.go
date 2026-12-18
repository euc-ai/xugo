package number_field_places

import (
	"github.com/euc-ai/xugo/library/proofs/real/real_cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/registry"
)

var AlgebraicNumbersCountable = algebraicNumbersCountableThm{family.Add(registry.ProofEntry{
	Name:    "AlgebraicNumbersCountable",
	Key:     "prop_9cadaf6620b3cd7",
	Reading: "The complex numbers that lie in some number field form a countable set.",
	Deps: []registry.EntryLike{
		cardinal.CountableFiniteModifications,
		cardinal.CountableUnions,
		real_cardinality.CountableInteger,
	},
	Build: family.Card(
		"countable({x:complex | ∃K:field_ops(complex). nf_host(K) ∧ x ∈ K.carrier})",
		"Each such number is a root of a nonzero polynomial with integer coefficients. These "+
			"polynomials are the integer sequences of finite support, a countable set, and each "+
			"has finitely many complex roots, so the set is a countable union of finite sets."),
})}
