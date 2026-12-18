package rational_window

import (
	"github.com/euc-ai/xugo/library/registry"
)

var GaussianFieldDef = gaussianFieldDefThm{family.Define(registry.DefEntry{
	Name:  "GaussianFieldDef",
	Key:   "prop_37395fd1d2d5f17b",
	Deps:  []registry.EntryLike{},
	Const: "gaussian_field",
	Type:  "field_ops(complex)",
	Equations: []string{
		"gaussian_field = " +
			"restrict_field(complex_field_ops, " +
			"    field_adjoin(complex_field_ops, modular_base.carrier, {complex_i}))",
	},
	Reading: "The Gaussian field ℚ(i) inside ℂ: ℂ's operations on the least subfield of ℂ that " +
		"holds the rational numbers and i. It is the rational field modular_base with i adjoined.",
})}

var GaussianConjugationDef = gaussianConjugationDefThm{family.Define(registry.DefEntry{
	Name: "GaussianConjugationDef",
	Key:  "prop_de2ab2f65a5a120",
	Deps: []registry.EntryLike{
		GaussianFieldDef,
	},
	Const: "gaussian_conjugation",
	Type:  "permutation(complex)",
	Equations: []string{
		"gaussian_conjugation = " +
			"permutation_of_map(λz:complex. COND(z ∈ gaussian_field.carrier, conj(z), z))",
	},
	Reading: "Complex conjugation on the Gaussian field, as a permutation of ℂ that moves " +
		"no point outside the field: the form in which a Galois group holds an automorphism.",
})}
