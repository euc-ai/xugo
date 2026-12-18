package number_field_lattice

import (
	"github.com/euc-ai/xugo/library/registry"
)

var NfDiscriminantDef = nfDiscriminantDefThm{family.Define(registry.DefEntry{
	Name:  "NfDiscriminantDef",
	Key:   "prop_e266665ea7ea362c",
	Deps:  []registry.EntryLike{},
	Const: "nf_discriminant",
	Type:  "field_ops(complex) → real",
	Equations: []string{
		"∀K:field_ops(complex). nf_discriminant(K) = |real_of_int(integer_field_discriminant(K))|",
	},
})}

var NfArchDef = nfArchDefThm{family.Define(registry.DefEntry{
	Name:  "NfArchDef",
	Key:   "prop_331009812569de97",
	Deps:  []registry.EntryLike{},
	Const: "nf_arch",
	Type:  "field_ops(complex) → set(complex → complex)",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"    nf_arch(K) = " +
			"    εT:set(complex → complex). " +
			"        T ⊆ nf_embeddings(K) ∧ " +
			"        (∀u:(complex → complex). " +
			"            u ∈ nf_embeddings(K) ⇒ " +
			"            (u ∈ T ∨ (λx:complex. complex_conj(u(x))) ∈ T) ∧ " +
			"            (u ∈ T ∧ (λx:complex. complex_conj(u(x))) ∈ T ⇒ ∀x:complex. im(u(x)) = &0))",
	},
})}

var NfMultDef = nfMultDefThm{family.Define(registry.DefEntry{
	Name:  "NfMultDef",
	Key:   "prop_854d383ea1d4f85e",
	Deps:  []registry.EntryLike{},
	Const: "nf_mult",
	Type:  "(complex → complex) → num",
	Equations: []string{
		"∀u:(complex → complex). nf_mult(u) = COND(∀x:complex. im(u(x)) = &0, 1, 2)",
	},
})}

var NfRealPlacesDef = nfRealPlacesDefThm{family.Define(registry.DefEntry{
	Name: "NfRealPlacesDef",
	Key:  "prop_5bf978fad8b361ec",
	Deps: []registry.EntryLike{
		NfArchDef,
		NfMultDef,
	},
	Const: "nf_real_places",
	Type:  "field_ops(complex) → set(complex → complex)",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"    nf_real_places(K) = {u:complex → complex | u ∈ nf_arch(K) ∧ nf_mult(u) = 1}",
	},
})}

var NfVolumeDef = nfVolumeDefThm{family.Define(registry.DefEntry{
	Name: "NfVolumeDef",
	Key:  "prop_c45791f709ac9711",
	Deps: []registry.EntryLike{
		NfDiscriminantDef,
	},
	Const: "nf_volume",
	Type:  "field_ops(complex) → set(complex) → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀I:set(complex). " +
			"    nf_volume(K, I) = real_sqrt(nf_discriminant(K)) * fractional_ideal_norm(K, I)",
	},
})}

var NfElementDiscriminantDef = nfElementDiscriminantDefThm{family.Define(registry.DefEntry{
	Name:  "NfElementDiscriminantDef",
	Key:   "prop_502ff19aebe23636",
	Deps:  []registry.EntryLike{},
	Const: "nf_element_discriminant",
	Type:  "field_ops(complex) → complex → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀a:complex. " +
			"    nf_element_discriminant(K, a) = " +
			"    |Π_{u∈nf_embeddings(K)} Π_{v∈nf_embeddings(K) ∖ {u}} (u(a) - v(a))|",
	},
	Reading: "The absolute value of the discriminant of an element a of the number field K: the " +
		"product, over the ordered pairs of distinct embeddings of K, of the differences of the " +
		"conjugates of a. For a in K it is positive exactly when the conjugates are pairwise distinct, " +
		"that is, when a generates K over the rationals, and it is a natural number when a is integral.",
})}
