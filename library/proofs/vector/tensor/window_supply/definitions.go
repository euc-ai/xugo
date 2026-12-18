// definitions.go — the chapter's definitional layer: the orbit of a momentum
// under the dilations by the powers of a number, and the sets of momenta of a
// cone that meet almost every orbit at most once or exactly once.

package window_supply

import (
	"github.com/euc-ai/xugo/library/registry"
)

// DilationOrbitDef — the orbit of the momentum ξ under the dilations by the powers
// of m: the momenta m^j · ξ, j an integer.
var DilationOrbitDef = dilationOrbitDefThm{family.Define(registry.DefEntry{
	Name:  "DilationOrbitDef",
	Key:   "prop_564b0251aec348a9",
	Const: "dilation_orbit",
	Type:  "num → (num → real) → set(num → real)",
	Equations: []string{
		"∀m:num. ∀ξ:(num → real). " +
			"    dilation_orbit(m, ξ) = " +
			"    {ζ:num → real | ∃j:num. (∀k:num. ζ(k) = &m ^ j * ξ(k)) ∨ (∀k:num. ξ(k) = &m ^ j * ζ(k))}",
	},
	Reading: "A negative power is written from the other side: ζ is m^(−j) · ξ when ξ is m^j · ζ. " +
		"The orbit of a momentum of a cone lies in the cone, and for m ≥ 2 the radii of the orbit of a " +
		"momentum of positive radius are a discrete set, one in each period from a radius to m times it.",
})}

// DilationSparseDef — E meets almost every orbit of the dilation by m on the cone
// of the sector I at most once: a Borel set of momenta of the cone with radii in a
// compact range of positive numbers, such that the momenta of positive radius
// whose orbit holds two points of E are a null set of the measure of windows.
var DilationSparseDef = dilationSparseDefThm{family.Define(registry.DefEntry{
	Name:  "DilationSparseDef",
	Key:   "prop_5360440a0cf0478f",
	Const: "dilation_sparse",
	Type:  "prod(real, real) → num → set(num → real) → bool",
	Equations: []string{
		"∀I:prod(real, real). ∀m:num. ∀E:set(num → real). " +
			"    dilation_sparse(I, m, E) ⇔ " +
			"    E ⊆ momentum_cone(I) ∧ " +
			"    E ∈ borel_sets(euclidean_topology(2)) ∧ " +
			"    (∃l u:real. &0 < l ∧ (∀ξ:(num → real). ξ ∈ E ⇒ l ≤ ξ(1) ∧ ξ(1) ≤ u)) ∧ " +
			"    window_measure({ξ:num → real | " +
			"            ξ ∈ momentum_cone(I) ∧ " +
			"            &0 < ξ(1) ∧ " +
			"            (∃ζ η:(num → real). " +
			"                ζ ∈ dilation_orbit(m, ξ) ∩ E ∧ η ∈ dilation_orbit(m, ξ) ∩ E ∧ ζ ≠ η)}) = " +
			"    extended_of_real(&0)",
	},
	Deps: []registry.EntryLike{DilationOrbitDef},
	Reading: "The measure of windows is invariant under dilations, so the condition on almost " +
		"every momentum is the condition on the orbits of almost every momentum of one band. A window " +
		"that is above its floor only on such a set attains its capacity on a fresh residue label.",
})}

// DilationSectionDef — E is a section of the dilation by m on the cone of the
// sector I: it meets almost every orbit exactly once, that is at most once, and
// the momenta of positive radius whose orbit misses E are a null set of the
// measure of windows.
var DilationSectionDef = dilationSectionDefThm{family.Define(registry.DefEntry{
	Name:  "DilationSectionDef",
	Key:   "prop_bac3d4c4224f0841",
	Const: "dilation_section",
	Type:  "prod(real, real) → num → set(num → real) → bool",
	Equations: []string{
		"∀I:prod(real, real). ∀m:num. ∀E:set(num → real). " +
			"    dilation_section(I, m, E) ⇔ " +
			"    dilation_sparse(I, m, E) ∧ " +
			"    window_measure( " +
			"        {ξ:num → real | ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ dilation_orbit(m, ξ) ∩ E = ∅}) = " +
			"    extended_of_real(&0)",
	},
	Deps: []registry.EntryLike{DilationOrbitDef, DilationSparseDef},
	Reading: "A band momentum_band(I, A, m) is one, and so is a set whose range of " +
		"radii varies with the direction. A section is one period of the logarithm of the " +
		"radius: its measure is that of a band, and on a value with values in the residue " +
		"labels of the field of m elements the rectangle on it is equivalent to a tap.",
})}
