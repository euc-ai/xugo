package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value"
	"github.com/euc-ai/xugo/library/registry"
)

var ProbeAttachExtension = probeAttachExtensionThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachExtension",
	Key:  "prop_bf6fc6359dc51ff4",
	Reading: "Attaching a reading to a context gives an extension " +
		"of the context along the identity, in which the reading occurs.",
	Deps: []registry.EntryLike{
		cone_value.ConeTapContext,
		cone_value.SiteTruncateJuxtapose,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "cone_extension(K, ν, C, probe_attach(K, C, F, f), λi:num. i) ∧ " +
			"probe_occurs(K, " +
			"    probe_attach(K, C, F, f), " +
			"    F, " +
			"    λx:(num → num). f(cone_assignment_pull(C.arity, λi:num. i, x)))",
	},
		"The new body is the old one beside the body of the probe, so the factor of the "+
			"extension is the probe's coefficient on the new legs and the factor of the occurrence "+
			"is the old coefficient on the old legs, each cut off at the labels that are no label "+
			"of a leg. The fresh seeds are the values of the occurrence, each of its own sector. "+
			"The old separating taps recover the old assignment and the probe's recover the seeds. "+
			"From the level one on a truncation of the new body is the two truncated bodies side "+
			"by side, and a product of two decaying coefficients decays, ν adding on products."),
})}

var ProbeCostNonneg = probeCostNonnegThm{family.Add(registry.ProofEntry{
	Name:    "ProbeCostNonneg",
	Key:     "prop_f6e2825de6ff0c5a",
	Reading: "The cost of a reading in a context is at least zero.",
	Deps: []registry.EntryLike{
		ProbeAttachExtension,
		cone_value.ConeValueConvex,
		cone_value.ConeValueTranslation,
		cone_value.ConeTapBound,
		cone_value.ConeValueProduct,
		real_convex.ConvexChordSlopes,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "&0 ≤ probe_cost(K, p, C, F, f)",
	},
		"Translate the probe vertically by t, the context fixed: the value with the reading "+
			"attached is convex in t and the seed value is affine, so the cost is convex. One sector "+
			"contains every sector of the context, and far enough down the separating taps can be "+
			"copied at no cost to the finitely many sites of the shift of the port by the opposite "+
			"of the value; with these copies as controls the port is set to the identity and back, "+
			"and the context with the reading at a constant port is a product. So the cost is zero "+
			"on a half line, and a convex function that vanishes on a half line is nowhere negative. "+
			"Where the probe has infinite legs the shifts are read through truncations: the port has "+
			"finitely many shifts, so one source level serves them all at each target level."),
})}

var ProbeOccurrenceShift = probeOccurrenceShiftThm{family.Add(registry.ProofEntry{
	Name: "ProbeOccurrenceShift",
	Key:  "prop_ec03b5fe7118abcf",
	Reading: "Where a reading F(f) occurs in a context, the cost " +
		"of F at an argument g is its cost at the product of g and f.",
	Deps: []registry.EntryLike{
		ProbeAttachExtension,
		cone_value.ConeValueReindex,
		cone_value.ConeValueRestriction,
		cone_value.TruncationRestrictionCompose,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f g:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"probe_argument(C, X, I, g)",
			"probe_occurs(K, C, F, f)",
		},
		Conclusion: "probe_cost(K, p, C, F, λx:(num → num). X.mul(g(x), f(x))) = probe_cost(K, p, C, F, g)",
	},
		"Shear the body of the occurrence with the body of the new reading: the new port "+
			"becomes the product and each fresh seed is multiplied by the value the occurrence "+
			"gives that seed. The shear is reversible, a finite iterate being its inverse and "+
			"restrictions through truncations composing, and it leaves the other factors alone. "+
			"Multiplying a fresh seed by a value of its own type that uses old variables only "+
			"is a triangular change of variables, and the seed value subtracted is the same."),
})}

var ProbeOccurrenceSupplied = probeOccurrenceSuppliedThm{family.Add(registry.ProofEntry{
	Name:    "ProbeOccurrenceSupplied",
	Key:     "prop_1f4ea4dd7fd5edf",
	Reading: "A context supplies every reading that occurs in it.",
	Deps: []registry.EntryLike{
		ProbeOccurrenceShift,
		cone_value.ConeExtensionCompose,
		cone_value.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"probe_occurs(K, C, F, f)",
		},
		Conclusion: "probe_supplied(K, ν, p, C, F, f)",
	},
		"An occurrence stays one in every extension, whose body keeps the old factors. "+
			"There shift the constant argument at the identity by the value: the cost at "+
			"the value is the cost at a constant, and with a constant port the attached "+
			"context is the product of the context and the seeds, so that cost is zero."),
})}

var ProbeConstantSupplied = probeConstantSuppliedThm{family.Add(registry.ProofEntry{
	Name:    "ProbeConstantSupplied",
	Key:     "prop_193582b541e7aff7",
	Reading: "Every context supplies every probe at a constant argument.",
	Deps: []registry.EntryLike{
		cone_value.ConeValueProduct,
		cone_value.ConeValueRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀c:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"c ∈ X.carrier",
		},
		Conclusion: "probe_supplied(K, ν, p, C, F, λx:(num → num). c)",
	},
		"In an extension the attached context at a constant port is the product of the extension "+
			"with the probe's seeds at that port, and the shift by the constant carries the seeds at "+
			"the identity to the seeds at the constant and back, so their cone values agree."),
})}

var ProbeCutRule = probeCutRuleThm{family.Add(registry.ProofEntry{
	Name: "ProbeCutRule",
	Key:  "prop_4d007a210018a2c",
	Reading: "If a context supplies F(f), and with F(f) attached supplies " +
		"G(g) for a value g of the context, then the context supplies G(g).",
	Deps: []registry.EntryLike{
		ProbeCostNonneg,
		ProbeAttachExtension,
		cone_value.ConeExtensionCompose,
		cone_value.ConeValueReindex,
		cone_value.ConeValueRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I J:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F G:cone_probe(A). " +
			"∀f g:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, Y, J, G)",
			"probe_argument(C, X, I, f)",
			"probe_argument(C, Y, J, g)",
			"probe_supplied(K, ν, p, C, F, f)",
			"probe_supplied(K, " +
				"    ν, " +
				"    p, " +
				"    probe_attach(K, C, F, f), " +
				"    G, " +
				"    λx:(num → num). g(cone_assignment_pull(C.arity, λi:num. i, x)))",
		},
		Conclusion: "probe_supplied(K, ν, p, C, G, g)",
	},
		"In an extension attach the two readings with disjoint fresh seeds. In the stated "+
			"order both steps cost nothing, the first by supply and the second because the "+
			"result of the first extends the context with F(f) attached. In the other order "+
			"the same context arises up to a renumbering of variables and legs, with the same "+
			"seed values subtracted, so two costs that are at least zero sum to zero."),
})}

var ProbeSuppliedShift = probeSuppliedShiftThm{family.Add(registry.ProofEntry{
	Name: "ProbeSuppliedShift",
	Key:  "prop_e2f006346a355b2a",
	Reading: "If a context supplies F(f), the cost of F at " +
		"an argument g is its cost at the product of g and f.",
	Deps: []registry.EntryLike{
		ProbeOccurrenceShift,
		ProbeAttachExtension,
		ProbeCutRule,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f g:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"probe_argument(C, X, I, g)",
			"probe_supplied(K, ν, p, C, F, f)",
		},
		Conclusion: "probe_cost(K, p, C, F, λx:(num → num). X.mul(g(x), f(x))) = probe_cost(K, p, C, F, g)",
	},
		"Attach F(f) first, which costs nothing, and compare the two readings in the context with "+
			"the occurrence. Attaching F(f) after either of them also costs nothing, since that context "+
			"extends the original one, so the equality of the two costs returns to the original context."),
})}

var ProbeCostInverse = probeCostInverseThm{family.Add(registry.ProofEntry{
	Name:    "ProbeCostInverse",
	Key:     "prop_c8a136090c0b84a9",
	Reading: "A probe costs the same at an argument and at its inverse.",
	Deps: []registry.EntryLike{
		cone_value.ConeValueReindex,
		cone_value.ConeValueRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀g:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, g)",
		},
		Conclusion: "probe_cost(K, p, C, F, λx:(num → num). X.inv(g(x))) = probe_cost(K, p, C, F, g)",
	},
		"Apply the sign operation to the attached body and replace each fresh "+
			"seed by its inverse, a change of variables inside the seed's own block."),
})}

var ProbeSuppliedSubgroup = probeSuppliedSubgroupThm{family.Add(registry.ProofEntry{
	Name: "ProbeSuppliedSubgroup",
	Key:  "prop_80a97fe86fa2155",
	Reading: "The arguments at which a context supplies a probe are closed " +
		"under quotients, so they form a subgroup of the admissible arguments.",
	Deps: []registry.EntryLike{
		ProbeSuppliedShift,
		ProbeCostInverse,
		cone_value.ConeExtensionCompose,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f g:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"probe_argument(C, X, I, g)",
			"probe_supplied(K, ν, p, C, F, f)",
			"probe_supplied(K, ν, p, C, F, g)",
		},
		Conclusion: "probe_supplied(K, ν, p, C, F, λx:(num → num). X.mul(f(x), X.inv(g(x))))",
	},
		"Apply the shift and the inverse identities in every "+
			"extension, where both readings are still supplied."),
})}

var ProbeTapOn = probeTapOnThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapOn",
	Key:  "prop_5792a27b2815d525",
	Reading: "The tap at a site is a probe on any finite abelian group with " +
		"any port sector. Its seed value is zero and its length is the width of " +
		"the site in the sector times the logarithm of the group's order.",
	Deps: []registry.EntryLike{
		cone_value.ConeLabelValue,
		cone_value.ConeValueNoVariables,
		cone_value.TruncationRestrictionFinite,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"a ∈ vec_plane",
		},
		Conclusion: "probe_on(K, ν, X, I, probe_tap(K, X, I, a)) ∧ " +
			"probe_seed_value(K, p, probe_tap(K, X, I, a)) = &0 ∧ " +
			"probe_length(K, p, probe_tap(K, X, I, a)) = sector_width(I, {a}) * log(&card(X.carrier))",
	},
		"Shift, sign and shear permute the basis of the one leg, or of the two legs "+
			"grouped at the site, and a permutation matrix is integral because ν vanishes "+
			"at one. At a constant port the term is a basis vector at one site, which the "+
			"unit restricts to and which restricts to the unit by integral maps."),
})}

var ProbeExplicitTapSupplied = probeExplicitTapSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ProbeExplicitTapSupplied",
	Key:  "prop_28cf0473bae3beeb",
	Reading: "A context with an explicit tap of a value at a site supplies the tap " +
		"probe of that value there, whatever group and valid type the value is given.",
	Deps: []registry.EntryLike{
		ProbeOccurrenceSupplied,
		ProbeTapOn,
		cone_value.ConeValueRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"probe_argument(C, X, I, f)",
			"cone_explicit_tap(K, C, f, a)",
		},
		Conclusion: "probe_supplied(K, ν, p, C, probe_tap(K, X, I, a), f)",
	},
		"In an extension the old leg still carries the label of the value at the site. An integral "+
			"map there appends the new tap and another removes it, and the seed value of a tap is zero."),
})}

var ProbeTapCopySupplied = probeTapCopySuppliedThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapCopySupplied",
	Key:  "prop_c71c6493ce4fa203",
	Reading: "A value tapped at a site is tapped at every site whose " +
		"temperature is no higher at every slope of the value's sector.",
	Deps: []registry.EntryLike{
		cone_value.ConeTapBound,
		ProbeCutRule,
		ProbeExplicitTapSupplied,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"probe_argument(C, X, I, f)",
			"a ∈ vec_plane",
			"(λk:num. b(k) - a(k)) ∈ sector_rear_cone(I)",
			"probe_supplied(K, ν, p, C, probe_tap(K, X, I, a), f)",
		},
		Conclusion: "probe_supplied(K, ν, p, C, probe_tap(K, X, I, b), f)",
	},
		"Attach the supplied tap to make it explicit. The second site does not raise the support "+
			"function at any slope of the sector, so the width in the sector does not grow and the "+
			"entropy bound makes the copy free in every extension; cut removes the attached tap."),
})}

var ProbeLowTapSupplied = probeLowTapSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLowTapSupplied",
	Key:  "prop_eff3b4370f09ab37",
	Reading: "Every value of a context is tapped at " +
		"every point of the vertical axis that is low enough.",
	Deps: []registry.EntryLike{
		ProbeTapCopySupplied,
		ProbeCutRule,
		ProbeExplicitTapSupplied,
		ProbeAttachExtension,
		cone_value.ConeTapBound,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "∃a:real. ∀c:real. " +
			"    c ≤ a ⇒ probe_supplied(K, ν, p, C, probe_tap(K, X, I, depth_site(c)), f)",
	},
		"One sector contains every sector of the context, and on it the height of the "+
			"unit direction of each slope is bounded below by a positive number, so a point "+
			"of the vertical low enough is no higher than every separating tap across that "+
			"sector. Copy the separating taps there at no cost in every extension, compute "+
			"the value from them by a map at that site, and remove the copies by cut."),
})}

var ProbeHighTapSupplies = probeHighTapSuppliesThm{family.Add(registry.ProofEntry{
	Name: "ProbeHighTapSupplies",
	Key:  "prop_61a043641f5df50e",
	Reading: "For every probe there is a height at and above which a tap of an " +
		"admissible argument on the vertical axis supplies the probe at that argument.",
	Deps: []registry.EntryLike{
		ProbeTapCopySupplied,
		ProbeCutRule,
		ProbeExplicitTapSupplied,
		ProbeConstantSupplied,
		ProbeAttachExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
		},
		Conclusion: "∃b:real. ∀c:real. ∀C:cone_context(A). ∀f:((num → num) → num). " +
			"    b ≤ c ∧ " +
			"    cone_context_on(K, ν, C) ∧ " +
			"    probe_argument(C, X, I, f) ∧ " +
			"    probe_supplied(K, ν, p, C, probe_tap(K, X, I, depth_site(c)), f) ⇒ " +
			"    probe_supplied(K, ν, p, C, F, f)",
	},
		"The shifts of the port by the elements of the group use finitely many sites, and by "+
			"compactness of the sector one height is at least their temperature at every slope. A "+
			"tap of the argument at or above that height can be copied to all of them. Attach the "+
			"copies as controls: a block diagonal map at each site, one block for each letter of its "+
			"control, shifts the port to the identity, and the inverse shift uses the same controls, "+
			"so the cost is that of a constant port in every extension. Cut removes the controls."),
})}

var ProbeJoinOn = probeJoinOnThm{family.Add(registry.ProofEntry{
	Name: "ProbeJoinOn",
	Key:  "prop_afb6ea75aee56aac",
	Reading: "The join of two probes on one group and sector is a probe " +
		"on them, and its seed value is the sum of the two seed values.",
	Deps: []registry.EntryLike{
		ProbeAttachExtension,
		cone_value.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
		},
		Conclusion: "probe_on(K, ν, X, I, probe_join(K, F, G)) ∧ " +
			"probe_seed_value(K, p, probe_join(K, F, G)) = " +
			"probe_seed_value(K, p, F) + probe_seed_value(K, p, G)",
	},
		"The assignments of the join are the pairs of assignments of the two probes with one port, "+
			"a subgroup of the product, and each symmetry acts on the two bodies by the maps of the "+
			"two probes, the greater of their two source levels serving a target level of truncation. "+
			"At the port fixed the seeds of the join are the product of the two contexts of seeds."),
})}

var ProbeDefectAttained = probeDefectAttainedThm{family.Add(registry.ProofEntry{
	Name: "ProbeDefectAttained",
	Key:  "prop_7e96588831aa11c0",
	Reading: "The directed defect of G given F is the cost of reading G at the port " +
		"of F in the context of F, which supplies F at its port; it is at least zero.",
	Deps: []registry.EntryLike{
		ProbeJoinOn,
		ProbeOccurrenceSupplied,
		ProbeCostNonneg,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
		},
		Conclusion: "probe_defect(K, p, G, F) = probe_cost(K, p, F.context, G, λx:(num → num). x(0)) ∧ " +
			"probe_supplied(K, ν, p, F.context, F, λx:(num → num). x(0)) ∧ " +
			"&0 ≤ probe_defect(K, p, G, F)",
	},
		"The join is the context of F with G attached at the port, and its seed "+
			"value is the sum of the two seed values, so the difference of lengths "+
			"is the cost. The context of F is an occurrence of F at its own port."),
})}

var ProbeDecoupling = probeDecouplingThm{family.Add(registry.ProofEntry{
	Name: "ProbeDecoupling",
	Key:  "prop_93baab97dcc0047c",
	Reading: "Reading a probe at the product of a value of one context with a value of a separate " +
		"context costs at least as much as reading it at the first value in the first context alone.",
	Deps: []registry.EntryLike{
		ProbeSuppliedShift,
		ProbeLowTapSupplied,
		ProbeHighTapSupplies,
		cone_value.ConeValueConvex,
		cone_value.ConeValueTranslation,
		cone_value.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C D:cone_context(A). " +
			"∀G:cone_probe(A). " +
			"∀f g:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"probe_on(K, ν, X, I, G)",
			"probe_argument(C, X, I, f)",
			"probe_argument(D, X, I, g)",
		},
		Conclusion: "probe_cost(K, p, C, G, f) ≤ " +
			"probe_cost(K, " +
			"    p, " +
			"    cone_product(K, C, D), " +
			"    G, " +
			"    λx:(num → num). X.mul(f(λi:num. COND(i < C.arity, x(i), 0)), g(λi:num. x(C.arity + i))))",
	},
		"Translate the second context vertically by t, the first context and the probe "+
			"fixed: the cost in the product is convex in t, the subtracted value of the product "+
			"being affine. A low tap of the second value rises with t and for t large supplies "+
			"the probe at that value, so the second value can be dropped from the argument and "+
			"the cost is that of the first context by additivity on products. A convex function "+
			"constant on a right half line is everywhere at least that constant."),
})}

var ProbeDefectBound = probeDefectBoundThm{family.Add(registry.ProofEntry{
	Name: "ProbeDefectBound",
	Key:  "prop_41d59d62b180eab0",
	Reading: "In a context that supplies F(f), the cost " +
		"of G(f) is at most the directed defect of G given F.",
	Deps: []registry.EntryLike{
		ProbeDecoupling,
		ProbeSuppliedShift,
		ProbeDefectAttained,
		cone_value.ConeValueReindex,
		cone_value.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F G:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"probe_argument(C, X, I, f)",
			"probe_supplied(K, ν, p, C, F, f)",
		},
		Conclusion: "probe_cost(K, p, C, G, f) ≤ probe_defect(K, p, G, F)",
	},
		"Take the product of the context with a separate copy of F on a port y; reading G at "+
			"the product of f and y costs at least as much as reading G at f. In the attached "+
			"context replace y by its quotient by f, a triangular change: the port of G becomes "+
			"the free variable y and the copy of F is read at the quotient. The product of the "+
			"context with G still supplies F(f), so that reading may be replaced by F(y) at the "+
			"same cone value, which is the value of the context plus that of the join."),
})}

var ProbeOrderSupply = probeOrderSupplyThm{family.Add(registry.ProofEntry{
	Name: "ProbeOrderSupply",
	Key:  "prop_4eddff5817216a32",
	Reading: "G is below F exactly when every context that " +
		"supplies F at an admissible argument supplies G at it.",
	Deps: []registry.EntryLike{
		ProbeDefectBound,
		ProbeDefectAttained,
		ProbeCostNonneg,
		cone_value.ConeExtensionCompose,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
		},
		Conclusion: "probe_below(K, p, G, F) ⇔ " +
			"(∀C:cone_context(A). ∀f:((num → num) → num). " +
			"    cone_context_on(K, ν, C) ∧ probe_argument(C, X, I, f) ∧ probe_supplied(K, ν, p, C, F, f) ⇒ " +
			"    probe_supplied(K, ν, p, C, G, f))",
	},
		"If the defect vanishes, bound the cost of G by it in each extension, where F is "+
			"still supplied. Conversely test the implication on the context of F at its port."),
})}

var ProbeBetweenTaps = probeBetweenTapsThm{family.Add(registry.ProofEntry{
	Name: "ProbeBetweenTaps",
	Key:  "prop_bcdaba628418f275",
	Reading: "Every probe lies between two taps on the vertical axis: above " +
		"every tap that is low enough and below every tap that is high enough.",
	Deps: []registry.EntryLike{
		ProbeLowTapSupplied,
		ProbeHighTapSupplies,
		ProbeOrderSupply,
		ProbeDefectAttained,
		ProbeTapOn,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
		},
		Conclusion: "∃a b:real. " +
			"    (∀c:real. c ≤ a ⇒ probe_below(K, p, probe_tap(K, X, I, depth_site(c)), F)) ∧ " +
			"    (∀c:real. b ≤ c ⇒ probe_below(K, p, F, probe_tap(K, X, I, depth_site(c))))",
	},
		"In the context of the probe the port is tapped at every low point of the vertical, so the "+
			"defect of such a tap given the probe, the cost of the tap at the port, is zero. A high "+
			"tap supplies the probe at every admissible argument in every context, which is the order."),
})}

var ProbeJoinSupply = probeJoinSupplyThm{family.Add(registry.ProofEntry{
	Name:    "ProbeJoinSupply",
	Key:     "prop_f015e9f2ffd149c1",
	Reading: "A context supplies the join of two probes at an argument exactly when it supplies both.",
	Deps: []registry.EntryLike{
		ProbeJoinOn,
		ProbeCostNonneg,
		ProbeCutRule,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F G:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "probe_supplied(K, ν, p, C, probe_join(K, F, G), f) ⇔ " +
			"probe_supplied(K, ν, p, C, F, f) ∧ probe_supplied(K, ν, p, C, G, f)",
	},
		"Attaching the join is attaching both readings, with the same seed values subtracted, "+
			"so its cost is the sum of two successive costs, each at least zero, in either order."),
})}

var ProbeDefectTriangle = probeDefectTriangleThm{family.Add(registry.ProofEntry{
	Name: "ProbeDefectTriangle",
	Key:  "prop_56636106810385cb",
	Reading: "Directed defects obey the triangle inequality: the defect " +
		"of H given F is at most that of G given F plus that of H given G.",
	Deps: []registry.EntryLike{
		ProbeDefectBound,
		ProbeDefectAttained,
		ProbeJoinSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G H:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"probe_on(K, ν, X, I, H)",
		},
		Conclusion: "probe_defect(K, p, H, F) ≤ probe_defect(K, p, G, F) + probe_defect(K, p, H, G)",
	},
		"On the port of F attach G and then H: the second step costs at most the defect of H "+
			"given G. Attach in the other order and drop the last cost, which is at least zero."),
})}

var ProbeLengthIncreasing = probeLengthIncreasingThm{family.Add(registry.ProofEntry{
	Name: "ProbeLengthIncreasing",
	Key:  "prop_868a7abffdc04a3b",
	Reading: "For G below F, the length of F exceeds the length of G by the directed " +
		"defect of F given G; so two comparable probes of one length are below each other.",
	Deps: []registry.EntryLike{
		ProbeJoinOn,
		cone_value.ConeValueReindex,
		cone_value.ConeValueRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"probe_below(K, p, G, F)",
		},
		Conclusion: "probe_length(K, p, F) - probe_length(K, p, G) = probe_defect(K, p, F, G)",
	},
		"The two joins, in either order, have one length: their contexts differ by a "+
			"renumbering of variables, a triangular change, and of legs, which maps at the single "+
			"sites undo. The join has the length of F because the defect of G given F is zero."),
})}

var ProbeReplaceBound = probeReplaceBoundThm{family.Add(registry.ProofEntry{
	Name: "ProbeReplaceBound",
	Key:  "prop_2dcae3e44540a36c",
	Reading: "At one argument in one context, the cost of G is " +
		"at most the cost of F plus the directed defect of G given F.",
	Deps: []registry.EntryLike{
		ProbeDefectBound,
		ProbeAttachExtension,
		ProbeOccurrenceSupplied,
		ProbeCostNonneg,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F G:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "probe_cost(K, p, C, G, f) ≤ probe_cost(K, p, C, F, f) + probe_defect(K, p, G, F)",
	},
		"Attach F(f) and then G(f): the second cost is at most the defect, "+
			"since the first attachment supplies its reading. In the other "+
			"order the total cost is the same and bounds the cost of G(f) alone."),
})}

var ProbeTransferOn = probeTransferOnThm{family.Add(registry.ProofEntry{
	Name: "ProbeTransferOn",
	Key:  "prop_84e5307fdcdddc33",
	Reading: "The transfer of a probe on X under a homomorphism from X to Y, with " +
		"upper bound a probe on Y of the same port sector, is a probe on Y with that sector.",
	Deps: []registry.EntryLike{
		ProbeJoinOn,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀B F:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, B)",
			"probe_on(K, ν, Y, I, F)",
			"group_homomorphism(X, Y, α)",
		},
		Conclusion: "probe_on(K, ν, Y, I, probe_transfer(K, α, B, F))",
	},
		"The port and the witness determine the witness and the quotient of the port by the "+
			"witness's image, so the separating taps of the two probes together tell the "+
			"assignments apart. The two port maps are homomorphisms of the group of assignments, "+
			"so shift, sign and shear act on each body by the same operation of its probe."),
})}

var ProbeTransferWitness = probeTransferWitnessThm{family.Add(registry.ProofEntry{
	Name: "ProbeTransferWitness",
	Key:  "prop_5d187096bc26ee06",
	Reading: "To supply a transfer at an argument f it is enough to have a witness g at which the " +
		"first probe is supplied, the second being supplied at the quotient of f by the image of g.",
	Deps: []registry.EntryLike{
		ProbeTransferOn,
		ProbeOccurrenceSupplied,
		ProbeCutRule,
		ProbeAttachExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀C:cone_context(A). " +
			"∀B F:cone_probe(A). " +
			"∀f g:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, B)",
			"probe_on(K, ν, Y, I, F)",
			"group_homomorphism(X, Y, α)",
			"probe_argument(C, Y, I, f)",
			"probe_argument(C, X, I, g)",
			"probe_supplied(K, ν, p, C, B, g)",
			"probe_supplied(K, ν, p, C, F, λx:(num → num). Y.mul(f(x), Y.inv(α(g(x)))))",
		},
		Conclusion: "probe_supplied(K, ν, p, C, probe_transfer(K, α, B, F), f)",
	},
		"Attach the two supplied readings with fresh seeds: together they are an occurrence of the "+
			"transfer at f, with the witness given by g. The occurrence supplies the transfer, and cut "+
			"removes the two attachments, the conclusion being about a value of the original context."),
})}

var ProbeTransferAttached = probeTransferAttachedThm{family.Add(registry.ProofEntry{
	Name: "ProbeTransferAttached",
	Key:  "prop_bd20bc2bf64d2b0f",
	Reading: "With a transfer attached at an argument f, the context supplies the first " +
		"probe at the fresh witness and the second at the quotient of f by the witness's image.",
	Deps: []registry.EntryLike{
		ProbeTransferOn,
		ProbeOccurrenceSupplied,
		ProbeAttachExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀C:cone_context(A). " +
			"∀B F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, B)",
			"probe_on(K, ν, Y, I, F)",
			"group_homomorphism(X, Y, α)",
			"probe_argument(C, Y, I, f)",
		},
		Conclusion: "probe_supplied(K, " +
			"    ν, " +
			"    p, " +
			"    probe_attach(K, C, probe_transfer(K, α, B, F), f), " +
			"    B, " +
			"    λx:(num → num). x(C.arity)) ∧ " +
			"probe_supplied(K, " +
			"    ν, " +
			"    p, " +
			"    probe_attach(K, C, probe_transfer(K, α, B, F), f), " +
			"    F, " +
			"    λx:(num → num). Y.mul(f(λi:num. COND(i < C.arity, x(i), 0)), Y.inv(α(x(C.arity)))))",
	},
		"The witness is the first fresh variable, of the port's sector. The attached body holds "+
			"the two bodies with the remaining fresh variables for seeds, so each reading occurs."),
})}

var ProbeMeetLattice = probeMeetLatticeThm{family.Add(registry.ProofEntry{
	Name: "ProbeMeetLattice",
	Key:  "prop_a16478fb30ba7b70",
	Reading: "The meet of two probes on one group and sector is a probe " +
		"below both and above every probe below both, and length is a valuation: " +
		"the lengths of join and meet sum to the lengths of the two probes.",
	Deps: []registry.EntryLike{
		ProbeTransferOn,
		ProbeTransferWitness,
		ProbeTransferAttached,
		ProbeOrderSupply,
		ProbeSuppliedSubgroup,
		ProbeConstantSupplied,
		ProbeCostInverse,
		cone_value.ConeValueReindex,
		cone_value.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
		},
		Conclusion: "probe_on(K, ν, X, I, probe_meet(K, F, G)) ∧ " +
			"probe_below(K, p, probe_meet(K, F, G), F) ∧ " +
			"probe_below(K, p, probe_meet(K, F, G), G) ∧ " +
			"(∀H:cone_probe(A). " +
			"    probe_on(K, ν, X, I, H) ∧ probe_below(K, p, H, F) ∧ probe_below(K, p, H, G) ⇒ " +
			"    probe_below(K, p, H, probe_meet(K, F, G))) ∧ " +
			"probe_length(K, p, probe_join(K, F, G)) + probe_length(K, p, probe_meet(K, F, G)) = " +
			"probe_length(K, p, F) + probe_length(K, p, G)",
	},
		"Given F at x take the witness x and the constant reading of G; given G at x take "+
			"the identity for witness: the meet is a lower bound. A lower bound is supplied at "+
			"the witness and at the quotient, hence at x. In the context of the meet replace "+
			"the port by its product with the witness: the two probes separate, so its cone "+
			"value is the sum of theirs. At the port fixed it is F with G attached at the "+
			"inverse of the port, which by the sign rule has the cone value of the join."),
})}

var ProbeModularLaw = probeModularLawThm{family.Add(registry.ProofEntry{
	Name: "ProbeModularLaw",
	Key:  "prop_566344827051e1e1",
	Reading: "The lattice of probes on one group and sector is modular: for U below W, the join " +
		"of U with the meet of V and W and the meet with W of the join of U and V are below each other.",
	Deps: []registry.EntryLike{
		ProbeMeetLattice,
		ProbeJoinSupply,
		ProbeLengthIncreasing,
		ProbeOrderSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀U V W:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, U)",
			"probe_on(K, ν, X, I, V)",
			"probe_on(K, ν, X, I, W)",
			"probe_below(K, p, U, W)",
		},
		Conclusion: "probe_below(K, " +
			"    p, " +
			"    probe_join(K, U, probe_meet(K, V, W)), " +
			"    probe_meet(K, probe_join(K, U, V), W)) ∧ " +
			"probe_below(K, p, probe_meet(K, probe_join(K, U, V), W), probe_join(K, U, probe_meet(K, V, W)))",
	},
		"The first comparison holds in any lattice. Apply the valuation identity twice to "+
			"each side: both have the length of U plus V plus W less the meet of U and V less "+
			"the join of V and W. Two comparable probes of one length are below each other."),
})}

var ProbeContraction = probeContractionThm{family.Add(registry.ProofEntry{
	Name:    "ProbeContraction",
	Key:     "prop_884de3b3e755f9",
	Reading: "Joining or meeting with a fixed probe does not increase a directed defect.",
	Deps: []registry.EntryLike{
		ProbeMeetLattice,
		ProbeLengthIncreasing,
		ProbeDefectAttained,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀U V W:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, U)",
			"probe_on(K, ν, X, I, V)",
			"probe_on(K, ν, X, I, W)",
		},
		Conclusion: "probe_defect(K, p, probe_join(K, V, U), probe_join(K, W, U)) ≤ " +
			"probe_defect(K, p, V, W) ∧ " +
			"probe_defect(K, p, probe_meet(K, V, U), probe_meet(K, W, U)) ≤ probe_defect(K, p, V, W)",
	},
		"For an increase from one probe to a larger one the increases of length after "+
			"joining with U and after meeting with U are at least zero and sum to the "+
			"original increase, by the valuation identity. Each operation is monotone, so the "+
			"image of the join of V and W is above the join of the images, and the defect of "+
			"the images is at most the increase from the image of W to the image of that join."),
})}

var ProbeCapacityDefect = probeCapacityDefectThm{family.Add(registry.ProofEntry{
	Name: "ProbeCapacityDefect",
	Key:  "prop_9b1ac61edf6702d",
	Reading: "For a probe above the tap at a floor, the capacity at the " +
		"floor is the directed defect of the probe given the tap, at least zero.",
	Deps: []registry.EntryLike{
		ProbeLengthIncreasing,
		ProbeDefectAttained,
		ProbeTapOn,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"a ∈ vec_plane",
			"probe_below(K, p, probe_tap(K, X, I, a), F)",
		},
		Conclusion: "probe_capacity(K, p, F, a) = probe_defect(K, p, F, probe_tap(K, X, I, a)) ∧ " +
			"&0 ≤ probe_capacity(K, p, F, a)",
	},
		"The difference of the lengths of two comparable probes "+
			"is the directed defect of the larger given the smaller."),
})}

var ProbeCapacityBound = probeCapacityBoundThm{family.Add(registry.ProofEntry{
	Name: "ProbeCapacityBound",
	Key:  "prop_dec9d51625170ff8",
	Reading: "For a probe above the tap at a floor, the cost of a " +
		"reading at an argument tapped at the floor is at most the capacity.",
	Deps: []registry.EntryLike{
		ProbeDefectBound,
		ProbeCapacityDefect,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"a ∈ vec_plane",
			"probe_below(K, p, probe_tap(K, X, I, a), F)",
			"probe_argument(C, X, I, f)",
			"probe_supplied(K, ν, p, C, probe_tap(K, X, I, a), f)",
		},
		Conclusion: "probe_cost(K, p, C, F, f) ≤ probe_capacity(K, p, F, a)",
	},
		"The context supplies the tap at the argument, so the cost "+
			"is at most the directed defect of the probe given the tap."),
})}

var ProbeCapacityFresh = probeCapacityFreshThm{family.Add(registry.ProofEntry{
	Name: "ProbeCapacityFresh",
	Key:  "prop_32276c450bbda550",
	Reading: "On a fresh variable ranging over the whole group with the " +
		"port sector, tapped only at the floor and independent of the rest " +
		"of the context, a probe above the floor costs exactly its capacity.",
	Deps: []registry.EntryLike{
		ProbeCapacityDefect,
		ProbeDefectAttained,
		cone_value.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"a ∈ vec_plane",
			"probe_below(K, p, probe_tap(K, X, I, a), F)",
		},
		Conclusion: "probe_cost(K, " +
			"    p, " +
			"    cone_product(K, C, cone_label(K, X.carrier, I, 1, λj:num. a)), " +
			"    F, " +
			"    λx:(num → num). x(C.arity)) = " +
			"probe_capacity(K, p, F, a)",
	},
		"The attached context is the product of the context with the context of "+
			"the tap with the probe attached at its port, and cone values add on "+
			"products, so the cost is the directed defect of the probe given the tap."),
})}

var ProbeListCostOrder = probeListCostOrderThm{family.Add(registry.ProofEntry{
	Name: "ProbeListCostOrder",
	Key:  "prop_df2f23ac9b5ca541",
	Reading: "The joint cost of a finite list of readings on values of a context does not " +
		"depend on the order of the list, and is at least the joint cost of each initial part.",
	Deps: []registry.EntryLike{
		ProbeCostNonneg,
		ProbeAttachExtension,
		cone_value.ConeValueReindex,
		cone_value.ConeValueRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num. " +
			"∀σ:(num → num). " +
			"∀j:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
			"∀i:num. i < k ⇒ σ(i) < k",
			"injective_on({i:num | i < k}, σ)",
			"j ≤ k",
		},
		Conclusion: "probe_list_cost(K, p, C, λi:num. F(σ(i)), λi:num. f(σ(i)), k) = " +
			"probe_list_cost(K, p, C, F, f, k) ∧ " +
			"probe_list_cost(K, p, C, F, f, j) ≤ probe_list_cost(K, p, C, F, f, k)",
	},
		"The context with all readings attached is the same in every order up to "+
			"a renumbering of variables and legs, since every argument is a value of "+
			"the original context, and the seed values subtracted are the same. The "+
			"joint cost is the sum of the successive costs, each at least zero."),
})}

var ProbeListDeficit = probeListDeficitThm{family.Add(registry.ProofEntry{
	Name: "ProbeListDeficit",
	Key:  "prop_cc72bb8bad5c2895",
	Reading: "For a list of readings with floors, each probe above " +
		"the tap at its floor and each argument tapped there, the deficit " +
		"is at least zero and does not decrease when readings are adjoined.",
	Deps: []registry.EntryLike{
		ProbeCapacityBound,
		ProbeListCostOrder,
		cone_value.ConeExtensionCompose,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num. " +
			"∀a:(num → num → real). " +
			"∀j:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
			"∀i:num. " +
				"    i < k ⇒ " +
				"    a(i) ∈ vec_plane ∧ " +
				"    probe_below(K, p, probe_tap(K, X(i), I(i), a(i)), F(i)) ∧ " +
				"    probe_supplied(K, ν, p, C, probe_tap(K, X(i), I(i), a(i)), f(i))",
			"j ≤ k",
		},
		Conclusion: "&0 ≤ probe_list_deficit(K, p, C, F, f, a, j) ∧ " +
			"probe_list_deficit(K, p, C, F, f, a, j) ≤ probe_list_deficit(K, p, C, F, f, a, k)",
	},
		"Each successive cost is at most the capacity of its probe, because the context after the "+
			"earlier attachments extends the original one and still supplies the floor tap of the argument."),
})}

var ProbeListSubprobes = probeListSubprobesThm{family.Add(registry.ProofEntry{
	Name: "ProbeListSubprobes",
	Key:  "prop_69b14acf8baccc3a",
	Reading: "Lowering the probes of a list does not increase its deficit " +
		"at any floors; so a list of zero deficit keeps zero deficit under " +
		"passing to fewer readings and to smaller probes above the floors.",
	Deps: []registry.EntryLike{
		ProbeListCostOrder,
		ProbeReplaceBound,
		ProbeLengthIncreasing,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num. " +
			"∀G:(num → cone_probe(A)). " +
			"∀a:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), G(i)) ∧ probe_below(K, p, G(i), F(i))",
		},
		Conclusion: "probe_list_deficit(K, p, C, G, f, a, k) ≤ probe_list_deficit(K, p, C, F, f, a, k)",
	},
		"Replace one probe at a time, the unchanged readings attached first: restoring "+
			"the larger probe costs at most its directed defect given the smaller one, which "+
			"is the difference of their lengths and so of their capacities at one floor."),
})}

var ProbePullOn = probePullOnThm{family.Add(registry.ProofEntry{
	Name: "ProbePullOn",
	Key:  "prop_d0f50601be55da7d",
	Reading: "The pull of a probe on Y along a homomorphism from a " +
		"finite abelian group X, at a floor, is a probe on X with the same " +
		"port sector and the same seed value, above the tap at the floor.",
	Deps: []registry.EntryLike{
		ProbeAttachExtension,
		ProbeTapOn,
		ProbeExplicitTapSupplied,
		ProbeOrderSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀a:(num → real). " +
			"∀F:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"group_homomorphism(X, Y, α)",
			"a ∈ vec_plane",
			"probe_on(K, ν, Y, I, F)",
		},
		Conclusion: "probe_on(K, ν, X, I, probe_pull(K, α, X, a, F)) ∧ " +
			"probe_seed_value(K, p, probe_pull(K, α, X, a, F)) = probe_seed_value(K, p, F) ∧ " +
			"probe_below(K, p, probe_tap(K, X, I, a), probe_pull(K, α, X, a, F))",
	},
		"The floor tap separates the port even where the homomorphism has a kernel, and the "+
			"symmetries act on the tap by permutations and on the body by the operations of the "+
			"probe at the image. At the port fixed the floor tap is a constant factor of value "+
			"zero. The context of the pull has an explicit tap of its port at the floor."),
})}

var ProbePullReading = probePullReadingThm{family.Add(registry.ProofEntry{
	Name: "ProbePullReading",
	Key:  "prop_62801d7fcd23db5b",
	Reading: "At an argument tapped at the floor, the pull of a probe and the " +
		"probe at the image of the argument have one cost and are supplied together.",
	Deps: []registry.EntryLike{
		ProbePullOn,
		ProbeCutRule,
		ProbeAttachExtension,
		ProbeOccurrenceSupplied,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀a:(num → real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"group_homomorphism(X, Y, α)",
			"a ∈ vec_plane",
			"probe_on(K, ν, Y, I, F)",
			"probe_argument(C, X, I, f)",
			"probe_supplied(K, ν, p, C, probe_tap(K, X, I, a), f)",
		},
		Conclusion: "probe_cost(K, p, C, probe_pull(K, α, X, a, F), f) = " +
			"probe_cost(K, p, C, F, λx:(num → num). α(f(x))) ∧ " +
			"(probe_supplied(K, ν, p, C, probe_pull(K, α, X, a, F), f) ⇔ " +
			"    probe_supplied(K, ν, p, C, F, λx:(num → num). α(f(x))))",
	},
		"The pull's attachment is the floor tap and the probe at the image, with the same seed "+
			"value. The floor tap costs nothing in every extension, before or after the other reading."),
})}

var ProbePullJoin = probePullJoinThm{family.Add(registry.ProofEntry{
	Name:    "ProbePullJoin",
	Key:     "prop_bf8e0b7baae5a2c7",
	Reading: "Pull preserves joins: the pull of a join and the join of the pulls are below each other.",
	Deps: []registry.EntryLike{
		ProbePullReading,
		ProbeJoinSupply,
		ProbeOrderSupply,
		ProbePullOn,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀a:(num → real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"group_homomorphism(X, Y, α)",
			"a ∈ vec_plane",
			"probe_on(K, ν, Y, I, F)",
			"probe_on(K, ν, Y, I, G)",
		},
		Conclusion: "probe_below(K, " +
			"    p, " +
			"    probe_pull(K, α, X, a, probe_join(K, F, G)), " +
			"    probe_join(K, probe_pull(K, α, X, a, F), probe_pull(K, α, X, a, G))) ∧ " +
			"probe_below(K, " +
			"    p, " +
			"    probe_join(K, probe_pull(K, α, X, a, F), probe_pull(K, α, X, a, G)), " +
			"    probe_pull(K, α, X, a, probe_join(K, F, G)))",
	},
		"Each side supplies the floor tap, so it is enough to compare "+
			"supply at arguments tapped at the floor, where the pull of a probe "+
			"is the probe at the image and supply of a join is supply of both."),
})}

var ProbePullContracts = probePullContractsThm{family.Add(registry.ProofEntry{
	Name: "ProbePullContracts",
	Key:  "prop_4794be4145c0d236",
	Reading: "Pull does not increase a directed defect, nor, " +
		"for a probe above the floor, the capacity at the floor.",
	Deps: []registry.EntryLike{
		ProbePullReading,
		ProbeDefectBound,
		ProbeDefectAttained,
		ProbeCapacityDefect,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀a:(num → real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"group_homomorphism(X, Y, α)",
			"a ∈ vec_plane",
			"probe_on(K, ν, Y, I, F)",
			"probe_on(K, ν, Y, I, G)",
		},
		Conclusion: "probe_defect(K, p, probe_pull(K, α, X, a, G), probe_pull(K, α, X, a, F)) ≤ " +
			"probe_defect(K, p, G, F) ∧ " +
			"(probe_below(K, p, probe_tap(K, Y, I, a), F) ⇒ " +
			"    probe_capacity(K, p, probe_pull(K, α, X, a, F), a) ≤ probe_capacity(K, p, F, a))",
	},
		"Test in the context of the pull of F at its port, which is tapped at the "+
			"floor: attaching the pull of G costs what attaching G at the image costs, "+
			"and F is supplied at the image. For the capacity take the tap at the floor "+
			"for F, whose pull is below and above the tap at the floor on X, and F for G."),
})}

var ProbePullSurjective = probePullSurjectiveThm{family.Add(registry.ProofEntry{
	Name: "ProbePullSurjective",
	Key:  "prop_a1c46c9b1be8f7bf",
	Reading: "Along a surjective homomorphism, pull preserves the capacity of " +
		"every probe above the floor and the directed defect of every two of them.",
	Deps: []registry.EntryLike{
		ProbePullContracts,
		ProbePullJoin,
		ProbeCapacityFresh,
		ProbePullReading,
		cone_value.ConeValueReindex,
		cone_value.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀a:(num → real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"group_homomorphism(X, Y, α)",
			"a ∈ vec_plane",
			"image(α, X.carrier) = Y.carrier",
			"probe_on(K, ν, Y, I, F)",
			"probe_on(K, ν, Y, I, G)",
			"probe_below(K, p, probe_tap(K, Y, I, a), F)",
			"probe_below(K, p, probe_tap(K, Y, I, a), G)",
		},
		Conclusion: "probe_capacity(K, p, probe_pull(K, α, X, a, F), a) = probe_capacity(K, p, F, a) ∧ " +
			"probe_defect(K, p, probe_pull(K, α, X, a, G), probe_pull(K, α, X, a, F)) = " +
			"probe_defect(K, p, G, F)",
	},
		"Choose a section of the homomorphism and write a fresh variable of X as the "+
			"section of a fresh variable of Y times a fresh variable of the kernel, all of the "+
			"port sector: a change of variables under which the floor tap is equivalent to the "+
			"two floor taps. The kernel variable is independent of the reading at the image and "+
			"cancels from the cost. Defects are differences of capacities of a join and a probe."),
})}

var ProbeTransferGreatest = probeTransferGreatestThm{family.Add(registry.ProofEntry{
	Name: "ProbeTransferGreatest",
	Key:  "prop_f1b64ca47be8a442",
	Reading: "For probes B on X and F on Y above the floor, the transfer of B under " +
		"a homomorphism with upper bound F is above the floor, below F, with pull below " +
		"B, and above every such probe; its pull is the meet of B with the pull of F, " +
		"and its length is that of F less the directed defect of the pull of F given B.",
	Deps: []registry.EntryLike{
		ProbeTransferOn,
		ProbeTransferWitness,
		ProbeTransferAttached,
		ProbeMeetLattice,
		ProbePullReading,
		ProbeOrderSupply,
		ProbeSuppliedSubgroup,
		cone_value.ConeValueReindex,
		cone_value.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀a:(num → real). " +
			"∀B F:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"group_homomorphism(X, Y, α)",
			"a ∈ vec_plane",
			"probe_on(K, ν, X, I, B)",
			"probe_on(K, ν, Y, I, F)",
			"probe_below(K, p, probe_tap(K, X, I, a), B)",
			"probe_below(K, p, probe_tap(K, Y, I, a), F)",
		},
		Conclusion: "probe_below(K, p, probe_tap(K, Y, I, a), probe_transfer(K, α, B, F)) ∧ " +
			"probe_below(K, p, probe_transfer(K, α, B, F), F) ∧ " +
			"probe_below(K, p, probe_pull(K, α, X, a, probe_transfer(K, α, B, F)), B) ∧ " +
			"(∀G:cone_probe(A). " +
			"    probe_on(K, ν, Y, I, G) ∧ " +
			"    probe_below(K, p, probe_tap(K, Y, I, a), G) ∧ " +
			"    probe_below(K, p, G, F) ∧ " +
			"    probe_below(K, p, probe_pull(K, α, X, a, G), B) ⇒ " +
			"    probe_below(K, p, G, probe_transfer(K, α, B, F))) ∧ " +
			"probe_below(K, " +
			"    p, " +
			"    probe_pull(K, α, X, a, probe_transfer(K, α, B, F)), " +
			"    probe_meet(K, B, probe_pull(K, α, X, a, F))) ∧ " +
			"probe_below(K, " +
			"    p, " +
			"    probe_meet(K, B, probe_pull(K, α, X, a, F)), " +
			"    probe_pull(K, α, X, a, probe_transfer(K, α, B, F))) ∧ " +
			"probe_length(K, p, probe_transfer(K, α, B, F)) = " +
			"probe_length(K, p, F) - probe_defect(K, p, probe_pull(K, α, X, a, F), B)",
	},
		"The two witness readings supply floor taps of the witness and of the quotient, hence of the "+
			"port; the identity for witness shows the transfer below F. At an argument tapped at the "+
			"floor the witness conditions of the pull of the transfer are those of the meet. A probe "+
			"below F with pull below B is supplied at the image of the witness and at the quotient, hence "+
			"at the port. Replacing the port by its product with the image of the witness separates the "+
			"two probes, and at the port fixed the context is B with the pull of F attached."),
})}

var ProbePullInterval = probePullIntervalThm{family.Add(registry.ProofEntry{
	Name: "ProbePullInterval",
	Key:  "prop_3eb53674c1e782d7",
	Reading: "If pull preserves the difference of lengths of two probes F₀ below F₁ " +
		"above the floor, it preserves the directed defect of every two probes between " +
		"them, and every probe between the two pulls is, up to being below each other, " +
		"the pull of its transfer with upper bound F₁, which lies between F₀ and F₁.",
	Deps: []registry.EntryLike{
		ProbePullContracts,
		ProbePullJoin,
		ProbeTransferGreatest,
		ProbeLengthIncreasing,
		ProbeDefectTriangle,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀a:(num → real). " +
			"∀F₀ F₁:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"group_homomorphism(X, Y, α)",
			"a ∈ vec_plane",
			"probe_on(K, ν, Y, I, F₀)",
			"probe_on(K, ν, Y, I, F₁)",
			"probe_below(K, p, probe_tap(K, Y, I, a), F₀)",
			"probe_below(K, p, F₀, F₁)",
			"probe_length(K, p, probe_pull(K, α, X, a, F₁)) - " +
				"probe_length(K, p, probe_pull(K, α, X, a, F₀)) = " +
				"probe_length(K, p, F₁) - probe_length(K, p, F₀)",
		},
		Conclusion: "(∀G H:cone_probe(A). " +
			"    probe_on(K, ν, Y, I, G) ∧ " +
			"    probe_on(K, ν, Y, I, H) ∧ " +
			"    probe_below(K, p, F₀, G) ∧ " +
			"    probe_below(K, p, G, F₁) ∧ " +
			"    probe_below(K, p, F₀, H) ∧ " +
			"    probe_below(K, p, H, F₁) ⇒ " +
			"    probe_defect(K, p, probe_pull(K, α, X, a, H), probe_pull(K, α, X, a, G)) = " +
			"    probe_defect(K, p, H, G)) ∧ " +
			"(∀B:cone_probe(A). " +
			"    probe_on(K, ν, X, I, B) ∧ " +
			"    probe_below(K, p, probe_pull(K, α, X, a, F₀), B) ∧ " +
			"    probe_below(K, p, B, probe_pull(K, α, X, a, F₁)) ⇒ " +
			"    probe_below(K, p, F₀, probe_transfer(K, α, B, F₁)) ∧ " +
			"    probe_below(K, p, probe_transfer(K, α, B, F₁), F₁) ∧ " +
			"    probe_below(K, p, probe_pull(K, α, X, a, probe_transfer(K, α, B, F₁)), B) ∧ " +
			"    probe_below(K, p, B, probe_pull(K, α, X, a, probe_transfer(K, α, B, F₁))))",
	},
		"Pull can only shorten an increase of length. Split the whole increase at the "+
			"ends of a subinterval: equality for the total forces equality for each piece, "+
			"and pull preserves joins, so it preserves the defect of every pair and reflects "+
			"the order. For a probe between the pulls the transfer is the greatest probe "+
			"below the upper end with pull below it, hence above the lower end, and its pull "+
			"is the meet of the probe with the pull of the upper end, which is the probe."),
})}

var ProbeTapDefect = probeTapDefectThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapDefect",
	Key:  "prop_9366a0f84aff6060",
	Reading: "The directed defect of the tap at b given the tap at a is the increase of " +
		"the width in the sector from {a} to {a, b}, times the logarithm of the group's order.",
	Deps: []registry.EntryLike{
		ProbeTapOn,
		cone_value.ConeLabelValue,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
		},
		Conclusion: "probe_defect(K, p, probe_tap(K, X, I, b), probe_tap(K, X, I, a)) = " +
			"(sector_width(I, {a, b}) - sector_width(I, {a})) * log(&card(X.carrier))",
	},
		"The join of the two taps is the port tapped at both sites, with seed value zero, so "+
			"its length is the width of the pair in the sector times the logarithm of the order."),
})}

var ProbeLengthTranslation = probeLengthTranslationThm{family.Add(registry.ProofEntry{
	Name: "ProbeLengthTranslation",
	Key:  "prop_cc376cc599203d3",
	Reading: "A probe translated by a vector is a probe; its length grows by the " +
		"width of the vector in the port sector times the logarithm of the group's " +
		"order, and translating two probes together keeps their directed defect.",
	Deps: []registry.EntryLike{
		cone_value.ConeValueTranslation,
		ProbeJoinOn,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A). " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"v ∈ vec_plane",
		},
		Conclusion: "probe_on(K, ν, X, I, probe_translate(F, v)) ∧ " +
			"probe_length(K, p, probe_translate(F, v)) = " +
			"probe_length(K, p, F) + sector_width(I, {v}) * log(&card(X.carrier)) ∧ " +
			"probe_defect(K, p, probe_translate(G, v), probe_translate(F, v)) = probe_defect(K, p, G, F)",
	},
		"The symmetries are carried by the translated sites. In the difference of "+
			"the cone value and the seed value only the port's term of the translation "+
			"formula remains. The join of the translates is the translate of the join."),
})}
