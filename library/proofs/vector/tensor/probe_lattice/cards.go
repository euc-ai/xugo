// cards.go — the statements of the chapter that stand without a proof, each with the note its proof is to follow.

package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/registry"
)

var ProbeCutRule = probeCutRuleThm{family.Add(registry.ProofEntry{
	Name: "ProbeCutRule",
	Key:  "prop_4d007a210018a2c",
	Reading: "If a context supplies F(f), and with F(f) attached supplies " +
		"G(g) for a value g of the context, then the context supplies G(g).",
	Deps: []registry.EntryLike{
		ProbeCostNonneg,
		cone_probe.ProbeAttachExtension,
		cone_context.ConeExtensionCompose,
		cone_reindex.ConeValueReindex,
		cone_restriction.ConeValueRestriction,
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
			"probe_supplied(K, ν, p, probe_attach(K, C, F, f), G, λx:(num → num). g(«old»(x)))",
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
		cone_probe.ProbeAttachExtension,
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

var ProbeSuppliedSubgroup = probeSuppliedSubgroupThm{family.Add(registry.ProofEntry{
	Name: "ProbeSuppliedSubgroup",
	Key:  "prop_80a97fe86fa2155",
	Reading: "The arguments at which a context supplies a probe are closed " +
		"under quotients, so they form a subgroup of the admissible arguments.",
	Deps: []registry.EntryLike{
		ProbeSuppliedShift,
		ProbeCostInverse,
		cone_context.ConeExtensionCompose,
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

var ProbeExplicitTapSupplied = probeExplicitTapSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ProbeExplicitTapSupplied",
	Key:  "prop_28cf0473bae3beeb",
	Reading: "A context with an explicit tap of a value at a site supplies the tap " +
		"probe of that value there, whatever group and valid type the value is given.",
	Deps: []registry.EntryLike{
		ProbeOccurrenceSupplied,
		cone_probe.ProbeTapOn,
		cone_restriction.ConeValueRestriction,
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
		"difference from it lies in the rear cone of the value's sector.",
	Deps: []registry.EntryLike{
		cone_tap_bound.ConeTapCopyFree,
		cone_tap.ConeTapMonotone,
		cone_probe.ProbeAttachTapSwap,
		cone_probe.ProbeTapOn,
		cone_probe.ProbeAttachExtension,
		ProbeCostNonneg,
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
		"Work in an extension E. The tap of f at a is supplied, so E with it attached has the "+
			"value of E, and there the tap at a is explicit. The site b does not raise the support "+
			"function at any slope of the sector, so a copy of that explicit tap at b costs nothing "+
			"(ConeTapCopyFree). Taps commute (ProbeAttachTapSwap) and one more tap does not lower a "+
			"value (ConeTapMonotone), so E with the tap at b is worth at most E with both taps, "+
			"which is E with the tap at a, which is E. The cost is at least zero (ProbeCostNonneg)."),
})}

var ProbeLowTapSupplied = probeLowTapSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLowTapSupplied",
	Key:  "prop_eff3b4370f09ab37",
	Reading: "Every value of a context is tapped at " +
		"every point of the vertical axis that is low enough.",
	Deps: []registry.EntryLike{
		cone_tap_bound.ConeLowTapFree,
		cone_probe.ProbeTapOn,
		cone_probe.ProbeAttachExtension,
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
		"ConeLowTapFree gives a height below which a tap of f leaves the cone value of "+
			"C, and of every extension with f read at the old part, unchanged. Attaching "+
			"the probe's tap at the point (0, c) is that tap of f with a seed value of zero "+
			"(ProbeTapOn), so for c below that height its cost is zero in every extension."),
})}

var ProbeHighTapSupplies = probeHighTapSuppliesThm{family.Add(registry.ProofEntry{
	Name: "ProbeHighTapSupplies",
	Key:  "prop_61a043641f5df50e",
	Reading: "For every probe there is a height at and above which a tap of an " +
		"admissible argument on the vertical axis supplies the probe at that argument.",
	Deps: []registry.EntryLike{
		ProbeExplicitTapControls,
		ProbeTranslateOrigin,
		cone_probe.ProbeAttachTapSwap,
		cone_probe.ProbeTapOn,
		cone_probe.ProbeAttachExtension,
		ProbeCostNonneg,
		cone_tap.ConeTapMonotone,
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
		"Take b from ProbeExplicitTapControls at the translation zero "+
			"(ProbeTranslateOrigin). In an extension E the supplied tap of f at (0, c), c ≥ b, "+
			"costs nothing, and in E with that tap attached the tap is explicit, so the reading "+
			"of F costs nothing there. The reading in E is worth at most the reading in E with "+
			"the tap (one more tap, ConeTapMonotone, moved past F's legs by ProbeAttachTapSwap), "+
			"which is E with the tap, which is E. The cost is at least zero (ProbeCostNonneg)."),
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
	Key:  "prop_2dea6371698ac3b0",
	Reading: "Reading a probe at the product of a value of one context with a value of a separate " +
		"context costs at least as much as reading it at the first value in the first context alone.",
	Deps: []registry.EntryLike{
		ProbeSuppliedShift,
		ProbeLowTapSupplied,
		ProbeHighTapSupplies,
		cone_translation.ConeValueConvex,
		cone_translation.ConeValueTranslation,
		cone_product.ConeValueProduct,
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
			"    λx:(num → num). X.mul(f(«old»(x)), g(λi:num. x(C.arity + i))))",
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
		cone_reindex.ConeValueReindex,
		cone_product.ConeValueProduct,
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
		cone_context.ConeExtensionCompose,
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
		cone_probe.ProbeTapOn,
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

var ProbeReplaceBound = probeReplaceBoundThm{family.Add(registry.ProofEntry{
	Name: "ProbeReplaceBound",
	Key:  "prop_2dcae3e44540a36c",
	Reading: "At one argument in one context, the cost of G is " +
		"at most the cost of F plus the directed defect of G given F.",
	Deps: []registry.EntryLike{
		ProbeDefectBound,
		cone_probe.ProbeAttachExtension,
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

var ProbeTransferWitness = probeTransferWitnessThm{family.Add(registry.ProofEntry{
	Name: "ProbeTransferWitness",
	Key:  "prop_5d187096bc26ee06",
	Reading: "To supply a transfer at an argument f it is enough to have a witness g at which the " +
		"first probe is supplied, the second being supplied at the quotient of f by the image of g.",
	Deps: []registry.EntryLike{
		ProbeTransferOn,
		ProbeOccurrenceSupplied,
		ProbeCutRule,
		cone_probe.ProbeAttachExtension,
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
	Key:  "prop_fdcbf77f65e2d615",
	Reading: "With a transfer attached at an argument f, the context supplies the first " +
		"probe at the fresh witness and the second at the quotient of f by the witness's image.",
	Deps: []registry.EntryLike{
		ProbeTransferOn,
		ProbeOccurrenceSupplied,
		cone_probe.ProbeAttachExtension,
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
			"    λx:(num → num). Y.mul(f(«old»(x)), Y.inv(α(x(C.arity)))))",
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
		cone_reindex.ConeValueReindex,
		cone_product.ConeValueProduct,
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
	Key:  "prop_b09215e576486b50",
	Reading: "The lattice of probes on one group and sector is modular: for U below W, the join " +
		"of U with the meet of V and W and the meet with W of the join of U and V are below each other.",
	Deps: []registry.EntryLike{
		ProbeMeetLattice,
		ProbeJoinSupply,
		ProbeLengthIncreasing,
		ProbeEqualLengthEquivalent,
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
		Conclusion: "probe_equivalent(K, " +
			"    p, " +
			"    probe_join(K, U, probe_meet(K, V, W)), " +
			"    probe_meet(K, probe_join(K, U, V), W))",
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
	Key:  "prop_5694fec507dd3a67",
	Reading: "For a probe above the tap at a floor, the capacity at the " +
		"floor is the directed defect of the probe given the tap, at least zero.",
	Deps: []registry.EntryLike{
		ProbeLengthIncreasing,
		ProbeDefectAttained,
		cone_probe.ProbeTapOn,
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
			"probe_above_floor(K, p, X, I, a, F)",
		},
		Conclusion: "probe_capacity(K, p, F, a) = probe_defect(K, p, F, probe_tap(K, X, I, a)) ∧ " +
			"&0 ≤ probe_capacity(K, p, F, a)",
	},
		"The difference of the lengths of two comparable probes "+
			"is the directed defect of the larger given the smaller."),
})}

var ProbeCapacityBound = probeCapacityBoundThm{family.Add(registry.ProofEntry{
	Name: "ProbeCapacityBound",
	Key:  "prop_cb23f6e14c7f2ac5",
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
			"probe_above_floor(K, p, X, I, a, F)",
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
	Key:  "prop_340342d004163c88",
	Reading: "On a fresh variable ranging over the whole group with the " +
		"port sector, tapped only at the floor and independent of the rest " +
		"of the context, a probe above the floor costs exactly its capacity.",
	Deps: []registry.EntryLike{
		ProbeCapacityDefect,
		ProbeDefectAttained,
		cone_product.ConeValueProduct,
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
			"probe_above_floor(K, p, X, I, a, F)",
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
		cone_probe.ProbeAttachExtension,
		cone_reindex.ConeValueReindex,
		cone_restriction.ConeValueRestriction,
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
	Key:  "prop_83efa03ba8fb9aa8",
	Reading: "For a list of readings with floors, each probe above " +
		"the tap at its floor and each argument tapped there, the deficit " +
		"is at least zero and does not decrease when readings are adjoined.",
	Deps: []registry.EntryLike{
		ProbeCapacityBound,
		ProbeListCostOrder,
		cone_context.ConeExtensionCompose,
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
				"    probe_above_floor(K, p, X(i), I(i), a(i), F(i)) ∧ " +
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
	Key:  "prop_24aec7f545dbbb1d",
	Reading: "The pull of a probe on Y along a homomorphism from a " +
		"finite abelian group X, at a floor, is a probe on X with the same " +
		"port sector and the same seed value, above the tap at the floor.",
	Deps: []registry.EntryLike{
		cone_probe.ProbeAttachExtension,
		cone_probe.ProbeTapOn,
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
			"probe_above_floor(K, p, X, I, a, probe_pull(K, α, X, a, F))",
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
		cone_probe.ProbeAttachExtension,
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
	Key:     "prop_741ebf86203fe328",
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
		Conclusion: "probe_equivalent(K, " +
			"    p, " +
			"    probe_pull(K, α, X, a, probe_join(K, F, G)), " +
			"    probe_join(K, probe_pull(K, α, X, a, F), probe_pull(K, α, X, a, G)))",
	},
		"Each side supplies the floor tap, so it is enough to compare "+
			"supply at arguments tapped at the floor, where the pull of a probe "+
			"is the probe at the image and supply of a join is supply of both."),
})}

var ProbePullContracts = probePullContractsThm{family.Add(registry.ProofEntry{
	Name: "ProbePullContracts",
	Key:  "prop_54e0c8650933164d",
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
			"(probe_above_floor(K, p, Y, I, a, F) ⇒ " +
			"    probe_capacity(K, p, probe_pull(K, α, X, a, F), a) ≤ probe_capacity(K, p, F, a))",
	},
		"Test in the context of the pull of F at its port, which is tapped at the "+
			"floor: attaching the pull of G costs what attaching G at the image costs, "+
			"and F is supplied at the image. For the capacity take the tap at the floor "+
			"for F, whose pull is below and above the tap at the floor on X, and F for G."),
})}

var ProbePullSurjective = probePullSurjectiveThm{family.Add(registry.ProofEntry{
	Name: "ProbePullSurjective",
	Key:  "prop_4fc52384ac6bd1b3",
	Reading: "Along a surjective homomorphism, pull preserves the capacity of " +
		"every probe above the floor and the directed defect of every two of them.",
	Deps: []registry.EntryLike{
		ProbePullContracts,
		ProbePullJoin,
		ProbeCapacityFresh,
		ProbePullReading,
		cone_reindex.ConeValueReindex,
		cone_product.ConeValueProduct,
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
			"image(α, X.carrier) = Y.carrier",
			"probe_on(K, ν, Y, I, F)",
			"probe_on(K, ν, Y, I, G)",
			"probe_above_floor(K, p, Y, I, a, F)",
			"probe_above_floor(K, p, Y, I, a, G)",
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
	Key:  "prop_1709a898126e4db7",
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
		cone_reindex.ConeValueReindex,
		cone_product.ConeValueProduct,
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
			"probe_on(K, ν, X, I, B)",
			"probe_on(K, ν, Y, I, F)",
			"probe_above_floor(K, p, X, I, a, B)",
			"probe_above_floor(K, p, Y, I, a, F)",
		},
		Conclusion: "probe_above_floor(K, p, Y, I, a, probe_transfer(K, α, B, F)) ∧ " +
			"probe_below(K, p, probe_transfer(K, α, B, F), F) ∧ " +
			"probe_below(K, p, probe_pull(K, α, X, a, probe_transfer(K, α, B, F)), B) ∧ " +
			"(∀G:cone_probe(A). " +
			"    probe_on(K, ν, Y, I, G) ∧ " +
			"    probe_above_floor(K, p, Y, I, a, G) ∧ " +
			"    probe_below(K, p, G, F) ∧ " +
			"    probe_below(K, p, probe_pull(K, α, X, a, G), B) ⇒ " +
			"    probe_below(K, p, G, probe_transfer(K, α, B, F))) ∧ " +
			"probe_equivalent(K, " +
			"    p, " +
			"    probe_pull(K, α, X, a, probe_transfer(K, α, B, F)), " +
			"    probe_meet(K, B, probe_pull(K, α, X, a, F))) ∧ " +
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
	Key:  "prop_a1db04a5b02d484f",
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
			"probe_on(K, ν, Y, I, F₀)",
			"probe_on(K, ν, Y, I, F₁)",
			"probe_above_floor(K, p, Y, I, a, F₀)",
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
			"    probe_equivalent(K, p, probe_pull(K, α, X, a, probe_transfer(K, α, B, F₁)), B))",
	},
		"Pull can only shorten an increase of length. Split the whole increase at the "+
			"ends of a subinterval: equality for the total forces equality for each piece, "+
			"and pull preserves joins, so it preserves the defect of every pair and reflects "+
			"the order. For a probe between the pulls the transfer is the greatest probe "+
			"below the upper end with pull below it, hence above the lower end, and its pull "+
			"is the meet of the probe with the pull of the upper end, which is the probe."),
})}
