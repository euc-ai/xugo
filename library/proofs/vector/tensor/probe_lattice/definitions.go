// definitions.go — the definitional layer of the probe lattice: the readings a context supplies,
// the join of two probes, the directed defect, one probe below another, two probes below each
// other, a probe above the tap at a floor, the transfer of a probe, the meet, the pull of a probe,
// the capacity at a point, and lists of probes with their attachment, cost, deficit and join, and
// the correction.

package probe_lattice

import (
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeSuppliedDef — the context C supplies the reading F(f), over the
// field K with the valuation -ν: its cost is zero in every extension of C
// over K and ν, the value f read at the old part of the assignment.
var ProbeSuppliedDef = probeSuppliedDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeSuppliedDef",
	Key:   "prop_b52f7f071a1dc380",
	Const: "probe_supplied",
	Type: "field_ops(A) → " +
		"(A → real) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_context(A) → " +
		"cone_probe(A) → " +
		"((num → num) → num) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"    probe_supplied(K, ν, p, C, F, f) ⇔ " +
			"    ∀E:cone_context(A). ∀u:(num → num). " +
			"        cone_extension(K, ν, C, E, u) ⇒ " +
			"        probe_cost(K, p, E, F, λx:(num → num). f(cone_assignment_pull(C.arity, u, x))) = &0",
	},
	Reading: "A context extends itself along the identity, so a supplied reading costs " +
		"nothing in the context itself. A context that is no context has no extension and " +
		"supplies everything, so the statements about supply carry the context hypothesis. The " +
		"extensions may have legs indexed by all natural numbers, whose decay is read with ν.",
})}

// ProbeJoinDef — the join of two probes on one group and sector: both
// read on a common port with independent seeds, the reading of G attached
// to the context of F at its port.
var ProbeJoinDef = probeJoinDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeJoinDef",
	Key:   "prop_82c995017d6b2f83",
	Const: "probe_join",
	Type:  "field_ops(A) → cone_probe(A) → cone_probe(A) → cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀F G:cone_probe(A). " +
			"    probe_join(K, F, G) = " +
			"    cone_probe_of(probe_attach(K, F.context, G, λx:(num → num). x(0)), " +
			"        λi:num. COND(i < F.context.arity, F.group(i), G.group(i - F.context.arity + 1)))",
	},
})}

// ProbeDefectDef — the directed defect of G given F: the length of their
// join less the length of F.
var ProbeDefectDef = probeDefectDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeDefectDef",
	Key:   "prop_57f4bef6ef30d707",
	Const: "probe_defect",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_probe(A) → " +
		"cone_probe(A) → " +
		"real",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀G F:cone_probe(A). " +
			"    probe_defect(K, p, G, F) = probe_length(K, p, probe_join(K, F, G)) - probe_length(K, p, F)",
	},
	Deps: []registry.EntryLike{ProbeJoinDef},
})}

// ProbeBelowDef — G is below F in the order of probes: the directed
// defect of G given F is zero.
var ProbeBelowDef = probeBelowDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeBelowDef",
	Key:   "prop_46d5e1887e8a62e7",
	Const: "probe_below",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_probe(A) → " +
		"cone_probe(A) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀G F:cone_probe(A). " +
			"    probe_below(K, p, G, F) ⇔ probe_defect(K, p, G, F) = &0",
	},
	Deps: []registry.EntryLike{ProbeDefectDef},
})}

// ProbeEquivalentDef — F and G are equivalent probes: each is below the
// other.
var ProbeEquivalentDef = probeEquivalentDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeEquivalentDef",
	Key:   "prop_51e4e5fd47ac1724",
	Const: "probe_equivalent",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_probe(A) → " +
		"cone_probe(A) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀F G:cone_probe(A). " +
			"    probe_equivalent(K, p, F, G) ⇔ probe_below(K, p, F, G) ∧ probe_below(K, p, G, F)",
	},
	Deps: []registry.EntryLike{ProbeBelowDef},
})}

// ProbeAboveFloorDef — F is above the floor a on the group X and the
// sector I: a is a point of the plane and the tap at a on X and I is
// below F.
var ProbeAboveFloorDef = probeAboveFloorDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeAboveFloorDef",
	Key:   "prop_6e753cac0e678316",
	Const: "probe_above_floor",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"group_ops(num) → " +
		"prod(real, real) → " +
		"(num → real) → " +
		"cone_probe(A) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a:(num → real). " +
			"∀F:cone_probe(A). " +
			"    probe_above_floor(K, p, X, I, a, F) ⇔ " +
			"    a ∈ vec_plane ∧ probe_below(K, p, probe_tap(K, X, I, a), F)",
	},
	Deps: []registry.EntryLike{ProbeBelowDef},
})}

// ProbeTransferDef — the transfer of the probe B under the map α with the
// upper bound F: its port y has the group and sector of F's port; its
// seeds are a witness x, the port of B, then the seeds of B and those of
// F; and its body reads B at x and F at y - α(x).
var ProbeTransferDef = probeTransferDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeTransferDef",
	Key:   "prop_64321c933698eec3",
	Const: "probe_transfer",
	Type:  "field_ops(A) → (num → num) → cone_probe(A) → cone_probe(A) → cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀α:(num → num). ∀B F:cone_probe(A). " +
			"    probe_transfer(K, α, B, F) = " +
			"    cone_probe_of(cone_context_of(B.context.arity + F.context.arity, " +
			"            λi:num. " +
			"                COND(i = 0, " +
			"                    F.context.alphabet(0), " +
			"                    COND(i ≤ B.context.arity, " +
			"                        B.context.alphabet(i - 1), " +
			"                        F.context.alphabet(i - B.context.arity))), " +
			"            λi:num. " +
			"                COND(i = 0, " +
			"                    F.context.sector(0), " +
			"                    COND(i ≤ B.context.arity, " +
			"                        B.context.sector(i - 1), " +
			"                        F.context.sector(i - B.context.arity))), " +
			"            B.context.legs + F.context.legs, " +
			"            λj:num. " +
			"                COND(j < B.context.legs, " +
			"                    B.context.site(j), " +
			"                    F.context.site(j - B.context.legs)), " +
			"            λz:(num → num). " +
			"                site_juxtapose(field_ring(K), " +
			"                    B.context.legs, " +
			"                    B.context.body(λi:num. COND(i < B.context.arity, z(i + 1), 0)), " +
			"                    F.context.body(λi:num. " +
			"                            COND(i = 0, " +
			"                                F.group(0).mul(z(0), F.group(0).inv(α(z(1)))), " +
			"                                z(B.context.arity + i))))), " +
			"        λi:num. " +
			"            COND(i = 0, " +
			"                F.group(0), " +
			"                COND(i ≤ B.context.arity, B.group(i - 1), F.group(i - B.context.arity))))",
	},
})}

// ProbeMeetDef — the meet of two probes on one group and sector: with a
// witness y of the port's group and sector, F read at y and G at x - y.
var ProbeMeetDef = probeMeetDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeMeetDef",
	Key:   "prop_39289fae9b4eaa2e",
	Const: "probe_meet",
	Type:  "field_ops(A) → cone_probe(A) → cone_probe(A) → cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀F G:cone_probe(A). probe_meet(K, F, G) = probe_transfer(K, λx:num. x, F, G)",
	},
	Deps: []registry.EntryLike{ProbeTransferDef},
})}

// ProbePullDef — the pull of the probe F along the map α at the floor a:
// on the port x in the group X, the tap of x at the site a and F read at
// α(x).
var ProbePullDef = probePullDefThm{family.Define(registry.DefEntry{
	Name:  "ProbePullDef",
	Key:   "prop_2c92813a00802be4",
	Const: "probe_pull",
	Type: "field_ops(A) → " +
		"(num → num) → " +
		"group_ops(num) → " +
		"(num → real) → " +
		"cone_probe(A) → " +
		"cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀α:(num → num). ∀X:group_ops(num). ∀a:(num → real). ∀F:cone_probe(A). " +
			"    probe_pull(K, α, X, a, F) = " +
			"    cone_probe_of(probe_attach(K, " +
			"            cone_label(K, X.carrier, F.context.sector(0), 1, λj:num. a), " +
			"            F, " +
			"            λx:(num → num). α(x(0))), " +
			"        λi:num. COND(i = 0, X, F.group(i)))",
	},
})}

// ProbeCapacityDef — the capacity of a probe at the floor a: its length
// less the length of the tap at a on its group and sector.
var ProbeCapacityDef = probeCapacityDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeCapacityDef",
	Key:   "prop_61defa301d03dbf5",
	Const: "probe_capacity",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_probe(A) → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀F:cone_probe(A). ∀a:(num → real). " +
			"    probe_capacity(K, p, F, a) = " +
			"    probe_length(K, p, F) - probe_length(K, p, probe_tap(K, F.group(0), F.context.sector(0), a))",
	},
})}

// ProbeListAttachDef — the context C with the first k readings of a
// list attached, the reading F(i)(f(i)) for each i < k in turn with fresh
// seeds, each f(i) a value of C read at the old part of the assignment.
var ProbeListAttachDef = probeListAttachDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeListAttachDef",
	Key:   "prop_15f4dc7a1f8a208b",
	Const: "probe_list_attach",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"(num → cone_probe(A)) → " +
		"(num → (num → num) → num) → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀F:(num → cone_probe(A)). ∀f:(num → (num → num) → num). " +
			"    probe_list_attach(K, C, F, f, 0) = C",
		"∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀k:num. " +
			"    probe_list_attach(K, C, F, f, suc(k)) = " +
			"    probe_attach(K, probe_list_attach(K, C, F, f, k), F(k), λx:(num → num). f(k, «old»(x)))",
	},
})}

// ProbeListCostDef — the joint cost of the first k readings of a list
// in the context C: the cone value with all of them attached, less the
// cone value of C and the seed values of their probes.
var ProbeListCostDef = probeListCostDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeListCostDef",
	Key:   "prop_85e1e2d9b91307da",
	Const: "probe_list_cost",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_context(A) → " +
		"(num → cone_probe(A)) → " +
		"(num → (num → num) → num) → " +
		"num → " +
		"real",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀k:num. " +
			"    probe_list_cost(K, p, C, F, f, k) = " +
			"    cone_value(K, p, probe_list_attach(K, C, F, f, k)) - " +
			"    cone_value(K, p, C) - " +
			"    Σ_{i<k} probe_seed_value(K, p, F(i))",
	},
	Deps: []registry.EntryLike{ProbeListAttachDef},
})}

// ProbeListDeficitDef — the deficit of the first k readings of a list
// with the floors a(i): the sum of the capacities of the probes at their
// floors, less the joint cost.
var ProbeListDeficitDef = probeListDeficitDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeListDeficitDef",
	Key:   "prop_26693d9cae3aa5a7",
	Const: "probe_list_deficit",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_context(A) → " +
		"(num → cone_probe(A)) → " +
		"(num → (num → num) → num) → " +
		"(num → num → real) → " +
		"num → " +
		"real",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀a:(num → num → real). " +
			"∀k:num. " +
			"    probe_list_deficit(K, p, C, F, f, a, k) = " +
			"    Σ_{i<k} probe_capacity(K, p, F(i), a(i)) - probe_list_cost(K, p, C, F, f, k)",
	},
	Deps: []registry.EntryLike{ProbeListCostDef, ProbeCapacityDef},
})}

// ProbeListJoinDef — the join of the probes F(0), …, F(k − 1) on the group X
// with the tap at the site a on the sector I.
var ProbeListJoinDef = probeListJoinDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeListJoinDef",
	Key:   "prop_9ecd0dedf59d1702",
	Const: "probe_list_join",
	Type: "field_ops(A) → " +
		"group_ops(num) → " +
		"prod(real, real) → " +
		"(num → real) → " +
		"(num → cone_probe(A)) → " +
		"num → " +
		"cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a:(num → real). " +
			"∀F:(num → cone_probe(A)). " +
			"    probe_list_join(K, X, I, a, F, 0) = probe_tap(K, X, I, a)",
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a:(num → real). " +
			"∀F:(num → cone_probe(A)). " +
			"∀k:num. " +
			"    probe_list_join(K, X, I, a, F, suc(k)) = " +
			"    probe_join(K, probe_list_join(K, X, I, a, F, k), F(k))",
	},
	Reading: "It is a probe on X with the port sector I when each F(j) with j < k is, " +
		"and it is supplied on a value exactly when the tap and every F(j) with j < k are.",
})}

// ProbeCorrectionDef — the probe F on a group X corrected along a map α from
// a group Z: the transfer, with the upper bound F, of the tap at the site a on
// Z. It reads F on the argument less the image of a witness tapped at a.
var ProbeCorrectionDef = probeCorrectionDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeCorrectionDef",
	Key:   "prop_78a0dd00b0a6c7d4",
	Const: "probe_correction",
	Type: "field_ops(A) → " +
		"(num → num) → " +
		"group_ops(num) → " +
		"prod(real, real) → " +
		"(num → real) → " +
		"cone_probe(A) → " +
		"cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀α:(num → num). " +
			"∀Z:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a:(num → real). " +
			"∀F:cone_probe(A). " +
			"    probe_correction(K, α, Z, I, a, F) = probe_transfer(K, α, probe_tap(K, Z, I, a), F)",
	},
	Reading: "For a homomorphism α and a probe F above the tap at a it is the " +
		"greatest probe below F that α kills: whose pull along α is the tap at a on Z.",
})}
