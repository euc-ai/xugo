// definitions.go — the chapter's definitional layer: the bound for sending
// powers over a distance at a score, the leg of the first powers of a scalar
// and the leg of all its powers, a context with the powers of an integral
// value sent to a site, all of them or the first of them, the entries of the
// corrected power query and the query as a probe with two legs indexed by all
// natural numbers, the lifts a query is built on, and several independent
// ports of the query side by side.

package power_query

import (
	"github.com/euc-ai/xugo/library/registry"
)

// PowerSendBoundDef — the bound for sending powers over the distance d at
// the score s: -d · log(1 - exp(-s / d)), the value d · log Σ_{i ≥ 0}
// exp(-i · s / d) of the geometric series, and zero at distance zero.
var PowerSendBoundDef = powerSendBoundDefThm{family.Define(registry.DefEntry{
	Name:  "PowerSendBoundDef",
	Key:   "prop_545027233a3bdc0c",
	Const: "power_send_bound",
	Type:  "real → real → real",
	Equations: []string{
		"∀d s:real. power_send_bound(d, s) = COND(d = &0, &0, -(d * log(&1 - exp(-(s / d)))))",
	},
	Reading: "It is read at d ≥ 0 and s > 0, where it is nonnegative. The sum of the " +
		"first k terms of the series gives power_send_bound(d, s) − power_send_bound(d, k · s).",
})}

// PowerLegDef — the first k powers of the scalar c on one leg: on the leg
// 0 the labels of the numbers below k, with coefficient c^i at the label of
// i.
var PowerLegDef = powerLegDefThm{family.Define(registry.DefEntry{
	Name:  "PowerLegDef",
	Key:   "prop_19c705925907981b",
	Const: "power_leg",
	Type:  "field_ops(A) → num → A → site_tensor(A, num)",
	Equations: []string{
		"∀K:field_ops(A). ∀k:num. ∀c:A. " +
			"    power_leg(K, k, c) = " +
			"    site_tensor_of(λj:num. COND(j = 0, number_labels(k), {λn:num. 0}), " +
			"        λy:(num → num → num). " +
			"            COND((∃i:num. i < k ∧ y(0) = number_label(i)) ∧ " +
			"                (∀j:num. j ≠ 0 ⇒ y(j) = (λn:num. 0)), " +
			"                monoid_pow(K.mul, K.one, c, y(0, 0)), " +
			"                K.zero))",
	},
	Reading: "The power zero is K.one, so the leg is a nonzero tensor as soon as k ≥ 1.",
})}

// PowerSeriesLegDef — all the powers of the scalar c on one leg: on the leg
// 0 the labels of all the natural numbers, with coefficient c^i at the label
// of i.
var PowerSeriesLegDef = powerSeriesLegDefThm{family.Define(registry.DefEntry{
	Name:  "PowerSeriesLegDef",
	Key:   "prop_9452d0363788866e",
	Const: "power_series_leg",
	Type:  "field_ops(A) → A → site_tensor(A, num)",
	Equations: []string{
		"∀K:field_ops(A). ∀c:A. " +
			"    power_series_leg(K, c) = " +
			"    site_tensor_of(λj:num. COND(j = 0, image(number_label, 𝕌), {λn:num. 0}), " +
			"        λy:(num → num → num). " +
			"            COND(y(0) = number_label(y(0, 0)) ∧ (∀j:num. j ≠ 0 ⇒ y(j) = (λn:num. 0)), " +
			"                monoid_pow(K.mul, K.one, c, y(0, 0)), " +
			"                K.zero))",
	},
	Reading: "The leg 0 is indexed by all natural numbers. Truncated at the " +
		"level n it is the leg of the first n powers, power_leg(K, n, c), at every n.",
})}

// PowerSendDef — the context C with the powers of u · g sent to the site b:
// one more leg at b, indexed by all natural numbers, whose factor at the
// assignment x is the leg of all the powers of u times the scalar g(x).
var PowerSendDef = powerSendDefThm{family.Define(registry.DefEntry{
	Name:  "PowerSendDef",
	Key:   "prop_a71066d686d11ed8",
	Const: "power_send",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"((num → num) → A) → " +
		"A → " +
		"(num → real) → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀g:((num → num) → A). ∀u:A. ∀b:(num → real). " +
			"    power_send(K, C, g, u, b) = " +
			"    cone_context_of(C.arity, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        C.legs + 1, " +
			"        λj:num. COND(j < C.legs, C.site(j), b), " +
			"        λx:(num → num). " +
			"            site_juxtapose(field_ring(K), " +
			"                C.legs, " +
			"                C.body(x), " +
			"                power_series_leg(K, K.mul(u, g(x)))))",
	},
	Deps: []registry.EntryLike{PowerSeriesLegDef},
	Reading: "The scalar g(x) is an integral element of the field at each " +
		"assignment: for a value f of the context, a letter, it is the scalar τ(f(x)) " +
		"the letter stands for. The multiplier u does not depend on the assignment; its " +
		"valuation is the score, and the entries decay along the new leg at that rate.",
})}

// PowerSendFirstDef — the context C with the first k powers of u · g sent
// to the site b: one more leg at b whose factor at the assignment x is the
// leg of the first k powers of u times the scalar g(x).
var PowerSendFirstDef = powerSendFirstDefThm{family.Define(registry.DefEntry{
	Name:  "PowerSendFirstDef",
	Key:   "prop_c3d1aee0dd705531",
	Const: "power_send_first",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"((num → num) → A) → " +
		"A → " +
		"(num → real) → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀g:((num → num) → A). ∀u:A. ∀b:(num → real). ∀k:num. " +
			"    power_send_first(K, C, g, u, b, k) = " +
			"    cone_context_of(C.arity, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        C.legs + 1, " +
			"        λj:num. COND(j < C.legs, C.site(j), b), " +
			"        λx:(num → num). " +
			"            site_juxtapose(field_ring(K), C.legs, C.body(x), power_leg(K, k, K.mul(u, g(x)))))",
	},
	Deps: []registry.EntryLike{PowerLegDef},
	Reading: "The new leg has the k labels of the numbers below k and the legs of C are " +
		"kept as they are. It is read at k ≥ 1; with no power the new factor is the zero tensor.",
})}

// PowerQueryEntryDef — the entry (i, j) of the corrected power query at
// the lift c: the coefficient of z^j in (u · (c + η · z))^i, which is
// binomial(i, j) · u^i · c^(i - j) · η^j for j ≤ i and zero otherwise.
var PowerQueryEntryDef = powerQueryEntryDefThm{family.Define(registry.DefEntry{
	Name:  "PowerQueryEntryDef",
	Key:   "prop_6a24ba7e532204e0",
	Const: "power_query_entry",
	Type:  "field_ops(A) → A → A → A → num → num → A",
	Equations: []string{
		"∀K:field_ops(A). ∀u η c:A. ∀i j:num. " +
			"    power_query_entry(K, u, η, c, i, j) = " +
			"    COND(j ≤ i, " +
			"        K.mul(K.mul(K.mul(integer_map(field_ring(K), int_of_num(binomial(i, j))), " +
			"                    monoid_pow(K.mul, K.one, u, i)), " +
			"                monoid_pow(K.mul, K.one, c, i - j)), " +
			"            monoid_pow(K.mul, K.one, η, j)), " +
			"        K.zero)",
	},
	Reading: "The column j = 0 holds the raw powers (u · c)^i. At " +
		"c zero the entries are (u · η)^i on the diagonal and zero off it.",
})}

// PowerQueryDef — the corrected power query from the site a to the site b,
// as a probe on the group X with the port sector I: the port is the one
// variable; the leg 0 is the tap of the port at a; the leg 1, at b, carries
// the index i and the leg 2, at a, the index j, both indexed by all natural
// numbers; and the coefficient at (i, j) is the query's entry at the lift τ
// of the port.
var PowerQueryDef = powerQueryDefThm{family.Define(registry.DefEntry{
	Name:  "PowerQueryDef",
	Key:   "prop_c97e75b9fda38d4d",
	Const: "power_query",
	Type: "field_ops(A) → " +
		"group_ops(num) → " +
		"prod(real, real) → " +
		"(num → A) → " +
		"A → " +
		"A → " +
		"(num → real) → " +
		"(num → real) → " +
		"cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀τ:(num → A). " +
			"∀u η:A. " +
			"∀a b:(num → real). " +
			"    power_query(K, X, I, τ, u, η, a, b) = " +
			"    cone_probe_of(cone_context_of(1, " +
			"            λi:num. X.carrier, " +
			"            λi:num. I, " +
			"            3, " +
			"            λj:num. COND(j = 1, b, a), " +
			"            λx:(num → num). " +
			"                site_tensor_of(λj:num. " +
			"                        COND(j = 0, " +
			"                            {number_label(c) | c | c ∈ X.carrier}, " +
			"                            COND(j < 3, image(number_label, 𝕌), {λn:num. 0})), " +
			"                    λy:(num → num → num). " +
			"                        COND(y(0) = number_label(x(0)) ∧ " +
			"                            y(1) = number_label(y(1, 0)) ∧ " +
			"                            y(2) = number_label(y(2, 0)) ∧ " +
			"                            (∀l:num. 3 ≤ l ⇒ y(l) = (λn:num. 0)), " +
			"                            power_query_entry(K, u, η, τ(x(0)), y(1, 0), y(2, 0)), " +
			"                            K.zero))), " +
			"        λi:num. X)",
	},
	Deps: []registry.EntryLike{PowerQueryEntryDef},
	Reading: "The query has no seed variable. The valuation of u is the score and that of " +
		"η the precision of the lifts; the entry (i, j) has valuation at least i times the first " +
		"plus j times the second, which is the decay of its two infinite legs. The query cut at " +
		"the level k is the probe of the context cone_truncate(K, k, power_query(…).context), " +
		"with the entries of indices below k. The shift and the sign carry a cut to itself, and " +
		"the shear of two ports cut at one level reads the terms at a higher one.",
})}

// PowerLiftOnDef — τ lifts the letters of the group X to the field K with
// the valuation -ν, at the precision of η: η is a nonzero element of negative
// ν; every lift is integral; and the lift of a sum differs from the sum of
// the lifts by zero or by an element whose ν is at most that of η.
var PowerLiftOnDef = powerLiftOnDefThm{family.Define(registry.DefEntry{
	Name:  "PowerLiftOnDef",
	Key:   "prop_614af3c7ee38e328",
	Const: "power_lift_on",
	Type:  "field_ops(A) → (A → real) → group_ops(num) → A → (num → A) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀X:group_ops(num). ∀η:A. ∀τ:(num → A). " +
			"    power_lift_on(K, ν, X, η, τ) ⇔ " +
			"    η ∈ K.carrier ∧ " +
			"    η ≠ K.zero ∧ " +
			"    ν(η) < &0 ∧ " +
			"    (∀c:num. c ∈ X.carrier ⇒ τ(c) ∈ K.carrier ∧ (τ(c) = K.zero ∨ ν(τ(c)) ≤ &0)) ∧ " +
			"    (∀c₁ c₂:num. " +
			"        c₁ ∈ X.carrier ∧ c₂ ∈ X.carrier ⇒ " +
			"        K.sub(K.sub(τ(X.mul(c₁, c₂)), τ(c₁)), τ(c₂)) = K.zero ∨ " +
			"        ν(K.sub(K.sub(τ(X.mul(c₁, c₂)), τ(c₁)), τ(c₂))) ≤ ν(η))",
	},
	Reading: "With N = −ν(η) > 0, the elements that are zero or of ν at most ν(η) form the " +
		"ideal of the valuation ring of elements of valuation at least N, and the condition says " +
		"the lifts are additive modulo that ideal: X is, in its letters, the additive group of a " +
		"finite ring of residues modulo the ideal and τ a choice of integral representatives. " +
		"The group is written multiplicatively, so the sum of two letters is X.mul. Nothing asks " +
		"the representatives of distinct letters to be distinct modulo the ideal.",
})}

// PowerQueryPortsDef — m independent ports of the query side by side: the
// product of m copies of the context of the query, the variable l the port of
// the copy l.
var PowerQueryPortsDef = powerQueryPortsDefThm{family.Define(registry.DefEntry{
	Name:  "PowerQueryPortsDef",
	Key:   "prop_23f6b4a3c08bbce",
	Const: "power_query_ports",
	Type: "field_ops(A) → " +
		"group_ops(num) → " +
		"prod(real, real) → " +
		"(num → A) → " +
		"A → " +
		"A → " +
		"(num → real) → " +
		"(num → real) → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀τ:(num → A). " +
			"∀u η:A. " +
			"∀a b:(num → real). " +
			"    power_query_ports(K, X, I, τ, u, η, a, b, 0) = " +
			"    cone_context_of(0, " +
			"        λi:num. X.carrier, " +
			"        λi:num. I, " +
			"        0, " +
			"        λj:num. a, " +
			"        λx:(num → num). site_unit⟨A:A, B:num⟩(field_ring(K)))",
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀τ:(num → A). " +
			"∀u η:A. " +
			"∀a b:(num → real). " +
			"∀m:num. " +
			"    power_query_ports(K, X, I, τ, u, η, a, b, suc(m)) = " +
			"    cone_product(K, " +
			"        power_query_ports(K, X, I, τ, u, η, a, b, m), " +
			"        power_query(K, X, I, τ, u, η, a, b).context)",
	},
	Deps: []registry.EntryLike{PowerQueryDef},
	Reading: "The copy l has the legs 3·l, 3·l + 1 and 3·l + 2: the tap " +
		"of its port at a, its power index at b and its coefficient index at a.",
})}
