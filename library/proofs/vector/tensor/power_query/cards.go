package power_query

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

var PowerSendExtension = powerSendExtensionThm{family.Add(registry.ProofEntry{
	Name: "PowerSendExtension",
	Key:  "prop_77897eeea38c8b1",
	Reading: "Sending the powers of u times an integral scalar function of the " +
		"assignment to a site, for a multiplier u of positive valuation, gives one context " +
		"with one more leg, indexed by all natural numbers, which extends the given context; " +
		"so does sending the first k ≥ 1 powers. Truncated at a level n ≥ 1 the context with " +
		"all the powers is, term by term, the truncated context with its first n powers.",
	Deps: []registry.EntryLike{
		tensor_family.SiteTruncateJuxtapose,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀g:((num → num) → A). " +
			"∀u:A. " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ g(x) ∈ K.carrier ∧ (g(x) = K.zero ∨ ν(g(x)) ≤ &0)",
		},
		Conclusion: "cone_extension(K, ν, C, power_send(K, C, g, u, b), λi:num. i) ∧ " +
			"(∀k:num. 0 < k ⇒ cone_extension(K, ν, C, power_send_first(K, C, g, u, b, k), λi:num. i)) ∧ " +
			"(∀n:num. ∀x:(num → num). " +
			"    0 < n ∧ x ∈ cone_assignments(C) ⇒ " +
			"    cone_truncate(K, n, power_send(K, C, g, u, b)).body(x) = " +
			"    power_send_first(K, cone_truncate(K, n, C), g, u, b, n).body(x))",
	},
		"The new factor reads the new leg only and its coefficient at the index zero is one, so "+
			"the truncations from the level one on stay nonzero tensors on the legs, the separating "+
			"taps of the context still separate, and the body of the context is kept as a factor. "+
			"The entry at the index i is the i-th power of u times an integral scalar, of ν at most "+
			"i times the negative number ν(u), so the coefficients decay along the new leg at that "+
			"rate and along the old ones as before. The leg of all powers truncated at n is the leg "+
			"of the first n, and truncation commutes with setting two tensors side by side."),
})}

var PowerSendIncrease = powerSendIncreaseThm{family.Add(registry.ProofEntry{
	Name: "PowerSendIncrease",
	Key:  "prop_329af003d2df20d3",
	Reading: "In a context with an explicit tap at a of a value whose lifts are integral, " +
		"sending the powers of u times the lift to b, for a multiplier u of positive " +
		"valuation s, raises the value at every radius r > 0 by an amount between zero and " +
		"the bound for the distance from a to b at the score s; so does sending the first k ≥ " +
		"1 powers. The bound is the same for every truncation, every radius and every context.",
	Deps: []registry.EntryLike{
		PowerSendExtension,
		cone_value.ConeTruncationLevels,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀τ:(num → A). " +
			"∀u:A. " +
			"∀a b:(num → real). " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_explicit_tap(K, C, f, a)",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ τ(f(x)) ∈ K.carrier ∧ (τ(f(x)) = K.zero ∨ ν(τ(f(x))) ≤ &0)",
			"&0 < r",
		},
		Conclusion: "cone_rear_value(K, p, C, r) ≤ cone_rear_value(K, p, «sent», r) ∧ " +
			"cone_rear_value(K, p, «sent», r) ≤ " +
			"cone_rear_value(K, p, C, r) + power_send_bound(dist⟨2⟩(b, a), -ν(u)) ∧ " +
			"(∀k:num. " +
			"    0 < k ⇒ " +
			"    cone_rear_value(K, p, C, r) ≤ cone_rear_value(K, p, «first»(k), r) ∧ " +
			"    cone_rear_value(K, p, «first»(k), r) ≤ " +
			"    cone_rear_value(K, p, C, r) + power_send_bound(dist⟨2⟩(b, a), -ν(u)))",
		Abbrev: Abbrev{
			{Name: "sent", Text: "power_send(K, C, λx:(num → num). τ(f(x)), u, b)"},
			{Name: "first", Text: "λk:num. power_send_first(K, C, λx:(num → num). τ(f(x)), u, b, k)"},
		},
	},
		"At a truncation of the context, with the first k powers: projecting the new leg to the "+
			"index zero is integral and returns the tensor with rear taps of the context, which is "+
			"the lower bound. For the upper bound multiply by the diagonal array of the scalars u^i, "+
			"i < k, on the two sites: a direct sum of scalars on a pair of sites whose width is their "+
			"distance, of value at most the bound, and zero when the sites coincide. Then contract "+
			"its index at a against the powers of the lift, by the block diagonal map the tap at a "+
			"controls, which is integral because the lifts are. The value of a context at a radius is "+
			"the supremum over its truncations, and a truncation of the context with all the powers "+
			"is a truncation of the context with its first powers, so the bounds pass to the suprema."),
})}

var PowerSendTruncation = powerSendTruncationThm{family.Add(registry.ProofEntry{
	Name: "PowerSendTruncation",
	Key:  "prop_78e1c9a0e14ad9f7",
	Reading: "Keeping the first k powers instead of all of them loses, at every radius, " +
		"at most the bound at the score k·s, and the value with the first m ≥ k powers lies " +
		"between the two. The loss is bounded uniformly in the radius and in the context.",
	Deps: []registry.EntryLike{
		PowerSendExtension,
		PowerSendIncrease,
		cone_value.ConeTruncationLevels,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀τ:(num → A). " +
			"∀u:A. " +
			"∀a b:(num → real). " +
			"∀k m:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_explicit_tap(K, C, f, a)",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ τ(f(x)) ∈ K.carrier ∧ (τ(f(x)) = K.zero ∨ ν(τ(f(x))) ≤ &0)",
			"0 < k",
			"k ≤ m",
			"&0 < r",
		},
		Conclusion: "cone_rear_value(K, p, «first»(k), r) ≤ cone_rear_value(K, p, «first»(m), r) ∧ " +
			"cone_rear_value(K, p, «first»(m), r) ≤ cone_rear_value(K, p, «sent», r) ∧ " +
			"cone_rear_value(K, p, «sent», r) ≤ " +
			"cone_rear_value(K, p, «first»(k), r) + power_send_bound(dist⟨2⟩(b, a), -(&k * ν(u)))",
		Abbrev: Abbrev{
			{Name: "sent", Text: "power_send(K, C, λx:(num → num). τ(f(x)), u, b)"},
			{Name: "first", Text: "λk:num. power_send_first(K, C, λx:(num → num). τ(f(x)), u, b, k)"},
		},
	},
		"Projection to the first indices is integral, which gives the two lower bounds level "+
			"by level. Conversely the context with the first k powers still has the tap at a, so "+
			"by PowerSendIncrease the powers of the k-th power of the lift can be sent with the "+
			"multiplier u^k, of score k·s, at a cost of at most the bound at that score. The power "+
			"i = k·l + j of u times the lift is the product of the entry l of the new leg and the "+
			"entry j < k of the old one, so a map at b with entries zero and one gives the first n "+
			"powers for every n, and the value with all the powers is the supremum over n of these."),
})}

var PowerSendBoundVanishes = powerSendBoundVanishesThm{family.Add(registry.ProofEntry{
	Name: "PowerSendBoundVanishes",
	Key:  "prop_5e578e121e10e1db",
	Reading: "The bound for sending powers is nonnegative, and at the scores k·s " +
		"it tends to zero as k grows: the loss from truncating high powers vanishes.",
	Build: family.Card(Statement{
		Binders: "∀d s:real.",
		Hypotheses: []string{
			"&0 ≤ d",
			"&0 < s",
		},
		Conclusion: "&0 ≤ power_send_bound(d, s) ∧ (λk:num. power_send_bound(d, &k * s)) ⟶ &0",
	},
		"At distance zero the bound is zero. At a positive distance exp(−s/d) "+
			"lies strictly between zero and one, so the logarithm of one less it is "+
			"negative, and exp(−k·s/d) tends to zero, so that logarithm tends to zero."),
})}

var PowerSendLimit = powerSendLimitThm{family.Add(registry.ProofEntry{
	Name: "PowerSendLimit",
	Key:  "prop_b355b4178b46c096",
	Reading: "The order of the limits for the whole sequence of powers. The value of the context " +
		"with all the powers is taken with the supremum over the truncations first, at a fixed " +
		"radius, and the limit in the radius second. With an explicit tap at a it is also the limit " +
		"of the cone values with the first k powers, the truncation taken last, and it exceeds the " +
		"cone value of the context by an amount between zero and the bound at the score s.",
	Deps: []registry.EntryLike{
		PowerSendExtension,
		PowerSendIncrease,
		PowerSendTruncation,
		PowerSendBoundVanishes,
		cone_value.ConeValueLimit,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀τ:(num → A). " +
			"∀u:A. " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_explicit_tap(K, C, f, a)",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ τ(f(x)) ∈ K.carrier ∧ (τ(f(x)) = K.zero ∨ ν(τ(f(x))) ≤ &0)",
		},
		Conclusion: "(λk:num. cone_value(K, p, «first»(k + 1))) ⟶ cone_value(K, p, «sent») ∧ " +
			"cone_value(K, p, C) ≤ cone_value(K, p, «sent») ∧ " +
			"cone_value(K, p, «sent») ≤ cone_value(K, p, C) + power_send_bound(dist⟨2⟩(b, a), -ν(u))",
		Abbrev: Abbrev{
			{Name: "sent", Text: "power_send(K, C, λx:(num → num). τ(f(x)), u, b)"},
			{Name: "first", Text: "λk:num. power_send_first(K, C, λx:(num → num). τ(f(x)), u, b, k)"},
		},
	},
		"The contexts with the powers are contexts, so their values at a radius converge to "+
			"their cone values as the radius grows. The bounds of PowerSendIncrease and "+
			"PowerSendTruncation hold at every radius with constants that do not depend on it, so "+
			"they hold for the cone values: the cone value with the first k powers is within the "+
			"bound at the score k·s of the cone value with all of them, and that bound tends to zero."),
})}

var PowerSendSupplied = powerSendSuppliedThm{family.Add(registry.ProofEntry{
	Name: "PowerSendSupplied",
	Key:  "prop_130858803d0d42c9",
	Reading: "For cone values a supplied tap is enough. If a context supplies the " +
		"tap at a of a value with integral lifts, sending the powers to b raises the " +
		"cone value by an amount between zero and the bound at the score s, keeping " +
		"the first k powers loses at most the bound at the score k·s, and the cone " +
		"value with all the powers is the limit of the cone values with the first k.",
	Deps: []registry.EntryLike{
		PowerSendExtension,
		PowerSendIncrease,
		PowerSendTruncation,
		PowerSendBoundVanishes,
		cone_probe.ProbeTapOn,
		cone_probe.ProbeAttachExtension,
		cone_value.ConeValueLimit,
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
			"∀τ:(num → A). " +
			"∀u:A. " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"probe_argument(C, X, I, f)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
			"probe_supplied(K, ν, p, C, probe_tap(K, X, I, a), f)",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ τ(f(x)) ∈ K.carrier ∧ (τ(f(x)) = K.zero ∨ ν(τ(f(x))) ≤ &0)",
		},
		Conclusion: "cone_value(K, p, C) ≤ cone_value(K, p, «sent») ∧ " +
			"cone_value(K, p, «sent») ≤ cone_value(K, p, C) + power_send_bound(dist⟨2⟩(b, a), -ν(u)) ∧ " +
			"(∀k:num. " +
			"    0 < k ⇒ " +
			"    cone_value(K, p, C) ≤ cone_value(K, p, «first»(k)) ∧ " +
			"    cone_value(K, p, «first»(k)) ≤ cone_value(K, p, «sent») ∧ " +
			"    cone_value(K, p, «sent») ≤ " +
			"    cone_value(K, p, «first»(k)) + power_send_bound(dist⟨2⟩(b, a), -(&k * ν(u)))) ∧ " +
			"(λk:num. cone_value(K, p, «first»(k + 1))) ⟶ cone_value(K, p, «sent»)",
		Abbrev: Abbrev{
			{Name: "sent", Text: "power_send(K, C, λx:(num → num). τ(f(x)), u, b)"},
			{Name: "first", Text: "λk:num. power_send_first(K, C, λx:(num → num). τ(f(x)), u, b, k)"},
		},
	},
		"The lower bounds need no tap: projection of the new leg is integral at every level and "+
			"radius. Attach the tap: its cost is zero in the context and in each of its extensions by a "+
			"sent leg, the seed value of a tap being zero, so the cone values with and without the "+
			"attached tap agree, and the attached tap is explicit. The upper bounds are then the limits "+
			"in the radius of PowerSendIncrease and PowerSendTruncation for the contexts with the tap "+
			"attached, and the convergence follows because the bound at the score k·s tends to zero."),
})}

var PowerSendRecovery = powerSendRecoveryThm{family.Add(registry.ProofEntry{
	Name: "PowerSendRecovery",
	Key:  "prop_b81b6208ef244a4",
	Reading: "Recovery of a tap from the powers. If the lifts of the q values of f are integral " +
		"and differ pairwise by units, then at every radius a tap of f at b beside all the powers " +
		"costs at most (q − 1)·s, s the valuation of u, and a tap beside the first k powers costs at " +
		"most (q − 1)·s more than the first k + q − 1 powers alone. No tap at another site is used.",
	Deps: []registry.EntryLike{
		PowerSendExtension,
		cone_tap.ConeTapContext,
		cone_value.ConeTruncationLevels,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀τ:(num → A). " +
			"∀u:A. " +
			"∀b:(num → real). " +
			"∀k:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ τ(f(x)) ∈ K.carrier ∧ (τ(f(x)) = K.zero ∨ ν(τ(f(x))) ≤ &0)",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ∧ f(x) ≠ f(y) ⇒ " +
				"    K.sub(τ(f(x)), τ(f(y))) ≠ K.zero ∧ ν(K.sub(τ(f(x)), τ(f(y)))) = &0",
			"0 < k",
			"&0 < r",
		},
		Conclusion: "cone_rear_value(K, p, «sent», r) ≤ " +
			"cone_rear_value(K, p, cone_tap(K, «sent», f, b), r) ∧ " +
			"cone_rear_value(K, p, cone_tap(K, «sent», f, b), r) ≤ " +
			"cone_rear_value(K, p, «sent», r) - (&card(image(f, cone_assignments(C))) - &1) * ν(u) ∧ " +
			"cone_rear_value(K, p, cone_tap(K, «first»(k), f, b), r) ≤ " +
			"cone_rear_value(K, p, «first»(k + card(image(f, cone_assignments(C))) - 1), r) - " +
			"(&card(image(f, cone_assignments(C))) - &1) * ν(u)",
		Abbrev: Abbrev{
			{Name: "sent", Text: "power_send(K, C, λx:(num → num). τ(f(x)), u, b)"},
			{Name: "first", Text: "λk:num. power_send_first(K, C, λx:(num → num). τ(f(x)), u, b, k)"},
		},
	},
		"Summing out the tap is integral. For the other bound send the index i of the longer leg "+
			"to the pairs (i₁, i₂) with i₁ < k, i₂ < q and i₁ + i₂ = i, a map with entries zero and "+
			"one that makes two copies of the powers. Multiply the entry i₂ of the second copy by "+
			"u^(q − 1 − i₂), which is integral: it becomes u^(q − 1) times the vector of the first q "+
			"powers of the lift. The Vandermonde matrix of the q lifts has integral entries and a "+
			"unit determinant, so its inverse is integral and carries that vector to the basis "+
			"vector of the value. Removing the scalar u^(q − 1) raises the value by (q − 1)·s. With "+
			"all the powers present, take the supremum over the truncations on both sides."),
})}

var PowerQueryProbe = powerQueryProbeThm{family.Add(registry.ProofEntry{
	Name: "PowerQueryProbe",
	Key:  "prop_3a877618140d80f4",
	Reading: "The corrected power query is a probe on the group of residues, for every " +
		"port sector: its context has two legs indexed by all natural numbers, with entries " +
		"decaying at the rates of the score and of the precision, and the shift by a fixed " +
		"letter, the sign and the shear are integral restrictions through truncations.",
	Deps: []registry.EntryLike{
		cone_probe.ProbeTapOn,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀τ:(num → A). " +
			"∀u η:A. " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"power_lift_on(K, ν, X, η, τ)",
		},
		Conclusion: "probe_on(K, ν, X, I, power_query(K, X, I, τ, u, η, a, b))",
	},
		"The entry (0, 0) is one, so the truncations from the level one on are nonzero, the tap of the "+
			"port separates the assignments, and the entry (i, j) has ν at most i·ν(u) + j·ν(η), the lifts "+
			"being integral. The symmetries act at a and b. The index at b selects a power of u·(lift + "+
			"η·z) and the index at a its coefficient in z. For a shift by h expand the powers of the sum "+
			"with u times the lift of h by the binomial formula at b, a map that does not depend on the "+
			"port, and substitute z + t for z at a, t the lift of the sum less the sum of the lifts, "+
			"divided by η: it is integral by the condition on the lifts, the tap at a determines it, and "+
			"the substitution needs no coefficient of degree above the target's, so the level n is fed by "+
			"the level n. The sign is the same with the factor (−1)^i at b. For the shear the binomial "+
			"expansion at b of the powers of the sum of the two arguments, the first factor retained, uses "+
			"the powers of the first argument up to twice the target degree, so the level n is fed by the "+
			"level 2·n, and the substitution at a replaces z₂ by z₂ − z₁ plus the correction."),
})}

var PowerQueryLiftChange = powerQueryLiftChangeThm{family.Add(registry.ProofEntry{
	Name: "PowerQueryLiftChange",
	Key:  "prop_c224d46ce53c572a",
	Reading: "The query does not depend on the lifts. For two choices of lifts of the " +
		"same letters that agree modulo the ideal of precision η, the terms of one query " +
		"are an integral restriction of the terms of the other through truncations, " +
		"simultaneously over the ports; the two queries are equivalent probes; and with " +
		"either attached to a context the values at every radius are equal.",
	Deps: []registry.EntryLike{
		PowerQueryProbe,
		cone_restriction.ConeValueRestriction,
		cone_probe.ProbeAttachExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀τ₁ τ₂:(num → A). " +
			"∀u η:A. " +
			"∀a b:(num → real). " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"power_lift_on(K, ν, X, η, τ₁)",
			"power_lift_on(K, ν, X, η, τ₂)",
			"∀c:num. c ∈ X.carrier ⇒ K.sub(τ₂(c), τ₁(c)) = K.zero ∨ ν(K.sub(τ₂(c), τ₁(c))) ≤ ν(η)",
			"cone_context_on(K, ν, C)",
			"probe_argument(C, X, I, f)",
			"&0 < r",
		},
		Conclusion: "truncation_restriction(K, " +
			"    ν, " +
			"    {a, b}, " +
			"    cone_assignments(«first».context), " +
			"    λz:(num → num). «second».context.body(z), " +
			"    «second».context.site, " +
			"    λz:(num → num). «first».context.body(z), " +
			"    «first».context.site) ∧ " +
			"probe_below(K, p, «second», «first») ∧ " +
			"cone_rear_value(K, p, probe_attach(K, C, «second», f), r) = " +
			"cone_rear_value(K, p, probe_attach(K, C, «first», f), r)",
		Abbrev: Abbrev{
			{Name: "first", Text: "power_query(K, X, I, τ₁, u, η, a, b)"},
			{Name: "second", Text: "power_query(K, X, I, τ₂, u, η, a, b)"},
		},
	},
		"Two lifts of a letter differ by η·t with t integral, and the second query's entries are "+
			"the coefficients of the first's polynomials after the substitution of z + t for z. That "+
			"is an integral map on the coefficient index at a, the same level sufficing, and the tap "+
			"at a selects t. The statement is symmetric in the two lifts, so the terms restrict to "+
			"each other. Acting by the identity on the factors of a context, the maps carry the "+
			"truncations of one attached context to the other's, in both directions, so by "+
			"ConeValueRestriction the values at a radius are equal. Attached to the context of the "+
			"first query at its port this compares the two joins, and the seeds likewise, so the "+
			"defect of the second given the first is that of the first given itself, which is zero."),
})}

var PowerQuerySeedValue = powerQuerySeedValueThm{family.Add(registry.ProofEntry{
	Name: "PowerQuerySeedValue",
	Key:  "prop_9580a06900bbd89f",
	Reading: "The seed value of the query is the value of the geometric series at the score s " +
		"+ N, the sum of the valuations of u and η: the bound at that score. Cut at the level k it " +
		"is the value of the first k terms, the bound at that score less the bound at k times it.",
	Deps: []registry.EntryLike{
		PowerQueryProbe,
		PowerQueryLiftChange,
		PowerSendBoundVanishes,
		cone_value.ConeValueNoVariables,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀τ:(num → A). " +
			"∀u η:A. " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"power_lift_on(K, ν, X, η, τ)",
		},
		Conclusion: "probe_seed_value(K, p, «query») = power_send_bound(dist⟨2⟩(b, a), -(ν(u) + ν(η))) ∧ " +
			"(∀k:num. " +
			"    0 < k ⇒ " +
			"    probe_seed_value(K, " +
			"        p, " +
			"        cone_probe_of(cone_truncate(K, k, «query».context), «query».group)) = " +
			"    power_send_bound(dist⟨2⟩(b, a), -(ν(u) + ν(η))) - " +
			"    power_send_bound(dist⟨2⟩(b, a), -(&k * (ν(u) + ν(η)))))",
		Abbrev: Abbrev{
			{Name: "query", Text: "power_query(K, X, I, τ, u, η, a, b)"},
		},
	},
		"The seeds are the query at the port zero, a context with no variable, whose cone value "+
			"is the limit over the levels of the value of its one truncated term. The lift of zero "+
			"lies in the ideal of precision η, so by the substitution of PowerQueryLiftChange the "+
			"term at the level k restricts both ways to the one with the lift zero: a constant tap, "+
			"which is free, beside the diagonal array of the scalars (u·η)^i, i < k, on the two "+
			"sites. That array is a direct sum of scalars on a pair of sites whose width is their "+
			"distance, and the soft maximum of the values −i·(s + N) is the logarithm of a finite "+
			"geometric sum. The bound at k times the score tends to zero as k grows."),
})}

var PowerQueryCorrectionCost = powerQueryCorrectionCostThm{family.Add(registry.ProofEntry{
	Name: "PowerQueryCorrectionCost",
	Key:  "prop_8e24950e41d19b50",
	Reading: "The cost of the correction terms. In any context and at every " +
		"radius, the value with the query attached lies between the value with the tap " +
		"at a and the raw powers of the lift attached and that value plus the bound at " +
		"the score s + N. The bounds are before the subtraction of the seed value.",
	Deps: []registry.EntryLike{
		PowerSendExtension,
		PowerQueryProbe,
		cone_probe.ProbeTapOn,
		cone_probe.ProbeAttachExtension,
		cone_value.ConeTruncationLevels,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀τ:(num → A). " +
			"∀u η:A. " +
			"∀a b:(num → real). " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"probe_argument(C, X, I, f)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"power_lift_on(K, ν, X, η, τ)",
			"&0 < r",
		},
		Conclusion: "cone_rear_value(K, p, «raw», r) ≤ cone_rear_value(K, p, «corrected», r) ∧ " +
			"cone_rear_value(K, p, «corrected», r) ≤ " +
			"cone_rear_value(K, p, «raw», r) + power_send_bound(dist⟨2⟩(b, a), -(ν(u) + ν(η)))",
		Abbrev: Abbrev{
			{Name: "raw", Text: "power_send(K, " +
				"    probe_attach(K, C, probe_tap(K, X, I, a), f), " +
				"    λx:(num → num). τ(f(x)), " +
				"    u, " +
				"    b)"},
			{Name: "corrected", Text: "probe_attach(K, C, power_query(K, X, I, τ, u, η, a, b), f)"},
		},
	},
		"At each level of truncation: projecting the coefficient index at a to zero is "+
			"integral and leaves the tap and the raw powers. Conversely multiply the raw powers by "+
			"the diagonal array of the scalars (u·η)^j, j below the level, on the two sites, whose "+
			"value is at most the bound at the score s + N, and at b send the raw index i − j and "+
			"the array index j to the index i with the multiplier binomial(i, j), an integer: the "+
			"other end of the array carries the coefficient index. The two contexts are cut at one "+
			"level by one truncation, so the bounds pass to the suprema over the levels."),
})}

var PowerQueryTruncation = powerQueryTruncationThm{family.Add(registry.ProofEntry{
	Name: "PowerQueryTruncation",
	Key:  "prop_4b87cde2ce311124",
	Reading: "The order of the limits for the query. With the query attached to a " +
		"context, cutting its two index legs at the level k loses, at every radius, at " +
		"most the bound at the score k·s. So the cone value with the query attached, " +
		"the supremum over the truncations taken at each radius and the limit in the " +
		"radius second, is the limit of the cone values with the cut queries attached.",
	Deps: []registry.EntryLike{
		PowerSendBoundVanishes,
		PowerQueryProbe,
		cone_probe.ProbeAttachExtension,
		cone_value.ConeValueLimit,
		cone_value.ConeTruncationLevels,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀τ:(num → A). " +
			"∀u η:A. " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"probe_argument(C, X, I, f)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"power_lift_on(K, ν, X, η, τ)",
		},
		Conclusion: "(∀k:num. ∀r:real. " +
			"    0 < k ∧ &0 < r ⇒ " +
			"    cone_rear_value(K, p, «cut»(k), r) ≤ cone_rear_value(K, p, «attached», r) ∧ " +
			"    cone_rear_value(K, p, «attached», r) ≤ " +
			"    cone_rear_value(K, p, «cut»(k), r) + power_send_bound(dist⟨2⟩(b, a), -(&k * ν(u)))) ∧ " +
			"(λk:num. cone_value(K, p, «cut»(k + 1))) ⟶ cone_value(K, p, «attached»)",
		Abbrev: Abbrev{
			{Name: "attached", Text: "probe_attach(K, C, power_query(K, X, I, τ, u, η, a, b), f)"},
			{Name: "cut", Text: "λk:num. " +
				"    probe_attach(K, " +
				"        C, " +
				"        cone_probe_of(cone_truncate(K, k, power_query(K, X, I, τ, u, η, a, b).context), " +
				"            λi:num. X), " +
				"        f)"},
		},
	},
		"Projection of the two index legs is integral. Conversely the query cut at k carries "+
			"the tap of the port at a. Multiply by the diagonal array of the scalars u^(k·l) on the "+
			"two sites, of value at most the bound at the score k·s, and contract its index at a, "+
			"under the control of the tap, against the coefficients in z of the l-th power of (lift "+
			"+ η·z)^k, which are integral: this gives the coefficients of the powers k·l of the "+
			"query's argument. The power k·l + j is the product of the power k·l and the power j < "+
			"k, so adding the indices at b and convolving the coefficient indices at a, maps with "+
			"entries zero and one, give the query cut at every level. The bound does not depend on "+
			"the radius, so it holds for the cone values, and it tends to zero as k grows."),
})}

var PowerQueryLinearChange = powerQueryLinearChangeThm{family.Add(registry.ProofEntry{
	Name: "PowerQueryLinearChange",
	Key:  "prop_2afa640117d43a0b",
	Reading: "Linear changes of basis among independent ports. For m ports of the query and " +
		"a map α of their assignments whose lifts follow, modulo the ideal of precision η, an " +
		"integral matrix M with an integral inverse W and an integral shift h, the terms of the " +
		"m ports restrict by integral maps at a and b, through truncations and simultaneously " +
		"over the assignments, to the terms at the images under α. The shift, the sign and the " +
		"shear are the cases of one and two ports, and a port may be a new independent variable.",
	Deps: []registry.EntryLike{
		PowerQueryProbe,
		cone_product.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀τ:(num → A). " +
			"∀u η:A. " +
			"∀a b:(num → real). " +
			"∀m:num. " +
			"∀α:((num → num) → num → num). " +
			"∀M W:(num → num → A). " +
			"∀h:(num → A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"power_lift_on(K, ν, X, η, τ)",
			"0 < m",
			"∀i j:num. " +
				"    i < m ∧ j < m ⇒ " +
				"    M(i, j) ∈ K.carrier ∧ " +
				"    (M(i, j) = K.zero ∨ ν(M(i, j)) ≤ &0) ∧ " +
				"    W(i, j) ∈ K.carrier ∧ " +
				"    (W(i, j) = K.zero ∨ ν(W(i, j)) ≤ &0)",
			"∀i j:num. " +
				"    i < m ∧ j < m ⇒ " +
				"    module_sum(K.add, K.zero, {l:num | l < m}, λl:num. K.mul(W(i, l), M(l, j))) = " +
				"    COND(i = j, K.one, K.zero)",
			"∀i:num. i < m ⇒ h(i) ∈ K.carrier ∧ (h(i) = K.zero ∨ ν(h(i)) ≤ &0)",
			"∀x:(num → num). x ∈ cone_assignments(«ports») ⇒ α(x) ∈ cone_assignments(«ports»)",
			"∀x:(num → num). ∀i:num. " +
				"    x ∈ cone_assignments(«ports») ∧ i < m ⇒ «defect»(x, i) = K.zero ∨ ν(«defect»(x, i)) ≤ ν(η)",
		},
		Conclusion: "truncation_restriction(K, " +
			"    ν, " +
			"    {a, b}, " +
			"    cone_assignments(«ports»), " +
			"    λx:(num → num). «ports».body(α(x)), " +
			"    «ports».site, " +
			"    λx:(num → num). «ports».body(x), " +
			"    «ports».site)",
		Abbrev: Abbrev{
			{Name: "ports", Text: "power_query_ports(K, X, I, τ, u, η, a, b, m)"},
			{Name: "defect", Text: "λx:(num → num). λi:num. " +
				"    K.sub(K.sub(τ(α(x, i)), " +
				"            module_sum(K.add, K.zero, {j:num | j < m}, λj:num. K.mul(M(i, j), τ(x(j))))), " +
				"        h(i))"},
		},
	},
		"The indices at b select the monomials in the m arguments u·(lift + η·z) and those at a their "+
			"coefficients in the variables z. At b form the monomials in M applied to the arguments, plus "+
			"u·h, by integral combinations that do not depend on the ports: a monomial of degree below n "+
			"in each new argument has total degree below m·n in the old ones, so the level n is fed by "+
			"the level m·n. At a substitute W applied to z + t for z, t the defect divided by η, integral "+
			"by hypothesis and determined by the taps: an integral map on the coefficients that needs "+
			"none of degree above the target's. The monomials now have the arguments u·(lift of the image "+
			"+ η·z), and the taps of the ports are replaced by the taps of their images."),
})}
