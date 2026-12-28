package momentum_profile

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/bose_measure"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/gauss_extension"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

var PriceTurnFunctional = priceTurnFunctionalThm{family.Add(registry.ProofEntry{
	Name: "PriceTurnFunctional",
	Key:  "prop_4400e228eed2460e",
	Reading: "A tensor functional read after a number of quarter turns of the " +
		"plane is a tensor functional of the same field and valuation. Four quarter " +
		"turns give the functional back, and turning twice is turning by the sum.",
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀p:(site_tensor(A, num → real) → real). ∀k l:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
		},
		Conclusion: "tensor_functional(K, ν, price_turn(k, p)) ∧ " +
			"price_turn(4, p) = p ∧ " +
			"price_turn(k, price_turn(l, p)) = price_turn(k + l, p)",
	},
		"A quarter turn is a bijection of the points that keeps the plane, so moving the "+
			"sites of a tensor by it commutes with products, direct sums and the maps at one "+
			"site, carries a tensor on a finite set of sites to one on the turned set, and fixes "+
			"a scalar. It is an isometry, so the turned set has the width of the set. Each law of "+
			"a tensor functional for the turned functional is therefore the law of the functional "+
			"at the turned tensors. Turns compose by adding, and four of them fix every point."),
})}

var ConeValueTurn = coneValueTurnThm{family.Add(registry.ProofEntry{
	Name: "ConeValueTurn",
	Key:  "prop_8ec0bc7ce69f33cd",
	Reading: "The cone value does not depend on the vertical. For a context all of " +
		"whose sectors have positive slopes, the functional read after one quarter turn " +
		"has, at the context with its sites turned and each slope s replaced by −1 / s, the " +
		"value at every radius and the cone value that the functional has at the context.",
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀C:cone_context(A).",
		Hypotheses: []string{
			"∀i:num. i < C.arity ⇒ &0 < fst(C.sector(i)) ∧ fst(C.sector(i)) < snd(C.sector(i))",
		},
		Conclusion: "(∀r:real. " +
			"    cone_rear_value(K, price_turn(1, p), «turned», r) = cone_rear_value(K, p, C, r)) ∧ " +
			"cone_value(K, price_turn(1, p), «turned») = cone_value(K, p, C)",
		Abbrev: Abbrev{
			{Name: "turned", Text: "cone_context_of(C.arity, " +
				"    C.alphabet, " +
				"    λi:num. (-(&1 / fst(C.sector(i))), -(&1 / snd(C.sector(i)))), " +
				"    C.legs, " +
				"    λj:num. plane_turn(1, C.site(j)), " +
				"    C.body)"},
		},
	},
		"A quarter turn carries the direction of a positive slope s to that of the slope −1 / s, "+
			"hence the rear cone of a sector of positive slopes to the rear cone of the sector of "+
			"the new slopes, and it permutes the sides of the square of each radius; so it carries "+
			"the rear points of the one sector to those of the other. Turning back the sites of the "+
			"turned context with its rear taps therefore gives the context with its rear taps, at "+
			"every level of truncation, and the width in the reference term does not change under a "+
			"turn. The two values at a radius are one number, and so are their limits."),
})}

var QueryArcBound = queryArcBoundThm{family.Add(registry.ProofEntry{
	Name: "QueryArcBound",
	Key:  "prop_54f23629842442d8",
	Reading: "At one finite ring the corrected power query lies between the tap at its floor and " +
		"the join of the taps at its floor and at its point. So its capacity above the floor tap is " +
		"at least zero and at most the logarithm of the order of the group times the increase of the " +
		"width in the port sector from the floor to the pair of the floor and the point.",
	Deps: []registry.EntryLike{
		power_query.PowerQueryProbe,
		probe_lattice.ProbeExplicitTapSupplied,
		probe_lattice.ProbeDefectAttained,
		probe_lattice.ProbeTapDefect,
		probe_lattice.ProbeCapacityDefect,
		probe_lattice.ProbeLengthIncreasing,
		probe_lattice.ProbeJoinOn,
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
		Conclusion: "probe_below(K, p, probe_tap(K, X, I, a), «query») ∧ " +
			"probe_below(K, p, «query», probe_join(K, probe_tap(K, X, I, a), probe_tap(K, X, I, b))) ∧ " +
			"&0 ≤ probe_capacity(K, p, «query», a) ∧ " +
			"probe_capacity(K, p, «query», a) ≤ " +
			"(sector_width(I, {a, b}) - sector_width(I, {a})) * log(&card(X.carrier))",
		Abbrev: Abbrev{
			{Name: "query", Text: "power_query(K, X, I, τ, u, η, a, b)"},
		},
	},
		"The body of the query carries the tap of its port at the floor, so the floor tap is "+
			"supplied at the port. With taps of the port at both sites the shift by the port's "+
			"own value is an integral map at each site, controlled by the tap there, in both "+
			"directions and through truncations; it carries the query at the port to the query at "+
			"zero beside the taps, whose value is the seed value. So the query costs nothing at "+
			"the port of the join of the two taps. The capacity is the defect of the query given "+
			"the floor tap, at most that of the join of the taps, which ProbeTapDefect computes."),
})}

var QueryCircleSum = queryCircleSumThm{family.Add(registry.ProofEntry{
	Name: "QueryCircleSum",
	Key:  "prop_acb86296f49bf8b0",
	Reading: "The sum around the circle at one finite ring. The circle is cut into four " +
		"quarter arcs, the sector of the slopes between −1 and 1 read after k quarter turns, k " +
		"< 4. The capacities of the query on the four arcs sum to the ordinary value of the sum " +
		"of its terms over all ports, the limit over the truncations, less the seed value. The " +
		"sum is at most the bound at the score s, and where q letters have lifts that differ " +
		"pairwise by units it is at least that bound less the bounds at the scores q·s and s + N.",
	Deps: []registry.EntryLike{
		PriceTurnFunctional,
		ConeValueTurn,
		QueryArcBound,
		power_query.PowerQueryProbe,
		power_query.PowerQuerySeedValue,
		power_query.PowerSendIncrease,
		power_query.PowerQueryCorrectionCost,
		power_query.PowerSendBoundVanishes,
		probe_limit.ProbeAngularAdditivity,
		cone_tap_bound.ConeTapBound,
		cone_tap.ConeTapMonotone,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀τ:(num → A). " +
			"∀u η:A. " +
			"∀a b:(num → real). " +
			"∀q:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"a ∈ vec_plane",
			"b ∈ vec_plane",
			"u ∈ K.carrier",
			"u ≠ K.zero",
			"ν(u) < &0",
			"power_lift_on(K, ν, X, η, τ)",
		},
		Conclusion: "(λn:num. " +
			"    p(site_family_sum(field_ring(K), " +
			"            cone_assignments(«query».context), " +
			"            λx:(num → num). cone_term(K, cone_truncate(K, n + 1, «query».context), x)))) ⟶ " +
			"«circle» + power_send_bound(dist⟨2⟩(b, a), -(ν(u) + ν(η))) ∧ " +
			"«circle» ≤ power_send_bound(dist⟨2⟩(b, a), -ν(u)) ∧ " +
			"(∀L:set(num). " +
			"    L ⊆ X.carrier ∧ " +
			"    card(L) = q ∧ " +
			"    0 < q ∧ " +
			"    (∀c d:num. " +
			"        c ∈ L ∧ d ∈ L ∧ c ≠ d ⇒ K.sub(τ(c), τ(d)) ≠ K.zero ∧ ν(K.sub(τ(c), τ(d))) = &0) ⇒ " +
			"    power_send_bound(dist⟨2⟩(b, a), -ν(u)) - " +
			"    power_send_bound(dist⟨2⟩(b, a), -(&q * ν(u))) - " +
			"    power_send_bound(dist⟨2⟩(b, a), -(ν(u) + ν(η))) ≤ " +
			"    «circle»)",
		Abbrev: Abbrev{
			{Name: "query", Text: "power_query(K, X, (-&1, &1), τ, u, η, a, b)"},
			{Name: "circle", Text: "Σ_{k<4} probe_capacity(K, price_turn(k, p), power_query(K, X, (-&1, &1), τ, u, η, plane_turn(k, a), plane_turn(k, b)), plane_turn(k, a))"},
		},
	},
		"Translate the floor to the origin. Removing the rear taps lowers no value and the floor "+
			"tap has cone value zero, so the capacity on an arc is at most the ordinary value less "+
			"the seed value. With one more tap of the port at the point both values are explicit, "+
			"the query shifting to zero, and that tap raises the ordinary value at least as much as "+
			"the cone value, by the mixing inequality for the product with a second copy and the "+
			"shear; so the two differ by at most the width of the two sites outside the arc times "+
			"the logarithm of the order of the group. Capacities add under cuts, two readings of one "+
			"arc after different turns agreeing by ConeValueTurn, so one arc may grow to exhaust the "+
			"half circle facing the point, where the error tends to zero for the fixed ring. The "+
			"upper bound is the bound for sending powers and the cost of the correction. For the "+
			"lower bound project to the raw powers, keep the first q indices and q letters, and "+
			"invert their Vandermonde matrix: a diagonal array of the first q powers of u remains."),
})}

var LocalSystemUnitResidues = localSystemUnitResiduesThm{family.Add(registry.ProofEntry{
	Name: "LocalSystemUnitResidues",
	Key:  "prop_6cc6ffc6cbc20e3",
	Reading: "In a local limit system the number of distinct residues tends " +
		"to infinity: for every q, on a large set of indices the ring has q " +
		"letters whose lifts differ pairwise by units of the valuation ring.",
	Deps: []registry.EntryLike{
		tensor_window.LocalSystemPlace,
		tensor_window.WindowResidueRing,
		tensor_window.WindowSystemLimit,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀q:num.",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
		},
		Conclusion: "{i:D | " +
			"    ∃L:set(num). " +
			"        L ⊆ S.ring(i).carrier ∧ " +
			"        card(L) = q ∧ " +
			"        (∀y z:num. " +
			"            y ∈ L ∧ z ∈ L ∧ y ≠ z ⇒ " +
			"            window_field(S, i).sub(S.lift(i, y), S.lift(i, z)) ≠ window_field(S, i).zero ∧ " +
			"            window_valuation(S, i, window_field(S, i).sub(S.lift(i, y), S.lift(i, z))) = &0)} ∈ " +
			"S.filter",
	},
		"Take a prime l ≥ q other than p and the powers of a primitive l-th root of unity. They "+
			"generate a number field, which lies in the number field of the index on a large set, and "+
			"they are algebraic integers, so their constants are integral scalars and reduce to letters "+
			"of the ring. The difference of two of them divides l, so it is a unit at the place, and by "+
			"LocalSystemPlace its constant has valuation zero. The lifts of the letters differ from the "+
			"constants by scalars of valuation at least the precision, which is positive, so the "+
			"differences of the lifts have valuation zero too, and the letters are distinct."),
})}

var QueryCircleTotal = queryCircleTotalThm{family.Add(registry.ProofEntry{
	Name: "QueryCircleTotal",
	Key:  "prop_728ed7b77d765d3",
	Reading: "In a local limit system the capacities of a query on the four " +
		"quarter arcs of the circle sum, as a class, to the bound for sending powers " +
		"over the distance from the floor to the point at the score of the query.",
	Deps: []registry.EntryLike{
		QueryCircleSum,
		LocalSystemUnitResidues,
		PriceTurnFunctional,
		tensor_window.WindowSystemLimit,
		power_query.PowerSendBoundVanishes,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀s:real. " +
			"∀A B:(num → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"A ∈ vec_plane",
			"B ∈ vec_plane",
			"&0 < s",
			"window_multiplier(S, u, s)",
		},
		Conclusion: "ultra_equal(S.filter, " +
			"    λi:D. " +
			"        Σ_{k<4} probe_capacity(window_field(S, i), price_turn(k, window_price(S, i)), power_query(window_field(S, i), window_group(S, i), (-&1, &1), S.lift(i), u(i), S.modulus(i), plane_turn(k, A), plane_turn(k, B)), plane_turn(k, A)), " +
			"    λi:D. power_send_bound(dist⟨2⟩(B, A), s))",
	},
		"At each index of a large set QueryCircleSum holds with the precision of the index. "+
			"The precision tends to infinity, so the seed value tends to zero. For each q the "+
			"ring has, on a large set, q letters whose lifts differ pairwise by units, by "+
			"LocalSystemUnitResidues, and the bound at the score q·s tends to zero as q grows."),
})}

var QueryRawPowers = queryRawPowersThm{family.Add(registry.ProofEntry{
	Name: "QueryRawPowers",
	Key:  "prop_a94192db83694eeb",
	Reading: "The calculus of queries. On a value tapped at the floor, with a lift that is " +
		"a function of a value tapped at the floor, the increment of the query and the " +
		"increase of the cone value from sending the raw powers of the lift to the point with " +
		"the multiplier have one class. The lifts of the letters of the value are such a lift, " +
		"the value being its own witness; a product of lifts of two tapped values is another.",
	Deps: []registry.EntryLike{
		power_query.PowerQueryCorrectionCost,
		power_query.PowerQueryLiftChange,
		power_query.PowerSendExtension,
		power_query.PowerQuerySeedValue,
		power_query.PowerSendBoundVanishes,
		tensor_window.WindowSystemLimit,
		probe_limit.ProbeLimitSupplyExtension,
		probe_limit.ProbeLimitCutRule,
		cone_probe.ProbeAttachExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x:(D → (num → num) → num). " +
			"∀g:(D → (num → num) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀Y:(D → group_ops(num)). " +
			"∀w:(D → (num → num) → num). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀s:real. " +
			"∀A B:(num → real).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"A ∈ vec_plane",
			"B ∈ vec_plane",
			"&0 < s",
			"window_multiplier(S, u, s)",
			"window_context(S, C)",
			"window_value(S, C, I, x)",
			"window_supplied(S, C, window_tap(S, I, A), x)",
			"window_lifts(S, C, g, x)",
			"probe_limit_argument(S.filter, C, Y, λi:D. I, w)",
			"{i:D | " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    (∀y z:(num → num). " +
				"        y ∈ cone_assignments(C(i)) ∧ z ∈ cone_assignments(C(i)) ∧ w(i, y) = w(i, z) ⇒ " +
				"        g(i, y) = g(i, z))} ∈ " +
				"S.filter",
			"probe_limit_supplied(S.filter, " +
				"    window_field(S), " +
				"    window_valuation(S), " +
				"    window_price(S), " +
				"    C, " +
				"    λi:D. probe_tap(window_field(S, i), Y(i), I, A), " +
				"    w)",
		},
		Conclusion: "ultra_equal(S.filter, " +
			"    window_cost(S, C, window_query(S, I, u, A, B), x), " +
			"    λi:D. " +
			"        cone_value(window_field(S, i), window_price(S, i), window_send(S, C, g, u, B, i)) - " +
			"        cone_value(window_field(S, i), window_price(S, i), C(i)))",
	},
		"Attach the taps of the value and of the witness. They are supplied in the contexts, in "+
			"the contexts with the query attached and in the contexts with the powers sent, each an "+
			"extension, so attaching them changes neither increase as a class. With the taps explicit "+
			"the substitution of PowerQueryLiftChange, controlled at the floor by the taps, replaces "+
			"the lift of the letter by the given lift, and PowerQueryCorrectionCost places the value "+
			"with the query between the value with the raw powers and that value plus the seed value, "+
			"which the increment subtracts. The seed value tends to zero with the precision."),
})}

var QueryFloorChange = queryFloorChangeThm{family.Add(registry.ProofEntry{
	Name: "QueryFloorChange",
	Key:  "prop_5dd7be87019a88d2",
	Reading: "A query read on a value tapped at two floors has one increment, as a class, from " +
		"either floor. Where the second floor is no lower than the first across the sector, the query " +
		"from the second floor is the join of the query from the first with the tap at the second.",
	Deps: []registry.EntryLike{
		QueryRawPowers,
		tensor_window.WindowQueryProbe,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitJoinSupply,
		probe_lattice.ProbeTapCopySupplied,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀s:real. " +
			"∀A A' B:(num → real).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"A ∈ vec_plane",
			"A' ∈ vec_plane",
			"B ∈ vec_plane",
			"&0 < s",
			"window_multiplier(S, u, s)",
		},
		Conclusion: "(∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x:(D → (num → num) → num). " +
			"    window_context(S, C) ∧ " +
			"    window_value(S, C, I, x) ∧ " +
			"    window_supplied(S, C, window_tap(S, I, A), x) ∧ " +
			"    window_supplied(S, C, window_tap(S, I, A'), x) ⇒ " +
			"    ultra_equal(S.filter, " +
			"        window_cost(S, C, window_query(S, I, u, A, B), x), " +
			"        window_cost(S, C, window_query(S, I, u, A', B), x))) ∧ " +
			"((λn:num. A(n) - A'(n)) ∈ sector_rear_cone(I) ⇒ " +
			"    window_equal(S, " +
			"        window_query(S, I, u, A', B), " +
			"        window_join(S, window_query(S, I, u, A, B), window_tap(S, I, A'))))",
	},
		"Both increments have the class of the increase from sending the raw powers of the lifts of "+
			"the letters, by QueryRawPowers, and that increase does not mention the floor. A tap at a site "+
			"supplies the tap at every site no higher across the sector, so contexts supply the query from "+
			"the higher floor exactly when they supply the query from the lower floor and the higher tap, "+
			"in every sequence of extensions; and the order of the limit is implication of supplies."),
})}

var QueryScalarPull = queryScalarPullThm{family.Add(registry.ProofEntry{
	Name: "QueryScalarPull",
	Key:  "prop_5ad1711bdb99c2cc",
	Reading: "The pull of a query by multiplication by a scalar of the system of " +
		"valuation k, taken at the floor of the query, is the query at the score raised by " +
		"k, with any multiplier of that valuation. With the scalar one and k zero this says " +
		"that the class of a query depends on its multiplier only through the valuation.",
	Deps: []registry.EntryLike{
		QueryRawPowers,
		tensor_window.WindowQueryProbe,
		tensor_window.WindowResidueRing,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitOrderSupply,
		probe_lattice.ProbePullOn,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀c u v:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀k s:real. " +
			"∀A B:(num → real).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"A ∈ vec_plane",
			"B ∈ vec_plane",
			"&0 < s",
			"window_multiplier(S, u, s)",
			"window_scalar(S, c, k)",
			"window_multiplier(S, v, s + k)",
		},
		Conclusion: "window_equal(S, " +
			"    window_pull(S, c, A, window_query(S, I, u, A, B)), " +
			"    window_query(S, I, v, A, B))",
	},
		"Both sides are above the floor tap, so supplies are compared on values tapped at the floor. "+
			"There the pull is the query read on the product of the residue of the scalar and the value. The "+
			"scalar times the lift of the value is a lift of that product and a function of the value, so by "+
			"QueryRawPowers the increment is the increase from the raw powers of the lift of the value with "+
			"the multiplier times the scalar, of valuation s + k. Two multipliers of one valuation differ by "+
			"a unit, and scaling the index i by the i-th power of a unit is integral both ways."),
})}

var QueryProduct = queryProductThm{family.Add(registry.ProofEntry{
	Name: "QueryProduct",
	Key:  "prop_97738879204be119",
	Reading: "Queries multiply with their scores added: contexts that supply the " +
		"queries from one floor to one point at the scores s₁ and s₂ on two values supply " +
		"the query at the score s₁ + s₂ on the product of the values in the rings. The " +
		"values may have different sectors, and the sector of the product is any sector " +
		"containing both. By induction the same holds for any fixed number of factors.",
	Deps: []registry.EntryLike{
		QueryRawPowers,
		QueryScalarPull,
		tensor_window.WindowReadingBound,
		tensor_window.WindowResidueRing,
		probe_limit.ProbeMaskHomomorphism,
		probe_limit.ProbeLimitSupplyExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I I₁ I₂:prod(real, real). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x₁ x₂:(D → (num → num) → num). " +
			"∀u₁ u₂ u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀s₁ s₂:real. " +
			"∀A B:(num → real).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I₁) < snd(I₁)",
			"fst(I₂) < snd(I₂)",
			"sector_within(I₁, I)",
			"sector_within(I₂, I)",
			"A ∈ vec_plane",
			"B ∈ vec_plane",
			"&0 < s₁",
			"&0 < s₂",
			"window_multiplier(S, u₁, s₁)",
			"window_multiplier(S, u₂, s₂)",
			"window_multiplier(S, u, s₁ + s₂)",
			"window_context(S, C)",
			"window_value(S, C, I₁, x₁)",
			"window_value(S, C, I₂, x₂)",
			"window_supplied(S, C, window_query(S, I₁, u₁, A, B), x₁)",
			"window_supplied(S, C, window_query(S, I₂, u₂, A, B), x₂)",
		},
		Conclusion: "window_supplied(S, " +
			"    C, " +
			"    window_query(S, I, u, A, B), " +
			"    λi:D. λy:(num → num). S.ring(i).mul(x₁(i, y), x₂(i, y)))",
	},
		"In a sequence of extensions send the raw powers of the lifts of both values; by "+
			"QueryRawPowers this is free as a class, the supplied readings supplying the floor taps. The "+
			"two taps determine the pair of values, hence the product and the product of the lifts, which "+
			"is a lift of the product and a function of a value tapped at the floor. Selecting equal "+
			"indices on the two legs at the point is integral and gives the powers of the product of the "+
			"lifts with the product of the multipliers, so those powers are free, and QueryRawPowers read "+
			"backwards supplies the query on the product; QueryScalarPull changes the multiplier."),
})}

var QueryTapRecovery = queryTapRecoveryThm{family.Add(registry.ProofEntry{
	Name: "QueryTapRecovery",
	Key:  "prop_f9ada1857ebe4884",
	Reading: "Where a value takes at most q letters whose lifts differ " +
		"pairwise by units, contexts that supply a query on it tap it at the point " +
		"of the query at a cost of at most (q − 1) times the score, as a class.",
	Deps: []registry.EntryLike{
		QueryRawPowers,
		tensor_window.WindowReadingBound,
		tensor_window.WindowQueryProbe,
		power_query.PowerSendRecovery,
		power_query.PowerSendExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x:(D → (num → num) → num). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀s:real. " +
			"∀A B:(num → real). " +
			"∀q:num.",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"A ∈ vec_plane",
			"B ∈ vec_plane",
			"&0 < s",
			"window_multiplier(S, u, s)",
			"window_context(S, C)",
			"window_value(S, C, I, x)",
			"{i:D | " +
				"    card(image(x(i), cone_assignments(C(i)))) ≤ q ∧ " +
				"    (∀y z:(num → num). " +
				"        y ∈ cone_assignments(C(i)) ∧ z ∈ cone_assignments(C(i)) ∧ x(i, y) ≠ x(i, z) ⇒ " +
				"        window_field(S, i).sub(S.lift(i, x(i, y)), S.lift(i, x(i, z))) ≠ " +
				"        window_field(S, i).zero ∧ " +
				"        window_valuation(S, " +
				"            i, " +
				"            window_field(S, i).sub(S.lift(i, x(i, y)), S.lift(i, x(i, z)))) = " +
				"        &0)} ∈ " +
				"S.filter",
			"window_supplied(S, C, window_query(S, I, u, A, B), x)",
		},
		Conclusion: "ultra_below(S.filter, window_cost(S, C, window_tap(S, I, B), x), λi:D. (&q - &1) * s)",
	},
		"The supplied query supplies the floor tap, so by QueryRawPowers sending the raw powers "+
			"of the lifts of the letters is free as a class. Beside the powers a tap at the point "+
			"costs at most (q − 1)·s at every radius, by PowerSendRecovery, and projecting the leg "+
			"of the powers away is integral, so the tap costs no more in the contexts themselves."),
})}

var QueryPointMonotone = queryPointMonotoneThm{family.Add(registry.ProofEntry{
	Name: "QueryPointMonotone",
	Key:  "prop_337db5887363201d",
	Reading: "A query increases with its point: if a second point is no higher than the " +
		"point across the sector, the query to the second point is below the query to the point.",
	Deps: []registry.EntryLike{
		QueryFloorChange,
		tensor_window.WindowQueryProbe,
		probe_limit.ProbeTranslateDefect,
		probe_limit.ProbeLimitMeetLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀s:real. " +
			"∀A B B':(num → real).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"A ∈ vec_plane",
			"B ∈ vec_plane",
			"B' ∈ vec_plane",
			"&0 < s",
			"window_multiplier(S, u, s)",
			"(λn:num. B'(n) - B(n)) ∈ sector_rear_cone(I)",
		},
		Conclusion: "window_below(S, window_query(S, I, u, A, B'), window_query(S, I, u, A, B))",
	},
		"Translate the query by the difference of the points, which lies in the rear cone of the "+
			"sector: a probe translated by such a vector is below the probe, so the query from the "+
			"translated floor to the second point is below the query. The translated floor is no "+
			"higher than the floor, so by QueryFloorChange the query from the floor to the second "+
			"point is the join of that query with the floor tap, which the query to the point is above."),
})}

var QueryRestrictTranslate = queryRestrictTranslateThm{family.Add(registry.ProofEntry{
	Name: "QueryRestrictTranslate",
	Key:  "prop_b4038d7cd86c04db",
	Reading: "A query restricts by restricting its port sector and translates by translating " +
		"its floor and its point. The restriction is to any sector of positive length, within " +
		"the first or not: the query on a sector is one construction for every sector.",
	Deps: []registry.EntryLike{
		tensor_window.WindowQueryProbe,
		probe_limit.ProbeRestrictOn,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I J:prod(real, real). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀s:real. " +
			"∀A B v:(num → real).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"fst(J) < snd(J)",
			"A ∈ vec_plane",
			"B ∈ vec_plane",
			"v ∈ vec_plane",
			"&0 < s",
			"window_multiplier(S, u, s)",
		},
		Conclusion: "window_equal(S, " +
			"    λi:D. probe_restrict(window_query(S, I, u, A, B, i), J), " +
			"    window_query(S, J, u, A, B)) ∧ " +
			"window_equal(S, " +
			"    λi:D. probe_translate(window_query(S, I, u, A, B, i), v), " +
			"    window_query(S, I, u, λn:num. A(n) + v(n), λn:num. B(n) + v(n)))",
	},
		"The context of the query has one variable, its port, and its body mentions "+
			"neither the sector nor the sites. Restriction changes the sector of the port "+
			"and translation the two sites, so each side has the cone values of the other "+
			"with any reading attached, and the defect of a probe given itself is zero."),
})}

var QueryInterpolation = queryInterpolationThm{family.Add(registry.ProofEntry{
	Name: "QueryInterpolation",
	Key:  "prop_e1c8134e07c20985",
	Reading: "For a probe above the tap at a floor, the directed defect of the query from " +
		"that floor given the probe has a real class for every point and score, and that number " +
		"is a jointly convex and continuous function of the point and the score, between zero " +
		"and the bound for the distance at the score. The function is defined at every positive " +
		"score; the defect is read where the system has a multiplier of the score.",
	Deps: []registry.EntryLike{
		QueryScalarPull,
		QueryCircleSum,
		tensor_window.WindowQueryProbe,
		tensor_window.WindowSystemLimit,
		gauss_extension.GaussExtensionAdjoin,
		gauss_extension.GaussExtensionConvex,
		tensor_functional.TensorFunctionalMotion,
		cone_value.ConeFiniteLegsValue,
		probe_lattice.ProbeDefectAttained,
		probe_lattice.ProbeDefectTriangle,
		probe_limit.UltraClassBounded,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀A:(num → real).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"A ∈ vec_plane",
			"window_probe_on(S, I, F)",
			"window_below(S, window_tap(S, I, A), F)",
		},
		Conclusion: "∃Φ:((num → real) → real → real). " +
			"    (∀B:(num → real). " +
			"    ∀s:real. " +
			"    ∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"        B ∈ vec_plane ∧ &0 < s ∧ window_multiplier(S, u, s) ⇒ " +
			"        ultra_equal(S.filter, " +
			"            window_defect(S, window_query(S, I, u, A, B), F), " +
			"            λi:D. Φ(B, s))) ∧ " +
			"    (∀B:(num → real). ∀s:real. " +
			"        B ∈ vec_plane ∧ &0 < s ⇒ &0 ≤ Φ(B, s) ∧ Φ(B, s) ≤ power_send_bound(dist⟨2⟩(B, A), s)) ∧ " +
			"    (∀B₁ B₂:(num → real). ∀s₁ s₂ α:real. " +
			"        B₁ ∈ vec_plane ∧ B₂ ∈ vec_plane ∧ &0 < s₁ ∧ &0 < s₂ ∧ &0 ≤ α ∧ α ≤ &1 ⇒ " +
			"        Φ(λn:num. α * B₁(n) + (&1 - α) * B₂(n), α * s₁ + (&1 - α) * s₂) ≤ " +
			"        α * Φ(B₁, s₁) + (&1 - α) * Φ(B₂, s₂)) ∧ " +
			"    (∀B:(num → real). ∀s e:real. " +
			"        B ∈ vec_plane ∧ &0 < s ∧ &0 < e ⇒ " +
			"        ∃δ:real. " +
			"            &0 < δ ∧ " +
			"            (∀B':(num → real). ∀s':real. " +
			"                B' ∈ vec_plane ∧ &0 < s' ∧ dist⟨2⟩(B', B) < δ ∧ |s' - s| < δ ⇒ " +
			"                |Φ(B', s') - Φ(B, s)| < e))",
	},
		"The defect is at least zero and at most the capacity of the query, the tap being below the "+
			"probe, and the capacity on a sector is at most the ordinary value less the seed value, "+
			"hence at most the bound, by the argument of QueryCircleSum; so its class is a real number. "+
			"At each index test the defect on the port of the probe and take for the multiplier a new "+
			"formal variable of weight s: adjoining it changes no earlier value, and it gives the query "+
			"of every multiplier of that valuation up to a unit. At a fixed rear radius and a fixed "+
			"truncation the terms are polynomial tensors on finite legs: clear the denominators free of "+
			"the new variable and the bracket before the seed value is jointly convex in the point and "+
			"the weight, by GaussExtensionConvex together with the convexity of a tensor functional in "+
			"the sites; no form of the Gauss estimates on infinite legs is needed. At a fixed radius "+
			"the brackets increase with the truncation to the rear value, and as the radius grows they "+
			"tend to the cone value; a pointwise supremum and a pointwise limit of jointly convex "+
			"functions are jointly convex. The seed values tend to zero at each of the three points of "+
			"a convexity inequality. A finite convex function on an open convex set is continuous."),
})}

var QueryInterpolationOrder = queryInterpolationOrderThm{family.Add(registry.ProofEntry{
	Name: "QueryInterpolationOrder",
	Key:  "prop_bad4fb75f2ea9605",
	Reading: "Interpolation of queries: for 0 < α < 1 the query to the point α·B₁ + (1 − α)·B₂ " +
		"at the score α·s is below the join of the query to B₁ at the score s with the tap at B₂.",
	Deps: []registry.EntryLike{
		QueryInterpolation,
		QueryArcBound,
		tensor_window.WindowQueryProbe,
		probe_limit.ProbeLimitJoinSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀u v:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀s α:real. " +
			"∀A B₁ B₂:(num → real).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"A ∈ vec_plane",
			"B₁ ∈ vec_plane",
			"B₂ ∈ vec_plane",
			"&0 < s",
			"&0 < α",
			"α < &1",
			"window_multiplier(S, u, s)",
			"window_multiplier(S, v, α * s)",
		},
		Conclusion: "window_below(S, " +
			"    window_query(S, I, v, A, λn:num. α * B₁(n) + (&1 - α) * B₂(n)), " +
			"    window_join(S, window_query(S, I, u, A, B₁), window_tap(S, I, B₂)))",
	},
		"Take for the probe the join of the query to B₁ with the tap at B₂, which is above the "+
			"floor tap. The function of QueryInterpolation reads the defect only at scores the system "+
			"has a multiplier of, so first adjoin at every index new formal variables of weights "+
			"s′(k) decreasing to zero: adjoining them changes no earlier value, and in the larger "+
			"system QueryInterpolation gives a function that reads the defect at s, at α·s and at "+
			"every s′(k). It vanishes at (B₁, s), and at (B₂, s′(k)), the query to B₂ lying below the "+
			"join of the taps at the floor and at B₂ by QueryArcBound. By convexity it vanishes at "+
			"the combination with the weights α and 1 − α, whose score α·s + (1 − α)·s′(k) decreases "+
			"to α·s, and by continuity at the score α·s, where it is the defect of the query with v."),
})}

var AngularCapacityUnique = angularCapacityUniqueThm{family.Add(registry.ProofEntry{
	Name: "AngularCapacityUnique",
	Key:  "prop_51503b821d10dd73",
	Reading: "A family of capacities on the arcs of the circle is determined by " +
		"its sums around the circle: two families at one positive score are equal " +
		"on every arc shorter than a half circle. The sums alone fix only the " +
		"total; it is the monotonicity on each arc that divides it among the arcs.",
	Build: family.Card(Statement{
		Binders: "∀s:real. ∀F G:(real → real → (num → real) → real). ∀θ₁ θ₂:real. ∀v:(num → real).",
		Hypotheses: []string{
			"&0 < s",
			"angular_capacity_family(s, F)",
			"angular_capacity_family(s, G)",
			"θ₁ < θ₂",
			"θ₂ < θ₁ + π",
			"v ∈ vec_plane",
		},
		Conclusion: "F(θ₁, θ₂, v) = G(θ₁, θ₂, v)",
	},
		"For each nonintegral α > 1 take the Mellin transform of a member along the rays, the integral "+
			"of t^(−α) times its value at t·v against dt / t: it is finite and continuous, the full sum "+
			"decaying faster than every power at zero and growing at most like t·log t; it is homogeneous "+
			"of degree α and keeps the monotonicity. On an arc of small width h centred at the unit vector "+
			"c the transform at a unit vector v is its value at c times (c·v)₊^α + O(h), by comparison with "+
			"the multiples of c. Summed over a cut of mesh δ this is a convolution of the measure of the "+
			"weights with the kernel (cos θ)₊^α, whose cosine coefficients c_j satisfy (α + j + 2)·c_(j+2) "+
			"= (α − j)·c_j with c₀ and c₁ positive, so none vanishes; the weights therefore converge weakly "+
			"to a multiple of the angle. Summing over the pieces of a fixed arc gives its transform for "+
			"every nonintegral α > 1, hence, the transform being holomorphic in α, on the half plane; on a "+
			"vertical line it is a Fourier transform, which determines the member on each ray."),
})}

var QueryBoseLaw = queryBoseLawThm{family.Add(registry.ProofEntry{
	Name: "QueryBoseLaw",
	Key:  "prop_ca1a62cf12fd200f",
	Reading: "The Bose law. In a local limit system the capacity of a query above the " +
		"tap at its floor, on a sector, is the integral over the momenta of the sector of " +
		"the positive part of ξ·(B − A) − s against the Bose measure, s the score. In the " +
		"coordinates of slope and radius it is the integral against the capacity measure " +
		"of the excess of the temperature of the query above the temperature of the floor.",
	Deps: []registry.EntryLike{
		QueryCircleTotal,
		ConeValueTurn,
		PriceTurnFunctional,
		QueryArcBound,
		QueryInterpolation,
		QueryPointMonotone,
		QueryRestrictTranslate,
		AngularCapacityUnique,
		bose_measure.BoseMeasure,
		bose_measure.HingeUniqueness,
		probe_limit.ProbeAngularAdditivity,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀s:real. " +
			"∀A B:(num → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"A ∈ vec_plane",
			"B ∈ vec_plane",
			"&0 < s",
			"window_multiplier(S, u, s)",
		},
		Conclusion: "ultra_equal(S.filter, " +
			"    window_capacity(S, window_query(S, I, u, A, B), A), " +
			"    λi:D. «hinge») ∧ " +
			"«hinge» = capacity_integral(I, λξ:(num → real). max((⟪ξ, λn:num. B(n) - A(n)⟫_2 - s) / ξ(1), &0))",
		Abbrev: Abbrev{
			{Name: "hinge", Text: "measure_integral(vec_plane ∖ {λn:num. &0}, " +
				"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λn:num. &0})), " +
				"    bose_mass, " +
				"    λξ:(num → real). COND(ξ ∈ momentum_cone(I), max(⟪ξ, λn:num. B(n) - A(n)⟫_2 - s, &0), &0))"},
		},
	},
		"Apply AngularCapacityUnique to two families, as functions of the displacement from the floor to "+
			"the point. The first is the capacity of the query: an arc within a half circle about an axis is "+
			"a sector read after quarter turns, two readings of one arc agreeing by ConeValueTurn, and a "+
			"longer arc is cut into such arcs. The capacities add under cuts by ProbeAngularAdditivity, sum "+
			"to the bound around the circle by QueryCircleTotal, are continuous by QueryInterpolation with "+
			"the floor tap for the probe, increase with the point by QueryPointMonotone, and depend on the "+
			"displacement only, a translation changing no capacity. The second is the integral of the hinge "+
			"over the momenta of the arc: it is convex in the displacement, monotone pointwise in the "+
			"integrand, and sums around the circle to the hinge integral of BoseMeasure, which is the bound. "+
			"It adds under cuts because a ray is null for the Bose measure. That, and its invariance under "+
			"rotations, are read off the measure built from the projections of vectors of uniform direction; "+
			"HingeUniqueness compares measures only, so that construction is first shown to be a measure on "+
			"the punctured plane with the hinge integrals, and is then the Bose measure. The second form is "+
			"the change of density from the Bose measure to the capacity measure, the radius being positive "+
			"on the nonzero momenta of a sector."),
})}

var CapacityMeasureDensity = capacityMeasureDensityThm{family.Add(registry.ProofEntry{
	Name: "CapacityMeasureDensity",
	Key:  "prop_1ae82224b36d5658",
	Reading: "The capacity measure has, against the measure of windows dω · dr / " +
		"r, a density that is a function of the Euclidean length of the momentum: " +
		"positive, continuous, one at zero and exponentially small at infinity. So " +
		"the momenta of radius at least a positive bound have finite capacity measure.",
	Deps: []registry.EntryLike{
		bose_measure.BoseMeasure,
		bose_measure.HingeUniqueness,
	},
	Build: family.Card(
		"∃φ:(real → real). "+
			"    real_continuous_on({y:real | &0 ≤ y}, φ) ∧ "+
			"    φ(&0) = &1 ∧ "+
			"    (∀y:real. &0 ≤ y ⇒ &0 < φ(y)) ∧ "+
			"    (∃c M:real. &0 < c ∧ (∀y:real. &0 ≤ y ⇒ φ(y) ≤ M * exp(-(c * y)))) ∧ "+
			"    (∀E:set(num → real). "+
			"        E ∈ borel_sets(euclidean_topology(2)) ∧ "+
			"        E ⊆ {ξ:num → real | ξ ∈ vec_plane ∧ &0 < ξ(1)} ⇒ "+
			"        capacity_measure(E) = "+
			"        density_measure(vec_plane, "+
			"            borel_sets(euclidean_topology(2)), "+
			"            window_measure, "+
			"            λξ:(num → real). extended_of_real(φ(‖ξ‖_2)), "+
			"            E)) ∧ "+
			"    (∀r:real. "+
			"        &0 < r ⇒ capacity_measure({ξ:num → real | ξ ∈ vec_plane ∧ r ≤ ξ(1)}) ≠ extended_infinity)",
		"Twice the sum over n ≥ 1 of the laws of X / n, X the projection to the plane of a vector "+
			"of uniform direction in space whose length has the density t·e^(−t), is a measure on the "+
			"punctured plane with the hinge integrals, so it is the Bose measure by HingeUniqueness. "+
			"Its angle is uniform, and its length y has the density π·y^(−2)·φ(y), where φ(y) = (2 / "+
			"π)·E[a·g(y / a)] with a the length of the projection of a uniform unit vector and g(t) = "+
			"t³·e^(−t)·(1 + e^(−t)) / (1 − e^(−t))³. The function g extends continuously by g(0) = 2 "+
			"and decays exponentially, and E[a] = π / 4, which gives φ(0) = 1; dominated convergence "+
			"gives the rest. Multiply by the radius and change to the coordinates of slope and "+
			"radius. The tail is finite because the length is at least the radius."),
})}

var CapacityMeasureSmallRadii = capacityMeasureSmallRadiiThm{family.Add(registry.ProofEntry{
	Name: "CapacityMeasureSmallRadii",
	Key:  "prop_ee5600b41982c50e",
	Reading: "Near the zero momentum the capacity measure of a band of radii depends only on the " +
		"ratio of its ends: the momenta of a sector with radius between δ and ρ·δ have a capacity " +
		"measure that tends, as δ decreases to zero, to the angular mass of the sector times log ρ.",
	Deps: []registry.EntryLike{
		CapacityMeasureDensity,
	},
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀ρ:real.",
		Hypotheses: []string{
			"fst(I) < snd(I)",
			"&1 < ρ",
		},
		Conclusion: "(λδ:real. " +
			"    capacity_integral(I, λξ:(num → real). COND(δ < ξ(1) ∧ ξ(1) < ρ * δ, &1, &0))) ⟶ " +
			"sector_width(I, {depth_site(&1)}) * log(ρ) (at &0 within {δ:real | &0 < δ})",
	},
		"On a sector the slope is bounded, so the length of a momentum of the band is at most a constant "+
			"times ρ·δ and the density of CapacityMeasureDensity tends to one uniformly on the band. The "+
			"measure of windows of the band is the angular mass of the sector times log ρ for every δ."),
})}

var QueryFixedAlphabet = queryFixedAlphabetThm{family.Add(registry.ProofEntry{
	Name: "QueryFixedAlphabet",
	Key:  "prop_926550e972d85375",
	Reading: "Powers on a fixed alphabet. Take a fresh variable of a sector, tapped only at " +
		"the depth zero, over q letters whose lifts differ pairwise by units, and send the powers " +
		"of its lift to the depth one at the score s. The cone value rises by at least the cost " +
		"of tapping the variable at the depth one, the angular mass of the sector times log q, " +
		"less (q − 1)·s, and by at most that cost and at most the capacity of the query from zero " +
		"to one. So the increase tends to the cost of the tap as the score decreases to zero.",
	Deps: []registry.EntryLike{
		QueryRawPowers,
		tensor_window.WindowReadingBound,
		tensor_window.WindowQueryProbe,
		power_query.PowerSendRecovery,
		cone_translation.ConeLabelSecondTap,
		cone_tap_bound.ConeTapBound,
		cone_tap.ConeTapMonotone,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀Q:(D → set(num)). " +
			"∀q:num. " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀s:real.",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"&0 < s",
			"window_multiplier(S, u, s)",
			"0 < q",
			"{i:D | " +
				"    Q(i) ⊆ S.ring(i).carrier ∧ " +
				"    card(Q(i)) = q ∧ " +
				"    (∀y z:num. " +
				"        y ∈ Q(i) ∧ z ∈ Q(i) ∧ y ≠ z ⇒ " +
				"        window_field(S, i).sub(S.lift(i, y), S.lift(i, z)) ≠ window_field(S, i).zero ∧ " +
				"        window_valuation(S, i, window_field(S, i).sub(S.lift(i, y), S.lift(i, z))) = &0)} ∈ " +
				"S.filter",
		},
		Conclusion: "ultra_below(S.filter, " +
			"    λi:D. sector_width(I, {depth_site(&1)}) * log(&q) - (&q - &1) * s, " +
			"    «gain») ∧ " +
			"ultra_below(S.filter, «gain», λi:D. sector_width(I, {depth_site(&1)}) * log(&q)) ∧ " +
			"ultra_below(S.filter, " +
			"    «gain», " +
			"    window_capacity(S, window_query(S, I, u, depth_site(&0), depth_site(&1)), depth_site(&0)))",
		Abbrev: Abbrev{
			{Name: "gain", Text: "λi:D. " +
				"    cone_value(window_field(S, i), " +
				"        window_price(S, i), " +
				"        power_send(window_field(S, i), " +
				"            cone_label(window_field(S, i), Q(i), I, 1, λj:num. depth_site(&0)), " +
				"            λx:(num → num). S.lift(i, x(0)), " +
				"            u(i), " +
				"            depth_site(&1))) - " +
				"    cone_value(window_field(S, i), " +
				"        window_price(S, i), " +
				"        cone_label(window_field(S, i), Q(i), I, 1, λj:num. depth_site(&0)))"},
		},
	},
		"A tap of the variable at the depth one supplies the powers there, each a function of the "+
			"letter, and by ConeLabelSecondTap it costs the angular mass times log q; an added tap lowers "+
			"no value, which is the first upper bound. By QueryRawPowers the increase is the increment of "+
			"the query on the variable, which is tapped at the floor, and WindowReadingBound bounds that "+
			"by the capacity. Beside the powers the tap at the depth one costs at most (q − 1)·s by "+
			"PowerSendRecovery, and adding the leg of the powers lowers no value, which is the lower bound."),
})}

var VerticalExpressionCapacity = verticalExpressionCapacityThm{family.Add(registry.ProofEntry{
	Name: "VerticalExpressionCapacity",
	Key:  "prop_d583e6aab722a81b",
	Reading: "In a local limit system a vertical query expression at a floor " +
		"is a probe of the system above the tap at the floor, its function is a " +
		"profile at the floor, and its capacity above that tap is the integral of " +
		"the excess of its function over the floor against the capacity measure.",
	Deps: []registry.EntryLike{
		QueryBoseLaw,
		QueryFloorChange,
		QueryPointMonotone,
		QueryInterpolationOrder,
		QueryArcBound,
		tensor_window.WindowQueryProbe,
		probe_limit.ProbeLimitMeetLattice,
		probe_lattice.ProbeMeetLattice,
		probe_lattice.ProbeJoinOn,
		probe_lattice.ProbeContraction,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"vertical_query_expression(S, I, a, F, f)",
		},
		Conclusion: "window_probe_on(S, I, F) ∧ " +
			"window_below(S, window_tap(S, I, depth_site(a)), F) ∧ " +
			"momentum_profile(I, a, f) ∧ " +
			"ultra_equal(S.filter, " +
			"    window_capacity(S, F, depth_site(a)), " +
			"    λi:D. capacity_integral(I, λξ:(num → real). f(ξ) - a))",
	},
		"The function is a finite expression in clipped lines in 1 / r, each bounded, at least the "+
			"floor and equal to it at small radii. For the capacity first bound every expression from "+
			"above. With x the supremum of the 1 / r at which the function exceeds a height h ≥ a and S "+
			"above every score of the expression, the join of the expression with the tap at h is below "+
			"the one query from h to the depth h + S·x at the score S: for one query this is "+
			"QueryInterpolationOrder between that query and the tap at h, the widths combine by maximum "+
			"and minimum, and the majorant grows with the width by QueryPointMonotone. By the valuation "+
			"of length the capacity between two heights h ≤ j is that of the meet of the raised "+
			"expression with the tap at j, at most that of the majorant, which QueryBoseLaw computes and "+
			"which is at most (j − h) times the capacity measure of the momenta where the function "+
			"exceeds h. Summing over a fine subdivision of the heights gives the integral as an upper "+
			"bound. It is exact for one query, and if exact for two expressions the bounds for their join "+
			"and meet add to the sum of the two capacities, on the probes by the valuation of length and "+
			"on the functions because a maximum and a minimum add to the sum; so both are exact."),
})}

var VerticalExpressionDefect = verticalExpressionDefectThm{family.Add(registry.ProofEntry{
	Name: "VerticalExpressionDefect",
	Key:  "prop_b811d825af0e8207",
	Reading: "The directed defect of one vertical query expression given another " +
		"at the same floor is the integral of the positive part of the difference of " +
		"their functions against the capacity measure. So two expressions whose " +
		"functions agree on the momenta of the sector are one probe class.",
	Deps: []registry.EntryLike{
		VerticalExpressionCapacity,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀F G:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀f g:((num → real) → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"vertical_query_expression(S, I, a, F, f)",
			"vertical_query_expression(S, I, a, G, g)",
		},
		Conclusion: "ultra_equal(S.filter, " +
			"    window_defect(S, G, F), " +
			"    λi:D. capacity_integral(I, λξ:(num → real). max(g(ξ) - f(ξ), &0))) ∧ " +
			"((∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f(ξ) = g(ξ)) ⇒ window_equal(S, F, G))",
	},
		"The join of the two expressions is an expression whose function is the maximum, and "+
			"the defect is the capacity of the join less the capacity of the first, both given "+
			"by VerticalExpressionCapacity; the maximum less the first function is the positive "+
			"part of the difference. Functions that agree on the cone give both defects zero."),
})}

var VerticalExpressionMoves = verticalExpressionMovesThm{family.Add(registry.ProofEntry{
	Name: "VerticalExpressionMoves",
	Key:  "prop_4d7d7ca586a1eca9",
	Reading: "Restriction and vertical translation of vertical query expressions. The " +
		"restriction of an expression to a sector within its sector is every expression " +
		"there with the same function, and its translate by a depth r is every expression " +
		"at the floor raised by r whose function is the function raised by r.",
	Deps: []registry.EntryLike{
		VerticalExpressionDefect,
		QueryRestrictTranslate,
		probe_limit.ProbeRestrictLattice,
		cone_probe.ProbeTranslateOn,
		probe_lattice.ProbeDefectTranslation,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I J:prod(real, real). " +
			"∀a r:real. " +
			"∀F G₁ G₂:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀f g₁ g₂:((num → real) → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"vertical_query_expression(S, I, a, F, f)",
		},
		Conclusion: "(fst(J) < snd(J) ∧ " +
			"    sector_within(J, I) ∧ " +
			"    vertical_query_expression(S, J, a, G₁, g₁) ∧ " +
			"    (∀ξ:(num → real). ξ ∈ momentum_cone(J) ∧ &0 < ξ(1) ⇒ g₁(ξ) = f(ξ)) ⇒ " +
			"    window_equal(S, λi:D. probe_restrict(F(i), J), G₁)) ∧ " +
			"(vertical_query_expression(S, I, a + r, G₂, g₂) ∧ " +
			"    (∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ g₂(ξ) = f(ξ) + r) ⇒ " +
			"    window_equal(S, λi:D. probe_translate(F(i), depth_site(r)), G₂))",
	},
		"Restriction and translation act on one query as QueryRestrictTranslate says and "+
			"commute with joins and meets up to the order of the limit, so by induction the "+
			"restricted, or the translated, expression is an expression of the same shape on the "+
			"smaller sector, or at the raised floor, with the function restricted, or raised. "+
			"VerticalExpressionDefect identifies it with every expression of that function."),
})}

var VerticalExpressionPullFloor = verticalExpressionPullFloorThm{family.Add(registry.ProofEntry{
	Name: "VerticalExpressionPullFloor",
	Key:  "prop_8e459a10da639808",
	Reading: "Pull and change of floor for vertical query expressions. For an expression " +
		"at the floor a with the function f, a height h ≥ a and a scalar of the system of " +
		"valuation k, the pull by the scalar at the floor a, joined with the tap at h, is " +
		"every expression at the floor h whose function is the greater of h and f − k / r.",
	Deps: []registry.EntryLike{
		VerticalExpressionCapacity,
		VerticalExpressionDefect,
		QueryScalarPull,
		QueryFloorChange,
		probe_limit.ProbeLimitPullReading,
		probe_lattice.ProbePullContracts,
		probe_lattice.ProbePullJoin,
		probe_lattice.ProbeContraction,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a h k:real. " +
			"∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀F G:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀f g:((num → real) → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"vertical_query_expression(S, I, a, F, f)",
			"a ≤ h",
			"window_scalar(S, c, k)",
			"vertical_query_expression(S, I, h, G, g)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ g(ξ) = max(h, f(ξ) - k / ξ(1))",
		},
		Conclusion: "window_equal(S, " +
			"    window_join(S, window_pull(S, c, depth_site(a), F), window_tap(S, I, depth_site(h))), " +
			"    G)",
	},
		"For one query the pull raises the score by k and the join raises the floor, by "+
			"QueryScalarPull and QueryFloorChange. Pull and join with a tap are monotone and keep "+
			"joins, so by induction the left side is below the expression at the floor h obtained by "+
			"transforming every query, which has the function asked and is G as a class. If that "+
			"function is h everywhere the bound is the tap at h. Otherwise let u₀ be the last 1 / r at "+
			"which f exceeds h + k / r and take the single query from the floor a through the point "+
			"(u₀, f(u₀)) with a score S above every score of the expression: its function is at least f "+
			"before u₀ and at most f after, the function of an expression being Lipschitz in 1 / r with "+
			"a constant at most its greatest score. Pull and join contract directed defects, so the "+
			"capacity above h of the left side is at least that of the transformed query less the "+
			"defect of the query given the expression; the two integrals differ by exactly the integral "+
			"of the positive part of f − k / r − h. Comparable probes of one capacity are one class."),
})}

var MonotoneProfileApproximation = monotoneProfileApproximationThm{family.Add(registry.ProofEntry{
	Name: "MonotoneProfileApproximation",
	Key:  "prop_25da63f35937f407",
	Reading: "In a local limit system every radial profile that does not " +
		"decrease with the radius is a limit in the mean, for the capacity " +
		"measure, of functions of vertical query expressions at its floor.",
	Deps: []registry.EntryLike{
		VerticalExpressionCapacity,
		CapacityMeasureDensity,
		tensor_window.LocalSystemPlace,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a e:real. " +
			"∀f:((num → real) → real). " +
			"∀φ:(real → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f(ξ) = φ(ξ(1))",
			"∀r₁ r₂:real. &0 < r₁ ∧ r₁ ≤ r₂ ⇒ φ(r₁) ≤ φ(r₂)",
			"&0 < e",
		},
		Conclusion: "∃F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∃g:((num → real) → real). " +
			"    vertical_query_expression(S, I, a, F, g) ∧ " +
			"    capacity_integral(I, λξ:(num → real). |g(ξ) - f(ξ)|) < e",
	},
		"The roots of p, read as constants, are multipliers of the system on a large set of "+
			"indices, so the scores with a multiplier are dense in the positive numbers. The step "+
			"of height b on the radii above 1 / L is approximated by the minimum of two clipped "+
			"lines, one nearly horizontal from b at a small score and one steep reaching the floor "+
			"at 1 / L at a large score: the excesses are at most b − a and vanish below the radius "+
			"1 / L, where the capacity measure is finite. Finite maxima of such minima approximate "+
			"the finite sums of steps, and rounding the profile down to a fine mesh of heights "+
			"from the floor gives such a sum, all the excesses vanishing below one radius."),
})}

var MonotoneProfileProbe = monotoneProfileProbeThm{family.Add(registry.ProofEntry{
	Name: "MonotoneProfileProbe",
	Key:  "prop_e7a2be5dbde01a8a",
	Reading: "A radial profile that does not decrease with the radius has a " +
		"probe: a probe of the system whose directed defects against every vertical " +
		"query expression at the floor are the integrals of the positive parts of " +
		"the differences of the functions. Any two such probes are one class.",
	Deps: []registry.EntryLike{
		MonotoneProfileApproximation,
		VerticalExpressionDefect,
		VerticalExpressionCapacity,
		tensor_window.WindowSystemLimit,
		probe_limit.ProbeLimitComplete,
		probe_lattice.ProbeDefectTriangle,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀φ:(real → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f(ξ) = φ(ξ(1))",
			"∀r₁ r₂:real. &0 < r₁ ∧ r₁ ≤ r₂ ⇒ φ(r₁) ≤ φ(r₂)",
		},
		Conclusion: "(∃W:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    vertical_profile_probe(S, I, a, f, W)) ∧ " +
			"(∀W₁ W₂:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    vertical_profile_probe(S, I, a, f, W₁) ∧ vertical_profile_probe(S, I, a, f, W₂) ⇒ " +
			"    window_equal(S, W₁, W₂))",
	},
		"Take expressions whose functions converge to the profile in the mean, by "+
			"MonotoneProfileApproximation. By VerticalExpressionDefect their distances as probes are the "+
			"distances of their functions, so they are Cauchy and converge to a sequence of probes by "+
			"ProbeLimitComplete. The defect against a fixed expression changes by at most the distance, "+
			"by the triangle inequality, so it is the limit of the integrals for the approximants, which "+
			"is the integral for the profile. Two probes with these defects are within twice the "+
			"distance of the profile from any expression's function, hence at distance zero."),
})}

var MonotoneProfileRules = monotoneProfileRulesThm{family.Add(registry.ProofEntry{
	Name: "MonotoneProfileRules",
	Key:  "prop_218836464a29018c",
	Reading: "The rules of profile probes for the radial profiles that do not decrease with " +
		"the radius. The probe of such a profile is above the tap at the floor with capacity the " +
		"integral of the excess; the defect of one given another is the integral of the positive " +
		"part of the difference; joins and meets are the probes of the maximum and the minimum; " +
		"the pull by a scalar of valuation k joined with the tap at a height h above the floor is " +
		"the probe at the floor h of the greater of h and the profile less k / r; and restrictions " +
		"and vertical translates are the probes of the restricted and of the raised profile.",
	Deps: []registry.EntryLike{
		MonotoneProfileProbe,
		MonotoneProfileApproximation,
		VerticalExpressionCapacity,
		VerticalExpressionDefect,
		VerticalExpressionMoves,
		VerticalExpressionPullFloor,
		probe_limit.ProbeLimitClosed,
		probe_limit.ProbeLimitAngular,
		probe_lattice.ProbeContraction,
		probe_lattice.ProbePullContracts,
		cone_probe.ProbeTranslateOn,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f₁ f₂:((num → real) → real). " +
			"∀φ₁ φ₂:(real → real). " +
			"∀W₁ W₂:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f₁)",
			"momentum_profile(I, a, f₂)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f₁(ξ) = φ₁(ξ(1)) ∧ f₂(ξ) = φ₂(ξ(1))",
			"∀r₁ r₂:real. &0 < r₁ ∧ r₁ ≤ r₂ ⇒ φ₁(r₁) ≤ φ₁(r₂) ∧ φ₂(r₁) ≤ φ₂(r₂)",
			"vertical_profile_probe(S, I, a, f₁, W₁)",
			"vertical_profile_probe(S, I, a, f₂, W₂)",
		},
		Conclusion: "window_below(S, window_tap(S, I, depth_site(a)), W₁) ∧ " +
			"ultra_equal(S.filter, " +
			"    window_capacity(S, W₁, depth_site(a)), " +
			"    λi:D. capacity_integral(I, λξ:(num → real). f₁(ξ) - a)) ∧ " +
			"ultra_equal(S.filter, " +
			"    window_defect(S, W₂, W₁), " +
			"    λi:D. capacity_integral(I, λξ:(num → real). max(f₂(ξ) - f₁(ξ), &0))) ∧ " +
			"vertical_profile_probe(S, I, a, λξ:(num → real). max(f₁(ξ), f₂(ξ)), window_join(S, W₁, W₂)) ∧ " +
			"vertical_profile_probe(S, I, a, λξ:(num → real). min(f₁(ξ), f₂(ξ)), window_meet(S, W₁, W₂)) ∧ " +
			"(∀h k:real. ∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"    a ≤ h ∧ window_scalar(S, c, k) ⇒ " +
			"    vertical_profile_probe(S, " +
			"        I, " +
			"        h, " +
			"        λξ:(num → real). max(h, f₁(ξ) - k / ξ(1)), " +
			"        window_join(S, " +
			"            window_pull(S, c, depth_site(a), W₁), " +
			"            window_tap(S, I, depth_site(h))))) ∧ " +
			"(∀J:prod(real, real). " +
			"    fst(J) < snd(J) ∧ sector_within(J, I) ⇒ " +
			"    vertical_profile_probe(S, J, a, f₁, λi:D. probe_restrict(W₁(i), J))) ∧ " +
			"(∀r:real. " +
			"    vertical_profile_probe(S, " +
			"        I, " +
			"        a + r, " +
			"        λξ:(num → real). f₁(ξ) + r, " +
			"        λi:D. probe_translate(W₁(i), depth_site(r))))",
	},
		"Each probe is the limit, in the distance of probes, of expressions whose functions "+
			"converge to its profile in the mean. Joins, meets, pulls above a floor, joins with a "+
			"tap, restrictions and translations do not increase the distance of probes, and the "+
			"corresponding operations on functions do not increase the distance in the mean: two "+
			"images under the greater of h and the function less k / r differ pointwise by at most "+
			"the two functions. So each identity of VerticalExpressionDefect, "+
			"VerticalExpressionMoves and VerticalExpressionPullFloor for the approximants passes to "+
			"the limit on both sides. The tap at the floor is the class of the query from the floor "+
			"to itself, an expression with the constant function, which gives the first two rules."),
})}

var WindowPullInterval = windowPullIntervalThm{family.Add(registry.ProofEntry{
	Name: "WindowPullInterval",
	Key:  "prop_4792158e5ddbc6a",
	Reading: "The interval lemma in a window system. Let two probes above a floor " +
		"tap, one below the other, have the directed defect of the upper given the " +
		"lower preserved by the pull by a scalar of the system at that floor. Then the " +
		"pull preserves the directed defect of every two probes between them, and every " +
		"probe between the two pulls is the pull of a probe between the two, as a class.",
	Deps: []registry.EntryLike{
		tensor_window.WindowSystemLimit,
		tensor_window.WindowResidueRing,
		probe_lattice.ProbePullInterval,
		probe_lattice.ProbePullContracts,
		probe_lattice.ProbePullJoin,
		probe_limit.ProbeLimitTransferGreatest,
		probe_limit.ProbeLimitMeetLattice,
		probe_limit.ProbeLimitPullReading,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀k:real. " +
			"∀A:(num → real). " +
			"∀F₀ F₁:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"A ∈ vec_plane",
			"window_scalar(S, c, k)",
			"window_probe_on(S, I, F₀)",
			"window_probe_on(S, I, F₁)",
			"window_below(S, window_tap(S, I, A), F₀)",
			"window_below(S, F₀, F₁)",
			"ultra_equal(S.filter, " +
				"    window_defect(S, window_pull(S, c, A, F₁), window_pull(S, c, A, F₀)), " +
				"    window_defect(S, F₁, F₀))",
		},
		Conclusion: "(∀G₁ G₂:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    window_probe_on(S, I, G₁) ∧ " +
			"    window_below(S, F₀, G₁) ∧ " +
			"    window_below(S, G₁, F₁) ∧ " +
			"    window_probe_on(S, I, G₂) ∧ " +
			"    window_below(S, F₀, G₂) ∧ " +
			"    window_below(S, G₂, F₁) ⇒ " +
			"    ultra_equal(S.filter, " +
			"        window_defect(S, window_pull(S, c, A, G₂), window_pull(S, c, A, G₁)), " +
			"        window_defect(S, G₂, G₁))) ∧ " +
			"(∀V:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    window_probe_on(S, I, V) ∧ " +
			"    window_below(S, window_pull(S, c, A, F₀), V) ∧ " +
			"    window_below(S, V, window_pull(S, c, A, F₁)) ⇒ " +
			"    ∃U:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"        window_probe_on(S, I, U) ∧ " +
			"        window_below(S, F₀, U) ∧ " +
			"        window_below(S, U, F₁) ∧ " +
			"        window_equal(S, window_pull(S, c, A, U), V))",
	},
		"Multiplication by the residue of the scalar is an endomorphism of the additive group of the "+
			"ring on a large set of indices. A probe above the floor only in the order of the limit is "+
			"replaced by its join with the floor tap, an equal class above the floor at every index. Pull "+
			"does not increase a directed defect at any index; split the increase from the lower to the "+
			"upper probe at the ends of a pair between them, and equality of the totals as classes forces "+
			"equality for each piece. Pull keeps joins, so it keeps the defect of every pair and reflects "+
			"the order. For a probe between the pulls take the transfer with the upper probe for bound: "+
			"it is the greatest probe above the floor and below the upper probe with pull below the given "+
			"one, also in the order of the limit, hence above the lower probe, and its pull is the meet "+
			"of the given probe with the pull of the upper one, which is the given probe."),
})}

var RadialProfileInverse = radialProfileInverseThm{family.Add(registry.ProofEntry{
	Name: "RadialProfileInverse",
	Key:  "prop_b2f8717cc93c7fa1",
	Reading: "Inverting a scalar pull on an interval. Let f be a radial profile at the floor " +
		"a, at most M and equal to a at the radii below 1 / L. Let k be the valuation of a " +
		"scalar, so large that f − k / r does not decrease with the radius, as some power of p " +
		"is when f is Lipschitz in 1 / r, and let b ≤ a − k·L. At the floor b take the probes of " +
		"the monotone profiles equal, at the radii from 1 / L on, to a, to M, to a − k / r, to M " +
		"− k / r and to f − k / r, and to b below. The pull by the scalar carries the first two " +
		"to the next two; exactly one class between the first two has the last for its pull; and " +
		"its join with the tap at a has, above that tap, the capacity the integral of f − a.",
	Deps: []registry.EntryLike{
		WindowPullInterval,
		MonotoneProfileProbe,
		MonotoneProfileRules,
		CapacityMeasureDensity,
		probe_lattice.ProbeContraction,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a b k L M:real. " +
			"∀f:((num → real) → real). " +
			"∀ψ:(real → real). " +
			"∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀P₀ P₁ R₀ R₁ R:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f(ξ) = ψ(&1 / ξ(1))",
			"∀x:real. &0 < x ⇒ ψ(x) ≤ M",
			"&0 < L",
			"∀x:real. L < x ⇒ ψ(x) = a",
			"window_scalar(S, c, k)",
			"∀x y:real. &0 < x ∧ x ≤ y ⇒ ψ(y) - k * y ≤ ψ(x) - k * x",
			"b ≤ a - k * L",
			"vertical_profile_probe(S, I, b, λξ:(num → real). COND(&1 ≤ L * ξ(1), a, b), P₀)",
			"vertical_profile_probe(S, I, b, λξ:(num → real). COND(&1 ≤ L * ξ(1), M, b), P₁)",
			"vertical_profile_probe(S, I, b, λξ:(num → real). COND(&1 ≤ L * ξ(1), a - k / ξ(1), b), R₀)",
			"vertical_profile_probe(S, I, b, λξ:(num → real). COND(&1 ≤ L * ξ(1), M - k / ξ(1), b), R₁)",
			"vertical_profile_probe(S, I, b, λξ:(num → real). COND(&1 ≤ L * ξ(1), f(ξ) - k / ξ(1), b), R)",
		},
		Conclusion: "window_equal(S, window_pull(S, c, depth_site(b), P₀), R₀) ∧ " +
			"window_equal(S, window_pull(S, c, depth_site(b), P₁), R₁) ∧ " +
			"(∃U:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    «inverse»(U) ∧ " +
			"    (∀U':(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"        «inverse»(U') ⇒ window_equal(S, U, U')) ∧ " +
			"    ultra_equal(S.filter, " +
			"        window_capacity(S, window_join(S, U, window_tap(S, I, depth_site(a))), depth_site(a)), " +
			"        λi:D. capacity_integral(I, λξ:(num → real). f(ξ) - a)))",
		Abbrev: Abbrev{
			{Name: "inverse", Text: "λU:(D → " +
				"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"    window_probe_on(S, I, U) ∧ " +
				"    window_below(S, P₀, U) ∧ " +
				"    window_below(S, U, P₁) ∧ " +
				"    window_equal(S, window_pull(S, c, depth_site(b), U), R)"},
		},
	},
		"The five functions are radial profiles at the floor b that do not decrease with the radius, "+
			"the lowered lines staying above b on the range because b ≤ a − k·L. By the scalar rule of "+
			"MonotoneProfileRules at the floor b the pulls of the two ends are the probes of the lowered "+
			"lines. The length increases from the lower to the upper end, on either side, by M − a times "+
			"the capacity measure of the range, which is finite, so WindowPullInterval makes the pull an "+
			"isomorphism of the intervals; the probe of the lowered profile lies between the lowered "+
			"lines and so has one inverse. Joining with the tap at a sends the ends of the interval to "+
			"that tap and to the probe at the floor a of the step of height M on the range, so the whole "+
			"increase of length survives the join. A join does not increase an increase of length "+
			"between comparable probes, so the increase from the lower end to the inverse survives too, "+
			"and it is the increase from the lower line to the lowered profile: the integral of f − a."),
})}

var ProfileStepDensity = profileStepDensityThm{family.Add(registry.ProofEntry{
	Name: "ProfileStepDensity",
	Key:  "prop_b9592e75f456a8bc",
	Reading: "Every profile on a sector is a limit in the mean, for the " +
		"capacity measure, of profiles at the same floor that are, on the pieces " +
		"of a cut of the sector, functions of the radius Lipschitz in 1 / r.",
	Deps: []registry.EntryLike{
		CapacityMeasureDensity,
	},
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀a e:real. ∀f:((num → real) → real).",
		Hypotheses: []string{
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f)",
			"&0 < e",
		},
		Conclusion: "∃n:num. ∃c:(num → real). ∃g:((num → real) → real). " +
			"    sector_cut(I, c, n) ∧ " +
			"    momentum_profile(I, a, g) ∧ " +
			"    (∀j:num. " +
			"        j < n ⇒ " +
			"        ∃ψ:(real → real). ∃κ:real. " +
			"            (∀x y:real. &0 < x ∧ &0 < y ⇒ |ψ(x) - ψ(y)| ≤ κ * |x - y|) ∧ " +
			"            (∀ξ:(num → real). " +
			"                ξ ∈ vec_plane ∧ &0 < ξ(1) ∧ c(j) * ξ(1) < ξ(0) ∧ ξ(0) < c(suc(j)) * ξ(1) ⇒ " +
			"                g(ξ) = ψ(&1 / ξ(1)))) ∧ " +
			"    capacity_integral(I, λξ:(num → real). |g(ξ) - f(ξ)|) < e",
	},
		"The excess of the profile vanishes below a positive radius, and above it the capacity "+
			"measure of the cone is finite and, by CapacityMeasureDensity, has a density against "+
			"the area. Rectangles in the slope and 1 / r generate the measurable sets of that "+
			"range, so the excess is approximated in the mean by simple functions constant on the "+
			"rectangles of a cut of the sector and a subdivision of the range. Replace each jump "+
			"in 1 / r by a short linear ramp, returning to the floor at the end of the range; the "+
			"errors are small because the measure has a density. The rays of the cut are null."),
})}

var ProfileFamilyUnique = profileFamilyUniqueThm{family.Add(registry.ProofEntry{
	Name: "ProfileFamilyUnique",
	Key:  "prop_d883931f12bd7fe4",
	Reading: "Two families of profile probes of a local limit system have the " +
		"same classes: the probes they give a profile are below each other in the " +
		"order of the limit. So the rules of the profile theorem determine the probe " +
		"of a profile as a class of probes, and not only its capacity and its defects.",
	Deps: []registry.EntryLike{
		WindowPullInterval,
		MonotoneProfileApproximation,
		ProfileStepDensity,
		tensor_window.LocalSystemPlace,
		probe_limit.ProbeLimitAngular,
		probe_limit.ProbeLimitClosed,
		probe_lattice.ProbeDefectTriangle,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀W W':(prod(real, real) → " +
			"        real → " +
			"        ((num → real) → real) → " +
			"        D → " +
			"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"profile_family(S, W)",
			"profile_family(S, W')",
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f)",
		},
		Conclusion: "window_equal(S, W(I, a, f), W'(I, a, f))",
	},
		"Both families give the queries, hence, by their rules for maxima and minima, every vertical "+
			"query expression. Their defect formula makes the probe of a profile depend on the profile "+
			"continuously in the mean, so they agree on the radial profiles that do not decrease with the "+
			"radius, which MonotoneProfileApproximation approximates by expressions. For a radial profile "+
			"Lipschitz in 1 / r take a power of p whose valuation k makes the profile less k / r "+
			"nondecreasing in the radius, a range and a floor b below as in the inversion of a pull: the two "+
			"probes at the floor b of the profile cut off below the range lie in one interval between probes "+
			"of monotone profiles and have one pull, the probe of a monotone profile, by the scalar rule. "+
			"They agree by WindowPullInterval, and the floor rule returns to the floor a. Limits in the mean "+
			"give the radial profiles; restriction to the pieces of a cut, which detect the order, gives the "+
			"profiles radial on each piece; and limits again give every profile, by ProfileStepDensity."),
})}

var ProfileTheorem = profileTheoremThm{family.Add(registry.ProofEntry{
	Name: "ProfileTheorem",
	Key:  "prop_540be6b82b43a31f",
	Reading: "The profile theorem. In a local limit system the probes of profiles are a " +
		"family of profile probes: for every sector, floor and profile the chosen probe is a " +
		"probe on the rings above the floor tap, with the integral formulas for capacity and " +
		"defect, joins and meets for maxima and minima, and the rules for a change of floor, " +
		"restriction, vertical translation, a scalar pull and the queries at every point.",
	Deps: []registry.EntryLike{
		QueryBoseLaw,
		QueryPointMonotone,
		QueryRestrictTranslate,
		VerticalExpressionCapacity,
		VerticalExpressionDefect,
		VerticalExpressionMoves,
		VerticalExpressionPullFloor,
		MonotoneProfileProbe,
		MonotoneProfileRules,
		RadialProfileInverse,
		ProfileStepDensity,
		tensor_window.LocalSystemPlace,
		probe_limit.ProbeLimitComplete,
		probe_limit.ProbeLimitClosed,
		probe_limit.ProbeLimitSplice,
		probe_limit.ProbeLimitAngular,
		probe_limit.ProbeAngularAdditivity,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). ∀p:num. ∀t:real. ∀S:window_system(D).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
		},
		Conclusion: "profile_family(S, profile_probe(S))",
	},
		"The probes of the system are a chosen family, so it is enough to build one. On the radial "+
			"profiles that do not decrease with the radius take the probes of MonotoneProfileProbe. For a "+
			"radial profile Lipschitz in 1 / r take the inverse of RadialProfileInverse, for a power of "+
			"p, joined with the tap at the floor. It does not depend on the bound, the range, the power "+
			"or the lower floor, each change being absorbed by the floor rule for monotone profiles and "+
			"the composition of pulls. With common choices the isomorphism of intervals carries maxima to "+
			"joins and gives the capacity, hence the meet by the valuation of length and the defect by "+
			"subtraction; commuting a second pull through the first gives the floor and scalar rules, and "+
			"uniqueness of the inverse the restriction and the translation. Limits in the complete "+
			"distance of probes extend the rules to the radial profiles, the operations not increasing "+
			"distances. On a cut of the sector splice the probes of radial profiles on the pieces: "+
			"refining the cut does not change the splice, and lengths and defects add over the pieces. "+
			"Limits again, by ProfileStepDensity, give every profile. A query to a general point lies, on "+
			"each piece, between the vertical queries at the least and the greatest temperature of the "+
			"point on the piece, by QueryPointMonotone; the two step profiles converge in the mean to the "+
			"profile of the query as the cut is refined, and the order is closed under limits."),
})}

var ProfileApproximation = profileApproximationThm{family.Add(registry.ProofEntry{
	Name: "ProfileApproximation",
	Key:  "prop_7a74d188b8e89ac6",
	Reading: "The probe of a profile depends on the profile as the profile does in the " +
		"mean: the distance of the probes of two profiles at one floor, the sum of the two " +
		"directed defects, is the integral of the absolute difference of the profiles " +
		"against the capacity measure. So profiles that approximate a profile in the mean " +
		"have probes that approximate its probe, with that error, and one probe is below " +
		"another exactly when the first profile exceeds the second on a null set only.",
	Deps: []registry.EntryLike{
		ProfileTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f g:((num → real) → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f)",
			"momentum_profile(I, a, g)",
		},
		Conclusion: "ultra_equal(S.filter, " +
			"    λi:D. " +
			"        window_defect(S, profile_probe(S, I, a, g), profile_probe(S, I, a, f), i) + " +
			"        window_defect(S, profile_probe(S, I, a, f), profile_probe(S, I, a, g), i), " +
			"    λi:D. capacity_integral(I, λξ:(num → real). |g(ξ) - f(ξ)|)) ∧ " +
			"(window_below(S, profile_probe(S, I, a, g), profile_probe(S, I, a, f)) ⇔ " +
			"    capacity_integral(I, λξ:(num → real). max(g(ξ) - f(ξ), &0)) = &0)",
	},
		"By ProfileTheorem the two directed defects are the integrals of the positive parts of "+
			"g − f and of f − g, which add to the integral of the absolute difference, the excesses "+
			"being integrable. A class that is a real number is zero exactly when the number is."),
})}

var ProfileReadingPull = profileReadingPullThm{family.Add(registry.ProofEntry{
	Name: "ProfileReadingPull",
	Key:  "prop_13b41e5d084c4512",
	Reading: "Reading a profile on a multiple. On a value tapped at the floor, reading " +
		"a profile f on the product of the value with a scalar of the system of valuation k " +
		"and reading the greater of the floor and f − k / r on the value itself have " +
		"increments of one class, and contexts supply one exactly when they supply the other.",
	Deps: []registry.EntryLike{
		ProfileTheorem,
		tensor_window.WindowSystemLimit,
		tensor_window.WindowResidueRing,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitOrderSupply,
		probe_lattice.ProbeReplaceBound,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a k:real. " +
			"∀f:((num → real) → real). " +
			"∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x:(D → (num → num) → num).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f)",
			"window_scalar(S, c, k)",
			"window_context(S, C)",
			"window_value(S, C, I, x)",
			"window_supplied(S, C, window_tap(S, I, depth_site(a)), x)",
		},
		Conclusion: "ultra_equal(S.filter, " +
			"    window_cost(S, C, profile_probe(S, I, a, f), «multiple»), " +
			"    window_cost(S, C, profile_probe(S, I, a, λξ:(num → real). max(a, f(ξ) - k / ξ(1))), x)) ∧ " +
			"(window_supplied(S, C, profile_probe(S, I, a, f), «multiple») ⇔ " +
			"    window_supplied(S, C, profile_probe(S, I, a, λξ:(num → real). max(a, f(ξ) - k / ξ(1))), x))",
		Abbrev: Abbrev{
			{Name: "multiple", Text: "λi:D. λy:(num → num). window_scalar_map(S, c, i, x(i, y))"},
		},
	},
		"On a value tapped at the floor the pull of a probe along multiplication by the "+
			"residue of the scalar and the probe at the product have increments of one class and "+
			"are supplied together, by ProbeLimitPullReading. By the scalar rule of ProfileTheorem "+
			"the pull of the probe of f is, as a class, the probe of the lowered profile, and two "+
			"probes of one class have increments of one class at every value, the difference of "+
			"the increments being at most the greater of the two directed defects."),
})}

var ProfileReadingFloor = profileReadingFloorThm{family.Add(registry.ProofEntry{
	Name: "ProfileReadingFloor",
	Key:  "prop_3c961fe0b48dac04",
	Reading: "Changing the floor of a reading. On a value tapped at a height h " +
		"above the floor of a profile, reading the profile at its floor and " +
		"reading, at the floor h, the greater of the profile and h have increments " +
		"of one class, and contexts supply one exactly when they supply the other.",
	Deps: []registry.EntryLike{
		ProfileTheorem,
		tensor_window.WindowSystemLimit,
		probe_limit.ProbeLimitJoinSupply,
		probe_limit.ProbeLimitSupplyExtension,
		probe_lattice.ProbeReplaceBound,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a h:real. " +
			"∀f:((num → real) → real). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x:(D → (num → num) → num).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f)",
			"a ≤ h",
			"window_context(S, C)",
			"window_value(S, C, I, x)",
			"window_supplied(S, C, window_tap(S, I, depth_site(h)), x)",
		},
		Conclusion: "ultra_equal(S.filter, " +
			"    window_cost(S, C, profile_probe(S, I, a, f), x), " +
			"    window_cost(S, C, profile_probe(S, I, h, λξ:(num → real). max(f(ξ), h)), x)) ∧ " +
			"(window_supplied(S, C, profile_probe(S, I, a, f), x) ⇔ " +
			"    window_supplied(S, C, profile_probe(S, I, h, λξ:(num → real). max(f(ξ), h)), x))",
	},
		"By the floor rule of ProfileTheorem the probe at the floor h is, as a class, "+
			"the join of the probe of f with the tap at h. The reading of a join is the "+
			"two readings attached in turn, and the tap at h is supplied on the value in "+
			"the contexts and in their extension by the first reading, so it adds nothing "+
			"as a class. Probes of one class have increments of one class at every value."),
})}

var ProfileProbeOn = profileProbeOnThm{family.Add(registry.ProofEntry{
	Name: "ProfileProbeOn",
	Key:  "prop_78aadc4b35f188a0",
	Reading: "In a local limit system the probe of a profile at the floor a on a sector " +
		"is a probe of the system on its rings with that port sector, above the tap at a.",
	Deps: []registry.EntryLike{
		ProfileTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f)",
		},
		Conclusion: "window_probe_on(S, I, profile_probe(S, I, a, f)) ∧ " +
			"window_below(S, window_tap(S, I, depth_site(a)), profile_probe(S, I, a, f))",
	},
		"These are two of the rules of a family of profile probes, and the probes of the "+
			"system are a chosen family: it is enough that a family exists. One is built from the "+
			"queries: finite joins and meets of vertical queries, whose classes depend on their "+
			"functions only, then limits in the complete distance of probes for the profiles "+
			"nonincreasing in 1 / r, the inverse of the pull by a power of p on an interval of the "+
			"lattice for the radial profiles, splices over cuts of the sector, and limits again."),
})}

var WindowProbeOn = windowProbeOnThm{family.Add(registry.ProofEntry{
	Name: "WindowProbeOn",
	Key:  "prop_641bf34282c14353",
	Reading: "In a rescaled limit system the probe of a window at the floor a on a sector " +
		"is a probe of the system on its rings with that port sector, above the tap at a.",
	Deps: []registry.EntryLike{
		ProfileProbeOn,
		tensor_window.RescaledSystemOn,
		probe_limit.UltraIterateClass,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
		},
		Conclusion: "window_probe_on(rescaled_system(V, Z), I, window_probe(Z, I, a, f)) ∧ " +
			"window_below(rescaled_system(V, Z), " +
			"    window_tap(rescaled_system(V, Z), I, depth_site(a)), " +
			"    window_probe(Z, I, a, f))",
	},
		"At a rescaling index b ≥ 1 the window read in the rescaled coordinates is a profile of "+
			"the inner system at the same floor: it is measurable and bounded, and it equals the "+
			"floor at the inner radii below l / b. So for a large set of b the probes at the pairs "+
			"(b, n) are a probe of the inner system above its tap, by ProfileProbeOn, and a statement "+
			"of the inner systems for a large set of b holds along the iterated ultrafilter."),
})}

var RescaledConstantValuation = rescaledConstantValuationThm{family.Add(registry.ProofEntry{
	Name: "RescaledConstantValuation",
	Key:  "prop_a15b298e449edcea",
	Reading: "In a rescaled limit system of scale κ, zero allowed, a nonzero algebraic number " +
		"that is integral at the places of the system and has there one valuation ν, normalized " +
		"by log p at p, is a scalar of the system of rescaled valuation κ · ν. So at a positive " +
		"scale a valuation ν lowers a window by ν / u at the relative frequency u = r / κ.",
	Deps: []registry.EntryLike{
		tensor_window.LocalSystemPlace,
		tensor_window.RescaledSystemOn,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀κ ν:real. " +
			"∀x:complex.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"rescaled_scale(V, t, κ)",
			"x ≠ &0",
			"{z:prod(num, D) | " +
				"    x ∈ window_place(p, rescaled_system(V, Z).point(z)) ∧ " +
				"    place_value(p, window_place(p, rescaled_system(V, Z).point(z)), x) = ν} ∈ " +
				"rescaled_system(V, Z).filter",
		},
		Conclusion: "rescaled_scalar(V, " +
			"    Z, " +
			"    λz:prod(num, D). window_constant(rescaled_system(V, Z), z, x), " +
			"    κ * ν)",
	},
		"For a large set of rescaling indices b the inner system is a local limit "+
			"system with the scale t(b) whose place gives x the valuation ν on a large set "+
			"of inner indices. By LocalSystemPlace the constant of x has the valuation t(b) "+
			"· ν there, as soon as the number field of the index contains x, and it is "+
			"integral, so it reduces into the ring. The products b · t(b) · ν tend to κ · ν."),
})}

var WindowIntegralDilation = windowIntegralDilationThm{family.Add(registry.ProofEntry{
	Name: "WindowIntegralDilation",
	Key:  "prop_20b4073f919ff141",
	Reading: "The measure of windows does not change under a dilation of the momentum: " +
		"the integral over the cone of a sector of a function read at c · ξ, c > 0, is the " +
		"integral of the function. So a change of the unit of frequency changes no width.",
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀c:real. ∀h:((num → real) → real).",
		Hypotheses: []string{
			"&0 < c",
		},
		Conclusion: "window_integral(I, λξ:(num → real). h(λk:num. c * ξ(k))) = window_integral(I, h)",
	},
		"The dilation by c is a homeomorphism of the plane that maps the cone of the "+
			"sector onto itself and multiplies areas by c², and the density ξ(1) / (2 ‖ξ‖³) "+
			"is homogeneous of degree −2, so the dilation preserves the measure; the simple "+
			"functions below the two integrands correspond under it, with equal integrals."),
})}

var WindowMeasureLimit = windowMeasureLimitThm{family.Add(registry.ProofEntry{
	Name: "WindowMeasureLimit",
	Key:  "prop_9d99fa7b82fae66e",
	Reading: "Momentum turned into frequency: for a bounded measurable function h of the " +
		"momentum that vanishes outside a range l ≤ r ≤ u of positive radii on the cone of a " +
		"sector, the integrals of h read at b · ξ against the capacity measure, which are its " +
		"integrals against the capacity measure of the rescaling index b in rescaled " +
		"coordinates, tend to its integral against the measure of windows as b tends to infinity.",
	Deps: []registry.EntryLike{
		WindowIntegralDilation,
		CapacityMeasureDensity,
		bose_measure.BoseMeasure,
	},
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀l u:real. ∀h:((num → real) → real).",
		Hypotheses: []string{
			"fst(I) < snd(I)",
			"&0 < l",
			"l ≤ u",
			"real_measurable(vec_plane, " +
				"    borel_sets(euclidean_topology(2)), " +
				"    λξ:(num → real). COND(ξ ∈ momentum_cone(I), h(ξ), &0))",
			"∃M:real. ∀ξ:(num → real). ξ ∈ momentum_cone(I) ⇒ |h(ξ)| ≤ M",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ (ξ(1) < l ∨ u < ξ(1)) ⇒ h(ξ) = &0",
		},
		Conclusion: "(λb:num. capacity_integral(I, λξ:(num → real). h(λk:num. &b * ξ(k)))) ⟶ " +
			"window_integral(I, h)",
	},
		"The capacity measure is φ(‖ξ‖) dω dr / r with φ positive and continuous and φ(0) = 1, the "+
			"logarithmic density at small radii. The substitution η = b · ξ, which preserves dω dr / r, "+
			"turns the integral at the index b into the integral of h(η) φ(‖η‖ / b) against the measure "+
			"of windows. On a sector the length of a momentum is at most a fixed multiple of its radius, "+
			"so on the range the factor tends to one uniformly, and the range has finite measure."),
})}

var WindowCapacityRule = windowCapacityRuleThm{family.Add(registry.ProofEntry{
	Name: "WindowCapacityRule",
	Key:  "prop_383b0398437a8a69",
	Reading: "In a rescaled limit system the capacity above the tap at the floor " +
		"of the probe of a window f is the integral of f − a against the measure of " +
		"windows over the cone of the sector, and the directed defect of the probe of " +
		"a window g given the probe of f is the integral of the positive part of g − f.",
	Deps: []registry.EntryLike{
		WindowMeasureLimit,
		ProfileTheorem,
		WindowProbeOn,
		tensor_window.RescaledSystemOn,
		probe_limit.UltraIterateClass,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f g:((num → real) → real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"momentum_window(I, a, g)",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_capacity(rescaled_system(V, Z), window_probe(Z, I, a, f), depth_site(a)), " +
			"    λz:prod(num, D). window_integral(I, λξ:(num → real). f(ξ) - a)) ∧ " +
			"ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_defect(rescaled_system(V, Z), window_probe(Z, I, a, g), window_probe(Z, I, a, f)), " +
			"    λz:prod(num, D). window_integral(I, λξ:(num → real). max(g(ξ) - f(ξ), &0)))",
	},
		"At a rescaling index b ≥ 1 the window read in the rescaled coordinates is a profile of "+
			"the inner system, whose probe has capacity and defects given by the integrals against "+
			"the capacity measure of the profile theorem; these are classes along the inner "+
			"ultrafilter that do not depend on the inner index. By WindowMeasureLimit they tend to "+
			"the integrals against the measure of windows as b grows, and an inner identity whose "+
			"error tends to zero along the outer ultrafilter holds along the iterated one."),
})}

var WindowFloorRule = windowFloorRuleThm{family.Add(registry.ProofEntry{
	Name: "WindowFloorRule",
	Key:  "prop_2014594c8b061ca2",
	Reading: "In a rescaled limit system the join of the probe of a window f at the floor " +
		"a with the tap at a height h ≥ a is the probe, at the floor h, of the greater of f " +
		"and h; and a window that is at most h everywhere has its probe below the tap at h.",
	Deps: []registry.EntryLike{
		WindowCapacityRule,
		ProfileTheorem,
		WindowProbeOn,
		tensor_window.RescaledSystemOn,
		probe_limit.UltraIterateClass,
		probe_limit.ProbeLimitMeetLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀h:real.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"a ≤ h",
		},
		Conclusion: "window_equal(rescaled_system(V, Z), " +
			"    window_join(rescaled_system(V, Z), " +
			"        window_probe(Z, I, a, f), " +
			"        window_tap(rescaled_system(V, Z), I, depth_site(h))), " +
			"    window_probe(Z, I, h, λξ:(num → real). max(f(ξ), h))) ∧ " +
			"((∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f(ξ) ≤ h) ⇒ " +
			"    window_below(rescaled_system(V, Z), " +
			"        window_probe(Z, I, a, f), " +
			"        window_tap(rescaled_system(V, Z), I, depth_site(h))))",
	},
		"The first identity is the floor rule of the profile theorem in the inner systems "+
			"of a large set of rescaling indices. If f ≤ h the greater of f and h is the "+
			"constant h, whose probe at the floor h is above the tap at h with capacity zero "+
			"and so is its class; hence the join of the probe of f with that tap is the tap."),
})}

var WindowMeasureBand = windowMeasureBandThm{family.Add(registry.ProofEntry{
	Name: "WindowMeasureBand",
	Key:  "prop_2e916c3398674bc4",
	Reading: "The measure of windows is dω · dr / r: the momenta of a sector J " +
		"with radius between l and u have measure ω(J) · log(u / l), the angular " +
		"mass of the sector times the integral of du / u over the range of radii.",
	Build: family.Card(Statement{
		Binders: "∀J:prod(real, real). ∀l u:real.",
		Hypotheses: []string{
			"fst(J) ≤ snd(J)",
			"&0 < l",
			"l ≤ u",
		},
		Conclusion: "window_measure({ξ:num → real | ξ ∈ momentum_cone(J) ∧ l ≤ ξ(1) ∧ ξ(1) ≤ u}) = " +
			"extended_of_real(sector_width(J, {depth_site(&1)}) * log(u / l))",
	},
		"The set is closed. In the coordinates ξ = r · (s, 1) of slope and radius the "+
			"area is r ds dr and the density ξ(1) / (2 ‖ξ‖³) is 1 / (2 r² (1 + s²)^(3/2)), so "+
			"the measure is the product of the integral of ds / (2 (1 + s²)^(3/2)) over the "+
			"slopes of the sector, which is its angular mass because the support function of "+
			"the unit depth is one at every slope, and of the integral of dr / r from l to u."),
})}

var WindowIntegralRadial = windowIntegralRadialThm{family.Add(registry.ProofEntry{
	Name: "WindowIntegralRadial",
	Key:  "prop_707c4ef051ae30ad",
	Reading: "The integral against the measure of windows, over the cone of a sector, of a " +
		"function of the radius alone that is continuous on a range l ≤ r ≤ u and zero outside " +
		"it is the angular mass of the sector times the integral of the function against dr / r.",
	Deps: []registry.EntryLike{
		WindowMeasureBand,
	},
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀l u:real. ∀φ:(real → real).",
		Hypotheses: []string{
			"fst(I) ≤ snd(I)",
			"&0 < l",
			"l ≤ u",
			"real_continuous_on({r:real | l ≤ r ∧ r ≤ u}, φ)",
		},
		Conclusion: "window_integral(I, λξ:(num → real). COND(l ≤ ξ(1) ∧ ξ(1) ≤ u, φ(ξ(1)), &0)) = " +
			"sector_width(I, {depth_site(&1)}) * real_integral(λr:real. φ(r) / r, l, u)",
	},
		"By WindowMeasureBand the identity holds for the indicator of a range of radii, hence for step "+
			"functions of the radius. A continuous function on the range is a uniform limit of step "+
			"functions, the range has finite measure, and both sides are continuous for uniform convergence."),
})}

var WindowFrequencyMasses = windowFrequencyMassesThm{family.Add(registry.ProofEntry{
	Name: "WindowFrequencyMasses",
	Key:  "prop_a9f0b0899b91b053",
	Reading: "The two masses of a range l ≤ r ≤ u of radii on a sector under the measure of " +
		"windows: its width, the integral of du / u, is ω · log(u / l), and its mass of reciprocal " +
		"radius, the integral of du / u², is ω · (1 / l − 1 / u). A height is integrated against " +
		"the first and a valuation, which lowers a profile by k / r, against the second.",
	Deps: []registry.EntryLike{
		WindowIntegralRadial,
	},
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀l u:real.",
		Hypotheses: []string{
			"fst(I) ≤ snd(I)",
			"&0 < l",
			"l ≤ u",
		},
		Conclusion: "window_integral(I, λξ:(num → real). COND(l ≤ ξ(1) ∧ ξ(1) ≤ u, &1, &0)) = " +
			"sector_width(I, {depth_site(&1)}) * log(u / l) ∧ " +
			"window_integral(I, λξ:(num → real). COND(l ≤ ξ(1) ∧ ξ(1) ≤ u, &1 / ξ(1), &0)) = " +
			"sector_width(I, {depth_site(&1)}) * (&1 / l - &1 / u)",
	},
		"Apply WindowIntegralRadial to the constant one and to 1 / r: the integrals "+
			"of 1 / r and of 1 / r² from l to u are log(u / l) and 1 / l − 1 / u."),
})}

var WindowLatticeRule = windowLatticeRuleThm{family.Add(registry.ProofEntry{
	Name: "WindowLatticeRule",
	Key:  "prop_e290aaa3f4121fde",
	Reading: "In a rescaled limit system joins and meets of the probes of two windows " +
		"at one floor on one sector are the probes of their pointwise maximum and minimum.",
	Deps: []registry.EntryLike{
		ProfileTheorem,
		WindowProbeOn,
		tensor_window.RescaledSystemOn,
		probe_limit.UltraIterateClass,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f g:((num → real) → real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"momentum_window(I, a, g)",
		},
		Conclusion: "window_equal(rescaled_system(V, Z), " +
			"    window_probe(Z, I, a, λξ:(num → real). max(f(ξ), g(ξ))), " +
			"    window_join(rescaled_system(V, Z), window_probe(Z, I, a, f), window_probe(Z, I, a, g))) ∧ " +
			"window_equal(rescaled_system(V, Z), " +
			"    window_probe(Z, I, a, λξ:(num → real). min(f(ξ), g(ξ))), " +
			"    window_meet(rescaled_system(V, Z), window_probe(Z, I, a, f), window_probe(Z, I, a, g)))",
	},
		"Maxima and minima of the windows read in the rescaled coordinates are the same operations "+
			"on the inner profiles, where the profile theorem gives the two identities of classes "+
			"along the inner ultrafilter for a large set of rescaling indices; a comparison of probes "+
			"that holds in the inner systems of a large set holds along the iterated ultrafilter."),
})}

var WindowRectangleCapacity = windowRectangleCapacityThm{family.Add(registry.ProofEntry{
	Name: "WindowRectangleCapacity",
	Key:  "prop_349c3123df7024ab",
	Reading: "In a rescaled limit system the rectangle of height h on the radii from " +
		"l to u, at the floor a, has capacity (h − a) · ω · log(u / l): the height times " +
		"the angular mass of the sector times the integral of du / u over the range.",
	Deps: []registry.EntryLike{
		WindowCapacityRule,
		WindowFrequencyMasses,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀a h l u:real.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"a ≤ h",
			"&0 < l",
			"l < u",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_capacity(rescaled_system(V, Z), " +
			"        window_probe(Z, I, a, window_rectangle(a, h, {ξ:num → real | l ≤ ξ(1) ∧ ξ(1) ≤ u})), " +
			"        depth_site(a)), " +
			"    λz:prod(num, D). (h - a) * sector_width(I, {depth_site(&1)}) * log(u / l))",
	},
		"The rectangle is a window, and by WindowCapacityRule its capacity is the integral of h − a "+
			"on the range of radii, which is h − a times the width of the range by WindowFrequencyMasses."),
})}

var WindowRectangleMeet = windowRectangleMeetThm{family.Add(registry.ProofEntry{
	Name: "WindowRectangleMeet",
	Key:  "prop_8927c24086056776",
	Reading: "In a rescaled limit system the meet of the probe of a window f with the rectangle " +
		"of a height h ≥ f on a set E is the probe of f kept on E and put to the floor elsewhere, and " +
		"the directed defect of the probe of f given that restriction is the integral of f − a off E.",
	Deps: []registry.EntryLike{
		WindowLatticeRule,
		WindowCapacityRule,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀h:real. " +
			"∀E:set(num → real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"momentum_window(I, a, window_rectangle(a, h, E))",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f(ξ) ≤ h",
		},
		Conclusion: "window_equal(rescaled_system(V, Z), " +
			"    window_meet(rescaled_system(V, Z), " +
			"        window_probe(Z, I, a, f), " +
			"        window_probe(Z, I, a, window_rectangle(a, h, E))), " +
			"    window_probe(Z, I, a, λξ:(num → real). COND(ξ ∈ E, f(ξ), a))) ∧ " +
			"ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_defect(rescaled_system(V, Z), " +
			"        window_probe(Z, I, a, f), " +
			"        window_probe(Z, I, a, λξ:(num → real). COND(ξ ∈ E, f(ξ), a))), " +
			"    λz:prod(num, D). window_integral(I, λξ:(num → real). COND(ξ ∈ E, &0, f(ξ) - a)))",
	},
		"On the momenta of positive radius of the cone the lesser of f and the "+
			"rectangle is f on E, where f ≤ h, and the floor elsewhere, where f ≥ a; it is "+
			"a window, and windows that agree there have one probe class by the defect "+
			"formula. The meet is then WindowLatticeRule and the defect WindowCapacityRule."),
})}

var WindowScalarPull = windowScalarPullThm{family.Add(registry.ProofEntry{
	Name: "WindowScalarPull",
	Key:  "prop_b4ada0eada14f3aa",
	Reading: "In a rescaled limit system the pull of the probe of a window f at the floor a by " +
		"a scalar of the finite rescaled valuation k is the probe of the greater of a and f − k / " +
		"r, and the pull by a scalar of infinite rescaled valuation, zero included, is the floor tap.",
	Deps: []registry.EntryLike{
		WindowCapacityRule,
		ProfileTheorem,
		WindowProbeOn,
		tensor_window.WindowResidueRing,
		probe_lattice.ProbePullOn,
		probe_lattice.ProbeConstantSupplied,
		probe_limit.UltraIterateClass,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀c:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀k:real.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
		},
		Conclusion: "(rescaled_scalar(V, Z, c, k) ⇒ " +
			"    window_equal(rescaled_system(V, Z), " +
			"        window_pull(rescaled_system(V, Z), c, depth_site(a), window_probe(Z, I, a, f)), " +
			"        window_probe(Z, I, a, λξ:(num → real). max(a, f(ξ) - k / ξ(1))))) ∧ " +
			"(rescaled_scalar_infinite(V, Z, c) ⇒ " +
			"    window_equal(rescaled_system(V, Z), " +
			"        window_pull(rescaled_system(V, Z), c, depth_site(a), window_probe(Z, I, a, f)), " +
			"        window_tap(rescaled_system(V, Z), I, depth_site(a))))",
	},
		"At the rescaling index b the inner pull is the probe of the greater of a and the inner "+
			"profile less the inner valuation over the inner radius, which in rescaled coordinates is "+
			"f − k_b / r with k_b the index times the inner valuation. For a finite limit k of the k_b "+
			"the two clipped windows differ by at most |k_b − k| / l on the range of the window and "+
			"agree off it, so by WindowCapacityRule their distance tends to zero. For an infinite "+
			"limit the inner pull is the floor on a large set of indices, because u times the supremum "+
			"of f − a is finite; and the pull by zero is the floor tap with the probe at a constant."),
})}

var WindowRectanglePull = windowRectanglePullThm{family.Add(registry.ProofEntry{
	Name: "WindowRectanglePull",
	Key:  "prop_e319af0341178998",
	Reading: "In a rescaled limit system pull the rectangle of height h on the radii from " +
		"l to u, at the floor a, by a scalar of rescaled valuation k. The capacity of the " +
		"pull is ω times the integral of the positive part of h − a − k / r against dr / r; " +
		"where the valuation does not exhaust the height on the range, k ≤ (h − a) · l, it is " +
		"the capacity of the rectangle less k times the mass of reciprocal radius ω · (1 / l " +
		"− 1 / u). The height is integrated against du / u and the valuation against du / u².",
	Deps: []registry.EntryLike{
		WindowScalarPull,
		WindowCapacityRule,
		WindowIntegralRadial,
		WindowFrequencyMasses,
		probe_limit.ProbeLimitMeetLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀a h l u:real. " +
			"∀c:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀k:real.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"a ≤ h",
			"&0 < l",
			"l < u",
			"rescaled_scalar(V, Z, c, k)",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_capacity(rescaled_system(V, Z), " +
			"        window_pull(rescaled_system(V, Z), " +
			"            c, " +
			"            depth_site(a), " +
			"            window_probe(Z, " +
			"                I, " +
			"                a, " +
			"                window_rectangle(a, h, {ξ:num → real | l ≤ ξ(1) ∧ ξ(1) ≤ u}))), " +
			"        depth_site(a)), " +
			"    λz:prod(num, D). " +
			"        sector_width(I, {depth_site(&1)}) * " +
			"        real_integral(λr:real. max(h - a - k / r, &0) / r, l, u)) ∧ " +
			"(k ≤ (h - a) * l ⇒ " +
			"    ultra_equal(rescaled_system(V, Z).filter, " +
			"        window_capacity(rescaled_system(V, Z), " +
			"            window_pull(rescaled_system(V, Z), " +
			"                c, " +
			"                depth_site(a), " +
			"                window_probe(Z, " +
			"                    I, " +
			"                    a, " +
			"                    window_rectangle(a, h, {ξ:num → real | l ≤ ξ(1) ∧ ξ(1) ≤ u}))), " +
			"            depth_site(a)), " +
			"        λz:prod(num, D). " +
			"            sector_width(I, {depth_site(&1)}) * ((h - a) * log(u / l) - k * (&1 / l - &1 / u))))",
	},
		"By WindowScalarPull the pull is the probe of the greater of a and the rectangle less k / "+
			"r, of the same length as the pull, and by WindowCapacityRule its capacity is the integral "+
			"of the positive part of h − a − k / r on the range, a continuous function of the radius, "+
			"which WindowIntegralRadial computes. Where k ≤ (h − a) · l the positive part is h − a − k "+
			"/ r on the whole range, and the two terms are the masses of WindowFrequencyMasses."),
})}

var WindowSectorRestriction = windowSectorRestrictionThm{family.Add(registry.ProofEntry{
	Name: "WindowSectorRestriction",
	Key:  "prop_fe06e94a8984afd5",
	Reading: "In a rescaled limit system the restriction of the probe of a " +
		"window on a sector I to a subsector J is the probe of the same window on J.",
	Deps: []registry.EntryLike{
		ProfileTheorem,
		WindowProbeOn,
		tensor_window.RescaledSystemOn,
		probe_limit.ProbeRestrictOn,
		probe_limit.UltraIterateClass,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀J:prod(real, real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"fst(J) < snd(J)",
			"sector_within(J, I)",
		},
		Conclusion: "window_equal(rescaled_system(V, Z), " +
			"    λz:prod(num, D). probe_restrict(window_probe(Z, I, a, f, z), J), " +
			"    window_probe(Z, J, a, f))",
	},
		"A window on a sector is a window on each subsector, and the restriction rule of "+
			"the profile theorem holds in the inner systems of a large set of rescaling indices."),
})}

var WindowVerticalTranslation = windowVerticalTranslationThm{family.Add(registry.ProofEntry{
	Name: "WindowVerticalTranslation",
	Key:  "prop_d605aa7dda13a91",
	Reading: "In a rescaled limit system the vertical translate by s of the probe " +
		"of a window is the probe of the window raised by s at the floor raised by s.",
	Deps: []registry.EntryLike{
		ProfileTheorem,
		WindowProbeOn,
		tensor_window.RescaledSystemOn,
		cone_probe.ProbeTranslateOn,
		probe_limit.UltraIterateClass,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀s:real.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
		},
		Conclusion: "window_equal(rescaled_system(V, Z), " +
			"    λz:prod(num, D). probe_translate(window_probe(Z, I, a, f, z), depth_site(s)), " +
			"    window_probe(Z, I, a + s, λξ:(num → real). f(ξ) + s))",
	},
		"The vertical does not depend on the rescaling index and a window raised by a "+
			"constant is a window at the raised floor, so this is the translation rule of "+
			"the profile theorem in the inner systems of a large set of rescaling indices."),
})}
