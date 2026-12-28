package tensor_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/gauss_extension"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

var WindowSystemLimit = windowSystemLimitThm{family.Add(registry.ProofEntry{
	Name: "WindowSystemLimit",
	Key:  "prop_60e30bf075c360de",
	Reading: "A window system is a limit system for the calculus of probes: along its ultrafilter " +
		"some sequence of natural numbers tends to infinity, and on a large set of indices the Gauss " +
		"extension is a tensor functional of the field of scalars for its valuation. On a large set " +
		"of indices the group of the probes is a finite abelian group and the lifts of the ring are " +
		"lifts for the corrected power query, with the modulus for precision.",
	Deps: []registry.EntryLike{
		gauss_extension.GaussValuationFraction,
		gauss_extension.GaussExtensionBound,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). ∀p:num. ∀S:window_system(D).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
		},
		Conclusion: "probe_limit_system(S.filter, " +
			"    window_field(S), " +
			"    window_valuation(S), " +
			"    window_price(S)) ∧ " +
			"{i:D | " +
			"    abelian_group_on(window_group(S, i)) ∧ " +
			"    finite(window_group(S, i).carrier) ∧ " +
			"    power_lift_on(window_field(S, i), " +
			"        window_valuation(S, i), " +
			"        window_group(S, i), " +
			"        S.modulus(i), " +
			"        S.lift(i))} ∈ " +
			"S.filter",
	},
		"The functional of a point of a price system at a positive slope is a functional of the "+
			"comparison, so by GaussExtensionBound its Gauss extension over the number field of the index, "+
			"with the weights of the index, is a tensor functional for the Gauss valuation. The precision "+
			"tends to infinity along the ultrafilter, so its integer parts are a sequence tending to "+
			"infinity. The additive group of a finite commutative ring is a finite abelian group, and "+
			"congruence of the lift of a sum with the sum of the lifts is the additivity the query asks."),
})}

var WindowResidueRing = windowResidueRingThm{family.Add(registry.ProofEntry{
	Name: "WindowResidueRing",
	Key:  "prop_3f281295eb8a3f2a",
	Reading: "On a large set of indices of a window system the residue is a homomorphism " +
		"of rings from the scalars that reduce into the ring of the index onto that ring: " +
		"the residue of the lift of a letter is the letter, a scalar congruent to the lift " +
		"of a letter has that letter for residue, and sums, products, zero and one of such " +
		"scalars have the sums, products, zero and one of the residues for residue.",
	Deps: []registry.EntryLike{
		WindowSystemLimit,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). ∀p:num. ∀S:window_system(D).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
		},
		Conclusion: "{i:D | " +
			"    (∀c d:set(prod((num → num) → complex, (num → num) → complex)). ∀y z:num. " +
			"        c ∈ window_field(S)(i).carrier ∧ " +
			"        d ∈ window_field(S)(i).carrier ∧ " +
			"        y ∈ S.ring(i).carrier ∧ " +
			"        z ∈ S.ring(i).carrier ∧ " +
			"        window_congruent(S, i, c, S.lift(i, y)) ∧ " +
			"        window_congruent(S, i, d, S.lift(i, z)) ⇒ " +
			"        window_residue(S, i, c) = y ∧ " +
			"        window_residue(S, i, window_field(S)(i).add(c, d)) = S.ring(i).add(y, z) ∧ " +
			"        window_residue(S, i, window_field(S)(i).mul(c, d)) = S.ring(i).mul(y, z)) ∧ " +
			"    (∀y:num. y ∈ S.ring(i).carrier ⇒ window_residue(S, i, S.lift(i, y)) = y) ∧ " +
			"    window_residue(S, i, window_field(S)(i).zero) = S.ring(i).zero ∧ " +
			"    window_residue(S, i, window_field(S)(i).one) = S.ring(i).one} ∈ " +
			"S.filter",
	},
		"At an index where the Gauss extension is a tensor functional the valuation is ultrametric and "+
			"adds on products, so the scalars of valuation at least the precision are an ideal of the "+
			"valuation ring and congruence is an equivalence compatible with sums and with products of "+
			"integral scalars. A scalar congruent to a lift is integral. Distinct letters have incongruent "+
			"lifts, so the letter is unique, and the lifts add and multiply as the letters up to congruence."),
})}

var WindowQueryProbe = windowQueryProbeThm{family.Add(registry.ProofEntry{
	Name: "WindowQueryProbe",
	Key:  "prop_5910988bcf458046",
	Reading: "In a window system the query from a floor to a point with a multiplier of " +
		"positive valuation at a large set of indices is a probe of the system on its rings, " +
		"for every port sector, and its seed value tends to zero along the ultrafilter.",
	Deps: []registry.EntryLike{
		WindowSystemLimit,
		power_query.PowerQueryProbe,
		power_query.PowerQuerySeedValue,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀A B:(num → real).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"A ∈ vec_plane",
			"B ∈ vec_plane",
			"{i:D | " +
				"    u(i) ∈ window_field(S, i).carrier ∧ " +
				"    u(i) ≠ window_field(S, i).zero ∧ " +
				"    window_valuation(S, i, u(i)) < &0} ∈ " +
				"S.filter",
		},
		Conclusion: "window_probe_on(S, I, window_query(S, I, u, A, B)) ∧ " +
			"ultra_equal(S.filter, " +
			"    λi:D. " +
			"        probe_seed_value(window_field(S, i), " +
			"            window_price(S, i), " +
			"            window_query(S, I, u, A, B, i)), " +
			"    λi:D. &0)",
	},
		"At each index of a large set the hypotheses of PowerQueryProbe hold by "+
			"WindowSystemLimit. The seed value is the bound for sending powers over the distance "+
			"of the two sites at the sum of the score and the precision; the score is positive and "+
			"the precision tends to infinity, and the bound decreases to zero as its score grows."),
})}

var RescaledSystemOn = rescaledSystemOnThm{family.Add(registry.ProofEntry{
	Name: "RescaledSystemOn",
	Key:  "prop_def94ec71cf968d1",
	Reading: "The system of a rescaled limit system, on the pairs of a rescaling " +
		"index and an inner index along the iterated ultrafilter, is a window system.",
	Deps: []registry.EntryLike{
		probe_limit.UltraIterateOn,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
		},
		Conclusion: "window_system_on(H, p, rescaled_system(V, Z))",
	},
		"The data of the system at a pair are those of the inner system at its inner index, "+
			"so a condition holds on a large set of pairs when, for a large set of rescaling "+
			"indices, it holds on a large set of the inner system. Each inner system of a large "+
			"set is a window system: its ultrafilter makes the iterated one an ultrafilter, and "+
			"its large sets of good indices and of high precision give those of the pairs."),
})}

var LocalSystemPlace = localSystemPlaceThm{family.Add(registry.ProofEntry{
	Name: "LocalSystemPlace",
	Key:  "prop_70c5fc3d9b76f655",
	Reading: "In a local limit system the place is one valuation ring of the algebraic " +
		"numbers. On a large set of indices the valuation of a nonzero element of the " +
		"number field, read as a constant, is the scale times its valuation at the place " +
		"normalized by log p at p; and where the precision is L times the valuation of p, " +
		"two elements of the number field integral at the place have one residue in the " +
		"ring of the index exactly when they are congruent modulo p^L in the valuation ring.",
	Deps: []registry.EntryLike{
		WindowSystemLimit,
		WindowResidueRing,
		gauss_extension.GaussValuationFraction,
		tensor_functional.LocalPriceFunctional,
		valuation_tilt.AlgebraicValuationFromPrimes,
		valuation_tilt.AlgebraicValuationRestriction,
		valuation_tilt.AlgebraicValuationLaws,
		valuation_tilt.AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). ∀p:num. ∀t:real. ∀S:window_system(D).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
		},
		Conclusion: "∃z:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"    z ∈ price_system(H, t, p) ∧ " +
			"    algebraic_valuation_ring(p, window_place(p, z)) ∧ " +
			"    (∀K:field_ops(complex). " +
			"        nf_host(K) ⇒ " +
			"        place_ideal(window_place(p, z)) ∩ nf_integers(K).carrier = fst(z) ∩ K.carrier) ∧ " +
			"    {i:D | " +
			"        S.point(i) = z ∧ " +
			"        (∀x:complex. " +
			"            x ∈ S.base(i).carrier ∧ x ≠ &0 ⇒ " +
			"            window_valuation(S, i, window_constant(S, i, x)) = " +
			"            -(t * place_value(p, window_place(p, z), x))) ∧ " +
			"        (∀L:num. ∀x y:complex. " +
			"            window_valuation(S, i, S.modulus(i)) = -(&L * (t * log(&p))) ∧ " +
			"            x ∈ S.base(i).carrier ∧ " +
			"            y ∈ S.base(i).carrier ∧ " +
			"            x ∈ window_place(p, z) ∧ " +
			"            y ∈ window_place(p, z) ⇒ " +
			"            (window_residue(S, i, window_constant(S, i, x)) = " +
			"                window_residue(S, i, window_constant(S, i, y)) ⇔ " +
			"                place_residue(p, window_place(p, z), L, x) = " +
			"                place_residue(p, window_place(p, z), L, y)))} ∈ " +
			"    S.filter",
	},
		"The primes of the point in the number fields are compatible, so by AlgebraicValuationFromPrimes "+
			"they come from exactly one valuation ring, which the choice names. The local functional of the "+
			"point is a tensor functional of each number field for the slope times the logarithm of the "+
			"absolute value at its prime, the Gauss valuation of a constant is that value, and the valuation "+
			"at the place restricts to the number field as the negative of that logarithm. Two integral "+
			"elements have one residue exactly when their constants are congruent at the precision, the "+
			"lifts of distinct letters being incongruent, which says that their difference is zero or has "+
			"valuation at least L · log p at the place: that it lies in p^L times the valuation ring."),
})}

var TeichmullerResidueLabels = teichmullerResidueLabelsThm{family.Add(registry.ProofEntry{
	Name: "TeichmullerResidueLabels",
	Key:  "prop_25e2ceae9f064cf7",
	Reading: "At every place above p the roots of X^m − X, for m a positive power of " +
		"p, are a set of residue labels for the field of m elements: the Teichmüller lifts.",
	Deps: []registry.EntryLike{
		valuation_tilt.AlgebraicValuationLaws,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀v:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < v",
		},
		Conclusion: "residue_labels(p, O, p ^ v, teichmuller_labels(p ^ v))",
	},
		"The roots are zero and the roots of unity of order dividing m − 1: m distinct algebraic "+
			"integers, which lie in every valuation ring of the algebraic numbers. Each is fixed by "+
			"the m-th power. For a root x the product of its differences with the other roots is the "+
			"derivative m · x^(m − 1) − 1 of the polynomial at x, which is −1 or m − 1, a unit of "+
			"the valuation ring because m lies in its maximal ideal; so each difference is a unit."),
})}

var WindowQuotientGroup = windowQuotientGroupThm{family.Add(registry.ProofEntry{
	Name: "WindowQuotientGroup",
	Key:  "prop_12340abfda11c460",
	Reading: "On a large set of indices of a window system the quotient of the ring " +
		"by the multiples of p^L is a finite abelian group on letters, the projection " +
		"is a homomorphism of the additive group of the ring onto it, and two residues " +
		"have one image exactly when their difference is p^L times a residue.",
	Deps: []registry.EntryLike{
		WindowSystemLimit,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). ∀p:num. ∀S:window_system(D). ∀q L:num.",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
		},
		Conclusion: "{i:D | " +
			"    group_homomorphism(window_group(S, i), " +
			"        window_quotient(S, q, L, i), " +
			"        window_quotient_map(S, q, L, i)) ∧ " +
			"    abelian_group_on(window_quotient(S, q, L, i)) ∧ " +
			"    finite(window_quotient(S, q, L, i).carrier) ∧ " +
			"    image(window_quotient_map(S, q, L, i), window_group(S, i).carrier) = " +
			"    window_quotient(S, q, L, i).carrier ∧ " +
			"    (∀x y:num. " +
			"        x ∈ S.ring(i).carrier ∧ y ∈ S.ring(i).carrier ⇒ " +
			"        (window_quotient_map(S, q, L, i, x) = window_quotient_map(S, q, L, i, y) ⇔ " +
			"            (∃w:num. " +
			"                w ∈ S.ring(i).carrier ∧ " +
			"                S.ring(i).sub(y, x) = " +
			"                S.ring(i).mul(integer_map(S.ring(i), int_of_num(q ^ L)), w))))} ∈ " +
			"S.filter",
	},
		"At an index whose ring is a commutative ring the multiples of p^L are an ideal. "+
			"The class of a residue is not empty, and two residues of one class have the "+
			"same class as a set, so the choice returns one element of the class for both; "+
			"residues of different classes have different images, each image lying in its "+
			"class. Adding representatives and projecting is the addition of the quotient."),
})}

var WindowResidueField = windowResidueFieldThm{family.Add(registry.ProofEntry{
	Name: "WindowResidueField",
	Key:  "prop_479d185d5f5cf04a",
	Reading: "In a local limit system, for m a positive power of p, on a large set of indices the " +
		"classes modulo p of the Teichmüller lifts are a subgroup of order m of the quotient of the " +
		"ring by the multiples of p, and each of its elements is the class of its Teichmüller lift.",
	Deps: []registry.EntryLike{
		LocalSystemPlace,
		TeichmullerResidueLabels,
		WindowResidueRing,
		WindowQuotientGroup,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀v:num.",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"0 < v",
		},
		Conclusion: "{i:D | " +
			"    abelian_group_on(«field»(i)) ∧ " +
			"    «field»(i).carrier ⊆ window_quotient(S, p, 1, i).carrier ∧ " +
			"    card(«field»(i).carrier) = p ^ v ∧ " +
			"    (∀y:num. " +
			"        y ∈ «field»(i).carrier ⇒ " +
			"        teichmuller_lift(S, p, p ^ v, i, y) ∈ teichmuller_labels(p ^ v) ∧ " +
			"        window_quotient_map(S, " +
			"            p, " +
			"            1, " +
			"            i, " +
			"            window_residue(S, i, window_constant(S, i, teichmuller_lift(S, p, p ^ v, i, y)))) = " +
			"        y)} ∈ " +
			"S.filter",
		Abbrev: Abbrev{
			{Name: "field", Text: "window_residue_field(S, p, p ^ v)"},
		},
	},
		"The lifts are finitely many algebraic integers, so on a large set of indices they "+
			"and the quotients by p of the defects of their sums lie in the number field of "+
			"the index. For two lifts the sum less the lift of the sum of the residues is "+
			"fixed modulo p by the m-th power and has positive valuation, so it is p times an "+
			"integral number: the classes modulo p are closed under addition and negatives. "+
			"Two distinct lifts differ by a unit, which is not in the ideal generated by p and "+
			"the scalars of valuation at least the precision, so the m classes are distinct."),
})}

var WindowReadingBound = windowReadingBoundThm{family.Add(registry.ProofEntry{
	Name: "WindowReadingBound",
	Key:  "prop_91a09d1bac8e3af3",
	Reading: "In a window system let a probe on the rings lie above the tap at the depth a. Contexts " +
		"that supply its reading on a value supply the tap of the value at a; and on a value tapped at a " +
		"the increment of its reading lies, as a class, between zero and its capacity above the tap.",
	Deps: []registry.EntryLike{
		WindowSystemLimit,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitDefectBound,
		probe_lattice.ProbeCostNonneg,
		cone_probe.ProbeTapOn,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x:(D → (num → num) → num).",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"fst(I) < snd(I)",
			"window_context(S, C)",
			"window_value(S, C, I, x)",
			"window_probe_on(S, I, F)",
			"window_below(S, window_tap(S, I, depth_site(a)), F)",
		},
		Conclusion: "(window_supplied(S, C, F, x) ⇒ " +
			"    window_supplied(S, C, window_tap(S, I, depth_site(a)), x)) ∧ " +
			"(window_supplied(S, C, window_tap(S, I, depth_site(a)), x) ⇒ " +
			"    ultra_below(S.filter, λi:D. &0, window_cost(S, C, F, x)) ∧ " +
			"    ultra_below(S.filter, window_cost(S, C, F, x), window_capacity(S, F, depth_site(a))))",
	},
		"The system is a limit system by WindowSystemLimit and the tap is a probe on the group "+
			"of each index. A probe below a supplied one is supplied, by ProbeLimitOrderSupply. "+
			"Costs are nonnegative at each index. With the tap supplied, ProbeLimitDefectBound "+
			"bounds the cost of the reading by the directed defect of the probe given the tap, which "+
			"is the length of their join less the length of the tap; the tap is below the probe, so "+
			"the join has the length of the probe in the limit and the defect is the capacity."),
})}
