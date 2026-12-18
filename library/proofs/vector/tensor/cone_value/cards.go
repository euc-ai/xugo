package cone_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

var LocalPriceFunctional = localPriceFunctionalThm{family.Add(registry.ProofEntry{
	Name: "LocalPriceFunctional",
	Key:  "prop_6e69aefc3b92d4a3",
	Reading: "A local price at a finite place of a number field, at a " +
		"positive scale t, is a tensor functional of the field: the negative of " +
		"its valuation is t times the logarithm of the absolute value at the place.",
	Deps: []registry.EntryLike{
		number_field_places.HostOperations,
		number_field_places.OrderProduct,
		number_field_places.OrderSumLowerBound,
		tensor_local_price.IntegralRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀p:(site_tensor(complex, num → real) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"local_price(K, P, t, p)",
		},
		Conclusion: "tensor_functional(K, λz:complex. t * nf_log_abs(K, P, z), p)",
	},
		"The field's operations are those of the complex numbers, so the product and the "+
			"direct sum are the ones the local price is stated for, and the scalar c is the unit "+
			"tensor scaled by c. The order at the place is additive and ultrametric. An element "+
			"is zero or of order at least zero exactly when it lies in the localization of the "+
			"integers at the prime, so the two notions of integral restriction agree step by step."),
})}

var GeomPriceFunctional = geomPriceFunctionalThm{family.Add(registry.ProofEntry{
	Name: "GeomPriceFunctional",
	Key:  "prop_894550c31dad4ca2",
	Reading: "A geometric price over a field is a tensor " +
		"functional of the field with the trivial valuation.",
	Deps: []registry.EntryLike{
		tensor_mean_width.PlaneWidth,
		tensor_mean_width.PriceFromSpectralOrder,
		site_tensor.RestrictionByLabelMap,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). ∀H:(site_tensor(A, num → real) → real).",
		Hypotheses: []string{
			"field_on(K)",
			"geom_price(field_ring(K), H)",
		},
		Conclusion: "tensor_functional(K, λz:A. &0, H)",
	},
		"On a finite set S of at least two sites the price is the width of S times the "+
			"logarithm of a spectral point, whose monotonicity, multiplicativity and additivity "+
			"are the three laws; a set of one site is enlarged by a second site for the first two. "+
			"A nonzero tensor at one site and a nonzero scalar are restrictions of the unit and "+
			"restrict to it, so their price is zero, which is the direct sum law at width zero."),
})}

var TensorFunctionalMotion = tensorFunctionalMotionThm{family.Add(registry.ProofEntry{
	Name: "TensorFunctionalMotion",
	Key:  "prop_ecf69f619c836763",
	Reading: "The value of a tensor functional at a fixed nonzero tensor is jointly convex " +
		"in the sites of its legs, and does not change when all legs are translated by one vector.",
	Deps: []registry.EntryLike{
		index_placement.NetworkRestriction,
		placed_networks.ExteriorTermTwoWires,
		placed_networks.ExteriorLevelWires,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x y:(num → num → real). " +
			"∀v:(num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), J, T)",
			"site_nonzero(field_ring(K), T)",
			"∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane ∧ y(i) ∈ vec_plane",
			"v ∈ vec_plane",
			"&0 ≤ a",
			"a ≤ &1",
		},
		Conclusion: "p(site_group(field_ring(K), T, λi:num. λk:num. (&1 - a) * x(i, k) + a * y(i, k))) ≤ " +
			"(&1 - a) * p(site_group(field_ring(K), T, x)) + a * p(site_group(field_ring(K), T, y)) ∧ " +
			"p(site_group(field_ring(K), T, λi:num. λk:num. x(i, k) + v(k))) = " +
			"p(site_group(field_ring(K), T, x))",
	},
		"Prove the midpoint inequality by induction on the number of moving legs: attach a wire "+
			"to a tensor power, split it by exterior degrees on either side of a chosen level, and "+
			"halve the weight of the two mixed configurations at each step; the maps used are "+
			"integral for every valuation. Continuity in the sites comes from the wire bound. The "+
			"value under a common translation is convex and bounded on the plane, hence constant."),
})}

var SiteTruncateJuxtapose = siteTruncateJuxtaposeThm{family.Add(registry.ProofEntry{
	Name: "SiteTruncateJuxtapose",
	Key:  "prop_6d9dd157319b2bdd",
	Reading: "From the level one on, truncation commutes with setting two tensors " +
		"side by side, for tensors on numbered legs whose coefficients lie in the field.",
	Deps: []registry.EntryLike{
		site_tensor.SiteTensorData.Ext,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). ∀m n:num. ∀T U:site_tensor(A, num).",
		Hypotheses: []string{
			"field_on(K)",
			"0 < n",
			"∀y:(num → num → num). T.coeff(y) ∈ K.carrier ∧ U.coeff(y) ∈ K.carrier",
		},
		Conclusion: "site_truncate(field_ring(K), n, site_juxtapose(field_ring(K), m, T, U)) = " +
			"site_juxtapose(field_ring(K), " +
			"    m, " +
			"    site_truncate(field_ring(K), n, T), " +
			"    site_truncate(field_ring(K), n, U))",
	},
		"The labels agree leg by leg. A choice of labels is kept by the truncation of the pair exactly "+
			"when its two parts are kept by the truncations of the two tensors: a leg of the first tensor "+
			"from m on is read at the label of the number zero, which lies below every level but zero. Where "+
			"a part is not kept its coefficient is zero, and zero times an element of the field is zero."),
})}

var ConeTruncationLevels = coneTruncationLevelsThm{family.Add(registry.ProofEntry{
	Name: "ConeTruncationLevels",
	Key:  "prop_b7db1685b88267d6",
	Reading: "From some level on the truncations of a context are contexts, and " +
		"at each radius their values do not decrease as the level grows and converge " +
		"to the value of the context at that radius, which is at least each of them.",
	Deps: []registry.EntryLike{
		index_placement.GroupRestriction,
		real_sequences.MonotoneBoundedConvergent,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "∃N:num. " +
			"    (∀n:num. N ≤ n ⇒ cone_context_on(K, ν, cone_truncate(K, n, C))) ∧ " +
			"    (∀n m:num. ∀r:real. " +
			"        N ≤ n ∧ n ≤ m ∧ &0 < r ⇒ " +
			"        cone_backed_value(K, p, cone_truncate(K, n, C), r) ≤ " +
			"        cone_backed_value(K, p, cone_truncate(K, m, C), r)) ∧ " +
			"    (∀n:num. ∀r:real. " +
			"        N ≤ n ∧ &0 < r ⇒ " +
			"        cone_backed_value(K, p, cone_truncate(K, n, C), r) ≤ cone_rear_value(K, p, C, r)) ∧ " +
			"    (∀r:real. " +
			"        &0 < r ⇒ " +
			"        (λn:num. cone_backed_value(K, p, cone_truncate(K, n, C), r)) ⟶ " +
			"        cone_rear_value(K, p, C, r))",
	},
		"Take the level from which the truncated terms are nonzero tensors on the legs. A "+
			"truncation has the format, the separating taps and the coefficients of the context where "+
			"it is not zero, and no infinite leg, so it is a context. At each site the projection of "+
			"the grouped labels onto those whose indices lie below the smaller level has entries zero "+
			"and one, the same for every assignment, and it carries the tensor with rear taps of the "+
			"larger level to that of the smaller, so the values do not decrease. The tensor with rear "+
			"taps is a restriction of the direct sum of its entries, so its value is at most the soft "+
			"maximum of their ν; by the decay that is at most M plus the width times the logarithm of "+
			"a product of geometric series, whatever the level. A bounded sequence that does not "+
			"decrease converges to its supremum. The supremum of the definition runs over the levels "+
			"at which the truncated terms are nonzero: these are all the levels from the one taken on "+
			"and perhaps some below it, whose values are smaller by the same projection."),
})}

var ConeFiniteLegsValue = coneFiniteLegsValueThm{family.Add(registry.ProofEntry{
	Name: "ConeFiniteLegsValue",
	Key:  "prop_3500cbc6b87ec595",
	Reading: "Where the terms of a context are nonzero and every leg of its body " +
		"has finitely many labels, the body of each truncation is the body of the " +
		"context, and the value at a radius is the functional at the tensor with rear " +
		"taps less the rear reference: every level of truncation gives that one number.",
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀C:cone_context(A).",
		Hypotheses: []string{
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), C.body(x))",
			"∀x:(num → num). ∀j:num. x ∈ cone_assignments(C) ⇒ finite(C.body(x).labels(j))",
		},
		Conclusion: "(∀n:num. ∀x:(num → num). " +
			"    x ∈ cone_assignments(C) ⇒ cone_truncate(K, n, C).body(x) = C.body(x)) ∧ " +
			"(∀n:num. ∀r:real. " +
			"    cone_backed_value(K, p, cone_truncate(K, n, C), r) = cone_backed_value(K, p, C, r)) ∧ " +
			"(∀r:real. cone_rear_value(K, p, C, r) = cone_backed_value(K, p, C, r))",
	},
		"With finitely many labels on every leg the truncation keeps every label and every coefficient, "+
			"so it is the tensor itself. The tensor with rear taps and the rear reference read the "+
			"variables, the sites and the body at assignments only, which a truncation shares with the "+
			"context. Every level is kept by the supremum, the terms being nonzero, and gives one value."),
})}

var ConeRearValueDecreasing = coneRearValueDecreasingThm{family.Add(registry.ProofEntry{
	Name: "ConeRearValueDecreasing",
	Key:  "prop_99e8f0ae70e793a2",
	Reading: "The value of a context at the radius r, the supremum over its " +
		"truncations of the value with the rear reference subtracted, does not " +
		"increase as the radius grows, and is bounded below over all positive radii.",
	Deps: []registry.EntryLike{
		ConeTruncationLevels,
		TensorFunctionalMotion,
		real_convex.ConvexChordSlopes,
		index_placement.GroupRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "(∀r s:real. " +
			"    &0 < r ∧ r ≤ s ⇒ cone_rear_value(K, p, C, s) ≤ cone_rear_value(K, p, C, r)) ∧ " +
			"(∃b:real. ∀r:real. &0 < r ⇒ b ≤ cone_rear_value(K, p, C, r))",
	},
		"At a level of truncation from which the truncations are contexts, convert between the body "+
			"and the body of one tap of each variable at the origin: pair each leg of the source with the "+
			"reciprocal of one nonzero coordinate of its term, which by separation selects the term of "+
			"the same assignment; the cost of each conversion is the value of a fixed tensor, whatever "+
			"the rear taps. With the rear taps the second body is a product of shared labels, whose value "+
			"is the subtracted reference, so the value of the level lies between two constants. The rear "+
			"points are the radius times fixed points, so it is convex in the radius, and a convex "+
			"function bounded above on a half line does not increase. The value of the context is the "+
			"supremum over the levels, finite at each radius by ConeTruncationLevels: a supremum of "+
			"functions that do not increase does not increase, and it is at least the value of one level."),
})}

var ConeValueLimit = coneValueLimitThm{family.Add(registry.ProofEntry{
	Name: "ConeValueLimit",
	Key:  "prop_8680b1fa7cc804",
	Reading: "The cone value of a context is the finite limit " +
		"of its values at the radius r, and lies below each of them.",
	Deps: []registry.EntryLike{
		ConeRearValueDecreasing,
		real_sequences.MonotoneBoundedConvergent,
		real_function_limits.SequentialImpLimitAtPosInfinity,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "(λr:real. cone_rear_value(K, p, C, r)) ⟶ cone_value(K, p, C) (at +∞) ∧ " +
			"(∀r:real. &0 < r ⇒ cone_value(K, p, C) ≤ cone_rear_value(K, p, C, r))",
	},
		"A function that does not increase and is bounded below on the positive half "+
			"line converges at infinity to its infimum, which the chosen limit then is."),
})}

var ConeValueNoVariables = coneValueNoVariablesThm{family.Add(registry.ProofEntry{
	Name: "ConeValueNoVariables",
	Key:  "prop_2761b4cb6f0b354f",
	Reading: "The cone value of a context with no variable is the limit, as the level grows, " +
		"of the values of the functional at its one term truncated at the level; where every leg " +
		"of the term has finitely many labels it is the value of the functional at the term.",
	Deps: []registry.EntryLike{
		ConeTruncationLevels,
		ConeFiniteLegsValue,
		index_placement.LabelPackZero,
		site_tensor.LabelPairZero,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"C.arity = 0",
		},
		Conclusion: "(λn:num. p(cone_term(K, cone_truncate(K, n, C), λi:num. 0))) ⟶ " +
			"cone_value(K, p, C) ∧ " +
			"((∀j:num. finite(C.body(λi:num. 0).labels(j))) ⇒ " +
			"    cone_value(K, p, C) = p(cone_term(K, C, λi:num. 0)))",
	},
		"There is one assignment and no rear tap, so at every radius the tensor with rear taps of a "+
			"truncation is its term times the unit and the subtracted sum is empty: the value of a level "+
			"is the functional at the truncated term, whatever the radius. By ConeTruncationLevels these "+
			"converge to the value of the context at each radius, which is therefore one number, the "+
			"cone value. With finitely many labels on every leg each truncated term is the term."),
})}

var ConeLabelValue = coneLabelValueThm{family.Add(registry.ProofEntry{
	Name: "ConeLabelValue",
	Key:  "prop_f6c0172a527ef9f5",
	Reading: "One variable with q letters and the sector I whose body is its taps at a finite " +
		"nonempty set of sites is a context, of cone value the width of the set in I times log q.",
	Deps: []registry.EntryLike{
		ConeValueLimit,
		tensor_mean_width.PlaneWidth,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀Q:set(num). " +
			"∀I:prod(real, real). " +
			"∀k:num. " +
			"∀a:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(Q)",
			"Q ≠ ∅",
			"fst(I) < snd(I)",
			"0 < k",
			"∀j:num. j < k ⇒ a(j) ∈ vec_plane",
		},
		Conclusion: "cone_context_on(K, ν, cone_label(K, Q, I, k, a)) ∧ " +
			"cone_value(K, p, cone_label(K, Q, I, k, a)) = sector_width(I, {a(j) | j | j < k}) * log(&card(Q))",
	},
		"With the rear taps the tensor is a label shared by the sites and the rear points, a direct "+
			"sum of q units, of value the mean width of that set times log q. In the difference of the "+
			"two widths the support function of the rear points tends to plus infinity at a direction off "+
			"the sector and to minus infinity inside it, and the difference of the two maxima is bounded "+
			"by the largest norm of a site, so dominated convergence leaves the integral over the sector."),
})}

var ConeFreshTapRaise = coneFreshTapRaiseThm{family.Add(registry.ProofEntry{
	Name: "ConeFreshTapRaise",
	Key:  "prop_75d94c4fd9917ac5",
	Reading: "For a variable with q letters and the sector I tapped only " +
		"at the height a, a second tap at a height h ≥ a raises the cone " +
		"value by exactly (h − a) times the angular mass of I times log q.",
	Deps: []registry.EntryLike{
		ConeLabelValue,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀Q:set(num). " +
			"∀I:prod(real, real). " +
			"∀a h:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(Q)",
			"Q ≠ ∅",
			"fst(I) < snd(I)",
			"a ≤ h",
		},
		Conclusion: "cone_value(K, " +
			"    p, " +
			"    cone_label(K, Q, I, 2, λj:num. COND(j = 0, depth_site(a), depth_site(h)))) - " +
			"cone_value(K, p, cone_label(K, Q, I, 1, λj:num. depth_site(a))) = " +
			"(h - a) * sector_width(I, {depth_site(&1)}) * log(&card(Q))",
	},
		"A point of the vertical axis has its height for temperature at "+
			"every slope, so the greatest temperature of the two taps is h "+
			"and the width in the sector is the height times the angular mass."),
})}

var ConeValueProduct = coneValueProductThm{family.Add(registry.ProofEntry{
	Name: "ConeValueProduct",
	Key:  "prop_a0d3aa740a66433f",
	Reading: "The product of two separate contexts is " +
		"a context, and its cone value is the sum of theirs.",
	Deps: []registry.EntryLike{
		ConeValueLimit,
		ConeTruncationLevels,
		SiteTruncateJuxtapose,
		index_placement.GroupProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
		},
		Conclusion: "cone_context_on(K, ν, cone_product(K, C, D)) ∧ " +
			"cone_value(K, p, cone_product(K, C, D)) = cone_value(K, p, C) + cone_value(K, p, D)",
	},
		"The assignments of the product are the pairs of assignments, the separating taps are those of "+
			"the two contexts, and a product of two decaying coefficients decays with the smaller rate, ν "+
			"adding on products. From the level one on, a truncation of the product is the product of the "+
			"truncations. At each level and radius the rear taps of a pair are those of its two parts, so "+
			"the tensor with rear taps is, up to a renaming of labels at each site, the product of the two "+
			"tensors with rear taps: the functional adds on products and the subtracted sums add. The values "+
			"of the levels do not decrease in either context, so the suprema add, and so do the limits."),
})}

var TruncationRestrictionFinite = truncationRestrictionFiniteThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionFinite",
	Key:  "prop_c3f6501c48d0e834",
	Reading: "For families of tensors whose legs have finitely many labels, restriction through " +
		"truncations is the simultaneous integral restriction of the tensors grouped at their sites.",
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀a b:(num → B).",
		Hypotheses: []string{
			"∀e:D. ∀j:num. e ∈ E ⇒ finite(X(e).labels(j)) ∧ finite(Y(e).labels(j))",
		},
		Conclusion: "truncation_restriction(K, ν, S, E, X, a, Y, b) ⇔ " +
			"simultaneous_restriction(K, " +
			"    ν, " +
			"    S, " +
			"    E, " +
			"    λe:D. site_group(field_ring(K), X(e), a), " +
			"    λe:D. site_group(field_ring(K), Y(e), b))",
	},
		"On the index set every truncation of X(e) and of Y(e) is the tensor itself. A "+
			"simultaneous restriction compares the two families on the index set only, a step that "+
			"changes nothing there being allowed, so the level plays no part: any level serves in one "+
			"direction, and the restriction found at one target level is the restriction in the other."),
})}

var TruncationRestrictionCompose = truncationRestrictionComposeThm{family.Add(registry.ProofEntry{
	Name:    "TruncationRestrictionCompose",
	Key:     "prop_df513f492e362029",
	Reading: "Restrictions through truncations, on one set of sites and one index set, compose.",
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y Z:(D → site_tensor(A, num)). " +
			"∀a b c:(num → B).",
		Hypotheses: []string{
			"truncation_restriction(K, ν, S, E, X, a, Y, b)",
			"truncation_restriction(K, ν, S, E, Y, b, Z, c)",
		},
		Conclusion: "truncation_restriction(K, ν, S, E, X, a, Z, c)",
	},
		"For a target level of X take the source level of Y the first restriction gives, and for "+
			"that level of Y as target the source level of Z the second gives. The two chains of maps "+
			"follow one another, and the truncated Z are tensors on the sites by the second restriction."),
})}

var ConeValueRestriction = coneValueRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ConeValueRestriction",
	Key:  "prop_be1282c724dde45b",
	Reading: "Between two bodies on the same variables, a simultaneous integral restriction of " +
		"the terms through truncations does not increase the value at any radius, nor the cone value.",
	Deps: []registry.EntryLike{
		ConeValueLimit,
		ConeTruncationLevels,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"D.arity = C.arity",
			"∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i) ∧ D.sector(i) = C.sector(i)",
			"S ⊆ vec_plane",
			"truncation_restriction(K, " +
				"    ν, " +
				"    S, " +
				"    cone_assignments(C), " +
				"    λx:(num → num). D.body(x), " +
				"    D.site, " +
				"    λx:(num → num). C.body(x), " +
				"    C.site)",
		},
		Conclusion: "(∀r:real. &0 < r ⇒ cone_rear_value(K, p, D, r) ≤ cone_rear_value(K, p, C, r)) ∧ " +
			"cone_value(K, p, D) ≤ cone_value(K, p, C)",
	},
		"Fix a radius and a level of D at which its truncated terms are nonzero, and take the level "+
			"of C the restriction gives: its truncated terms are nonzero too, a restriction of a zero "+
			"tensor being zero. Act by the same maps on the body and by the identity on the rear taps: "+
			"the maps do not depend on the assignment, so they act on the sum, and the tensor with rear "+
			"taps of the level of D is an integral restriction of that of the level of C. The subtracted "+
			"sums are equal. So each level of D has a value at most the value of C at the radius, and "+
			"the inequality passes to the supremum over the levels and to the limit in the radius."),
})}

var ConeValueConvex = coneValueConvexThm{family.Add(registry.ProofEntry{
	Name:    "ConeValueConvex",
	Key:     "prop_428ef68a49e58e25",
	Reading: "The cone value of a context is jointly convex in the sites of the legs of its body.",
	Deps: []registry.EntryLike{
		ConeValueLimit,
		ConeTruncationLevels,
		TensorFunctionalMotion,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀y z:(num → num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀j:num. j < C.legs ⇒ y(j) ∈ vec_plane ∧ z(j) ∈ vec_plane",
			"&0 ≤ a",
			"a ≤ &1",
		},
		Conclusion: "cone_value(K, p, cone_place(C, λj:num. λk:num. (&1 - a) * y(j, k) + a * z(j, k))) ≤ " +
			"(&1 - a) * cone_value(K, p, cone_place(C, y)) + a * cone_value(K, p, cone_place(C, z))",
	},
		"A truncation of the moved context is the truncation moved. At each level and radius "+
			"the tensor with rear taps is one tensor on numbered legs, the legs of the body at the "+
			"moving sites and the rear legs held fixed, so its value is convex in the sites of the "+
			"body, and the subtracted sum does not depend on them. The weights being at least "+
			"zero, the inequality passes to the supremum over the levels, each side being a limit "+
			"of values that do not decrease with the level, and then to the limit in the radius."),
})}

var ConeValueTranslation = coneValueTranslationThm{family.Add(registry.ProofEntry{
	Name: "ConeValueTranslation",
	Key:  "prop_3e3be3fa97d7636b",
	Reading: "Translating the whole body of a context by v adds to its " +
		"cone value the sum over the variables of the logarithm of the " +
		"alphabet's size times the width of {v} in the variable's sector.",
	Deps: []registry.EntryLike{
		ConeValueConvex,
		ConeLabelValue,
		ConeValueProduct,
		TensorFunctionalMotion,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"v ∈ vec_plane",
		},
		Conclusion: "cone_value(K, p, cone_translate(C, v)) = " +
			"cone_value(K, p, C) + Σ_{i<C.arity} log(&card(C.alphabet(i))) * sector_width(C.sector(i), {v})",
	},
		"Compare with the body of one tap of each variable, translated by the same v, whose "+
			"cone value is the stated sum, linear in v. The two conversion tensors between the "+
			"bodies translate with them and ordinary values are invariant under translation; "+
			"the tensor converting to the given body carries its infinite legs and bounds every "+
			"level of truncation by its own bounded values, and the other uses one coordinate "+
			"of each term. So the difference of the two cone values is bounded on the plane; it "+
			"is convex, hence constant, and it is the cone value of the context at v zero."),
})}

var ConeValueReindex = coneValueReindexThm{family.Add(registry.ProofEntry{
	Name: "ConeValueReindex",
	Key:  "prop_fde9583ea977591a",
	Reading: "Reading the body of a context along a triangular " +
		"change of variables gives a context with the same cone value.",
	Deps: []registry.EntryLike{
		ConeValueLimit,
		TensorFunctionalMotion,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀σ:((num → num) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀i:num. " +
				"    i < D.arity ⇒ finite(D.alphabet(i)) ∧ D.alphabet(i) ≠ ∅ ∧ fst(D.sector(i)) < snd(D.sector(i))",
			"cone_triangular(C, D, σ)",
			"D.legs = C.legs",
			"∀j:num. j < C.legs ⇒ D.site(j) = C.site(j)",
			"∀x:(num → num). x ∈ cone_assignments(D) ⇒ D.body(x) = C.body(σ(x))",
		},
		Conclusion: "cone_context_on(K, ν, D) ∧ cone_value(K, p, D) = cone_value(K, p, C)",
	},
		"The new body has the coefficients of the old one, and its separating taps are the old ones "+
			"read along the change, which is injective. Fix the radius and a level of truncation, the same "+
			"for both contexts. The rear points of a sector lie in the convex hull of the rear points of "+
			"every smaller sector, so at the rear points of each block the variables of all smaller sectors "+
			"can be tapped at no cost. With those taps the old letters of the blocks within a sector and "+
			"the new ones determine each other at every rear point, so maps at the single sites convert the "+
			"rear taps both ways; remove the extra taps. The subtracted sums agree because each block keeps "+
			"the size of its alphabet. The values agree at every level and radius, hence in the limit."),
})}

var ConeTapContext = coneTapContextThm{family.Add(registry.ProofEntry{
	Name: "ConeTapContext",
	Key:  "prop_3a727a27b3f0fcbd",
	Reading: "Adding a tap of a value to a context gives a context that extends " +
		"it along the identity and has an explicit tap of the value at the new site.",
	Deps: []registry.EntryLike{
		SiteTruncateJuxtapose,
		site_tensor.LabelPairInjective,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
		},
		Conclusion: "cone_extension(K, ν, C, cone_tap(K, C, f, b), λi:num. i) ∧ " +
			"cone_explicit_tap(K, cone_tap(K, C, f, b), f, b)",
	},
		"The new body is the old one beside a basis tensor on the new leg, which has "+
			"finitely many labels; the factor of the extension is that tensor's coefficient, "+
			"which reads the new leg only, and a product of nonzero coefficients of a field is "+
			"nonzero. A nonzero coefficient of the new body is one of the old body, so the decay "+
			"is the old one, and from the level one on the truncations are the truncations of "+
			"the old body beside the same basis tensor. The separating taps are the old ones."),
})}

var ConeExtensionCompose = coneExtensionComposeThm{family.Add(registry.ProofEntry{
	Name: "ConeExtensionCompose",
	Key:  "prop_4e832174f9142dcd",
	Reading: "An extension of an extension of a context is " +
		"an extension of it, along the composite renumbering.",
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D E:cone_context(A). ∀u w:(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_extension(K, ν, C, D, u)",
			"cone_extension(K, ν, D, E, w)",
		},
		Conclusion: "cone_extension(K, ν, C, E, λi:num. w(u(i)))",
	},
		"Compose the two renumberings of the legs and multiply the two factors, the first "+
			"read at the old part of the assignment and at the labels of the legs of the middle "+
			"context: the product depends only on legs outside the image of the composite."),
})}

var ConeTapBound = coneTapBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeTapBound",
	Key:  "prop_3a21cba8698ff9c8",
	Reading: "In a context with explicit taps of a value f of type I at a finite nonempty " +
		"set Z of sites, one more tap of f at a site b does not lower the cone value, and raises " +
		"it by at most the increase of the width in I from Z to Z with b, times the entropy of f.",
	Deps: []registry.EntryLike{
		ConeValueLimit,
		ConeValueProduct,
		ConeLabelValue,
		TensorFunctionalMotion,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"fst(I) < snd(I)",
			"cone_type(C, I, f)",
			"finite(Z)",
			"Z ≠ ∅",
			"∀a:(num → real). a ∈ Z ⇒ cone_explicit_tap(K, C, f, a)",
			"b ∈ vec_plane",
		},
		Conclusion: "cone_value(K, p, C) ≤ cone_value(K, p, cone_tap(K, C, f, b)) ∧ " +
			"cone_value(K, p, cone_tap(K, C, f, b)) ≤ " +
			"cone_value(K, p, C) + (sector_width(I, Z ∪ {b}) - sector_width(I, Z)) * cone_entropy(C, f)",
	},
		"Summing over the new leg is integral, which is the lower bound. For the upper bound first "+
			"bound the increase of an ordinary value by the increase of the mean width times the logarithm "+
			"of the alphabet's size: mix the value with an independent shared label and use convexity in a "+
			"translation of that label. Then fix the radius, copy every variable to the foot of the "+
			"vertical on the square, and in a high tensor power keep the words of one empirical law, "+
			"chosen to hold nearly the whole value; the conversion between the body and the standard body "+
			"costs a bounded amount for each copy while a loss of entropy costs an amount proportional to "+
			"the radius, so the law tends to the uniform one. The words of f then number at most the "+
			"exponential of the entropy of the pushed law, and are available at Z and at the rear points "+
			"of I. With infinite legs every value in the argument is the supremum over the levels of "+
			"truncation at the fixed radius: the projections, the sum bound, the conversions and the "+
			"ordinary tap bound hold at each level with constants that do not depend on it."),
})}
