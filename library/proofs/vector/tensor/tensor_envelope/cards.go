package tensor_envelope

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/cone_eigenvector"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/finite_spectral_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_blocked_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var CapZeroSumMask = capZeroSumMaskThm{family.Add(registry.ProofEntry{
	Name: "CapZeroSumMask",
	Key:  "prop_22b0cdff089ac19a",
	Reading: "A zero-sum mask encodes n copies of a label. With equal side labels " +
		"its zero sum requires precisely equality at the added point and equality at " +
		"both wire ends. This gives an algebraic three-site shared-label certificate.",
	Deps: []registry.EntryLike{
		tensor_mean_width.FlatLaw,
		tensor_spectrum_geometry.ScalarExtension,
		group_character.CharacterSumOverCharacters,
		group_character.CharacterCount,
		group_character.CharacterValueAlgebraic,
	},
	Build: family.Card(Statement{
		Binders: "∀k m:num. ∀h u v g:(num → num).",
		Hypotheses: []string{
			"0 < k",
			"0 < m",
			"h ∈ tensor_cube_points(k, m)",
			"u ∈ tensor_cube_points(k, m)",
			"v ∈ tensor_cube_points(k, m)",
			"g ∈ tensor_cube_points(k, m)",
		},
		Conclusion: "cap_zero_mask(k, m, h, u, v, g) ⇔ g = h ∧ u = v",
	},
		"A92 · §4 · Flat/Mask. Rule out wraparound first in the vector coordinates "+
			"and then in the squared-norm coordinate by its range. Expand by finite-group "+
			"character orthogonality. Choose k and then n to reduce the price per copy."),
})}

var IntegralCapRelay = integralCapRelayThm{family.Add(registry.ProofEntry{
	Name: "IntegralCapRelay",
	Key:  "prop_32f10917cac3bf7f",
	Reading: "One cap relay has an integral kernel and restriction with " +
		"a controlled algebraic price and arbitrarily small loss per copy.",
	Deps: []registry.EntryLike{
		tensor_blocked_spectrum.MinimalModularPlane,
		tensor_mean_width.FlatLaw,
		finite_polyhedra.PolygonSupport,
		tensor_local_price.IntegralRestriction,
		tensor_blocked_spectrum.AlgebraicTPUpper,
		CapZeroSumMask,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀H p:(site_tensor(complex, num → real) → real). " +
			"∀S U:set(num → real). " +
			"∀a b c:(num → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"blocked_minimal(K, H)",
			"tensor_minorant(K, P, t, H, p)",
			"finite(S)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"a ∈ S",
			"b ∈ S",
			"a ≠ b",
			"c ∉ S",
			"vec⟨2⟩(real_of_num(0), c)",
			"U ⊆ S ∪ {c}",
			"U ≠ ∅",
			"0 < n",
			"plane_width(U) - plane_width(S) = plane_width({a, b, c}) - plane_width({a, b})",
		},
		Conclusion: "p(site_diagonal(complex_ring, U, number_labels(n))) + " +
			"p(site_diagonal(complex_ring, {a, b}, number_labels(n))) ≤ " +
			"p(site_diagonal(complex_ring, S, number_labels(n))) + plane_width({a, b, c}) * log(&n)",
	},
		"A50 · §4 · Tensor/Flat/Upgrade. Connect the explicit kernel Kₙ to the mask in "+
			"A92. Contract along the old labels and discard redundant sites while retaining "+
			"the ab wire. Use zero-one matrices locally. Apply A51 to the algebraic "+
			"certificate, convert to natural units and amortize the error over powers."),
})}

var SubadditiveHull = subadditiveHullThm{family.Add(registry.ProofEntry{
	Name: "SubadditiveHull",
	Key:  "prop_178a3d0236148fc3",
	Reading: "A local candidate p₀ and positive width w define a subadditive " +
		"envelope u of exponential costs over ordinary sums and a normalized orbit cone.",
	Deps: []registry.EntryLike{
		tensor_local_price.IntegralRestriction,
		indexed_functions.IndexedFunctionsDef,
		product_topology.IndexedProductTopologyDef,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀w:real. " +
			"∀T U:site_tensor(complex, num → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"geom_price(field_ring(K), H)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"plane_width(S) < w",
			"site_tensor_on(field_ring(K), S, U)",
			"site_nonzero(field_ring(K), U)",
		},
		Conclusion: "&0 < tensor_hull(K, P, t, H, S, w, T) ∧ " +
			"tensor_hull(K, P, t, H, S, w, T) ≤ exp(tensor_local_cost(K, P, t, H, S, T) / w) ∧ " +
			"tensor_hull(K, P, t, H, S, w, site_product(complex_ring, T, U)) ≤ " +
			"tensor_hull(K, P, t, H, S, w, T) * tensor_hull(K, P, t, H, S, w, U) ∧ " +
			"(T.labels = U.labels ⇒ " +
			"    tensor_hull(K, P, t, H, S, w, site_sum(complex_ring, T, U)) ≤ " +
			"    tensor_hull(K, P, t, H, S, w, T) + tensor_hull(K, P, t, H, S, w, U))",
	},
		"A18 · §4 · Price/Envelope/Hull. Take the infimum over decompositions in the same "+
			"format. Concatenation gives subadditivity and the ultrametric bound controls the unit. "+
			"Use u(Xt) ≤ r(X)u(t) to bound the normalized slice. Impose finite homogeneous linear "+
			"inequalities on the cone and retain actual decompositions within any strict budget."),
})}

var OrbitExtraction = orbitExtractionThm{family.Add(registry.ProofEntry{
	Name: "OrbitExtraction",
	Key:  "prop_abfe59f6d13390db",
	Reading: "For a target X the normalized orbit cone contains a " +
		"multiplicative q such that q(X) < b implies u(Xⁿ) < bⁿ eventually.",
	Deps: []registry.EntryLike{
		SubadditiveHull,
		cone_eigenvector.CommutingConeEigenvector,
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀w:real. " +
			"∀T:site_tensor(complex, num → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"geom_price(field_ring(K), H)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"plane_width(S) < w",
		},
		Conclusion: "∃q:(site_tensor(complex, num → real) → real). " +
			"    (∀X:site_tensor(complex, num → real). " +
			"        site_tensor_on(field_ring(K), S, X) ∧ site_nonzero(complex_ring, X) ⇒ " +
			"        &0 < q(X) ∧ q(X) ≤ tensor_hull(K, P, t, H, S, w, X)) ∧ " +
			"    (∀X Y:site_tensor(complex, num → real). " +
			"        site_tensor_on(field_ring(K), S, X) ∧ site_tensor_on(field_ring(K), S, Y) ⇒ " +
			"        q(site_product(complex_ring, X, Y)) = q(X) * q(Y)) ∧ " +
			"    (∀b:real. " +
			"        q(T) < b ⇒ " +
			"        ∃N:num. ∀n:num. N ≤ n ⇒ tensor_hull(K, P, t, H, S, w, modular_power(T, n)) < b ^ n)",
	},
		"A19 · §4 · Price/Envelope/Extract. Check compactness of the normalized slice, "+
			"commutation of translations and the target power condition of P18. Read each "+
			"eigenvalue at the unit. Project onto a nonzero entry to obtain strict positivity."),
})}

var EnvelopeMinorant = envelopeMinorantThm{family.Add(registry.ProofEntry{
	Name: "EnvelopeMinorant",
	Key:  "prop_e9d576bbd1f2c66e",
	Reading: "For each nonzero X there is a minorant m = w log q ≤ p₀ additive on " +
		"products, monotone under integral restrictions and satisfying a soft upper bound on " +
		"ordinary sums. Every B > m(X) is eventually attainable by finite decompositions of Xⁿ.",
	Deps: []registry.EntryLike{
		tensor_local_price.IntegralRestriction,
		SubadditiveHull,
		OrbitExtraction,
		cone_eigenvector.CommutingConeEigenvector,
		finite_spectral_geometry.SoftDirectSum,
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀w:real. " +
			"∀T:site_tensor(complex, num → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"geom_price(field_ring(K), H)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"plane_width(S) < w",
		},
		Conclusion: "∃p:(site_tensor(complex, num → real) → real). " +
			"    tensor_minorant(K, P, t, H, p) ∧ " +
			"    (∀b:real. " +
			"        p(T) < b ⇒ " +
			"        ∃N:num. ∀n:num. " +
			"            N ≤ n ⇒ " +
			"            ∃r:real. " +
			"                r ∈ tensor_hull_costs(K, P, t, H, S, w, modular_power(T, n)) ∧ " +
			"                r < exp(&n * b / w))",
	},
		"A12 · §4 · Price/Envelope/Minorant. Fix w above the width of the target. Carry out the "+
			"hull and orbit constructions of A18 and A19 on all finite plane supports together at "+
			"this same positive w. Identify extensions by unit legs and retain the translated sum "+
			"and integral restriction inequalities in the cone. Use P18 with the growth constraint "+
			"on the target. For a sum on any support S, group its nth power by multiplicity. Bound "+
			"each binomial multiplicity by a shared diagonal of price W(S) times its log using G12. "+
			"The remaining w log(n+1) vanishes after division by n, yielding the soft bound at width "+
			"W(S), including the maximum at zero. For b above the target price, apply the growth "+
			"constraint with exp(b/w) and take an actual decomposition from the strict hull bound."),
})}

var LocalAffordableSplit = localAffordableSplitThm{family.Add(registry.ProofEntry{
	Name: "LocalAffordableSplit",
	Key:  "prop_99d52527bd85d917",
	Reading: "For a nonzero integral test, a finite set of finite places " +
		"and λ > 0 there are local samples bounded by the original costs " +
		"with an ordinary-sum bound and nonnegative product score on the test.",
	Deps: []registry.EntryLike{
		tensor_local_price.IntegralRestriction,
		EnvelopeMinorant,
		tensor_mean_width.FlatLaw,
		finite_spectral_geometry.SoftDirectSum,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀V:set(set(complex)). " +
			"∀t:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(nf_integers(K), S, T)",
			"finite(V) ∧ (∀P:set(complex). P ∈ V ⇒ nf_prime(K, P))",
			"&0 < t",
			"complex_i ∈ K.carrier",
			"height_comparison(K, H)",
			"blocked_minimal(K, H)",
		},
		Conclusion: "∃p:(set(complex) → site_tensor(complex, num → real) → real). " +
			"    tensor_sample_score(K, S, T, H, V, t, p) ∧ " +
			"    (∀P:set(complex). P ∈ V ⇒ tensor_minorant(K, P, t, H, p(P)))",
	},
		"A93 · §4 · Envelope/Admissible. Start A12 from the original cost for the "+
			"supplied price. Separate large-norm summands at the threshold. Use the sum bound "+
			"for H on these and the ultrametric inequality on the rest. Choose a common power "+
			"threshold across places, apply the assumed height comparison to the resulting "+
			"affordable splits and let δ tend to zero. Wire equality is imposed later."),
})}

var WireConcatenationTight = wireConcatenationTightThm{family.Add(registry.ProofEntry{
	Name: "WireConcatenationTight",
	Key:  "prop_36d9dc71ed6abbe9",
	Reading: "For any fixed nonzero integral test all wires can attain their H prices " +
		"simultaneously while the score including its archimedean term remains nonnegative.",
	Deps: []registry.EntryLike{
		EnvelopeMinorant,
		tensor_spectrum_geometry.JointMotion,
		LocalAffordableSplit,
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀V:set(set(complex)). " +
			"∀t:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(nf_integers(K), S, T)",
			"finite(V) ∧ (∀P:set(complex). P ∈ V ⇒ nf_prime(K, P))",
			"&0 < t",
			"complex_i ∈ K.carrier",
			"height_comparison(K, H)",
			"blocked_minimal(K, H)",
		},
		Conclusion: "∃p:(set(complex) → site_tensor(complex, num → real) → real). " +
			"    tensor_sample_score(K, S, T, H, V, t, p) ∧ " +
			"    (∀P:set(complex). P ∈ V ⇒ tensor_minorant(K, P, t, H, p(P))) ∧ " +
			"    (∀P:set(complex). P ∈ V ⇒ tensor_tight(H, p(P), 2))",
	},
		"A48 · §4 · Price/Envelope/Wire. Begin with A93. Concatenate n collinear, equally directed "+
			"wires by integral contraction so lengths add. Penalize each nonpositive wire deficit by "+
			"translation. Long chains make the average loss vanish. Saturate finite sets of constraints "+
			"and intersect by compactness. Positive place weights force equality at each place."),
})}

var CapRelaySharedTight = capRelaySharedTightThm{family.Add(registry.ProofEntry{
	Name: "CapRelaySharedTight",
	Key:  "prop_cd3c609eb19275b9",
	Reading: "For cost-dominated local samples attaining all wire prices, a shared " +
		"label on any nonempty finite configuration S has price exactly W(S) log #I.",
	Deps: []registry.EntryLike{
		WireConcatenationTight,
		IntegralCapRelay,
		tensor_local_price.IntegralRestriction,
		tensor_mean_width.FlatLaw,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀H p:(site_tensor(complex, num → real) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"blocked_minimal(K, H)",
			"tensor_minorant(K, P, t, H, p)",
			"tensor_tight(H, p, 2)",
		},
		Conclusion: "tensor_tight(H, p, 0)",
	},
		"A49 · §4 · Price/Envelope/Relay. Pass any deficit to a larger configuration by integral cap "+
			"relays. Add the distant points z and −z successively and discard the original sites to obtain a "+
			"wire lower bound. The new width minus 2‖z‖ tends to zero, forcing the initial deficit to vanish."),
})}

var UpgradeLocalPrice = upgradeLocalPriceThm{family.Add(registry.ProofEntry{
	Name: "UpgradeLocalPrice",
	Key:  "prop_ee442308d14b8802",
	Reading: "The same samples satisfying wire and shared-label equality " +
		"obey the exact local direct-sum law and integral monotonicity while " +
		"retaining the placewise upper bounds and the finite weighted comparison.",
	Deps: []registry.EntryLike{
		WireConcatenationTight,
		CapRelaySharedTight,
		tensor_local_price.IntegralRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀H p:(site_tensor(complex, num → real) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"&0 < t",
			"blocked_minimal(K, H)",
			"tensor_minorant(K, P, t, H, p)",
			"tensor_tight(H, p, 0)",
		},
		Conclusion: "local_price(K, P, t, p)",
	},
		"A13 · §4 · Price/Envelope/Relay. Group by shared labels. Classify powers by type and "+
			"take logarithmic rates to sharpen the relaxed direct-sum bound to the exact width. Use "+
			"identities and integral contractions to check the original tensor and repeated legs."),
})}

var LocalSelection = localSelectionThm{family.Add(registry.ProofEntry{
	Name: "LocalSelection",
	Key:  "prop_a49807a1e6a19d31",
	Reading: "Given H over a field containing i, a positive λ, finitely many finite places and a " +
		"nonzero integral test, one family of local samples satisfies the finite product inequality.",
	Deps: []registry.EntryLike{
		tensor_local_price.IntegralRestriction,
		UpgradeLocalPrice,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀V:set(set(complex)). " +
			"∀t:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(nf_integers(K), S, T)",
			"finite(V) ∧ (∀P:set(complex). P ∈ V ⇒ nf_prime(K, P))",
			"&0 < t",
			"complex_i ∈ K.carrier",
			"height_comparison(K, H)",
			"blocked_minimal(K, H)",
		},
		Conclusion: "∃p:(set(complex) → site_tensor(complex, num → real) → real). " +
			"    tensor_sample(K, S, T, H, V, t, p)",
	},
		"A04 · §4.3 · Price/Envelope/Close. Use A13 to obtain the price laws "+
			"with the original cost bound at every place. Choose the samples "+
			"after fixing the test, so different tests may use different families."),
})}
