package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_congruence"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_penalty"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_supply"
	"github.com/euc-ai/xugo/library/registry"
)

var TreeSectorShares = treeSectorSharesThm{family.Add(registry.ProofEntry{
	Name: "TreeSectorShares",
	Key:  "prop_77d6389f0268401a",
	Reading: "For a tree of a given depth and every small pitch η: the mass of the " +
		"root sector lies between η²/4 and η²/2; the sector of every gate lies strictly " +
		"between the sectors of its two children; at every gate the least shares of both " +
		"children are within a constant times η of one half; and the mass of every node is " +
		"at most that of the root and at least that mass times one less a constant times η².",
	Deps: []registry.EntryLike{
		term_circuit.GateShareFormula,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num.",
		Conclusion: "∃c e:real. " +
			"    &0 < c ∧ " +
			"    &0 < e ∧ " +
			"    (∀η:real. " +
			"        &0 < η ∧ η ≤ e ⇒ " +
			"        η ^ 2 / &4 ≤ sector_width(root_sector(η), {depth_site(&1)}) ∧ " +
			"        sector_width(root_sector(η), {depth_site(&1)}) ≤ η ^ 2 / &2 ∧ " +
			"        sector_between(gate_child(η, root_sector(η), 0), " +
			"            root_sector(η), " +
			"            gate_child(η, root_sector(η), 1)) ∧ " +
			"        |gate_share(gate_child(η, root_sector(η), 0), " +
			"                gate_child(η, root_sector(η), 1), " +
			"                root_sector(η)) - " +
			"            &1 / &2| ≤ " +
			"        c * η ∧ " +
			"        |gate_share(gate_child(η, root_sector(η), 1), " +
			"                gate_child(η, root_sector(η), 0), " +
			"                root_sector(η)) - " +
			"            &1 / &2| ≤ " +
			"        c * η ∧ " +
			"        (&1 - c * η ^ 2) * sector_width(root_sector(η), {depth_site(&1)}) ≤ " +
			"        sector_width(gate_child(η, root_sector(η), 0), {depth_site(&1)}) ∧ " +
			"        sector_width(gate_child(η, root_sector(η), 0), {depth_site(&1)}) ≤ " +
			"        sector_width(root_sector(η), {depth_site(&1)}) ∧ " +
			"        (∀d j:num. " +
			"            d ≤ n ∧ j < 2 ^ d ⇒ " +
			"            (&1 - c * η ^ 2) * sector_width(root_sector(η), {depth_site(&1)}) ≤ " +
			"            sector_width(far_sector(η, d, j), {depth_site(&1)}) ∧ " +
			"            sector_width(far_sector(η, d, j), {depth_site(&1)}) ≤ " +
			"            sector_width(root_sector(η), {depth_site(&1)})) ∧ " +
			"        (∀d j:num. " +
			"            d < n ∧ j < 2 ^ d ⇒ " +
			"            sector_between(far_sector(η, suc(d), 2 * j), " +
			"                far_sector(η, d, j), " +
			"                far_sector(η, suc(d), 2 * j + 1)) ∧ " +
			"            |gate_share(far_sector(η, suc(d), 2 * j), " +
			"                    far_sector(η, suc(d), 2 * j + 1), " +
			"                    far_sector(η, d, j)) - " +
			"                &1 / &2| ≤ " +
			"            c * η ∧ " +
			"            |gate_share(far_sector(η, suc(d), 2 * j + 1), " +
			"                    far_sector(η, suc(d), 2 * j), " +
			"                    far_sector(η, d, j)) - " +
			"                &1 / &2| ≤ " +
			"            c * η))",
	},
		"All directions of the tree are within a multiple of η of the vertical, the multiple "+
			"depending on the depth. In the slope of the common frame the slopes of a child differ "+
			"from the slope of the middle of its parent by plus or minus η up to a multiple of η², "+
			"and the slopes of the parent from it by a multiple of η²; the closed forms of the "+
			"least shares give one half up to a multiple of η. The angular width of a sector is at "+
			"most that of the root, the integral of 1 / (1 + t²) over a slope interval of a given "+
			"width being greatest at the centre zero, and the mass is the integral of half the "+
			"cosine of the angle from the vertical, which is one up to a multiple of η² on the tree."),
})}

var PacketShadowExists = packetShadowExistsThm{family.Add(registry.ProofEntry{
	Name: "PacketShadowExists",
	Key:  "prop_a0d2efad46734e6e",
	Reading: "For a number field and a height, at every large calibration integer " +
		"every packet of every batch ring has a shadow frame: fresh variables and ordinary " +
		"taps at fixed sites, independent of the limit systems, that make a literal output " +
		"of the sector of the root, tapped at the origin, congruent to the term of the " +
		"tree in every finite quotient at every dilation, of size bounded through the " +
		"sizes of the leaves, at a negligible charge wherever the leaves are at hand.",
	Deps: []registry.EntryLike{
		term_circuit.LiteralAngularCut,
		term_circuit.LiteralShadows,
		term_circuit.TermPerturbation,
		term_circuit.GateShareFormula,
		probe_limit.ProbeLimitSplice,
		probe_limit.ProbeMaskFormulas,
		probe_limit.ProbeLimitDefectBound,
		cone_value.ConeTapBound,
		TreeSectorShares,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀x:real.",
		Hypotheses: []string{
			"nf_galois(E)",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀Θ:set(real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:tree_packet. " +
			"    G₀ ≤ G ∧ batch_ring_on(E, Θ, x, G, δ, μ) ∧ tree_packet_on(E, x, G, P) ⇒ " +
			"    ∃F:window_test. ∃w:((num → num) → num → complex). packet_shadow(E, Θ, x, G, δ, μ, P, F, w)",
	},
		"Follow the construction of shadows gate by gate, with finite slopes in place of slopes that "+
			"tend to infinity. At a cut of an integral value bounded by exp(Y), reduce modulo an odd "+
			"integer near exp(Y + (log G)⁵), splice the floor tap into fresh variables on the two pieces "+
			"under a tap that dominates on the sector, and tap the discarded piece at a site of affine "+
			"temperature H + t·u, H the marker top times 3 to the depth of the tree, with t so large that "+
			"its defect over the floor is at most rank·H·S·exp(−S). The centred lift of the kept piece is "+
			"the output of the cut, and the carry of the lifted difference has entropy at most rank·(1 + "+
			"S + log 2)·exp(−S), so its tap at H costs as little. Two cuts at each gate keep the sector "+
			"of the gate; an error tapped through H keeps a third of its excess at each later gate, since "+
			"every share is at least 1/3. The total charge is at most a multiple of rank·H·S·exp(−S), in "+
			"every extension, and the mass of the root sector has logarithm of order (log G)⁴."),
})}

var CalibrationScalesOrdered = calibrationScalesOrderedThm{family.Add(registry.ProofEntry{
	Name: "CalibrationScalesOrdered",
	Key:  "prop_6ab616a2b0c81c2f",
	Reading: "For a tree depth n and an exponent A, at every large calibration integer " +
		"G the scales are in order: the marker top exceeds 3 to the n + 1 times the prefix " +
		"top, the prefix top exceeds the basal depth plus G²; the batch size is the " +
		"reciprocal of the slack rounded up and exceeds G to the A; and the pitch, the " +
		"slack and the calibration error are each smaller than G to the −A times the next.",
	Build: family.Card(Statement{
		Binders: "∀n A:num.",
		Conclusion: "∃G₀:num. ∀G:num. " +
			"    G₀ ≤ G ⇒ " +
			"    &3 ^ (n + 1) * calibration_prefix_top(G) < calibration_marker_top(G) ∧ " +
			"    calibration_depth(G) + &G ^ 2 < calibration_prefix_top(G) ∧ " +
			"    &1 / calibration_slack(G) ≤ &calibration_batch(G) ∧ " +
			"    &calibration_batch(G) < &1 / calibration_slack(G) + &1 ∧ " +
			"    &G ^ A ≤ &calibration_batch(G) ∧ " +
			"    &G ^ A * calibration_pitch(G) ≤ calibration_slack(G) ∧ " +
			"    &G ^ A * calibration_slack(G) ≤ calibration_error(G) ∧ " +
			"    &G ^ A * calibration_error(G) ≤ &1",
	},
		"The tops and the depth are the powers 300, 250 and 6 of G. The slack is exp(−(log "+
			"G)²), the calibration error its fourth root and the pitch exp(−(log G)⁴), and G "+
			"to the A is exp(A · log G): compare the exponents for log G large. The batch size "+
			"is the least natural number that is at least the reciprocal of the slack."),
})}

var MarkedLeavesSupply = markedLeavesSupplyThm{family.Add(registry.ProofEntry{
	Name: "MarkedLeavesSupply",
	Key:  "prop_61fdca6d3a45ea3b",
	Reading: "At every large calibration integer, in a rescaled system of positive scale " +
		"read, through automorphisms of the algebraic numbers over the coefficient field, from " +
		"a place where that field is unramified, dilate the background of a packet by s > 0 " +
		"and let the windows of a common top T, at most s times the marker top, be supplied at " +
		"one label on the coordinates of a set of leaves, on the bands of an output band J " +
		"moved to the leaves and enlarged by the slack. Then every coordinate of the output is " +
		"supplied the jet at that label, of order the number of those leaves, on J, from the " +
		"floor zero to the top T divided by 3 to the number of gates above the far leaves.",
	Deps: []registry.EntryLike{
		PacketShadowExists,
		arithmetic_jet.ArithmeticJetFloor,
		arithmetic_jet.ArithmeticJetFirstLayer,
		arithmetic_jet.ArithmeticJetScalars,
		arithmetic_jet.ArithmeticJetProduct,
		arithmetic_jet.ArithmeticJetPrecision,
		term_circuit.TermSupplyEvaluated,
		term_circuit.TermAttachmentRule,
		term_circuit.GateShareFormula,
		probe_limit.ProbeLimitOrderSupply,
		TreeSectorShares,
		CalibrationScalesOrdered,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀x:real.",
		Hypotheses: []string{
			"nf_galois(E)",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀Θ:set(real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:tree_packet. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real. " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀O:set(complex). " +
			"∀σ:(prod(num, D) → permutation(complex)). " +
			"∀L m n:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀s τ l h:real. " +
			"∀g:permutation(complex). " +
			"∀A:set(num). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀u:(prod(num, D) → num → num). " +
			"    G₀ ≤ G ∧ " +
			"    batch_ring_on(E, Θ, x, G, δ, μ) ∧ " +
			"    tree_packet_on(E, x, G, P) ∧ " +
			"    jet_frame_on(H, jet_frame_of(Z, V, κ, p, O, E, σ)) ∧ " +
			"    arithmetic_quotient(rescaled_system(V, Z).filter, E, p, L, Q, ρ) ∧ " +
			"    &0 < s ∧ " +
			"    &0 ≤ τ ∧ " +
			"    τ ≤ s * calibration_marker_top(G) ∧ " +
			"    g ∈ nf_group(E).carrier ∧ " +
			"    &0 < l ∧ " +
			"    l < h ∧ " +
			"    A ≠ ∅ ∧ " +
			"    (∀i:num. i ∈ A ⇒ i ≤ window_far_leaves(x)) ∧ " +
			"    0 < n ∧ " +
			"    window_far_leaves(x) + 1 + n ≤ L + 1 ∧ " +
			"    L < m ∧ " +
			"    n ≤ p ^ (m - L) ∧ " +
			"    &2 * h * τ ≤ &n * (κ * log(&p)) ∧ " +
			"    probe_limit_extension(rescaled_system(V, Z).filter, " +
			"        window_field(rescaled_system(V, Z)), " +
			"        window_valuation(rescaled_system(V, Z)), " +
			"        λz:prod(num, D). " +
			"            window_test_body(window_field(rescaled_system(V, Z), z), " +
			"                window_test_scale(s, packet_frame(E, Θ, x, G, δ, μ, P))), " +
			"        C, " +
			"        u) ∧ " +
			"    (∀i j:num. " +
			"        i ∈ A ∧ j < calibration_batch(G) ⇒ " +
			"        window_supplied(rescaled_system(V, Z), " +
			"            C, " +
			"            window_probe(Z, " +
			"                leaf_sector(calibration_pitch(G), window_tree_depth(x), i), " +
			"                &0, " +
			"                window_rectangle(&0, " +
			"                    τ, " +
			"                    {ξ:num → real | " +
			"                        ξ ∈ " +
			"                        momentum_cone( " +
			"                            leaf_sector(calibration_pitch(G), window_tree_depth(x), i)) ∧ " +
			"                        window_leaf_share(x, i) * l * exp(-calibration_slack(G)) ≤ ξ(1) ∧ " +
			"                        ξ(1) ≤ window_leaf_share(x, i) * h * exp(calibration_slack(G))})), " +
			"            λz:prod(num, D). λy:(num → num). " +
			"                window_residue(rescaled_system(V, Z), " +
			"                    z, " +
			"                    window_constant(rescaled_system(V, Z), " +
			"                        z, " +
			"                        permutation_map(g, P.decode(i, y(u(z, i)), j)))))) ⇒ " +
			"    (∀j:num. " +
			"        j < calibration_batch(G) ⇒ " +
			"        window_supplied(rescaled_system(V, Z), " +
			"            C, " +
			"            arithmetic_jet(jet_frame_of(Z, V, κ, p, O, E, σ), " +
			"                L, " +
			"                m, " +
			"                Q, " +
			"                ρ, " +
			"                g, " +
			"                0, " +
			"                card(A), " +
			"                root_sector(calibration_pitch(G)), " +
			"                &0, " +
			"                window_rectangle(&0, " +
			"                    τ / &3 ^ (window_tree_depth(x) + 1), " +
			"                    {ξ:num → real | " +
			"                        ξ ∈ momentum_cone(root_sector(calibration_pitch(G))) ∧ " +
			"                        l ≤ ξ(1) ∧ " +
			"                        ξ(1) ≤ h})), " +
			"            λz:prod(num, D). λy:(num → num). " +
			"                ρ(z, " +
			"                    packet_output(E, " +
			"                        Θ, " +
			"                        x, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        P, " +
			"                        cone_assignment_pull( " +
			"                            window_test_arity(packet_frame(E, Θ, x, G, δ, μ, P)), u(z), y), " +
			"                        j))))",
	},
		"Pass the band down the tree: at each gate multiply it by the interval of the possible "+
			"shares of each child; the band so required of a leaf lies in the band of the leaf "+
			"enlarged by a multiple of the pitch, which is smaller than the slack. Give each node the "+
			"number of leaves of A below it for an order. A window on a leaf is the jet of order one "+
			"and the floor the jet of order zero; integral combinations, which account for the matrix "+
			"of the leaf and for the shift of the batch ring, keep a common jet; and a gate adds the "+
			"orders and passes on a third of the common height, coordinate by coordinate of the "+
			"product in the batch ring. The root term so carries the jet of order card(A) at the top "+
			"τ / 3^(depth + 1), below the precision of the shadow, which carries it to the output."),
})}

var PacketStepComparison = packetStepComparisonThm{family.Add(registry.ProofEntry{
	Name: "PacketStepComparison",
	Key:  "prop_d163362b2f89fa79",
	Reading: "At every large calibration integer one step does not lower the net cost of " +
		"any output test by more than a fixed power of 1/G. The step adds one nonempty list of " +
		"markers to every packet of a collection, at frequencies below all the old ones by a " +
		"factor exp(G), for a completely split prime outside the primes of the targets with a " +
		"place v; at each leaf and label it touches, the added lengths total the logarithm of " +
		"the prime up to the slack and the enlarged leaf bands cover the circle of that length; " +
		"and the multiplier of a leaf generates the product of the primes carried to v by the " +
		"labels touched there. The bound is uniform in the number of packets and in the test.",
	Deps: []registry.EntryLike{
		PacketShadowExists,
		MarkedLeavesSupply,
		momentum_profile.WindowScalarPull,
		window_supply.ResidueSaturation,
		momentum_profile.WindowRectangleCapacity,
		window_product_formula.WindowTestDomination,
		window_product_formula.WindowMarkerCost,
		term_circuit.TermGateBiadditive,
		term_circuit.GateTemperaturePropagation,
		term_circuit.TermPerturbation,
		term_circuit.TermReindex,
		probe_limit.ProbeLimitDefectBound,
		probe_lattice.ProbeListCostOrder,
		probe_lattice.ProbeCapacityFresh,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀x β:real. ∀ρ A:num.",
		Hypotheses: []string{
			"&0 < β",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀N:num. " +
			"∀P Q:(num → tree_packet). " +
			"∀q:num. " +
			"∀v:set(complex). " +
			"∀π:(num → complex). " +
			"∀W:set(prod(num, prod(permutation(complex), prod(real, real)))). " +
			"∀k:num. " +
			"∀φ:(num → (num → num → complex) → num). " +
			"∀u:(num → real). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, E, Θ, V, C) ∧ " +
			"    batch_ring_on(E, Θ, x, G, δ, μ) ∧ " +
			"    0 < N ∧ " +
			"    (∀α:num. " +
			"        α < N ⇒ " +
			"        tree_packet_on(E, x, G, P(α)) ∧ " +
			"        tree_packet_on(E, x, G, Q(α)) ∧ " +
			"        packet_step(E, x, G, π, W, P(α), Q(α)) ∧ " +
			"        packet_markers(P(α)) ≤ G ^ ρ ∧ " +
			"        (∀l a i:num. ∀w:(complex → complex). " +
			"            l ≤ window_far_leaves(x) ∧ i < calibration_batch(G) ∧ w ∈ nf_embeddings(E) ⇒ " +
			"            (a ∈ packet_letters(P(α), l) ⇒ |w(packet_decode(P(α), l, a, i))| ≤ exp(&G ^ ρ)) ∧ " +
			"            (a ∈ packet_letters(Q(α), l) ⇒ |w(packet_decode(Q(α), l, a, i))| ≤ exp(&G ^ ρ))) ∧ " +
			"        (∀j:num. " +
			"            j < packet_markers(P(α)) ⇒ " +
			"            β ≤ log(snd(packet_band(P(α), j)) / fst(packet_band(P(α), j))) ∧ " +
			"            log(snd(packet_band(P(α), j)) / fst(packet_band(P(α), j))) ≤ log(&G) ^ ρ ∧ " +
			"            (∀m:prod(num, prod(permutation(complex), prod(real, real))). " +
			"                m ∈ W ⇒ " +
			"                window_leaf_share(x, fst(m)) * " +
			"                snd(snd(snd(m))) * " +
			"                exp(calibration_slack(G)) * " +
			"                exp(&G) ≤ " +
			"                window_leaf_share(x, packet_leaf(P(α), j)) * " +
			"                fst(packet_band(P(α), j)) * " +
			"                exp(-calibration_slack(G))))) ∧ " +
			"    finite(W) ∧ " +
			"    W ≠ ∅ ∧ " +
			"    card(W) ≤ G ^ ρ ∧ " +
			"    (∀m:prod(num, prod(permutation(complex), prod(real, real))). " +
			"        m ∈ W ⇒ " +
			"        fst(m) ≤ window_far_leaves(x) ∧ " +
			"        fst(snd(m)) ∈ nf_group(E).carrier ∧ " +
			"        &0 < fst(snd(snd(m))) ∧ " +
			"        β ≤ log(snd(snd(snd(m))) / fst(snd(snd(m)))) ∧ " +
			"        log(snd(snd(snd(m))) / fst(snd(snd(m)))) ≤ log(&G) ^ ρ) ∧ " +
			"    nf_split(E, q) ∧ " +
			"    q ∉ F ∧ " +
			"    log(&q) ≤ log(&G) ^ ρ ∧ " +
			"    v ∈ nf_above(E, q) ∧ " +
			"    (∀l:num. " +
			"        l ≤ window_far_leaves(x) ⇒ " +
			"        π(l) ∈ nf_integers(E).carrier ∧ " +
			"        image(E.mul(π(l)), nf_integers(E).carrier) = " +
			"        {z:complex | " +
			"            z ∈ nf_integers(E).carrier ∧ " +
			"            (∀g:permutation(complex). ∀J:prod(real, real). " +
			"                (l, (g, J)) ∈ W ⇒ permutation_map(g, z) ∈ v)} ∧ " +
			"        ((∀g:permutation(complex). ∀J:prod(real, real). (l, (g, J)) ∉ W) ⇒ " +
			"            π(l) = complex_of_real(&1))) ∧ " +
			"    (∀l:num. ∀g:permutation(complex). " +
			"        l ≤ window_far_leaves(x) ∧ (∃J:prod(real, real). (l, (g, J)) ∈ W) ⇒ " +
			"        |real_sum({J:prod(real, real) | (l, (g, J)) ∈ W}, " +
			"                λJ:prod(real, real). log(snd(J) / fst(J))) - " +
			"            log(&q)| ≤ " +
			"        calibration_slack(G) ∧ " +
			"        (∀t:real. ∃J:prod(real, real). ∃n:int. " +
			"            (l, (g, J)) ∈ W ∧ " +
			"            log(window_leaf_share(x, l) * fst(J)) - calibration_slack(G) ≤ " +
			"            t + real_of_int(n) * log(&q) ∧ " +
			"            t + real_of_int(n) * log(&q) ≤ " +
			"            log(window_leaf_share(x, l) * snd(J)) + calibration_slack(G))) ∧ " +
			"    output_test_on(E, calibration_batch(G), N, F, calibration_prefix_top(G), k, φ, u) ⇒ " +
			"    packet_net_cost(C, E, Θ, x, G, δ, μ, N, P, k, φ, u) - &1 / &G ^ A ≤ " +
			"    packet_net_cost(C, E, Θ, x, G, δ, μ, N, Q, k, φ, u)",
	},
		"Compare the costs in a system at the place v at a scale exp(G/2) above the new leaf "+
			"frequencies. Reindex a new leaf by its old letter and its digits, tapped separately at zero, "+
			"and make both shadows over them. A coordinate of the image of a new letter under a touched "+
			"label is a base-q digit plus q times an integer; on the new bands the windows on the multiple "+
			"need only the floor, so the windows read the digit on one representative of each orbit of the "+
			"multiplication by q, and residue saturation supplies the digit tap at the marker top; the "+
			"labels carry v to distinct primes, so the digits are recovered. Subtracting them and pulling "+
			"by the multiplier restores each old window with a loss of top at most exp(−G/2)·log q, and "+
			"expanding the term of the tree by its additivity at each gate shows that the digit taps supply "+
			"a literal tap of the new output less the product of the multipliers times the old one through "+
			"the prefix top; the product is invertible on every target of the test. So the new readings "+
			"with the restored tops supply the old ones with the digit taps, whose cost on fresh factors is "+
			"the added marker capacity up to the slack by the first period condition. Removing one of the "+
			"two shadows at a time is free by the last clause of a shadow frame. Return to scale zero by "+
			"domination for the new list and by the marker cost at the one place for the old list."),
})}

var LevelMultiplierLength = levelMultiplierLengthThm{family.Add(registry.ProofEntry{
	Name: "LevelMultiplierLength",
	Key:  "prop_e7877145454e704c",
	Reading: "For calibrated periods and a filler partition, the multiplier of a whole " +
		"level on a leaf for a symbol s is a positive rational integer A, so every embedding " +
		"sees the same growth. Its logarithm is at most the nominal value, the logarithm of the " +
		"last completion prime plus the mean over the labels of the mark length of s less that " +
		"of the symbol 2, and falls short of it by at most the slack for each group above s.",
	Deps: []registry.EntryLike{
		phase_schedule.FillerMultiplierLength,
		phase_schedule.WindowMarkLengths,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀G:num. ∀R:(num → num). ∀F:set(num). ∀T:filler_table. ∀s l:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"calibrated_periods(𝒲.host, G, F, R)",
			"filler_partition(𝒲, G, R, F, T)",
			"s ≤ 2",
			"l ≤ window_far_leaves(𝒲.offset)",
		},
		Conclusion: "∃A:num. " +
			"    0 < A ∧ " +
			"    level_multiplier(R, T, s, l) = complex_of_real(&A) ∧ " +
			"    «nominal» - &(2 - s) * calibration_slack(G) ≤ log(&A) ∧ " +
			"    log(&A) ≤ «nominal»",
		Abbrev: Abbrev{
			{Name: "nominal", Text: "log(&R(2)) + " +
				"(Σ_{g∈nf_group(𝒲.host).carrier} (window_mark_length(𝒲, s, l, g) - window_mark_length(𝒲, 2, l, g))) / " +
				"&nf_degree(𝒲.host)"},
		},
	},
		"The multiplier is the completion prime R(s) times, for each group i above s, the "+
			"product of the multipliers of the group, which is a positive integer A_i with nominal − "+
			"slack ≤ log A_i ≤ nominal, the nominal value of the group being log R(i) − log R(i − 1) "+
			"plus the mean over the labels of the mark length of i − 1 less that of i. The nominal "+
			"values of the groups above s telescope, with log R(s), to the stated one. The rounding "+
			"of each group is kept: it is at most zero and at least minus the slack, and is not zero."),
})}

var LevelAlphabetWidths = levelAlphabetWidthsThm{family.Add(registry.ProofEntry{
	Name: "LevelAlphabetWidths",
	Key:  "prop_904a7201600b144b",
	Reading: "At every large calibration integer, a packet built from a raw packet of the " +
		"width w through any number of whole levels of a schedule has, on each leaf, with Ω the " +
		"share of the leaf times w plus the total nominal length of its markers there over the " +
		"degree: an alphabet whose logarithmic size over the batch size is the degree times Ω " +
		"up to a fixed power of 1/G; entries of absolute value at most exp(Ω + (log G)⁵) at " +
		"every embedding; and a root mean square whose logarithm is at most Ω plus half the " +
		"logarithm of the root discriminant less half of log(2πe), up to a fixed power of 1/G.",
	Deps: []registry.EntryLike{
		LevelMultiplierLength,
		phase_schedule.FillerPartitionCounts,
		phase_schedule.FillerTilingExact,
		phase_schedule.WindowMarkLengths,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀A:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"nf_real_places(𝒲.host) = ∅",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
		},
		Conclusion: "∃G₀:num. " +
			"∀G p d a₁ a₂ n:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀σ κ:(num → num). " +
			"∀a:num. " +
			"∀B P:tree_packet. " +
			"∀l:num. " +
			"    G₀ ≤ G ∧ " +
			"    digit_frame(𝒲.host, 𝒲.offset, G, F, p, d, a₁, a₂, δ) ∧ " +
			"    calibrated_periods(𝒲.host, G, F ∪ {p}, R) ∧ " +
			"    filler_partition(𝒲, G, R, F ∪ {p}, T) ∧ " +
			"    band_placement(𝒲, G, R, T, Λ, Y) ∧ " +
			"    &4 * &G ≤ Λ ∧ " +
			"    n ≤ G ∧ " +
			"    tree_packet_on(𝒲.host, 𝒲.offset, G, B) ∧ " +
			"    packet_raw(𝒲.host, 𝒲.offset, G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, n), μ, B) ∧ " +
			"    a ≤ G ∧ " +
			"    (∀i:num. 1 ≤ i ∧ i ≤ a ⇒ σ(i) ≤ 2 ∧ 1 ≤ κ(i) ∧ κ(i) ≤ G ^ 2) ∧ " +
			"    packet_built(𝒲, G, R, T, Y, σ, κ, a, B, P) ∧ " +
			"    tree_packet_on(𝒲.host, 𝒲.offset, G, P) ∧ " +
			"    l ≤ window_far_leaves(𝒲.offset) ⇒ " +
			"    |log(&card(P.letters(l))) / &calibration_batch(G) - " +
			"        &nf_degree(𝒲.host) * " +
			"        (window_leaf_share(𝒲.offset, l) * " +
			"            raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, n)) + " +
			"            packet_length(P, l) / &nf_degree(𝒲.host))| ≤ " +
			"    &1 / &G ^ A ∧ " +
			"    (∀e i:num. ∀u:(complex → complex). " +
			"        e ∈ P.letters(l) ∧ i < calibration_batch(G) ∧ u ∈ nf_embeddings(𝒲.host) ⇒ " +
			"        |u(P.decode(l, e, i))| ≤ " +
			"        exp(window_leaf_share(𝒲.offset, l) * " +
			"            raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, n)) + " +
			"            packet_length(P, l) / &nf_degree(𝒲.host) + " +
			"            log(&G) ^ 5)) ∧ " +
			"    log(alphabet_rms(𝒲.host, calibration_batch(G), image(P.decode(l), P.letters(l)))) ≤ " +
			"    window_leaf_share(𝒲.offset, l) * " +
			"    raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, n)) + " +
			"    packet_length(P, l) / &nf_degree(𝒲.host) + " +
			"    log(nf_discriminant(𝒲.host)) / (&2 * &nf_degree(𝒲.host)) - " +
			"    log(&2 * π * exp(&1)) / &2 + " +
			"    &1 / &G ^ A",
	},
		"Each step multiplies the number of letters of a leaf by the index of its multiplier to the "+
			"batch size, and over a whole level these indices multiply to the level multiplier, a rational "+
			"integer, to the degree; its logarithm is the nominal length added on the leaf over the degree "+
			"up to the slack for each group, and there are at most G levels. The raw alphabet gives the "+
			"starting size. A letter of the leaf is the product Π of the level multipliers times a raw "+
			"letter plus a sum of digit vectors scaled by later multipliers, of logarithmic size at most a "+
			"multiple of G times a power of log G, which is small against the width; so the bound on the "+
			"entries is the raw one moved by log Π. The uniform law on the alphabet projects to the uniform "+
			"law on the raw alphabet, and the triangle inequality gives the root mean square of the raw "+
			"alphabet times Π plus a term that is negligible against exp of the share times the width."),
})}

var PacketLevelComparison = packetLevelComparisonThm{family.Add(registry.ProofEntry{
	Name: "PacketLevelComparison",
	Key:  "prop_74fa9265ab402e8b",
	Reading: "At every large calibration integer, take a collection of packets built " +
		"from packets without markers through the same number of levels of a schedule, with " +
		"one symbol and one candidate at the last level and any earlier histories. For every " +
		"output test its net cost is at least that of the collection truncated by the last " +
		"level, less a fixed power of 1/G, uniformly in the test and in the number of packets.",
	Deps: []registry.EntryLike{
		PacketStepComparison,
		LevelMultiplierLength,
		phase_schedule.FillerPartitionCounts,
		phase_schedule.FillerTilingExact,
		phase_schedule.CompletionStepCoversPeriod,
		phase_schedule.OldMarkerFrequencyGap,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀ρ A:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀N:num. " +
			"∀P Q:(num → tree_packet). " +
			"∀a s r:num. " +
			"∀k:num. " +
			"∀φ:(num → (num → num → complex) → num). " +
			"∀u:(num → real). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    calibrated_periods(𝒲.host, G, F, R) ∧ " +
			"    filler_partition(𝒲, G, R, F, T) ∧ " +
			"    band_placement(𝒲, G, R, T, Λ, Y) ∧ " +
			"    &4 * &G ≤ Λ ∧ " +
			"    0 < N ∧ " +
			"    a < G ∧ " +
			"    s ≤ 2 ∧ " +
			"    1 ≤ r ∧ " +
			"    r ≤ G ^ 2 ∧ " +
			"    (∀α:num. " +
			"        α < N ⇒ " +
			"        tree_packet_on(𝒲.host, 𝒲.offset, G, P(α)) ∧ " +
			"        tree_packet_on(𝒲.host, 𝒲.offset, G, Q(α)) ∧ " +
			"        packet_level(𝒲, G, R, T, Y, suc(a), s, r, P(α), Q(α)) ∧ " +
			"        (∃σ κ:(num → num). ∃B:tree_packet. " +
			"            tree_packet_on(𝒲.host, 𝒲.offset, G, B) ∧ " +
			"            packet_markers(B) = 0 ∧ " +
			"            (∀l e i:num. ∀w:(complex → complex). " +
			"                l ≤ window_far_leaves(𝒲.offset) ∧ " +
			"                e ∈ packet_letters(B, l) ∧ " +
			"                i < calibration_batch(G) ∧ " +
			"                w ∈ nf_embeddings(𝒲.host) ⇒ " +
			"                |w(packet_decode(B, l, e, i))| ≤ exp(&G ^ ρ)) ∧ " +
			"            (∀i:num. 1 ≤ i ∧ i ≤ a ⇒ σ(i) ≤ 2 ∧ 1 ≤ κ(i) ∧ κ(i) ≤ G ^ 2) ∧ " +
			"            packet_built(𝒲, G, R, T, Y, σ, κ, a, B, P(α)))) ∧ " +
			"    output_test_on(𝒲.host, calibration_batch(G), N, F, calibration_prefix_top(G), k, φ, u) ⇒ " +
			"    packet_net_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, N, P, k, φ, u) - &1 / &G ^ A ≤ " +
			"    packet_net_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, N, Q, k, φ, u)",
	},
		"The last level adds the same steps to every packet, at most a multiple of (log G)⁸ of "+
			"them. Each is a step of the comparison of one step: a filler step has one prime of "+
			"the table, completely split and outside F, its fillers are within the slack of the "+
			"logarithm of the prime and each covers the circle of that length, and its multipliers "+
			"generate the products of primes the table names; the completion step has the prime of "+
			"the symbol for multiplier on every leaf, the mark and the fillers of the groups up to "+
			"the symbol tile its period exactly, and the placement puts them within a tenth of the "+
			"slack of the tiling. The gaps of the placement, at least 4G, leave a factor exp(G) "+
			"between the leaf frequencies of a step and those of everything placed before it. The "+
			"entries of the letters stay of polynomial logarithmic size at every intermediate "+
			"stage, the multipliers and digits being of polylogarithmic size. Sum the inequalities."),
})}

var OutputDigitLattice = outputDigitLatticeThm{family.Add(registry.ProofEntry{
	Name: "OutputDigitLattice",
	Key:  "prop_3e531e20dcd0d61f",
	Reading: "For a digit frame at a calibration integer G ≥ 2 and a width index up to G, " +
		"the vectors of a batch of integers with all the digits of the output zero form a " +
		"lattice whose classes number the exponential of the batch size times the degree times " +
		"the width; and every entry of a vector of the lattice is a multiple of the prefix " +
		"modulus of every level up to G⁹⁹, so the digits of an output determine its prefixes.",
	Deps: []registry.EntryLike{
		valuation_tilt.UnramifiedPowerQuotient,
		nat_congruence.ChineseRemainder,
		number_field_places.PrimeDegreeSum,
		number_field_places.ResidueField,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀x:real. ∀G:num. ∀F:set(num). ∀p d a₁ a₂ n:num. ∀δ:complex.",
		Hypotheses: []string{
			"nf_galois(E)",
			"2 ≤ G",
			"digit_frame(E, x, G, F, p, d, a₁, a₂, δ)",
			"n ≤ G",
		},
		Conclusion: "(∀A:set(num → complex). " +
			"    finite(A) ∧ " +
			"    A ⊆ batch_vectors(E, calibration_batch(G)) ∧ " +
			"    (∀v w:(num → complex). v ∈ A ∧ w ∈ A ∧ (λi:num. v(i) - w(i)) ∈ «lattice» ⇒ v = w) ∧ " +
			"    (∀y:(num → complex). " +
			"        y ∈ batch_vectors(E, calibration_batch(G)) ⇒ " +
			"        ∃v:(num → complex). v ∈ A ∧ (λi:num. v(i) - y(i)) ∈ «lattice») ⇒ " +
			"    log(&card(A)) = " +
			"    &calibration_batch(G) * " +
			"    &nf_degree(E) * " +
			"    raw_width(G, p, d, raw_modulus(x, F, p, a₁, a₂, n))) ∧ " +
			"(∀v:(num → complex). ∀L i:num. " +
			"    v ∈ «lattice» ∧ L ≤ G ^ 99 ∧ i < calibration_batch(G) ⇒ " +
			"    ∃q:complex. q ∈ nf_integers(E).carrier ∧ v(i) = complex_of_real(&prefix_modulus(F, L)) * q)",
		Abbrev: Abbrev{
			{Name: "lattice", Text: "digit_lattice(E, " +
				"    calibration_batch(G), " +
				"    raw_digits(E, G, p, d, raw_modulus(x, F, p, a₁, a₂, n)))"},
		},
	},
		"At a prime P above the auxiliary prime or above F the batch ring is a discrete "+
			"valuation ring with the variable for uniformizer and the residue field of P, so the "+
			"first K digits are a quotient of N(P)^K elements, and the Chinese remainder theorem "+
			"makes the reduction to all the digits surjective. Summing K · log N(P) over the "+
			"primes, with the local degrees of a rational prime adding up to the degree, gives "+
			"the batch size times the degree times the width. At a prime above F the number of "+
			"digits is the batch size times the order of the modulus of the low digits, at least "+
			"the batch size times a₂ times the order of the product of F, and a₂ is at least G⁹⁹."),
})}

var MultidegreeBlockActionCompensated = multidegreeBlockActionCompensatedThm{family.Add(registry.ProofEntry{
	Name: "MultidegreeBlockActionCompensated",
	Key:  "prop_4e189e55f3b467eb",
	Reading: "In a window system take n copies of N fresh inputs with their queries from " +
		"the origin on s lines of distinct depths, project to a total degree for each input and " +
		"line, cut above the degrees and add the rear taps at a radius. At the depth of each " +
		"line the labels that carry a nonzero coefficient are in bijection with the tuples, " +
		"over the inputs, of weak compositions of the degrees. Integral changes of the n copies " +
		"of each input, the same on every line, act there by the product over the inputs of " +
		"their actions on monomials: an isometry at every line, and the action at any set of " +
		"selected lines is compensated, in both directions, by integral maps at the other sites.",
	Deps: []registry.EntryLike{
		window_penalty.MonomialActionSpan,
		tensor_window.WindowSystemLimit,
		tensor_window.WindowResidueRing,
		power_query.PowerQueryLinearChange,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:(num → prod(real, real)). " +
			"∀u:(num → num → D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀σ:(num → num → real). " +
			"∀t:(num → real). " +
			"∀N s:num.",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"∀a:num. a < N ⇒ fst(I(a)) < snd(I(a))",
			"∀j:num. j < s ⇒ &0 < t(j)",
			"∀j₁ j₂:num. j₁ < j₂ ∧ j₂ < s ⇒ t(j₁) ≠ t(j₂)",
			"∀a j:num. a < N ∧ j < s ⇒ &0 < σ(a, j) ∧ window_multiplier(S, u(a, j), σ(a, j))",
		},
		Conclusion: "{i:D | " +
			"    ∀n l:num. ∀m:(num → num → num). ∀r:real. " +
			"        0 < n ∧ (∀a j:num. a < N ∧ j < s ⇒ m(a, j) < l) ∧ (∀j:num. j < s ⇒ t(j) < r) ⇒ " +
			"        ∃Q:((num → real) → set(num → num)). ∃ψ:((num → real) → (num → num) → num → num → num). " +
			"            (∀j:num. " +
			"                j < s ⇒ " +
			"                finite(Q(depth_site(t(j)))) ∧ " +
			"                Q(depth_site(t(j))) ⊆ «cut»(i, n, m, l, r).labels(depth_site(t(j))) ∧ " +
			"                injective_on(Q(depth_site(t(j))), ψ(depth_site(t(j)))) ∧ " +
			"                image(ψ(depth_site(t(j))), Q(depth_site(t(j)))) = " +
			"                indexed_functions({a:num | a < N}, " +
			"                    λa:num. λc:num. 0, " +
			"                    λa:num. weak_compositions(n, m(a, j)))) ∧ " +
			"            (∀y:((num → real) → num → num). ∀j:num. " +
			"                «cut»(i, n, m, l, r).coeff(y) ≠ window_field(S, i).zero ∧ j < s ⇒ " +
			"                y(depth_site(t(j))) ∈ Q(depth_site(t(j)))) ∧ " +
			"            (∀g:(num → num → num → set(prod((num → num) → complex, (num → num) → complex))). " +
			"                (∀a:num. " +
			"                    a < N ⇒ " +
			"                    g(a) ∈ " +
			"                    integral_changes(S.base(i), " +
			"                        tensor_valuation_ring(S.base(i), " +
			"                            fst(S.point(i)) ∩ S.base(i).carrier).carrier, " +
			"                        S.variables(i), " +
			"                        n)) ⇒ " +
			"                (∀j:num. " +
			"                    j < s ⇒ " +
			"                    valued_isometry(window_field(S, i), " +
			"                        window_valuation(S, i), " +
			"                        Q(depth_site(t(j))), " +
			"                        «action»(i, n, ψ, g, depth_site(t(j))))) ∧ " +
			"                (∀L:set(num). " +
			"                    L ⊆ {j:num | j < s} ⇒ " +
			"                    site_compensated(window_field(S, i), " +
			"                        window_valuation(S, i), " +
			"                        «sites»(r) ∖ «selected»(L), " +
			"                        site_act(field_ring(window_field(S, i)), " +
			"                            «selected»(L), " +
			"                            Q, " +
			"                            «action»(i, n, ψ, g), " +
			"                            «cut»(i, n, m, l, r)), " +
			"                        «cut»(i, n, m, l, r)) ∧ " +
			"                    site_compensated(window_field(S, i), " +
			"                        window_valuation(S, i), " +
			"                        «sites»(r) ∖ «selected»(L), " +
			"                        «cut»(i, n, m, l, r), " +
			"                        site_act(field_ring(window_field(S, i)), " +
			"                            «selected»(L), " +
			"                            Q, " +
			"                            «action»(i, n, ψ, g), " +
			"                            «cut»(i, n, m, l, r)))))} ∈ " +
			"S.filter",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λi:D. λn:num. λm:(num → num → num). λl:num. λr:real. " +
				"    cone_backed(window_field(S, i), " +
				"        cone_truncate(window_field(S, i), " +
				"            l, " +
				"            multidegree_block(window_field(S, i), " +
				"                cone_copies(window_field(S, i), " +
				"                    fresh_queries(window_field(S, i), " +
				"                        window_group(S, i), " +
				"                        I, " +
				"                        S.lift(i), " +
				"                        λb:num. λk:num. u(b, k, i), " +
				"                        S.modulus(i), " +
				"                        t, " +
				"                        N, " +
				"                        s), " +
				"                    n), " +
				"                λq:num. {c * (N + 3 * (N * s)) + N + 3 * q + 1 | c:num | c < n}, " +
				"                λq:num. m(div(q, s), rem(q, s)), " +
				"                N * s)), " +
				"        r)"},
			{Name: "sites", Text: "λr:real. " +
				"    {depth_site(&0)} ∪ " +
				"    {depth_site(t(j)) | j:num | j < s} ∪ " +
				"    {v:num → real | ∃a:num. a < N ∧ v ∈ sector_rear_points(I(a), r)}"},
			{Name: "selected", Text: "λL:set(num). {depth_site(t(j)) | j:num | j ∈ L}"},
			{Name: "action", Text: "λi:D. " +
				"λn:num. " +
				"λψ:((num → real) → (num → num) → num → num → num). " +
				"λg:(num → num → num → set(prod((num → num) → complex, (num → num) → complex))). " +
				"λv:(num → real). " +
				"λα:(num → num). " +
				"λγ:(num → num). " +
				"    module_sum(window_field(S, i).mul, " +
				"        window_field(S, i).one, " +
				"        {a:num | a < N}, " +
				"        λa:num. monomial_action(window_field(S, i), n, g(a), ψ(v, α, a), ψ(v, γ, a)))"},
		},
	},
		"The power legs of a line sit together at its depth, apart from the origin, from the other "+
			"depths and from the rear points on the square, and a label there with a nonzero coefficient "+
			"packs, for each input, n power indices whose sum is the degree of that input on the line, "+
			"below the level of the cut. The change g_a of an input reduces to an invertible matrix over "+
			"the ring of the index, so x ↦ g_a · x permutes the assignments of its n copies, for all the "+
			"inputs at once. Acting at every line by the product over the inputs of the actions on "+
			"monomials changes the arguments of the powers of the input a to its multiplier times g_a "+
			"applied to the lifts plus the modulus times the error variables. At the origin substitute, for "+
			"the error variables of each input on each line, g_a⁻¹ applied to them plus the lifts of g_a · "+
			"x less g_a applied to the lifts of x, over the modulus: an integral substitution, determined "+
			"by the taps there, that keeps each total error degree at most the degree and so stays below "+
			"the cut. Rename the taps at the origin and at the rear points, each of which records all the "+
			"copies of every input it records. The result is the block again, reindexed. So the action at "+
			"the selected lines, followed by the action at the other lines, an integral map there, and by "+
			"these maps, gives back the block; the changes g_a⁻¹ give the other direction, the maps "+
			"commuting with the action. Each factor is an isometry by MonomialActionSpan, with the root of "+
			"order one, and the bijection carries the product of the inverses to the inverse of the product."),
})}

var MonomialActionProductSpan = monomialActionProductSpanThm{family.Add(registry.ProofEntry{
	Name: "MonomialActionProductSpan",
	Key:  "prop_ee45f4f4d703ed08",
	Reading: "At a price system above p, over a number field that contains a root of p of order " +
		"e, index the labels of a finite set by the tuples, over N inputs, of weak compositions into " +
		"n parts of a degree for each input. The integral changes of the n variables of each input, " +
		"chosen independently, act on these labels by the product of their actions on monomials, and " +
		"every matrix unit is a linear combination of these actions with coefficients of scalar value " +
		"at most the sum over the inputs of the bound for one input on the monomials of its degree.",
	Deps: []registry.EntryLike{
		window_penalty.MonomialActionSpan,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num.",
		Hypotheses: []string{
			"nat_prime(p)",
		},
		Conclusion: "∃B:real. " +
			"    &0 < B ∧ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀t:real. " +
			"    ∀z:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"    ∀E:field_ops(complex). " +
			"    ∀d:num. " +
			"    ∀w:(num → real). " +
			"    ∀e:num. " +
			"    ∀π:complex. " +
			"    ∀n N:num. " +
			"    ∀m:(num → num). " +
			"    ∀Q:set(num → num). " +
			"    ∀ψ:((num → num) → num → num → num). " +
			"        adelic_comparison(H) ∧ " +
			"        &0 < t ∧ " +
			"        z ∈ price_system(H, t, p) ∧ " +
			"        nf_host(E) ∧ " +
			"        0 < e ∧ " +
			"        π ∈ E.carrier ∧ " +
			"        monoid_pow(complex_mul, complex_of_real(&1), π, e) = complex_of_real(&p) ∧ " +
			"        0 < n ∧ " +
			"        finite(Q) ∧ " +
			"        injective_on(Q, ψ) ∧ " +
			"        image(ψ, Q) = " +
			"        indexed_functions({a:num | a < N}, " +
			"            λa:num. λc:num. 0, " +
			"            λa:num. weak_compositions(n, m(a))) ⇒ " +
			"        matrix_unit_span(multivariate_rational_field(E, d), " +
			"            gauss_valuation(E, d, snd(z), w), " +
			"            Q, " +
			"            {(λα:(num → num). λγ:(num → num). " +
			"                    module_sum(multivariate_rational_field(E, d).mul, " +
			"                        multivariate_rational_field(E, d).one, " +
			"                        {a:num | a < N}, " +
			"                        λa:num. " +
			"                            monomial_action(multivariate_rational_field(E, d), " +
			"                                n, " +
			"                                g(a), " +
			"                                ψ(α, a), " +
			"                                ψ(γ, a)))) | " +
			"                g:(num → num → num → set(prod((num → num) → complex, (num → num) → complex))) | " +
			"                ∀a:num. " +
			"                    a < N ⇒ " +
			"                    g(a) ∈ " +
			"                    integral_changes(E, " +
			"                        tensor_valuation_ring(E, fst(z) ∩ E.carrier).carrier, " +
			"                        d, " +
			"                        n)}, " +
			"            B * (t * log(&p)) * (Σ_{a<N} (&n * (&1 + log(&1 + &m(a) / &n)) + &m(a) / &e))))",
	},
		"Take the constant of MonomialActionSpan. For labels α and γ, write the matrix unit of each "+
			"input a at its compositions ψ(α, a) and ψ(γ, a) as a combination of actions of integral "+
			"changes, and choose one change for each action. Expanding the product over the inputs gives "+
			"a combination of the product actions of the tuples of chosen changes whose coefficients are "+
			"the products of the coefficients of the factors, of value at most the sum of the bounds; "+
			"group the tuples that give one action, the value being ultrametric. The product of the "+
			"matrix units is the matrix unit at α and γ, ψ being injective on the labels and every tuple "+
			"of compositions being the image of a label. With no input the unit is the one action."),
})}

var MultidegreeBlockNearValue = multidegreeBlockNearValueThm{family.Add(registry.ProofEntry{
	Name: "MultidegreeBlockNearValue",
	Key:  "prop_5b696febc65d7b47",
	Reading: "Take n copies of N fresh inputs with their queries from the origin on s lines, " +
		"and keep a total degree for each input and line on its n power legs. The block of every " +
		"choice of degrees is a context whose value at a radius is at most n times that of one " +
		"copy, and at a fixed radius, for every large n, the block of some choice of degrees " +
		"keeps n times the value of one copy up to an error that is small for each copy.",
	Deps: []registry.EntryLike{
		power_query.PowerQueryProbe,
		cone_value.ConeValueProduct,
		cone_value.ConeValueRestriction,
		cone_value.ConeTruncationLevels,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:(num → prod(real, real)). " +
			"∀τ:(num → A). " +
			"∀u:(num → num → A). " +
			"∀η:A. " +
			"∀t:(num → real). " +
			"∀N s:num. " +
			"∀r e:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"∀a:num. a < N ⇒ fst(I(a)) < snd(I(a))",
			"∀a j:num. a < N ∧ j < s ⇒ u(a, j) ∈ K.carrier ∧ u(a, j) ≠ K.zero ∧ ν(u(a, j)) < &0",
			"power_lift_on(K, ν, X, η, τ)",
			"&0 < r",
			"&0 < e",
		},
		Conclusion: "(∀n:num. ∀m:(num → num → num). " +
			"    0 < n ⇒ " +
			"    cone_context_on(K, ν, «block»(n, m)) ∧ " +
			"    cone_rear_value(K, p, «block»(n, m), r) ≤ &n * cone_rear_value(K, p, «queries», r)) ∧ " +
			"(∃n₀:num. ∀n:num. " +
			"    n₀ ≤ n ⇒ " +
			"    ∃m:(num → num → num). " +
			"        &n * (cone_rear_value(K, p, «queries», r) - e) ≤ cone_rear_value(K, p, «block»(n, m), r))",
		Abbrev: Abbrev{
			{Name: "queries", Text: "fresh_queries(K, X, I, τ, u, η, t, N, s)"},
			{Name: "block", Text: "λn:num. λm:(num → num → num). " +
				"    multidegree_block(K, " +
				"        cone_copies(K, «queries», n), " +
				"        λq:num. {c * (N + 3 * (N * s)) + N + 3 * q + 1 | c:num | c < n}, " +
				"        λq:num. m(div(q, s), rem(q, s)), " +
				"        N * s)"},
		},
	},
		"In the first copy take, for every input and line, the entry of its query at the power index "+
			"and the coefficient index both equal to the degree, and in the other copies the entries (0, "+
			"0): their product is a nonzero entry of the block at every assignment, and the taps and the "+
			"decay are those of the copies. A block is a coordinate projection of the copies, whose "+
			"value at a radius is n times that of one copy. For the last claim cut the context at a "+
			"level D that keeps its value at the radius up to a third of e. The n-th power of the cut is "+
			"the sum of its blocks over at most (n · D + 1) to the N · s choices of degrees, so by the "+
			"law of the soft maximum one of them has the value of the power up to the width of the sites "+
			"times N · s · log(n · D + 1), and the full block of those degrees dominates it."),
})}

var MultidegreeBlockDensity = multidegreeBlockDensityThm{family.Add(registry.ProofEntry{
	Name: "MultidegreeBlockDensity",
	Key:  "prop_21705cb524f626dc",
	Reading: "In a local limit system take n copies of N fresh inputs with their queries from the " +
		"origin on s lines of distinct positive depths, each at a positive score. The blocks that keep " +
		"nearly n times the value of one copy have, for every input and line, a total degree per copy " +
		"near the degree density of that line for that input: the negative of the derivative, in the " +
		"score of the line, of the capacity of the join of the queries of the input, the integral of the " +
		"inverse radius over the momenta of its sector at which that line is the highest and positive. " +
		"The closeness holds at all large radii on a large set of indices, for every number of copies.",
	Deps: []registry.EntryLike{
		MultidegreeBlockNearValue,
		momentum_profile.QueryBoseLaw,
		momentum_profile.VerticalExpressionCapacity,
		momentum_profile.CapacityMeasureDensity,
		tensor_window.WindowSystemLimit,
		tensor_window.WindowQueryProbe,
		cone_value.ConeValueProduct,
		cone_value.ConeValueLimit,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t₀:real. " +
			"∀S:window_system(D). " +
			"∀I:(num → prod(real, real)). " +
			"∀u:(num → num → D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀σ:(num → num → real). " +
			"∀t:(num → real). " +
			"∀N s:num. " +
			"∀e:real.",
		Hypotheses: []string{
			"local_limit_system(H, p, t₀, S)",
			"∀a:num. a < N ⇒ fst(I(a)) < snd(I(a))",
			"∀j:num. j < s ⇒ &0 < t(j)",
			"∀j₁ j₂:num. j₁ < j₂ ∧ j₂ < s ⇒ t(j₁) ≠ t(j₂)",
			"∀a j:num. a < N ∧ j < s ⇒ &0 < σ(a, j) ∧ window_multiplier(S, u(a, j), σ(a, j))",
			"&0 < e",
		},
		Conclusion: "∃δ:real. " +
			"    &0 < δ ∧ " +
			"    {i:D | " +
			"        ∃r₀:real. ∀r:real. ∀n:num. ∀m:(num → num → num). " +
			"            r₀ ≤ r ∧ " +
			"            0 < n ∧ " +
			"            &n * " +
			"            (cone_rear_value(window_field(S, i), window_price(S, i), «queries»(i), r) - δ) ≤ " +
			"            cone_rear_value(window_field(S, i), " +
			"                window_price(S, i), " +
			"                multidegree_block(window_field(S, i), " +
			"                    cone_copies(window_field(S, i), «queries»(i), n), " +
			"                    λq:num. {c * (N + 3 * (N * s)) + N + 3 * q + 1 | c:num | c < n}, " +
			"                    λq:num. m(div(q, s), rem(q, s)), " +
			"                    N * s), " +
			"                r) ⇒ " +
			"            (∀a j:num. " +
			"                a < N ∧ j < s ⇒ " +
			"                «density»(a, j) - e ≤ &m(a, j) / &n ∧ &m(a, j) / &n ≤ «density»(a, j) + e)} ∈ " +
			"    S.filter",
		Abbrev: Abbrev{
			{Name: "queries", Text: "λi:D. " +
				"    fresh_queries(window_field(S, i), " +
				"        window_group(S, i), " +
				"        I, " +
				"        S.lift(i), " +
				"        λb:num. λk:num. u(b, k, i), " +
				"        S.modulus(i), " +
				"        t, " +
				"        N, " +
				"        s)"},
			{Name: "density", Text: "λa:num. λj:num. " +
				"    capacity_integral(I(a), " +
				"        λξ:(num → real). " +
				"            COND(σ(a, j) < t(j) * ξ(1) ∧ " +
				"                (∀k:num. k < s ∧ k ≠ j ⇒ t(k) * ξ(1) - σ(a, k) < t(j) * ξ(1) - σ(a, j)), " +
				"                &1 / ξ(1), " +
				"                &0))"},
		},
	},
		"Change the score of one line of one input by τ, multiplying its multiplier by a scalar of "+
			"valuation τ. Every entry of a block is multiplied by that scalar to the degree of the line "+
			"and input, so its value changes by exactly −τ times that degree, while it stays at most n "+
			"times the value of the changed context. Hence the value of the changed context less that of "+
			"the context is at least −τ · m(a, j) / n less δ for each copy. The inputs are independent, so "+
			"only the input a changes; as the radius grows its value becomes the capacity of the join of "+
			"its queries, the integral of the greatest of their profiles, up to seed values that vanish "+
			"along the ultrafilter. Taking τ of both signs bounds m(a, j) / n between two difference "+
			"quotients of that capacity, which tend to the density: the lines cross at single radii, which "+
			"the capacity measure does not charge. Take δ for the finitely many pairs at once."),
})}

var ConvolutionWindowIncrement = convolutionWindowIncrementThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionWindowIncrement",
	Key:  "prop_f5ae73af0ee6bbba",
	Reading: "In a rescaled limit system of a positive scale take 2k independent fresh ring " +
		"inputs with only their taps at zero, k on the sector at the slope −η and k on the " +
		"sector at the slope η, and read on every coefficient of the product of the two " +
		"polynomials the window of height h on the middle sector and the radii between l and u, " +
		"with the floor zero elsewhere. The joint cost of the 2k − 1 readings is at least twice " +
		"the mass of an input sector times h · log(u / l) times the mean of the lesser of two " +
		"independent sums of k exponentials of mean one, which is k · (1 − binomial(2k, k) / 4ᵏ).",
	Deps: []registry.EntryLike{
		MultidegreeBlockActionCompensated,
		MonomialActionProductSpan,
		MultidegreeBlockNearValue,
		MultidegreeBlockDensity,
		window_penalty.SiteDeterminantBound,
		window_penalty.QueryDegreeDensityLimit,
		window_penalty.CompositionFirstPartTail,
		window_penalty.CompositionMeanGeometric,
		window_penalty.GeometricMeanExponential,
		window_supply.WindowProductSupply,
		momentum_profile.WindowRectangleCapacity,
		momentum_profile.QueryInterpolation,
		momentum_profile.QueryProduct,
		term_circuit.TermValueConvex,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀κ:real. " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀η h l u:real. " +
			"∀k:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"&0 < κ",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"&0 < η",
			"η < &1",
			"&0 < h",
			"&0 < l",
			"l < u",
			"0 < k",
		},
		Conclusion: "ultra_below(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        &2 * " +
			"        sector_width((-η - η ^ 2 / &2, -η + η ^ 2 / &2), {depth_site(&1)}) * " +
			"        h * " +
			"        log(u / l) * " +
			"        (&k * (&1 - &binomial(2 * k, k) / &4 ^ k)), " +
			"    λz:prod(num, D). " +
			"        probe_list_cost(window_field(rescaled_system(V, Z), z), " +
			"            window_price(rescaled_system(V, Z), z), " +
			"            fresh_context(window_field(rescaled_system(V, Z), z), " +
			"                2 * k, " +
			"                λi:num. rescaled_system(V, Z).ring(z).carrier, " +
			"                λi:num. " +
			"                    COND(i < k, " +
			"                        (-η - η ^ 2 / &2, -η + η ^ 2 / &2), " +
			"                        (η - η ^ 2 / &2, η + η ^ 2 / &2))), " +
			"            λm:num. " +
			"                window_probe(Z, " +
			"                    (-η - η ^ 2 / &2, η + η ^ 2 / &2), " +
			"                    &0, " +
			"                    window_rectangle(&0, " +
			"                        h, " +
			"                        {ξ:num → real | " +
			"                            ξ ∈ momentum_cone(root_sector(η)) ∧ l < ξ(1) ∧ ξ(1) < u}), " +
			"                    z), " +
			"            λm:num. λy:(num → num). " +
			"                module_sum(rescaled_system(V, Z).ring(z).add, " +
			"                    rescaled_system(V, Z).ring(z).zero, " +
			"                    {i:num | i < k ∧ i ≤ m ∧ m - i < k}, " +
			"                    λi:num. rescaled_system(V, Z).ring(z).mul(y(i), y(k + (m - i)))), " +
			"            2 * k - 1))",
	},
		"Compare the windows with queries. Attach to every input the profile of half a convex "+
			"piecewise linear energy at twice the radius; by the product rule the inputs then supply the "+
			"energy itself on every coefficient, the joint increment of the window raised by that energy "+
			"is convex in its multiple, bounded above, hence nonincreasing, and the raised window supplies "+
			"on each coefficient the queries of the lines of the energy with their scores lowered by the "+
			"window height times the radius. For the gain of the lowered queries: a monomial in the inputs "+
			"of degrees a and b in the two groups is an integral combination of products of min(a, b) less "+
			"a constant of the coefficients of the product, the constant depending on k alone, since every "+
			"product of an input of each group is nilpotent modulo those coefficients; so integral maps "+
			"carry the tensor with the output queries to the tensor of the input queries rescaled "+
			"diagonally, each extracted coefficient giving the full decrease of score. Project copies of "+
			"the input tensor to fixed total degrees, apply the determinant bound with the compensation of "+
			"the linear changes of the copies of each input on the other legs, and average over the "+
			"monomials: the degrees of the inputs are independent geometric variables whose means over the "+
			"rescaling index tend to twice the mass times the difference of the reciprocals of the ends of "+
			"a line, so their sums on each side tend to sums of exponentials and the minimum is taken "+
			"after summing. Refine the mesh and remove the angular margin."),
})}

var ConvolutionFieldSaturation = convolutionFieldSaturationThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionFieldSaturation",
	Key:  "prop_cbe4da8da4428ae5",
	Reading: "Take two independent fresh vectors of n coefficients of a finite field, on the sectors " +
		"at the slopes −η and η, with only their taps at zero, and the coefficients of the product of " +
		"the two polynomials. Under a zero-scale cost, tapping that vector at the height h across the " +
		"middle sector costs, over the taps of the inputs, at least h times the logarithm of the size of " +
		"the field less log((1 + η) / (1 − η)), times the mass of an input sector, times 2n − √(2n).",
	Deps: []registry.EntryLike{
		ConvolutionWindowIncrement,
		window_product_formula.WindowTapEquality,
		window_supply.WindowDescent,
		window_supply.FieldProbeReading,
		window_supply.TeichmullerLiftTapped,
		window_supply.ResidueLabelCapacity,
		window_supply.WindowProductSupply,
		probe_lattice.ProbeDecoupling,
		probe_limit.ProbeMaskTapped,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀F:field_ops(num). " +
			"∀n:num. " +
			"∀X:group_ops(num). " +
			"∀χ ψ:(num → num → num). " +
			"∀T:window_test. " +
			"∀η h:real.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"field_on(F)",
			"finite(F.carrier)",
			"0 < n",
			"&0 < η",
			"η < &1",
			"&0 < h",
			"window_test_on(K, Θ, T)",
			"T.arity = 2",
			"T.sector(0) = (-η - η ^ 2 / &2, -η + η ^ 2 / &2)",
			"T.sector(1) = (η - η ^ 2 / &2, η + η ^ 2 / &2)",
			"vector_coding(F, n, X, χ)",
			"T.alphabet(0) = X.carrier",
			"T.alphabet(1) = X.carrier",
			"T.legs = 3",
			"T.tapped(0) = (λy:(num → num). y(0))",
			"T.tapped(1) = (λy:(num → num). y(1))",
			"∀j:num. j < 3 ⇒ T.site(j) = (λi:num. &0)",
			"T.masks = 1",
			"T.windows = 0",
			"T.mask_leg(0) = 2",
			"T.mask_type(0) = (-η - η ^ 2 / &2, η + η ^ 2 / &2)",
			"T.mask_across(0) = root_sector(η)",
			"T.mask_top(0) = h",
			"vector_coding(F, 2 * n, T.mask_group(0), ψ)",
			"∀y:(num → num). " +
				"    y ∈ cone_assignments(window_test_body(K, T)) ⇒ " +
				"    T.tapped(2, y) ∈ T.mask_group(0).carrier ∧ " +
				"    ψ(T.tapped(2, y)) = field_convolution(F, n, χ(y(0)), χ(y(1)))",
		},
		Conclusion: "h * " +
			"(log(&card(F.carrier)) - log((&1 + η) / (&1 - η))) * " +
			"sector_width((-η - η ^ 2 / &2, -η + η ^ 2 / &2), {depth_site(&1)}) * " +
			"(&2 * &n - real_sqrt(&2 * &n)) ≤ " +
			"C(T) - C(window_test_move(T, T.site, λj:num. &0, T.top))",
	},
		"The test has no window, so its value is the same at a place above the characteristic of "+
			"the field at any positive scale. Choose a band of radii of logarithmic length the "+
			"logarithm of the size of the field less log((1 + η) / (1 − η)), so that the radii it "+
			"allots to an input fill one period of the dilation by the size of the field, and so low "+
			"that the output windows of height h on it descend modulo the characteristic. Compare fresh "+
			"ring inputs with fresh Teichmüller lifts of field elements: with the windows of height h "+
			"over the least share read on the differences of corresponding inputs, the two lists of "+
			"output windows supply each other, and the difference readings cost their full capacities "+
			"in either order, by freshness, by the capacity of a fresh label and by decoupling; so the "+
			"two joint increments are equal. On the lifts the windows descend to the coefficients of "+
			"the product over the field, each bounded by the tap at h across the middle sector, and the "+
			"mask of the vector supplies them all. The joint increment of the windows on ring inputs is "+
			"the bound of the joint reading, and twice the mean of the lesser of the two sums is 2n "+
			"less the mean of the absolute value of their difference, whose variance is 2n."),
})}

var TreeDeficitRecursion = treeDeficitRecursionThm{family.Add(registry.ProofEntry{
	Name: "TreeDeficitRecursion",
	Key:  "prop_3c30cb72fa4b4817",
	Reading: "In a rescaled limit system put fresh inputs in finite abelian groups on the " +
		"leaves of the tree, with only their taps at zero, and biadditive maps at the gates, " +
		"each gate taking the fragment of its raw product on its sector; let every gate have " +
		"both least shares at least one third. Then the deficit of the tap of a gate at a depth " +
		"u is at most the deficit of the same gate on two fresh inputs, plus the deficits of the " +
		"taps of its two children at the depth 3u; at the root the child that is a leaf has none.",
	Deps: []registry.EntryLike{
		term_circuit.GateDeficitPropagation,
		term_circuit.GateTemperaturePropagation,
		term_circuit.GateShareFormula,
		term_circuit.TermListDeficit,
		term_circuit.TermDecoupling,
		probe_lattice.ProbeCapacityFresh,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀η:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(num)). " +
			"∀Y B:group_ops(num). " +
			"∀X:(num → num → group_ops(num)). " +
			"∀γ:(num → num → num). " +
			"∀β:(num → num → num → num → num). " +
			"∀u:real. " +
			"∀d j:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"&0 < η",
			"sector_between(gate_child(η, root_sector(η), 0), " +
				"    root_sector(η), " +
				"    gate_child(η, root_sector(η), 1))",
			"&1 / &3 ≤ " +
				"gate_share(gate_child(η, root_sector(η), 0), gate_child(η, root_sector(η), 1), root_sector(η))",
			"&1 / &3 ≤ " +
				"gate_share(gate_child(η, root_sector(η), 1), gate_child(η, root_sector(η), 0), root_sector(η))",
			"∀a i:num. " +
				"    a < n ∧ i < 2 ^ a ⇒ " +
				"    sector_between(far_sector(η, suc(a), 2 * i), " +
				"        far_sector(η, a, i), " +
				"        far_sector(η, suc(a), 2 * i + 1)) ∧ " +
				"    &1 / &3 ≤ " +
				"    gate_share(far_sector(η, suc(a), 2 * i), " +
				"        far_sector(η, suc(a), 2 * i + 1), " +
				"        far_sector(η, a, i)) ∧ " +
				"    &1 / &3 ≤ " +
				"    gate_share(far_sector(η, suc(a), 2 * i + 1), " +
				"        far_sector(η, suc(a), 2 * i), " +
				"        far_sector(η, a, i))",
			"abelian_group_on(Y) ∧ finite(Y.carrier)",
			"abelian_group_on(B) ∧ finite(B.carrier)",
			"∀a i:num. a ≤ n ∧ i < 2 ^ a ⇒ abelian_group_on(X(a, i)) ∧ finite(X(a, i).carrier)",
			"gate_biadditive(B, X(0, 0), Y, γ)",
			"∀a i:num. " +
				"    a < n ∧ i < 2 ^ a ⇒ gate_biadditive(X(suc(a), 2 * i), X(suc(a), 2 * i + 1), X(a, i), β(a, i))",
			"&0 ≤ u",
			"d < n",
			"j < 2 ^ d",
		},
		Conclusion: "ultra_below(rescaled_system(V, Z).filter, " +
			"    «deficit»(term_gate(λz:prod(num, num). γ, " +
			"            λz:prod(num, num). Y, " +
			"            root_sector(η), " +
			"            term_leaf(0), " +
			"            «far»(n, 0, 0)), " +
			"        Y, " +
			"        root_sector(η), " +
			"        u), " +
			"    λz:prod(num, num). " +
			"        «fresh»(γ, " +
			"            Y, " +
			"            root_sector(η), " +
			"            B, " +
			"            X(0, 0), " +
			"            gate_child(η, root_sector(η), 0), " +
			"            far_sector(η, 0, 0), " +
			"            u, " +
			"            z) + " +
			"        «deficit»(«far»(n, 0, 0), X(0, 0), far_sector(η, 0, 0), &3 * u, z)) ∧ " +
			"ultra_below(rescaled_system(V, Z).filter, " +
			"    «deficit»(«far»(n - d, d, j), X(d, j), far_sector(η, d, j), u), " +
			"    λz:prod(num, num). " +
			"        «fresh»(β(d, j), " +
			"            X(d, j), " +
			"            far_sector(η, d, j), " +
			"            X(suc(d), 2 * j), " +
			"            X(suc(d), 2 * j + 1), " +
			"            far_sector(η, suc(d), 2 * j), " +
			"            far_sector(η, suc(d), 2 * j + 1), " +
			"            u, " +
			"            z) + " +
			"        «deficit»(«far»(n - suc(d), suc(d), 2 * j), " +
			"            X(suc(d), 2 * j), " +
			"            far_sector(η, suc(d), 2 * j), " +
			"            &3 * u, " +
			"            z) + " +
			"        «deficit»(«far»(n - suc(d), suc(d), 2 * j + 1), " +
			"            X(suc(d), 2 * j + 1), " +
			"            far_sector(η, suc(d), 2 * j + 1), " +
			"            &3 * u, " +
			"            z))",
		Abbrev: Abbrev{
			{Name: "far", Text: "far_gate(η, " +
				"    λa:num. λi:num. λz:prod(num, num). β(a, i), " +
				"    λa:num. λi:num. λz:prod(num, num). X(a, i))"},
			{Name: "deficit", Text: "λs:gate_term(prod(num, num)). " +
				"λA:group_ops(num). " +
				"λI:prod(real, real). " +
				"λv:real. " +
				"    term_list_deficit(rescaled_system(V, Z).filter, " +
				"        window_field(rescaled_system(V, Z)), " +
				"        window_valuation(rescaled_system(V, Z)), " +
				"        window_price(rescaled_system(V, Z)), " +
				"        λz:prod(num, num). " +
				"            fresh_context(window_field(rescaled_system(V, Z), z), " +
				"                2 ^ n + 1, " +
				"                λi:num. COND(i = 0, B.carrier, X(n, i - 1).carrier), " +
				"                λi:num. leaf_sector(η, n, i)), " +
				"        λi:num. λz:prod(num, num). COND(i = 0, B, X(n, i - 1)), " +
				"        λi:num. leaf_sector(η, n, i), " +
				"        λi:num. λz:prod(num, num). λy:(num → num). y(i), " +
				"        λi:num. s, " +
				"        λz:prod(num, num). λi:num. " +
				"            probe_tap(window_field(rescaled_system(V, Z), z), A, I, depth_site(v)), " +
				"        λi:num. &0, " +
				"        1)"},
			{Name: "fresh", Text: "λb:(num → num → num). " +
				"λA:group_ops(num). " +
				"λI:prod(real, real). " +
				"λA₁ A₂:group_ops(num). " +
				"λI₁ I₂:prod(real, real). " +
				"λv:real. " +
				"    term_list_deficit(rescaled_system(V, Z).filter, " +
				"        window_field(rescaled_system(V, Z)), " +
				"        window_valuation(rescaled_system(V, Z)), " +
				"        window_price(rescaled_system(V, Z)), " +
				"        λz:prod(num, num). " +
				"            fresh_context(window_field(rescaled_system(V, Z), z), " +
				"                2, " +
				"                λi:num. COND(i = 0, A₁.carrier, A₂.carrier), " +
				"                λi:num. COND(i = 0, I₁, I₂)), " +
				"        λi:num. λz:prod(num, num). COND(i = 0, A₁, A₂), " +
				"        λi:num. COND(i = 0, I₁, I₂), " +
				"        λi:num. λz:prod(num, num). λy:(num → num). y(i), " +
				"        λi:num. " +
				"            term_gate(λz:prod(num, num). b, " +
				"                λz:prod(num, num). A, " +
				"                I, " +
				"                term_leaf(0), " +
				"                term_leaf(1)), " +
				"        λz:prod(num, num). λi:num. " +
				"            probe_tap(window_field(rescaled_system(V, Z), z), A, I, depth_site(v)), " +
				"        λi:num. &0, " +
				"        1)"},
		},
	},
		"In every context in which both inputs of a gate are tapped at zero, raising either "+
			"input to 3u supplies the output at u, the least share of each being at least a "+
			"third. The comparison of deficits along a gate then replaces one input by a fresh "+
			"one on its sector at the price of the deficit of that input at 3u, and the other in "+
			"turn; what is left is the gate on two fresh inputs. Only the independence of the "+
			"two subtrees is used: dependence within a child is charged through that child's own "+
			"deficit. A leaf is fresh, so its deficit is zero. A reading on a subtree costs the "+
			"same in the context of all the leaves as in the product of the leaves below it."),
})}

var TreeConvolutionSaturation = treeConvolutionSaturationThm{family.Add(registry.ProofEntry{
	Name: "TreeConvolutionSaturation",
	Key:  "prop_a98aa168fd3c1dc0",
	Reading: "For a tree of a given depth and every small pitch η, in a system of scale zero " +
		"that realizes a zero-scale cost: put on each leaf a fresh vector of coefficients of a " +
		"finite field, of the share of the leaf in a length k that the common denominator of the " +
		"shares divides, with only its tap at zero, and at each gate multiply the polynomials and " +
		"take the fragment on the sector of the gate. The deficit of the tap of the root vector " +
		"at a depth u ≥ 0 is at most a constant of the tree times its capacity, u times the mass " +
		"of the root sector times k times the logarithm of the size of the field, times 1/√k + η.",
	Deps: []registry.EntryLike{
		TreeDeficitRecursion,
		TreeSectorShares,
		ConvolutionFieldSaturation,
		momentum_profile.ConeValueTurn,
		term_circuit.TermListDeficit,
		term_circuit.ProbeLimitFragmentReading,
		probe_limit.ProbeMaskFormulas,
		probe_limit.ProbeLimitSplice,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num.",
		Conclusion: "∃c e:real. " +
			"    &0 < c ∧ " +
			"    &0 < e ∧ " +
			"    (∀η:real. " +
			"    ∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀K:field_ops(complex). " +
			"    ∀Θ:set(real). " +
			"    ∀V:set(set(num)). " +
			"    ∀C:(window_test → real). " +
			"    ∀p:num. " +
			"    ∀t:(num → real). " +
			"    ∀Z:(num → window_system(num)). " +
			"    ∀F:field_ops(num). " +
			"    ∀k:num. " +
			"    ∀Y B:group_ops(num). " +
			"    ∀υ χ:(num → num → num). " +
			"    ∀X:(num → num → group_ops(num)). " +
			"    ∀ψ:(num → num → num → num → num). " +
			"    ∀γ:(num → num → num). " +
			"    ∀β:(num → num → num → num → num). " +
			"    ∀u:real. " +
			"        &0 < η ∧ " +
			"        η ≤ e ∧ " +
			"        window_zero_cost(H, K, Θ, V, C) ∧ " +
			"        rescaled_limit_system(H, p, t, V, Z) ∧ " +
			"        rescaled_scale(V, t, &0) ∧ " +
			"        (∀T:window_test. " +
			"            window_test_on(K, Θ, T) ⇒ " +
			"            ultra_equal(rescaled_system(V, Z).filter, " +
			"                window_test_values(V, Z, T), " +
			"                λz:prod(num, num). C(T))) ∧ " +
			"        (∀a b:real. a < b ⇒ ∃θ:real. θ ∈ Θ ∧ a < θ ∧ θ < b) ∧ " +
			"        fst(root_sector(η)) ∈ Θ ∧ " +
			"        snd(root_sector(η)) ∈ Θ ∧ " +
			"        fst(gate_child(η, root_sector(η), 0)) ∈ Θ ∧ " +
			"        snd(gate_child(η, root_sector(η), 0)) ∈ Θ ∧ " +
			"        (∀a i:num. " +
			"            a ≤ n ∧ i < 2 ^ a ⇒ fst(far_sector(η, a, i)) ∈ Θ ∧ snd(far_sector(η, a, i)) ∈ Θ) ∧ " +
			"        field_on(F) ∧ " +
			"        finite(F.carrier) ∧ " +
			"        0 < k ∧ " +
			"        2 ^ (n + 1) ∣ k ∧ " +
			"        vector_coding(F, k, Y, υ) ∧ " +
			"        vector_coding(F, div(k, 2), B, χ) ∧ " +
			"        (∀a i:num. " +
			"            a ≤ n ∧ i < 2 ^ a ⇒ vector_coding(F, div(k, 2 ^ (a + 1)), X(a, i), ψ(a, i))) ∧ " +
			"        (∀a b:num. " +
			"            a ∈ B.carrier ∧ b ∈ X(0, 0).carrier ⇒ " +
			"            γ(a, b) ∈ Y.carrier ∧ " +
			"            υ(γ(a, b)) = field_convolution(F, div(k, 2), χ(a), ψ(0, 0, b))) ∧ " +
			"        (∀a i q r:num. " +
			"            a < n ∧ " +
			"            i < 2 ^ a ∧ " +
			"            q ∈ X(suc(a), 2 * i).carrier ∧ " +
			"            r ∈ X(suc(a), 2 * i + 1).carrier ⇒ " +
			"            β(a, i, q, r) ∈ X(a, i).carrier ∧ " +
			"            ψ(a, i, β(a, i, q, r)) = " +
			"            field_convolution(F, " +
			"                div(k, 2 ^ (a + 2)), " +
			"                ψ(suc(a), 2 * i, q), " +
			"                ψ(suc(a), 2 * i + 1, r))) ∧ " +
			"        &0 ≤ u ⇒ " +
			"        ultra_below(rescaled_system(V, Z).filter, " +
			"            term_list_deficit(rescaled_system(V, Z).filter, " +
			"                window_field(rescaled_system(V, Z)), " +
			"                window_valuation(rescaled_system(V, Z)), " +
			"                window_price(rescaled_system(V, Z)), " +
			"                λz:prod(num, num). " +
			"                    fresh_context(window_field(rescaled_system(V, Z), z), " +
			"                        2 ^ n + 1, " +
			"                        λi:num. COND(i = 0, B.carrier, X(n, i - 1).carrier), " +
			"                        λi:num. leaf_sector(η, n, i)), " +
			"                λi:num. λz:prod(num, num). COND(i = 0, B, X(n, i - 1)), " +
			"                λi:num. leaf_sector(η, n, i), " +
			"                λi:num. λz:prod(num, num). λy:(num → num). y(i), " +
			"                λi:num. " +
			"                    term_gate(λz:prod(num, num). γ, " +
			"                        λz:prod(num, num). Y, " +
			"                        root_sector(η), " +
			"                        term_leaf(0), " +
			"                        far_gate(η, " +
			"                            λa:num. λi:num. λz:prod(num, num). β(a, i), " +
			"                            λa:num. λi:num. λz:prod(num, num). X(a, i), " +
			"                            n, " +
			"                            0, " +
			"                            0)), " +
			"                λz:prod(num, num). λi:num. " +
			"                    probe_tap(window_field(rescaled_system(V, Z), z), " +
			"                        Y, " +
			"                        root_sector(η), " +
			"                        depth_site(u)), " +
			"                λi:num. &0, " +
			"                1), " +
			"            λz:prod(num, num). " +
			"                c * " +
			"                (u * " +
			"                    sector_width(root_sector(η), {depth_site(&1)}) * " +
			"                    &k * " +
			"                    log(&card(F.carrier))) * " +
			"                (&1 / real_sqrt(&k) + η)))",
	},
		"The deficit is at least zero by the defect bound and zero at a leaf by freshness. By the "+
			"recursion of deficits along the tree it is at most the sum, over the gates, of the deficit of "+
			"the gate on fresh inputs at 3 to its depth times u, so it suffices to bound one gate with "+
			"fresh vectors of half its length N on the sectors of its children. In the vertical through "+
			"the middle of the gate those are the sectors at the slopes plus and minus η, and the "+
			"saturation of the convolution over the field gives, on the middle interval of the same width, "+
			"the cost u · (log P − log((1 + η)/(1 − η))) · mass · (2N − √(2N)). The tap of a fragment of a "+
			"fresh convolution is a mask on the raw product with the floor zero off the output interval, "+
			"spliced by fixed taps; for this fixed context the value at scale zero does not depend on the "+
			"vertical, for fixed sectors, sites and rear squares. The actual sector of the gate has the "+
			"same middle and omits a relative width of order η² of the middle interval, the two masses "+
			"agree up to a factor 1 + O(η²), and the site u on the local vertical has the temperature u · "+
			"(1 + O(η²)) in the common frame, so the mask defect formula changes the increment by O(u · η² "+
			"· mass · k · log P). The depth of the tree is fixed, so the constant depends on it alone."),
})}

var RawPacketSaturation = rawPacketSaturationThm{family.Add(registry.ProofEntry{
	Name: "RawPacketSaturation",
	Key:  "prop_888963559b871053",
	Reading: "At every large calibration integer, in a raw packet of the width w the net cost " +
		"of tapping the output through a depth h up to the marker top is the degree times w times " +
		"h up to a fixed power of 1/G, uniformly in h and in the width index: both for the tap of " +
		"the reduction of the output to all its digits and for the literal tap of the output.",
	Deps: []registry.EntryLike{
		PacketShadowExists,
		term_circuit.TermGateBiadditive,
		term_circuit.TermValueConvex,
		term_circuit.TermReindex,
		term_circuit.TermPerturbation,
		term_circuit.GateTemperaturePropagation,
		term_circuit.TermAttachmentRule,
		probe_lattice.ProbeCapacityFresh,
		cone_value.ConeValueProduct,
		TreeConvolutionSaturation,
		OutputDigitLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀x:real. ∀F:set(num). ∀A:num.",
		Hypotheses: []string{
			"nf_galois(E)",
			"nf_real_places(E) = ∅",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G p d a₁ a₂ n:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀h:real. " +
			"∀f:((num → complex) → num). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, E, Θ, V, C) ∧ " +
			"    batch_ring_on(E, Θ, x, G, δ, μ) ∧ " +
			"    digit_frame(E, x, G, F, p, d, a₁, a₂, δ) ∧ " +
			"    n ≤ G ∧ " +
			"    tree_packet_on(E, x, G, B) ∧ " +
			"    packet_raw(E, x, G, p, d, raw_modulus(x, F, p, a₁, a₂, n), μ, B) ∧ " +
			"    &0 ≤ h ∧ " +
			"    h ≤ calibration_marker_top(G) ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ batch_vectors(E, calibration_batch(G)) ∧ " +
			"        w ∈ batch_vectors(E, calibration_batch(G)) ⇒ " +
			"        (f(v) = f(w) ⇔ " +
			"            (λi:num. v(i) - w(i)) ∈ " +
			"            digit_lattice(E, " +
			"                calibration_batch(G), " +
			"                raw_digits(E, G, p, d, raw_modulus(x, F, p, a₁, a₂, n))))) ⇒ " +
			"    |packet_net_cost(C, " +
			"            E, " +
			"            Θ, " +
			"            x, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            1, " +
			"            λα:num. B, " +
			"            1, " +
			"            λj:num. λy:(num → num → complex). f(y(0)), " +
			"            λj:num. h) - " +
			"        &nf_degree(E) * raw_width(G, p, d, raw_modulus(x, F, p, a₁, a₂, n)) * h| ≤ " +
			"    &1 / &G ^ A ∧ " +
			"    |packet_net_cost(C, " +
			"            E, " +
			"            Θ, " +
			"            x, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            1, " +
			"            λα:num. B, " +
			"            1, " +
			"            λj:num. λy:(num → num → complex). literal_code(E, calibration_batch(G), y(0)), " +
			"            λj:num. h) - " +
			"        &nf_degree(E) * raw_width(G, p, d, raw_modulus(x, F, p, a₁, a₂, n)) * h| ≤ " +
			"    &1 / &G ^ A",
	},
		"A literal tap supplies the quotient tap, whose capacity is the degree times the width times h "+
			"in units of the batch size and the mass of the root sector; and raising all the leaf taps to "+
			"h supplies the term at h in every finite quotient, hence the literal tap by the shadow, at a "+
			"cost of h times the logarithmic sizes of the leaf alphabets. For the lower bound replace the "+
			"quotient tap of the shadow by that of the term, remove the shadow, and reindex each leaf by "+
			"its independent digits. Move the digit taps with a gradient z inversely proportional to the "+
			"share of the leaf and request the output digit number j at h − j·z over the number of digits: "+
			"the costs F(z) of the truncations of the root term and D(z) of the coefficients of the padded "+
			"convolution tree over the residue fields are convex, and for z beyond a multiple of h times "+
			"the greatest number of digits they agree, every term that could carry into a digit being then "+
			"available at its temperature. D is at most a multiple of the degree times the width times (h "+
			"+ pitch·|z|), and at z = 0 it is the saturation of the convolution on the tree at each prime, "+
			"summed over the primes. Convexity of F between zero and twice the threshold gives the bound."),
})}

var PacketOutputCalibration = packetOutputCalibrationThm{family.Add(registry.ProofEntry{
	Name: "PacketOutputCalibration",
	Key:  "prop_ffcfba9fba1c254e",
	Reading: "At every large calibration integer, take a collection of packets, each built " +
		"from a raw packet of its own width through its own number of levels of one schedule, " +
		"from none to all. Tap every literal output through one depth u up to the prefix top and " +
		"every output modulo the prefix modulus of a level L, up to twice the number of prefix " +
		"levels, through the prefix top. The net cost for one packet is the degree times u times " +
		"the mean width less log of the modulus, plus the degree times log of the modulus times " +
		"the prefix top, up to a fixed power of 1/G, uniformly in u, in L and in the collection.",
	Deps: []registry.EntryLike{
		PacketLevelComparison,
		LevelAlphabetWidths,
		PacketShadowExists,
		probe_limit.ProbeLimitPullSurjective,
		momentum_profile.WindowRectangleCapacity,
		term_circuit.GateTemperaturePropagation,
		probe_limit.ProbeLimitDefectBound,
		probe_lattice.ProbeListDeficit,
		cone_value.ConeValueProduct,
		cone_value.ConeTapBound,
		RawPacketSaturation,
		OutputDigitLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀A:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀N:num. " +
			"∀n a:(num → num). " +
			"∀σ κ:(num → num → num). " +
			"∀B P:(num → tree_packet). " +
			"∀L:num. " +
			"∀u:real. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    digit_frame(𝒲.host, 𝒲.offset, G, F, p, d, a₁, a₂, δ) ∧ " +
			"    calibrated_periods(𝒲.host, G, F ∪ {p}, R) ∧ " +
			"    filler_partition(𝒲, G, R, F ∪ {p}, T) ∧ " +
			"    band_placement(𝒲, G, R, T, Λ, Y) ∧ " +
			"    &4 * &G ≤ Λ ∧ " +
			"    0 < N ∧ " +
			"    (∀α:num. " +
			"        α < N ⇒ " +
			"        n(α) ≤ G ∧ " +
			"        a(α) ≤ G ∧ " +
			"        tree_packet_on(𝒲.host, 𝒲.offset, G, B(α)) ∧ " +
			"        packet_raw(𝒲.host, " +
			"            𝒲.offset, " +
			"            G, " +
			"            p, " +
			"            d, " +
			"            raw_modulus(𝒲.offset, F, p, a₁, a₂, n(α)), " +
			"            μ, " +
			"            B(α)) ∧ " +
			"        (∀i:num. 1 ≤ i ∧ i ≤ a(α) ⇒ σ(α, i) ≤ 2 ∧ 1 ≤ κ(α, i) ∧ κ(α, i) ≤ G ^ 2) ∧ " +
			"        packet_built(𝒲, G, R, T, Y, σ(α), κ(α), a(α), B(α), P(α)) ∧ " +
			"        tree_packet_on(𝒲.host, 𝒲.offset, G, P(α))) ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ∧ " +
			"    &0 ≤ u ∧ " +
			"    u ≤ calibration_prefix_top(G) ⇒ " +
			"    |packet_net_cost(C, " +
			"            𝒲.host, " +
			"            Θ, " +
			"            𝒲.offset, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            N, " +
			"            P, " +
			"            2 * N, " +
			"            λj:num. λy:(num → num → complex). " +
			"                COND(j < N, " +
			"                    literal_code(𝒲.host, calibration_batch(G), y(j)), " +
			"                    residue_code(𝒲.host, " +
			"                        calibration_batch(G), " +
			"                        prefix_modulus(F, L), " +
			"                        y(j - N))), " +
			"            λj:num. COND(j < N, u, calibration_prefix_top(G))) - " +
			"        (&nf_degree(𝒲.host) * " +
			"            ((Σ_{α<N} raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, n(α)))) / &N - " +
			"                log(&prefix_modulus(F, L))) * " +
			"            u + " +
			"            &nf_degree(𝒲.host) * log(&prefix_modulus(F, L)) * calibration_prefix_top(G))| ≤ " +
			"    &1 / &G ^ A",
	},
		"The packets are independent and the test does not mix them, so the net cost adds over the "+
			"packets and it suffices to treat one. Lower bound: the tap, at the prefix top, of the "+
			"reduction of the output to all its digits is an output test with a target over F and the "+
			"auxiliary prime; descending the levels one at a time by the comparison of a level and using "+
			"the saturation of the raw packet, its net cost is at least the degree times the width times "+
			"the prefix top, its whole capacity. That reduction surjects onto the residues modulo the "+
			"prefix modulus for L up to twice the number of prefix levels; replace its tap by the join of "+
			"its tap at u with the pull of the prefix tap, whose capacity is known since a surjective pull "+
			"keeps capacity above a floor, and note that restoring the tap costs at most the difference of "+
			"the capacities, the markers attached; the literal tap through u supplies the quotient tap "+
			"there. Upper bound: raise all the leaf taps to u, at a cost of u times the logarithmic sizes "+
			"of the alphabets, which the widths of the level alphabets evaluate; the gates keep a common "+
			"depth, and the shadow gives the literal tap; raise the prefix from u to its top; and every "+
			"marker now has the floor u, which saves u times its enlarged length times the mass of its leaf."),
})}

var PacketSystemTestOn = packetSystemTestOnThm{family.Add(registry.ProofEntry{
	Name: "PacketSystemTestOn",
	Key:  "prop_c7558a2bf76107d6",
	Reading: "At every large calibration integer, every test of a system of packets, the " +
		"prior, the base, the pure and the mixed tests at every prefix level, is an admissible " +
		"test over the coefficient field with sector ends in the given set, and it is integral: " +
		"the zero-scale cost and the comparison systems read it, and domination applies to it.",
	Deps: []registry.EntryLike{
		PacketShadowExists,
		double_window.WindowLeafShares,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀Θ:set(real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀f L r:num. " +
			"∀m:(num → num → complex). " +
			"∀h:(num → real). " +
			"    G₀ ≤ G ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    f ≤ 2 ∧ " +
			"    r ≤ 2 ⇒ " +
			"    window_test_on(𝒲.host, Θ, system_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, f, L, r, m, h)) ∧ " +
			"    window_test_integral(𝒲.host, system_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, f, L, r, m, h))",
	},
		"Each packet has a shadow frame, an admissible test without readings whose first legs "+
			"tap the leaves at the origin. A pile of admissible tests is admissible, and so is a "+
			"test with more legs on the vertical. A marker window reads the leaf tapped by its "+
			"leg at the origin, across the whole sector of the leaf, whose ends are in the set; "+
			"its band has positive ends, its denominator is one and its numerators are images "+
			"under an automorphism of entries of vectors of integers; and its top is constant."),
})}

var AuxiliaryPrimeFrame = auxiliaryPrimeFrameThm{family.Add(registry.ProofEntry{
	Name: "AuxiliaryPrimeFrame",
	Key:  "prop_1be3057feb9bcffe",
	Reading: "If every interval (X, 2X] with X large holds at least X/(2·[E:ℚ]·log(2X)) primes " +
		"that split completely in E, then at every large calibration integer there is a digit " +
		"frame for a given finite set of primes: an auxiliary completely split prime outside the " +
		"set with logarithm near (log G)³, digit numbers that are multiples of the common " +
		"denominator of the shares, and an integer of E of order one at every prime above the " +
		"auxiliary prime or the set, of absolute value at most exp((log G)⁴) at every embedding.",
	Deps: []registry.EntryLike{
		CalibrationScalesOrdered,
		valuation_tilt.UnramifiedPowerQuotient,
		number_field_places.PrimeUniformizer,
		nat_congruence.ChineseRemainder,
		number_field_places.HostIntegralBasis,
		number_field_places.CoordinateToEmbeddingBound,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀x:real. ∀F:set(num).",
		Hypotheses: []string{
			"nf_galois(E)",
			"finite(F)",
			"∀q:num. q ∈ F ⇒ nat_prime(q)",
			"∃M:real. ∀X:real. " +
				"    M ≤ X ⇒ " +
				"    X ≤ &2 * &nf_degree(E) * log(&2 * X) * &card({p:num | nf_split(E, p) ∧ X < &p ∧ &p ≤ &2 * X})",
		},
		Conclusion: "∃G₀:num. ∀G:num. " +
			"    G₀ ≤ G ⇒ " +
			"    ∃p d a₁ a₂:num. ∃δ:complex. " +
			"        digit_frame(E, x, G, F, p, d, a₁, a₂, δ) ∧ " +
			"        δ ∈ nf_integers(E).carrier ∧ " +
			"        (∀u:(complex → complex). u ∈ nf_embeddings(E) ⇒ |u(δ)| ≤ exp(log(&G) ^ 4))",
	},
		"At X = exp((log G)³) the supply gives more completely split primes in (X, 2X] than F "+
			"has members. By the Chinese remainder theorem an integer has prescribed residues, "+
			"uniformizers, modulo the squares of the finitely many primes above the auxiliary prime "+
			"and above F; a representative modulo the square of the product of those rational "+
			"primes, in a fixed integral basis, has logarithmic size at most a multiple of log p. "+
			"The digit numbers are multiples of 2M in intervals whose lengths tend to infinity."),
})}

var LeafAlphabetsExist = leafAlphabetsExistThm{family.Add(registry.ProofEntry{
	Name: "LeafAlphabetsExist",
	Key:  "prop_7d999b4111c4efae",
	Reading: "At every large calibration integer and for every digit frame there are matrices, " +
		"one for each leaf and the same for every width index, with integers of E of absolute value " +
		"at most exp((log G)⁴) for entries, such that each leaf has a raw alphabet at every width " +
		"index up to G: its vectors, multiplied by the matrix, run once through all the strings of " +
		"the digits of the leaf, and it has the stated size, bound on the entries and root mean square.",
	Deps: []registry.EntryLike{
		CalibrationScalesOrdered,
		number_field_lattice.MinkowskiLattice,
		valuation_tilt.UnramifiedPowerQuotient,
		nat_congruence.ChineseRemainder,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀x:real. ∀F:set(num).",
		Hypotheses: []string{
			"nf_galois(E)",
			"nf_real_places(E) = ∅",
		},
		Conclusion: "∃G₀:num. ∀G p d a₁ a₂:num. ∀δ:complex. " +
			"    G₀ ≤ G ∧ digit_frame(E, x, G, F, p, d, a₁, a₂, δ) ⇒ " +
			"    ∃μ:(num → num → num → complex). " +
			"        (∀l i j:num. ∀u:(complex → complex). " +
			"            l ≤ window_far_leaves(x) ∧ " +
			"            i < calibration_batch(G) ∧ " +
			"            j < calibration_batch(G) ∧ " +
			"            u ∈ nf_embeddings(E) ⇒ " +
			"            μ(l, i, j) ∈ nf_integers(E).carrier ∧ |u(μ(l, i, j))| ≤ exp(log(&G) ^ 4)) ∧ " +
			"        (∀l n:num. " +
			"            l ≤ window_far_leaves(x) ∧ n ≤ G ⇒ " +
			"            ∃A:set(num → complex). " +
			"                raw_alphabet(E, x, G, p, d, raw_modulus(x, F, p, a₁, a₂, n), μ(l), l, A))",
	},
		"First the high digits over the auxiliary prime, of width w* = (share · d / batch) · log p, "+
			"large against the logarithm of the batch size. The lattice of vectors of integers has "+
			"covolume the root discriminant to the rank over two; the lattice points in the ball of "+
			"radius √(rank) · exp(w* + half the log root discriminant − half of log(2πe) + batch^(−1/3)) "+
			"number at least p to the degree times the number of high digits of the leaf, times "+
			"exp(batch^(2/3)/2). A difference of two of them has a nonzero entry of norm less than p, so "+
			"it survives reduction at every prime above p; for a uniformly random invertible matrix "+
			"modulo p the projections to the high digits at the split places collide with probability at "+
			"most the reciprocal of the number of targets, so some matrix misses a negligible fraction "+
			"of the targets. Lift it with entries below p, the identity modulo the primes of F. Take one "+
			"candidate for each target hit and small representatives for the others; then multiply by "+
			"the share-th power of the modulus of the low digits and add all the representatives modulo "+
			"it. The low digits recover the representative, division the high part, and the sizes follow."),
})}

var PacketLevelExists = packetLevelExistsThm{family.Add(registry.ProofEntry{
	Name: "PacketLevelExists",
	Key:  "prop_de57bb2be50c6a2e",
	Reading: "At every large calibration integer, for calibrated periods and a " +
		"filler partition, every packet of the tree can be taken through any level of " +
		"the schedule for any symbol and any candidate: there is a packet that arises " +
		"from it by the steps of the level, and it is again a packet of the tree.",
	Deps: []registry.EntryLike{
		phase_schedule.FillerPartitionCounts,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀F:set(num). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Y:band_positions. " +
			"∀a s r:num. " +
			"∀P:tree_packet. " +
			"    G₀ ≤ G ∧ " +
			"    calibrated_periods(𝒲.host, G, F, R) ∧ " +
			"    filler_partition(𝒲, G, R, F, T) ∧ " +
			"    s ≤ 2 ∧ " +
			"    tree_packet_on(𝒲.host, 𝒲.offset, G, P) ⇒ " +
			"    ∃Q:tree_packet. " +
			"        packet_level(𝒲, G, R, T, Y, a, s, r, P, Q) ∧ tree_packet_on(𝒲.host, 𝒲.offset, G, Q)",
	},
		"The steps of the groups above the symbol are finitely many; list them in decreasing "+
			"order. The multiplier of a step on a leaf divides the prime of the step, so the vectors "+
			"with coefficients below the prime in a fixed integral basis hold a representative of "+
			"every class modulo the multiplier; choose one for each class, the zero vector where the "+
			"multiplier is one. The primes have logarithm at most three calibration spans plus a "+
			"constant, so the representatives are within the bound of a step for G large. Code the "+
			"new vectors of each leaf by letters, and append the finitely many new markers."),
})}
