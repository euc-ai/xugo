package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_congruence"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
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
		cone_tap_bound.ConeTapBound,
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
	Key:  "prop_40d2a07554af6db",
	Reading: "At every large calibration integer, in a rescaled system of positive scale with " +
		"natural number indices read, through automorphisms of the algebraic numbers over the " +
		"coefficient field, from a place where that field is unramified, dilate the background of " +
		"a packet by s > 0 and let the windows of a common top T, at most s times the marker top, " +
		"be supplied at one label on the coordinates of a set of leaves, on the bands of an " +
		"output band J moved to the leaves and enlarged by the slack. Then every coordinate of " +
		"the output is supplied the jet at that label, of order the number of those leaves, on J, " +
		"from the floor zero to the top T divided by 3 to the number of gates above the far leaves.",
	Deps: []registry.EntryLike{
		PacketShadowExists,
		PacketShadowChoice,
		PacketShadowAdjoin,
		GateJetRectangle,
		JetRectangleWindow,
		GateJetProduct,
		num_segment.DyadicTreeInduct,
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
			"∀Z:(num → window_system(num)). " +
			"∀O:set(complex). " +
			"∀σ:(prod(num, num) → permutation(complex)). " +
			"∀L m n:num. " +
			"∀Q:(prod(num, num) → ring_ops(num)). " +
			"∀ρ:(prod(num, num) → complex → num). " +
			"∀s τ l h:real. " +
			"∀g:permutation(complex). " +
			"∀A:set(num). " +
			"∀C:(prod(num, num) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀u:(prod(num, num) → num → num). " +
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
			"        λz:prod(num, num). " +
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
			"            λz:prod(num, num). λy:(num → num). " +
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
			"            λz:prod(num, num). λy:(num → num). " +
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
			"shares of each child; the band so required of a leaf lies in the band of the leaf enlarged "+
			"by a multiple of the pitch, which is smaller than the slack. To use the shadow, one needs "+
			"to transfer the frame adjoined to fresh leaves to the given extension. Take the finite "+
			"quotient of the whole batch ring before passing to coordinates. A coordinate projection "+
			"need not respect multiplication, so one must show that projecting the product fragment "+
			"gives the sum of the coordinate fragments with the batch structure constants. Give each "+
			"node the number of leaves of A below it for an order. A window on a leaf is the jet of "+
			"order one and the floor the jet of order zero; integral combinations, which account for "+
			"the matrix of the leaf and for the shift of the batch ring, keep a common jet; and a gate "+
			"adds the orders and passes on a third of the common height, coordinate by coordinate of "+
			"the product in the batch ring. The root term so carries the jet of order card(A) at the "+
			"top τ / 3^(depth + 1), below the precision of the shadow, which carries it to the output."),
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
		window_product_formula.WindowZeroCostComparison,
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
		"Restrict to the finitely many sector ends of the two tests and take a comparison system for "+
			"C on those slopes. Compare at v at a scale exp(G/2) above the new leaf frequencies. Reindex "+
			"a new leaf by its old letter and its digits, tapped separately at zero, and make both "+
			"shadows over them. A coordinate of the image of a new letter under a touched label is a "+
			"base-q digit plus q times an integer; on the new bands the windows on the multiple need "+
			"only the floor, so the windows read the digit on one representative of each orbit of the "+
			"multiplication by q, and residue saturation supplies the digit tap at the marker top; the "+
			"labels carry v to distinct primes, so the digits are recovered. Subtracting them and "+
			"pulling by the multiplier restores each old window with a loss of top at most exp(−G/2)·log "+
			"q, and expanding the term of the tree by its additivity at each gate shows that the digit "+
			"taps supply a literal tap of the new output less the product of the multipliers times the "+
			"old one through the prefix top. Multiplication by the product preserves and reflects "+
			"equality of each target. It is injective on the values of the integral linear forms and a "+
			"unit modulo each finite target modulus since q lies outside F. So the new readings with the "+
			"restored tops supply the old ones with the digit taps, whose cost on fresh factors is the "+
			"added marker capacity up to the slack by the first period condition. Removing one of the "+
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
	Key:  "prop_92d8fd7d54aa452e",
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
			"double_window_on(𝒲)",
			"nf_real_places(𝒲.host) = ∅",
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
	Key:  "prop_eb66da5c128efe98",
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
			"double_window_on(𝒲)",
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

var GateConvolutionSaturation = gateConvolutionSaturationThm{family.Add(registry.ProofEntry{
	Name: "GateConvolutionSaturation",
	Key:  "prop_d4ee6ea6d83514d4",
	Reading: "Take independently coded fresh vectors of n field elements in the two sectors " +
		"of a gate. Let σ bound both least shares from below. Choose subsectors of equal slope " +
		"width whose equal-radius sums lie in the output sector. Reading the convolution at " +
		"height h across that sector costs at least h times the smaller subsector mass, times " +
		"the logarithm of the field size less log((1 − σ) / σ), times 2n − √(2n).",
	Deps: []registry.EntryLike{
		convolution_window.WindowIncrement,
		window_product_formula.WindowTapSystem,
		window_supply.WindowDescent,
		window_supply.FieldProbeReading,
		window_supply.TeichmullerLiftTapped,
		window_supply.ResidueLabelCapacity,
		window_supply.WindowProductSupply,
		probe_lattice.ProbeDecoupling,
		probe_limit.ProbeMaskTapped,
		probe_limit.ProbeLimitAngular,
		probe_limit.ProbeLimitSuppliedShift,
		probe_lattice.ProbeCapacityFresh,
		cone_reindex.ConeValueReindex,
		cone_restriction.ConeValueRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀F:field_ops(num). " +
			"∀n:num. " +
			"∀X₁ X₂:group_ops(num). " +
			"∀χ₁ χ₂ ψ:(num → num → num). " +
			"∀T:window_test. " +
			"∀I₁ I₂:prod(real, real). " +
			"∀σ h:real.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"field_on(F)",
			"finite(F.carrier)",
			"0 < n",
			"&0 < σ",
			"σ ≤ &1 / &2",
			"&0 < h",
			"window_test_on(K, Θ, T)",
			"T.arity = 2",
			"sector_between(T.sector(0), T.mask_across(0), T.sector(1))",
			"sector_within(T.sector(0), T.mask_type(0))",
			"sector_within(T.sector(1), T.mask_type(0))",
			"σ ≤ gate_share(T.sector(0), T.sector(1), T.mask_across(0))",
			"σ ≤ gate_share(T.sector(1), T.sector(0), T.mask_across(0))",
			"sector_within(I₁, T.sector(0))",
			"sector_within(I₂, T.sector(1))",
			"fst(I₁) < snd(I₁)",
			"snd(I₁) - fst(I₁) = snd(I₂) - fst(I₂)",
			"∀ξ ζ:(num → real). " +
				"    ξ ∈ momentum_cone(I₁) ∧ ζ ∈ momentum_cone(I₂) ∧ ξ(1) = ζ(1) ⇒ " +
				"    (λi:num. ξ(i) + ζ(i)) ∈ momentum_cone(T.mask_across(0))",
			"vector_coding(F, n, X₁, χ₁)",
			"vector_coding(F, n, X₂, χ₂)",
			"T.alphabet(0) = X₁.carrier",
			"T.alphabet(1) = X₂.carrier",
			"T.legs = 3",
			"T.tapped(0) = (λy:(num → num). y(0))",
			"T.tapped(1) = (λy:(num → num). y(1))",
			"∀j:num. j < 3 ⇒ T.site(j) = (λi:num. &0)",
			"T.masks = 1",
			"T.windows = 0",
			"T.mask_leg(0) = 2",
			"T.mask_top(0) = h",
			"vector_coding(F, 2 * n, T.mask_group(0), ψ)",
			"∀y:(num → num). " +
				"    y ∈ cone_assignments(window_test_body(K, T)) ⇒ " +
				"    T.tapped(2, y) ∈ T.mask_group(0).carrier ∧ " +
				"    ψ(T.tapped(2, y)) = field_convolution(F, n, χ₁(y(0)), χ₂(y(1)))",
		},
		Conclusion: "h * " +
			"(log(&card(F.carrier)) - log((&1 - σ) / σ)) * " +
			"min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)})) * " +
			"(&2 * &n - real_sqrt(&2 * &n)) ≤ " +
			"C(T) - C(window_test_move(T, T.site, λj:num. &0, T.top))",
	},
		"Both the test and its move to mask height zero have no windows and use the same finite set "+
			"of sector ends. At any positive scale above the characteristic, choose one system reading "+
			"both at their costs. If the logarithmic length is nonpositive, monotonicity of the mask "+
			"gives the bound. Work inside this system, where the subsector ends need not belong to Θ. "+
			"Adjoin independent fresh inputs w on the subsectors. Adding them to the original pair x is "+
			"triangular by inclusion of sectors. The joint label at the origin changes by an integral "+
			"permutation, so the mask on the product of x + w costs as much as on the product of x. Tap "+
			"both original inputs at h / σ. They cost their full capacities before the mask and at most "+
			"those capacities after it. With these taps, every product term involving an original input "+
			"is supplied across the output sector by interpolation between h / σ and zero. Shifting by "+
			"these terms leaves just the product of w. Cancelling the capacities gives the lower bound "+
			"by the cost on the subsectors. Transport each coding separately by permuting its origin "+
			"labels and then reindexing assignments. Order the inputs by slope using commutativity. For "+
			"field size Q choose the output band from A / σ to QA / (1 − σ). Both input radii lie "+
			"between A and QA. Choose A so small that the windows descend modulo the characteristic. "+
			"Compare fresh ring inputs with fresh Teichmüller lifts of field elements: with the windows "+
			"of height h over the least share read on the differences of corresponding inputs, the two "+
			"lists of output windows supply each other, and the difference readings cost their full "+
			"capacities in either order, by freshness, by the capacity of a fresh label and by "+
			"decoupling; so the two joint increments are equal. On the lifts the windows descend to the "+
			"coefficients of the product over the field, each bounded by the tap at h across the middle "+
			"sector, and the mask of the vector supplies them all. The joint increment of the windows on "+
			"ring inputs is the bound of the joint reading, and twice the mean of the lesser of the two "+
			"sums is 2n less the mean of the absolute value of their difference, whose variance is 2n."),
})}

var TreeDeficitRecursion = treeDeficitRecursionThm{family.Add(registry.ProofEntry{
	Name: "TreeDeficitRecursion",
	Key:  "prop_7b7aa0ab91821cb6",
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
			"    «deficit»(tree_gate(η, n, γ, Y, β, X), Y, root_sector(η), u), " +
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

var PacketOutputCalibration = packetOutputCalibrationThm{family.Add(registry.ProofEntry{
	Name: "PacketOutputCalibration",
	Key:  "prop_4b62d173995d4e56",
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
		cone_product.ConeValueProduct,
		cone_tap_bound.ConeTapBound,
		RawPacketSaturation,
		OutputDigitLattice,
		WindowTestJoinCost,
		WindowTestPileCost,
		PacketReadingSplitCost,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀A:num.",
		Hypotheses: []string{
			"double_window_on(𝒲)",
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
		"The packets are independent and the test does not mix them, each tap reading the output of "+
			"one packet: the collection with its taps costs the sum of the costs of the packets with "+
			"theirs, a reading being split off one packet at a time (PacketReadingSplitCost, which rests "+
			"on the cost of a join, WindowTestJoinCost), and the pile of the frames costs the sum of the "+
			"costs of the frames (WindowTestPileCost). So the net cost adds over the packets and it "+
			"suffices to treat one. Lower bound: the tap, at the prefix top, of the reduction of the "+
			"output to all its digits is an output test with a target over F and the auxiliary prime; "+
			"descending the levels one at a time by the comparison of a level and using the saturation of "+
			"the raw packet, its net cost is at least the degree times the width times the prefix top, "+
			"its whole capacity. That reduction surjects onto the residues modulo the prefix modulus for "+
			"L up to twice the number of prefix levels; replace its tap by the join of its tap at u with "+
			"the pull of the prefix tap, whose capacity is known since a surjective pull keeps capacity "+
			"above a floor, and note that restoring the tap costs at most the difference of the "+
			"capacities, the markers attached; the literal tap through u supplies the quotient tap there. "+
			"Upper bound: raise all the leaf taps to u, at a cost of u times the logarithmic sizes of the "+
			"alphabets, which the widths of the level alphabets evaluate; the gates keep a common depth, "+
			"and the shadow gives the literal tap; raise the prefix from u to its top; and every marker "+
			"now has the floor u, which saves u times its enlarged length times the mass of its leaf."),
})}

var AuxiliaryPrimeFrame = auxiliaryPrimeFrameThm{family.Add(registry.ProofEntry{
	Name: "AuxiliaryPrimeFrame",
	Key:  "prop_68248a0262becd28",
	Reading: "If every interval (X, 2X] with X large holds at least X/(2·[E:ℚ]·log(2X)) primes " +
		"that split completely in E, then at every large calibration integer there is a digit " +
		"frame for a given finite set of primes: an auxiliary completely split prime outside the " +
		"set with logarithm near (log G)³, digit numbers that are multiples of the common " +
		"denominator of the shares, and a nonzero integer of E of order one at every prime above " +
		"the auxiliary prime or the set, of absolute value at most exp((log G)⁴) at every embedding.",
	Deps: []registry.EntryLike{
		CalibrationScalesOrdered,
		number_field_places.PrimeUniformizer,
		number_field_places.PrimePowerMembership,
		number_field_places.PrimePowersComaximal,
		ideal_factorization.ChineseRemainder,
		number_field_places.HostIntegralBasis,
		number_field_places.CoordinateToEmbeddingBound,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀x:real. ∀F:set(num).",
		Hypotheses: []string{
			"nf_galois(E)",
			"finite(F)",
			"∀q:num. q ∈ F ⇒ nat_prime(q)",
			"split_prime_supply(E)",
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
			"and above F. A uniformizer has nonzero class modulo the square, so every such integer "+
			"is nonzero. A representative modulo the square of the product of those rational "+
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
			"large against the logarithm of the batch size. The lattice of vectors of integers has covolume "+
			"the root discriminant to the rank over two; the lattice points in the ball of radius √(rank) · "+
			"exp(w* + half the log root discriminant − half of log(2πe) + batch^(−1/3)) number at least p "+
			"to the degree times the number of high digits of the leaf, times exp(batch^(2/3)/2). A "+
			"difference of two of them has a nonzero entry of norm less than p, so it survives reduction at "+
			"every prime above p. Choose uniform invertible matrices independently at the split places. The "+
			"high digit projections collide with probability at most the reciprocal of the number of "+
			"targets. Sum the expected missing fractions over all widths to choose one tuple of matrices. "+
			"Lift by the Chinese remainder theorem with the identity at the primes of F, taking integral "+
			"basis coordinates between zero and p times the product of the primes of F. Take one candidate "+
			"for each target hit and small representatives for the others; then multiply by the share-th "+
			"power of the modulus of the low digits and add all the representatives modulo it. The low "+
			"digits recover the representative, division the high part, and the sizes follow."),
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

var WindowTestPileCost = windowTestPileCostThm{family.Add(registry.ProofEntry{
	Name: "WindowTestPileCost",
	Key:  "prop_c2e323b49a6115e2",
	Reading: "A pile of tests costs the sum of the costs of its tests. If the first N tests " +
		"of a family are tests over a number field with sector ends in the given set, their pile " +
		"is such a test and its zero-scale cost is the sum of their costs; so the cost of a pile " +
		"does not depend on the order of its tests. The pile of no test is the test with no " +
		"variable, leg or reading, which costs zero. It is read at the frames of a collection of " +
		"packets, whose pile is the background of the collection, and at the packets with their " +
		"markers. The pile is the join iterated, the pile of N + 1 tests being the join of the " +
		"pile of the first N with the last: the pile of one test is that test, field for field, " +
		"and at two tests the claim is the cost of a join. No renumbering is used.",
	Deps: []registry.EntryLike{
		WindowTestJoinCost,
		WindowTestPileDef,
		WindowTestJoinDef,
		window_product_formula.WindowZeroCostDef,
		window_product_formula.WindowTestOnDef,
		window_product_formula.WindowTestScaleDef,
		window_product_formula.WindowTestData.Ext,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀N:num. " +
			"∀f:(num → window_test).",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"∀α:num. α < N ⇒ window_test_on(K, Θ, f(α))",
		},
		Conclusion: "window_test_on(K, Θ, window_test_pile(N, f)) ∧ " +
			"C(window_test_pile(N, f)) = Σ_{α<N} C(f(α))",
	},
		"By induction on N. The pile of no test has no variable, no leg and no reading, so every "+
			"clause of an admissible test holds of it emptily, its one assignment being told apart from "+
			"nothing; its dilation by two is itself, its sites and tops being zero, so by the homogeneity "+
			"of a zero-scale cost its cost is twice itself and vanishes. The pile of N + 1 tests is the "+
			"join of the pile of the first N with the last, and the cost of a join is the sum of the costs."),
})}

var PacketReadingSplitCost = packetReadingSplitCostThm{family.Add(registry.ProofEntry{
	Name: "PacketReadingSplitCost",
	Key:  "prop_8f55522ceea42f5c",
	Reading: "A collection of packets with an output test whose taps each read the packets of one of " +
		"two parts costs the sum of the costs of the two parts, each with its own packets, markers and " +
		"taps. The parts may be interleaved in any way: e₀ and e₁ number the packets of the two parts " +
		"inside the collection, one-to-one and with every index of the collection in one of the two " +
		"images, and t₀ and t₁ number their taps inside the list of taps in the same way. A tap of a " +
		"part has its depth, and its letter is a function of the outputs of the packets of the part " +
		"alone, the same function of them as in the part read by itself. It is an equality, so it is " +
		"used in both directions, and the costs are those of the whole tests, markers included; the " +
		"backgrounds, which are piles of frames, split by WindowTestPileCost. Every packet with its " +
		"markers is asked to be an admissible test. With no tap it is the additivity of a pile, and a " +
		"part may be empty. The condition on a letter is asked at every family v of vectors, outputs or " +
		"not: the letter of the tap t₀(j) at v is the letter φ₀(j) at the vectors v gives the packets of " +
		"its part, zero vectors standing beyond them, and likewise for the other part. Nothing is asked " +
		"of x, G, δ, μ, τ or of the packets beyond the admissibility of each packet with its markers.",
	Deps: []registry.EntryLike{
		WindowTestJoinCost,
		WindowTestPileCost,
		window_product_formula.WindowTestRenumbering,
		PacketReadingDef,
		PacketPileDef,
		PileOutputDef,
		PacketTestDef,
		WindowTestTapsDef,
		WindowTestPileDef,
		window_product_formula.WindowZeroCostDef,
		window_product_formula.WindowTestOnDef,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀τ:real. " +
			"∀N₀ N₁ k₀ k₁:num. " +
			"∀P P₀ P₁:(num → tree_packet). " +
			"∀e₀ e₁ t₀ t₁:(num → num). " +
			"∀φ φ₀ φ₁:(num → (num → num → complex) → num). " +
			"∀u u₀ u₁:(num → real).",
		Hypotheses: []string{
			"window_zero_cost(H, E, Θ, V, C)",
			"∀α:num. α < N₀ + N₁ ⇒ window_test_on(E, Θ, packet_test(E, Θ, x, G, δ, μ, P(α), τ))",
			"injective_on({i:num | i < N₀}, e₀)",
			"injective_on({i:num | i < N₁}, e₁)",
			"image(e₀, {i:num | i < N₀}) ∪ image(e₁, {i:num | i < N₁}) = {α:num | α < N₀ + N₁}",
			"∀i:num. i < N₀ ⇒ P₀(i) = P(e₀(i))",
			"∀i:num. i < N₁ ⇒ P₁(i) = P(e₁(i))",
			"injective_on({j:num | j < k₀}, t₀)",
			"injective_on({j:num | j < k₁}, t₁)",
			"image(t₀, {j:num | j < k₀}) ∪ image(t₁, {j:num | j < k₁}) = {j:num | j < k₀ + k₁}",
			"∀j:num. ∀v:(num → num → complex). " +
				"    j < k₀ ⇒ " +
				"    u(t₀(j)) = u₀(j) ∧ " +
				"    φ(t₀(j), v) = φ₀(j, λi:num. COND(i < N₀, v(e₀(i)), λn:num. complex_of_real(&0)))",
			"∀j:num. ∀v:(num → num → complex). " +
				"    j < k₁ ⇒ " +
				"    u(t₁(j)) = u₁(j) ∧ " +
				"    φ(t₁(j), v) = φ₁(j, λi:num. COND(i < N₁, v(e₁(i)), λn:num. complex_of_real(&0)))",
		},
		Conclusion: "C(packet_reading(E, Θ, x, G, δ, μ, N₀ + N₁, P, τ, k₀ + k₁, φ, u)) = " +
			"C(packet_reading(E, Θ, x, G, δ, μ, N₀, P₀, τ, k₀, φ₀, u₀)) + " +
			"C(packet_reading(E, Θ, x, G, δ, μ, N₁, P₁, τ, k₁, φ₁, u₁))",
	},
		"A pile of admissible tests is an admissible test, and so is a pile with more legs on the "+
			"vertical, the legs of the pile already telling the assignments apart; so the three readings are "+
			"tests. The two images are disjoint, the two numberings being one-to-one onto a set of N₀ + N₁ "+
			"indices, and likewise for the taps. The join of the two parts and the whole collection have the "+
			"same variables, legs and windows in two orders: the variables, the legs and the markers of a "+
			"packet stand in the join at the place of its number in its part, and a tap of a part after the "+
			"legs of the packets of that part. Along this renumbering the alphabets, the sectors, the sites "+
			"and the data of the markers correspond. The output of a packet reads the variables of that "+
			"packet alone, so at corresponding assignments it is the same vector in the whole collection and "+
			"in the part; a tap of a part therefore taps, in the whole collection, the letter its part gives "+
			"the outputs of the part, at the same depth. A cost does not read the numbering, so the whole "+
			"collection costs what the join costs, and the cost of a join is the sum of the two costs."),
})}
