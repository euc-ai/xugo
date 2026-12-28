// height_bound.go — the height bound on the difference test: the heights
// through which the two jets of a pair supply the windows of a conjugate of
// its near output on a band, summed over the places, and the colour that has
// at least a given height on every late band; finitely many bands of one
// colour that cover the circle of a completely split prime; the admissibility
// of the difference tests and of the tests with windows on auxiliary bands,
// and the deletion of auxiliary windows that stand at their floors; and the
// bound of the fee of the markers from below that these give, with the supply
// of those windows by the jets at a place and the recovery of the taps of the
// outputs from them at scale zero, on one test read at parameters of its own
// at each place.

package difference_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_asymptotics"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

var JetColourHeights = jetColourHeightsThm{family.Add(registry.ProofEntry{
	Name: "JetColourHeights",
	Key:  "prop_ca0529f0bae8f4e6",
	Reading: "For r below the depth drop, at every small band width δ and every late band, the " +
		"heights that the two jets of a pair supply on the conjugates of its near output add up, " +
		"over the conjugating elements σ of the group, the colours, to at least the degree times r, " +
		"so one colour has height at least r. The band is the logarithmic frequencies from t to t + " +
		"δ, in units of the scale. At a place above a prime p with the Frobenius element φ the jets " +
		"supply the window of the conjugate by σ through log p · exp(−t − δ) when φ⁻¹σ is a label " +
		"of the leaf 0 and the band divided by p lies in the near band, and through M times that, M " +
		"the number of far leaves, when φ⁻¹σ is a label of the far leaves and the band divided by p " +
		"lies in the far band. The height of the colour σ sums these over the primes and over φ, " +
		"each with the Frobenius weight of φ at p: the total weight of the places above p with that " +
		"Frobenius element, zero at a ramified prime. The sum over the colours tends to the mass of " +
		"the order profile as t grows and then δ shrinks. The hypothesis b < x keeps the far primes " +
		"below exp(t) and lets a prime meet one of the two bands only. For r < 0 every colour " +
		"serves. Nothing is asked of the base field or of the Frobenius element of the window: the " +
		"limit reads the prime number theorem alone, the Frobenius weights of an unramified prime " +
		"adding up to one over the colours. The width δ₀ depends on the window and on r, the " +
		"threshold t₀ is chosen after δ, and the colour is chosen last and may change with the band.",
	Deps: []registry.EntryLike{
		prime_asymptotics.PrimeNumberTheorem,
		galois_primes.PrimeWeightSum,
		galois_primes.UnramifiedFrobenius,
		galois_primes.RelativeGaloisGroup,
		number_field_lattice.DiscriminantRamification,
		double_window.WindowLeafLabelsDef,
		double_window.WindowOrderMassDef,
		double_window.WindowDepthDropDef,
		double_window.WindowOrderDef,
		double_window.WindowBandDef,
		double_window.WindowProfileMassDef,
		lebesgue_riemann.LebesgueIntegralInterval,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀r:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
			"𝒲.width < 𝒲.offset",
			"r < window_depth_drop(𝒲)",
		},
		Conclusion: "∃δ₀:real. " +
			"    &0 < δ₀ ∧ " +
			"    (∀δ:real. " +
			"        &0 < δ ∧ δ ≤ δ₀ ⇒ " +
			"        ∃t₀:real. ∀t:real. " +
			"            t₀ ≤ t ⇒ " +
			"            &nf_degree(𝒲.host) * r ≤ (Σ_{σ∈nf_group(𝒲.host).carrier} «height»(σ, δ, t)) ∧ " +
			"            (∃σ:permutation(complex). σ ∈ nf_group(𝒲.host).carrier ∧ r ≤ «height»(σ, δ, t)))",
		Abbrev: Abbrev{
			{Name: "height", Text: "λγ:permutation(complex). λϑ:real. λs:real. " +
				"    real_sum({p:num | nat_prime(p) ∧ &p < exp(s)}, " +
				"        λp:num. " +
				"            real_sum(nf_group(𝒲.host).carrier, " +
				"                λφ:permutation(complex). " +
				"                    nf_frob_weight(𝒲.host, φ, p) * " +
				"                    (COND(permutation_inverse(φ) * γ ∈ window_leaf_labels(𝒲, 0) ∧ " +
				"                            exp(s + ϑ - 𝒲.width) < &p, " +
				"                            &1, " +
				"                            &0) + " +
				"                        COND(permutation_inverse(φ) * γ ∈ window_leaf_labels(𝒲, 1) ∧ " +
				"                            exp(s + ϑ - 𝒲.width - 𝒲.offset) < &p ∧ " +
				"                            &p < exp(s - 𝒲.offset), " +
				"                            &window_far_leaves(𝒲.offset), " +
				"                            &0)) * " +
				"                    log(&p) * " +
				"                    exp(-(s + ϑ))))"},
		},
	},
		"Sum over the colours first. For a prime p unramified in the host field and an element φ of "+
			"its group, σ ↦ φ⁻¹σ permutes the group, so each label of the leaf 0 and each label of the "+
			"far leaves is met once; and the Frobenius weights of p add up to one over the group, each "+
			"prime above p having one Frobenius element and the weights of those primes adding up to one. "+
			"So the sum over the colours is exp(−t − δ) times the number of labels of the leaf 0 times "+
			"the sum of log p over the unramified primes between exp(t + δ − b) and exp(t), plus M times "+
			"the number of labels of the far leaves times that sum between exp(t + δ − b − x) and exp(t − "+
			"x). The ramified primes are finitely many, and by the prime number theorem the sum of log p "+
			"over the primes up to y is y + o(y): as t grows the total tends to exp(−δ) − exp(−b) times "+
			"the number of labels of the leaf 0 plus M·exp(−x) times that of the far leaves, which "+
			"increases, as δ decreases to zero, to 1 − exp(−b) times that combination of the two numbers "+
			"of labels. This is the mass of the order profile, computed from its definition label by "+
			"label: a label of the leaf 0 contributes the integral of du/u² over the near band, 1 − "+
			"exp(−b), and a label of the far leaves M times that integral over the far band, M·exp(−x)·(1 "+
			"− exp(−b)), the integral of a continuous function over an interval. The prime number theorem "+
			"is all that is read of the primes: the Frobenius elements enter through the total of their "+
			"weights at a prime, not through their distribution. The mass is the degree times the depth "+
			"drop, so for small δ the limit exceeds the degree times r; and a sum over the group, of as "+
			"many terms as the degree, that is at least the degree times r has a term at least r."),
})}

var SameColourBands = sameColourBandsThm{family.Add(registry.ProofEntry{
	Name: "SameColourBands",
	Key:  "prop_3adf70d55d6d1a48",
	Reading: "Finitely many bands of one colour cover that colour's circle. For r below the " +
		"depth drop and a finite set S of natural numbers, at every small width δ there are, for " +
		"each colour σ, a prime P(σ) outside S that splits completely in the host field, and a " +
		"number N and a threshold, such that beyond every T past the threshold some colour σ has at " +
		"most N bands [τ(j), τ(j) + δ], each beginning at or after T and each of height at least r " +
		"for σ, whose translates by the multiples of log P(σ) cover the line. The colour and the " +
		"bands depend on T; the primes and N do not. The height of a colour on a band is the sum of " +
		"JetColourHeights, written out again. The set S is given before the primes are chosen, " +
		"which is how the primes avoid the finitely many that do not separate the values of given " +
		"outputs. Each colour has a circle of its own, of the period log P(σ), and the cover comes " +
		"from one approximation on all the circles at once. Nothing is asked of the base field or " +
		"of the Frobenius element of the window, and the bands may be taken to begin inside [T, T + " +
		"L + δ/8] for a length L that does not depend on T, which the statement does not record.",
	Deps: []registry.EntryLike{
		JetColourHeights,
		phase_schedule.SplitPhaseCover,
		galois_primes.RelativeGaloisGroup,
		real_archimedean.NaturalFloor,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀r:real. ∀S:set(num).",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
			"𝒲.width < 𝒲.offset",
			"r < window_depth_drop(𝒲)",
			"finite(S)",
		},
		Conclusion: "∃δ₀:real. " +
			"    &0 < δ₀ ∧ " +
			"    (∀δ:real. " +
			"        &0 < δ ∧ δ ≤ δ₀ ⇒ " +
			"        ∃P:(permutation(complex) → num). ∃N:num. ∃t₀:real. " +
			"            (∀σ:permutation(complex). " +
			"                σ ∈ nf_group(𝒲.host).carrier ⇒ nf_split(𝒲.host, P(σ)) ∧ P(σ) ∉ S) ∧ " +
			"            (∀T:real. " +
			"                t₀ ≤ T ⇒ " +
			"                ∃σ:permutation(complex). ∃J:num. ∃τ:(num → real). " +
			"                    σ ∈ nf_group(𝒲.host).carrier ∧ " +
			"                    J ≤ N ∧ " +
			"                    (∀j:num. j < J ⇒ T ≤ τ(j) ∧ r ≤ «height»(σ, δ, τ(j))) ∧ " +
			"                    (∀v:real. ∃j:num. ∃m:int. " +
			"                        j < J ∧ " +
			"                        τ(j) ≤ v + real_of_int(m) * log(&P(σ)) ∧ " +
			"                        v + real_of_int(m) * log(&P(σ)) ≤ τ(j) + δ)))",
		Abbrev: Abbrev{
			{Name: "height", Text: "λγ:permutation(complex). λϑ:real. λs:real. " +
				"    real_sum({p:num | nat_prime(p) ∧ &p < exp(s)}, " +
				"        λp:num. " +
				"            real_sum(nf_group(𝒲.host).carrier, " +
				"                λφ:permutation(complex). " +
				"                    nf_frob_weight(𝒲.host, φ, p) * " +
				"                    (COND(permutation_inverse(φ) * γ ∈ window_leaf_labels(𝒲, 0) ∧ " +
				"                            exp(s + ϑ - 𝒲.width) < &p, " +
				"                            &1, " +
				"                            &0) + " +
				"                        COND(permutation_inverse(φ) * γ ∈ window_leaf_labels(𝒲, 1) ∧ " +
				"                            exp(s + ϑ - 𝒲.width - 𝒲.offset) < &p ∧ " +
				"                            &p < exp(s - 𝒲.offset), " +
				"                            &window_far_leaves(𝒲.offset), " +
				"                            &0)) * " +
				"                    log(&p) * " +
				"                    exp(-(s + ϑ))))"},
		},
	},
		"Take the threshold width of the heights of the colours. For a width δ below it, number the "+
			"elements of the group and take the primes and the length L of the simultaneous "+
			"approximation at the precision δ/8, one circle for each colour, outside S (SplitPhaseCover "+
			"at the host field, with as many circles as the group has elements). Each colour has a "+
			"circle of its own, of the period log P(σ), and the approximation serves all of them at "+
			"once, which is what the cover rests on. For T past the threshold of the heights take the "+
			"grid points T + i·δ/8 up to the first one beyond T + L, and give each a colour of height "+
			"at least r on the band that begins at it. If the bands of every colour missed a point y(σ) "+
			"of its circle, the approximation at the targets y(σ) − δ/2 would give a point of [T, T + "+
			"L] and so a grid point within δ/16 of it, at which the band of its own colour holds a "+
			"translate of the missed point of that colour, a contradiction. So the bands of one colour "+
			"cover its circle, and the grid has at most 8L/δ + 2 points whatever T is."),
})}

var DifferenceBandTestOn = differenceBandTestOnThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBandTestOn",
	Key:  "prop_aa212446aec54e12",
	Reading: "At every large calibration integer the table of the difference tests of a two-letter " +
		"array, at every dilation of its background and all depths of its taps, so every difference " +
		"test at all real values of its parameters, and the tests with windows on auxiliary bands, for " +
		"a label of the group of the host field at each band and bands of positive ends, are marker " +
		"tests over the host field with sector ends in the given set: admissible and integral, with " +
		"every window read across the whole sector of its type at a top constant on its rectangle, a " +
		"marker by its packet and an auxiliary window by its definition. The zero-scale cost, the " +
		"comparison systems, domination, the marker cost and the place-wise inequality read them. No " +
		"sign is asked of a parameter: a test dilated by zero or by a negative factor is a test. The " +
		"hypotheses on the labels and the bands concern the test with bands only. Of the array the " +
		"claim reads the batch ring and that its packets are packets of the tree, each of which has a " +
		"shadow frame, and the labels in the group of the host field make the numerators of the " +
		"auxiliary windows integral. It holds at the position g = 0 and with no band as well.",
	Deps: []registry.EntryLike{
		marked_system.PacketShadowExists,
		window_product_formula.WindowTestScaleOn,
		window_product_formula.WindowMarkerTestOnDef,
		DifferenceTableDef,
		DifferenceTestDef,
		DifferenceBandTestDef,
		marked_system.LiteralVectorDef,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
		},
		Conclusion: "∃G₀:num. " +
			"∀Θ:set(real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀B P:(num → tree_packet). " +
			"∀L a:num. " +
			"∀s:real. " +
			"∀w:(num → real). " +
			"∀β:(num → real). " +
			"∀t u:real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real). " +
			"    G₀ ≤ G ∧ difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ⇒ " +
			"    window_marker_test_on(𝒲.host, " +
			"        Θ, " +
			"        difference_table(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, s, w)) ∧ " +
			"    ((∀i:num. " +
			"            i < J ⇒ e(i) ∈ nf_group(𝒲.host).carrier ∧ &0 < fst(I(i)) ∧ fst(I(i)) < snd(I(i))) ⇒ " +
			"        window_marker_test_on(𝒲.host, " +
			"            Θ, " +
			"            difference_band_test(𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                P, " +
			"                g, " +
			"                L, " +
			"                a, " +
			"                s, " +
			"                β, " +
			"                t, " +
			"                u, " +
			"                J, " +
			"                e, " +
			"                I, " +
			"                z)))",
	},
		"Each packet of the array has a shadow frame, an admissible test without readings that taps "+
			"its leaves and its literal output at the origin. With its markers it is still admissible: a "+
			"marker reads a leaf tapped by its leg across the whole sector of the leaf, whose ends are "+
			"among the slopes of the batch ring, on a band of positive ends, with the denominator one, "+
			"images under an automorphism of entries of vectors of integers for numerators, and a "+
			"constant top. A pile of admissible tests on separate variables is admissible, a dilation by "+
			"any real factor keeps it so, and so do more legs on the vertical at any depths, the legs of "+
			"the pile already telling the assignments apart; a difference test is the table at the "+
			"depths of its parameters. An auxiliary window names the leg of the literal tap of a tensor "+
			"row, on the vertical. The letter tapped there is a function of the outputs of the packets, "+
			"which depend on variables of the sector of the root alone, and it stands for one vector of "+
			"integers, the encoding being injective on such vectors; so the numerators are images of "+
			"integers under an automorphism of the host field, the denominator is one, the band has "+
			"positive ends, the top is constant and the sector of the root has its ends among the "+
			"slopes. A marker and an auxiliary window are each read across the sector that is their "+
			"type, and a dilation multiplies a constant top by its factor, so the tests are marker tests."),
})}

var DifferenceBandTestEmpty = differenceBandTestEmptyThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBandTestEmpty",
	Key:  "prop_5d40353cb382d053",
	Reading: "Auxiliary windows whose tops do not exceed their floors change nothing: the test " +
		"with windows on J bands, every z(i) at most zero, has the zero-scale cost of the " +
		"difference test at the same parameters and, in a comparison system at any scale, its value " +
		"in every system of every population and its mean values. The floor of an auxiliary window " +
		"is the depth of the row it reads, so z(i) ≤ 0 says that the window reads no more than the " +
		"tap of the row. The two tests are different records, the test with bands carrying J · 2^(G " +
		"− 1) · n more windows, n the batch size; with J = 0 they still differ in what stands " +
		"beyond their last window, and the claim is that no cost or value reads it. Admissibility " +
		"carries the claim: it is the deletion of windows at their floors read at the test with " +
		"bands, which the array makes a test at every large calibration integer. The fee is not " +
		"part of the claim, the test with bands carrying the fees of its auxiliary windows besides.",
	Deps: []registry.EntryLike{
		DifferenceBandTestOn,
		window_product_formula.WindowTestEmptyWindows,
		window_product_formula.WindowZeroCostDef,
		window_product_formula.WindowComparisonDef,
		window_product_formula.WindowTestValuesDef,
		window_product_formula.WindowTestValueDef,
		window_product_formula.WindowTestProbeDef,
		window_product_formula.WindowTestOnDef,
		probe_lattice.ProbeListAttachDef,
		DifferenceBandTestDef,
		number_field_places.PrimesAboveNonempty,
		tensor_window.RescaledSystemOn,
		probe_limit.UltraClassOrder,
		ultrafilter.UltraOnDef,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀κ:real. " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀B P:(num → tree_packet). " +
			"∀L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u:real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, κ, Ω, Ψ) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    (∀i:num. " +
			"        i < J ⇒ " +
			"        e(i) ∈ nf_group(𝒲.host).carrier ∧ &0 < fst(I(i)) ∧ fst(I(i)) < snd(I(i)) ∧ z(i) ≤ &0) ⇒ " +
			"    C(difference_band_test(𝒲.host, " +
			"            Θ, " +
			"            𝒲.offset, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            F, " +
			"            P, " +
			"            g, " +
			"            L, " +
			"            a, " +
			"            s, " +
			"            β, " +
			"            t, " +
			"            u, " +
			"            J, " +
			"            e, " +
			"            I, " +
			"            z)) = " +
			"    C(difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, s, β, t, u)) ∧ " +
			"    (∀q:num. ∀W:set(complex). " +
			"        nat_prime(q) ∧ W ∈ nf_above(𝒲.host, q) ⇒ " +
			"        (∀Z:(num → window_system(num)). " +
			"            Z ∈ Ω(W) ⇒ " +
			"            window_test_value(V, " +
			"                Z, " +
			"                difference_band_test(𝒲.host, " +
			"                    Θ, " +
			"                    𝒲.offset, " +
			"                    G, " +
			"                    δ, " +
			"                    μ, " +
			"                    F, " +
			"                    P, " +
			"                    g, " +
			"                    L, " +
			"                    a, " +
			"                    s, " +
			"                    β, " +
			"                    t, " +
			"                    u, " +
			"                    J, " +
			"                    e, " +
			"                    I, " +
			"                    z)) = " +
			"            window_test_value(V, " +
			"                Z, " +
			"                difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, s, β, t, u))) ∧ " +
			"        difference_test_value(V, " +
			"            Ψ, " +
			"            G, " +
			"            difference_band_test(𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                P, " +
			"                g, " +
			"                L, " +
			"                a, " +
			"                s, " +
			"                β, " +
			"                t, " +
			"                u, " +
			"                J, " +
			"                e, " +
			"                I, " +
			"                z), " +
			"            W) = " +
			"        difference_test_value(V, " +
			"            Ψ, " +
			"            G, " +
			"            difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, s, β, t, u), " +
			"            W))",
	},
		"The test with bands is admissible, its auxiliary windows are the last of its windows and have "+
			"the denominator one, and the top of each is the depth of the row tap it names plus z(i), at "+
			"most that depth. So they can be deleted: the test with only its first windows, as many as the "+
			"difference test has, has the same cost, the same value in every system of a population and the "+
			"same mean values. That shorter test and the difference test have one body and the same masks, "+
			"and their windows agree up to the last; they differ only in the entries of the window tables "+
			"beyond it. The values of a test at the indices of a system are the cone value of its body plus "+
			"the joint cost of its readings attached one after another, as many as it has masks and "+
			"windows, which reads no entry beyond the last. So the two tests are admissible together and "+
			"have the same values at every index, hence one value in every system: this step is by the "+
			"definitions alone, the two records agreeing in every entry below their last window. For the "+
			"cost take a prime of the host field above 2 (PrimesAboveNonempty) and the system of scale zero "+
			"there that gives every admissible test its cost: the two costs are limits of one sequence "+
			"along the ultrafilter of that system (RescaledSystemOn), and a sequence has one limit along an "+
			"ultrafilter, two constants of one class being equal because the empty set is not large "+
			"(UltraClassOrder). A mean reads a bounded function through its values on the population."),
})}

var TemplateHeightBound = templateHeightBoundThm{family.Add(registry.ProofEntry{
	Name: "TemplateHeightBound",
	Key:  "prop_83b8f84381da2f63",
	Reading: "The height bound on the difference test: the fee of its markers is at least the cost " +
		"less the mean values of the test read at each prime of a finite set at parameters of its own, " +
		"plus the depth drop times a bracket of three of its costs. On a two-letter array paired at the " +
		"position g ≥ 1, in a comparison system at the scale of the stage, let each prime W of a finite " +
		"set S of primes of the host field read the test at parameters (σ(W), β(W), τ(W), υ(W)), and " +
		"let a further test have parameters (s₀, β₀, t₀, u₀) such that those of the primes, weighted by " +
		"their local weights, and the further ones add up to c₀ times the parameters (1, 1, 0, 0) of " +
		"the test with the residues one unit above their pairs. Then c₀ times the cost of that test, " +
		"less the cost of the further test, less the weighted mean values at the primes, plus the depth " +
		"drop times the bracket, twice the cost of that test less its cost with the pairs lowered by " +
		"one and less its cost with the differences raised by one, is at most the fee of the markers. " +
		"The costs, the values and the fee are for one pair. The raises of the residues are constrained " +
		"at the prefix primes alone: a difference test reads a raise at the members of F and nowhere " +
		"else, the entries beyond its last leg included, so the constraint makes the weighted sum of " +
		"the tests, formed entry by entry, c₀ times the test with the residues one unit above their " +
		"pairs. The number c₀ may have either sign and the weights need not total one. With S empty, c₀ " +
		"= 0 and the further test at the origin the claim bounds the depth drop times the bracket by " +
		"the fee. No auxiliary window occurs: the bands are chosen in the proof, and their fees tend to " +
		"zero. The load is carried by the relation on the raises at the prefix primes, by g ≥ 1 and by " +
		"the comparison system being at the scale of the stage. The depth drop multiplies the bracket " +
		"as a constant of the window, positive under the hypotheses on the window, and with the bracket " +
		"left out the claim follows from the second part of WindowPlaceHeights.",
	Deps: []registry.EntryLike{
		SameColourBands,
		JetBandSupply,
		ZeroScaleBandRecovery,
		DifferenceBandTestOn,
		DifferenceBandTestEmpty,
		DifferenceTopDef,
		window_product_formula.WindowPlaceHeights,
		window_product_formula.WindowMoveSubadditive,
		window_product_formula.WindowTestDomination,
		number_field_lattice.DiscriminantRamification,
		galois_primes.UnramifiedFrobenius,
		galois_primes.PrimeWeightSum,
		DifferenceTestFeeDef,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀B P:(num → tree_packet). " +
			"∀L a:num. " +
			"∀S:set(set(complex)). " +
			"∀σ τ υ:(set(complex) → real). " +
			"∀β:(set(complex) → num → real). " +
			"∀β₀:(num → real). " +
			"∀s₀ t₀ u₀ c₀:real. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, difference_scale(Y, g), Ω, Ψ) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    1 ≤ g ∧ " +
			"    finite(S) ∧ " +
			"    (∀W:set(complex). W ∈ S ⇒ nf_prime(𝒲.host, W)) ∧ " +
			"    (Σ_{W∈S} nf_weight(𝒲.host, W) * σ(W)) + s₀ = c₀ ∧ " +
			"    (∀n:num. n ∈ F ⇒ (Σ_{W∈S} nf_weight(𝒲.host, W) * β(W, n)) + β₀(n) = c₀) ∧ " +
			"    (Σ_{W∈S} nf_weight(𝒲.host, W) * τ(W)) + t₀ = &0 ∧ " +
			"    (Σ_{W∈S} nf_weight(𝒲.host, W) * υ(W)) + u₀ = &0 ⇒ " +
			"    c₀ * " +
			"    difference_test_cost(C, " +
			"        G, " +
			"        difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, &1, λn:num. &1, &0, &0)) - " +
			"    difference_test_cost(C, " +
			"        G, " +
			"        difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, s₀, β₀, t₀, u₀)) - " +
			"    (Σ_{W∈S} nf_weight(𝒲.host, W) * " +
			"        difference_test_value(V, " +
			"            Ψ, " +
			"            G, " +
			"            difference_test(𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                P, " +
			"                g, " +
			"                L, " +
			"                a, " +
			"                σ(W), " +
			"                β(W), " +
			"                τ(W), " +
			"                υ(W)), " +
			"            W)) + " +
			"    window_depth_drop(𝒲) * " +
			"    (&2 * " +
			"        difference_test_cost(C, " +
			"            G, " +
			"            difference_test(𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                P, " +
			"                g, " +
			"                L, " +
			"                a, " +
			"                &1, " +
			"                λn:num. &1, " +
			"                &0, " +
			"                &0)) - " +
			"        difference_test_cost(C, " +
			"            G, " +
			"            difference_test(𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                P, " +
			"                g, " +
			"                L, " +
			"                a, " +
			"                &1, " +
			"                λn:num. &1, " +
			"                -(&1), " +
			"                &0)) - " +
			"        difference_test_cost(C, " +
			"            G, " +
			"            difference_test(𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                P, " +
			"                g, " +
			"                L, " +
			"                a, " +
			"                &1, " +
			"                λn:num. &1, " +
			"                &0, " +
			"                &1))) ≤ " +
			"    difference_test_fee(𝒲.host, " +
			"        G, " +
			"        difference_scale(Y, g), " +
			"        difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, &1, λn:num. &1, &0, &0))",
	},
		"Fix r below the depth drop, positive, and a small band width, and for the outputs of the "+
			"array completely split primes that separate the values of their coordinates. Beyond any T "+
			"take bands of one colour that cover that colour's circle, each of height at least r, at "+
			"most a fixed number of them, and add their windows to the test at their floors, which "+
			"changes no cost and no value. The primes of the host field above the primes that meet a "+
			"band are, for T large, unramified, outside S and of heights at most one; at each of them "+
			"read the test dilated by R with the differences raised by one and the tops at the heights "+
			"the jets supply through it, whose mean value there is at most its cost with the tops at the "+
			"floors. The place-wise inequality for these primes and those of S, from the further test as "+
			"the starting vector, bounds the cost of the weighted sum, less the cost of the further "+
			"test, less the mean values, by the fee of the markers plus that of the bands. The weighted "+
			"sum has every top at least r and the differences raised by the total weight w of the "+
			"auxiliary primes, which is at least r, so by the recovery at scale zero it costs at least "+
			"the test with the pairs raised by r. Adding r times the test with the pairs lowered and r "+
			"times the test with the differences raised, by subadditivity, and cancelling the multiples "+
			"of the cost of the test, leaves c₀ times that cost, r times the bracket, and w times an "+
			"increment, from R to R + (c₀ + 2r)/w, of the function f(t), the cost of the test dilated by "+
			"t with the differences raised by one, less t times the cost of the test. That function is "+
			"convex and does not increase, and it is bounded below, so the increment is at least zero "+
			"when c₀ + 2r is negative and otherwise at least −(c₀ + 2r)/R times a constant. Let R grow, "+
			"then T, the fee of the bands decaying like exp(−T), then let r increase to the depth drop."),
})}
