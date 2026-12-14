package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/exterior_basis"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/sets/representative_host"
	"github.com/euc-ai/xugo/library/proofs/topology/cat_comparison"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var FermionFactors = fermionFactorsThm{family.Add(registry.ProofEntry{
	Name: "FermionFactors",
	Key:  "prop_e995afc84a52dcd",
	Reading: "On finite occupation states the Laurent supercommutator and the " +
		"truncated mode sum recover the signed binomial minor coefficient by " +
		"coefficient. The two shifted channels factor the identity over the integers.",
	Deps: []registry.EntryLike{
		exterior_basis.ExteriorAnticommutator,
		exterior_basis.CreateContractIn,
		exterior_basis.MaskLevelCard,
	},
	Build: family.Card(Statement{
		Binders: "∀h k s:real.",
		Hypotheses: []string{
			"&0 < h",
			"&0 < k",
			"|s| < h + k",
		},
		Conclusion: "(∀e:real. " +
			"    &0 < e ⇒ " +
			"    ∃N:num. ∀n:num. " +
			"        N ≤ n ⇒ " +
			"        crossing_matrices(occupation_count(h * &n), " +
			"            occupation_count(k * &n), " +
			"            occupation_count((h + k + s + e) * &n), " +
			"            occupation_count((h + k - s + e) * &n))) ∧ " +
			"(∃Y:(set(num) → int → set(num) → set(num) → int). ∃P:(set(num) → set(num) → int). " +
			"    fock_modes(Y) ∧ " +
			"    fock_minor(P) ∧ " +
			"    (∀I J U V:set(num). ∀s₁:int. ∀L:num. " +
			"        finite(I) ∧ " +
			"        finite(J) ∧ " +
			"        finite(U) ∧ " +
			"        finite(V) ∧ " +
			"        0 < card(I) ∧ " +
			"        card(I) = card(J) ∧ " +
			"        2 * L + 2 = fock_weight(I) + fock_weight(J) ⇒ " +
			"        ∃N:num. ∀n:num. " +
			"            N ≤ n ⇒ " +
			"            U ∈ fock_cut(n) ∧ " +
			"            V ∈ fock_cut(n) ∧ " +
			"            (-int_of_num(1)) ^ (binomial(card(I), 2) + Σ_{i∈I} i) * " +
			"            P(I, J) * " +
			"            COND(U = V, int_of_num(1), int_of_num(0)) = " +
			"            Σ_{a<L + 1} (-int_of_num(1)) ^ a * " +
			"            int_of_num(binomial(L, a)) * " +
			"            (Σ_{Z∈fock_cut(n)} Y(I, int_of_num(a) - s₁ - int_of_num(L + 1), U, Z) * " +
			"                Y(J, s₁ - int_of_num(a), Z, V) - " +
			"                (-int_of_num(1)) ^ (card(I) * card(J)) * " +
			"                Σ_{Z∈fock_cut(n)} Y(J, s₁ - int_of_num(a), U, Z) * " +
			"                Y(I, int_of_num(a) - s₁ - int_of_num(L + 1), Z, V)) ∧ " +
			"            (fock_weight(U) = fock_weight(V) ⇒ " +
			"                (-int_of_num(1)) ^ (binomial(card(I), 2) + Σ_{i∈I} i) * " +
			"                P(I, J) * " +
			"                COND(U = V, int_of_num(1), int_of_num(0)) = " +
			"                Σ_{a<L + 1} (-int_of_num(1)) ^ a * " +
			"                int_of_num(binomial(L, a)) * " +
			"                (Σ_{Z∈fock_cut(n)} fock_eval(Y, I, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) - " +
			"                    (-int_of_num(1)) ^ (card(I) * card(J)) * " +
			"                    Σ_{Z∈fock_cut(n)} Y(J, s₁ - int_of_num(a), U, Z) * " +
			"                    fock_eval(Y, I, Z, V)))))",
	},
		"G18 · §16 · Shared/SpectralBooks/Extraction. Expand the increasing word by creation "+
			"on the output and contraction on the input, counting earlier occupied sites for the "+
			"signs. In the Wick expansion multiplication by the pole factor cancels every partial "+
			"contraction, leaving the signed determinant. For a fixed exponent enlarge the cutoff "+
			"until both orders stabilize. Homogeneity selects the two complementary modes and "+
			"kills unequal weights. Use the integral left inverse of the Pascal pairing and "+
			"absorb the polynomial block overhead in the slack before changing fields."),
})}

var EnergyRates = energyRatesThm{family.Add(registry.ProofEntry{
	Name: "EnergyRates",
	Key:  "prop_11d85e9ee7a86b9b",
	Reading: "For singly occupied levels i+1/2 the cumulative state count D(H) satisfies log " +
		"D(H)/√H → 2√A, where A is the integral of log(1+exp(−x)) over the positive half-line.",
	Deps: []registry.EntryLike{
		integral_convergence.DominatedConvergence,
	},
	Build: family.Card(
		"real_limit_at_pos_infinity(λh:real. log(&occupation_count(h)) / real_sqrt(h), "+
			"    &2 * real_sqrt(lebesgue_integral(λx:real. COND(&0 ≤ x, log(&1 + exp(-x)), &0))))",
		"G19 · §16 · Shared/SpectralBooks/Energy. Expand the partition product and compare "+
			"the sum with its integral. An exponential tilt bounds the two tails of the energy "+
			"window for the lower estimate. The partition sum gives the upper estimate "+
			"directly. Round energy and shift on the n² scale and convert to base-two rates."),
})}

var ShiftedCrossing = shiftedCrossingThm{family.Add(registry.ProofEntry{
	Name: "ShiftedCrossing",
	Key:  "prop_624682b5d53471d3",
	Reading: "Two wires with positive input bit rates t and u admit integral decompositions " +
		"with intermediate bit rates tending to √(t²+u²+δ) and √(t²+u²−δ) whenever ∣δ∣<t²+u².",
	Deps: []registry.EntryLike{
		FermionFactors,
		EnergyRates,
	},
	Build: family.Card(Statement{
		Binders: "∀t u s:real.",
		Hypotheses: []string{
			"&0 < t",
			"&0 < u",
			"|s| < t ^ 2 + u ^ 2",
		},
		Conclusion: "∃a b p q:(num → num). " +
			"    (∀i:num. " +
			"        0 < i ⇒ " +
			"        0 < a(i) ∧ " +
			"        0 < b(i) ∧ " +
			"        0 < p(i) ∧ " +
			"        0 < q(i) ∧ " +
			"        crossing_matrices(a(i), b(i), p(i), q(i))) ∧ " +
			"    (λi:num. log(&a(i)) / (&i * log(real_of_num(2)))) ⟶ t ∧ " +
			"    (λi:num. log(&b(i)) / (&i * log(real_of_num(2)))) ⟶ u ∧ " +
			"    (λi:num. log(&p(i)) / (&i * log(real_of_num(2)))) ⟶ real_sqrt(t ^ 2 + u ^ 2 + s) ∧ " +
			"    (λi:num. log(&q(i)) / (&i * log(real_of_num(2)))) ⟶ real_sqrt(t ^ 2 + u ^ 2 - s)",
	},
		"G15 · §16 · Tensor/WireGeometry/Crossing. Use G19 to set the energy cutoff and shift, then "+
			"apply G18 for the finite matrix identities. Divide the logarithms of both input sizes and "+
			"both intermediate dimensions by n log 2. The strict shift bound makes both radicands positive."),
})}

var TightSector = tightSectorThm{family.Add(registry.ProofEntry{
	Name: "TightSector",
	Key:  "prop_e9a4c5a30c234dc1",
	Reading: "A wire-distance family obeys the squared CAT(0) comparison. If some finite planar " +
		"table is absent, distances from a segment point to a third point satisfy the tripod equality.",
	Deps: []registry.EntryLike{
		ShiftedCrossing,
		tensor_spectrum_geometry.JointMotion,
		representative_host.RepresentativeHost,
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). " +
			"∀n:num. " +
			"∀d:(num → num → real). " +
			"∀x y z w:num. " +
			"∀t:real.",
		Hypotheses: []string{
			"wire_family(W)",
			"W(n, d)",
			"x < n",
			"y < n",
			"z < n",
			"w < n",
			"&0 ≤ t",
			"t ≤ &1",
			"d(x, z) = t * d(x, y)",
			"d(z, y) = (&1 - t) * d(x, y)",
		},
		Conclusion: "d(w, z) ^ 2 ≤ " +
			"(&1 - t) * d(w, x) ^ 2 + t * d(w, y) ^ 2 - t * (&1 - t) * d(x, y) ^ 2 ∧ " +
			"(¬wire_flat(W) ⇒ d(w, z) = max(d(w, x) - d(x, z), d(w, y) - d(y, z)))",
	},
		"G21 · §16 · Tensor/WireGeometry/Comparison. Realize a geodesic space by "+
			"compactness. Keep radial distances and the designated segment fixed while "+
			"minimizing other distances. Rescaling forces exact dilation on pairs of rays. "+
			"Extend the sector to a seminormed plane and apply shifted crossing to force a "+
			"quadratic form. Glue the two sectors. Without a flat plane the rank is at most one."),
})}

var WireMetricLaws = wireMetricLawsThm{family.Add(registry.ProofEntry{
	Name: "WireMetricLaws",
	Key:  "prop_d172250d9cef904a",
	Reading: "Spectral wire prices obey the shifted crossing inequality. In a closed family " +
		"admitting segment insertions, squared distance satisfies the quadratic segment bound.",
	Deps: []registry.EntryLike{
		ShiftedCrossing,
		tensor_spectrum_geometry.JointMotion,
		TightSector,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀M:set(B). ∀H:(site_tensor(A, B) → real). ∀n:num. ∀x:(num → B).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, M, H)",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"∀i:num. i < n ⇒ x(i) ∈ M",
		},
		Conclusion: "wire_crossing(n, λi:num. λj:num. price_distance(R, H, x(i), x(j))) ∧ " +
			"(∀W:(num → (num → num → real) → bool). ∀m:num. ∀d:(num → num → real). ∀i j k l:num. ∀t:real. " +
			"    wire_family(W) ∧ " +
			"    W(m, d) ∧ " +
			"    i < m ∧ " +
			"    j < m ∧ " +
			"    k < m ∧ " +
			"    l < m ∧ " +
			"    &0 ≤ t ∧ " +
			"    t ≤ &1 ∧ " +
			"    d(i, k) = t * d(i, j) ∧ " +
			"    d(k, j) = (&1 - t) * d(i, j) ⇒ " +
			"    d(l, k) ^ 2 ≤ (&1 - t) * d(l, i) ^ 2 + t * d(l, j) ^ 2 - t * (&1 - t) * d(i, j) ^ 2)",
	},
		"G16 · §16 · Tensor/WireGeometry/Comparison. Attach the two middle wires to the "+
			"candidate endpoints in each channel. Apply the ordinary sum estimate, divide by "+
			"the scale and let the overhead vanish to recover the offset in the two square "+
			"roots. Apply G21 to the resulting wire law with the prescribed segment fraction."),
})}

var ConstrainedKirszbraun = constrainedKirszbraunThm{family.Add(registry.ProofEntry{
	Name: "ConstrainedKirszbraun",
	Key:  "prop_e4327d44864df4e2",
	Reading: "A marked wire table dominated by a scaled planar distance extends " +
		"along any finite injection with the same bound and all marked entries preserved.",
	Deps: []registry.EntryLike{
		WireMetricLaws,
		cat_comparison.CATComparison,
		compact.CompactFip,
	},
	Build: family.Card(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). " +
			"∀C:(num → (num → num → real) → (A → num) → bool). " +
			"∀n m:num. " +
			"∀d x:(num → num → real). " +
			"∀p:(A → num). " +
			"∀f:(num → num). " +
			"∀a:real.",
		Hypotheses: []string{
			"marked_wires(W, C)",
			"C(n, d, p)",
			"0 < n",
			"&0 ≤ a",
			"∀i:num. i < n ⇒ f(i) < m",
			"∀i j:num. i < n ∧ j < n ∧ f(i) = f(j) ⇒ i = j",
			"∀i:num. i < m ⇒ vec⟨2⟩(&0, x(i))",
			"∀i j:num. i < n ∧ j < n ⇒ d(i, j) ≤ a * dist⟨2⟩(x(f(i)), x(f(j)))",
		},
		Conclusion: "∃D:(num → num → real). " +
			"    C(m, D, λz:A. f(p(z))) ∧ " +
			"    (∀i j:num. i < n ∧ j < n ⇒ D(f(i), f(j)) = d(i, j)) ∧ " +
			"    (∀i j:num. i < m ∧ j < m ⇒ D(i, j) ≤ a * dist⟨2⟩(x(i), x(j)))",
	},
		"G17 · §16 · Tensor/WireGeometry/Kirsz. For a single new point intersect the closed "+
			"constraints inside the bounded distance box. At a closest feasible point move "+
			"towards the tight constraints by a marked segment insertion. The squared comparison "+
			"in G16 and the Euclidean squared-distance identity rule out positive separation. "+
			"Induct on the number of missing points and pull back by the final enumeration."),
})}

var NonTreeFlat = nonTreeFlatThm{family.Add(registry.ProofEntry{
	Name: "NonTreeFlat",
	Key:  "prop_e4761c85d96e3282",
	Reading: "A wire-distance family with a strict violation of the tree " +
		"four-point condition realizes every finite Euclidean plane distance table.",
	Deps: []registry.EntryLike{
		WireMetricLaws,
		TightSector,
	},
	Build: family.Card(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀n:num. ∀d:(num → num → real). ∀x y z w:num.",
		Hypotheses: []string{
			"wire_family(W)",
			"W(n, d)",
			"x < n",
			"y < n",
			"z < n",
			"w < n",
			"max(d(x, y) + d(z, w), d(x, w) + d(y, z)) < d(x, z) + d(y, w)",
		},
		Conclusion: "wire_flat(W)",
	},
		"G20 · §16 · Tensor/WireGeometry/Comparison. Assume a plane table is missing. Insert a "+
			"point on xy at distance (xz−yz+xy)/2 from x. Apply the tripod alternatives of G21 to z "+
			"and w separately. The triangle inequality contradicts the strict four-point violation."),
})}
