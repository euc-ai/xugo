// raw_prime_data.go — the data the estimates at the active primes of a raw
// packet are stated over: the term of the tree of gates; the frame of a raw
// packet with its digit modulus and its active primes; the calibrated window
// system of a rescaled limit; the set of angles that holds the ends of the
// sectors of a tree at a pitch and a depth, and the dense set of angles that
// holds them at the calibration integer and the height; the convolution tree
// codes of a depth and a digit count, and the convolution tree coding of one
// prime's digits that adds the groups and gates of the tree to them; and the
// residue field of a prime with its convolution codes of every length.

package marked_system

import (
	"github.com/euc-ai/xugo/library/registry"
)

// TreeGateDef — the term of the tree of gates of depth n at the pitch η over
// the index type D, with the root gate γ into the group Y and the far gate
// β(a, i) into the group X(a, i) at the node (a, i): the gate γ, with the
// sector of the root, of the leaf 0 and of the far side, the complete binary
// tree of the gates β under the upper child of the root. Every gate and
// group is the same at every index.
var TreeGateDef = treeGateDefThm{family.Define(registry.DefEntry{
	Name:  "TreeGateDef",
	Key:   "prop_677a94486f485272",
	Const: "tree_gate",
	Type: "real → " +
		"num → " +
		"(num → num → num) → " +
		"group_ops(num) → " +
		"(num → num → num → num → num) → " +
		"(num → num → group_ops(num)) → " +
		"gate_term(D)",
	Deps: []registry.EntryLike{RootSectorDef, FarGateDef},
	Equations: []string{
		"∀η:real. " +
			"∀n:num. " +
			"∀γ:(num → num → num). " +
			"∀Y:group_ops(num). " +
			"∀β:(num → num → num → num → num). " +
			"∀X:(num → num → group_ops(num)). " +
			"    tree_gate(η, n, γ, Y, β, X) = " +
			"    term_gate(λz:D. γ, " +
			"        λz:D. Y, " +
			"        root_sector(η), " +
			"        term_leaf(0), " +
			"        far_gate(η, λa i:num. λz:D. β(a, i), λa i:num. λz:D. X(a, i), n, 0, 0))",
	},
	Reading: "At an active prime of a raw packet it is the tree of the convolution gates " +
		"of the prime, read at the pitch of the calibration integer and the depth of the window.",
})}

// RawPrimeFrameDef — Q is a raw packet of the tree of the height x over the
// number field K at the calibration integer G, with the batch ring (δ, μ) on
// the angles Θ, the digit frame (T, p, d, a₁, a₂), the modulus M of its low
// digits at the width index j and the set S of its active primes: K is a
// number-field host, (δ, μ) is a batch ring, Q is a tree packet and raw for
// the digits (p, d, M), the batch is nonzero, (T, p, d, a₁, a₂, δ) is a digit
// frame, M is the raw modulus at the width index j, and S is the set of the
// primes of K at which the output has a digit.
var RawPrimeFrameDef = rawPrimeFrameDefThm{family.Define(registry.DefEntry{
	Name:  "RawPrimeFrameDef",
	Key:   "prop_18b0d3f71f4f9af1",
	Const: "raw_prime_frame",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"tree_packet → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"set(set(complex)) → " +
		"bool",
	Deps: []registry.EntryLike{
		CalibrationBatchDef,
		BatchRingOnDef,
		TreePacketOnDef,
		PacketRawDef,
		DigitFrameDef,
		RawModulusDef,
		RawDigitsDef,
	},
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀Q:tree_packet. " +
			"∀p d:num. " +
			"∀T:set(num). " +
			"∀a₁ a₂ j M:num. " +
			"∀S:set(set(complex)). " +
			"    raw_prime_frame(K, Θ, x, G, δ, μ, Q, p, d, T, a₁, a₂, j, M, S) ⇔ " +
			"    nf_host(K) ∧ " +
			"    batch_ring_on(K, Θ, x, G, δ, μ) ∧ " +
			"    tree_packet_on(K, x, G, Q) ∧ " +
			"    packet_raw(K, x, G, p, d, M, μ, Q) ∧ " +
			"    calibration_batch(G) ≠ 0 ∧ " +
			"    digit_frame(K, x, G, T, p, d, a₁, a₂, δ) ∧ " +
			"    M = raw_modulus(x, T, p, a₁, a₂, j) ∧ " +
			"    S = {P:set(complex) | nf_prime(K, P) ∧ 0 < raw_digits(K, G, p, d, M, P)}",
	},
	Reading: "It is the common hypothesis of the estimates at the active primes: the " +
		"digit count raw_digits(K, G, p, d, M, P) of a prime P of S is positive and a multiple " +
		"of 2 to the depth of the tree plus one, and the primes of S are finitely many.",
})}

// CalibratedWindowSystemDef — (V, Z) is a rescaled limit system of the cost
// functional H with the scales t and the parameter p, and C is its zero-scale
// cost over the number field K with the angles Θ, for the tree at the
// calibration integer G and the height x: the scale tends to zero, the values
// of every window test over (K, Θ) converge to C of the test, the field,
// valuation and price of the rescaled system form a probe limit system, the
// root sector has a nonnegative width, every leaf sector is a strict
// interval, and each gate lies between its two children.
var CalibratedWindowSystemDef = calibratedWindowSystemDefThm{family.Define(registry.DefEntry{
	Name:  "CalibratedWindowSystemDef",
	Key:   "prop_93a1e9f6acda9ca8",
	Const: "calibrated_window_system",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"field_ops(complex) → " +
		"set(real) → " +
		"set(set(num)) → " +
		"(window_test → real) → " +
		"num → " +
		"(num → real) → " +
		"(num → window_system(num)) → " +
		"num → " +
		"real → " +
		"bool",
	Deps: []registry.EntryLike{
		CalibrationPitchDef,
		RootSectorDef,
		GateChildDef,
		FarSectorDef,
		LeafSectorDef,
	},
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀Z:(num → window_system(num)). " +
			"∀G:num. " +
			"∀x:real. " +
			"    calibrated_window_system(H, K, Θ, V, C, p, t, Z, G, x) ⇔ " +
			"    window_zero_cost(H, K, Θ, V, C) ∧ " +
			"    rescaled_limit_system(H, p, t, V, Z) ∧ " +
			"    rescaled_scale(V, t, &0) ∧ " +
			"    (∀W:window_test. " +
			"        window_test_on(K, Θ, W) ⇒ " +
			"        ultra_equal(rescaled_system(V, Z).filter, " +
			"            window_test_values(V, Z, W), " +
			"            λz:prod(num, num). C(W))) ∧ " +
			"    probe_limit_system(rescaled_system(V, Z).filter, " +
			"        window_field(rescaled_system(V, Z)), " +
			"        window_valuation(rescaled_system(V, Z)), " +
			"        window_price(rescaled_system(V, Z))) ∧ " +
			"    &0 ≤ sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)}) ∧ " +
			"    (∀l:num. " +
			"        l ≤ 2 ^ window_tree_depth(x) ⇒ " +
			"        fst(leaf_sector(calibration_pitch(G), window_tree_depth(x), l)) < " +
			"        snd(leaf_sector(calibration_pitch(G), window_tree_depth(x), l))) ∧ " +
			"    sector_between(gate_child(calibration_pitch(G), root_sector(calibration_pitch(G)), 0), " +
			"        root_sector(calibration_pitch(G)), " +
			"        gate_child(calibration_pitch(G), root_sector(calibration_pitch(G)), 1)) ∧ " +
			"    (∀a i:num. " +
			"        a < window_tree_depth(x) ∧ i < 2 ^ a ⇒ " +
			"        sector_between(far_sector(calibration_pitch(G), suc(a), 2 * i), " +
			"            far_sector(calibration_pitch(G), a, i), " +
			"            far_sector(calibration_pitch(G), suc(a), 2 * i + 1)))",
	},
	Reading: "The estimates on the trees of a raw packet are read along the filter of the " +
		"rescaled system; the sectors are those of the tree of the double window at the pitch of G.",
})}

// TreeSectorAnglesDef — Θ holds the ends of the sectors of the tree of depth
// n at the pitch η: the ends of the root sector, of its lower child and of
// every far sector down to the depth n lie in Θ.
var TreeSectorAnglesDef = treeSectorAnglesDefThm{family.Define(registry.DefEntry{
	Name:  "TreeSectorAnglesDef",
	Key:   "prop_9b4413bec6f1e68",
	Const: "tree_sector_angles",
	Type:  "set(real) → real → num → bool",
	Deps: []registry.EntryLike{
		RootSectorDef,
		GateChildDef,
		FarSectorDef,
	},
	Equations: []string{
		"∀Θ:set(real). ∀η:real. ∀n:num. " +
			"    tree_sector_angles(Θ, η, n) ⇔ " +
			"    fst(root_sector(η)) ∈ Θ ∧ " +
			"    snd(root_sector(η)) ∈ Θ ∧ " +
			"    fst(gate_child(η, root_sector(η), 0)) ∈ Θ ∧ " +
			"    snd(gate_child(η, root_sector(η), 0)) ∈ Θ ∧ " +
			"    (∀a i:num. a ≤ n ∧ i < 2 ^ a ⇒ fst(far_sector(η, a, i)) ∈ Θ ∧ snd(far_sector(η, a, i)) ∈ Θ)",
	},
	Reading: "It is the part of dense_sector_angles that names no window: the ends of " +
		"the sectors of a tree of depth n at the pitch η, which TreeConvolutionSaturation " +
		"takes as its hypothesis on the angles, and which dense_sector_angles reads at the " +
		"pitch of the calibration integer and the depth of the window.",
})}

// DenseSectorAnglesDef — Θ is a dense set of slopes that holds the ends of
// the sectors of the tree at the calibration integer G and the height x: Θ
// meets every open interval, and it holds the ends of the sectors of the
// tree at the pitch of G and the depth of the window of x.
var DenseSectorAnglesDef = denseSectorAnglesDefThm{family.Define(registry.DefEntry{
	Name:  "DenseSectorAnglesDef",
	Key:   "prop_97734ac2f6d6d22a",
	Const: "dense_sector_angles",
	Type:  "set(real) → num → real → bool",
	Deps: []registry.EntryLike{
		CalibrationPitchDef,
		TreeSectorAnglesDef,
	},
	Equations: []string{
		"∀Θ:set(real). ∀G:num. ∀x:real. " +
			"    dense_sector_angles(Θ, G, x) ⇔ " +
			"    (∀a b:real. a < b ⇒ ∃θ:real. θ ∈ Θ ∧ a < θ ∧ θ < b) ∧ " +
			"    tree_sector_angles(Θ, calibration_pitch(G), window_tree_depth(x))",
	},
	Reading: "The angles of a batch ring on Θ are such a set: batch_ring_on(E, Θ, x, G, " +
		"δ, μ) gives the density, the ends of the root and of every leaf and far sector, and " +
		"the lower child of the root is the leaf 0. The density is the window's own; the ends " +
		"of the sectors are tree_sector_angles at the pitch of G and the depth of the window.",
})}

// ConvolutionTreeCodesDef — the codes υ, χ and ψ(a, i) of the groups Y, B
// and X(a, i) read the gates γ and β(a, i) of the tree of depth n as the
// convolutions of k digits of the finite field F: F is a finite field, υ
// codes the vectors of k coefficients of F by Y, χ those of k / 2
// coefficients by B and ψ(a, i) those of k / 2^(a + 1) coefficients by
// X(a, i); and each gate multiplies the coded polynomials: υ reads γ(a, b)
// as the convolution of the codes of a and b, and ψ(a, i) reads
// β(a, i, u, v) as the convolution of the codes of u and v.
var ConvolutionTreeCodesDef = convolutionTreeCodesDefThm{family.Define(registry.DefEntry{
	Name:  "ConvolutionTreeCodesDef",
	Key:   "prop_c8dd80611c594750",
	Const: "convolution_tree_codes",
	Type: "num → " +
		"num → " +
		"group_ops(num) → " +
		"group_ops(num) → " +
		"(num → num → group_ops(num)) → " +
		"(num → num → num) → " +
		"(num → num → num → num → num) → " +
		"field_ops(num) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"(num → num → num → num → num) → " +
		"bool",
	Deps: []registry.EntryLike{VectorCodingDef, FieldConvolutionDef},
	Equations: []string{
		"∀n k:num. " +
			"∀B Y:group_ops(num). " +
			"∀X:(num → num → group_ops(num)). " +
			"∀γ:(num → num → num). " +
			"∀β:(num → num → num → num → num). " +
			"∀F:field_ops(num). " +
			"∀υ χ:(num → num → num). " +
			"∀ψ:(num → num → num → num → num). " +
			"    convolution_tree_codes(n, k, B, Y, X, γ, β, F, υ, χ, ψ) ⇔ " +
			"    field_on(F) ∧ " +
			"    finite(F.carrier) ∧ " +
			"    vector_coding(F, k, Y, υ) ∧ " +
			"    vector_coding(F, div(k, 2), B, χ) ∧ " +
			"    (∀a i:num. a ≤ n ∧ i < 2 ^ a ⇒ vector_coding(F, div(k, 2 ^ (a + 1)), X(a, i), ψ(a, i))) ∧ " +
			"    (∀a b:num. " +
			"        a ∈ B.carrier ∧ b ∈ X(0, 0).carrier ⇒ " +
			"        γ(a, b) ∈ Y.carrier ∧ υ(γ(a, b)) = field_convolution(F, div(k, 2), χ(a), ψ(0, 0, b))) ∧ " +
			"    (∀a i u v:num. " +
			"        a < n ∧ i < 2 ^ a ∧ u ∈ X(suc(a), 2 * i).carrier ∧ v ∈ X(suc(a), 2 * i + 1).carrier ⇒ " +
			"        β(a, i, u, v) ∈ X(a, i).carrier ∧ " +
			"        ψ(a, i, β(a, i, u, v)) = " +
			"        field_convolution(F, div(k, 2 ^ (a + 2)), ψ(suc(a), 2 * i, u), ψ(suc(a), 2 * i + 1, v)))",
	},
	Reading: "It is the part of convolution_tree_coding that names no window or prime: " +
		"the codes of a tree of depth n for k digits, which TreeConvolutionSaturation takes " +
		"as its hypothesis on the codes, and which convolution_tree_coding reads at the " +
		"depth of the window. The near leaf carries half the digits, the far leaf at the " +
		"depth a a 2^(a + 1)-th of them, and the output of the root carries all of them.",
})}

// ConvolutionTreeCodingDef — the groups B, Y and X(a, i) with the gates γ
// and β(a, i) are a convolution tree coding of n digits of the finite field F
// for the tree of the height x, by the codes υ, χ and ψ(a, i): B and every
// X(a, i) at a depth a of the tree are finite abelian groups, γ is a
// biadditive gate from B and X(0, 0) into Y and β(a, i) one from the two
// children of the node (a, i) into X(a, i); and the codes read the gates of
// the tree at the depth of the window as the convolutions of n digits of F
// (convolution_tree_codes).
var ConvolutionTreeCodingDef = convolutionTreeCodingDefThm{family.Define(registry.DefEntry{
	Name:  "ConvolutionTreeCodingDef",
	Key:   "prop_23f1043f3049ca9a",
	Const: "convolution_tree_coding",
	Type: "real → " +
		"num → " +
		"group_ops(num) → " +
		"group_ops(num) → " +
		"(num → num → group_ops(num)) → " +
		"(num → num → num) → " +
		"(num → num → num → num → num) → " +
		"field_ops(num) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"(num → num → num → num → num) → " +
		"bool",
	Deps: []registry.EntryLike{ConvolutionTreeCodesDef},
	Equations: []string{
		"∀x:real. " +
			"∀n:num. " +
			"∀B Y:group_ops(num). " +
			"∀X:(num → num → group_ops(num)). " +
			"∀γ:(num → num → num). " +
			"∀β:(num → num → num → num → num). " +
			"∀F:field_ops(num). " +
			"∀υ χ:(num → num → num). " +
			"∀ψ:(num → num → num → num → num). " +
			"    convolution_tree_coding(x, n, B, Y, X, γ, β, F, υ, χ, ψ) ⇔ " +
			"    abelian_group_on(B) ∧ " +
			"    finite(B.carrier) ∧ " +
			"    (∀a i:num. " +
			"        a ≤ window_tree_depth(x) ∧ i < 2 ^ a ⇒ " +
			"        abelian_group_on(X(a, i)) ∧ finite(X(a, i).carrier)) ∧ " +
			"    gate_biadditive(B, X(0, 0), Y, γ) ∧ " +
			"    (∀a i:num. " +
			"        a < window_tree_depth(x) ∧ i < 2 ^ a ⇒ " +
			"        gate_biadditive(X(suc(a), 2 * i), X(suc(a), 2 * i + 1), X(a, i), β(a, i))) ∧ " +
			"    convolution_tree_codes(window_tree_depth(x), n, B, Y, X, γ, β, F, υ, χ, ψ)",
	},
	Reading: "At an active prime P of a raw packet it is read with n the digit count " +
		"of P and F its residue field: the groups and gates of the tree are the prime's, and " +
		"the codes are convolution_tree_codes at the depth of the window and the digit count.",
})}

// ResidueConvolutionCodesDef — F is the residue field of the prime q of the
// number field K, with the groups W(l) coding its vectors of every length l
// by ψ(l) and the convolution gates γ(l): F is a finite field whose size is
// the norm of q, each W(l) is a finite group that codes the vectors of l
// coefficients of F by ψ(l), and γ(l) is a biadditive gate from two copies of
// W(l) into W(2l) that ψ(2l) reads as the convolution of the codes.
var ResidueConvolutionCodesDef = residueConvolutionCodesDefThm{family.Define(registry.DefEntry{
	Name:  "ResidueConvolutionCodesDef",
	Key:   "prop_f48d2f93dea7a89a",
	Const: "residue_convolution_codes",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"field_ops(num) → " +
		"(num → group_ops(num)) → " +
		"(num → num → num → num) → " +
		"(num → num → num → num) → " +
		"bool",
	Deps: []registry.EntryLike{VectorCodingDef, FieldConvolutionDef},
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:set(complex). " +
			"∀F:field_ops(num). " +
			"∀W:(num → group_ops(num)). " +
			"∀ψ γ:(num → num → num → num). " +
			"    residue_convolution_codes(K, q, F, W, ψ, γ) ⇔ " +
			"    field_on(F) ∧ " +
			"    finite(F.carrier) ∧ " +
			"    card(F.carrier) = number_ideal_norm(field_ring(K), q) ∧ " +
			"    (∀l:num. vector_coding(F, l, W(l), ψ(l)) ∧ finite(W(l).carrier)) ∧ " +
			"    (∀l:num. " +
			"        gate_biadditive(W(l), W(l), W(2 * l), γ(l)) ∧ " +
			"        (∀a b:num. " +
			"            a ∈ W(l).carrier ∧ b ∈ W(l).carrier ⇒ " +
			"            γ(l, a, b) ∈ W(2 * l).carrier ∧ " +
			"            ψ(2 * l, γ(l, a, b)) = field_convolution(F, l, ψ(l, a), ψ(l, b))))",
	},
	Reading: "The trees of the windows at a prime are read in these codes at the lengths " +
		"of the levels of its digit count, every gate doubling the length of its inputs.",
})}
