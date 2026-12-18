// definitions.go — the chapter's definitional layer: the scales of a
// calibration integer and the prefix; the sectors and the term of the tree of
// multiplication gates of the double window; the batch ring of a number field
// in coordinates; the record of a packet, its frame with a literal output and
// its tests; collections of packets, output tests and the net cost; one step
// and one level of marking; the digits and the alphabets of a raw packet; the
// systems of packets with their tests and normalized costs; and copies of a
// context, fresh inputs with the queries of several lines, and the block of a
// multidegree.

package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// recordRows are the recursive-type universe's rows a record's derivations
// read, and the pair rows its payload needs.
var recordRows = []registry.EntryLike{
	datatype_universe.Recursion,
	datatype_universe.FamilyCons,
	datatype_universe.NodeInjective,
	pairs.PairEq,
	pairs.Fst,
	pairs.Snd,
}

// CalibrationBatchDef — the batch size at the calibration integer G: the
// least natural number that is at least the reciprocal of the slack.
var CalibrationBatchDef = calibrationBatchDefThm{family.Define(registry.DefEntry{
	Name:  "CalibrationBatchDef",
	Key:   "prop_e7ce9edef60e1e12",
	Const: "calibration_batch",
	Type:  "num → num",
	Equations: []string{
		"∀G:num. " +
			"    calibration_batch(G) = " +
			"    εN:num. &1 / calibration_slack(G) ≤ &N ∧ (∀m:num. &1 / calibration_slack(G) ≤ &m ⇒ N ≤ m)",
	},
	Reading: "Every output of a packet comes in a batch of this many coordinates. Every " +
		"fixed negative power of the batch size is smaller than every fixed power of 1/G.",
})}

// CalibrationPitchDef — the pitch of the sectors of the tree at the
// calibration integer G: exp(−(log G)⁴).
var CalibrationPitchDef = calibrationPitchDefThm{family.Define(registry.DefEntry{
	Name:  "CalibrationPitchDef",
	Key:   "prop_5c27c31fd33cc33f",
	Const: "calibration_pitch",
	Type:  "num → real",
	Equations: []string{
		"∀G:num. calibration_pitch(G) = exp(-(log(&G) ^ 4))",
	},
	Reading: "The children of a gate stand at the slopes plus and minus the pitch from the " +
		"middle of their parent, and every sector has the square of the pitch for its width in slope.",
})}

// CalibrationErrorDef — the tolerance of the estimates that a definition of
// this chapter fixes at the calibration integer G: exp(−(log G)² / 4).
var CalibrationErrorDef = calibrationErrorDefThm{family.Define(registry.DefEntry{
	Name:  "CalibrationErrorDef",
	Key:   "prop_b0e23f9f2ce375f1",
	Const: "calibration_error",
	Type:  "num → real",
	Equations: []string{
		"∀G:num. calibration_error(G) = exp(-(log(&G) ^ 2) / &4)",
	},
	Reading: "It is smaller than every fixed power of 1/G as G " +
		"grows, and at least every fixed positive power of the slack.",
})}

// CalibrationMarkerTopDef — the top of a marker at the calibration integer
// G: G³⁰⁰.
var CalibrationMarkerTopDef = calibrationMarkerTopDefThm{family.Define(registry.DefEntry{
	Name:  "CalibrationMarkerTopDef",
	Key:   "prop_5e4f4df84200978e",
	Const: "calibration_marker_top",
	Type:  "num → real",
	Equations: []string{
		"∀G:num. calibration_marker_top(G) = &G ^ 300",
	},
})}

// CalibrationPrefixTopDef — the top of a prefix tap at the calibration
// integer G: G²⁵⁰.
var CalibrationPrefixTopDef = calibrationPrefixTopDefThm{family.Define(registry.DefEntry{
	Name:  "CalibrationPrefixTopDef",
	Key:   "prop_505e05c042cfc992",
	Const: "calibration_prefix_top",
	Type:  "num → real",
	Equations: []string{
		"∀G:num. calibration_prefix_top(G) = &G ^ 250",
	},
})}

// CalibrationPrefixLevelsDef — the number of prefix levels at the
// calibration integer G: G⁴⁰.
var CalibrationPrefixLevelsDef = calibrationPrefixLevelsDefThm{family.Define(registry.DefEntry{
	Name:  "CalibrationPrefixLevelsDef",
	Key:   "prop_d4a62b72e9d1fd5d",
	Const: "calibration_prefix_levels",
	Type:  "num → num",
	Equations: []string{
		"∀G:num. calibration_prefix_levels(G) = G ^ 40",
	},
})}

// CalibrationDepthDef — the basal depth at the calibration integer G: G⁶.
var CalibrationDepthDef = calibrationDepthDefThm{family.Define(registry.DefEntry{
	Name:  "CalibrationDepthDef",
	Key:   "prop_7091e4687e6c9441",
	Const: "calibration_depth",
	Type:  "num → real",
	Equations: []string{
		"∀G:num. calibration_depth(G) = &G ^ 6",
	},
	Reading: "The literal taps of the rows of a test start within a multiple of G of this " +
		"depth, far below the top of the prefix taps, which is far below the top of the markers.",
})}

// PrefixModulusDef — the prefix modulus of the finite set F of primes at the
// level L: the L-th power of the product of the primes of F.
var PrefixModulusDef = prefixModulusDefThm{family.Define(registry.DefEntry{
	Name:  "PrefixModulusDef",
	Key:   "prop_d26fa163662a4b3c",
	Const: "prefix_modulus",
	Type:  "set(num) → num → num",
	Equations: []string{
		"∀F:set(num). ∀L:num. prefix_modulus(F, L) = nat_product(F, λp:num. p) ^ L",
	},
	Reading: "A prefix tap at the level L reads an output modulo this number. " +
		"At the level zero, and for the empty set of primes, the modulus is one.",
})}

// PrefixAverageDef — the prefix average at the calibration integer G of a
// function of the prefix level: its mean over the levels from one to the
// number of prefix levels.
var PrefixAverageDef = prefixAverageDefThm{family.Define(registry.DefEntry{
	Name:  "PrefixAverageDef",
	Key:   "prop_4932f26038b991ae",
	Const: "prefix_average",
	Type:  "num → (num → real) → real",
	Deps:  []registry.EntryLike{CalibrationPrefixLevelsDef},
	Equations: []string{
		"∀G:num. ∀f:(num → real). " +
			"    prefix_average(G, f) = " +
			"    real_sum(1 .. calibration_prefix_levels(G), f) / &calibration_prefix_levels(G)",
	},
	Reading: "An estimate that holds in the prefix average compares the means of its two " +
		"sides over the levels, every other parameter of the test being the same at all of them.",
})}

// RootSectorDef — the sector of the root of the tree at the pitch η: the
// slopes within half the square of the pitch of the vertical.
var RootSectorDef = rootSectorDefThm{family.Define(registry.DefEntry{
	Name:  "RootSectorDef",
	Key:   "prop_81389e9dbac3e2ba",
	Const: "root_sector",
	Type:  "real → prod(real, real)",
	Equations: []string{
		"∀η:real. root_sector(η) = (-(η ^ 2 / &2), η ^ 2 / &2)",
	},
	Reading: "It is the sector of every output.",
})}

// GateChildDef — the sector of the child number k of a gate with the sector
// I at the pitch η: with the middle direction of I for a vertical, the slopes
// within half the square of the pitch of minus the pitch for the child 0 and
// of the pitch for every other k, written in the slopes of the common frame.
var GateChildDef = gateChildDefThm{family.Define(registry.DefEntry{
	Name:  "GateChildDef",
	Key:   "prop_28ab7b57638a2371",
	Const: "gate_child",
	Type:  "real → prod(real, real) → num → prod(real, real)",
	Equations: []string{
		"∀η:real. ∀I:prod(real, real). ∀k:num. " +
			"    gate_child(η, I, k) = " +
			"    (tan((arctan(fst(I)) + arctan(snd(I))) / &2 + arctan(COND(k = 0, -η, η) - η ^ 2 / &2)), " +
			"        tan((arctan(fst(I)) + arctan(snd(I))) / &2 + arctan(COND(k = 0, -η, η) + η ^ 2 / &2)))",
	},
	Reading: "The slope of a direction is the tangent of its angle from the vertical. For a " +
		"small pitch the sector of the gate lies strictly between the sectors of its two children.",
})}

// FarSectorDef — the sector of the node number j at the depth d of the
// complete binary tree under the upper child of the root: the upper child of
// the root at the depth zero, and below it the child number j mod 2 of the
// node number j div 2 of the depth above.
var FarSectorDef = farSectorDefThm{family.Define(registry.DefEntry{
	Name:  "FarSectorDef",
	Key:   "prop_82e7cb513ff41e1",
	Const: "far_sector",
	Type:  "real → num → num → prod(real, real)",
	Deps:  []registry.EntryLike{RootSectorDef, GateChildDef},
	Equations: []string{
		"∀η:real. ∀j:num. far_sector(η, 0, j) = gate_child(η, root_sector(η), 1)",
		"∀η:real. ∀d j:num. " +
			"    far_sector(η, suc(d), j) = gate_child(η, far_sector(η, d, div(j, 2)), rem(j, 2))",
	},
})}

// LeafSectorDef — the sector of the leaf l of the tree of depth n at the
// pitch η: the lower child of the root for the leaf 0, and for a leaf l ≥ 1
// the node number l − 1 at the depth n under the upper child.
var LeafSectorDef = leafSectorDefThm{family.Define(registry.DefEntry{
	Name:  "LeafSectorDef",
	Key:   "prop_f2600630a06fbeee",
	Const: "leaf_sector",
	Type:  "real → num → num → prod(real, real)",
	Deps:  []registry.EntryLike{RootSectorDef, GateChildDef, FarSectorDef},
	Equations: []string{
		"∀η:real. ∀n l:num. " +
			"    leaf_sector(η, n, l) = COND(l = 0, gate_child(η, root_sector(η), 0), far_sector(η, n, l - 1))",
	},
	Reading: "The tree of the double window has the near leaf 0 on one side of its root " +
		"and the 2ⁿ far leaves, numbered from one, under a complete binary tree on the other side.",
})}

// FarTermDef — the term of the subtree of height h under the node number j
// at the depth d of the far side: the leaf j + 1 at the height zero, and the
// gate of the two children at a greater height, every gate with the slack S.
var FarTermDef = farTermDefThm{family.Define(registry.DefEntry{
	Name:  "FarTermDef",
	Key:   "prop_e495b630093b3b87",
	Const: "far_term",
	Type:  "real → real → num → num → num → literal_term(D)",
	Deps:  []registry.EntryLike{FarSectorDef},
	Equations: []string{
		"∀η S:real. ∀d j:num. far_term(η, S, 0, d, j) = literal_leaf⟨D:D⟩(j + 1)",
		"∀η S:real. ∀h d j:num. " +
			"    far_term(η, S, suc(h), d, j) = " +
			"    literal_gate(far_sector(η, d, j), " +
			"        S, " +
			"        far_term(η, S, h, suc(d), 2 * j), " +
			"        far_term(η, S, h, suc(d), 2 * j + 1))",
	},
})}

// TreeTermDef — the term of the tree of depth n at the pitch η with the
// slack S at every gate: the gate at the root of the leaf 0 and of the term
// of the far side.
var TreeTermDef = treeTermDefThm{family.Define(registry.DefEntry{
	Name:  "TreeTermDef",
	Key:   "prop_c75da092aa7d0bc6",
	Const: "tree_term",
	Type:  "real → real → num → literal_term(D)",
	Deps:  []registry.EntryLike{RootSectorDef, FarTermDef},
	Equations: []string{
		"∀η S:real. ∀n:num. " +
			"    tree_term(η, S, n) = " +
			"    literal_gate(root_sector(η), S, literal_leaf⟨D:D⟩(0), far_term(η, S, n, 0, 0))",
	},
	Reading: "Its inputs are the leaves 0, …, 2ⁿ, the input l having the sector " +
		"leaf_sector(η, n, l). The leaf 0 is one gate from the root and every other leaf n + 1 gates.",
})}

// BatchBasisDef — a chosen basis of the integers of the number field E over
// the rational integers.
var BatchBasisDef = batchBasisDefThm{family.Define(registry.DefEntry{
	Name:  "BatchBasisDef",
	Key:   "prop_9362f2061dc4a05f",
	Const: "batch_basis",
	Type:  "field_ops(complex) → num → complex",
	Equations: []string{
		"∀E:field_ops(complex). " +
			"    batch_basis(E) = εω:(num → complex). integral_basis(field_ring(E), nf_degree(E), ω)",
	},
})}

// BatchVectorsDef — the vectors of n integers of the number field E: the
// functions with an integer of E at every index below n and zero from n on.
var BatchVectorsDef = batchVectorsDefThm{family.Define(registry.DefEntry{
	Name:  "BatchVectorsDef",
	Key:   "prop_68599a70d6804bd4",
	Const: "batch_vectors",
	Type:  "field_ops(complex) → num → set(num → complex)",
	Equations: []string{
		"∀E:field_ops(complex). ∀n:num. " +
			"    batch_vectors(E, n) = " +
			"    {v:num → complex | " +
			"        (∀i:num. i < n ⇒ v(i) ∈ nf_integers(E).carrier) ∧ (∀i:num. n ≤ i ⇒ v(i) = &0)}",
	},
	Reading: "With n the batch size they are the values of the leaves and of the outputs " +
		"of a packet: the coefficients, from the constant term, of an element of the batch ring.",
})}

// BatchCoordinatesDef — the integer coordinates of a vector of integers of
// E: the coordinate number r is the coordinate, in the chosen basis and at
// the index r mod the degree, of the entry number r div the degree.
var BatchCoordinatesDef = batchCoordinatesDefThm{family.Define(registry.DefEntry{
	Name:  "BatchCoordinatesDef",
	Key:   "prop_76a13fed59a4a86f",
	Const: "batch_coordinates",
	Type:  "field_ops(complex) → (num → complex) → num → int",
	Deps:  []registry.EntryLike{BatchBasisDef},
	Equations: []string{
		"∀E:field_ops(complex). ∀v:(num → complex). " +
			"    batch_coordinates(E, v) = " +
			"    λr:num. nf_coordinates(E, batch_basis(E), v(div(r, nf_degree(E))), rem(r, nf_degree(E)))",
	},
})}

// BatchStructureDef — the structure constants of the batch ring of E with
// the batch size n and the shift δ, the ring of polynomials over the integers
// of E modulo the n-th power of the variable less δ, in the coordinates of
// batch_coordinates.
var BatchStructureDef = batchStructureDefThm{family.Define(registry.DefEntry{
	Name:  "BatchStructureDef",
	Key:   "prop_891f2fa9bab20ac7",
	Const: "batch_structure",
	Type:  "field_ops(complex) → num → complex → num → num → num → int",
	Deps:  []registry.EntryLike{BatchBasisDef},
	Equations: []string{
		"∀E:field_ops(complex). ∀n:num. ∀δ:complex. ∀q m r:num. " +
			"    batch_structure(E, n, δ, q, m, r) = " +
			"    COND(div(q, nf_degree(E)) + div(m, nf_degree(E)) = div(r, nf_degree(E)), " +
			"        nf_coordinates(E, batch_basis(E), «pair», rem(r, nf_degree(E))), " +
			"        COND(div(q, nf_degree(E)) + div(m, nf_degree(E)) = div(r, nf_degree(E)) + n, " +
			"            nf_coordinates(E, batch_basis(E), δ * «pair», rem(r, nf_degree(E))), " +
			"            &0))",
	},
	Abbrev: Abbrev{
		{Name: "pair", Text: "batch_basis(E, rem(q, nf_degree(E))) * batch_basis(E, rem(m, nf_degree(E)))"},
	},
	Reading: "The basis vector number r is the basis element number r mod the degree times the " +
		"power r div the degree of the variable. It is read at the indices below n times the degree.",
})}

// BatchApplyDef — the matrix m of n rows and columns applied to a vector.
var BatchApplyDef = batchApplyDefThm{family.Define(registry.DefEntry{
	Name:  "BatchApplyDef",
	Key:   "prop_1177d66e5b65ff42",
	Const: "batch_apply",
	Type:  "num → (num → num → complex) → (num → complex) → num → complex",
	Equations: []string{
		"∀n:num. ∀m:(num → num → complex). ∀v:(num → complex). " +
			"    batch_apply(n, m, v) = " +
			"    λi:num. COND(i < n, module_sum(complex_add, &0, {j:num | j < n}, λj:num. m(i, j) * v(j)), &0)",
	},
})}

// TreePacketData — the record `tree_packet`. A packet has, on each leaf l,
// the letters letters(l) with the vector decode(l, a) of integers that the
// letter a carries, and the markers j < markers, the marker j on the leaf
// leaf(j) at the label label(j) with the nominal output band band(j), a pair
// of frequencies. Under a binder P of the type the parts are `P.letters(l)`,
// `P.decode(l, a, i)`, `P.markers`, `P.leaf(j)`, `P.label(j)`, `P.band(j)`.
var TreePacketData = family.DefineData(registry.DataEntry{
	Name: "TreePacket",
	Type: "tree_packet",
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "tree_packet_of",
			Args: []string{
				"num → set(num)",
				"num → num → num → complex",
				"num",
				"num → num",
				"num → permutation(complex)",
				"num → prod(real, real)",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "PacketLettersDef", Const: "packet_letters", Field: "letters"},
		{Name: "PacketDecodeDef", Const: "packet_decode", Field: "decode"},
		{Name: "PacketMarkersDef", Const: "packet_markers", Field: "markers"},
		{Name: "PacketLeafDef", Const: "packet_leaf", Field: "leaf"},
		{Name: "PacketLabelDef", Const: "packet_label", Field: "label"},
		{Name: "PacketBandDef", Const: "packet_band", Field: "band"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "TreePacketInduction",
		Recursion:      "TreePacketRecursion",
		Injective:      "TreePacketOfInjective",
		Extensionality: "TreePacketEq",
	},
	Deps: recordRows,
})

// TreePacketOnDef — P is a packet of the tree of the height x over the
// number field E at the calibration integer G: on every leaf the letters are
// finitely many and at least one, they carry different vectors, and each
// vector has a batch of integers of E; and every marker stands on a leaf, at
// a label of the Galois group, on a band 0 < l < u.
var TreePacketOnDef = treePacketOnDefThm{family.Define(registry.DefEntry{
	Name:  "TreePacketOnDef",
	Key:   "prop_e36523e7e5a5d8c7",
	Const: "tree_packet_on",
	Type:  "field_ops(complex) → real → num → tree_packet → bool",
	Deps:  []registry.EntryLike{CalibrationBatchDef, BatchVectorsDef},
	Equations: []string{
		"∀E:field_ops(complex). ∀x:real. ∀G:num. ∀P:tree_packet. " +
			"    tree_packet_on(E, x, G, P) ⇔ " +
			"    (∀l:num. " +
			"        l ≤ window_far_leaves(x) ⇒ " +
			"        finite(P.letters(l)) ∧ " +
			"        P.letters(l) ≠ ∅ ∧ " +
			"        (∀a c:num. " +
			"            a ∈ P.letters(l) ∧ c ∈ P.letters(l) ∧ P.decode(l, a) = P.decode(l, c) ⇒ a = c) ∧ " +
			"        (∀a:num. a ∈ P.letters(l) ⇒ P.decode(l, a) ∈ batch_vectors(E, calibration_batch(G)))) ∧ " +
			"    (∀j:num. " +
			"        j < P.markers ⇒ " +
			"        P.leaf(j) ≤ window_far_leaves(x) ∧ " +
			"        P.label(j) ∈ nf_group(E).carrier ∧ " +
			"        &0 < fst(P.band(j)) ∧ " +
			"        fst(P.band(j)) < snd(P.band(j)))",
	},
	Reading: "The alphabet of the leaf l is the set of the vectors its letters carry. The leaves " +
		"are those of the tree of the double window at the height x, the leaf 0 and the far leaves.",
})}

// BatchRingOnDef — the shift δ and the matrices μ are a batch ring of the
// totally imaginary Galois number field E for the tree of the height x at the
// calibration integer G ≥ 2, with sector ends in Θ: δ and the entries of the
// matrix of each leaf, of the batch size, are integers of E of absolute value
// at most exp((log G)⁴) at every embedding; Θ meets every open interval of
// slopes and holds the ends of the sectors of every node of the tree.
var BatchRingOnDef = batchRingOnDefThm{family.Define(registry.DefEntry{
	Name:  "BatchRingOnDef",
	Key:   "prop_abbb092d591d6f18",
	Const: "batch_ring_on",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"bool",
	Deps: []registry.EntryLike{
		CalibrationBatchDef,
		CalibrationPitchDef,
		RootSectorDef,
		FarSectorDef,
		LeafSectorDef,
	},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"    batch_ring_on(E, Θ, x, G, δ, μ) ⇔ " +
			"    nf_galois(E) ∧ " +
			"    nf_real_places(E) = ∅ ∧ " +
			"    2 ≤ G ∧ " +
			"    δ ∈ nf_integers(E).carrier ∧ " +
			"    (∀u:(complex → complex). u ∈ nf_embeddings(E) ⇒ |u(δ)| ≤ exp(log(&G) ^ 4)) ∧ " +
			"    (∀l i j:num. ∀u:(complex → complex). " +
			"        l ≤ window_far_leaves(x) ∧ " +
			"        i < calibration_batch(G) ∧ " +
			"        j < calibration_batch(G) ∧ " +
			"        u ∈ nf_embeddings(E) ⇒ " +
			"        μ(l, i, j) ∈ nf_integers(E).carrier ∧ |u(μ(l, i, j))| ≤ exp(log(&G) ^ 4)) ∧ " +
			"    (∀a c:real. a < c ⇒ ∃θ:real. θ ∈ Θ ∧ a < θ ∧ θ < c) ∧ " +
			"    fst(root_sector(calibration_pitch(G))) ∈ Θ ∧ " +
			"    snd(root_sector(calibration_pitch(G))) ∈ Θ ∧ " +
			"    (∀l:num. " +
			"        l ≤ window_far_leaves(x) ⇒ " +
			"        fst(leaf_sector(calibration_pitch(G), window_tree_depth(x), l)) ∈ Θ ∧ " +
			"        snd(leaf_sector(calibration_pitch(G), window_tree_depth(x), l)) ∈ Θ) ∧ " +
			"    (∀d j:num. " +
			"        d ≤ window_tree_depth(x) ∧ j < 2 ^ d ⇒ " +
			"        fst(far_sector(calibration_pitch(G), d, j)) ∈ Θ ∧ " +
			"        snd(far_sector(calibration_pitch(G), d, j)) ∈ Θ)",
	},
	Reading: "The batch ring is the ring of polynomials over the integers of E modulo the " +
		"power, of the batch size, of the variable less δ; the matrix μ(l) is applied to the leaf l " +
		"before the gates multiply. The bounds are those every later estimate reads as polylogarithmic.",
})}

// ConeAdjoinDef — the context C with the body of the test F adjoined along
// the values f: the first m variables of F are read as the values f(0), …,
// f(m − 1) of C, the other variables of F become new variables after those of
// C, and the legs of F come after those of C.
var ConeAdjoinDef = coneAdjoinDefThm{family.Define(registry.DefEntry{
	Name:  "ConeAdjoinDef",
	Key:   "prop_1c866cbc9386da2b",
	Const: "cone_adjoin",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"window_test → " +
		"num → " +
		"(num → (num → num) → num) → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀F:window_test. ∀m:num. ∀f:(num → (num → num) → num). " +
			"    cone_adjoin(K, C, F, m, f) = " +
			"    cone_context_of(C.arity + (F.arity - m), " +
			"        λi:num. COND(i < C.arity, C.alphabet(i), F.alphabet(i - C.arity + m)), " +
			"        λi:num. COND(i < C.arity, C.sector(i), F.sector(i - C.arity + m)), " +
			"        C.legs + F.legs, " +
			"        λj:num. COND(j < C.legs, C.site(j), F.site(j - C.legs)), " +
			"        λx:(num → num). " +
			"            site_juxtapose(field_ring(K), " +
			"                C.legs, " +
			"                C.body(λi:num. COND(i < C.arity, x(i), 0)), " +
			"                cone_body(window_test_body(K, F), " +
			"                    λi:num. " +
			"                        COND(i < m, " +
			"                            f(i, λk:num. COND(k < C.arity, x(k), 0)), " +
			"                            x(C.arity + i - m)))))",
	},
	Reading: "It is the attachment of a probe with m ports in place of one. A recipe of " +
		"fresh variables and taps at fixed sites that is written as a test on m variables can so " +
		"be made wherever m values with the alphabets and sectors of those variables are at hand.",
})}

// PacketShadowDef — the test F with the function w of its assignments is a
// shadow frame of the packet P: F has no reading; its first variables are the
// leaves of P with their letters and sectors, tapped at the origin by its
// first legs; the next leg taps at the origin a value of the sector of the
// root that tells the values of w apart, and w takes vectors of a batch of
// integers of E whose absolute values at the embeddings are bounded through
// those of the leaves; in every rescaled limit system and every context in
// which values of the leaves are tapped at zero, the frame dilated by s > 0
// and adjoined along those values makes w a shadow, at the precision s times
// the marker top, of the term of the tree on the leaves multiplied by their
// matrices; and adjoining the frame raises the cone value by a seed that does
// not depend on the context, up to the batch size times the mass of the root
// sector times the pitch.
var PacketShadowDef = packetShadowDefThm{family.Define(registry.DefEntry{
	Name:  "PacketShadowDef",
	Key:   "prop_5fd9e77ef44b0798",
	Const: "packet_shadow",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"tree_packet → " +
		"window_test → " +
		"((num → num) → num → complex) → " +
		"bool",
	Deps: []registry.EntryLike{
		CalibrationBatchDef,
		CalibrationPitchDef,
		CalibrationMarkerTopDef,
		RootSectorDef,
		LeafSectorDef,
		TreeTermDef,
		BatchVectorsDef,
		BatchCoordinatesDef,
		BatchStructureDef,
		BatchApplyDef,
		ConeAdjoinDef,
		TreePacketData.Fields[0],
		TreePacketData.Fields[1],
	},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:tree_packet. " +
			"∀F:window_test. " +
			"∀w:((num → num) → num → complex). " +
			"    packet_shadow(E, Θ, x, G, δ, μ, P, F, w) ⇔ " +
			"    F.masks = 0 ∧ " +
			"    F.windows = 0 ∧ " +
			"    window_test_on(E, Θ, F) ∧ " +
			"    window_far_leaves(x) + 1 ≤ F.arity ∧ " +
			"    window_far_leaves(x) + 2 ≤ F.legs ∧ " +
			"    (∀l:num. " +
			"        l ≤ window_far_leaves(x) ⇒ " +
			"        F.alphabet(l) = P.letters(l) ∧ " +
			"        F.sector(l) = «leaf»(l) ∧ " +
			"        F.tapped(l) = (λy:(num → num). y(l)) ∧ " +
			"        F.site(l) = (λk:num. &0)) ∧ " +
			"    F.site(window_far_leaves(x) + 1) = (λk:num. &0) ∧ " +
			"    cone_type(window_test_body(E, F), " +
			"        root_sector(calibration_pitch(G)), " +
			"        F.tapped(window_far_leaves(x) + 1)) ∧ " +
			"    (∀y z:(num → num). " +
			"        y ∈ «assignments» ∧ z ∈ «assignments» ⇒ " +
			"        (F.tapped(window_far_leaves(x) + 1, y) = F.tapped(window_far_leaves(x) + 1, z) ⇔ " +
			"            w(y) = w(z))) ∧ " +
			"    (∀y:(num → num). y ∈ «assignments» ⇒ w(y) ∈ batch_vectors(E, calibration_batch(G))) ∧ " +
			"    (∀Y:(num → real). " +
			"        (∀l a i:num. ∀u:(complex → complex). " +
			"            l ≤ window_far_leaves(x) ∧ " +
			"            a ∈ P.letters(l) ∧ " +
			"            i < calibration_batch(G) ∧ " +
			"            u ∈ nf_embeddings(E) ⇒ " +
			"            &0 ≤ Y(l) ∧ |u(P.decode(l, a, i))| ≤ exp(Y(l))) ⇒ " +
			"        (∀y:(num → num). ∀i:num. ∀u:(complex → complex). " +
			"            y ∈ «assignments» ∧ i < calibration_batch(G) ∧ u ∈ nf_embeddings(E) ⇒ " +
			"            |u(w(y, i))| ≤ exp(real_sum(0 .. window_far_leaves(x), Y) + log(&G) ^ 6))) ∧ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀p:num. " +
			"    ∀t:(num → real). " +
			"    ∀V:set(set(num)). " +
			"    ∀Z:(num → window_system(num)). " +
			"    ∀C:(prod(num, num) → " +
			"            cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    ∀f:(prod(num, num) → num → (num → num) → num). " +
			"    ∀s:real. " +
			"        rescaled_limit_system(H, p, t, V, Z) ∧ " +
			"        window_context(rescaled_system(V, Z), C) ∧ " +
			"        &0 < s ∧ " +
			"        «leaves»(V, Z, C, f) ⇒ " +
			"        literal_shadow(rescaled_system(V, Z).filter, " +
			"            «field»(V, Z), " +
			"            window_valuation(rescaled_system(V, Z)), " +
			"            window_price(rescaled_system(V, Z)), " +
			"            λz:prod(num, num). " +
			"                cone_adjoin(«field»(V, Z, z), " +
			"                    C(z), " +
			"                    window_test_scale(s, F), " +
			"                    window_far_leaves(x) + 1, " +
			"                    f(z)), " +
			"            batch_structure(E, calibration_batch(G), δ), " +
			"            calibration_batch(G) * nf_degree(E), " +
			"            «leaf», " +
			"            λl:num. λz:prod(num, num). λy:(num → num). " +
			"                batch_coordinates(E, " +
			"                    batch_apply(calibration_batch(G), " +
			"                        μ(l), " +
			"                        P.decode(l, f(z, l, λk:num. COND(k < C(z).arity, y(k), 0))))), " +
			"            tree_term(calibration_pitch(G), log(&G) ^ 5, window_tree_depth(x)), " +
			"            λz:prod(num, num). λy:(num → num). " +
			"                batch_coordinates(E, " +
			"                    w(λi:num. " +
			"                            COND(i ≤ window_far_leaves(x), " +
			"                                f(z, i, λk:num. COND(k < C(z).arity, y(k), 0)), " +
			"                                y(C(z).arity + i - (window_far_leaves(x) + 1))))), " +
			"            s * calibration_marker_top(G))) ∧ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀p:num. " +
			"    ∀t:(num → real). " +
			"    ∀V:set(set(num)). " +
			"    ∀Z:(num → window_system(num)). " +
			"        rescaled_limit_system(H, p, t, V, Z) ⇒ " +
			"        ∃σ:(prod(num, num) → real). " +
			"        ∀C:(prod(num, num) → " +
			"                cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"        ∀f:(prod(num, num) → num → (num → num) → num). " +
			"            window_context(rescaled_system(V, Z), C) ∧ «leaves»(V, Z, C, f) ⇒ " +
			"            ultra_below(rescaled_system(V, Z).filter, σ, «rise»(V, Z, C, f)) ∧ " +
			"            ultra_below(rescaled_system(V, Z).filter, " +
			"                «rise»(V, Z, C, f), " +
			"                λz:prod(num, num). " +
			"                    σ(z) + " +
			"                    &calibration_batch(G) * " +
			"                    sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)}) * " +
			"                    calibration_pitch(G)))",
	},
	Abbrev: Abbrev{
		{Name: "assignments", Text: "cone_assignments(window_test_body(E, F))"},
		{Name: "leaf", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
		{Name: "leaves", Text: "λV:set(set(num)). " +
			"λZ:(num → window_system(num)). " +
			"λC:(prod(num, num) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"λf:(prod(num, num) → num → (num → num) → num). " +
			"∀l:num. " +
			"    l ≤ window_far_leaves(x) ⇒ " +
			"    {z:prod(num, num) | " +
			"        ∀y:(num → num). y ∈ cone_assignments(C(z)) ⇒ f(z, l, y) ∈ P.letters(l)} ∈ " +
			"    rescaled_system(V, Z).filter ∧ " +
			"    literal_tapped(rescaled_system(V, Z).filter, " +
			"        window_field(rescaled_system(V, Z)), " +
			"        window_valuation(rescaled_system(V, Z)), " +
			"        window_price(rescaled_system(V, Z)), " +
			"        C, " +
			"        calibration_batch(G) * nf_degree(E), " +
			"        leaf_sector(calibration_pitch(G), window_tree_depth(x), l), " +
			"        λz:prod(num, num). λy:(num → num). batch_coordinates(E, P.decode(l, f(z, l, y))), " +
			"        &0)"},
		{Name: "field", Text: "λV:set(set(num)). λZ:(num → window_system(num)). " +
			"    window_field(rescaled_system(V, Z))"},
		{Name: "rise", Text: "λV:set(set(num)). " +
			"λZ:(num → window_system(num)). " +
			"λC:(prod(num, num) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"λf:(prod(num, num) → num → (num → num) → num). " +
			"λz:prod(num, num). " +
			"    cone_value(window_field(rescaled_system(V, Z), z), " +
			"        window_price(rescaled_system(V, Z), z), " +
			"        cone_adjoin(window_field(rescaled_system(V, Z), z), " +
			"            C(z), " +
			"            F, " +
			"            window_far_leaves(x) + 1, " +
			"            f(z))) - " +
			"    cone_value(window_field(rescaled_system(V, Z), z), " +
			"        window_price(rescaled_system(V, Z), z), " +
			"        C(z))"},
	},
	Reading: "The frame is a recipe at fixed sites, so the packet with it is a test " +
		"of the product formula. The properties are those the later comparisons read: the " +
		"literal output of the sector of the root, its congruence to the term in every " +
		"finite quotient of the batch ring at every dilation, its size, and that the frame " +
		"can be adjoined or removed at a negligible charge wherever the leaves are at hand.",
})}

// PacketFrameDef — the frame of the packet P: a chosen test that is, with
// some output, a shadow frame of P.
var PacketFrameDef = packetFrameDefThm{family.Define(registry.DefEntry{
	Name:  "PacketFrameDef",
	Key:   "prop_ebb0dafa6b6e2b92",
	Const: "packet_frame",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"tree_packet → " +
		"window_test",
	Deps: []registry.EntryLike{PacketShadowDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:tree_packet. " +
			"    packet_frame(E, Θ, x, G, δ, μ, P) = " +
			"    εF:window_test. ∃w:((num → num) → num → complex). packet_shadow(E, Θ, x, G, δ, μ, P, F, w)",
	},
	Reading: "It is the background of the packet: the leaves and the output tapped at " +
		"the origin, with the fresh variables and the taps that make the output. It depends " +
		"on the letters of the leaves and the vectors they carry, and not on the markers.",
})}

// PacketOutputDef — the output of the packet P: a chosen function of the
// assignments of its frame that makes the frame a shadow frame of P.
var PacketOutputDef = packetOutputDefThm{family.Define(registry.DefEntry{
	Name:  "PacketOutputDef",
	Key:   "prop_71aa07dcda9c1f55",
	Const: "packet_output",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"tree_packet → " +
		"(num → num) → " +
		"num → " +
		"complex",
	Deps: []registry.EntryLike{PacketShadowDef, PacketFrameDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:tree_packet. " +
			"    packet_output(E, Θ, x, G, δ, μ, P) = " +
			"    εw:((num → num) → num → complex). " +
			"        packet_shadow(E, Θ, x, G, δ, μ, P, packet_frame(E, Θ, x, G, δ, μ, P), w)",
	},
	Reading: "At an assignment it is a vector of a batch of integers of E, the literal " +
		"output of the packet, a function of fresh variables of the sector of the root.",
})}

// PacketTestDef — the packet P with its markers at the top τ: the frame of
// P and, for each marker and each coordinate of the batch, the window that
// reads on the leaf of the marker, across its whole sector and from the floor
// zero, the image under the label of the marker of that coordinate of the
// vector of the leaf, on the nominal band of the marker multiplied by the
// share of the leaf and enlarged by the slack at each end in logarithmic
// frequency, at the constant top τ.
var PacketTestDef = packetTestDefThm{family.Define(registry.DefEntry{
	Name:  "PacketTestDef",
	Key:   "prop_b76dd4e8049509c5",
	Const: "packet_test",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"tree_packet → " +
		"real → " +
		"window_test",
	Deps: []registry.EntryLike{
		CalibrationBatchDef,
		CalibrationPitchDef,
		LeafSectorDef,
		PacketFrameDef,
		TreePacketData.Fields[1],
		TreePacketData.Fields[2],
		TreePacketData.Fields[3],
		TreePacketData.Fields[4],
		TreePacketData.Fields[5],
	},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:tree_packet. " +
			"∀τ:real. " +
			"    packet_test(E, Θ, x, G, δ, μ, P, τ) = " +
			"    window_test_of(window_test_arity(«frame»), " +
			"        window_test_alphabet(«frame»), " +
			"        window_test_sector(«frame»), " +
			"        window_test_legs(«frame»), " +
			"        window_test_tapped(«frame»), " +
			"        window_test_site(«frame»), " +
			"        0, " +
			"        window_test_mask_leg(«frame»), " +
			"        window_test_mask_group(«frame»), " +
			"        window_test_mask_type(«frame»), " +
			"        window_test_mask_across(«frame»), " +
			"        window_test_mask_top(«frame»), " +
			"        P.markers * calibration_batch(G), " +
			"        λj:num. P.leaf(«marker»(j)), " +
			"        λj:num. λa:num. " +
			"            permutation_map(P.label(«marker»(j)), " +
			"                P.decode(P.leaf(«marker»(j)), a, rem(j, calibration_batch(G)))), " +
			"        λj:num. complex_of_real(&1), " +
			"        λj:num. leaf_sector(calibration_pitch(G), window_tree_depth(x), P.leaf(«marker»(j))), " +
			"        λj:num. leaf_sector(calibration_pitch(G), window_tree_depth(x), P.leaf(«marker»(j))), " +
			"        λj:num. " +
			"            (window_leaf_share(x, P.leaf(«marker»(j))) * " +
			"                fst(P.band(«marker»(j))) * " +
			"                exp(-calibration_slack(G)), " +
			"                window_leaf_share(x, P.leaf(«marker»(j))) * " +
			"                snd(P.band(«marker»(j))) * " +
			"                exp(calibration_slack(G))), " +
			"        λj:num. λξ:(num → real). τ)",
	},
	Abbrev: Abbrev{
		{Name: "frame", Text: "packet_frame(E, Θ, x, G, δ, μ, P)"},
		{Name: "marker", Text: "λj:num. div(j, calibration_batch(G))"},
	},
	Reading: "The window number j belongs to the marker j div the batch size and the " +
		"coordinate j mod the batch size. At the top calibration_marker_top(G) the windows are " +
		"the markers of the packet; a dilation of the background by s multiplies the top by s.",
})}

// WindowTestJoinDef — two tests side by side on separate variables: the
// variables, legs, masks and windows of T followed by those of U.
var WindowTestJoinDef = windowTestJoinDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestJoinDef",
	Key:   "prop_14c939d07228c453",
	Const: "window_test_join",
	Type:  "window_test → window_test → window_test",
	Equations: []string{
		"∀T U:window_test. " +
			"    window_test_join(T, U) = " +
			"    window_test_of(T.arity + U.arity, " +
			"        λi:num. COND(i < T.arity, T.alphabet(i), U.alphabet(i - T.arity)), " +
			"        λi:num. COND(i < T.arity, T.sector(i), U.sector(i - T.arity)), " +
			"        T.legs + U.legs, " +
			"        λj:num. λy:(num → num). " +
			"            COND(j < T.legs, " +
			"                T.tapped(j, λi:num. COND(i < T.arity, y(i), 0)), " +
			"                U.tapped(j - T.legs, λi:num. y(T.arity + i))), " +
			"        λj:num. COND(j < T.legs, T.site(j), U.site(j - T.legs)), " +
			"        T.masks + U.masks, " +
			"        λj:num. COND(j < T.masks, T.mask_leg(j), T.legs + U.mask_leg(j - T.masks)), " +
			"        λj:num. COND(j < T.masks, T.mask_group(j), U.mask_group(j - T.masks)), " +
			"        λj:num. COND(j < T.masks, T.mask_type(j), U.mask_type(j - T.masks)), " +
			"        λj:num. COND(j < T.masks, T.mask_across(j), U.mask_across(j - T.masks)), " +
			"        λj:num. COND(j < T.masks, T.mask_top(j), U.mask_top(j - T.masks)), " +
			"        T.windows + U.windows, " +
			"        λj:num. COND(j < T.windows, T.window_leg(j), T.legs + U.window_leg(j - T.windows)), " +
			"        λj:num. COND(j < T.windows, T.number(j), U.number(j - T.windows)), " +
			"        λj:num. COND(j < T.windows, T.denominator(j), U.denominator(j - T.windows)), " +
			"        λj:num. COND(j < T.windows, T.window_type(j), U.window_type(j - T.windows)), " +
			"        λj:num. COND(j < T.windows, T.window_across(j), U.window_across(j - T.windows)), " +
			"        λj:num. COND(j < T.windows, T.band(j), U.band(j - T.windows)), " +
			"        λj:num. COND(j < T.windows, T.top(j), U.top(j - T.windows)))",
	},
	Reading: "The body of the join is the product of the two bodies: the two " +
		"tests are independent, and a reading of either is a reading of the join.",
})}

// WindowTestPileDef — the tests f(0), …, f(N − 1) side by side, from the
// test with no variable, leg or reading.
var WindowTestPileDef = windowTestPileDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestPileDef",
	Key:   "prop_66d61cd5c9c0b356",
	Const: "window_test_pile",
	Type:  "num → (num → window_test) → window_test",
	Deps:  []registry.EntryLike{WindowTestJoinDef},
	Equations: []string{
		"∀f:(num → window_test). " +
			"    window_test_pile(0, f) = " +
			"    window_test_of(0, " +
			"        λi:num. ∅, " +
			"        λi:num. (&0, &0), " +
			"        0, " +
			"        λj:num. λy:(num → num). 0, " +
			"        λj:num. λk:num. &0, " +
			"        0, " +
			"        λj:num. 0, " +
			"        λj:num. mk_group(λa:num. λc:num. 0, 0, λa:num. 0, {0}), " +
			"        λj:num. (&0, &0), " +
			"        λj:num. (&0, &0), " +
			"        λj:num. &0, " +
			"        0, " +
			"        λj:num. 0, " +
			"        λj:num. λa:num. complex_of_real(&0), " +
			"        λj:num. complex_of_real(&0), " +
			"        λj:num. (&0, &0), " +
			"        λj:num. (&0, &0), " +
			"        λj:num. (&0, &0), " +
			"        λj:num. λξ:(num → real). &0)",
		"∀N:num. ∀f:(num → window_test). " +
			"    window_test_pile(suc(N), f) = window_test_join(window_test_pile(N, f), f(N))",
	},
	Reading: "The variables of f(α) begin in the pile at the " +
		"number of variables of the pile of the tests before it.",
})}

// WindowTestTapsDef — a test with k more legs: the leg number j after those
// of T taps the value f(j) at the depth a(j) on the vertical.
var WindowTestTapsDef = windowTestTapsDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestTapsDef",
	Key:   "prop_5a3a0c248b987872",
	Const: "window_test_taps",
	Type:  "window_test → num → (num → (num → num) → num) → (num → real) → window_test",
	Equations: []string{
		"∀T:window_test. ∀k:num. ∀f:(num → (num → num) → num). ∀a:(num → real). " +
			"    window_test_taps(T, k, f, a) = " +
			"    window_test_of(T.arity, " +
			"        T.alphabet, " +
			"        T.sector, " +
			"        T.legs + k, " +
			"        λj:num. COND(j < T.legs, T.tapped(j), f(j - T.legs)), " +
			"        λj:num. COND(j < T.legs, T.site(j), depth_site(a(j - T.legs))), " +
			"        T.masks, " +
			"        T.mask_leg, " +
			"        T.mask_group, " +
			"        T.mask_type, " +
			"        T.mask_across, " +
			"        T.mask_top, " +
			"        T.windows, " +
			"        T.window_leg, " +
			"        T.number, " +
			"        T.denominator, " +
			"        T.window_type, " +
			"        T.window_across, " +
			"        T.band, " +
			"        T.top)",
	},
	Reading: "A tap of a value through a depth is a leg of the body at that " +
		"depth. The value is any function of the assignments with letters for values.",
})}

// PacketPileDef — the packets P(0), …, P(N − 1) side by side, each with its
// markers at the top τ.
var PacketPileDef = packetPileDefThm{family.Define(registry.DefEntry{
	Name:  "PacketPileDef",
	Key:   "prop_172b46a160eb0d61",
	Const: "packet_pile",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"num → " +
		"(num → tree_packet) → " +
		"real → " +
		"window_test",
	Deps: []registry.EntryLike{PacketTestDef, WindowTestPileDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀N:num. " +
			"∀P:(num → tree_packet). " +
			"∀τ:real. " +
			"    packet_pile(E, Θ, x, G, δ, μ, N, P, τ) = " +
			"    window_test_pile(N, λα:num. packet_test(E, Θ, x, G, δ, μ, P(α), τ))",
	},
	Reading: "A collection of independent packets. Its background is the pile of the frames, " +
		"window_test_pile(N, λα. packet_frame(E, Θ, x, G, δ, μ, P(α))), which has the same body.",
})}

// PileOutputDef — the output of the packet number α of a collection, as a
// function of the assignments of the pile: the output of the packet at the
// part of the assignment on its own variables.
var PileOutputDef = pileOutputDefThm{family.Define(registry.DefEntry{
	Name:  "PileOutputDef",
	Key:   "prop_42724e888cb6dd61",
	Const: "pile_output",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"(num → tree_packet) → " +
		"num → " +
		"(num → num) → " +
		"num → " +
		"complex",
	Deps: []registry.EntryLike{PacketFrameDef, PacketOutputDef, WindowTestPileDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:(num → tree_packet). " +
			"∀α:num. " +
			"    pile_output(E, Θ, x, G, δ, μ, P, α) = " +
			"    λy:(num → num). " +
			"        packet_output(E, " +
			"            Θ, " +
			"            x, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            P(α), " +
			"            λi:num. " +
			"                COND(i < window_test_arity(packet_frame(E, Θ, x, G, δ, μ, P(α))), " +
			"                    y(window_test_arity(window_test_pile(α, " +
			"                                λβ:num. packet_frame(E, Θ, x, G, δ, μ, P(β)))) + " +
			"                        i), " +
			"                    0))",
	},
})}

// PacketReadingDef — a collection of N packets with their markers at the top
// τ and an output test of k taps: the tap number j is a leg at the depth u(j)
// that taps the letter φ(j) of the outputs of the packets.
var PacketReadingDef = packetReadingDefThm{family.Define(registry.DefEntry{
	Name:  "PacketReadingDef",
	Key:   "prop_7f17a305988a925f",
	Const: "packet_reading",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"num → " +
		"(num → tree_packet) → " +
		"real → " +
		"num → " +
		"(num → (num → num → complex) → num) → " +
		"(num → real) → " +
		"window_test",
	Deps: []registry.EntryLike{PacketPileDef, PileOutputDef, WindowTestTapsDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀N:num. " +
			"∀P:(num → tree_packet). " +
			"∀τ:real. " +
			"∀k:num. " +
			"∀φ:(num → (num → num → complex) → num). " +
			"∀u:(num → real). " +
			"    packet_reading(E, Θ, x, G, δ, μ, N, P, τ, k, φ, u) = " +
			"    window_test_taps(packet_pile(E, Θ, x, G, δ, μ, N, P, τ), " +
			"        k, " +
			"        λj:num. λy:(num → num). " +
			"            φ(j, " +
			"                λα:num. " +
			"                    COND(α < N, " +
			"                        pile_output(E, Θ, x, G, δ, μ, P, α, y), " +
			"                        λi:num. complex_of_real(&0))), " +
			"        u)",
	},
	Reading: "The outputs are handed to φ(j) as the family, over the packets, " +
		"of their vectors. With no tap it is the collection with its markers alone.",
})}

// OutputTestOnDef — the k taps with the letters φ and the depths u are an
// output test of N packets with the batch size n over E, with finite targets
// over the primes of the set Q and depths up to the given top: every depth
// lies between zero and the top, and each φ(j) tells two families of outputs
// apart exactly when their difference leaves a submodule over the integers of
// E, which is either the common kernel of finitely many linear forms with
// integers of E for coefficients, or contains every multiple by one natural
// number all of whose prime factors lie in Q.
var OutputTestOnDef = outputTestOnDefThm{family.Define(registry.DefEntry{
	Name:  "OutputTestOnDef",
	Key:   "prop_6950818b0225e4f8",
	Const: "output_test_on",
	Type: "field_ops(complex) → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"real → " +
		"num → " +
		"(num → (num → num → complex) → num) → " +
		"(num → real) → " +
		"bool",
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀n N:num. " +
			"∀Q:set(num). " +
			"∀h:real. " +
			"∀k:num. " +
			"∀φ:(num → (num → num → complex) → num). " +
			"∀u:(num → real). " +
			"    output_test_on(E, n, N, Q, h, k, φ, u) ⇔ " +
			"    ∀j:num. " +
			"        j < k ⇒ " +
			"        &0 ≤ u(j) ∧ " +
			"        u(j) ≤ h ∧ " +
			"        (∃Λ:set(num → num → complex). " +
			"            Λ ⊆ «domain» ∧ " +
			"            (λα:num. λi:num. complex_of_real(&0)) ∈ Λ ∧ " +
			"            (∀v w:(num → num → complex). ∀a:complex. " +
			"                v ∈ Λ ∧ w ∈ Λ ∧ a ∈ nf_integers(E).carrier ⇒ " +
			"                (λα:num. λi:num. v(α, i) + a * w(α, i)) ∈ Λ) ∧ " +
			"            (∀v w:(num → num → complex). " +
			"                v ∈ «domain» ∧ w ∈ «domain» ⇒ " +
			"                (φ(j, v) = φ(j, w) ⇔ (λα:num. λi:num. v(α, i) - w(α, i)) ∈ Λ)) ∧ " +
			"            ((∃r:num. ∃a:(num → num → num → complex). " +
			"                    (∀q α i:num. a(q, α, i) ∈ nf_integers(E).carrier) ∧ " +
			"                    Λ = " +
			"                    {v:num → num → complex | " +
			"                        v ∈ «domain» ∧ " +
			"                        (∀q:num. " +
			"                            q < r ⇒ " +
			"                            module_sum(complex_add, " +
			"                                &0, " +
			"                                {α:num | α < N}, " +
			"                                λα:num. " +
			"                                    module_sum(complex_add, " +
			"                                        &0, " +
			"                                        {i:num | i < n}, " +
			"                                        λi:num. a(q, α, i) * v(α, i))) = " +
			"                            &0)}) ∨ " +
			"                (∃m:num. " +
			"                    0 < m ∧ " +
			"                    (∀p:num. nat_prime(p) ∧ p ∣ m ⇒ p ∈ Q) ∧ " +
			"                    (∀v:(num → num → complex). " +
			"                        v ∈ «domain» ⇒ (λα:num. λi:num. complex_of_real(&m) * v(α, i)) ∈ Λ))))",
	},
	Abbrev: Abbrev{
		{Name: "domain", Text: "{v:num → num → complex | " +
			"    ∀α i:num. " +
			"        (α < N ∧ i < n ⇒ v(α, i) ∈ nf_integers(E).carrier) ∧ (¬(α < N ∧ i < n) ⇒ v(α, i) = &0)}"},
	},
	Reading: "A tap of the first kind is literal on linear forms in the coordinates " +
		"of the outputs, and a tap of the second kind reads their image under a linear map " +
		"to a finite module supported over Q. The maps may mix the packets. No encoding of " +
		"the values as letters is chosen: a tap is given by the letters and their fibres.",
})}

// PacketCapacityDef — the total capacity of the markers of a packet: the sum
// over the markers of the batch size, times the mass of the sector of the
// leaf, times the marker top, times the logarithmic length of the nominal
// band plus twice the slack.
var PacketCapacityDef = packetCapacityDefThm{family.Define(registry.DefEntry{
	Name:  "PacketCapacityDef",
	Key:   "prop_622bd42d19689112",
	Const: "packet_capacity",
	Type:  "real → num → tree_packet → real",
	Deps: []registry.EntryLike{
		CalibrationBatchDef,
		CalibrationPitchDef,
		CalibrationMarkerTopDef,
		LeafSectorDef,
		TreePacketData.Fields[2],
		TreePacketData.Fields[3],
		TreePacketData.Fields[5],
	},
	Equations: []string{
		"∀x:real. ∀G:num. ∀P:tree_packet. " +
			"    packet_capacity(x, G, P) = " +
			"    Σ_{j<P.markers} &calibration_batch(G) * " +
			"    sector_width(leaf_sector(calibration_pitch(G), window_tree_depth(x), P.leaf(j)), " +
			"        {depth_site(&1)}) * " +
			"    calibration_marker_top(G) * " +
			"    (log(snd(P.band(j)) / fst(P.band(j))) + &2 * calibration_slack(G))",
	},
	Reading: "A marker on a band reads a window on that band enlarged, whose capacity over the " +
		"floor zero on one coordinate is the mass times the top times the enlarged logarithmic length.",
})}

// PacketNetCostDef — the net cost, under the zero-scale cost C, of an output
// test on a collection of N packets: the cost of the collection with its
// markers and the taps, less the cost of its background, less the capacities
// of all the markers, divided by the number of packets, the batch size and
// the mass of the sector of the root.
var PacketNetCostDef = packetNetCostDefThm{family.Define(registry.DefEntry{
	Name:  "PacketNetCostDef",
	Key:   "prop_f45e77d2789e4c88",
	Const: "packet_net_cost",
	Type: "(window_test → real) → " +
		"field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"num → " +
		"(num → tree_packet) → " +
		"num → " +
		"(num → (num → num → complex) → num) → " +
		"(num → real) → " +
		"real",
	Deps: []registry.EntryLike{
		CalibrationBatchDef,
		CalibrationPitchDef,
		CalibrationMarkerTopDef,
		RootSectorDef,
		PacketFrameDef,
		WindowTestPileDef,
		PacketReadingDef,
		PacketCapacityDef,
	},
	Equations: []string{
		"∀C:(window_test → real). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀N:num. " +
			"∀P:(num → tree_packet). " +
			"∀k:num. " +
			"∀φ:(num → (num → num → complex) → num). " +
			"∀u:(num → real). " +
			"    packet_net_cost(C, E, Θ, x, G, δ, μ, N, P, k, φ, u) = " +
			"    (C(packet_reading(E, Θ, x, G, δ, μ, N, P, calibration_marker_top(G), k, φ, u)) - " +
			"        C(window_test_pile(N, λα:num. packet_frame(E, Θ, x, G, δ, μ, P(α)))) - " +
			"        Σ_{α<N} packet_capacity(x, G, P(α))) / " +
			"    (&N * " +
			"        &calibration_batch(G) * " +
			"        sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)}))",
	},
	Reading: "The value of the background of taps is subtracted, so the empty test on packets " +
		"without markers costs zero. The capacities of the markers are subtracted whether or not " +
		"the markers cost that much, and the cost of the taps of the test stays in the net cost.",
})}

// PacketStepDef — the packet Q arises from the packet P by one step with the
// multipliers π and the new markers W: the markers of Q are those of P, in
// their order, followed by the members of W, each once; and on every leaf l
// the vectors of the letters of Q are the vectors π(l) · z + t, z a vector of
// a letter of P and t a member of one set of vectors of integers that holds
// exactly one representative of every class modulo π(l), the zero vector
// alone where π(l) is one, with entries of absolute value at most
// exp((log G)⁹) at every embedding.
var PacketStepDef = packetStepDefThm{family.Define(registry.DefEntry{
	Name:  "PacketStepDef",
	Key:   "prop_c2190b620517da71",
	Const: "packet_step",
	Type: "field_ops(complex) → " +
		"real → " +
		"num → " +
		"(num → complex) → " +
		"set(prod(num, prod(permutation(complex), prod(real, real)))) → " +
		"tree_packet → " +
		"tree_packet → " +
		"bool",
	Deps: []registry.EntryLike{
		CalibrationBatchDef,
		BatchVectorsDef,
		TreePacketData.Fields[0],
		TreePacketData.Fields[1],
		TreePacketData.Fields[2],
		TreePacketData.Fields[3],
		TreePacketData.Fields[4],
		TreePacketData.Fields[5],
	},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀π:(num → complex). " +
			"∀W:set(prod(num, prod(permutation(complex), prod(real, real)))). " +
			"∀P Q:tree_packet. " +
			"    packet_step(E, x, G, π, W, P, Q) ⇔ " +
			"    P.markers ≤ Q.markers ∧ " +
			"    (∀j:num. " +
			"        j < P.markers ⇒ " +
			"        Q.leaf(j) = P.leaf(j) ∧ Q.label(j) = P.label(j) ∧ Q.band(j) = P.band(j)) ∧ " +
			"    (∀j:num. P.markers ≤ j ∧ j < Q.markers ⇒ (Q.leaf(j), (Q.label(j), Q.band(j))) ∈ W) ∧ " +
			"    (∀m:prod(num, prod(permutation(complex), prod(real, real))). " +
			"        m ∈ W ⇒ " +
			"        ∃j:num. " +
			"            P.markers ≤ j ∧ " +
			"            j < Q.markers ∧ " +
			"            m = (Q.leaf(j), (Q.label(j), Q.band(j))) ∧ " +
			"            (∀i:num. " +
			"                P.markers ≤ i ∧ i < Q.markers ∧ m = (Q.leaf(i), (Q.label(i), Q.band(i))) ⇒ " +
			"                i = j)) ∧ " +
			"    (∃D:(num → set(num → complex)). ∀l:num. " +
			"        l ≤ window_far_leaves(x) ⇒ " +
			"        D(l) ⊆ «vectors» ∧ " +
			"        (∀t:(num → complex). ∀i:num. ∀u:(complex → complex). " +
			"            t ∈ D(l) ∧ i < calibration_batch(G) ∧ u ∈ nf_embeddings(E) ⇒ " +
			"            |u(t(i))| ≤ exp(log(&G) ^ 9)) ∧ " +
			"        (∀y:(num → complex). " +
			"            y ∈ «vectors» ⇒ " +
			"            ∃t:(num → complex). " +
			"                t ∈ D(l) ∧ " +
			"                (∀i:num. " +
			"                    i < calibration_batch(G) ⇒ " +
			"                    ∃q:complex. q ∈ nf_integers(E).carrier ∧ y(i) - t(i) = π(l) * q) ∧ " +
			"                (∀r:(num → complex). " +
			"                    r ∈ D(l) ∧ " +
			"                    (∀i:num. " +
			"                        i < calibration_batch(G) ⇒ " +
			"                        ∃q:complex. q ∈ nf_integers(E).carrier ∧ y(i) - r(i) = π(l) * q) ⇒ " +
			"                    r = t)) ∧ " +
			"        (π(l) = complex_of_real(&1) ⇒ D(l) = {λi:num. complex_of_real(&0)}) ∧ " +
			"        image(Q.decode(l), Q.letters(l)) = " +
			"        {(λi:num. π(l) * z(i) + t(i)):num → complex | " +
			"            z:num → complex, " +
			"            t:num → complex | " +
			"            z ∈ image(P.decode(l), P.letters(l)) ∧ t ∈ D(l)})",
	},
	Abbrev: Abbrev{
		{Name: "vectors", Text: "batch_vectors(E, calibration_batch(G))"},
	},
	Reading: "The new letter of a leaf is the old letter times the multiplier plus a digit, " +
		"the digits running independently through fixed representatives. A marker is the triple " +
		"of its leaf, its label and its nominal output band. The conditions under which a step is " +
		"compared, on the prime, the periods and the frequencies, are hypotheses of the comparison.",
})}

// FillerMarkersDef — the markers of the fillers of the level a of a schedule
// in the steps of the set I: for a pair (i, j) of I with j a step of the
// group i, a leaf l, a label g and a filler of positive length there, the
// marker on l at g whose band runs, in logarithmic output frequency, from the
// position of the filler over its length.
var FillerMarkersDef = fillerMarkersDefThm{family.Define(registry.DefEntry{
	Name:  "FillerMarkersDef",
	Key:   "prop_3412e18efa022d0d",
	Const: "filler_markers",
	Type: "field_ops(complex) → " +
		"real → " +
		"filler_table → " +
		"band_positions → " +
		"num → " +
		"set(prod(num, num)) → " +
		"set(prod(num, prod(permutation(complex), prod(real, real))))",
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀T:filler_table. " +
			"∀Y:band_positions. " +
			"∀a:num. " +
			"∀I:set(prod(num, num)). " +
			"    filler_markers(E, x, T, Y, a, I) = " +
			"    {(l, (g, (exp(Y.segment(a, i, j, l, g)), exp(Y.segment(a, i, j, l, g) + T.length(i, j, l, g))))):prod( " +
			"            num, prod(permutation(complex), prod(real, real))) | " +
			"        i:num, " +
			"        j:num, " +
			"        l:num, " +
			"        g:permutation(complex) | " +
			"        (i, j) ∈ I ∧ " +
			"        j < T.steps(i) ∧ " +
			"        l ≤ window_far_leaves(x) ∧ " +
			"        g ∈ nf_group(E).carrier ∧ " +
			"        &0 < T.length(i, j, l, g)}",
	},
})}

// SymbolMarkersDef — the current markers of the symbol s at the scale of
// logarithm t: on every leaf and label that the symbol marks, the marker
// whose band runs, in logarithmic output frequency, over the width b from t
// on the leaf 0 and from t + x on a far leaf.
var SymbolMarkersDef = symbolMarkersDefThm{family.Define(registry.DefEntry{
	Name:  "SymbolMarkersDef",
	Key:   "prop_25ff068e60826ccd",
	Const: "symbol_markers",
	Type: "double_window → " +
		"num → " +
		"real → " +
		"set(prod(num, prod(permutation(complex), prod(real, real))))",
	Equations: []string{
		"∀𝒲:double_window. ∀s:num. ∀t:real. " +
			"    symbol_markers(𝒲, s, t) = " +
			"    {(l, (g, (exp(t + filler_cut(𝒲.offset, l) - filler_cut(𝒲.offset, 0)), exp(t + filler_cut(𝒲.offset, l) - filler_cut(𝒲.offset, 0) + 𝒲.width)))):prod( " +
			"            num, prod(permutation(complex), prod(real, real))) | " +
			"        l:num, " +
			"        g:permutation(complex) | " +
			"        l ≤ window_far_leaves(𝒲.offset) ∧ " +
			"        g ∈ nf_group(𝒲.host).carrier ∧ " +
			"        &0 < window_mark_length(𝒲, s, l, g)}",
	},
	Reading: "The symbol 0 is blank and has no marker, at every scale. The symbol 1 marks " +
		"the leaf 0 on the near band and the symbol 2 the far leaves on the far band, both " +
		"multiplied by the scale. At a candidate of a schedule t is its position Y.candidate(a, r).",
})}

// PacketLevelDef — the packet Q arises from the packet P by the level a of
// a schedule with the periods R, the table T and the positions Y, for the
// symbol s at the candidate number r: by the steps of the groups above s, one
// for each step of the table in decreasing order of the group and then of the
// step, each with the multipliers and the fillers of its step, followed by
// the completion step, whose multiplier on every leaf is the prime R(s) and
// whose markers are the fillers of the groups up to s and the current markers
// of s at the candidate.
var PacketLevelDef = packetLevelDefThm{family.Define(registry.DefEntry{
	Name:  "PacketLevelDef",
	Key:   "prop_1ccb90ff81023b3f",
	Const: "packet_level",
	Type: "double_window → " +
		"num → " +
		"(num → num) → " +
		"filler_table → " +
		"band_positions → " +
		"num → " +
		"num → " +
		"num → " +
		"tree_packet → " +
		"tree_packet → " +
		"bool",
	Deps: []registry.EntryLike{PacketStepDef, FillerMarkersDef, SymbolMarkersDef},
	Equations: []string{
		"∀𝒲:double_window. " +
			"∀G:num. " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Y:band_positions. " +
			"∀a s r:num. " +
			"∀P Q:tree_packet. " +
			"    packet_level(𝒲, G, R, T, Y, a, s, r, P, Q) ⇔ " +
			"    ∃m:num. ∃U:(num → tree_packet). ∃o:(num → prod(num, num)). " +
			"        U(0) = P ∧ " +
			"        U(suc(m)) = Q ∧ " +
			"        (∀q:num. q < m ⇒ s < fst(o(q)) ∧ fst(o(q)) ≤ 2 ∧ snd(o(q)) < T.steps(fst(o(q)))) ∧ " +
			"        (∀i j:num. s < i ∧ i ≤ 2 ∧ j < T.steps(i) ⇒ ∃q:num. q < m ∧ o(q) = (i, j)) ∧ " +
			"        (∀q n:num. " +
			"            q < n ∧ n < m ⇒ " +
			"            fst(o(n)) < fst(o(q)) ∨ (fst(o(n)) = fst(o(q)) ∧ snd(o(n)) < snd(o(q)))) ∧ " +
			"        (∀q:num. " +
			"            q < m ⇒ " +
			"            packet_step(𝒲.host, " +
			"                𝒲.offset, " +
			"                G, " +
			"                T.multiplier(fst(o(q)), snd(o(q))), " +
			"                filler_markers(𝒲.host, 𝒲.offset, T, Y, a, {o(q)}), " +
			"                U(q), " +
			"                U(suc(q)))) ∧ " +
			"        packet_step(𝒲.host, " +
			"            𝒲.offset, " +
			"            G, " +
			"            λl:num. complex_of_real(&R(s)), " +
			"            filler_markers(𝒲.host, 𝒲.offset, T, Y, a, {z:prod(num, num) | fst(z) ≤ s}) ∪ " +
			"            symbol_markers(𝒲, s, Y.candidate(a, r)), " +
			"            U(m), " +
			"            U(suc(m)))",
	},
	Reading: "The steps of a level go down in frequency. For the " +
		"blank symbol neither the steps nor their data mention the candidate.",
})}

// PacketBuiltDef — the packet P is built from the packet P₀ through the
// levels 1, …, a of a schedule, the level i for the symbol σ(i) at the
// candidate number κ(i).
var PacketBuiltDef = packetBuiltDefThm{family.Define(registry.DefEntry{
	Name:  "PacketBuiltDef",
	Key:   "prop_251edd8cb42b6bef",
	Const: "packet_built",
	Type: "double_window → " +
		"num → " +
		"(num → num) → " +
		"filler_table → " +
		"band_positions → " +
		"(num → num) → " +
		"(num → num) → " +
		"num → " +
		"tree_packet → " +
		"tree_packet → " +
		"bool",
	Deps: []registry.EntryLike{PacketLevelDef},
	Equations: []string{
		"∀𝒲:double_window. " +
			"∀G:num. " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Y:band_positions. " +
			"∀σ κ:(num → num). " +
			"∀B P:tree_packet. " +
			"    packet_built(𝒲, G, R, T, Y, σ, κ, 0, B, P) ⇔ P = B",
		"∀𝒲:double_window. " +
			"∀G:num. " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Y:band_positions. " +
			"∀σ κ:(num → num). " +
			"∀a:num. " +
			"∀B P:tree_packet. " +
			"    packet_built(𝒲, G, R, T, Y, σ, κ, suc(a), B, P) ⇔ " +
			"    ∃Q:tree_packet. " +
			"        packet_built(𝒲, G, R, T, Y, σ, κ, a, B, Q) ∧ " +
			"        packet_level(𝒲, G, R, T, Y, suc(a), σ(suc(a)), κ(suc(a)), Q, P)",
	},
	Reading: "The level 1 is the highest in frequency and is built first. Truncating the history " +
		"by a level gives the packet built through one level less, with the same residual width.",
})}

// RawModulusDef — the modulus of the low digits of a raw packet with the
// width index j: the auxiliary prime p to the power a₁ less j times the
// common denominator 2M of the shares, times the product of the primes of F
// to the power a₂.
var RawModulusDef = rawModulusDefThm{family.Define(registry.DefEntry{
	Name:  "RawModulusDef",
	Key:   "prop_27df86b6ef9a7b28",
	Const: "raw_modulus",
	Type:  "real → set(num) → num → num → num → num → num",
	Equations: []string{
		"∀x:real. ∀F:set(num). ∀p a₁ a₂ j:num. " +
			"    raw_modulus(x, F, p, a₁, a₂, j) = " +
			"    p ^ (a₁ - j * (2 * window_far_leaves(x))) * nat_product(F, λq:num. q) ^ a₂",
	},
})}

// RawWidthDef — the residual width of a raw packet at the calibration
// integer G with the auxiliary prime p, d high digits and the modulus H of
// the low digits: d over the batch size times log p, plus log H.
var RawWidthDef = rawWidthDefThm{family.Define(registry.DefEntry{
	Name:  "RawWidthDef",
	Key:   "prop_bf0bb3d8ed3adae2",
	Const: "raw_width",
	Type:  "num → num → num → num → real",
	Deps:  []registry.EntryLike{CalibrationBatchDef},
	Equations: []string{
		"∀G p d H:num. raw_width(G, p, d, H) = &d / &calibration_batch(G) * log(&p) + log(&H)",
	},
	Reading: "The width is the logarithmic size of the alphabets of a packet for one coordinate " +
		"and one embedding, before markers. Raising the width index by one lowers it by 2M · log p.",
})}

// RawDigitsDef — the number of digits of the output of a raw packet at a
// prime P of E: the batch size times the order of the modulus H at P, plus d
// at the primes above the auxiliary prime p.
var RawDigitsDef = rawDigitsDefThm{family.Define(registry.DefEntry{
	Name:  "RawDigitsDef",
	Key:   "prop_142bdff2c7afa4ae",
	Const: "raw_digits",
	Type:  "field_ops(complex) → num → num → num → num → set(complex) → num",
	Deps:  []registry.EntryLike{CalibrationBatchDef},
	Equations: []string{
		"∀E:field_ops(complex). ∀G p d H:num. " +
			"    raw_digits(E, G, p, d, H) = " +
			"    λP:set(complex). " +
			"        calibration_batch(G) * num_of_int(nf_order(E, P, complex_of_real(&H))) + " +
			"        COND(complex_of_real(&p) ∈ P, d, 0)",
	},
	Reading: "It is zero at the primes that divide neither the modulus nor the auxiliary prime.",
})}

// DigitLatticeDef — the vectors of n integers of E with at least κ(P) zero
// digits at every prime P: every entry number i is zero or has n times its
// order at P, plus i, at least κ(P).
var DigitLatticeDef = digitLatticeDefThm{family.Define(registry.DefEntry{
	Name:  "DigitLatticeDef",
	Key:   "prop_f2c7f2bac50047a9",
	Const: "digit_lattice",
	Type:  "field_ops(complex) → num → (set(complex) → num) → set(num → complex)",
	Deps:  []registry.EntryLike{BatchVectorsDef},
	Equations: []string{
		"∀E:field_ops(complex). ∀n:num. ∀κ:(set(complex) → num). " +
			"    digit_lattice(E, n, κ) = " +
			"    {v:num → complex | " +
			"        v ∈ batch_vectors(E, n) ∧ " +
			"        (∀P:set(complex). ∀i:num. " +
			"            nf_prime(E, P) ∧ i < n ⇒ " +
			"            v(i) = &0 ∨ &κ(P) ≤ &n * real_of_int(nf_order(E, P, v(i))) + &i)}",
	},
	Reading: "In the batch ring localized at a prime at which the shift has " +
		"order one, the variable is a uniformizer and the entry number i has n times " +
		"its order plus i for its order: the lattice is the kernel of the reduction " +
		"to the first κ(P) digits at every P. It is a submodule over the integers of E.",
})}

// AlphabetRmsDef — the root mean square of a finite set of vectors of n
// integers of E: the square root of the mean, over the vectors, the entries
// and the embeddings of E, of the squared absolute value.
var AlphabetRmsDef = alphabetRmsDefThm{family.Define(registry.DefEntry{
	Name:  "AlphabetRmsDef",
	Key:   "prop_84318fde096db59",
	Const: "alphabet_rms",
	Type:  "field_ops(complex) → num → set(num → complex) → real",
	Equations: []string{
		"∀E:field_ops(complex). ∀n:num. ∀A:set(num → complex). " +
			"    alphabet_rms(E, n, A) = " +
			"    real_sqrt(real_sum(A, " +
			"            λz:(num → complex). " +
			"                Σ_{i<n} real_sum(nf_embeddings(E), λu:(complex → complex). |u(z(i))| ^ 2)) / " +
			"        (&card(A) * &n * &nf_degree(E)))",
	},
})}

// RawAlphabetDef — A is a raw alphabet of the leaf l at the calibration
// integer G, for the matrix m, the auxiliary prime p, d high digits and the
// modulus H: a finite set of vectors of a batch of integers of E whose images
// under m run once through the classes modulo the lattice of the share of the
// leaf in the digits of the output; its size has logarithm the batch size
// times the degree times the share times the width; every entry has absolute
// value at most the exponential of the share times the width plus (log G)⁴
// at every embedding; and the logarithm of its root mean square is at most
// the share times the width, plus half the logarithm of the root
// discriminant, less half of log(2πe), plus the calibration error.
var RawAlphabetDef = rawAlphabetDefThm{family.Define(registry.DefEntry{
	Name:  "RawAlphabetDef",
	Key:   "prop_7bf780b069afaf82",
	Const: "raw_alphabet",
	Type: "field_ops(complex) → " +
		"real → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num → complex) → " +
		"num → " +
		"set(num → complex) → " +
		"bool",
	Deps: []registry.EntryLike{
		CalibrationBatchDef,
		CalibrationErrorDef,
		BatchVectorsDef,
		BatchApplyDef,
		RawWidthDef,
		RawDigitsDef,
		DigitLatticeDef,
		AlphabetRmsDef,
	},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G p d H:num. " +
			"∀m:(num → num → complex). " +
			"∀l:num. " +
			"∀A:set(num → complex). " +
			"    raw_alphabet(E, x, G, p, d, H, m, l, A) ⇔ " +
			"    finite(A) ∧ " +
			"    A ⊆ batch_vectors(E, calibration_batch(G)) ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ A ∧ " +
			"        w ∈ A ∧ " +
			"        (λi:num. " +
			"            batch_apply(calibration_batch(G), m, v, i) - " +
			"            batch_apply(calibration_batch(G), m, w, i)) ∈ " +
			"        «lattice» ⇒ " +
			"        v = w) ∧ " +
			"    (∀y:(num → complex). " +
			"        y ∈ batch_vectors(E, calibration_batch(G)) ⇒ " +
			"        ∃v:(num → complex). " +
			"            v ∈ A ∧ (λi:num. batch_apply(calibration_batch(G), m, v, i) - y(i)) ∈ «lattice») ∧ " +
			"    log(&card(A)) = &calibration_batch(G) * &nf_degree(E) * «width» ∧ " +
			"    (∀v:(num → complex). ∀i:num. ∀u:(complex → complex). " +
			"        v ∈ A ∧ i < calibration_batch(G) ∧ u ∈ nf_embeddings(E) ⇒ " +
			"        |u(v(i))| ≤ exp(«width» + log(&G) ^ 4)) ∧ " +
			"    log(alphabet_rms(E, calibration_batch(G), A)) ≤ " +
			"    «width» + " +
			"    log(nf_discriminant(E)) / (&2 * &nf_degree(E)) - " +
			"    log(&2 * π * exp(&1)) / &2 + " +
			"    calibration_error(G)",
	},
	Abbrev: Abbrev{
		{Name: "lattice", Text: "digit_lattice(E, " +
			"    calibration_batch(G), " +
			"    λP:set(complex). " +
			"        div(raw_digits(E, G, p, d, H, P), COND(l = 0, 2, 2 * window_far_leaves(x))))"},
		{Name: "width", Text: "window_leaf_share(x, l) * raw_width(G, p, d, H)"},
	},
	Reading: "The share of the leaf 0 is one half and that of a far leaf one over 2M, and " +
		"the numbers of digits are multiples of 2M, so each leaf has a whole number of digits " +
		"at every prime. The first two clauses say that sending a vector of the alphabet to the " +
		"digits of its image under the matrix is a bijection onto all the digit strings.",
})}

// PacketRawDef — P is a raw packet: it has no marker, and the vectors of the
// letters of each leaf form a raw alphabet of the leaf for the matrix of the
// leaf.
var PacketRawDef = packetRawDefThm{family.Define(registry.DefEntry{
	Name:  "PacketRawDef",
	Key:   "prop_c1ab4ea6007b7b38",
	Const: "packet_raw",
	Type: "field_ops(complex) → " +
		"real → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num → num → complex) → " +
		"tree_packet → " +
		"bool",
	Deps: []registry.EntryLike{
		RawAlphabetDef,
		TreePacketData.Fields[0],
		TreePacketData.Fields[1],
		TreePacketData.Fields[2],
	},
	Equations: []string{
		"∀E:field_ops(complex). ∀x:real. ∀G p d H:num. ∀μ:(num → num → num → complex). ∀P:tree_packet. " +
			"    packet_raw(E, x, G, p, d, H, μ, P) ⇔ " +
			"    P.markers = 0 ∧ " +
			"    (∀l:num. " +
			"        l ≤ window_far_leaves(x) ⇒ " +
			"        raw_alphabet(E, x, G, p, d, H, μ(l), l, image(P.decode(l), P.letters(l))))",
	},
	Reading: "Its residual width is raw_width(G, p, d, H), and stays so through every level.",
})}

// DigitFrameDef — the auxiliary prime p, the digit numbers d, a₁, a₂ and the
// shift δ are a digit frame at the calibration integer G for the finite set F
// of primes: p splits completely in E, lies outside F and has its logarithm
// within log 2 above (log G)³; δ has order one at every prime of E above p or
// above a prime of F; d, a₁ and a₂ are positive multiples of the common
// denominator 2M of the shares; the batch size lies between 4 and 8 times
// the degree times d; a₁ · log p lies between G¹⁰⁰ and three halves of it;
// and a₂ between G⁹⁹ and its double.
var DigitFrameDef = digitFrameDefThm{family.Define(registry.DefEntry{
	Name:  "DigitFrameDef",
	Key:   "prop_7f3380d9d1d24e6f",
	Const: "digit_frame",
	Type:  "field_ops(complex) → real → num → set(num) → num → num → num → num → complex → bool",
	Deps:  []registry.EntryLike{CalibrationBatchDef},
	Equations: []string{
		"∀E:field_ops(complex). ∀x:real. ∀G:num. ∀F:set(num). ∀p d a₁ a₂:num. ∀δ:complex. " +
			"    digit_frame(E, x, G, F, p, d, a₁, a₂, δ) ⇔ " +
			"    finite(F) ∧ " +
			"    (∀q:num. q ∈ F ⇒ nat_prime(q)) ∧ " +
			"    nf_split(E, p) ∧ " +
			"    p ∉ F ∧ " +
			"    log(&G) ^ 3 ≤ log(&p) ∧ " +
			"    log(&p) ≤ log(&G) ^ 3 + log(&2) ∧ " +
			"    (∀P:set(complex). " +
			"        nf_prime(E, P) ∧ " +
			"        (complex_of_real(&p) ∈ P ∨ (∃q:num. q ∈ F ∧ complex_of_real(&q) ∈ P)) ⇒ " +
			"        nf_order(E, P, δ) = &1) ∧ " +
			"    0 < d ∧ " +
			"    2 * window_far_leaves(x) ∣ d ∧ " +
			"    2 * window_far_leaves(x) ∣ a₁ ∧ " +
			"    2 * window_far_leaves(x) ∣ a₂ ∧ " +
			"    4 * nf_degree(E) * d ≤ calibration_batch(G) ∧ " +
			"    calibration_batch(G) ≤ 8 * nf_degree(E) * d ∧ " +
			"    &G ^ 100 ≤ &a₁ * log(&p) ∧ " +
			"    &a₁ * log(&p) ≤ &3 / &2 * &G ^ 100 ∧ " +
			"    G ^ 99 ≤ a₂ ∧ " +
			"    a₂ ≤ 2 * G ^ 99",
	},
	Reading: "At the width index j ≤ G the modulus of the low digits is raw_modulus(x, F, " +
		"p, a₁, a₂, j), and the widths so obtained go down by steps of 2M · log p from at most " +
		"3G¹⁰⁰/2 plus a quantity small against G¹⁰⁰ once F is fixed, so they stay below 2G¹⁰⁰.",
})}

// PacketLengthDef — the total nominal logarithmic length of the markers of
// a packet on the leaf l.
var PacketLengthDef = packetLengthDefThm{family.Define(registry.DefEntry{
	Name:  "PacketLengthDef",
	Key:   "prop_3cfc2b4a4bb05b29",
	Const: "packet_length",
	Type:  "tree_packet → num → real",
	Deps: []registry.EntryLike{
		TreePacketData.Fields[2],
		TreePacketData.Fields[3],
		TreePacketData.Fields[5],
	},
	Equations: []string{
		"∀P:tree_packet. ∀l:num. " +
			"    packet_length(P, l) = " +
			"    Σ_{j<P.markers} COND(P.leaf(j) = l, log(snd(P.band(j)) / fst(P.band(j))), &0)",
	},
	Reading: "All the markers count, the fillers and the markers of earlier levels " +
		"with the current ones. The enlargement by the slack is not in the nominal length.",
})}

// LiteralCodeDef — a chosen encoding by letters of the vectors of n integers
// of E that gives different vectors different letters.
var LiteralCodeDef = literalCodeDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralCodeDef",
	Key:   "prop_c2660085c5cf563",
	Const: "literal_code",
	Type:  "field_ops(complex) → num → (num → complex) → num",
	Deps:  []registry.EntryLike{BatchVectorsDef},
	Equations: []string{
		"∀E:field_ops(complex). ∀n:num. " +
			"    literal_code(E, n) = " +
			"    εf:((num → complex) → num). ∀v w:(num → complex). " +
			"        v ∈ batch_vectors(E, n) ∧ w ∈ batch_vectors(E, n) ∧ f(v) = f(w) ⇒ v = w",
	},
	Reading: "A tap of the letter of a vector is a literal tap of the vector.",
})}

// ResidueCodeDef — a chosen encoding by letters of the vectors of n integers
// of E modulo the natural number m: two vectors have one letter exactly when
// every entry of their difference is m times an integer of E.
var ResidueCodeDef = residueCodeDefThm{family.Define(registry.DefEntry{
	Name:  "ResidueCodeDef",
	Key:   "prop_146bb3ad901adaf9",
	Const: "residue_code",
	Type:  "field_ops(complex) → num → num → (num → complex) → num",
	Deps:  []registry.EntryLike{BatchVectorsDef},
	Equations: []string{
		"∀E:field_ops(complex). ∀n m:num. " +
			"    residue_code(E, n, m) = " +
			"    εf:((num → complex) → num). ∀v w:(num → complex). " +
			"        v ∈ batch_vectors(E, n) ∧ w ∈ batch_vectors(E, n) ⇒ " +
			"        (f(v) = f(w) ⇔ " +
			"            (∀i:num. " +
			"                i < n ⇒ " +
			"                ∃q:complex. q ∈ nf_integers(E).carrier ∧ v(i) - w(i) = complex_of_real(&m) * q))",
	},
	Reading: "A tap of the letter of an output modulo the prefix modulus is a prefix tap.",
})}

// PacketSystemData — the record `packet_system`. A system of packets has the
// indices α < count; at each index the packets packet(α, j), j < 6, the main
// packets x₁, x₂, y for j = 0, 1, 2 and the reserve packets z₁, z₂, z₃ for j
// = 3, 4, 5; the matrix prime(α, β) that mixes the indices; the basal depth
// depth(α); the current scale; and the residual widths width(α) of the main
// packets and reserve(α) of the reserve packets.
var PacketSystemData = family.DefineData(registry.DataEntry{
	Name: "PacketSystem",
	Type: "packet_system",
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "packet_system_of",
			Args: []string{
				"num",
				"num → num → tree_packet",
				"num → num → complex",
				"num → real",
				"real",
				"num → real",
				"num → real",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "SystemCountDef", Const: "system_count", Field: "count"},
		{Name: "SystemPacketDef", Const: "system_packet", Field: "packet"},
		{Name: "SystemPrimeDef", Const: "system_prime", Field: "prime"},
		{Name: "SystemDepthDef", Const: "system_depth", Field: "depth"},
		{Name: "SystemScaleDef", Const: "system_scale", Field: "scale"},
		{Name: "SystemWidthDef", Const: "system_width", Field: "width"},
		{Name: "SystemReserveDef", Const: "system_reserve", Field: "reserve"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "PacketSystemInduction",
		Recursion:      "PacketSystemRecursion",
		Injective:      "PacketSystemOfInjective",
		Extensionality: "PacketSystemEq",
	},
	Deps: recordRows,
})

// PacketSystemOnDef — Y is a system of packets of the double window of the
// field K with the coefficient field E, the width b, the element c and the
// height x, at the calibration integer G: it has at least one index and its
// current scale is positive; every packet is a packet of the tree whose
// letters carry entries of absolute value at most exp(G¹⁰¹) at every
// embedding and whose markers are pairwise different; at each index there is
// a finite set of old markers, common to the six packets, such that the
// markers of x₁ are the old ones and the current markers of the symbol 1 at
// the current scale, those of x₂ the old ones and the current markers of the
// symbol 2, and those of y and of the reserve packets the old ones alone;
// every frequency of the leaf band of an old marker exceeds exp(G) times the
// current scale, and its logarithmic length lies between b and (log G)⁹; the
// old markers of all the indices are at most G · (log G)⁹ in number; the
// widths lie between half of G¹⁰⁰ and its double, the reserve width at most
// the main one; on every leaf of every packet the logarithm of the root mean
// square of the alphabet is at most the share of the leaf times the width of
// the packet, plus the length of its markers on the leaf over the degree,
// plus half the logarithm of the root discriminant, less half of log(2πe),
// plus twice the calibration error; the mixing matrix has integers of E for
// entries and an inverse of the same kind; and every basal depth is within G²
// of calibration_depth(G).
var PacketSystemOnDef = packetSystemOnDefThm{family.Define(registry.DefEntry{
	Name:  "PacketSystemOnDef",
	Key:   "prop_b59cfd38ff9df4b8",
	Const: "packet_system_on",
	Type:  "double_window → num → packet_system → bool",
	Deps: []registry.EntryLike{
		CalibrationBatchDef,
		CalibrationErrorDef,
		CalibrationDepthDef,
		AlphabetRmsDef,
		TreePacketOnDef,
		SymbolMarkersDef,
		PacketLengthDef,
		TreePacketData.Fields[0],
		TreePacketData.Fields[1],
		TreePacketData.Fields[2],
		TreePacketData.Fields[3],
		TreePacketData.Fields[4],
		TreePacketData.Fields[5],
		PacketSystemData.Fields[0],
		PacketSystemData.Fields[1],
		PacketSystemData.Fields[2],
		PacketSystemData.Fields[3],
		PacketSystemData.Fields[4],
		PacketSystemData.Fields[5],
		PacketSystemData.Fields[6],
	},
	Equations: []string{
		"∀𝒲:double_window. ∀G:num. ∀Y:packet_system. " +
			"    packet_system_on(𝒲, G, Y) ⇔ " +
			"    1 ≤ Y.count ∧ " +
			"    &0 < Y.scale ∧ " +
			"    (∀α j:num. " +
			"        α < Y.count ∧ j < 6 ⇒ " +
			"        tree_packet_on(𝒲.host, 𝒲.offset, G, Y.packet(α, j)) ∧ " +
			"        (∀l a i:num. ∀u:(complex → complex). " +
			"            l ≤ window_far_leaves(𝒲.offset) ∧ " +
			"            a ∈ packet_letters(Y.packet(α, j), l) ∧ " +
			"            i < calibration_batch(G) ∧ " +
			"            u ∈ nf_embeddings(𝒲.host) ⇒ " +
			"            |u(packet_decode(Y.packet(α, j), l, a, i))| ≤ exp(&G ^ 101)) ∧ " +
			"        (∀i n:num. " +
			"            i < packet_markers(Y.packet(α, j)) ∧ " +
			"            n < packet_markers(Y.packet(α, j)) ∧ " +
			"            «marker»(α, j, i) = «marker»(α, j, n) ⇒ " +
			"            i = n)) ∧ " +
			"    (∃O:(num → set(prod(num, prod(permutation(complex), prod(real, real))))). " +
			"        (∀α:num. " +
			"            α < Y.count ⇒ " +
			"            finite(O(α)) ∧ " +
			"            (∀j:num. " +
			"                j < 6 ⇒ " +
			"                {«marker»(α, j, i):prod(num, prod(permutation(complex), prod(real, real))) | " +
			"                    i:num | " +
			"                    i < packet_markers(Y.packet(α, j))} = " +
			"                O(α) ∪ COND(j < 2, symbol_markers(𝒲, j + 1, log(Y.scale)), ∅)) ∧ " +
			"            (∀m:prod(num, prod(permutation(complex), prod(real, real))). " +
			"                m ∈ O(α) ⇒ " +
			"                Y.scale * exp(&G) < window_leaf_share(𝒲.offset, fst(m)) * fst(snd(snd(m))) ∧ " +
			"                𝒲.width ≤ log(snd(snd(snd(m))) / fst(snd(snd(m)))) ∧ " +
			"                log(snd(snd(snd(m))) / fst(snd(snd(m)))) ≤ log(&G) ^ 9)) ∧ " +
			"        &card(⋃{O(α) | α | α < Y.count}) ≤ &G * log(&G) ^ 9) ∧ " +
			"    (∀α:num. " +
			"        α < Y.count ⇒ " +
			"        &G ^ 100 / &2 ≤ Y.width(α) ∧ " +
			"        Y.width(α) ≤ &2 * &G ^ 100 ∧ " +
			"        Y.reserve(α) ≤ Y.width(α) ∧ " +
			"        &G ^ 100 / &2 ≤ Y.reserve(α) ∧ " +
			"        |Y.depth(α) - calibration_depth(G)| ≤ &G ^ 2) ∧ " +
			"    (∀α j l:num. " +
			"        α < Y.count ∧ j < 6 ∧ l ≤ window_far_leaves(𝒲.offset) ⇒ " +
			"        log(alphabet_rms(𝒲.host, " +
			"                calibration_batch(G), " +
			"                image(packet_decode(Y.packet(α, j), l), packet_letters(Y.packet(α, j), l)))) ≤ " +
			"        window_leaf_share(𝒲.offset, l) * COND(j < 3, Y.width(α), Y.reserve(α)) + " +
			"        packet_length(Y.packet(α, j), l) / &nf_degree(𝒲.host) + " +
			"        log(nf_discriminant(𝒲.host)) / (&2 * &nf_degree(𝒲.host)) - " +
			"        log(&2 * π * exp(&1)) / &2 + " +
			"        &2 * calibration_error(G)) ∧ " +
			"    (∀α β:num. α < Y.count ∧ β < Y.count ⇒ Y.prime(α, β) ∈ nf_integers(𝒲.host).carrier) ∧ " +
			"    (∃J:(num → num → complex). " +
			"        (∀α β:num. α < Y.count ∧ β < Y.count ⇒ J(α, β) ∈ nf_integers(𝒲.host).carrier) ∧ " +
			"        (∀α β:num. " +
			"            α < Y.count ∧ β < Y.count ⇒ " +
			"            module_sum(complex_add, " +
			"                &0, " +
			"                {γ:num | γ < Y.count}, " +
			"                λγ:num. Y.prime(α, γ) * J(γ, β)) = " +
			"            COND(α = β, complex_of_real(&1), complex_of_real(&0))))",
	},
	Abbrev: Abbrev{
		{Name: "marker", Text: "λα:num. λj:num. λi:num. " +
			"    (packet_leaf(Y.packet(α, j), i), " +
			"        (packet_label(Y.packet(α, j), i), packet_band(Y.packet(α, j), i)))"},
	},
	Reading: "The nominal output band of a current marker is the band of the pattern times " +
		"the current scale. The old markers are those kept from earlier stages and the auxiliary " +
		"ones; the frequencies of their leaf bands lie far above the current scale. The widths " +
		"are the logarithmic size parameters of the packets before the enlargement for markers.",
})}

// SystemTestDef — a test of a system of packets at the prefix level L. The
// family f is the main packets for f = 0, the reserve packets for f = 1 and
// both for f = 2. The test holds the packets of the family with their
// markers; a prefix tap of every output modulo the prefix modulus of F at
// the level L through the prefix top; for r ≥ 1 a literal tap of every primed
// output through the basal depth of its index; and for r = 2 a literal tap,
// at each index α and each row ρ < 3 of the matrix m, of the combination of
// the primed outputs with the coefficients of the row, of the main packets or
// for f = 2 of the sums of a main and a reserve packet, through the basal
// depth of α plus the increment h(ρ).
var SystemTestDef = systemTestDefThm{family.Define(registry.DefEntry{
	Name:  "SystemTestDef",
	Key:   "prop_107f5b90a5ca6630",
	Const: "system_test",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"packet_system → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"window_test",
	Deps: []registry.EntryLike{
		CalibrationBatchDef,
		CalibrationMarkerTopDef,
		CalibrationPrefixTopDef,
		PrefixModulusDef,
		PacketReadingDef,
		LiteralCodeDef,
		ResidueCodeDef,
		PacketSystemData.Fields[0],
		PacketSystemData.Fields[1],
		PacketSystemData.Fields[2],
		PacketSystemData.Fields[3],
	},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀f L r:num. " +
			"∀m:(num → num → complex). " +
			"∀h:(num → real). " +
			"    system_test(E, Θ, x, G, δ, μ, F, Y, f, L, r, m, h) = " +
			"    packet_reading(E, " +
			"        Θ, " +
			"        x, " +
			"        G, " +
			"        δ, " +
			"        μ, " +
			"        «slots» * Y.count, " +
			"        λq:num. Y.packet(div(q, «slots»), COND(f = 1, 3, 0) + rem(q, «slots»)), " +
			"        calibration_marker_top(G), " +
			"        COND(r = 0, " +
			"            «slots» * Y.count, " +
			"            COND(r = 1, 2 * («slots» * Y.count), 2 * («slots» * Y.count) + 3 * Y.count)), " +
			"        λj:num. λv:(num → num → complex). " +
			"            COND(j < «slots» * Y.count, " +
			"                residue_code(E, calibration_batch(G), prefix_modulus(F, L), v(j)), " +
			"                COND(j < 2 * («slots» * Y.count), " +
			"                    literal_code(E, " +
			"                        calibration_batch(G), " +
			"                        λi:num. " +
			"                            module_sum(complex_add, " +
			"                                &0, " +
			"                                {β:num | β < Y.count}, " +
			"                                λβ:num. " +
			"                                    Y.prime(div(j - «slots» * Y.count, «slots»), β) * " +
			"                                    v(«slots» * β + rem(j - «slots» * Y.count, «slots»), i))), " +
			"                    literal_code(E, " +
			"                        calibration_batch(G), " +
			"                        λi:num. " +
			"                            module_sum(complex_add, " +
			"                                &0, " +
			"                                {β:num | β < Y.count}, " +
			"                                λβ:num. " +
			"                                    module_sum(complex_add, " +
			"                                        &0, " +
			"                                        {s:num | s < 3}, " +
			"                                        λs:num. " +
			"                                            Y.prime(div(j - 2 * («slots» * Y.count), 3), β) * " +
			"                                            m(rem(j - 2 * («slots» * Y.count), 3), s) * " +
			"                                            (v(«slots» * β + s, i) + " +
			"                                                COND(f = 2, " +
			"                                                    v(«slots» * β + 3 + s, i), " +
			"                                                    &0))))))), " +
			"        λj:num. " +
			"            COND(j < «slots» * Y.count, " +
			"                calibration_prefix_top(G), " +
			"                COND(j < 2 * («slots» * Y.count), " +
			"                    Y.depth(div(j - «slots» * Y.count, «slots»)), " +
			"                    Y.depth(div(j - 2 * («slots» * Y.count), 3)) + " +
			"                    h(rem(j - 2 * («slots» * Y.count), 3)))))",
	},
	Abbrev: Abbrev{
		{Name: "slots", Text: "COND(f = 2, 6, 3)"},
	},
	Reading: "With r = 0 it is the prior of the family, its markers and prefix taps; with r = " +
		"1 the base, which adds the basal taps; with f = 0 and r = 2 a pure test and with f = 2 and " +
		"r = 2 a mixed test, for the rows of m and the increments h. The primed outputs are the " +
		"outputs mixed over the indices by the matrix of the system, at one slot and one coordinate.",
})}

// SystemCostDef — the normalized cost of a test of a system of packets under
// the zero-scale cost C: the cost of the test less the cost of the background
// of its family of packets, divided by the number of indices, the batch size
// and the mass of the sector of the root.
var SystemCostDef = systemCostDefThm{family.Define(registry.DefEntry{
	Name:  "SystemCostDef",
	Key:   "prop_d7100551bb04187d",
	Const: "system_cost",
	Type: "(window_test → real) → " +
		"field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"packet_system → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"real",
	Deps: []registry.EntryLike{
		CalibrationBatchDef,
		CalibrationPitchDef,
		RootSectorDef,
		PacketFrameDef,
		WindowTestPileDef,
		SystemTestDef,
		PacketSystemData.Fields[0],
		PacketSystemData.Fields[1],
	},
	Equations: []string{
		"∀C:(window_test → real). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀f L r:num. " +
			"∀m:(num → num → complex). " +
			"∀h:(num → real). " +
			"    system_cost(C, E, Θ, x, G, δ, μ, F, Y, f, L, r, m, h) = " +
			"    (C(system_test(E, Θ, x, G, δ, μ, F, Y, f, L, r, m, h)) - " +
			"        C(window_test_pile(COND(f = 2, 6, 3) * Y.count, " +
			"                λq:num. " +
			"                    packet_frame(E, " +
			"                        Θ, " +
			"                        x, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        Y.packet(div(q, COND(f = 2, 6, 3)), " +
			"                            COND(f = 1, 3, 0) + rem(q, COND(f = 2, 6, 3))))))) / " +
			"    (&Y.count * " +
			"        &calibration_batch(G) * " +
			"        sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)}))",
	},
	Reading: "The value of the background of taps is subtracted, so the empty test costs zero. " +
		"The increment of a test above its base is a difference of two normalized costs, and an " +
		"estimate in the prefix average is an estimate of prefix_average(G, ·) of such a difference.",
})}

// LevelMultiplierDef — the multiplier of a whole level on the leaf l for the
// symbol s: the completion prime R(s) times the multipliers of all the steps
// of the groups above s.
var LevelMultiplierDef = levelMultiplierDefThm{family.Define(registry.DefEntry{
	Name:  "LevelMultiplierDef",
	Key:   "prop_1b1c88292a75c340",
	Const: "level_multiplier",
	Type:  "(num → num) → filler_table → num → num → complex",
	Equations: []string{
		"∀R:(num → num). ∀T:filler_table. ∀s l:num. " +
			"    level_multiplier(R, T, s, l) = " +
			"    complex_of_real(&R(s)) * Π_{i∈{i:num | s < i ∧ i ≤ 2}} Π_{j<T.steps(i)} T.multiplier(i, j, l)",
	},
	Reading: "The vectors of a leaf after a level are the old ones times this number plus digits.",
})}

// FreshContextDef — the context of m fresh variables over the field K: the
// variable i has the alphabet Q(i) and the sector S(i), and its only tap is
// the leg i at the origin.
var FreshContextDef = freshContextDefThm{family.Define(registry.DefEntry{
	Name:  "FreshContextDef",
	Key:   "prop_2ce04802dcb8cebc",
	Const: "fresh_context",
	Type:  "field_ops(A) → num → (num → set(num)) → (num → prod(real, real)) → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀m:num. ∀Q:(num → set(num)). ∀S:(num → prod(real, real)). " +
			"    fresh_context(K, m, Q, S) = " +
			"    cone_context_of(m, " +
			"        Q, " +
			"        S, " +
			"        m, " +
			"        λj:num. λk:num. &0, " +
			"        λx:(num → num). " +
			"            site_word(field_ring(K), " +
			"                λj:num. COND(j < m, {number_label(a) | a | a ∈ Q(j)}, {λk:num. 0}), " +
			"                λj:num. COND(j < m, number_label(x(j)), λk:num. 0)))",
	},
	Reading: "It is the body of the test with these variables and their taps at " +
		"zero. The variables are independent, and each is tapped at zero and nowhere else.",
})}

// FieldConvolutionDef — the convolution of two vectors of N coefficients of
// the field F: the coefficient number m is the sum of the products a(i) ·
// b(m − i) over the pairs of indices below N.
var FieldConvolutionDef = fieldConvolutionDefThm{family.Define(registry.DefEntry{
	Name:  "FieldConvolutionDef",
	Key:   "prop_1ed0dbf644e8978d",
	Const: "field_convolution",
	Type:  "field_ops(num) → num → (num → num) → (num → num) → num → num",
	Equations: []string{
		"∀F:field_ops(num). ∀N:num. ∀a b:(num → num). " +
			"    field_convolution(F, N, a, b) = " +
			"    λm:num. " +
			"        module_sum(F.add, " +
			"            F.zero, " +
			"            {i:num | i < N ∧ i ≤ m ∧ m - i < N}, " +
			"            λi:num. F.mul(a(i), b(m - i)))",
	},
	Reading: "The coefficients of the product of the two polynomials. Those from " +
		"2N − 1 on are zero, so the vector is already padded by a zero to the length 2N.",
})}

// VectorCodingDef — the group X on letters with the map ψ is a coding of the
// vectors of N coefficients of the field F: X is an abelian group and ψ a
// bijection of its carrier onto the vectors that carries its law to the
// addition of vectors.
var VectorCodingDef = vectorCodingDefThm{family.Define(registry.DefEntry{
	Name:  "VectorCodingDef",
	Key:   "prop_af540a0752c56f11",
	Const: "vector_coding",
	Type:  "field_ops(num) → num → group_ops(num) → (num → num → num) → bool",
	Equations: []string{
		"∀F:field_ops(num). ∀N:num. ∀X:group_ops(num). ∀ψ:(num → num → num). " +
			"    vector_coding(F, N, X, ψ) ⇔ " +
			"    abelian_group_on(X) ∧ " +
			"    (∀a:num. " +
			"        a ∈ X.carrier ⇒ " +
			"        (∀i:num. i < N ⇒ ψ(a, i) ∈ F.carrier) ∧ (∀i:num. N ≤ i ⇒ ψ(a, i) = F.zero)) ∧ " +
			"    (∀v:(num → num). " +
			"        (∀i:num. i < N ⇒ v(i) ∈ F.carrier) ∧ (∀i:num. N ≤ i ⇒ v(i) = F.zero) ⇒ " +
			"        ∃a:num. a ∈ X.carrier ∧ ψ(a) = v) ∧ " +
			"    (∀a c:num. a ∈ X.carrier ∧ c ∈ X.carrier ∧ ψ(a) = ψ(c) ⇒ a = c) ∧ " +
			"    (∀a c:num. " +
			"        a ∈ X.carrier ∧ c ∈ X.carrier ⇒ ψ(X.mul(a, c)) = (λi:num. F.add(ψ(a, i), ψ(c, i))))",
	},
})}

// FarGateDef — the term of gates of the subtree of height h under the node
// number j at the depth d of the far side: the input j + 1 at the height
// zero, and at a greater height the gate with the maps β(d, j) into the
// groups X(d, j), with the sector of the node for output, of the terms of the
// two children.
var FarGateDef = farGateDefThm{family.Define(registry.DefEntry{
	Name:  "FarGateDef",
	Key:   "prop_178483b231283d64",
	Const: "far_gate",
	Type: "real → " +
		"(num → num → D → num → num → num) → " +
		"(num → num → D → group_ops(num)) → " +
		"num → " +
		"num → " +
		"num → " +
		"gate_term(D)",
	Deps: []registry.EntryLike{FarSectorDef},
	Equations: []string{
		"∀η:real. ∀β:(num → num → D → num → num → num). ∀X:(num → num → D → group_ops(num)). ∀d j:num. " +
			"    far_gate(η, β, X, 0, d, j) = term_leaf⟨D:D⟩(j + 1)",
		"∀η:real. ∀β:(num → num → D → num → num → num). ∀X:(num → num → D → group_ops(num)). ∀h d j:num. " +
			"    far_gate(η, β, X, suc(h), d, j) = " +
			"    term_gate(β(d, j), " +
			"        X(d, j), " +
			"        far_sector(η, d, j), " +
			"        far_gate(η, β, X, h, suc(d), 2 * j), " +
			"        far_gate(η, β, X, h, suc(d), 2 * j + 1))",
	},
})}

// FreshQueriesDef — m fresh inputs in the group X, the input a on the sector
// I(a), with the power queries of s lines from the origin: after the tap of
// each input at the origin, the query of the input a on the line j, with the
// multiplier u(a, j), from the origin to the depth t(j), the queries of one
// input in a row.
var FreshQueriesDef = freshQueriesDefThm{family.Define(registry.DefEntry{
	Name:  "FreshQueriesDef",
	Key:   "prop_ec8eebe033575bf9",
	Const: "fresh_queries",
	Type: "field_ops(A) → " +
		"group_ops(num) → " +
		"(num → prod(real, real)) → " +
		"(num → A) → " +
		"(num → num → A) → " +
		"A → " +
		"(num → real) → " +
		"num → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:(num → prod(real, real)). " +
			"∀τ:(num → A). " +
			"∀u:(num → num → A). " +
			"∀η:A. " +
			"∀t:(num → real). " +
			"∀m s:num. " +
			"    fresh_queries(K, X, I, τ, u, η, t, m, s) = " +
			"    probe_list_attach(K, " +
			"        fresh_context(K, m, λa:num. X.carrier, I), " +
			"        λq:num. " +
			"            power_query(K, " +
			"                X, " +
			"                I(div(q, s)), " +
			"                τ, " +
			"                u(div(q, s), rem(q, s)), " +
			"                η, " +
			"                depth_site(&0), " +
			"                depth_site(t(rem(q, s)))), " +
			"        λq:num. λx:(num → num). x(div(q, s)), " +
			"        m * s)",
	},
	Deps: []registry.EntryLike{FreshContextDef},
	Reading: "The context has the m variables of the inputs and no other. Its legs are the " +
		"m taps and, for the input a and the line j, the three legs m + 3 · (a · s + j) and the " +
		"next two: the tap of the input at the origin, its power index at the depth t(j) and its " +
		"coefficient index at the origin. All the queries use the lifts τ and the modulus η.",
})}
