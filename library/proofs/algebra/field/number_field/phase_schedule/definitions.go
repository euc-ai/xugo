package phase_schedule

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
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

var CalibrationSpanDef = calibrationSpanDefThm{family.Define(registry.DefEntry{
	Name:  "CalibrationSpanDef",
	Key:   "prop_f0fc8a128007d11",
	Deps:  []registry.EntryLike{},
	Const: "calibration_span",
	Type:  "num → real",
	Equations: []string{
		"∀G:num. calibration_span(G) = log(&G) ^ 8",
	},
	Reading: "The unit of length of a level at the calibration integer " +
		"G: the three completion periods are near one, two and three times " +
		"it, and each filler group after the first is near one of it.",
})}

var CalibrationSlackDef = calibrationSlackDefThm{family.Define(registry.DefEntry{
	Name:  "CalibrationSlackDef",
	Key:   "prop_eacf5bb08d8e998",
	Deps:  []registry.EntryLike{},
	Const: "calibration_slack",
	Type:  "num → real",
	Equations: []string{
		"∀G:num. calibration_slack(G) = exp(-(log(&G) ^ 2))",
	},
	Reading: "The enlargement of a marker's band at the calibration integer G. It is " +
		"positive, at most one for G ≥ 1, and smaller than every fixed power of 1/G as G grows.",
})}

var PhasePrecisionDef = phasePrecisionDefThm{family.Define(registry.DefEntry{
	Name: "PhasePrecisionDef",
	Key:  "prop_c677ed49bc5637e0",
	Deps: []registry.EntryLike{
		CalibrationSlackDef,
	},
	Const: "phase_precision",
	Type:  "num → real",
	Equations: []string{
		"∀G:num. phase_precision(G) = calibration_slack(G) / (&40 * &G ^ 6)",
	},
	Reading: "The precision asked of each phase as a fraction of its period. On " +
		"a period of at most 2·G⁶ it is a deviation of at most a twentieth of the slack.",
})}

var PhaseOrderDef = phaseOrderDefThm{family.Define(registry.DefEntry{
	Name: "PhaseOrderDef",
	Key:  "prop_b45ad1c19961c451",
	Deps: []registry.EntryLike{
		PhasePrecisionDef,
	},
	Const: "phase_order",
	Type:  "num → num",
	Equations: []string{
		"∀G:num. " +
			"    phase_order(G) = " +
			"    εN:num. &1 / phase_precision(G) ^ 3 ≤ &N ∧ (∀m:num. &1 / phase_precision(G) ^ 3 ≤ &m ⇒ N ≤ m)",
	},
	Reading: "The least natural number that is at least the inverse cube of the " +
		"phase precision: the bound on the coefficients of the relations the periods avoid.",
})}

var ReciprocalNonresonantDef = reciprocalNonresonantDefThm{family.Define(registry.DefEntry{
	Name:  "ReciprocalNonresonantDef",
	Key:   "prop_773ec2982e01d31a",
	Deps:  []registry.EntryLike{},
	Const: "reciprocal_nonresonant",
	Type:  "num → num → (num → real) → bool",
	Equations: []string{
		"∀n N:num. ∀R:(num → real). " +
			"    reciprocal_nonresonant(n, N, R) ⇔ " +
			"    ∀h:(num → int). " +
			"        (∀i:num. i < n ⇒ |h(i)| ≤ &N) ∧ (∃i:num. i < n ∧ h(i) ≠ &0) ⇒ " +
			"        Σ_{i<n} real_of_int(h(i)) / R(i) ≠ &0",
	},
	Reading: "No integer combination of the reciprocals of the periods R(0), …, " +
		"R(n − 1) with coefficients of absolute value at most N, not all zero, vanishes. " +
		"For N ≥ 1 it makes every period nonzero, a division by zero being zero.",
})}

var CalibrationForbiddenDef = calibrationForbiddenDefThm{family.Define(registry.DefEntry{
	Name:  "CalibrationForbiddenDef",
	Key:   "prop_b6e602e1020e19b0",
	Deps:  []registry.EntryLike{},
	Const: "calibration_forbidden",
	Type:  "num → num → set(num) → bool",
	Equations: []string{
		"∀k G:num. ∀F:set(num). " +
			"    calibration_forbidden(k, G, F) ⇔ " +
			"    finite(F) ∧ (∀p:num. p ∈ F ⇒ nat_prime(p) ∧ k < p) ∧ Σ_{p∈F} log(&p) ≤ log(&G) ^ 4",
	},
	Reading: "F is a set of primes the schedule may be told to avoid at the " +
		"calibration integer G: finitely many primes above the truncation k whose " +
		"product is at most exp((log G)⁴). The empty set qualifies at every G.",
})}

var CalibratedPeriodsDef = calibratedPeriodsDefThm{family.Define(registry.DefEntry{
	Name: "CalibratedPeriodsDef",
	Key:  "prop_b771042673fc72ef",
	Deps: []registry.EntryLike{
		CalibrationSpanDef,
		PhaseOrderDef,
		ReciprocalNonresonantDef,
	},
	Const: "calibrated_periods",
	Type:  "field_ops(complex) → num → set(num) → (num → num) → bool",
	Equations: []string{
		"∀E:field_ops(complex). ∀G:num. ∀F:set(num). ∀P:(num → num). " +
			"    calibrated_periods(E, G, F, P) ⇔ " +
			"    (∀i:num. i < 4 ⇒ nf_split(E, P(i)) ∧ P(i) ∉ F) ∧ " +
			"    (∀i:num. " +
			"        i < 3 ⇒ " +
			"        &(i + 1) * calibration_span(G) < log(&P(i)) ∧ " +
			"        log(&P(i)) ≤ &(i + 1) * calibration_span(G) + log(&2)) ∧ " +
			"    &G ^ 6 < log(&P(3)) ∧ " +
			"    log(&P(3)) ≤ &G ^ 6 + log(&2) ∧ " +
			"    reciprocal_nonresonant(4, phase_order(G), λi:num. log(&P(i)))",
	},
	Reading: "P(0), P(1), P(2) are the completion primes of the symbols 0, 1, 2 and " +
		"P(3) the auxiliary prime: primes outside F that split completely in E, the " +
		"logarithm of P(i) within log 2 above (i + 1) spans, that of P(3) within log 2 above " +
		"G⁶, and the four logarithms free of reciprocal relations up to the phase order.",
})}

var WindowMarkLengthDef = windowMarkLengthDefThm{family.Define(registry.DefEntry{
	Name:  "WindowMarkLengthDef",
	Key:   "prop_1ab3d76a78eb95a7",
	Deps:  []registry.EntryLike{},
	Const: "window_mark_length",
	Type:  "double_window → num → num → permutation(complex) → real",
	Equations: []string{
		"∀𝒲:double_window. ∀s l:num. ∀g:permutation(complex). " +
			"    window_mark_length(𝒲, s, l, g) = " +
			"    lebesgue_integral(λu:real. COND(&0 < u, window_mark(𝒲, s, l, g, u) / u, &0))",
	},
	Reading: "The logarithmic length of the mark that the symbol s puts " +
		"on the leaf l at the label g. The symbol 0 is blank and marks nothing.",
})}

var FillerCutDef = fillerCutDefThm{family.Define(registry.DefEntry{
	Name:  "FillerCutDef",
	Key:   "prop_72cfc7d6a32e373c",
	Deps:  []registry.EntryLike{},
	Const: "filler_cut",
	Type:  "real → num → real",
	Equations: []string{
		"∀x:real. ∀l:num. filler_cut(x, l) = COND(l = 0, &1, &1 + x)",
	},
	Reading: "Where the first filler group is cut on the leaf l: one unit above " +
		"the logarithm of the lower end of the band a mark of that leaf can occupy, " +
		"the near band on the leaf 0 and the far band at height x on every other leaf.",
})}

// FillerTableData — the record `filler_table`: `filler_table_of(n, q, v, π,
// λ)` packs the fillers of one level. The group i has the steps j < n(i);
// the step (i, j) has the rational prime q(i, j), the place v(i, j) above
// it and, on the leaf l, the multiplier π(i, j, l); λ(i, j, l, g) is the
// nominal logarithmic length of its filler on the leaf l at the label g,
// zero where the step leaves that pair alone. Under a binder T of the type,
// `T.steps(i)` is n(i) and `T.length(i, j, l, g)` is λ(i, j, l, g).
var FillerTableData = family.DefineData(registry.DataEntry{
	Name: "FillerTable",
	Type: "filler_table",
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "filler_table_of",
			Args: []string{
				"num → num",
				"num → num → num",
				"num → num → set(complex)",
				"num → num → num → complex",
				"num → num → num → permutation(complex) → real",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "FillerStepsDef", Const: "filler_steps", Field: "steps"},
		{Name: "FillerPrimeDef", Const: "filler_prime", Field: "prime"},
		{Name: "FillerPlaceDef", Const: "filler_place", Field: "place"},
		{Name: "FillerMultiplierDef", Const: "filler_multiplier", Field: "multiplier"},
		{Name: "FillerLengthDef", Const: "filler_length", Field: "length"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "FillerTableInduction",
		Recursion:      "FillerTableRecursion",
		Injective:      "FillerTableOfInjective",
		Extensionality: "FillerTableEq",
	},
	Deps: recordRows,
})

var FillerPartitionDef = fillerPartitionDefThm{family.Define(registry.DefEntry{
	Name: "FillerPartitionDef",
	Key:  "prop_7331f0d4e9310d41",
	Deps: []registry.EntryLike{
		CalibrationSlackDef,
		WindowMarkLengthDef,
		FillerCutDef,
		FillerTableData.Fields[0],
		FillerTableData.Fields[1],
		FillerTableData.Fields[2],
		FillerTableData.Fields[3],
		FillerTableData.Fields[4],
	},
	Const: "filler_partition",
	Type:  "double_window → num → (num → num) → set(num) → filler_table → bool",
	Equations: []string{
		"∀𝒲:double_window. ∀G:num. ∀P:(num → num). ∀F:set(num). ∀T:filler_table. " +
			"    filler_partition(𝒲, G, P, F, T) ⇔ " +
			"    T.steps(0) = 2 ∧ " +
			"    &1 + 𝒲.offset < log(&P(0)) ∧ " +
			"    (∀l:num. ∀g:permutation(complex). " +
			"        l ≤ window_far_leaves(𝒲.offset) ∧ g ∈ nf_group(𝒲.host).carrier ⇒ " +
			"        T.length(0, 0, l, g) = filler_cut(𝒲.offset, l) ∧ " +
			"        T.length(0, 1, l, g) = log(&P(0)) - filler_cut(𝒲.offset, l)) ∧ " +
			"    (∀i j:num. " +
			"        1 ≤ i ∧ i ≤ 2 ∧ j < T.steps(i) ⇒ " +
			"        nf_split(𝒲.host, T.prime(i, j)) ∧ " +
			"        T.prime(i, j) ∉ F ∧ " +
			"        T.place(i, j) ∈ nf_above(𝒲.host, T.prime(i, j)) ∧ " +
			"        (∃l:num. ∃g:permutation(complex). " +
			"            l ≤ window_far_leaves(𝒲.offset) ∧ " +
			"            g ∈ nf_group(𝒲.host).carrier ∧ " +
			"            &0 < T.length(i, j, l, g)) ∧ " +
			"        (∀l:num. ∀g:permutation(complex). " +
			"            l ≤ window_far_leaves(𝒲.offset) ∧ g ∈ nf_group(𝒲.host).carrier ⇒ " +
			"            T.length(i, j, l, g) = &0 ∨ log(&T.prime(i, j)) ≤ T.length(i, j, l, g)) ∧ " +
			"        (∀l:num. " +
			"            l ≤ window_far_leaves(𝒲.offset) ⇒ " +
			"            T.multiplier(i, j, l) ∈ nf_integers(𝒲.host).carrier ∧ " +
			"            image(𝒲.host.mul(T.multiplier(i, j, l)), nf_integers(𝒲.host).carrier) = " +
			"            {z:complex | " +
			"                z ∈ nf_integers(𝒲.host).carrier ∧ " +
			"                (∀g:permutation(complex). " +
			"                    g ∈ nf_group(𝒲.host).carrier ∧ &0 < T.length(i, j, l, g) ⇒ " +
			"                    permutation_map(g, z) ∈ T.place(i, j))} ∧ " +
			"            ((∀g:permutation(complex). " +
			"                    g ∈ nf_group(𝒲.host).carrier ⇒ T.length(i, j, l, g) = &0) ⇒ " +
			"                T.multiplier(i, j, l) = complex_of_real(&1)) ∧ " +
			"            (∀u:(complex → complex). " +
			"                u ∈ nf_embeddings(𝒲.host) ⇒ |u(T.multiplier(i, j, l))| ≤ &P(i)))) ∧ " +
			"    (∀i l:num. ∀g:permutation(complex). " +
			"        1 ≤ i ∧ i ≤ 2 ∧ l ≤ window_far_leaves(𝒲.offset) ∧ g ∈ nf_group(𝒲.host).carrier ⇒ " +
			"        Σ_{j<T.steps(i)} T.length(i, j, l, g) = " +
			"        log(&P(i)) - " +
			"        log(&P(i - 1)) - " +
			"        window_mark_length(𝒲, i, l, g) + " +
			"        window_mark_length(𝒲, i - 1, l, g) ∧ " +
			"        Σ_{j<T.steps(i)} T.length(i, j, l, g) ≤ " +
			"        (Σ_{j<T.steps(i)} COND(&0 < T.length(i, j, l, g), log(&T.prime(i, j)), &0)) + " +
			"        calibration_slack(G)) ∧ " +
			"    (∀i l:num. " +
			"        1 ≤ i ∧ i ≤ 2 ∧ l ≤ window_far_leaves(𝒲.offset) ⇒ " +
			"        ∃A:num. Π_{j<T.steps(i)} T.multiplier(i, j, l) = complex_of_real(&A))",
	},
	Reading: "T cuts the three filler groups of a level into fillers. The group 0 has length " +
		"log P(0) at every pair of a leaf and a label and is cut once, at the filler cut. Each step " +
		"of the groups 1 and 2 has a prime outside F that splits completely in E and a place above " +
		"it; it touches some pairs, each with one filler at least as long as the logarithm of the " +
		"prime, and on each leaf its multiplier is an integer of E generating the product of the " +
		"primes g⁻¹(v) over the labels g it touches there, the number 1 where it touches none, and " +
		"at most P(i) in absolute value at every embedding. At each pair the fillers of the group i " +
		"add up to log P(i) − log P(i − 1) less the mark length of the symbol i plus that of the " +
		"symbol i − 1, exceeding the logarithms of their primes by at most the slack in total, and " +
		"on each leaf the multipliers of a group have a natural number as their product.",
})}

var FillerBlockDef = fillerBlockDefThm{family.Define(registry.DefEntry{
	Name: "FillerBlockDef",
	Key:  "prop_c27b9606c4333cb8",
	Deps: []registry.EntryLike{
		FillerTableData.Fields[0],
		FillerTableData.Fields[4],
	},
	Const: "filler_block",
	Type:  "double_window → filler_table → bool",
	Equations: []string{
		"∀𝒲:double_window. ∀T:filler_table. " +
			"    filler_block(𝒲, T) ⇔ " +
			"    ∀i j l:num. ∀g g':permutation(complex). " +
			"        i ≤ 2 ∧ " +
			"        j < T.steps(i) ∧ " +
			"        l ≤ window_far_leaves(𝒲.offset) ∧ " +
			"        g ∈ nf_group(𝒲.host).carrier ∧ " +
			"        g' ∈ nf_group(𝒲.host).carrier ∧ " +
			"        (g ∈ window_leaf_labels(𝒲, l) ⇔ g' ∈ window_leaf_labels(𝒲, l)) ⇒ " +
			"        T.length(i, j, l, g) = T.length(i, j, l, g')",
	},
	Reading: "At every step of the three groups and on every leaf, the length of the " +
		"filler at a label of the group of the host depends only on whether the label lies " +
		"in the marked fibre of the leaf, window_leaf_labels: the labels whose restriction " +
		"to the base field is the identity on the leaf 0, the Frobenius element of the " +
		"window on every other leaf. Where that fibre is the whole group or empty, the " +
		"lengths of the leaf do not depend on the label. It asks nothing else of T.",
})}

var BlockFillerPartitionSupplyDef = blockFillerPartitionSupplyDefThm{family.Define(registry.DefEntry{
	Name: "BlockFillerPartitionSupplyDef",
	Key:  "prop_b8fcedbbf4b27c24",
	Deps: []registry.EntryLike{
		CalibrationForbiddenDef,
		CalibratedPeriodsDef,
		FillerPartitionDef,
		FillerBlockDef,
	},
	Const: "block_filler_partition_supply",
	Type:  "double_window → num → bool",
	Equations: []string{
		"∀𝒲:double_window. ∀k:num. " +
			"    block_filler_partition_supply(𝒲, k) ⇔ " +
			"    ∃G₀:num. ∀G:num. ∀F:set(num). ∀P:(num → num). " +
			"        G₀ ≤ G ∧ calibration_forbidden(k, G, F) ∧ calibrated_periods(𝒲.host, G, F, P) ⇒ " +
			"        ∃T:filler_table. filler_partition(𝒲, G, P, F, T) ∧ filler_block(𝒲, T)",
	},
	Reading: "The supply of filler partitions with every partition a block: for every large " +
		"calibration integer, every admissible set of forbidden primes above the truncation k and " +
		"every choice of calibrated periods, the level has a filler partition whose lengths on a " +
		"leaf depend only on whether the label lies in the marked fibre of the leaf.",
})}

var FillerBeforeDef = fillerBeforeDefThm{family.Define(registry.DefEntry{
	Name: "FillerBeforeDef",
	Key:  "prop_f1304f46e5e5d7b9",
	Deps: []registry.EntryLike{
		FillerTableData.Fields[0],
		FillerTableData.Fields[4],
	},
	Const: "filler_before",
	Type:  "filler_table → num → num → num → permutation(complex) → real",
	Equations: []string{
		"∀T:filler_table. ∀i j l:num. ∀g:permutation(complex). " +
			"    filler_before(T, i, j, l, g) = " +
			"    (Σ_{r<i} Σ_{n<T.steps(r)} T.length(r, n, l, g)) + Σ_{n<j} T.length(i, n, l, g)",
	},
	Reading: "The total length, at the pair of the leaf l and the label g, of the fillers that " +
		"come before the step j of the group i: all of the earlier groups and the earlier steps of " +
		"the group i. At the group 3 and the step 0 it is the total length of the fillers of the pair.",
})}

var TilingOffsetDef = tilingOffsetDefThm{family.Define(registry.DefEntry{
	Name: "TilingOffsetDef",
	Key:  "prop_febf217cd31c5419",
	Deps: []registry.EntryLike{
		WindowMarkLengthDef,
		FillerCutDef,
		FillerBeforeDef,
	},
	Const: "tiling_offset",
	Type:  "double_window → filler_table → num → num → num → num → permutation(complex) → real",
	Equations: []string{
		"∀𝒲:double_window. ∀T:filler_table. ∀s i j l:num. ∀g:permutation(complex). " +
			"    tiling_offset(𝒲, T, s, i, j, l, g) = " +
			"    filler_before(T, i, j, l, g) + " +
			"    COND(filler_cut(𝒲.offset, l) ≤ filler_before(T, i, j, l, g), " +
			"        window_mark_length(𝒲, s, l, g), " +
			"        &0)",
	},
	Reading: "Where the filler of the step j of the group i begins in the period of the " +
		"symbol s at a pair: the fillers are laid from zero in their order, and those from the " +
		"cut on are moved up by the length of the mark of s, which takes the place from the cut.",
})}

// BandPositionsData — the record `band_positions`: `band_positions_of(t, y)`
// packs where the bands of a schedule lie, in logarithmic output frequency.
// t(a, k) is the logarithm of the k-th candidate scale of the level a, and
// y(a, i, j, l, g) the left end of the filler of the step j of the group i
// on the leaf l at the label g, at the level a. Under a binder Y of the
// type they are `Y.candidate(a, k)` and `Y.segment(a, i, j, l, g)`.
var BandPositionsData = family.DefineData(registry.DataEntry{
	Name: "BandPositions",
	Type: "band_positions",
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "band_positions_of",
			Args: []string{
				"num → num → real",
				"num → num → num → num → permutation(complex) → real",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "BandCandidateDef", Const: "band_candidate", Field: "candidate"},
		{Name: "BandSegmentDef", Const: "band_segment", Field: "segment"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "BandPositionsInduction",
		Recursion:      "BandPositionsRecursion",
		Injective:      "BandPositionsOfInjective",
		Extensionality: "BandPositionsEq",
	},
	Deps: recordRows,
})

var PlacedBandsDef = placedBandsDefThm{family.Define(registry.DefEntry{
	Name: "PlacedBandsDef",
	Key:  "prop_8ec894e5550af855",
	Deps: []registry.EntryLike{
		FillerTableData.Fields[0],
		FillerTableData.Fields[4],
		BandPositionsData.Fields[0],
		BandPositionsData.Fields[1],
	},
	Const: "placed_bands",
	Type:  "double_window → num → filler_table → band_positions → set(prod(real, real))",
	Equations: []string{
		"∀𝒲:double_window. ∀G:num. ∀T:filler_table. ∀Y:band_positions. " +
			"    placed_bands(𝒲, G, T, Y) = " +
			"    {(Y.candidate(a, k), 𝒲.offset + 𝒲.width):prod(real, real) | " +
			"        a:num, " +
			"        k:num | " +
			"        1 ≤ a ∧ a ≤ G ∧ 1 ≤ k ∧ k ≤ G ^ 2} ∪ " +
			"    {(Y.segment(a, i, j, l, g), T.length(i, j, l, g)):prod(real, real) | " +
			"        a:num, " +
			"        i:num, " +
			"        j:num, " +
			"        l:num, " +
			"        g:permutation(complex) | " +
			"        1 ≤ a ∧ " +
			"        a ≤ G ∧ " +
			"        i ≤ 2 ∧ " +
			"        j < T.steps(i) ∧ " +
			"        l ≤ window_far_leaves(𝒲.offset) ∧ " +
			"        g ∈ nf_group(𝒲.host).carrier ∧ " +
			"        &0 < T.length(i, j, l, g)}",
	},
	Reading: "The bands of a schedule with G levels of G² candidates, each as the " +
		"pair of its left end and its length in logarithmic output frequency: the candidate " +
		"intervals, of length x + b from the candidate scale, and the fillers of every level.",
})}

var BandPlacementDef = bandPlacementDefThm{family.Define(registry.DefEntry{
	Name: "BandPlacementDef",
	Key:  "prop_62696ea522698b01",
	Deps: []registry.EntryLike{
		CalibrationSlackDef,
		FillerCutDef,
		TilingOffsetDef,
		PlacedBandsDef,
		FillerTableData.Fields[0],
		FillerTableData.Fields[4],
		BandPositionsData.Fields[0],
		BandPositionsData.Fields[1],
	},
	Const: "band_placement",
	Type:  "double_window → num → (num → num) → filler_table → real → band_positions → bool",
	Equations: []string{
		"∀𝒲:double_window. ∀G:num. ∀P:(num → num). ∀T:filler_table. ∀Λ:real. ∀Y:band_positions. " +
			"    band_placement(𝒲, G, P, T, Λ, Y) ⇔ " +
			"    (∀a k:num. " +
			"        1 ≤ a ∧ a ≤ G ∧ 1 ≤ k ∧ k ≤ G ^ 2 ⇒ " +
			"        Λ ≤ Y.candidate(a, k) ∧ " +
			"        (∀k':num. " +
			"            k < k' ∧ k' ≤ G ^ 2 ⇒ " +
			"            Y.candidate(a, k) + 𝒲.offset + 𝒲.width + Λ ≤ Y.candidate(a, k')) ∧ " +
			"        (∀s:num. " +
			"            s ≤ 2 ⇒ " +
			"            ∃m:int. " +
			"                |Y.candidate(a, k) - filler_cut(𝒲.offset, 0) - real_of_int(m) * log(&P(s))| ≤ " +
			"                calibration_slack(G) / &10)) ∧ " +
			"    (∀a i j l:num. ∀g:permutation(complex). " +
			"        1 ≤ a ∧ " +
			"        a ≤ G ∧ " +
			"        i ≤ 2 ∧ " +
			"        j < T.steps(i) ∧ " +
			"        l ≤ window_far_leaves(𝒲.offset) ∧ " +
			"        g ∈ nf_group(𝒲.host).carrier ∧ " +
			"        &0 < T.length(i, j, l, g) ⇒ " +
			"        (∀k:num. " +
			"            1 ≤ k ∧ k ≤ G ^ 2 ⇒ " +
			"            Y.candidate(a, k) + 𝒲.offset + 𝒲.width + Λ ≤ Y.segment(a, i, j, l, g)) ∧ " +
			"        (∀a' k:num. " +
			"            1 ≤ a' ∧ a' < a ∧ 1 ≤ k ∧ k ≤ G ^ 2 ⇒ " +
			"            Y.segment(a, i, j, l, g) + T.length(i, j, l, g) + Λ ≤ Y.candidate(a', k)) ∧ " +
			"        (∀i' j' l':num. ∀g':permutation(complex). " +
			"            i' ≤ 2 ∧ " +
			"            j' < T.steps(i') ∧ " +
			"            l' ≤ window_far_leaves(𝒲.offset) ∧ " +
			"            g' ∈ nf_group(𝒲.host).carrier ∧ " +
			"            &0 < T.length(i', j', l', g') ⇒ " +
			"            (i < i' ∨ i = i' ∧ j < j' ⇒ " +
			"                Y.segment(a, i, j, l, g) + T.length(i, j, l, g) + Λ ≤ " +
			"                Y.segment(a, i', j', l', g')) ∧ " +
			"            (i = i' ∧ j = j' ∧ (l ≠ l' ∨ g ≠ g') ⇒ " +
			"                Y.segment(a, i, j, l, g) + T.length(i, j, l, g) + Λ ≤ " +
			"                Y.segment(a, i', j', l', g') ∨ " +
			"                Y.segment(a, i', j', l', g') + T.length(i', j', l', g') + Λ ≤ " +
			"                Y.segment(a, i, j, l, g))) ∧ " +
			"        (∀s:num. " +
			"            i ≤ s ∧ s ≤ 2 ⇒ " +
			"            ∃m:int. " +
			"                |Y.segment(a, i, j, l, g) - " +
			"                    tiling_offset(𝒲, T, s, i, j, l, g) - " +
			"                    real_of_int(m) * log(&P(s))| ≤ " +
			"                calibration_slack(G) / &10)) ∧ " +
			"    (∀β γ:prod(real, real). ∀m:int. " +
			"        β ∈ «bands» ∧ γ ∈ «bands» ∧ (β ≠ γ ∨ m ≠ &0) ⇒ " +
			"        fst(β) + snd(β) + &1 / &2 ≤ fst(γ) + real_of_int(m) * log(&P(3)) ∨ " +
			"        fst(γ) + real_of_int(m) * log(&P(3)) + snd(γ) + &1 / &2 ≤ fst(β))",
	},
	Abbrev: Abbrev{
		{Name: "bands", Text: "placed_bands(𝒲, G, T, Y)"},
	},
	Reading: "Y places the candidates and the fillers of G levels with gap Λ. Every band lies " +
		"at least Λ above zero and any two are at least Λ apart, in this order of increasing " +
		"frequency: the levels from the last to the first, and in a level the candidates by their " +
		"index, then the fillers by group and step, those of one step in any order. Within a tenth of " +
		"the slack, each candidate scale is at the cut of the leaf 0 modulo each completion period, " +
		"and each filler of a group i ≤ s is at its tiling offset modulo the period of s. Modulo the " +
		"auxiliary period all bands stay a half apart, a band from its own translates included.",
})}

var LeafRotationDef = leafRotationDefThm{family.Define(registry.DefEntry{
	Name:  "LeafRotationDef",
	Key:   "prop_128973ae958f9df9",
	Deps:  []registry.EntryLike{},
	Const: "leaf_rotation",
	Type:  "double_window → (num → permutation(complex) → permutation(complex)) → bool",
	Equations: []string{
		"∀𝒲:double_window. ∀ρ:(num → permutation(complex) → permutation(complex)). " +
			"    leaf_rotation(𝒲, ρ) ⇔ " +
			"    ∀l:num. " +
			"        l ≤ window_far_leaves(𝒲.offset) ⇒ " +
			"        bijective_on(nf_group(𝒲.host).carrier, nf_group(𝒲.host).carrier, ρ(l)) ∧ " +
			"        (∀g:permutation(complex). g ∈ window_leaf_labels(𝒲, l) ⇒ ρ(l, g) = g)",
	},
	Reading: "On every leaf, the leaf 0 and the far leaves, ρ(l) maps the group of the host " +
		"one-to-one onto itself and fixes every label of the marked fibre of the leaf, the labels " +
		"over the identity on the leaf 0 and over the Frobenius class of the window on the others; " +
		"so it maps the complement of the fibre onto itself as well. Where the fibre is the whole " +
		"group ρ(l) is the identity on it. Nothing is asked of ρ outside the group or at other leaves.",
})}

var RotatedPositionsDef = rotatedPositionsDefThm{family.Define(registry.DefEntry{
	Name: "RotatedPositionsDef",
	Key:  "prop_a36caf7f10b396a0",
	Deps: []registry.EntryLike{
		BandPositionsData.Inj,
		BandPositionsData.Fields[0],
		BandPositionsData.Fields[1],
	},
	Const: "rotated_positions",
	Type:  "(num → permutation(complex) → permutation(complex)) → band_positions → band_positions",
	Equations: []string{
		"∀ρ:(num → permutation(complex) → permutation(complex)). ∀Y:band_positions. " +
			"    rotated_positions(ρ, Y) = " +
			"    band_positions_of(Y.candidate, " +
			"        λa i j l:num. λg:permutation(complex). Y.segment(a, i, j, l, ρ(l, g)))",
	},
	Reading: "The positions Y with the labels of the fillers moved by ρ: the filler of a step on " +
		"the leaf l at the label g stands where Y puts the filler of that step and leaf at the label " +
		"ρ(l, g), and the candidates are those of Y. It is defined for every ρ, a leaf rotation or not.",
})}
