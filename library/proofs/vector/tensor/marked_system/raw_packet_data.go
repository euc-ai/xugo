// raw_packet_data.go — the data the comparison for raw packets is stated
// over: the realization at scale zero of the literal quotient of a packet,
// which the comparison at zero scale produces and the two curves read; the
// shares of the gates of the tree at a pitch, which the tree at a small
// pitch has and the slot trees of the active primes inherit; and the order
// of the leaf sectors of a packet with a shadow.

package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// ZeroScaleRealizationDef — the rescaled system (t, Z) of the cost
// functional H realizes the literal quotient (X, φ, β) of the label f of the
// packet B at scale zero, with the leaf test L and the cost bound Y at the
// depth h: the scale tends to zero and every window test over (K, Θ) has the
// value C along the filter, which carries a probe limit system; the packet
// has its shadow on its frame; L is the test of the frame's leaves, one
// coordinate per leaf tapped at the origin, and defines a limit context;
// (X, φ, β) is a literal quotient of the batch structure that reads f on
// the batch vectors, additively and multiplicatively; the reduced tree of
// the quotient is formed over the leaf sectors with the quotient at its
// root; and the cost of that tree, read on the leaf test at the depth h, is
// bounded by Y along the filter.
var ZeroScaleRealizationDef = zeroScaleRealizationDefThm{family.Define(registry.DefEntry{
	Name:  "ZeroScaleRealizationDef",
	Key:   "prop_baf91852e55ec1c",
	Const: "zero_scale_realization",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"field_ops(complex) → " +
		"set(real) → " +
		"set(set(num)) → " +
		"(window_test → real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"tree_packet → " +
		"(num → real) → " +
		"(num → window_system(num)) → " +
		"window_test → " +
		"group_ops(num) → " +
		"((num → int) → num) → " +
		"(num → num → num) → " +
		"((num → complex) → num) → " +
		"real → " +
		"(prod(num, num) → real) → " +
		"bool",
	Deps: []registry.EntryLike{
		PacketFrameDef,
		PacketOutputDef,
		PacketShadowDef,
		CalibrationPitchDef,
		CalibrationBatchDef,
		LeafSectorDef,
		RootSectorDef,
		BatchStructureDef,
		BatchVectorsDef,
		BatchProductDef,
		BatchCoordinatesDef,
		BatchApplyDef,
		TreeTermDef,
	},
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀t:(num → real). " +
			"∀Z:(num → window_system(num)). " +
			"∀L:window_test. " +
			"∀X:group_ops(num). " +
			"∀φ:((num → int) → num). " +
			"∀β:(num → num → num). " +
			"∀f:((num → complex) → num). " +
			"∀h:real. " +
			"∀Y:(prod(num, num) → real). " +
			"    zero_scale_realization(H, K, Θ, V, C, x, G, δ, μ, B, t, Z, L, X, φ, β, f, h, Y) ⇔ " +
			"    rescaled_limit_system(H, 2, t, V, Z) ∧ " +
			"    rescaled_scale(V, t, &0) ∧ " +
			"    (∀W:window_test. " +
			"        window_test_on(K, Θ, W) ⇒ " +
			"        ultra_equal(«U», window_test_values(V, Z, W), λz:prod(num, num). C(W))) ∧ " +
			"    probe_limit_system(«U», «field», «valuation», «price») ∧ " +
			"    packet_shadow(K, Θ, x, G, δ, μ, B, «frame», packet_output(K, Θ, x, G, δ, μ, B)) ∧ " +
			"    L.arity = window_far_leaves(x) + 1 ∧ " +
			"    L.alphabet = «frame».alphabet ∧ " +
			"    L.sector = «frame».sector ∧ " +
			"    L.legs = window_far_leaves(x) + 1 ∧ " +
			"    L.tapped = (λl:num. λy:(num → num). y(l)) ∧ " +
			"    L.site = (λl:num. depth_site(&0)) ∧ " +
			"    window_test_on(K, Θ, L) ∧ " +
			"    probe_limit_context(«U», «field», «valuation», «body») ∧ " +
			"    literal_quotient(batch_structure(K, calibration_batch(G), δ), " +
			"        calibration_batch(G) * nf_degree(K), " +
			"        X, " +
			"        φ, " +
			"        β) ∧ " +
			"    X.carrier = image(f, «batches») ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ «batches» ∧ w ∈ «batches» ⇒ f(λi:num. v(i) + w(i)) = X.mul(f(v), f(w))) ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ «batches» ∧ w ∈ «batches» ⇒ " +
			"        f(batch_product(calibration_batch(G), δ, v, w)) = β(f(v), f(w))) ∧ " +
			"    (∀v:(num → complex). v ∈ «batches» ⇒ φ(batch_coordinates(K, v)) = f(v)) ∧ " +
			"    term_formed(«U», «inputs», «leaf», {l:num | l ≤ window_far_leaves(x)}, «reduced») ∧ " +
			"    term_group(«inputs», «reduced») = (λz:prod(num, num). X) ∧ " +
			"    term_sector(«leaf», «reduced») = root_sector(calibration_pitch(G)) ∧ " +
			"    ultra_below(«U», " +
			"        term_list_cost(«U», " +
			"            «field», " +
			"            «valuation», " +
			"            «price», " +
			"            «body», " +
			"            «inputs», " +
			"            «leaf», " +
			"            «labels», " +
			"            λj:num. «reduced», " +
			"            λz:prod(num, num). λj:num. " +
			"                probe_tap(«field»(z), X, root_sector(calibration_pitch(G)), depth_site(h)), " +
			"            1), " +
			"        Y)",
	},
	Abbrev: Abbrev{
		{Name: "U", Text: "rescaled_system(V, Z).filter"},
		{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
		{Name: "valuation", Text: "window_valuation(rescaled_system(V, Z))"},
		{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
		{Name: "frame", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
		{Name: "body", Text: "λz:prod(num, num). window_test_body(«field»(z), L)"},
		{Name: "batches", Text: "batch_vectors(K, calibration_batch(G))"},
		{Name: "leaf", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
		{Name: "inputs", Text: "λl:num. λz:prod(num, num). X"},
		{Name: "reduced", Text: "literal_reduce(«leaf», " +
			"    λz:prod(num, num). X, " +
			"    λz:prod(num, num). φ, " +
			"    λz:prod(num, num). β, " +
			"    tree_term(calibration_pitch(G), log(&G) ^ 5, window_tree_depth(x)))"},
		{Name: "labels", Text: "λl:num. λz:prod(num, num). λy:(num → num). " +
			"    φ(batch_coordinates(K, batch_apply(calibration_batch(G), μ(l), B.decode(l, y(l)))))"},
	},
	Reading: "The comparison at zero scale produces it past its threshold, with Y the " +
		"root mass times the packet's net cost at the depth h plus one pitch; the two curves " +
		"of a raw packet are stated over it, the first curve bounded by Y at the gradient zero.",
})}

// TreeSharesDef — the gates of the tree of depth n at the pitch η share their
// sectors within ε: ε is nonnegative; the near child of the root and the first
// far sector are ordered, bracket the root sector, and each takes a share of
// it within ε of one half; and at every far gate of depth below n the two
// children of the node do the same for the sector of the node.
var TreeSharesDef = treeSharesDefThm{family.Define(registry.DefEntry{
	Name:  "TreeSharesDef",
	Key:   "prop_5addb0fa223a7e3b",
	Const: "tree_shares",
	Type:  "real → real → num → bool",
	Deps:  []registry.EntryLike{RootSectorDef, GateChildDef, FarSectorDef},
	Equations: []string{
		"∀η ε:real. ∀n:num. " +
			"    tree_shares(η, ε, n) ⇔ " +
			"    &0 ≤ ε ∧ " +
			"    «shares»(gate_child(η, root_sector(η), 0), far_sector(η, 0, 0), root_sector(η)) ∧ " +
			"    (∀d j:num. " +
			"        d < n ∧ j < 2 ^ d ⇒ " +
			"        «shares»(far_sector(η, suc(d), 2 * j), " +
			"            far_sector(η, suc(d), 2 * j + 1), " +
			"            far_sector(η, d, j)))",
	},
	Abbrev: Abbrev{
		{Name: "shares", Text: "λI J O:prod(real, real). " +
			"    fst(I) ≤ snd(I) ∧ " +
			"    fst(J) ≤ snd(J) ∧ " +
			"    sector_between(I, O, J) ∧ " +
			"    |gate_share(I, J, O) - &1 / &2| ≤ ε ∧ " +
			"    |gate_share(J, I, O) - &1 / &2| ≤ ε"},
	},
	Reading: "At a pitch below the threshold of the tree the shares " +
		"are within a constant times the pitch of one half; a slot tree at " +
		"the pitch is this with its lengths and the order of its leaf sectors.",
})}

// PacketLeafSectorsOrdered — every leaf sector of the tree of a packet with
// a shadow is a strict interval: the frame of the shadow is an admissible
// window test whose coordinate at each leaf has the leaf's sector, and the
// leaves of the tree are the first coordinates of the frame.
var PacketLeafSectorsOrdered = packetLeafSectorsOrderedThm{family.Add(registry.ProofEntry{
	Name: "PacketLeafSectorsOrdered",
	Key:  "prop_c4d35f8730eef4e5",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀F:window_test. " +
			"∀w:((num → num) → num → complex). " +
			"∀l:num.",
		Hypotheses: []string{
			"packet_shadow(E, Θ, x, G, δ, μ, B, F, w)",
			"l ≤ 2 ^ window_tree_depth(x)",
		},
		Conclusion: "fst(leaf_sector(calibration_pitch(G), window_tree_depth(x), l)) < " +
			"snd(leaf_sector(calibration_pitch(G), window_tree_depth(x), l))",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		B *Expr[TreePacket],
		F *Expr[WindowTest],
		w *Expr[Fun2[Fun[Nat, Nat], Nat, Complex]],
		l *Expr[Nat],
		shadow, leaf Fact,
	) {
		frame := a.Conjuncts(
			a.Unfolded(shadow, PacketShadowDef),
			"The frame has no masks",
			"The frame has no windows",
			"The frame is an admissible test",
			"The frame has a coordinate for every leaf",
			"The frame has a leg for every leaf and the output",
			"Each leaf coordinate reads its letters on the leaf sector at the origin",
			"The output leg starts at the origin",
			"The output has the type of the root",
			"The output leg distinguishes the outputs",
			"The outputs are batch vectors",
			"The outputs satisfy the height bound",
			"Adjoining the frame realizes the shadow",
			"The adjoining cost is uniformly bounded")
		test, within, leaves := frame[2], frame[3], frame[5]
		a.Show(
			"A leaf of the tree is a coordinate of the frame, whose sector is the leaf's and strict",
			ByArith(
				leaf,
				test,
				within,
				leaves,
				window_product_formula.WindowTestOnDef.At(E, Θ, F),
				double_window.WindowFarLeavesDef.At(x)))
	}),
})}
