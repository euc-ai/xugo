package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketUpperThreshold — one calibration threshold supplies the chosen
// shadow, ordered sectors, positive root mass and the leaf capacity bound
// for every raw packet. Add the shadow threshold to the two thresholds
// that make the pitch small enough for the sector and capacity estimates.
var RawPacketUpperThreshold = rawPacketUpperThresholdThm{family.Add(registry.ProofEntry{
	Name: "RawPacketUpperThreshold",
	Key:  "prop_59de6973fd69bdfa",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀x:real.",
		Hypotheses: []string{
			"nf_galois(E)",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀Θ:set(real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀p d H:num. " +
			"∀h:real. " +
			"    G₀ ≤ G ∧ " +
			"    batch_ring_on(E, Θ, x, G, δ, μ) ∧ " +
			"    tree_packet_on(E, x, G, B) ∧ " +
			"    packet_raw(E, x, G, p, d, H, μ, B) ∧ " +
			"    &0 ≤ h ⇒ " +
			"    packet_shadow(E, " +
			"        Θ, " +
			"        x, " +
			"        G, " +
			"        δ, " +
			"        μ, " +
			"        B, " +
			"        packet_frame(E, Θ, x, G, δ, μ, B), " +
			"        packet_output(E, Θ, x, G, δ, μ, B)) ∧ " +
			"    &0 < «mass»(G) ∧ " +
			"    sector_between(gate_child(calibration_pitch(G), «root»(G), 0), " +
			"        «root»(G), " +
			"        gate_child(calibration_pitch(G), «root»(G), 1)) ∧ " +
			"    (∀e q:num. " +
			"        e < window_tree_depth(x) ∧ q < 2 ^ e ⇒ " +
			"        sector_between(far_sector(calibration_pitch(G), suc(e), 2 * q), " +
			"            far_sector(calibration_pitch(G), e, q), " +
			"            far_sector(calibration_pitch(G), suc(e), 2 * q + 1))) ∧ " +
			"    Σ_{l<window_far_leaves(x) + 1} h * " +
			"    «width»(leaf_sector(calibration_pitch(G), window_tree_depth(x), l)) * " +
			"    log(&card(B.letters(l))) ≤ " +
			"    «mass»(G) * (&nf_degree(E) * raw_width(G, p, d, H) * h)",
		Abbrev: Abbrev{
			{Name: "root", Text: "λG:num. root_sector(calibration_pitch(G))"},
			{Name: "width", Text: "λS:prod(real, real). sector_width(S, {depth_site(&1)})"},
			{Name: "mass", Text: "λG:num. &calibration_batch(G) * «width»(«root»(G))"},
		},
	}, func(a *Argument, E *Expr[FieldOps[Complex]], x *Expr[Real], galois Fact) {
		_, shadows := a.UnpackAs[Nat](GroupPremises(galois, PacketShadowExists.At(E, x)), "L")
		n := a.TermAs[Nat]("window_tree_depth(x)")
		_, r, estimates := a.Unpack2As[Real, Real](TreeSectorShares.At(n), "c", "r")
		tree := a.Conjuncts(
			estimates,
			"Positive error constant",
			"Positive sector threshold",
			"Sector estimates through the window depth")
		_, sectorsSmall := a.UnpackAs[Nat](
			GroupPremises(tree[1], CalibrationPitchSmall.At(r)), "J")
		s, estimate := a.UnpackAs[Real](RawLeafCapacityBound.At(x), "s")
		leaves := a.Conjuncts(
			estimate,
			"Positive capacity threshold",
			"Leaf capacity bound")
		_, leavesSmall := a.UnpackAs[Nat](
			GroupPremises(leaves[0], CalibrationPitchSmall.At(s)), "K")

		a.Take(a.TermAs[Nat]("L + J + K"))
		G := a.FixAs[Nat]("G")
		Θ := a.FixAs[Set[Real]]("Θ")
		δ := a.FixAs[Complex]("δ")
		μ := a.FixAs[Fun3[Nat, Nat, Nat, Complex]]("μ")
		B := a.FixAs[TreePacket]("B")
		p, d, H := a.FixAs[Nat]("p"), a.FixAs[Nat]("d"), a.FixAs[Nat]("H")
		h := a.FixAs[Real]("h")
		data := a.Conjuncts(
			a.Assume(),
			"The sum of the thresholds is reached",
			"A batch ring",
			"A packet on the tree",
			"The packet has raw alphabets",
			"Nonnegative height")
		large, ring, packet, raw, height := data[0], data[1], data[2], data[3], data[4]
		reached := a.Have(
			"Each of the three thresholds is reached",
			"L ≤ G ∧ J ≤ G ∧ K ≤ G",
			ByArith(large))
		small := a.Have(
			"The positive pitch meets both bounds and the batch is nonempty",
			"&0 < calibration_pitch(G) ∧ "+
				"calibration_pitch(G) ≤ r ∧ "+
				"calibration_pitch(G) ≤ s ∧ "+
				"0 < calibration_batch(G)",
			By(reached, sectorsSmall.At(G), leavesSmall.At(G)))
		η := a.TermAs[Real]("calibration_pitch(G)")
		sectors := tree[2].At(η)
		lower := a.Have(
			"The root width is at least a quarter of the squared pitch",
			"calibration_pitch(G) ^ 2 / &4 ≤ «width»(«root»(G))",
			By(small, sectors))
		a.Show(
			"The same calibration works for the shadow, the sectors and the leaf cost",
			SplitConjAll(
				Case(
					"The chosen frame and output realize a shadow",
					By(reached, ring, packet, shadows.At(G, Θ, δ, μ, B), PacketShadowChoice.At(E, Θ, x, G, δ, μ, B))),
				Case(
					"A positive batch times the root width has positive mass",
					ByArith(small, lower)),
				Case(
					"The two children straddle the root",
					By(small, sectors)),
				Case(
					"The same ordering holds at every internal node of the far subtree",
					By(small, sectors)),
				Case(
					"The raw digit budget bounds the total leaf charge",
					By(packet, raw, small, height, leaves[1].At(E, G, p, d, H, μ, B, η, h)))))
	}),
})}
