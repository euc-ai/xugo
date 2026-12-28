package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// RawLeafCapacityBound — one small-angle threshold works for every raw packet
// in the window. Charging each alphabet at the root width can only increase
// the cost, and the sum of the log sizes is the raw digit budget.
var RawLeafCapacityBound = rawLeafCapacityBoundThm{family.Add(registry.ProofEntry{
	Name: "RawLeafCapacityBound",
	Key:  "prop_3effb23edaf71a56",
	Build: family.Theorem(Statement{
		Binders: "∀x:real.",
		Conclusion: "∃e:real. " +
			"    &0 < e ∧ " +
			"    (∀E:field_ops(complex). " +
			"    ∀G p d H:num. " +
			"    ∀μ:(num → num → num → complex). " +
			"    ∀B:tree_packet. " +
			"    ∀η h:real. " +
			"        tree_packet_on(E, x, G, B) ∧ " +
			"        packet_raw(E, x, G, p, d, H, μ, B) ∧ " +
			"        &0 < η ∧ " +
			"        η ≤ e ∧ " +
			"        &0 ≤ h ⇒ " +
			"        Σ_{l<window_far_leaves(x) + 1} h * " +
			"        «width»(leaf_sector(η, window_tree_depth(x), l)) * " +
			"        «size»(B, l) ≤ " +
			"        &calibration_batch(G) * " +
			"        «width»(root_sector(η)) * " +
			"        (&nf_degree(E) * raw_width(G, p, d, H) * h))",
		Abbrev: Abbrev{
			{Name: "width", Text: "λS:prod(real, real). sector_width(S, {depth_site(&1)})"},
			{Name: "size", Text: "λP:tree_packet. λi:num. log(&card(P.letters(i)))"},
		},
	}, func(a *Argument, x *Expr[Real]) {
		depth := a.TermAs[Nat]("window_tree_depth(x)")
		_, e, estimates := a.Unpack2As[Real, Real](TreeSectorShares.At(depth))
		tree := a.Conjuncts(
			estimates,
			"Positive error constant",
			"Positive angle threshold",
			"Sector estimates up to the window depth")
		a.Take(e)
		bound := Derive(func(b *Argument) {
			E := b.FixAs[FieldOps[Complex]]("E")
			G, p := b.FixAs[Nat]("G"), b.FixAs[Nat]("p")
			d, H := b.FixAs[Nat]("d"), b.FixAs[Nat]("H")
			μ := b.FixAs[Fun3[Nat, Nat, Nat, Complex]]("μ")
			B := b.FixAs[TreePacket]("B")
			η := b.FixAs[Real]("η")
			b.FixAs[Real]("h")
			data := b.Conjuncts(
				b.Assume(),
				"Tree packet",
				"Raw alphabets",
				"Positive angle",
				"Angle within the threshold",
				"Nonnegative height")
			packet, raw := data[0], data[1]
			positive, small, height := data[2], data[3], data[4]
			sectors := tree[2].At(η)

			pointwise := b.Have(
				"Charging one leaf at the root width gives an upper bound",
				Statement{
					Binders:    "∀l:num.",
					Hypotheses: []string{"l < window_far_leaves(x) + 1"},
					Conclusion: "h * «width»(leaf_sector(η, window_tree_depth(x), l)) * «size»(B, l) ≤ " +
						"h * «width»(root_sector(η)) * «size»(B, l)",
				},
				Derive(func(c *Argument) {
					l := c.FixAs[Nat]("l")
					below := c.Assume()
					index := c.Have(
						"The leaf lies in the packet",
						"l ≤ window_far_leaves(x)",
						ByArith(below))
					alphabets := c.Conjuncts(
						c.Unfolded(packet, TreePacketOnDef),
						"Each leaf has a finite nonempty alphabet and a decoding",
						"Each marker selects a leaf and a band")
					nonempty := c.Have(
						"The leaf admits at least one letter",
						"card(B.letters(l)) ≠ 0",
						By(
							Normalized,
							index,
							alphabets[0].At(l),
							cardinality.CardEqZero.At(c.TermAs[Set[Nat]]("B.letters(l)"))))
					weight := c.Have(
						"The log size times the height is nonnegative",
						"&0 ≤ h * «size»(B, l)",
						ByArith(
							nonempty,
							height,
							real_construction.OfNumLessEq.At(c.TermAs[Nat]("1"), c.TermAs[Nat]("card(B.letters(l))")),
							real_exp_log.LogNonneg.At(c.TermAs[Real]("&card(B.letters(l))"))))
					width := c.Have(
						"The root bounds the widths on both sides of the tree",
						"«width»(leaf_sector(η, window_tree_depth(x), l)) ≤ «width»(root_sector(η))",
						Derive(func(f *Argument) {
							leaf := LeafSectorDef.At(η, depth, l)
							far := f.Unless(
								f.TermAs[Bool]("l = 0"),
								"The near leaf is the first child of the root",
								Given(func(g *Argument, near Fact) {
									g.Show(
										"Use the near child estimate",
										ByArith(near, small, positive, sectors, leaf))
								}))
							position := f.Have(
								"After the near leaf, the far leaves are indexed from zero",
								"l - 1 < 2 ^ window_tree_depth(x)",
								ByArith(far, index, double_window.WindowFarLeavesDef.At(x)))
							f.Show(
								"Apply the far sector estimate at the full depth",
								By(far, position, small, positive, sectors, leaf, nat_order.LessEqRefl.At(depth)))
						}))
					c.Show(
						"Multiply the width bound by the nonnegative weight",
						ByArith(weight, width))
				}))

			leaves := b.TermAs[Set[Nat]]("{l:num | l < window_far_leaves(x) + 1}")
			cost := b.TermAs[Fun[Nat, Real]](
				"λl:num. h * «width»(leaf_sector(η, window_tree_depth(x), l)) * «size»(B, l)")
			atRoot := b.TermAs[Fun[Nat, Real]]("λl:num. h * «width»(root_sector(η)) * «size»(B, l)")
			b.Show(
				"Sum the bounds, factor out the common height and width, and count the raw digits",
				ByArith(
					pointwise,
					packet,
					raw,
					num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("window_far_leaves(x) + 1")),
					real_sum.Monotone.At(leaves, cost, atRoot),
					real_sum.ScalarLeft.At(
						b.TermAs[Real]("h * «width»(root_sector(η))"), b.TermAs[Fun[Nat, Real]]("«size»(B)"), leaves),
					RawLeafLogSize.At(E, x, G, p, d, H, μ, B)))
		})
		a.Show(
			"Use the threshold for this tree depth throughout the window",
			SplitConj(
				Case(
					"The threshold is positive",
					By(tree[1])),
				Case(
					"It controls the total cost for every raw packet",
					bound)))
	}),
})}
