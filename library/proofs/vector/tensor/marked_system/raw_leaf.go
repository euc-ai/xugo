package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RawLeafShareSize — decoding is injective on the letters, so the raw
// alphabet gives their log cardinality at the share of this leaf.
var RawLeafShareSize = rawLeafShareSizeThm{family.Add(registry.ProofEntry{
	Name: "RawLeafShareSize",
	Key:  "prop_bab5a56140568189",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G p d H:num. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀l:num.",
		Hypotheses: []string{
			"tree_packet_on(E, x, G, B)",
			"packet_raw(E, x, G, p, d, H, μ, B)",
			"l ≤ window_far_leaves(x)",
		},
		Conclusion: "log(&card(B.letters(l))) = " +
			"&calibration_batch(G) * &nf_degree(E) * raw_width(G, p, d, H) * window_leaf_share(x, l)",
	}, func(
		b *Argument,
		E *Expr[FieldOps[Complex]],
		x *Expr[Real],
		G, p, d, H *Expr[Nat],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		B *Expr[TreePacket],
		l *Expr[Nat],
		packet, raw, index Fact,
	) {
		letters := b.TermAs[Set[Nat]]("B.letters(l)")
		decode := b.TermAs[Fun[Nat, Fun[Nat, Complex]]]("B.decode(l)")
		faithful := b.Have(
			"The packet assigns different vectors to different letters",
			"finite(B.letters(l)) ∧ injective_on(B.letters(l), B.decode(l))",
			By(index, packet, TreePacketOnDef.At(E, x, G, B), functions.InjectiveOnDef.At(letters, decode)))
		count := b.Have(
			"Decoding thus preserves the number of choices",
			"card(image(B.decode(l), B.letters(l))) = card(B.letters(l))",
			By(faithful, cardinality.CardImageInj.At(decode, letters)))
		alphabet := b.Have(
			"The image is the raw alphabet for this leaf",
			"raw_alphabet(E, x, G, p, d, H, μ(l), l, image(B.decode(l), B.letters(l)))",
			By(index, raw, PacketRawDef.At(E, x, G, p, d, H, μ, B)))
		width := b.Have(
			"The logarithm of its size scales with the leaf share",
			"log(&card(image(B.decode(l), B.letters(l)))) = "+
				"&calibration_batch(G) * &nf_degree(E) * (window_leaf_share(x, l) * raw_width(G, p, d, H))",
			By(
				alphabet,
				RawAlphabetDef.At(
					E,
					x,
					G,
					p,
					d,
					H,
					b.TermAs[Fun2[Nat, Nat, Complex]]("μ(l)"),
					l,
					b.TermAs[Set[Fun[Nat, Complex]]]("image(B.decode(l), B.letters(l))"))))
		b.Show(
			"Read this count back on the letters",
			ByArith(count, width))
	}),
})}

// RawLeafLogSize — decoding preserves the size of each leaf alphabet.
// The near leaf accounts for half of the log size of the output digits,
// and the far leaves divide the other half equally.
var RawLeafLogSize = rawLeafLogSizeThm{family.Add(registry.ProofEntry{
	Name: "RawLeafLogSize",
	Key:  "prop_91d0e6eb7535a939",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G p d H:num. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet.",
		Hypotheses: []string{"tree_packet_on(E, x, G, B)", "packet_raw(E, x, G, p, d, H, μ, B)"},
		Conclusion: "Σ_{l<window_far_leaves(x) + 1} log(&card(B.letters(l))) = «total»",
		Abbrev: Abbrev{
			{Name: "total", Text: "&calibration_batch(G) * &nf_degree(E) * raw_width(G, p, d, H)"},
			{Name: "size", Text: "λl:num. log(&card(B.letters(l)))"},
			{Name: "part", Text: "«total» / (&2 * &window_far_leaves(x))"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		x *Expr[Real],
		G, p, d, H *Expr[Nat],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		B *Expr[TreePacket],
		packet, raw Fact,
	) {
		M := a.TermAs[Nat]("window_far_leaves(x)")
		size := a.TermAs[Fun[Nat, Real]]("«size»")
		leaf := a.Have(
			"Each leaf contributes its prescribed share",
			"∀l:num. l ≤ window_far_leaves(x) ⇒ «size»(l) = «total» * window_leaf_share(x, l)",
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				index := b.Assume()
				b.Show(
					"Use the log size of the decoded alphabet",
					By(packet, raw, index, RawLeafShareSize.At(E, x, G, p, d, H, μ, B, l)))
			}))
		nonempty := a.Have(
			"The far side has a power of two leaves",
			"0 < window_far_leaves(x)",
			Simp(Fwd(double_window.WindowFarLeavesDef)),
			ByArith(nat_order.PowPositive.At(a.TermAs[Nat]("2"), a.TermAs[Nat]("window_tree_depth(x)"))))
		zero := a.TermAs[Nat]("0")
		near := a.Have(
			"The near leaf carries half",
			"«size»(0) = «total» / &2",
			ByArith(leaf.At(zero), double_window.WindowLeafShareDef.At(x, zero)))
		far := a.Have(
			"Each remaining leaf carries the same share",
			"∀i:num. i < window_far_leaves(x) ⇒ «size»(i + 1) = «part»",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				inside := b.Assume()
				j := b.TermAs[Nat]("i + 1")
				b.Show(
					"The index lies between one and the last far leaf",
					ByArith(inside, nonempty, leaf.At(j), double_window.WindowLeafShareDef.At(x, j)))
			}))
		rest := a.Have(
			"Replace the shifted summand by the common share",
			"Σ_{i<window_far_leaves(x)} «size»(i + 1) = Σ_{i<window_far_leaves(x)} «part»",
			BySets(
				far,
				real_sum.Congruence.At(
					a.TermAs[Set[Nat]]("{i:num | i < window_far_leaves(x)}"),
					a.TermAs[Fun[Nat, Real]]("λi:num. «size»(i + 1)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. «part»"))))
		a.Show(
			"Peel off the near leaf and sum the far half",
			ByArith(
				nonempty,
				near,
				rest,
				real_sum.SumBelowPeelFirst.At(M, size),
				real_sum.ConstBelow.At(M, a.TermAs[Real]("«part»"))))
	}),
})}
