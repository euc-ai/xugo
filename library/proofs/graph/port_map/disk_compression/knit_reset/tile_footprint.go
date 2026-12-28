package knit_reset

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// TileFootprint — over finitely many profiles the tiles are finitely many: with M = card(Ω)·A·B
// at most M·(4M)^4 tiles. A label is packed from a profile of Ω, a panel label below A and a
// separator label below B, so there are at most M labels. A tile is its own label and the label and
// the port it reports at each of its four ports, its reports off the ports fixed by its own label;
// so the tiles are images of a label and a word of four reports, each one of the 4M pairs of a label
// and a port. A word is a function on the numbers that takes one fixed value off the four ports, here
// an arbitrary report.
var TileFootprint = tileFootprintThm{family.Add(registry.ProofEntry{
	Name: "TileFootprint",
	Key:  "prop_e58f498f376ded04",
	Build: family.Theorem(Statement{
		Binders: "∀A B:num. " +
			"∀t s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀ν:(num → num). " +
			"∀θ:(C → num). " +
			"∀Ω:set(C).",
		Hypotheses: []string{
			"finite(Ω)",
		},
		Conclusion: "finite(«tiles») ∧ card(«tiles») ≤ card(Ω) * A * B * (4 * card(Ω) * A * B) ^ 4",
		Abbrev: Abbrev{
			{Name: "labels", Text: "image( " +
				"    λu:prod(C, prod(num, num)). tile_label_of(fst(u), fst(snd(u)), snd(snd(u))), " +
				"    set_cross(Ω, set_cross({j:num | j < A}, {j:num | j < B})))"},
			{Name: "reports", Text: "indexed_functions({i:num | i < 4}, " +
				"    λi:num. εq:prod(tile_label(C), num). q = q, " +
				"    λi:num. set_cross(«labels», {p:num | p < 4}))"},
		},
	},
		func(
			arg *Argument,
			A, B *Expr[Nat],
			t, s *Expr[resetCheck],
			ν *Arrow[Nat, Nat],
			θ *Arrow[C, Nat],
			Ω *Expr[Set[C]],
			finite Fact,
		) {
			belowA := arg.TermAs[Set[Nat]]("{j:num | j < A}")
			belowB := arg.TermAs[Set[Nat]]("{j:num | j < B}")
			ports := arg.TermAs[Set[Nat]]("{p:num | p < 4}")
			pairsAB := arg.TermAs[Set[Prod[Nat, Nat]]]("set_cross({j:num | j < A}, {j:num | j < B})")
			triples := arg.TermAs[Set[Prod[C, Prod[Nat, Nat]]]](
				"set_cross(Ω, set_cross({j:num | j < A}, {j:num | j < B}))")
			pack := arg.TermAs[Fun[Prod[C, Prod[Nat, Nat]], resetLabel]](
				"λu:prod(C, prod(num, num)). tile_label_of(fst(u), fst(snd(u)), snd(snd(u)))")
			labels := arg.TermAs[Set[resetLabel]]("«labels»")
			reports := arg.TermAs[Set[Fun[Nat, Prod[resetLabel, Nat]]]]("«reports»")
			reported := arg.TermAs[Set[Prod[resetLabel, Nat]]]("set_cross(«labels», {p:num | p < 4})")
			offPorts := arg.TermAs[Prod[resetLabel, Nat]]("εq:prod(tile_label(C), num). q = q")
			pairsOf := arg.TermAs[Set[Prod[resetLabel, Fun[Nat, Prod[resetLabel, Nat]]]]](
				"set_cross(«labels», «reports»)")
			encode := arg.TermAs[Fun[Prod[resetLabel, Fun[Nat, Prod[resetLabel, Nat]]], resetTile]](
				"λw:prod(tile_label(C), num → prod(tile_label(C), num)). " +
					"    port_environment_of(fst(w), " +
					"        λi:num. COND(i < 4, fst(snd(w)(i)), fst(w)), " +
					"        λi:num. COND(i < 4, snd(snd(w)(i)), 0))")
			image := arg.TermAs[Set[resetTile]](
				"image(λw:prod(tile_label(C), num → prod(tile_label(C), num)). " +
					"        port_environment_of(fst(w), " +
					"            λi:num. COND(i < 4, fst(snd(w)(i)), fst(w)), " +
					"            λi:num. COND(i < 4, snd(snd(w)(i)), 0)), " +
					"    set_cross(«labels», «reports»))")
			labelCount := arg.Have(
				"there are at most card(Ω)·A·B labels, one packed from each triple",
				"finite(«labels») ∧ card(«labels») ≤ card(Ω) * A * B",
				ByArith(
					finite,
					num_segment.FiniteBelowStrict.At(A),
					num_segment.FiniteBelowStrict.At(B),
					num_segment.CardBelowStrict.At(A),
					num_segment.CardBelowStrict.At(B),
					finite_set.FiniteProduct.At(belowA, belowB),
					cardinality.CardProduct.At(belowA, belowB),
					finite_set.FiniteProduct.At(Ω, pairsAB),
					cardinality.CardProduct.At(Ω, pairsAB),
					finite_set.FiniteImage.At(pack, triples),
					cardinality.CardImageLe.At(pack, triples)))
			fourBound := arg.TermAs[Nat]("4")
			reportCount := arg.Have(
				"and at most (4·card(Ω)·A·B)^4 words of four reports, each a label and a port",
				"finite(«reports») ∧ card(«reports») ≤ (4 * card(Ω) * A * B) ^ 4",
				ByArith(
					labelCount,
					num_segment.FiniteBelowStrict.At(fourBound),
					num_segment.CardBelowStrict.At(fourBound),
					finite_set.FiniteProduct.At(labels, ports),
					cardinality.CardProduct.At(labels, ports),
					indexed_functions.WordCount.At(ports, reported, offPorts),
					nat_order.PowBaseMonotone.At(
						arg.TermAs[Nat]("card(«labels») * 4"),
						arg.TermAs[Nat]("4 * card(Ω) * A * B"),
						fourBound)))
			isLabel := arg.Have(
				"a label with a profile of Ω, a panel label below A "+
					"and a separator label below B is one of the labels",
				"∀ℓ:tile_label(C). ℓ.profile ∈ Ω ∧ ℓ.panel < A ∧ ℓ.separator < B ⇒ ℓ ∈ «labels»",
				Derive(func(b *Argument) {
					b.FixAs[resetLabel]("ℓ")
					ranges := b.Assume()
					profile := b.TermAs[C]("ℓ.profile")
					panel := b.TermAs[Nat]("ℓ.panel")
					separator := b.TermAs[Nat]("ℓ.separator")
					labelPair := b.TermAs[Prod[Nat, Nat]]("(ℓ.panel, ℓ.separator)")
					triple := b.TermAs[Prod[C, Prod[Nat, Nat]]]("(ℓ.profile, ℓ.panel, ℓ.separator)")
					packed := b.Have(
						"ℓ is packed from its profile, panel label and separator label",
						"ℓ = tile_label_of(ℓ.profile, ℓ.panel, ℓ.separator)",
						Simp(TileLabelData.Parts),
						Basic())
					inTriples := b.Have(
						"which form a triple",
						"(ℓ.profile, ℓ.panel, ℓ.separator) ∈ set_cross(Ω, set_cross({j:num | j < A}, {j:num | j < B}))",
						By(
							ranges,
							set_product.InCross.At(Ω, pairsAB, profile, labelPair),
							set_product.InCross.At(belowA, belowB, panel, separator)))
					b.Show(
						"so ℓ is the label packed from that triple",
						By(
							packed,
							inTriples,
							set_image.FunInImage.At(pack, triples, triple),
							pairs.Fst.At(profile, labelPair),
							pairs.Snd.At(profile, labelPair),
							pairs.Fst.At(panel, separator),
							pairs.Snd.At(panel, separator)))
				}))
			covered := arg.Have(
				"every tile is its label with its reports off the ports filled in",
				"«tiles» ⊆ "+
					"image(λw:prod(tile_label(C), num → prod(tile_label(C), num)). "+
					"        port_environment_of(fst(w), "+
					"            λi:num. COND(i < 4, fst(snd(w)(i)), fst(w)), "+
					"            λi:num. COND(i < 4, snd(snd(w)(i)), 0)), "+
					"    set_cross(«labels», «reports»))",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					b.FixAs[resetTile]("c")
					tile := b.Assume()
					own := b.TermAs[resetLabel]("c.own")
					ownLabel := b.Have(
						"its own label is a label",
						"c.own ∈ «labels»",
						By(tile, isLabel.At(own)))
					inRange := b.Have(
						"at each port it reports a label and a port",
						"∀i:num. i < 4 ⇒ (c.report(i), c.back(i)) ∈ set_cross(«labels», {p:num | p < 4})",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							port := d.Assume()
							reportedLabel := d.TermAs[resetLabel]("c.report(i)")
							d.Show(
								"its report is a label and its port is below 4",
								By(
									tile,
									port,
									isLabel.At(reportedLabel),
									set_product.InCross.At(labels, ports, reportedLabel, d.TermAs[Nat]("c.back(i)"))))
						}))
					word := b.TermAs[Fun[Nat, Prod[resetLabel, Nat]]](
						"λi:num. COND(i < 4, (c.report(i), c.back(i)), εq:prod(tile_label(C), num). q = q)")
					reportWord := b.Have(
						"its reports at the four ports form a word of reports",
						"(λi:num. COND(i < 4, (c.report(i), c.back(i)), εq:prod(tile_label(C), num). q = q)) ∈ «reports»",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(inRange))
					preimage := b.TermAs[Prod[resetLabel, Fun[Nat, Prod[resetLabel, Nat]]]](
						"(c.own, λi:num. COND(i < 4, (c.report(i), c.back(i)), εq:prod(tile_label(C), num). q = q))")
					listed := b.Have(
						"so its label and that word are a label and a word",
						"(c.own, λi:num. COND(i < 4, (c.report(i), c.back(i)), εq:prod(tile_label(C), num). q = q)) ∈ "+
							"set_cross(«labels», «reports»)",
						By(ownLabel, reportWord, set_product.InCross.At(labels, reports, own, word)))
					back := b.Have(
						"encoding its label and that word gives back the tile, its reports off the ports from its label",
						"c = "+
							"port_environment_of(c.own, "+
							"    λi:num. "+
							"        COND(i < 4, "+
							"            fst(COND(i < 4, (c.report(i), c.back(i)), εq:prod(tile_label(C), num). q = q)), "+
							"            c.own), "+
							"    λi:num. "+
							"        COND(i < 4, "+
							"            snd(COND(i < 4, (c.report(i), c.back(i)), εq:prod(tile_label(C), num). q = q)), "+
							"            0))",
						Simp(PortEnvironmentData.Parts),
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							reported := d.TermAs[resetLabel]("c.report(i)")
							behind := d.TermAs[Nat]("c.back(i)")
							d.Cases(d.TermAs[Bool]("i < 4"))
							d.When(
								"at a port the word holds its report and the port behind",
								func(e *Argument, port Fact) {
									e.Show(
										"the report and the port are the word's",
										By(port, pairs.Fst.At(reported, behind), pairs.Snd.At(reported, behind)))
								})
							d.Otherwise(
								"off the ports it reports its own label at port 0",
								func(e *Argument, off Fact) {
									e.Show(
										"as every tile does",
										By(off, tile))
								})
						}))
					b.Show(
						"the tile is the image of its label and its word",
						By(
							back,
							listed,
							set_image.FunInImage.At(encode, pairsOf, preimage),
							pairs.Fst.At(own, word),
							pairs.Snd.At(own, word)))
				}))
			arg.Show(
				"the tiles are at most as many as the pairs of a label and a word",
				ByArith(
					covered,
					labelCount,
					reportCount,
					finite_set.FiniteProduct.At(labels, reports),
					cardinality.CardProduct.At(labels, reports),
					finite_set.FiniteImage.At(encode, pairsOf),
					cardinality.CardImageLe.At(encode, pairsOf),
					finite_set.FiniteSubset.At(arg.TermAs[Set[resetTile]]("«tiles»"), image),
					cardinality.CardSubset.At(arg.TermAs[Set[resetTile]]("«tiles»"), image)))
		}),
})}
