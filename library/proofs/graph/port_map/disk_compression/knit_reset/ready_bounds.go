package knit_reset

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ReadyBounds — the reset deck is ready for a round: a tile of heat h admits at most 2^((h + 1)w)
// states, its codes lie below 2^((K + 1)·2w), and below 2^(2w) at heat 0, and its vocabulary
// (card(«tiles») + 2)^K is within the label overhead. The states of a tile are records of R with
// its profile, so of its heat, and R has at most 2^((h + 1)w) records of heat at most h. The code
// of a full record at a port is the code of its socket of R there or of the reverse of that socket:
// the tile reads the socket as it stands when its name is smaller than the name it reports there,
// or the names agree and its port is at most the port reported, and reversed otherwise, so that the
// two ends of a wire read one code. Either way it is below eight times the number of records — of
// all of R, at most 2^((K + 1)w), or at heat 0 of the cold ones, at most 2^w — and 8·2^m ≤ 2^(2m)
// once m ≥ 3. The tiles are at most M·(4M)^4 for M = card(Ω)·A·B labels (TileFootprint), and M is
// at most the label count L of the overhead, in which (N + N + 2)^1000 bounds the panel labels:
// 1000 is the exponent of the alphabet of the panel naming certificate.
var ReadyBounds = readyBoundsThm{family.Add(registry.ProofEntry{
	Name: "ReadyBounds",
	Key:  "prop_8895a9e9f2b69750",
	Build: family.Theorem(Statement{
		Binders: "∀A B:num. " +
			"∀t s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀ν:(num → num). " +
			"∀θ ζ:(C → num). " +
			"∀Ω:set(C). " +
			"∀R:set(D). " +
			"∀η:(D → num). " +
			"∀κ:(D → num → prod(E, E)). " +
			"∀φ:(D → C). " +
			"∀c:(prod(E, E) → num). " +
			"∀w K N Z d e:num.",
		Hypotheses: []string{
			"finite(R)",
			"∀h:num. card({j:D | j ∈ R ∧ η(j) ≤ h}) ≤ 2 ^ ((h + 1) * w)",
			"∀j:D. j ∈ R ⇒ η(j) ≤ K ∧ ζ(φ(j)) = η(j)",
			"∀k:prod(E, E). k ∈ «sockets»(R) ⇒ c(k) < 8 * card(R)",
			"∀k:prod(E, E). k ∈ «sockets»(«cold») ⇒ c(k) < 8 * card(«cold»)",
			"3 ≤ w",
			"finite(Ω)",
			"card(Ω) ≤ (N + 1) * (2 * ((K + 1) * (2 * Z + 1) ^ d))",
			"A ≤ (N + N + 2) ^ 1000",
			"B ≤ (N + 2) ^ e",
		},
		Conclusion: "(∀T:port_environment(tile_label(C)). " +
			"    card({j:D | (T, j) ∈ «records»}) ≤ 2 ^ ((ζ(T.own.profile) + 1) * w)) ∧ " +
			"(∀q:prod(port_environment(tile_label(C)), D). ∀p:num. " +
			"    q ∈ «records» ∧ p < 4 ⇒ «code»(q, p) < 2 ^ ((K + 1) * (2 * w))) ∧ " +
			"(∀q:prod(port_environment(tile_label(C)), D). ∀p:num. " +
			"    q ∈ «records» ∧ p < 4 ∧ ζ(fst(q).own.profile) = 0 ⇒ «code»(q, p) < 2 ^ (2 * w)) ∧ " +
			"(card(«tiles») + 2) ^ K ≤ «overhead»(K, e, N, Z, d)",
		Abbrev: Abbrev{
			{Name: "records", Text: "{q:prod(port_environment(tile_label(C)), D) | " +
				"    fst(q) ∈ «tiles» ∧ " +
				"    snd(q) ∈ R ∧ " +
				"    fst(q).own.profile = φ(snd(q)) ∧ " +
				"    (∀p:num. " +
				"        p < 4 ∧ ν(fst(q).report(p).panel) = ν(fst(q).own.panel) ∧ fst(q).back(p) = p ⇒ " +
				"        κ(snd(q), p) = pair_swap(κ(snd(q), p)))}"},
			{Name: "code", Text: "λq:prod(port_environment(tile_label(C)), D). λp:num. " +
				"    COND(ν(fst(q).own.panel) < ν(fst(q).report(p).panel) ∨ " +
				"        ν(fst(q).own.panel) = ν(fst(q).report(p).panel) ∧ p ≤ fst(q).back(p), " +
				"        c(κ(snd(q), p)), " +
				"        c(pair_swap(κ(snd(q), p))))"},
			{Name: "sockets", Text: "λX:set(D). " +
				"    {κ(j, p) | j:D, p:num | j ∈ X ∧ p < 4} ∪ {pair_swap(κ(j, p)) | j:D, p:num | j ∈ X ∧ p < 4}"},
			{Name: "cold", Text: "{j:D | j ∈ R ∧ η(j) = 0}"},
		},
	}, func(
		arg *Argument,
		A, B *Expr[Nat],
		t, s *Expr[resetCheck],
		ν *Arrow[Nat, Nat],
		θ, ζ *Arrow[C, Nat],
		Ω *Expr[Set[C]],
		R *Expr[Set[D]],
		η *Arrow[D, Nat],
		κ *Arrow2[D, Nat, Prod[E, E]],
		φ *Arrow[D, C],
		c *Arrow[Prod[E, E], Nat],
		w, K, N, Z, d, e *Expr[Nat],
		finiteR, heatCount, heats, coded, codedCold, wide, finiteΩ, profiles, panelAlphabet, separatorAlphabet Fact,
	) {
		widths := arg.TermAs[Nat]("(K + 1) * w")
		allOfR := arg.Have(
			"every record of R has heat at most K",
			"{j:D | j ∈ R ∧ η(j) ≤ K} = R",
			BySets(heats))
		fewRecords := arg.Have(
			"so R has at most 2^((K + 1)w) records",
			"card(R) ≤ 2 ^ ((K + 1) * w)",
			By(allOfR, heatCount.At(K)))
		coldOnes := arg.Have(
			"the cold records are those of heat at most 0",
			"{j:D | j ∈ R ∧ η(j) ≤ 0} = «cold»",
			BySets(nat_order.LessEqZeroClause))
		fewCold := arg.Have(
			"so there are at most 2^w of them",
			"card(«cold») ≤ 2 ^ w",
			ByArith(coldOnes, heatCount.At(arg.TermAs[Nat]("0"))))
		wideRoom := arg.Have(
			"eight times 2^((K + 1)w) fits below 2^((K + 1)·2w), as (K + 1)w ≥ 3",
			"8 * 2 ^ ((K + 1) * w) ≤ 2 ^ ((K + 1) * (2 * w))",
			ByArith(
				wide,
				nat_arith.PowAdd.At(arg.TermAs[Nat]("2"), arg.TermAs[Nat]("3"), widths),
				nat_order.PowTwoMonotone.At(
					arg.TermAs[Nat]("3 + (K + 1) * w"), arg.TermAs[Nat]("(K + 1) * (2 * w)"))))
		narrowRoom := arg.Have(
			"and eight times 2^w below 2^(2w), as w ≥ 3",
			"8 * 2 ^ w ≤ 2 ^ (2 * w)",
			ByArith(
				wide,
				nat_arith.PowAdd.At(arg.TermAs[Nat]("2"), arg.TermAs[Nat]("3"), w),
				nat_order.PowTwoMonotone.At(arg.TermAs[Nat]("3 + w"), arg.TermAs[Nat]("2 * w"))))
		footprint := arg.Have(
			"with M = card(Ω)·A·B labels there are at most M·(4M)^4 tiles",
			"card(«tiles») ≤ card(Ω) * A * B * (4 * card(Ω) * A * B) ^ 4",
			By(finiteΩ, At(TileFootprint, A, B, t, s, ν, θ, Ω)))
		profilesAndPanels := arg.Have(
			"the profiles and the panel labels are within the counts the overhead allows",
			"card(Ω) * A ≤ (N + 1) * (2 * ((K + 1) * (2 * Z + 1) ^ d)) * (N + N + 2) ^ 1000",
			ByArith(profiles, panelAlphabet))
		_, labelCount := arg.LetAs[Nat]("L", "«label»(K, e, N, Z, d)")
		labelBound := arg.Have(
			"and with the separator labels the labels of the tiles are at most the label count L",
			"card(Ω) * A * B ≤ L",
			ByArith(profilesAndPanels, separatorAlphabet, labelCount))
		fewTiles := arg.Have(
			"so the tiles are at most L·(4L)^4",
			"card(«tiles») ≤ L * (L * 4) ^ 4",
			ByArith(
				footprint,
				labelBound,
				nat_order.PowBaseMonotone.At(
					arg.TermAs[Nat]("4 * card(Ω) * A * B"), arg.TermAs[Nat]("L * 4"), arg.TermAs[Nat]("4"))))
		shifted := arg.Have(
			"the vocabulary counts the tiles and two more",
			"card(«tiles») + 2 ≤ L * (L * 4) ^ 4 + 2",
			ByArith(fewTiles))
		arg.Show(
			"the states, the codes and the vocabulary of the deck are within their bounds",
			SplitConjAll(
				Case(
					"a tile admits as states records of R of at most its heat",
					Derive(func(b *Argument) {
						T := b.FixAs[resetTile]("T")
						heat := b.TermAs[Nat]("ζ(T.own.profile)")
						cooler := b.TermAs[Set[D]]("{j:D | j ∈ R ∧ η(j) ≤ ζ(T.own.profile)}")
						within := b.Have(
							"a state of T is a record of R with the profile of T, so of its heat",
							"{j:D | (T, j) ∈ «records»} ⊆ {j:D | j ∈ R ∧ η(j) ≤ ζ(T.own.profile)}",
							Simp(Fwd(set_basic.SubsetDef)),
							Derive(func(m *Argument) {
								j := m.FixAs[D]("j")
								state := m.Assume()
								over := m.Have(
									"j is a record of R with the profile of T",
									"j ∈ R ∧ T.own.profile = φ(j)",
									By(state, pairs.Fst.At(T, j), pairs.Snd.At(T, j)))
								m.Show(
									"whose heat is that of T",
									ByArith(over, heats.At(j)))
							}))
						b.Show(
							"and R has at most 2^((h + 1)w) records of heat at most h",
							ByArith(
								within,
								finiteR,
								heatCount.At(heat),
								finite_set.FiniteRestrict.At(R, b.TermAs[Fun[D, Bool]]("λj:D. η(j) ≤ ζ(T.own.profile)")),
								cardinality.CardSubset.At(b.TermAs[Set[D]]("{j:D | (T, j) ∈ «records»}"), cooler)))
					})),
				Case(
					"a code is the code of a socket of R or of its reverse, below 8·card(R)",
					Derive(func(b *Argument) {
						b.FixAs[resetRecord]("q")
						b.FixAs[Nat]("p")
						given := b.Conjuncts(
							b.Assume(),
							"q is a full record",
							"p is a port")
						fullRecord, port := given[0], given[1]
						held := b.Have(
							"q holds a record of R",
							"snd(q) ∈ R",
							By(fullRecord))
						read := b.Have(
							"the socket of R at p and its reverse are sockets of R",
							"κ(snd(q), p) ∈ «sockets»(R) ∧ pair_swap(κ(snd(q), p)) ∈ «sockets»(R)",
							BySets(held, port))
						b.Show(
							"and 8·card(R) ≤ 8·2^((K + 1)w) ≤ 2^((K + 1)·2w)",
							ByArith(read, coded, fewRecords, wideRoom))
					})),
				Case(
					"at heat 0 the record is cold, its code below 8·card(«cold»)",
					Derive(func(b *Argument) {
						b.FixAs[resetRecord]("q")
						b.FixAs[Nat]("p")
						given := b.Conjuncts(
							b.Assume(),
							"q is a full record",
							"p is a port",
							"and its tile has heat 0")
						fullRecord, port, heatZero := given[0], given[1], given[2]
						held := b.Have(
							"q holds a record of R with the profile of its tile",
							"snd(q) ∈ R ∧ fst(q).own.profile = φ(snd(q))",
							By(fullRecord))
						cold := b.Have(
							"so the record has heat 0",
							"snd(q) ∈ «cold»",
							ByArith(held, heats.At(b.TermAs[D]("snd(q)")), heatZero))
						read := b.Have(
							"the socket of R at p and its reverse are sockets of the cold records",
							"κ(snd(q), p) ∈ «sockets»(«cold») ∧ pair_swap(κ(snd(q), p)) ∈ «sockets»(«cold»)",
							BySets(cold, port))
						b.Show(
							"and 8·card(«cold») ≤ 8·2^w ≤ 2^(2w)",
							ByArith(read, codedCold, fewCold, narrowRoom))
					})),
				Case(
					"the vocabulary is within the overhead",
					By(
						shifted,
						nat_order.PowBaseMonotone.At(
							arg.TermAs[Nat]("card(«tiles») + 2"),
							arg.TermAs[Nat]("L * (L * 4) ^ 4 + 2"),
							K)))))
	}),
})}
