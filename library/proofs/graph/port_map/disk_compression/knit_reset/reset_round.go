package knit_reset

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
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

// ResetRound — the reset of a compression round: an old kit, well bounded, is replaced by a deck
// of certified tiles that is ready for the round (ReadyBounds) and whose full records refine the kit.
// A profile keeps what the structure needs of a record: its terminal, its bit at a terminal, its
// heat, its exponent and its charges. A tile is a radius-one environment over labels, a label being
// a profile with a panel label and a separator label, that passes the panel check t and, read with
// the names ν, the separator check s; its socket at a port pairs its own label and the port with
// the label and the port it reports there. A full record is a tile with a record of the kit that
// has the tile's profile; its socket labels the tile's socket by the code c of the record's socket,
// read from the end with the smaller name and port. The tiles are finitely many and form a knit
// (TileFootprint, TileKnitSound), and so do the full records (FullKnitSound). Every assembly of
// tiles is named apart below N (EnvironmentNames) and cut as the separator promises (CutGuarantee),
// and a configuration of tiles, an assembly once it is listed, is named apart the same way and has
// at most N tiles (TileConfigurationNames). The profiles are a product of ranges, counted factor by
// factor, which puts the vocabulary within the label overhead and with it below 2^w; the states of
// a tile and the codes are bounded as ReadyBounds says. Read with the bit kept at the terminals
// only, the kit has the same configurations, and DeckRefinement maps the configurations of full
// records one-to-one onto them.
var ResetRound = resetRoundThm{family.Add(registry.ProofEntry{
	Name: "ResetRound",
	Key:  "prop_c059f308dcd252a",
	Reading: "The old kit is the set R of records with terminal τ (0 for none), bit β, heat η, " +
		"exponent ε, charges χ(j, k) for k < d and sockets κ; n is its number of terminals. N " +
		"bounds the size of a configuration, K the heat, Z the exponent and the charges, and a " +
		"record of heat at most h is one of at most 2^((h + 1)w). The check t with the name reading " +
		"ν is a panel naming certificate over (N + n + 2)^1000 letters (PanelNamingCertificate at N " +
		"and n), the check s with the key reading r a separator scheme of rate a and cap K over B ≤ " +
		"(N + 2)^e letters, and c codes the sockets of R and their reverses (SocketPairCodes at R " +
		"and its cold records). The deck's terminal, bit, heat, exponent and charges are read off a " +
		"tile's profile, its name is ν of the panel label and its part r of the separator label. A " +
		"state of a tile x is a record j with (x, j) a full record, the first projection sends a " +
		"full record to its tile and the second to its record, which carries its weight.",
	Build: family.Sections(Statement{
		Binders: "∀n N B a K:num. " +
			"∀t s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀ν r:(num → num). " +
			"∀R:set(D). " +
			"∀τ β η:(D → num). " +
			"∀ε:(D → int). " +
			"∀χ:(D → num → int). " +
			"∀κ:(D → num → prod(E, E)). " +
			"∀c:(prod(E, E) → num). " +
			"∀w Z d e:num.",
		Hypotheses: []string{
			"∀U:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ:(num → num). " +
				"    port_map_on(U, σ) ∧ card(U) ≤ N ∧ port_panel(U, σ, n, ρ) ⇒ " +
				"    ∃!z:(num → num). port_checks(U, σ, ρ, (N + n + 2) ^ 1000, t, z)",
			"∀U:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ z:(num → num). " +
				"    port_map_on(U, σ) ∧ " +
				"    card({u:num | u ∈ U ∧ ρ(u) = 1}) = 1 ∧ " +
				"    port_checks(U, σ, ρ, (N + n + 2) ^ 1000, t, z) ⇒ " +
				"    port_panel(U, σ, n, ρ) ∧ port_names(U, N, λu:num. ν(z(u)))",
			"∀U:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ z:(num → num). " +
				"    port_map_on(U, σ) ∧ U ≠ ∅ ∧ port_checks(U, σ, ρ, (N + n + 2) ^ 1000, t, z) ⇒ " +
				"    ∃u:num. u ∈ U ∧ ρ(u) = 1",
			"port_scheme(a, K, N, B, s, r)",
			"B ≤ (N + 2) ^ e",
			"n ≤ N",
			"disk_knit(R, n, τ, κ)",
			"finite(R)",
			"∀j:D. " +
				"    j ∈ R ⇒ " +
				"    τ(j) ≤ n ∧ " +
				"    (τ(j) ≠ 0 ⇒ β(j) < 2) ∧ " +
				"    η(j) ≤ K ∧ " +
				"    |ε(j)| ≤ int_of_num(Z) ∧ " +
				"    (∀k:num. k < d ⇒ |χ(j, k)| ≤ int_of_num(Z))",
			"∀h:num. card({j:D | j ∈ R ∧ η(j) ≤ h}) ≤ 2 ^ ((h + 1) * w)",
			"injective_on(«sockets»(R), c)",
			"∀k:prod(E, E). k ∈ «sockets»(R) ⇒ c(k) < 8 * card(R)",
			"∀k:prod(E, E). k ∈ «sockets»(«cold») ⇒ c(k) < 8 * card(«cold»)",
			"3 ≤ w",
			"«overhead»(K, e, N, Z, d + 1) ≤ 2 ^ w",
		},
		Conclusion: "finite(«deck») ∧ " +
			"disk_knit(«deck», n, «terminal», «socket») ∧ " +
			"finite(«records») ∧ " +
			"disk_knit(«records», " +
			"    n, " +
			"    λq:prod(port_environment( " +
			"                tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
			"            D). " +
			"        «terminal»(fst(q)), " +
			"    «full») ∧ " +
			"(∀q:prod(port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
			"        D). " +
			"    q ∈ «records» ⇒ " +
			"    fst(q) ∈ «deck» ∧ " +
			"    snd(q) ∈ R ∧ " +
			"    «terminal»(fst(q)) = τ(snd(q)) ∧ " +
			"    («terminal»(fst(q)) ≠ 0 ⇒ «bit»(fst(q)) = β(snd(q))) ∧ " +
			"    «heat»(fst(q)) = η(snd(q)) ∧ " +
			"    «exponent»(fst(q)) = ε(snd(q)) ∧ " +
			"    (∀k:num. k < d ⇒ «charge»(fst(q), k) = χ(snd(q), k))) ∧ " +
			"(∀x:port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
			"    x ∈ «deck» ⇒ " +
			"    «terminal»(x) ≤ n ∧ " +
			"    «bit»(x) < 2 ∧ " +
			"    «heat»(x) ≤ K ∧ " +
			"    |«exponent»(x)| ≤ int_of_num(Z) ∧ " +
			"    (∀k:num. k < d ⇒ |«charge»(x, k)| ≤ int_of_num(Z))) ∧ " +
			"disk_cut(«deck», «terminal», «socket», N, a, K, «name», «part») ∧ " +
			"(∀S:set(port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))). " +
			"    S ⊆ «deck» ∧ " +
			"    disk_balanced(S, " +
			"        «socket», " +
			"        λx:port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
			"            1) ∧ " +
			"    card({x:port_environment( " +
			"                tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))) | " +
			"            x ∈ S ∧ «terminal»(x) = 1}) = " +
			"    1 ⇒ " +
			"    injective_on(S, «name») ∧ " +
			"    (∀x:port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
			"        x ∈ S ⇒ «name»(x) < N) ∧ " +
			"    card(S) ≤ N) ∧ " +
			"(card(«deck») + 2) ^ K ≤ 2 ^ w ∧ " +
			"(∀x:port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
			"    card({j:D | (x, j) ∈ «records»}) ≤ 2 ^ ((«heat»(x) + 1) * w)) ∧ " +
			"(∀q:prod(port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
			"        D). " +
			"∀p:num. " +
			"    q ∈ «records» ∧ p < 4 ⇒ «code»(q, p) < 2 ^ ((K + 1) * (2 * w))) ∧ " +
			"(∀q:prod(port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
			"        D). " +
			"∀p:num. " +
			"    q ∈ «records» ∧ p < 4 ∧ «heat»(fst(q)) = 0 ⇒ «code»(q, p) < 2 ^ (2 * w)) ∧ " +
			"(∀y:(num → num). " +
			"    (∀T:set(D). T ∈ disk_configurations(R, n, τ, β, κ, y) ⇒ card(T) ≤ N) ⇒ " +
			"    (∀S:set(prod(port_environment( " +
			"                    tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
			"                D)). " +
			"        S ∈ «upper»(y) ⇒ injective_on(S, snd)) ∧ " +
			"    bijective_on(«upper»(y), " +
			"        disk_configurations(R, n, τ, β, κ, y), " +
			"        λS:set(prod(port_environment( " +
			"                        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
			"                    D)). " +
			"            image(snd, S)))",
		Abbrev: Abbrev{
			{Name: "range", Text: "{z:int | |z| ≤ int_of_num(Z)}"},
			{Name: "words", Text: "indexed_functions({k:num | k < d}, λk:num. int_of_num(0), λk:num. «range»)"},
			{Name: "profiles", Text: "set_cross({i:num | i ≤ n}, " +
				"    set_cross({i:num | i < 2}, set_cross({i:num | i ≤ K}, set_cross(«range», «words»))))"},
			{Name: "kept", Text: "λj:D. COND(τ(j) = 0, 0, β(j))"},
			{Name: "profile", Text: "λj:D. " +
				"    (τ(j), «kept»(j), η(j), ε(j), λk:num. COND(k < d, χ(j, k), int_of_num(0)))"},
			{Name: "deck", Text: "{x:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))) | " +
				"    x.own.profile ∈ «profiles» ∧ " +
				"    x.own.panel < (N + n + 2) ^ 1000 ∧ " +
				"    x.own.separator < B ∧ " +
				"    (∀i:num. " +
				"        i < 4 ⇒ " +
				"        x.report(i).profile ∈ «profiles» ∧ " +
				"        x.report(i).panel < (N + n + 2) ^ 1000 ∧ " +
				"        x.report(i).separator < B ∧ " +
				"        x.back(i) < 4) ∧ " +
				"    (∀i:num. ¬(i < 4) ⇒ x.report(i) = x.own ∧ x.back(i) = 0) ∧ " +
				"    port_passes(t, " +
				"        fst(x.own.profile), " +
				"        x.own.panel, " +
				"        x.back, " +
				"        λi:num. fst(x.report(i).profile), " +
				"        λi:num. x.report(i).panel) ∧ " +
				"    port_passes(s, " +
				"        ν(x.own.panel), " +
				"        x.own.separator, " +
				"        x.back, " +
				"        λi:num. ν(x.report(i).panel), " +
				"        λi:num. x.report(i).separator)}"},
			{Name: "terminal", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    fst(x.own.profile)"},
			{Name: "bit", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    fst(snd(x.own.profile))"},
			{Name: "heat", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    fst(snd(snd(x.own.profile)))"},
			{Name: "exponent", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    fst(snd(snd(snd(x.own.profile))))"},
			{Name: "charge", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"λk:num. " +
				"    snd(snd(snd(snd(x.own.profile))))(k)"},
			{Name: "name", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    ν(x.own.panel)"},
			{Name: "part", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    r(x.own.separator)"},
			{Name: "socket", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"λp:num. " +
				"    ((x.own, p), (x.report(p), x.back(p)))"},
			{Name: "records", Text: "{q:prod( " +
				"        port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
				"        D) | " +
				"    fst(q) ∈ «deck» ∧ " +
				"    snd(q) ∈ R ∧ " +
				"    fst(q).own.profile = «profile»(snd(q)) ∧ " +
				"    (∀p:num. " +
				"        p < 4 ∧ ν(fst(q).report(p).panel) = ν(fst(q).own.panel) ∧ fst(q).back(p) = p ⇒ " +
				"        κ(snd(q), p) = pair_swap(κ(snd(q), p)))}"},
			{Name: "code", Text: "λq:prod( " +
				"        port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
				"        D). " +
				"λp:num. " +
				"    COND(ν(fst(q).own.panel) < ν(fst(q).report(p).panel) ∨ " +
				"        ν(fst(q).own.panel) = ν(fst(q).report(p).panel) ∧ p ≤ fst(q).back(p), " +
				"        c(κ(snd(q), p)), " +
				"        c(pair_swap(κ(snd(q), p))))"},
			{Name: "full", Text: "λq:prod( " +
				"        port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
				"        D). " +
				"λp:num. " +
				"    socket_label(«socket»(fst(q), p), «code»(q, p))"},
			{Name: "sockets", Text: "λX:set(D). " +
				"    {κ(j, p) | j:D, p:num | j ∈ X ∧ p < 4} ∪ {pair_swap(κ(j, p)) | j:D, p:num | j ∈ X ∧ p < 4}"},
			{Name: "cold", Text: "{j:D | j ∈ R ∧ η(j) = 0}"},
			{Name: "upper", Text: "λy:(num → num). " +
				"    disk_configurations(«records», " +
				"        n, " +
				"        λq:prod(port_environment( " +
				"                    tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
				"                D). " +
				"            «terminal»(fst(q)), " +
				"        λq:prod(port_environment( " +
				"                    tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
				"                D). " +
				"            «bit»(fst(q)), " +
				"        «full», " +
				"        y)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The profiles are a product of four ranges and the words of d charges: finitely many, counted
		// factor by factor.
		counted := ctx.Lemma(
			"∀n K Z d:num. "+
				"    finite(«profiles») ∧ "+
				"    card(«profiles») = (n + 1) * (2 * ((K + 1) * ((2 * Z + 1) * (2 * Z + 1) ^ d)))",
			func(a *Argument, n, K, Z, d *Expr[Nat]) {
				charges := a.TermAs[Set[Int]]("«range»")
				words := a.TermAs[Set[Fun[Nat, Int]]]("«words»")
				length := a.Have(
					"the integers from −Z to Z are finitely many, the difference of the ends plus one",
					"finite({i:int | -int_of_num(Z) ≤ i ∧ i ≤ int_of_num(Z)}) ∧ "+
						"int_of_num(card({i:int | -int_of_num(Z) ≤ i ∧ i ≤ int_of_num(Z)})) = "+
						"max(int_of_num(Z) - -int_of_num(Z) + int_of_num(1), int_of_num(0))",
					By(int_embed.IntIntervalSize.At(a.TermAs[Int]("-int_of_num(Z)"), a.TermAs[Int]("int_of_num(Z)"))))
				size := a.Have(
					"which is 2Z + 1",
					"int_of_num(card({i:int | -int_of_num(Z) ≤ i ∧ i ≤ int_of_num(Z)})) = int_of_num(2 * Z + 1)",
					ByArith(
						length,
						int_embed.OfNumAdd.At(a.TermAs[Nat]("2 * Z"), a.TermAs[Nat]("1")),
						int_embed.OfNumMul.At(a.TermAs[Nat]("2"), Z)))
				symmetric := a.Have(
					"an integer is within Z of zero exactly when it lies from −Z to Z",
					"«range» = {i:int | -int_of_num(Z) ≤ i ∧ i ≤ int_of_num(Z)}",
					BySets(int_ring.AbsBounds))
				ranged := a.Have(
					"so a charge has 2Z + 1 values",
					"finite(«range») ∧ card(«range») = 2 * Z + 1",
					By(
						symmetric,
						length,
						size,
						int_embed.OfNumEq.At(
							a.TermAs[Nat]("card({i:int | -int_of_num(Z) ≤ i ∧ i ≤ int_of_num(Z)})"),
							a.TermAs[Nat]("2 * Z + 1"))))
				worded := a.Have(
					"the words of d charges number (2Z + 1)^d",
					"finite(«words») ∧ card(«words») = (2 * Z + 1) ^ d",
					ByArith(
						ranged,
						num_segment.FiniteBelowStrict.At(d),
						num_segment.CardBelowStrict.At(d),
						indexed_functions.WordCount.At(
							a.TermAs[Set[Nat]]("{k:num | k < d}"),
							charges,
							a.TermAs[Int]("int_of_num(0)"))))
				segments := a.Have(
					"the numbers up to m are finitely many, m + 1 of them",
					"∀m:num. finite({i:num | i ≤ m}) ∧ card({i:num | i ≤ m}) = m + 1",
					Derive(func(b *Argument) {
						m := b.FixAs[Nat]("m")
						b.Show(
							"a set of size m + 1",
							By(num_segment.HasSizeBelow.At(m), cardinality.HasSizeDef))
					}))
				exponents := a.TermAs[Set[Prod[Int, Fun[Nat, Int]]]]("set_cross(«range», «words»)")
				heats := a.TermAs[Set[Prod[Nat, Prod[Int, Fun[Nat, Int]]]]](
					"set_cross({i:num | i ≤ K}, set_cross(«range», «words»))")
				bits := a.TermAs[Set[Prod[Nat, Prod[Nat, Prod[Int, Fun[Nat, Int]]]]]](
					"set_cross({i:num | i < 2}, set_cross({i:num | i ≤ K}, set_cross(«range», «words»)))")
				withExponent := a.Have(
					"an exponent beside the charges: 2Z + 1 times as many",
					"finite(set_cross(«range», «words»)) ∧ "+
						"card(set_cross(«range», «words»)) = (2 * Z + 1) * (2 * Z + 1) ^ d",
					ByArith(
						ranged,
						worded,
						finite_set.FiniteProduct.At(charges, words),
						cardinality.CardProduct.At(charges, words)))
				withHeat := a.Have(
					"a heat up to K: K + 1 times as many",
					"finite(set_cross({i:num | i ≤ K}, set_cross(«range», «words»))) ∧ "+
						"card(set_cross({i:num | i ≤ K}, set_cross(«range», «words»))) = "+
						"(K + 1) * ((2 * Z + 1) * (2 * Z + 1) ^ d)",
					ByArith(
						segments.At(K),
						withExponent,
						finite_set.FiniteProduct.At(a.TermAs[Set[Nat]]("{i:num | i ≤ K}"), exponents),
						cardinality.CardProduct.At(a.TermAs[Set[Nat]]("{i:num | i ≤ K}"), exponents)))
				withBit := a.Have(
					"a bit: twice as many",
					"finite(set_cross({i:num | i < 2}, set_cross({i:num | i ≤ K}, set_cross(«range», «words»)))) ∧ "+
						"card(set_cross({i:num | i < 2}, set_cross({i:num | i ≤ K}, set_cross(«range», «words»)))) = "+
						"2 * ((K + 1) * ((2 * Z + 1) * (2 * Z + 1) ^ d))",
					ByArith(
						withHeat,
						num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2")),
						num_segment.CardBelowStrict.At(a.TermAs[Nat]("2")),
						finite_set.FiniteProduct.At(a.TermAs[Set[Nat]]("{i:num | i < 2}"), heats),
						cardinality.CardProduct.At(a.TermAs[Set[Nat]]("{i:num | i < 2}"), heats)))
				a.Show(
					"and a terminal up to n: n + 1 times as many",
					ByArith(
						segments.At(n),
						withBit,
						finite_set.FiniteProduct.At(a.TermAs[Set[Nat]]("{i:num | i ≤ n}"), bits),
						cardinality.CardProduct.At(a.TermAs[Set[Nat]]("{i:num | i ≤ n}"), bits)))
			})
		// The profile of a record within the bounds is one of the profiles: its terminal, heat and
		// exponent lie in their ranges, the bit kept is 0 off the terminals and the record's bit, below
		// 2, at one, and the charges, padded by zeros from d on, are a word.
		profiled := ctx.Lemma(Statement{
			Binders: "∀n K Z d:num. ∀R:set(D). ∀τ β η:(D → num). ∀ε:(D → int). ∀χ:(D → num → int).",
			Hypotheses: []string{
				"∀j:D. " +
					"    j ∈ R ⇒ " +
					"    τ(j) ≤ n ∧ " +
					"    (τ(j) ≠ 0 ⇒ β(j) < 2) ∧ " +
					"    η(j) ≤ K ∧ " +
					"    |ε(j)| ≤ int_of_num(Z) ∧ " +
					"    (∀k:num. k < d ⇒ |χ(j, k)| ≤ int_of_num(Z))",
			},
			Conclusion: "image(«profile», R) ⊆ «profiles»",
		}, func(
			a *Argument,
			n, K, Z, d *Expr[Nat],
			R *Expr[Set[D]],
			τ, β, η *Arrow[D, Nat],
			ε *Arrow[D, Int],
			χ *Arrow2[D, Nat, Int],
			bounds Fact,
		) {
			pointwise := a.Have(
				"the profile of a record of R is a profile",
				"∀j:D. j ∈ R ⇒ «profile»(j) ∈ «profiles»",
				Derive(func(b *Argument) {
					j := b.FixAs[D]("j")
					inR := b.Assume()
					bounded := b.Have(
						"j is within the bounds",
						"τ(j) ≤ n ∧ "+
							"(τ(j) ≠ 0 ⇒ β(j) < 2) ∧ "+
							"η(j) ≤ K ∧ "+
							"|ε(j)| ≤ int_of_num(Z) ∧ "+
							"(∀k:num. k < d ⇒ |χ(j, k)| ≤ int_of_num(Z))",
						By(bounds.At(j), inR))
					bit := b.Have(
						"the bit kept is 0 or the bit of a terminal, below 2",
						"«kept»(j) < 2",
						ByArith(bounded))
					padded := b.Have(
						"the padded charges are the charges below d and zero from d on",
						"(∀k:num. k < d ⇒ |COND(k < d, χ(j, k), int_of_num(0))| ≤ int_of_num(Z)) ∧ "+
							"(∀k:num. ¬(k < d) ⇒ COND(k < d, χ(j, k), int_of_num(0)) = int_of_num(0))",
						ByArith(bounded))
					word := b.Have(
						"so they are a word of d charges",
						"(λk:num. COND(k < d, χ(j, k), int_of_num(0))) ∈ «words»",
						BySets(
							padded,
							indexed_functions.IndexedFunctionsDef.At(
								b.TermAs[Set[Nat]]("{k:num | k < d}"),
								b.TermAs[Fun[Nat, Int]]("λk:num. int_of_num(0)"),
								b.TermAs[Fun[Nat, Set[Int]]]("λk:num. «range»"))))
					b.Show(
						"each component of the profile lies in its factor",
						Simp(Fwd(set_product.InCross)),
						BySets(bounded, bit, word))
				}))
			a.Show(
				"so the profiles of R are profiles",
				By(
					pointwise,
					set_image.ImageSubsetIff.At(
						a.TermAs[Fun[D, roundProfile]]("«profile»"),
						R,
						a.TermAs[Set[roundProfile]]("«profiles»"))))
		})
		// A profile is within the bounds, component by component.
		ranged := ctx.Lemma(Statement{
			Binders: "∀n K Z d:num. ∀P:prod(num, prod(num, prod(num, prod(int, num → int)))).",
			Hypotheses: []string{
				"P ∈ «profiles»",
			},
			Conclusion: "fst(P) ≤ n ∧ " +
				"fst(snd(P)) < 2 ∧ " +
				"fst(snd(snd(P))) ≤ K ∧ " +
				"|fst(snd(snd(snd(P))))| ≤ int_of_num(Z) ∧ " +
				"(∀k:num. k < d ⇒ |snd(snd(snd(snd(P))))(k)| ≤ int_of_num(Z))",
		}, func(a *Argument, n, K, Z, d *Expr[Nat], P *Expr[roundProfile], member Fact) {
			components := a.Simplified(member, Fwd(set_product.InCrossProjections))
			a.Show(
				"each component lies in its factor, the charges being a word",
				BySets(
					components,
					indexed_functions.IndexedFunctionsDef.At(
						a.TermAs[Set[Nat]]("{k:num | k < d}"),
						a.TermAs[Fun[Nat, Int]]("λk:num. int_of_num(0)"),
						a.TermAs[Fun[Nat, Set[Int]]]("λk:num. «range»"))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			n, N, B, a, K *Expr[Nat],
			t, s *Expr[resetCheck],
			ν, r *Arrow[Nat, Nat],
			R *Expr[Set[D]],
			τ, β, η *Arrow[D, Nat],
			ε *Arrow[D, Int],
			χ *Arrow2[D, Nat, Int],
			κ *Arrow2[D, Nat, Prod[E, E]],
			c *Arrow[Prod[E, E], Nat],
			w, Z, d, e *Expr[Nat],
			valid, sound, rooted, scheme, separatorAlphabet, terminals, knit, finiteR, bounds, fewRecords, coded,
			codedAll, codedCold, wide, overhead Fact,
		) {
			alphabet := arg.TermAs[Nat]("(N + n + 2) ^ 1000")
			profiles := arg.TermAs[Set[roundProfile]]("«profiles»")
			profile := arg.TermAs[Fun[D, roundProfile]]("«profile»")
			terminalOf := arg.TermAs[Fun[roundProfile, Nat]](
				"λP:prod(num, prod(num, prod(num, prod(int, num → int)))). fst(P)")
			bitOf := arg.TermAs[Fun[roundProfile, Nat]](
				"λP:prod(num, prod(num, prod(num, prod(int, num → int)))). fst(snd(P))")
			heatOf := arg.TermAs[Fun[roundProfile, Nat]](
				"λP:prod(num, prod(num, prod(num, prod(int, num → int)))). fst(snd(snd(P)))")
			tiles := arg.TermAs[Set[roundTile]]("«deck»")
			records := arg.TermAs[Set[roundRecord]]("«records»")
			tileOf := arg.TermAs[Fun[roundRecord, roundTile]]("fst")
			pairsOfTiles := arg.TermAs[Set[roundRecord]]("set_cross(«deck», R)")
			profileCount := arg.Conjuncts(
				At(counted, n, K, Z, d),
				"the profiles are finitely many",
				"(n + 1)·2·(K + 1)·(2Z + 1)·(2Z + 1)^d of them")
			finiteProfiles, profileCard := profileCount[0], profileCount[1]
			charged := arg.Have(
				"an exponent and d charges are d + 1 charges",
				"2 * ((K + 1) * ((2 * Z + 1) * (2 * Z + 1) ^ d)) ≤ 2 * ((K + 1) * (2 * Z + 1) ^ (d + 1))",
				ByArith(
					nat_arith.PowAdd.At(arg.TermAs[Nat]("2 * Z + 1"), d, arg.TermAs[Nat]("1")),
					nat_arith.PowOne.At(arg.TermAs[Nat]("2 * Z + 1"))))
			fewProfiles := arg.Have(
				"with n ≤ N the profiles are within the profile count of the label overhead",
				"card(«profiles») ≤ (N + 1) * (2 * ((K + 1) * (2 * Z + 1) ^ (d + 1)))",
				ByArith(
					profileCard,
					terminals,
					charged,
					nat_order.LessEqMul2.At(
						arg.TermAs[Nat]("n + 1"),
						arg.TermAs[Nat]("N + 1"),
						arg.TermAs[Nat]("2 * ((K + 1) * ((2 * Z + 1) * (2 * Z + 1) ^ d))"),
						arg.TermAs[Nat]("2 * ((K + 1) * (2 * Z + 1) ^ (d + 1))"))))
			inProfiles := arg.Have(
				"the profile of a record of R is a profile",
				"image(«profile», R) ⊆ «profiles»",
				By(bounds, At(profiled, n, K, Z, d, R, τ, β, η, ε, χ)))
			reads := arg.Have(
				"a profile reads back the terminal, the bit kept, the heat, the exponent and the padded charges",
				"∀j:D. "+
					"    fst(«profile»(j)) = τ(j) ∧ "+
					"    fst(snd(«profile»(j))) = «kept»(j) ∧ "+
					"    fst(snd(snd(«profile»(j)))) = η(j) ∧ "+
					"    fst(snd(snd(snd(«profile»(j))))) = ε(j) ∧ "+
					"    (∀k:num. snd(snd(snd(snd(«profile»(j)))))(k) = COND(k < d, χ(j, k), int_of_num(0)))",
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				Basic())
			finiteTiles := arg.Have(
				"over finitely many profiles the tiles are finitely many",
				"finite(«deck»)",
				By(finiteProfiles, At(TileFootprint, alphabet, B, t, s, ν, terminalOf, profiles)))
			label := arg.TermAs[Fun[roundLabel, Nat]](
				"λℓ:tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))). ℓ.panel")
			mark := arg.TermAs[Fun[roundLabel, Nat]](
				"λℓ:tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))). fst(ℓ.profile)")
			tested := arg.Have(
				"a tile carries a panel label of the alphabet and passes the panel check on what it reports",
				Statement{
					Binders: "∀x:port_environment( " +
						"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))).",
					Hypotheses: []string{
						"x ∈ «deck»",
					},
					Conclusion: "x.own.panel < (N + n + 2) ^ 1000 ∧ " +
						"port_passes(t, " +
						"    fst(x.own.profile), " +
						"    x.own.panel, " +
						"    x.back, " +
						"    λi:num. fst(x.report(i).profile), " +
						"    λi:num. x.report(i).panel)",
				},
				BySets())
			tileKnit := arg.Have(
				"so the tiles form a knit",
				"disk_knit(«deck», n, «terminal», «socket»)",
				By(sound, rooted, tested, At(TileKnitSound, n, N, alphabet, t, ν, mark, label, tiles)))
			over := arg.Have(
				"a full record is a tile over a record of R with the tile's profile",
				Statement{
					Binders: "∀q:prod( " +
						"        port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), D).",
					Hypotheses: []string{
						"q ∈ «records»",
					},
					Conclusion: "fst(q) ∈ «deck» ∧ snd(q) ∈ R ∧ fst(q).own.profile = «profile»(snd(q))",
				},
				BySets())
			overTiles := arg.Have(
				"the full records lie over tiles",
				"image(fst, «records») ⊆ «deck»",
				By(over, set_image.ImageSubsetIff.At(tileOf, records, tiles)))
			paired := arg.Have(
				"and are pairs of a tile and a record of R",
				"«records» ⊆ set_cross(«deck», R)",
				By(
					over,
					set_basic.SubsetDef.At(records, pairsOfTiles),
					At(set_product.InCrossProjections, tiles, R)))
			finiteRecords := arg.Have(
				"so they are finitely many",
				"finite(«records»)",
				By(
					finiteTiles,
					finiteR,
					paired,
					finite_set.FiniteProduct.At(tiles, R),
					finite_set.FiniteSubset.At(records, pairsOfTiles)))
			fullKnit := arg.Have(
				"records over a knit, each socket below labelled by a code, form a knit",
				"disk_knit(«records», "+
					"    n, "+
					"    λq:prod(port_environment( "+
					"                tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), "+
					"            D). "+
					"        «terminal»(fst(q)), "+
					"    «full»)",
				By(
					tileKnit,
					overTiles,
					At(
						FullKnitSound,
						tiles,
						n,
						arg.TermAs[Fun[roundTile, Nat]]("«terminal»"),
						arg.TermAs[Fun2[roundTile, Nat, roundSocket]]("«socket»"),
						records,
						tileOf,
						arg.TermAs[Fun2[roundRecord, Nat, Nat]]("«code»"))))
			carried := arg.Have(
				"the tile of a full record carries the terminal, the heat, the "+
					"exponent and the charges of its record, and its bit at a terminal",
				Statement{
					Binders: "∀q:prod( " +
						"        port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), D).",
					Hypotheses: []string{
						"q ∈ «records»",
					},
					Conclusion: "fst(q) ∈ «deck» ∧ " +
						"snd(q) ∈ R ∧ " +
						"«terminal»(fst(q)) = τ(snd(q)) ∧ " +
						"(«terminal»(fst(q)) ≠ 0 ⇒ «bit»(fst(q)) = β(snd(q))) ∧ " +
						"«heat»(fst(q)) = η(snd(q)) ∧ " +
						"«exponent»(fst(q)) = ε(snd(q)) ∧ " +
						"(∀k:num. k < d ⇒ «charge»(fst(q), k) = χ(snd(q), k))",
				},
				Derive(func(b *Argument) {
					q := b.FixAs[roundRecord]("q")
					inRecords := b.Assume()
					lies := b.Have(
						"q is a tile over a record of R with the tile's profile",
						"fst(q) ∈ «deck» ∧ snd(q) ∈ R ∧ fst(q).own.profile = «profile»(snd(q))",
						By(over.At(q), inRecords))
					atTerminal := b.Have(
						"at a terminal the bit kept is the bit of the record",
						"τ(snd(q)) ≠ 0 ⇒ «kept»(snd(q)) = β(snd(q))",
						ByArith())
					belowDimension := b.Have(
						"below d the padded charges are the charges of the record",
						"∀k:num. k < d ⇒ COND(k < d, χ(snd(q), k), int_of_num(0)) = χ(snd(q), k)",
						ByArith())
					b.Show(
						"the tile's profile is the profile of the record, read back component by component",
						By(lies, reads.At(b.TermAs[D]("snd(q)")), atTerminal, belowDimension))
				}))
			ranges := arg.Have(
				"a tile's terminal, bit, heat, exponent and charges are within the bounds",
				Statement{
					Binders: "∀x:port_environment( " +
						"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))).",
					Hypotheses: []string{
						"x ∈ «deck»",
					},
					Conclusion: "«terminal»(x) ≤ n ∧ " +
						"«bit»(x) < 2 ∧ " +
						"«heat»(x) ≤ K ∧ " +
						"|«exponent»(x)| ≤ int_of_num(Z) ∧ " +
						"(∀k:num. k < d ⇒ |«charge»(x, k)| ≤ int_of_num(Z))",
				},
				Derive(func(b *Argument) {
					b.FixAs[roundTile]("x")
					inTiles := b.Assume()
					own := b.Have(
						"the profile of a tile is a profile",
						"x.own.profile ∈ «profiles»",
						BySets(inTiles))
					b.Show(
						"and a profile is within the bounds",
						By(own, At(ranged, n, K, Z, d, b.TermAs[roundProfile]("x.own.profile"))))
				}))
			naming := arg.Have(
				"in particular the panel check names a map with one root one-to-one below N",
				Statement{
					Binders: "∀U:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ z:(num → num).",
					Hypotheses: []string{
						"port_map_on(U, σ)",
						"card({u:num | u ∈ U ∧ ρ(u) = 1}) = 1",
						"port_checks(U, σ, ρ, (N + n + 2) ^ 1000, t, z)",
					},
					Conclusion: "port_names(U, N, λu:num. ν(z(u)))",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[Set[Nat]]("U")
					σ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
					ρ := b.FixAs[Fun[Nat, Nat]]("ρ")
					z := b.FixAs[Fun[Nat, Nat]]("z")
					checked := b.Assume()
					b.Show(
						"the second half of what the panel check gives",
						By(sound.At(U, σ, ρ, z), checked))
				}))
			heats := arg.Have(
				"a record of R has heat at most K, the heat of its profile",
				"∀j:D. j ∈ R ⇒ η(j) ≤ K ∧ fst(snd(snd(«profile»(j)))) = η(j)",
				Derive(func(b *Argument) {
					j := b.FixAs[D]("j")
					inR := b.Assume()
					b.Show(
						"its heat is within the bound and is read back off its profile",
						By(bounds.At(j), inR, reads.At(j)))
				}))
			panelAlphabet := arg.Have(
				"with n ≤ N the panel alphabet is within the label count of the overhead",
				"(N + n + 2) ^ 1000 ≤ (N + N + 2) ^ 1000",
				ByArith(
					terminals,
					nat_order.PowBaseMonotone.At(
						arg.TermAs[Nat]("N + n + 2"),
						arg.TermAs[Nat]("N + N + 2"),
						arg.TermAs[Nat]("1000"))))
			ready := arg.Conjuncts(
				arg.Have(
					"the deck is ready: the states of a tile, the codes, and the vocabulary within the overhead",
					"(∀x:port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). "+
						"    card({j:D | (x, j) ∈ «records»}) ≤ 2 ^ ((«heat»(x) + 1) * w)) ∧ "+
						"(∀q:prod(port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), "+
						"        D). "+
						"∀p:num. "+
						"    q ∈ «records» ∧ p < 4 ⇒ «code»(q, p) < 2 ^ ((K + 1) * (2 * w))) ∧ "+
						"(∀q:prod(port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), "+
						"        D). "+
						"∀p:num. "+
						"    q ∈ «records» ∧ p < 4 ∧ «heat»(fst(q)) = 0 ⇒ «code»(q, p) < 2 ^ (2 * w)) ∧ "+
						"(card(«deck») + 2) ^ K ≤ «overhead»(K, e, N, Z, d + 1)",
					By(
						finiteR,
						fewRecords,
						heats,
						codedAll,
						codedCold,
						wide,
						finiteProfiles,
						fewProfiles,
						panelAlphabet,
						separatorAlphabet,
						At(
							ReadyBounds,
							alphabet,
							B,
							t,
							s,
							ν,
							terminalOf,
							heatOf,
							profiles,
							R,
							η,
							κ,
							profile,
							c,
							w,
							K,
							N,
							Z,
							arg.TermAs[Nat]("d + 1"),
							e))),
				"a tile of heat h has at most 2^((h + 1)w) states",
				"the codes are below 2^((K + 1)·2w)",
				"and below 2^(2w) at heat 0",
				"and the vocabulary is within the label overhead")
			fewStates, codesBelow, coldCodesBelow, withinOverhead := ready[0], ready[1], ready[2], ready[3]
			vocabulary := arg.Have(
				"the overhead is below 2^w, so the vocabulary is",
				"(card(«deck») + 2) ^ K ≤ 2 ^ w",
				ByArith(withinOverhead, overhead))
			marks := arg.Have(
				"the profile of a record carries its terminal and the bit kept",
				"∀j:D. j ∈ R ⇒ fst(«profile»(j)) = τ(j) ∧ fst(snd(«profile»(j))) = «kept»(j)",
				Derive(func(b *Argument) {
					j := b.FixAs[D]("j")
					b.Assume()
					b.Show(
						"read back off the profile",
						By(reads.At(j)))
				}))
			atTerminals := arg.Have(
				"at a terminal the bit kept is the bit",
				"∀j:D. ∀z:num. τ(j) = z + 1 ⇒ «kept»(j) = β(j)",
				ByArith())
			cutDeck := arg.Have(
				"every assembly of tiles is named apart below N and cut as the separator promises",
				Statement{
					Binders: "∀V:set(num). " +
						"∀f:(num → port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))). " +
						"∀σ:(prod(num, num) → prod(num, num)).",
					Hypotheses: []string{
						"knit_assembly(«deck», «terminal», «socket», V, f, σ)",
					},
					Conclusion: "port_names(V, N, λv:num. «name»(f(v))) ∧ " +
						"port_cut(V, σ, a, K, λv:num. «name»(f(v)), λv:num. «part»(f(v)))",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Nat]]("V")
					f := b.FixAs[Fun[Nat, roundTile]]("f")
					σ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
					given := b.Conjuncts(
						b.Simplified(b.Assume(), Fwd(disk_knit.KnitAssemblyDef)),
						"V is finite",
						"V is not empty",
						"its tiles are tiles of the deck",
						"σ is a port map on V",
						"σ joins the sockets",
						"and there is at most one root")
					nonempty, inDeck, portMap, joined, atMostOneRoot := given[1], given[2], given[3], given[4], given[5]
					passing := b.Have(
						"every tile of the assembly passes the panel check",
						Statement{
							Binders: "∀v:num.",
							Hypotheses: []string{
								"v ∈ V",
							},
							Conclusion: "f(v).own.panel < (N + n + 2) ^ 1000 ∧ " +
								"port_passes(t, " +
								"    fst(f(v).own.profile), " +
								"    f(v).own.panel, " +
								"    f(v).back, " +
								"    λi:num. fst(f(v).report(i).profile), " +
								"    λi:num. f(v).report(i).panel)",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[Nat]("v")
							inV := c.Assume()
							c.Show(
								"its tile is a tile of the deck",
								BySets(inV, inDeck, set_image.FunInImage.At(f, V, v)))
						}))
					named := b.Conjuncts(
						b.Have(
							"the panel check names the assembly apart below N",
							"port_checks(V, "+
								"    σ, "+
								"    λv:num. fst(f(v).own.profile), "+
								"    (N + n + 2) ^ 1000, "+
								"    t, "+
								"    normalize_on(V, 0, λv:num. f(v).own.panel)) ∧ "+
								"card({v:num | v ∈ V ∧ fst(f(v).own.profile) = 1}) = 1 ∧ "+
								"port_names(V, N, λv:num. ν(f(v).own.panel))",
							By(
								naming,
								rooted,
								nonempty,
								portMap,
								joined,
								passing,
								atMostOneRoot,
								At(EnvironmentNames, N, alphabet, t, ν, mark, label, V, σ, f))),
						"the panel labels pass the check",
						"the assembly has one root",
						"and its vertices are named apart below N")
					b.Show(
						"and the separator labels cut it as the scheme promises",
						SplitConj(
							Case(
								"the names",
								By(named[2])),
							Case(
								"the cut",
								By(
									scheme,
									inDeck,
									portMap,
									joined,
									named[2],
									At(CutGuarantee, N, alphabet, B, a, K, t, s, ν, r, terminalOf, profiles, V, f, σ)))))
				}))
			arg.Show(
				"the deck of certified tiles is a knit, ready, and its full records refine the kit",
				SplitConjAll(
					Case(
						"the tiles are finitely many",
						By(finiteTiles)),
					Case(
						"and form a knit",
						By(tileKnit)),
					Case(
						"the full records are finitely many",
						By(finiteRecords)),
					Case(
						"and form a knit",
						By(fullKnit)),
					Case(
						"a full record's tile carries the data of its record",
						By(carried)),
					Case(
						"a tile is within the bounds",
						By(ranges)),
					Case(
						"an assembly of tiles is named apart below N and cut as the separator promises",
						Simp(Fwd(DiskCutDef)),
						By(cutDeck)),
					Case(
						"a configuration of tiles is named apart below N, so it has at most N tiles",
						Derive(func(b *Argument) {
							S := b.FixAs[Set[roundTile]]("S")
							configuration := b.Assume()
							b.Show(
								"listed as an assembly, it is named apart by the panel check",
								By(
									naming,
									rooted,
									finiteProfiles,
									configuration,
									At(TileConfigurationNames, N, alphabet, B, t, s, ν, terminalOf, profiles, S)))
						})),
					Case(
						"the vocabulary is below 2^w",
						By(vocabulary)),
					Case(
						"the states of a tile",
						By(fewStates)),
					Case(
						"the codes",
						By(codesBelow)),
					Case(
						"the codes at heat 0",
						By(coldCodesBelow)),
					Case(
						"at an input where the configurations of the kit have at most N "+
							"records, the configurations of full records map one-to-one onto them",
						Derive(func(b *Argument) {
							y := b.FixAs[Fun[Nat, Nat]]("y")
							small := b.Assume()
							exposed := b.Have(
								"a set of records exposes y through the bits kept exactly when it does through its bits",
								"∀T:set(D). "+
									"    (∀j:D. ∀z:num. j ∈ T ∧ z < n ∧ τ(j) = z + 1 ⇒ «kept»(j) = y(z)) ⇔ "+
									"    (∀j:D. ∀z:num. j ∈ T ∧ z < n ∧ τ(j) = z + 1 ⇒ β(j) = y(z))",
								By(atTerminals))
							same := b.Have(
								"so the kit has the same configurations read with the bits kept",
								"disk_configurations(R, n, τ, «kept», κ, y) = disk_configurations(R, n, τ, β, κ, y)",
								Simp(Fwd(disk_knit.DiskConfigurationsDef)),
								BySets(exposed))
							smallKept := b.Have(
								"of at most N records",
								"∀T:set(D). T ∈ disk_configurations(R, n, τ, «kept», κ, y) ⇒ card(T) ≤ N",
								same.Rw(),
								By(small))
							refined := b.Have(
								"the full records refine the kit read with the bits kept",
								"finite(«records») ∧ "+
									"(∀S:set(prod(port_environment( "+
									"                tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), "+
									"            D)). "+
									"    S ∈ «upper»(y) ⇒ injective_on(S, snd)) ∧ "+
									"bijective_on(«upper»(y), "+
									"    disk_configurations(R, n, τ, «kept», κ, y), "+
									"    λS:set(prod(port_environment( "+
									"                    tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), "+
									"                D)). "+
									"        image(snd, S))",
								By(
									valid,
									naming,
									rooted,
									scheme,
									knit,
									finiteR,
									finiteProfiles,
									inProfiles,
									marks,
									smallKept,
									coded,
									At(
										DeckRefinement,
										n,
										N,
										alphabet,
										B,
										a,
										K,
										t,
										s,
										ν,
										r,
										terminalOf,
										bitOf,
										profiles,
										R,
										τ,
										b.TermAs[Fun[D, Nat]]("«kept»"),
										κ,
										profile,
										c,
										y)))
							b.Show(
								"and those are the configurations of the kit",
								same.RwRev(),
								By(refined))
						}))))
		})
	}),
})}
