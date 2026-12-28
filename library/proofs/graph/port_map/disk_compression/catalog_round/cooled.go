package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CooledAlternative — a part with a terminal or a warm vertex is its own one alternative, cooled:
// its window and tables as they stand, every heat lowered by one, at exponent 0. Lowered heats stay
// at most K. Tables bounded by 2^h and vanishing from 2^h on, for h ≤ «wide»·2w, are so at the wide
// width, and contract over the wide alphabet as over 2^h (PortContractWiden). A record of heat θ
// with at most 2^((θ + 1)w) full records has at most as many as a fibre of the round allows at the
// cooled heat, (θ + 1)w being at most 8000(θ − 1 + 1)w. And 4a times the cooled volume is paid by
// the volume and 4aK per terminal (CooledVolume).
var CooledAlternative = cooledAlternativeThm{family.Add(registry.ProofEntry{
	Name: "CooledAlternative",
	Key:  "prop_bf34eb1202cbe174",
	Reading: "U is the window of a part, τ its port map, and f(u), θ(u) and F(u) the table, the " +
		"heat and the full records of the record at a vertex u; h is the width of the old tables, w " +
		"the width of the round, whose patch width is 2w, and t the number of terminals of the " +
		"part. The cooled alternative keeps U, τ, the stubs and the tables, lowers every heat by " +
		"one, truncated at 0, and has exponent 0; «wide»(K) and «q»(a, K) are the schedule's.",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(num). " +
			"∀τ:(prod(num, num) → prod(num, num)). " +
			"∀f:(num → (num → num) → int). " +
			"∀θ:(num → num). " +
			"∀F:(num → set(B)). " +
			"∀a K w h t:num.",
		Hypotheses: []string{
			"finite(U)",
			"card(U) ≤ K",
			"disk_tables_within(U, h, f)",
			"h ≤ «wide»(K) * (2 * w)",
			"∀u:num. u ∈ U ⇒ θ(u) ≤ K",
			"∀u:num. u ∈ U ⇒ finite(F(u)) ∧ card(F(u)) ≤ 2 ^ ((θ(u) + 1) * w)",
			"0 < t ∨ (∃u:num. u ∈ U ∧ 0 < θ(u))",
		},
		Conclusion: "(∀u:num. u ∈ U ⇒ θ(u) - 1 ≤ K) ∧ " +
			"disk_tables_within(U, «wide»(K) * (2 * w), f) ∧ " +
			"(∀u:num. u ∈ U ⇒ finite(F(u)) ∧ card(F(u)) ≤ 2 ^ (4 * (1000 * (θ(u) - 1 + 1) * (2 * w)))) ∧ " +
			"(∀z:(prod(num, num) → num). " +
			"    port_contract(U, τ, 2 ^ («wide»(K) * (2 * w)), f, z) = port_contract(U, τ, 2 ^ h, f, z)) ∧ " +
			"4 * a * (Σ_{u∈U} «q»(a, K) ^ (θ(u) - 1)) ≤ Σ_{u∈U} «q»(a, K) ^ θ(u) + 4 * a * K * t",
	},
		func(
			arg *Argument,
			U *Expr[Set[Nat]],
			τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			θ *Arrow[Nat, Nat],
			F *Arrow[Nat, Set[B]],
			a, K, w, h, t *Expr[Nat],
			finite, small, within, wider, heats, fibres, warm Fact,
		) {
			tables := arg.Conjuncts(
				arg.Unfolded(within, disk_value.DiskTablesWithinDef),
				"the tables are bounded by 2^h",
				"and vanish at a label from 2^h on")
			powers := nat_order.PowTwoMonotone.At(h, arg.TermAs[Nat]("«wide»(K) * (2 * w)"))
			arg.Show(
				"the part, cooled, has the bounds of an alternative",
				Unfold(disk_value.DiskTablesWithinDef),
				SplitConjAll(
					Case(
						"a heat lowered by one is still at most K",
						ByArith(heats)),
					Case(
						"the tables are bounded by 2^h, which is at most 2^(«wide»(K)·2w)",
						ByArith(tables[0], wider, powers)),
					Case(
						"a label from 2^(«wide»(K)·2w) on is one from 2^h on, where the tables vanish",
						ByArith(tables[1], wider, powers)),
					Case(
						"a record of heat θ has at most 2^((θ + 1)w) full records, and (θ + 1)w ≤ 8000(θ − 1 + 1)w",
						Derive(func(b *Argument) {
							u := b.FixAs[Nat]("u")
							inU := b.Assume()
							b.Show(
								"so its fibre fits the bound at the cooled heat",
								ByArith(
									fibres.At(u),
									inU,
									nat_order.PowTwoMonotone.At(
										b.TermAs[Nat]("(θ(u) + 1) * w"),
										b.TermAs[Nat]("4 * (1000 * (θ(u) - 1 + 1) * (2 * w))"))))
						})),
					Case(
						"tables vanishing from 2^h on contract over 2^(«wide»(K)·2w) as over 2^h",
						By(finite, wider, tables[1], disk_value.PortContractWiden)),
					Case(
						"4a times the cooled volume is paid by the volume and the terminals",
						By(finite, small, warm, CooledVolume))))
		}),
})}
