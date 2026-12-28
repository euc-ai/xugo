package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PortRoundsSplit — n + 1 quantile rounds are n rounds and one more: a label
// passes n + 1 rounds exactly when its residue mod 2^(7177wn), read with the
// residues behind its ports, passes n rounds, and its record n passes one
// round at the key the residue's last record merged to. The records below n,
// and the keys they merge to, are digits of the residue.
var PortRoundsSplit = portRoundsSplitThm{family.Add(registry.ProofEntry{
	Name: "PortRoundsSplit",
	Key:  "prop_d957ca31c5c0fb56",
	Build: family.Theorem(Statement{
		Binders: "∀Q w n a x:num. ∀P N Z:(num → num).",
		Conclusion: "port_rounds_test(Q, w, n + 1, a, x, P, N, Z) ⇔ " +
			"port_rounds_test(Q, " +
			"    w, " +
			"    n, " +
			"    a, " +
			"    rem(x, 2 ^ (7177 * w * n)), " +
			"    P, " +
			"    N, " +
			"    λi:num. rem(Z(i), 2 ^ (7177 * w * n))) ∧ " +
			"port_round_test(Q, " +
			"    w, " +
			"    a, " +
			"    «old»(a, rem(x, 2 ^ (7177 * w * n)), n), " +
			"    «record»(x, n), " +
			"    P, " +
			"    N, " +
			"    λi:num. «old»(N(i), rem(Z(i), 2 ^ (7177 * w * n)), n), " +
			"    λi:num. «record»(Z(i), n))",
	}, func(
		arg *Argument,
		Q, w, n, a, x *Expr[Nat],
		P, N, Z *Arrow[Nat, Nat],
	) {
		width := arg.TermAs[Nat]("7177 * w")
		record := arg.TermAs[Nat]("2 ^ (7177 * w)")
		residue := arg.Have(
			"2^(7177wn) is (2^(7177w))^n",
			"2 ^ (7177 * w * n) = (2 ^ (7177 * w)) ^ n",
			By(nat_arith.PowPow.At(arg.TermAs[Nat]("2"), width, n)))
		keepRecord := arg.Have(
			"below n, record k of a number is record k of its residue",
			"∀k:num. k < n ⇒ ∀y:num. «record»(rem(y, 2 ^ (7177 * w * n)), k) = «record»(y, k)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				below := b.Assume()
				y := b.FixAs[Nat]("y")
				b.Show(
					"a digit below the modulus",
					By(below, residue, nat_div_mod.DigitMod.At(record, n, y, k)))
			}))
		keepKey := arg.Have(
			"up to n, the key record k − 1 merged to is read off the residue as well",
			"∀k:num. k ≤ n ⇒ ∀b y:num. «old»(b, rem(y, 2 ^ (7177 * w * n)), k) = «old»(b, y, k)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				upto := b.Assume()
				b.FixAs[Nat]("b")
				y := b.FixAs[Nat]("y")
				b.Cases(b.TermAs[Bool]("k = 0"))
				b.When(
					"record 0 is checked at the name",
					func(c *Argument, first Fact) {
						c.Show(
							"both read the name",
							By(first))
					})
				b.Otherwise(
					"a later record is checked at a field of record k − 1",
					func(c *Argument, later Fact) {
						before := c.Have(
							"k − 1 < n",
							"k - 1 < n",
							ByArith(later, upto))
						c.Show(
							"record k − 1 is a digit of the residue",
							By(before, residue, nat_div_mod.DigitMod.At(record, n, y, c.TermAs[Nat]("k - 1"))))
					})
			}))
		lastKey := arg.Have(
			"in particular the key of round n",
			"∀b y:num. «old»(b, rem(y, 2 ^ (7177 * w * n)), n) = «old»(b, y, n)",
			By(keepKey.At(n), nat_order.LessEqRefl))
		perRound := arg.Have(
			"below n, a round of the residue is that round of the label",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < n"},
				Conclusion: "port_round_test(Q, " +
					"    w, " +
					"    a, " +
					"    «old»(a, rem(x, 2 ^ (7177 * w * n)), k), " +
					"    «record»(rem(x, 2 ^ (7177 * w * n)), k), " +
					"    P, " +
					"    N, " +
					"    λi:num. «old»(N(i), rem(Z(i), 2 ^ (7177 * w * n)), k), " +
					"    λi:num. «record»(rem(Z(i), 2 ^ (7177 * w * n)), k)) ⇔ " +
					"port_round_test(Q, " +
					"    w, " +
					"    a, " +
					"    «old»(a, x, k), " +
					"    «record»(x, k), " +
					"    P, " +
					"    N, " +
					"    λi:num. «old»(N(i), Z(i), k), " +
					"    λi:num. «record»(Z(i), k))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				below := b.Assume()
				records := b.Have(
					"record k of a residue",
					"∀y:num. «record»(rem(y, 2 ^ (7177 * w * n)), k) = «record»(y, k)",
					By(below, keepRecord.At(k)))
				keys := b.Have(
					"and the key it is checked at",
					"∀b y:num. «old»(b, rem(y, 2 ^ (7177 * w * n)), k) = «old»(b, y, k)",
					ByArith(below, keepKey.At(k)))
				b.Show(
					"both sides read the same fields",
					Simp(Fwd(keys), Fwd(records)),
					Basic())
			}))
		arg.Do(Unfold(PortRoundsTestDef), Simp(Fwd(lastKey)))
		arg.Iff()
		arg.Forward(
			"n + 1 rounds of the label give n rounds of the residue and round n",
			func(b *Argument, all Fact) {
				b.Show(
					"each round below n reads the residue, and round n is among the n + 1",
					SplitConj(
						Case(
							"the rounds below n",
							Derive(func(c *Argument) {
								k := c.FixAs[Nat]("k")
								below := c.Assume()
								c.Show(
									"round k of the label",
									ByArith(below, all.At(k), perRound.At(k)))
							})),
						Case(
							"round n",
							ByArith(all.At(n)))))
			})
		arg.Backward(
			"n rounds of the residue and round n give n + 1 rounds of the label",
			func(b *Argument, both Fact) {
				parts := b.Conjuncts(
					both,
					"the residue passes n rounds",
					"record n passes round n")
				k := b.FixAs[Nat]("k")
				upto := b.Assume()
				b.Cases(b.TermAs[Bool]("k < n"))
				b.When(
					"a round of the residue",
					func(c *Argument, below Fact) {
						c.Show(
							"read on the label",
							By(below, parts[0].At(k), perRound.At(k)))
					})
				b.Otherwise(
					"round n itself",
					func(c *Argument, last Fact) {
						c.Show(
							"k is n",
							ByArith(last, upto, parts[1]))
					})
			})
	}),
})}

// PortRoundsChecksSplit — a labeling passes n + 1 quantile rounds exactly when
// its labels fit n + 1 records and vanish off V, its residues mod 2^(7177wn)
// pass n rounds, and at every vertex its records n pass one round at the keys
// the residues give: PortRoundsSplit at every vertex, the padding behind the
// ports reading 0 in every field.
var PortRoundsChecksSplit = portRoundsChecksSplitThm{family.Add(registry.ProofEntry{
	Name: "PortRoundsChecksSplit",
	Key:  "prop_c55651ad42f28084",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p z:(num → num). ∀Q w n:num.",
		Conclusion: "port_checks(V, σ, p, 2 ^ (7177 * w * (n + 1)), port_rounds_test(Q, w, n + 1), z) ⇔ " +
			"(∀u:num. u ∈ V ⇒ z(u) < 2 ^ (7177 * w * (n + 1))) ∧ " +
			"(∀u:num. u ∉ V ⇒ z(u) = 0) ∧ " +
			"port_checks(V, " +
			"    σ, " +
			"    p, " +
			"    2 ^ (7177 * w * n), " +
			"    port_rounds_test(Q, w, n), " +
			"    λu:num. rem(z(u), 2 ^ (7177 * w * n))) ∧ " +
			"(∀u:num. " +
			"    u ∈ V ⇒ " +
			"    «round check»(λv:num. «old»(p(v), rem(z(v), 2 ^ (7177 * w * n)), n), " +
			"        λv:num. «record»(z(v), n), " +
			"        u))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, z *Arrow[Nat, Nat],
		Q, w, n *Expr[Nat],
	) {
		padKeys := a.Have(
			"behind the padding the key of a residue is 0",
			"∀u i:num. "+
				"    «old»(«port labels»(p, u, i), rem(«port labels»(z, u, i), 2 ^ (7177 * w * n)), n) = "+
				"    COND(i < 4, «old»(p(«far»(u, i)), rem(z(«far»(u, i)), 2 ^ (7177 * w * n)), n), 0)",
			By(
				nat_div_mod.ZeroMod.At(a.TermAs[Nat]("2 ^ (7177 * w * n)")),
				nat_div_mod.ZeroDigit.At(a.TermAs[Nat]("2 ^ (7177 * w)"), a.TermAs[Nat]("n - 1")),
				nat_div_mod.ZeroDigit.At(a.TermAs[Nat]("2 ^ w"), a.TermAs[Nat]("8"))))
		padRecords := a.Have(
			"so is a record",
			"∀u i:num. «record»(«port labels»(z, u, i), n) = COND(i < 4, «record»(z(«far»(u, i)), n), 0)",
			By(nat_div_mod.ZeroDigit.At(a.TermAs[Nat]("2 ^ (7177 * w)"), n)))
		padResidues := a.Have(
			"and a residue",
			"∀u i:num. "+
				"    rem(«port labels»(z, u, i), 2 ^ (7177 * w * n)) = "+
				"    COND(i < 4, rem(z(«far»(u, i)), 2 ^ (7177 * w * n)), 0)",
			By(nat_div_mod.ZeroMod))
		perVertex := a.Have(
			"at each vertex, n + 1 rounds are n rounds of the residues and round n",
			"∀u:num. "+
				"    port_rounds_test(Q, "+
				"        w, "+
				"        n + 1, "+
				"        p(u), "+
				"        z(u), "+
				"        λi:num. COND(i < 4, snd(σ((u, i))), 0), "+
				"        λi:num. «port labels»(p, u, i), "+
				"        λi:num. «port labels»(z, u, i)) ⇔ "+
				"    port_rounds_test(Q, "+
				"        w, "+
				"        n, "+
				"        p(u), "+
				"        rem(z(u), 2 ^ (7177 * w * n)), "+
				"        λi:num. COND(i < 4, snd(σ((u, i))), 0), "+
				"        λi:num. «port labels»(p, u, i), "+
				"        λi:num. COND(i < 4, rem(z(«far»(u, i)), 2 ^ (7177 * w * n)), 0)) ∧ "+
				"    «round check»(λv:num. «old»(p(v), rem(z(v), 2 ^ (7177 * w * n)), n), "+
				"        λv:num. «record»(z(v), n), "+
				"        u)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("u")
				b.Show(
					"split the label, and read the padding",
					Simp(Fwd(PortRoundsSplit)),
					Simp(Fwd(padKeys), Fwd(padRecords), Fwd(padResidues)),
					Basic())
			}))
		modulus := a.TermAs[Nat]("2 ^ (7177 * w * n)")
		residues := a.Have(
			"a residue lies below its modulus",
			"∀u:num. rem(z(u), 2 ^ (7177 * w * n)) < 2 ^ (7177 * w * n)",
			a.ForEach(func(u *Expr[Nat]) Action {
				return By(
					nat_div_mod.Division.At(z.Apply(u), modulus),
					nat_arith.PowTwoNonzero.At(a.TermAs[Nat]("7177 * w * n")))
			}))
		a.Do(Unfold(port_tree_label.PortChecksDef), Simp(
			Fwd(certified_separator.LabelAlphabet),
			Fwd(perVertex),
			Fwd(residues)))
		a.Iff()
		a.Forward(
			"a labeling passing n + 1 rounds splits",
			func(b *Argument, passes Fact) {
				vanish := b.Have(
					"off V z vanishes, and so do its residues",
					"∀u:num. u ∉ V ⇒ rem(z(u), 2 ^ (7177 * w * n)) = 0",
					By(passes, nat_div_mod.ZeroMod))
				b.Show(
					"the residues pass n rounds and the records n round n",
					By(passes, vanish))
			})
		a.Backward(
			"the residues and the records n give n + 1 rounds",
			func(b *Argument, both Fact) {
				b.Show(
					"vertex by vertex, the residues of 0 being 0",
					By(both, nat_div_mod.ZeroMod))
			})
	}),
})}
