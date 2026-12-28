package disk_window_connection

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ThreadWire — a new vertex u wired by its port 1 to an open dart p of a port map on V, its table
// the indicator of the labellings below 2^h that repeat port 0 at port 1 and port 2 at port 3,
// carries the label of its port 0 onto p: over an alphabet 2^H with H ≥ h, at labels below 2^h on
// port 0 and below 2^H on ports 2 and 3, the contraction is that of V with p labelled as port 0
// where ports 2 and 3 share a label below 2^h, and 0 otherwise. The wired map sews u alone to V
// (PortContractSewing), u contracts to its table at its four labels (PortContractSingleton), which
// reads 1 exactly at the wire label of port 0 when ports 2 and 3 agree below 2^h, and the sum over
// the wire label is its term there (int_sum.Delta).
var ThreadWire = threadWireThm{family.Add(registry.ProofEntry{
	Name: "ThreadWire",
	Key:  "prop_6b62d4b8486bdcc2",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀u:num. " +
			"∀p:prod(num, num). " +
			"∀h H:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"u ∉ V",
			"p ∈ port_open(V, σ)",
			"h ≤ H",
			"x((u, 0)) < 2 ^ h",
			"x((u, 2)) < 2 ^ H",
			"x((u, 3)) < 2 ^ H",
		},
		Conclusion: "port_contract({u} ∪ V, «wired map», 2 ^ H, «threaded tables», x) = " +
			"COND(x((u, 2)) = x((u, 3)) ∧ x((u, 2)) < 2 ^ h, " +
			"    port_contract(V, σ, 2 ^ H, f, λe:prod(num, num). COND(e = p, x((u, 0)), x(e))), " +
			"    0)",
		Abbrev: Abbrev{
			{Name: "wired map", Text: "λe:prod(num, num). " +
				"    COND(e = (u, 1), p, COND(e = p, (u, 1), COND(fst(e) ∈ {u}, e, σ(e))))"},
			{Name: "threaded tables", Text: "λv:num. λz:(num → num). " +
				"    COND(v = u, " +
				"        COND((∀i:num. i < 4 ⇒ z(i) < 2 ^ h) ∧ z(0) = z(1) ∧ z(2) = z(3), " +
				"            int_of_num(1), " +
				"            int_of_num(0)), " +
				"        f(v, z))"},
			{Name: "wire labels", Text: "λk:num. λe:prod(num, num). COND(e ∈ {(u, 1), p}, k, x(e))"},
			{Name: "passed", Text: "λk:num. " +
				"    COND(x((u, 2)) = x((u, 3)) ∧ x((u, 2)) < 2 ^ h, " +
				"        port_contract(V, σ, 2 ^ H, f, λe:prod(num, num). COND(e = p, k, x(e))), " +
				"        int_of_num(0))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		u *Expr[Nat],
		p *Expr[portDart],
		h, H *Expr[Nat],
		f *Arrow2[Nat, Fun[Nat, Nat], Int],
		x *Arrow[portDart, Nat],
		mapped, fresh, open, wider, port0Below, port2Below, port3Below Fact,
	) {
		num := func(arg *Argument, text string) *Expr[Nat] { return arg.TermAs[Nat](text) }
		vertex := a.TermAs[Set[Nat]]("{u}")
		identity := a.TermAs[Fun[portDart, portDart]]("λe:prod(num, num). e")
		tables := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«threaded tables»")
		alphabet := a.TermAs[Nat]("2 ^ H")
		letters := a.TermAs[Set[Nat]]("{k:num | k < 2 ^ H}")
		sewing := a.Have(
			"the wired map sews u to V at port 1 and p, so its contraction "+
				"sums, over the label k of the wire, the one at u times the one on V",
			"port_contract({u} ∪ V, «wired map», 2 ^ H, «threaded tables», x) = "+
				"Σ_{k<2 ^ H} port_contract({u}, λe:prod(num, num). e, 2 ^ H, «threaded tables», «wire labels»(k)) * "+
				"port_contract(V, σ, 2 ^ H, «threaded tables», «wire labels»(k))",
			Derive(func(b *Argument) {
				alone := b.Have(
					"u alone carries the identity port map",
					"port_map_on({u}, λe:prod(num, num). e)",
					By(disk_value.OneVertexDisk.At(u, num(b, "4"))))
				apartFromV := b.Have(
					"and does not meet V",
					"disjoint({u}, V)",
					BySets(fresh))
				port1Dart := b.Have(
					"port 1 of u is a dart of u",
					"(u, 1) ∈ port_darts({u})",
					ByArith(port_map.PortDartAt.At(vertex, u, num(b, "1")), set_basic.InSing))
				portOpen := b.Have(
					"which the identity map leaves open",
					"(u, 1) ∈ port_open({u}, λe:prod(num, num). e)",
					BySets(port1Dart, port_map.PortOpenDef.At(vertex, identity)))
				b.Show(
					"two port maps sewn at one pair of open darts",
					By(
						alone,
						mapped,
						apartFromV,
						portOpen,
						open,
						disk_value.PortContractSewing.At(
							vertex, V, identity, σ, b.TermAs[portDart]("(u, 1)"), p, alphabet, tables, x)))
			}))
		pFixed := a.Have(
			"p is a dart of V that σ fixes",
			"p ∈ port_darts(V) ∧ σ(p) = p ∧ fst(p) ∈ V ∧ snd(p) < 4",
			BySets(open, port_map.PortOpenDef.At(V, σ), port_map.PortDartMember.At(V, p)))
		pOffU := a.Have(
			"p is no port of u, which lies off V",
			"∀i:num. ¬(p = (u, i))",
			By(fresh, pFixed, pairs.Fst))
		portsApart := a.Have(
			"ports 0, 2 and 3 of u are not port 1",
			"¬((u, 0) = (u, 1)) ∧ ¬((u, 2) = (u, 1)) ∧ ¬((u, 3) = (u, 1))",
			By(pairs.PairEq))
		onWire := a.Have(
			"so of the ports of u only port 1 lies on the wire",
			"¬((u, 0) ∈ {(u, 1), p}) ∧ "+
				"(u, 1) ∈ {(u, 1), p} ∧ "+
				"¬((u, 2) ∈ {(u, 1), p}) ∧ "+
				"¬((u, 3) ∈ {(u, 1), p})",
			BySets(pOffU, portsApart))
		onV := a.Have(
			"V contracts under the wire labels as under f with the label k at p",
			"∀k:num. "+
				"    port_contract(V, σ, 2 ^ H, «threaded tables», «wire labels»(k)) = "+
				"    port_contract(V, σ, 2 ^ H, f, λe:prod(num, num). COND(e = p, k, x(e)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				wire := b.TermAs[Fun[portDart, Nat]]("«wire labels»(k)")
				tablesOnV := b.Have(
					"on V the threaded tables are f",
					"∀v:num. ∀w:(num → num). v ∈ V ⇒ «threaded tables»(v, w) = f(v, w)",
					By(fresh))
				offWire := b.Have(
					"an open dart of V is not port 1 of u",
					"∀e:prod(num, num). e ∈ port_open(V, σ) ⇒ ¬(e = (u, 1))",
					BySets(fresh, port_map.PortOpenDef.At(V, σ), port_map.PortDartAt.At(V, u, num(b, "1"))))
				openLabels := b.Have(
					"so at the open darts of V the wire labels put k on p alone",
					"∀e:prod(num, num). e ∈ port_open(V, σ) ⇒ «wire labels»(k, e) = COND(e = p, k, x(e))",
					BySets(offWire))
				b.Show(
					"a contraction reads its tables on V and its labels at the open darts",
					By(
						tablesOnV,
						openLabels,
						At(disk_value.PortContractOpenCongruence, V, σ, alphabet, tables, f, wire),
						disk_value.PortContractOpenLabels.At(
							V,
							σ,
							alphabet,
							f,
							wire,
							b.TermAs[Fun[portDart, Nat]]("λe:prod(num, num). COND(e = p, k, x(e))"))))
			}))
		below := a.Have(
			"the label at port 0 lies below 2^H",
			"x((u, 0)) < 2 ^ H",
			ByArith(wider, port0Below, nat_order.LessEqPow.At(num(a, "2"), h, H)))
		atU := a.Have(
			"u contracts to 1 where the wire carries the label of port "+
				"0 and ports 2 and 3 share a label below 2^h, to 0 otherwise",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < 2 ^ H"},
				Conclusion: "port_contract({u}, " +
					"    λe:prod(num, num). e, " +
					"    2 ^ H, " +
					"    «threaded tables», " +
					"    «wire labels»(k)) = " +
					"COND(k = x((u, 0)) ∧ x((u, 2)) = x((u, 3)) ∧ x((u, 2)) < 2 ^ h, int_of_num(1), int_of_num(0))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				small := b.Assume()
				ports := b.Have(
					"u has four ports",
					"∀i:num. i < 4 ⇒ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3",
					ByArith())
				fourPorts := b.Have(
					"so a dart of u is one of its four ports",
					"∀e:prod(num, num). e ∈ port_darts({u}) ⇒ e = (u, 0) ∨ e = (u, 1) ∨ e = (u, 2) ∨ e = (u, 3)",
					Derive(func(c *Argument) {
						e := c.FixAs[portDart]("e")
						isDart := c.Assume()
						c.Show(
							"its vertex is u and its port lies below 4",
							By(
								isDart,
								ports.At(c.TermAs[Nat]("snd(e)")),
								port_map.PortDartMember.At(vertex, e),
								set_basic.InSing,
								pairs.PairEta.At(e)))
					}))
				atPorts := b.Have(
					"the wire labels put k on port 1 and leave x on ports 0, 2 and 3",
					"«wire labels»(k, (u, 0)) = x((u, 0)) ∧ "+
						"«wire labels»(k, (u, 1)) = k ∧ "+
						"«wire labels»(k, (u, 2)) = x((u, 2)) ∧ "+
						"«wire labels»(k, (u, 3)) = x((u, 3))",
					By(onWire))
				bounded := b.Have(
					"so every port of u carries a label below 2^H",
					"∀e:prod(num, num). e ∈ port_darts({u}) ⇒ «wire labels»(k, e) < 2 ^ H",
					Derive(func(c *Argument) {
						e := c.FixAs[portDart]("e")
						isDart := c.Assume()
						c.Show(
							"port 1 carries k, the other three the labels x puts below 2^H",
							By(isDart, fourPorts.At(e), atPorts, small, below, port2Below, port3Below))
					}))
				_, rowDef := b.LetAs[Fun[Nat, Nat]](
					"w",
					"λi:num. COND(i < 4, «wire labels»(k, (u, i)), 0)")
				table := b.Have(
					"so u contracts to its table at the row w of its four labels",
					"port_contract({u}, λe:prod(num, num). e, 2 ^ H, «threaded tables», «wire labels»(k)) = "+
						"«threaded tables»(u, w)",
					By(
						bounded,
						rowDef,
						disk_value.PortContractSingleton.At(
							u,
							alphabet,
							tables,
							b.TermAs[Fun[portDart, Nat]]("«wire labels»(k)"))))
				rowValues := b.Have(
					"the row reads x at ports 0, 2 and 3 and k at port 1",
					"w(0) = x((u, 0)) ∧ w(1) = k ∧ w(2) = x((u, 2)) ∧ w(3) = x((u, 3))",
					ByArith(rowDef, onWire))
				b.Cases(b.TermAs[Bool]("k = x((u, 0)) ∧ x((u, 2)) = x((u, 3)) ∧ x((u, 2)) < 2 ^ h"))
				b.When(
					"there the row repeats port 0 at port 1 and port 2 at port 3 below 2^h",
					func(c *Argument, passes Fact) {
						rowBelow := c.Have(
							"the row lies below 2^h",
							"∀i:num. i < 4 ⇒ w(i) < 2 ^ h",
							By(ports, rowValues, passes, port0Below))
						c.Show(
							"so the table at u reads 1",
							By(table, rowValues, rowBelow, passes))
					})
				b.Otherwise(
					"anywhere else the row fails the condition of the indicator",
					func(c *Argument, fails Fact) {
						portTwo := c.Have(
							"2 is a port index",
							"2 < 4",
							ByArith())
						misread := c.Have(
							"the row does not repeat both pairs below 2^h: port 2 would carry a label below 2^h",
							"¬((∀i:num. i < 4 ⇒ w(i) < 2 ^ h) ∧ w(0) = w(1) ∧ w(2) = w(3))",
							By(rowValues, fails, portTwo))
						c.Show(
							"so the table at u reads 0",
							By(table, misread, fails))
					})
			}))
		term := a.Have(
			"each term is the contraction of V where the wire carries the label of port 0, and 0 elsewhere",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < 2 ^ H"},
				Conclusion: "port_contract({u}, " +
					"    λe:prod(num, num). e, " +
					"    2 ^ H, " +
					"    «threaded tables», " +
					"    «wire labels»(k)) * " +
					"port_contract(V, σ, 2 ^ H, «threaded tables», «wire labels»(k)) = " +
					"COND(k = x((u, 0)), «passed»(k), int_of_num(0))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				small := b.Assume()
				b.Show(
					"the indicator at u times the contraction on V",
					ByArith(small, atU.At(k), onV.At(k)))
			}))
		a.Show(
			"so the sum over the wire label is its term at the label of port 0",
			By(
				sewing,
				term,
				below,
				int_sum.Congruence.At(
					letters,
					a.TermAs[Fun[Nat, Int]](
						"λk:num. "+
							"    port_contract({u}, λe:prod(num, num). e, 2 ^ H, «threaded tables», «wire labels»(k)) * "+
							"    port_contract(V, σ, 2 ^ H, «threaded tables», «wire labels»(k))"),
					a.TermAs[Fun[Nat, Int]]("λk:num. COND(k = x((u, 0)), «passed»(k), int_of_num(0))")),
				int_sum.Delta.At(
					letters, a.TermAs[Fun[Nat, Int]]("«passed»"), x.Apply(a.TermAs[portDart]("(u, 0)")))))
	}),
})}
