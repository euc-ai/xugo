package disk_window_connection

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ThreadHook — a new vertex u with the table of ThreadWire, wired by its port 1 to an open dart p
// of a port map on V and hooked by its port 2 onto another open dart q, carries the label of its
// port 0 onto p and the label of its port 3 onto q: over an alphabet 2^H with H ≥ h, at a label
// below 2^h on port 0 and one below 2^H on port 3, the contraction is that of V with p and q so
// labelled where the label of port 3 lies below 2^h, and 0 otherwise. Sewing port 2 to q sums the
// wired contractions over the label k of the hook (PortContractPairSewing); each is the
// contraction of V with p labelled as port 0 and q labelled k where k is the label of port 3 below
// 2^h, and 0 elsewhere (ThreadWire), so the sum is its term at the label of port 3
// (int_sum.Delta).
var ThreadHook = threadHookThm{family.Add(registry.ProofEntry{
	Name: "ThreadHook",
	Key:  "prop_cdc56e896d380d1d",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀u:num. " +
			"∀p q:prod(num, num). " +
			"∀h H:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"u ∉ V",
			"p ∈ port_open(V, σ)",
			"q ∈ port_open(V, σ)",
			"p ≠ q",
			"h ≤ H",
			"x((u, 0)) < 2 ^ h",
			"x((u, 3)) < 2 ^ H",
		},
		Conclusion: "port_contract({u} ∪ V, «hooked map», 2 ^ H, «threaded tables», x) = " +
			"COND(x((u, 3)) < 2 ^ h, " +
			"    port_contract(V, " +
			"        σ, " +
			"        2 ^ H, " +
			"        f, " +
			"        λe:prod(num, num). COND(e = p, x((u, 0)), COND(e = q, x((u, 3)), x(e)))), " +
			"    0)",
		Abbrev: Abbrev{
			{Name: "wired map", Text: "λe:prod(num, num). " +
				"    COND(e = (u, 1), p, COND(e = p, (u, 1), COND(fst(e) ∈ {u}, e, σ(e))))"},
			{Name: "hooked map", Text: "λe:prod(num, num). " +
				"    COND(e = (u, 2), q, COND(e = q, (u, 2), «wired map»(e)))"},
			{Name: "threaded tables", Text: "λv:num. λz:(num → num). " +
				"    COND(v = u, " +
				"        COND((∀i:num. i < 4 ⇒ z(i) < 2 ^ h) ∧ z(0) = z(1) ∧ z(2) = z(3), " +
				"            int_of_num(1), " +
				"            int_of_num(0)), " +
				"        f(v, z))"},
			{Name: "hook labels", Text: "λk:num. λe:prod(num, num). COND(e ∈ {(u, 2), q}, k, x(e))"},
			{Name: "carried", Text: "λk:num. " +
				"    COND(x((u, 3)) < 2 ^ h, " +
				"        port_contract(V, " +
				"            σ, " +
				"            2 ^ H, " +
				"            f, " +
				"            λe:prod(num, num). COND(e = p, x((u, 0)), COND(e = q, k, x(e)))), " +
				"        int_of_num(0))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		u *Expr[Nat],
		p, q *Expr[portDart],
		h, H *Expr[Nat],
		f *Arrow2[Nat, Fun[Nat, Nat], Int],
		x *Arrow[portDart, Nat],
		mapped, fresh, pOpen, qOpen, distinct, wider, port0Below, port3Below Fact,
	) {
		num := func(arg *Argument, text string) *Expr[Nat] { return arg.TermAs[Nat](text) }
		vertex := a.TermAs[Set[Nat]]("{u}")
		united := a.TermAs[Set[Nat]]("{u} ∪ V")
		identity := a.TermAs[Fun[portDart, portDart]]("λe:prod(num, num). e")
		wired := a.TermAs[Fun[portDart, portDart]]("«wired map»")
		tables := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«threaded tables»")
		alphabet := a.TermAs[Nat]("2 ^ H")
		letters := a.TermAs[Set[Nat]]("{k:num | k < 2 ^ H}")
		// The wired map is a port map on {u} ∪ V in which port 2 of u and q are open.
		alone := a.Have(
			"u alone carries the identity port map",
			"port_map_on({u}, λe:prod(num, num). e)",
			By(disk_value.OneVertexDisk.At(u, num(a, "4"))))
		portsOfU := a.Have(
			"ports 1 and 2 of u are darts of u, and port 2 one of {u} ∪ V",
			"(u, 1) ∈ port_darts({u}) ∧ (u, 2) ∈ port_darts({u}) ∧ (u, 2) ∈ port_darts({u} ∪ V)",
			ByArith(
				port_map.PortDartAt.At(vertex, u, num(a, "1")),
				port_map.PortDartAt.At(vertex, u, num(a, "2")),
				port_map.PortDartAt.At(united, u, num(a, "2")),
				set_basic.InSing,
				set_basic.InUnion))
		portOpen := a.Have(
			"port 1 of u is open in the identity map",
			"(u, 1) ∈ port_open({u}, λe:prod(num, num). e)",
			BySets(portsOfU, port_map.PortOpenDef.At(vertex, identity)))
		apart := a.Have(
			"u does not meet V",
			"{u} ∩ V = ∅",
			BySets(fresh))
		wiredMap := a.Have(
			"so the wired map, u sewn to V at port 1 and p, is a port map on {u} ∪ V",
			"port_map_on({u} ∪ V, «wired map»)",
			By(
				alone,
				mapped,
				apart,
				portOpen,
				pOpen,
				port_map.PortMapJoin.At(vertex, V, identity, σ, a.TermAs[portDart]("(u, 1)"), p)))
		atV := a.Have(
			"p and q are darts at vertices of V, and σ fixes q",
			"p ∈ port_darts(V) ∧ fst(p) ∈ V ∧ q ∈ port_darts(V) ∧ σ(q) = q ∧ fst(q) ∈ V",
			BySets(
				pOpen,
				qOpen,
				port_map.PortOpenDef.At(V, σ),
				port_map.PortDartMember.At(V, p),
				port_map.PortDartMember.At(V, q)))
		offU := a.Have(
			"so neither is a port of u, which lies off V",
			"∀i:num. ¬(p = (u, i)) ∧ ¬(q = (u, i))",
			By(fresh, atV, pairs.Fst))
		portsApart := a.Have(
			"port 2 of u is none of its ports 0, 1 and 3",
			"¬((u, 2) = (u, 1)) ∧ ¬((u, 0) = (u, 2)) ∧ ¬((u, 3) = (u, 2))",
			By(pairs.PairEq))
		sits := a.Have(
			"port 2 sits at u, and q does not",
			"fst((u, 2)) ∈ {u} ∧ ¬(fst(q) ∈ {u})",
			BySets(fresh, atV, pairs.Fst.At(u, num(a, "2"))))
		wiredFixes := a.Have(
			"so the wired map fixes port 2 of u and q",
			"«wired map»((u, 2)) = (u, 2) ∧ «wired map»(q) = q",
			By(sits, portsApart, offU, atV, distinct))
		qDart := a.Have(
			"q is a dart of {u} ∪ V",
			"q ∈ port_darts({u} ∪ V)",
			By(atV, port_map.PortDartMember.At(V, q), port_map.PortDartMember.At(united, q), set_basic.InUnion))
		hookOpen := a.Have(
			"so both are open in the wired map",
			"(u, 2) ∈ port_open({u} ∪ V, «wired map») ∧ q ∈ port_open({u} ∪ V, «wired map»)",
			BySets(wiredFixes, qDart, portsOfU, port_map.PortOpenDef.At(united, wired)))
		hookApart := a.Have(
			"and they are distinct",
			"(u, 2) ≠ q",
			By(offU.At(num(a, "2"))))
		sewing := a.Have(
			"the hooked contraction sums the wired contractions over the label k of the hook",
			"port_contract({u} ∪ V, «hooked map», 2 ^ H, «threaded tables», x) = "+
				"Σ_{k<2 ^ H} port_contract({u} ∪ V, «wired map», 2 ^ H, «threaded tables», «hook labels»(k))",
			By(
				wiredMap,
				hookOpen,
				hookApart,
				At(
					disk_value.PortContractPairSewing,
					united,
					wired,
					a.TermAs[portDart]("(u, 2)"),
					q,
					alphabet,
					tables,
					x)))
		// Each wired contraction carries port 0 onto p, and passes only the hook label of port 3.
		onHook := a.Have(
			"of the ports 0, 2 and 3 of u only port 2 lies on the hook",
			"¬((u, 0) ∈ {(u, 2), q}) ∧ (u, 2) ∈ {(u, 2), q} ∧ ¬((u, 3) ∈ {(u, 2), q})",
			BySets(offU, portsApart))
		offHook := a.Have(
			"an open dart of V is not port 2 of u",
			"∀e:prod(num, num). e ∈ port_open(V, σ) ⇒ ¬(e = (u, 2))",
			BySets(fresh, port_map.PortOpenDef.At(V, σ), port_map.PortDartAt.At(V, u, num(a, "2"))))
		term := a.Have(
			"each wired contraction is that of V where the hook "+
				"carries the label of port 3 below 2^h, and 0 elsewhere",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < 2 ^ H"},
				Conclusion: "port_contract({u} ∪ V, «wired map», 2 ^ H, «threaded tables», «hook labels»(k)) = " +
					"COND(k = x((u, 3)), «carried»(k), int_of_num(0))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				small := b.Assume()
				hook := b.TermAs[Fun[portDart, Nat]]("«hook labels»(k)")
				atPorts := b.Have(
					"the hook labels put k on port 2 and leave x on ports 0 and 3",
					"«hook labels»(k, (u, 0)) = x((u, 0)) ∧ "+
						"«hook labels»(k, (u, 2)) = k ∧ "+
						"«hook labels»(k, (u, 3)) = x((u, 3))",
					By(onHook))
				bounds := b.Have(
					"so they lie below 2^h at port 0 and below 2^H at ports 2 and 3",
					"«hook labels»(k, (u, 0)) < 2 ^ h ∧ "+
						"«hook labels»(k, (u, 2)) < 2 ^ H ∧ "+
						"«hook labels»(k, (u, 3)) < 2 ^ H",
					By(Normalized, port0Below, small, port3Below, atPorts))
				wiredAt := b.Have(
					"the wire carries port 0 onto p where ports 2 and "+
						"3 share a label below 2^h: k is the label of port 3",
					"port_contract({u} ∪ V, «wired map», 2 ^ H, «threaded tables», «hook labels»(k)) = "+
						"COND(k = x((u, 3)) ∧ k < 2 ^ h, "+
						"    port_contract(V, "+
						"        σ, "+
						"        2 ^ H, "+
						"        f, "+
						"        λe:prod(num, num). COND(e = p, x((u, 0)), «hook labels»(k, e))), "+
						"    0)",
					By(mapped, fresh, pOpen, wider, bounds, atPorts, At(ThreadWire, V, σ, u, p, h, H, f, hook)))
				openLabels := b.Have(
					"at the open darts of V the hook labels put k on q alone",
					Statement{
						Binders:    "∀e:prod(num, num).",
						Hypotheses: []string{"e ∈ port_open(V, σ)"},
						Conclusion: "COND(e = p, x((u, 0)), «hook labels»(k, e)) = " +
							"COND(e = p, x((u, 0)), COND(e = q, k, x(e)))",
					},
					BySets(offHook))
				onV := b.Have(
					"so V contracts there with the label k at q",
					"port_contract(V, σ, 2 ^ H, f, λe:prod(num, num). COND(e = p, x((u, 0)), «hook labels»(k, e))) = "+
						"port_contract(V, σ, 2 ^ H, f, λe:prod(num, num). COND(e = p, x((u, 0)), COND(e = q, k, x(e))))",
					By(
						openLabels,
						disk_value.PortContractOpenLabels.At(
							V,
							σ,
							alphabet,
							f,
							b.TermAs[Fun[portDart, Nat]]("λe:prod(num, num). COND(e = p, x((u, 0)), «hook labels»(k, e))"),
							b.TermAs[Fun[portDart, Nat]]("λe:prod(num, num). COND(e = p, x((u, 0)), COND(e = q, k, x(e)))"))))
				b.Show(
					"and where k is the label of port 3 it lies below 2^h exactly when that label does",
					By(wiredAt, onV))
			}))
		a.Show(
			"so the sum over the hook label is its term at the label of port 3",
			By(
				sewing,
				term,
				port3Below,
				int_sum.Congruence.At(
					letters,
					a.TermAs[Fun[Nat, Int]](
						"λk:num. port_contract({u} ∪ V, «wired map», 2 ^ H, «threaded tables», «hook labels»(k))"),
					a.TermAs[Fun[Nat, Int]]("λk:num. COND(k = x((u, 3)), «carried»(k), int_of_num(0))")),
				int_sum.Delta.At(
					letters, a.TermAs[Fun[Nat, Int]]("«carried»"), x.Apply(a.TermAs[portDart]("(u, 3)")))))
	}),
})}
