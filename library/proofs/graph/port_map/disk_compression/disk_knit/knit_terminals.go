package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// KnitTerminals — in a knit, a multiplicity on its finite set of records whose sockets balance,
// counted with multiplicity, and which has exactly one root carries each terminal i < n on exactly
// one copy. The multiplicity is the record count of a balanced assembly with one root
// (RecordCopiesBalanced), so a port map realizes its sockets (SocketPortMap) and the knit makes it
// a disk whose terminal i sits at port 0 of one vertex, the only vertex carrying it; counted record
// by record (RecordVertexCount), the copies of the records at terminal i are that one vertex.
var KnitTerminals = knitTerminalsThm{family.Add(registry.ProofEntry{
	Name: "KnitTerminals",
	Key:  "prop_78d6b3c72f04775a",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). ∀n:num. ∀t:(A → num). ∀κ:(A → num → prod(B, B)). ∀m:(A → num). ∀i:num.",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"disk_balanced(R, κ, m)",
			"Σ_{i∈{r:A | r ∈ R ∧ t(r) = 1}} m(i) = 1",
			"i < n",
		},
		Conclusion: "Σ_{j∈{r:A | r ∈ R ∧ t(r) = i + 1}} m(j) = 1",
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			m *Arrow[A, Nat],
			i *Expr[Nat],
			knit, finite, balanced, rooted, below Fact,
		) {
			V, f, assembled := a.Unpack2As[Set[Nat], Fun[Nat, A]](
				GroupPremises(finite, balanced, rooted, At(RecordCopiesBalanced, R, t, κ, m)), "V", "f")
			assembly := a.Conjuncts(
				assembled,
				"V is finite",
				"and not empty",
				"its vertices carry records of R",
				"each record has as many copies as m gives it",
				"its sockets balance at the darts",
				"and it has exactly one root")
			finiteV, nonempty, records, copies := assembly[0], assembly[1], assembly[2], assembly[3]
			balancedDarts, oneRoot := assembly[4], assembly[5]
			atMostOne := a.Have(
				"in particular at most one root",
				"card({v:num | v ∈ V ∧ t(f(v)) = 1}) ≤ 1",
				ByArith(oneRoot))
			σ, realized := a.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"the balanced sockets are realized by a port map σ",
				"∃σ:(prod(num, num) → prod(num, num)). port_map_on(V, σ) ∧ sockets_joined(V, σ, f, κ)",
				By(
					finiteV,
					balancedDarts,
					pairs.PairSwapSwap,
					At(
						SocketPortMap,
						V,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[B, B]]]("λd:prod(num, num). κ(f(fst(d)), snd(d))"),
						a.TermAs[Fun[Prod[B, B], Prod[B, B]]]("λk:prod(B, B). pair_swap(k)")),
					SocketsJoinedDef))
			matched := a.Conjuncts(
				realized,
				"σ is a port map on V",
				"it joins the sockets")
			onσ := a.Have(
				"so the records on σ are an assembly of the knit",
				"knit_assembly(R, t, κ, V, f, σ)",
				By(finiteV, nonempty, records, matched[0], matched[1], atMostOne, KnitAssemblyDef))
			panel := a.Have(
				"which the knit makes a panel, its terminals at the ports 0 of the vertices that carry them",
				"port_panel(V, σ, n, λv:num. t(f(v)))",
				By(a.Unfolded(knit, DiskKnitDef).At(V, f, σ), onσ, KnitDiskDef))
			_, placed := a.UnpackAs[Fun[Nat, Prod[Nat, Nat]]](
				a.Unfolded(panel, panel_certificate.PortPanelDef), "b")
			terminal := a.Conjuncts(
				a.Simplified(placed, Fwd(panel_certificate.PortMarkedDef)),
				"each terminal sits at a vertex",
				"that vertex carries it",
				"at port 0",
				"every vertex carrying a terminal is where one sits",
				"the assembly is a patch",
				"and a disk")
			only := a.Have(
				"the vertices carrying terminal i are the one where it sits",
				"∀v:num. v ∈ V ∧ t(f(v)) = i + 1 ⇒ v = fst(b(i))",
				Derive(func(c *Argument) {
					v := c.FixAs[Nat]("v")
					carrying := c.Assume()
					some := c.Have(
						"v carries a terminal",
						"¬(t(f(v)) = 0)",
						ByArith(carrying))
					h, sits := c.UnpackAs[Nat](GroupPremises(carrying, some, terminal[3].At(v)), "h")
					label := c.Have(
						"the terminal sitting at v is h",
						"t(f(v)) = h + 1",
						By(sits, GroupPremises(sits, terminal[1].At(h)), pairs.Fst))
					same := c.Have(
						"so h is i",
						"h = i",
						ByArith(label, carrying))
					c.Show(
						"and v is where terminal i sits",
						By(same, sits, pairs.Fst))
				}))
			carriers := a.Have(
				"so the vertices carrying terminal i are that one vertex",
				"{v:num | v ∈ V ∧ t(f(v)) = i + 1} = {fst(b(i))}",
				BySets(only, GroupPremises(below, terminal[0].At(i)), GroupPremises(below, terminal[1].At(i))))
			single := a.Have(
				"exactly one vertex carries terminal i",
				"card({v:num | v ∈ V ∧ t(f(v)) = i + 1}) = 1",
				By(carriers, cardinality.CardSing))
			a.Show(
				"count the copies of terminal i record by record",
				By(
					single,
					finiteV,
					records,
					copies,
					At(RecordVertexCount, V, R, f, m, a.TermAs[Fun[A, Bool]]("λr:A. t(r) = i + 1"))))
		}),
})}
