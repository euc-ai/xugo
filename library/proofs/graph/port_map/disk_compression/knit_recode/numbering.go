package knit_recode

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// KitNumbering — a finite knit is renumbered: its records Q are listed one-to-one by the
// numbers below card(Q), the numbers, each with the terminal label and the sockets of the record
// it lists, form a knit, and at every input the listing carries the configurations of the
// numbers one-to-one onto the configurations of Q. A finite set is listed by the numbers below its
// size (FiniteEnumeration), and the knit is carried along the listing, its sockets kept
// (KnitTransport).
var KitNumbering = kitNumberingThm{family.Add(registry.ProofEntry{
	Name: "KitNumbering",
	Key:  "prop_2ead84041cce900",
	Reading: "Q holds the records of a knit with n terminals, terminal labels τ (0 for none), bits " +
		"β and sockets κ. ε lists Q, and the number j stands for the record ε(j): its label is τ(ε(j)), " +
		"its bit β(ε(j)) and its socket at the port p is κ(ε(j), p). A configuration at the input y is " +
		"a set of records whose sockets balance, with one root and with the bit y(z) at its terminal z.",
	Build: family.Theorem(Statement{
		Binders: "∀Q:set(A). ∀n:num. ∀τ β:(A → num). ∀κ:(A → num → prod(B, B)).",
		Hypotheses: []string{
			"finite(Q)",
			"disk_knit(Q, n, τ, κ)",
		},
		Conclusion: "∃ε:(num → A). " +
			"    bijective_on(«numbers», Q, ε) ∧ " +
			"    disk_knit(«numbers», n, λj:num. τ(ε(j)), λj:num. λp:num. κ(ε(j), p)) ∧ " +
			"    (∀y:(num → num). " +
			"        bijective_on(«numbered»(ε, y), " +
			"            disk_configurations(Q, n, τ, β, κ, y), " +
			"            λS:set(num). image(ε, S)))",
		Abbrev: Abbrev{
			{Name: "numbers", Text: "{j:num | j < card(Q)}"},
			{Name: "numbered", Text: "λε:(num → A). λy:(num → num). " +
				"    disk_configurations(«numbers», " +
				"        n, " +
				"        λj:num. τ(ε(j)), " +
				"        λj:num. β(ε(j)), " +
				"        λj:num. λp:num. κ(ε(j), p), " +
				"        y)"},
		},
	},
		func(
			a *Argument,
			Q *Expr[Set[A]],
			n *Expr[Nat],
			τ, β *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			finite, knit Fact,
		) {
			numbers := a.TermAs[Set[Nat]]("«numbers»")
			ε, enumeration := a.ObtainAs[Fun[Nat, A]](
				"list Q by the numbers below its size",
				"∃ε:(num → A). "+
					"    (∀i:num. i < card(Q) ⇒ ε(i) ∈ Q) ∧ "+
					"    (∀x:A. x ∈ Q ⇒ ∃i:num. i < card(Q) ∧ ε(i) = x) ∧ "+
					"    injective_on(«numbers», ε)",
				By(finite, num_segment.FiniteEnumeration.At(Q)))
			listing := a.Have(
				"ε lists Q one-to-one",
				"bijective_on(«numbers», Q, ε)",
				Simp(Fwd(functions.BijectiveOnDef)),
				BySets(enumeration))
			kept := a.TermAs[Fun[Prod[B, B], Prod[B, B]]]("λk:prod(B, B). k")
			reversed := a.Have(
				"keeping the sockets keeps their reverses",
				"∀j:A. ∀p:num. j ∈ Q ∧ p < 4 ⇒ pair_swap(κ(j, p)) = pair_swap(κ(j, p))",
				Basic())
			apart := a.Have(
				"and tells them apart",
				"injective_on( "+
					"    {κ(j, p) | j:A, p:num | j ∈ Q ∧ p < 4} ∪ {pair_swap(κ(j, p)) | j:A, p:num | j ∈ Q ∧ p < 4}, "+
					"    λk:prod(B, B). k)",
				By(functions.InjectiveOnDef))
			a.Take(ε)
			a.Show(
				"the listing carries the knit and its configurations (KnitTransport)",
				By(
					listing,
					knit,
					finite,
					reversed,
					apart,
					disk_knit.KnitTransport.At(Q, numbers, n, τ, β, κ, ε, kept)))
		}),
})}
