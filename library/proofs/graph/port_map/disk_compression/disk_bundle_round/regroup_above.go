package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ConfigurationsAbove — the configurations of full records above a configuration of a knit: when
// each of finitely many full records lies over a record of the knit and carries its sockets
// paired with a label, a configuration of full records lies one-to-one over a configuration of
// records, and the configurations of full records over a configuration T are exactly the sets of
// full records that lie one above each record of T and whose sockets balance.
// Matched full sockets lie over matched sockets, their keys being those of the sockets below, so
// the projection carries configurations to configurations, one-to-one (ProjectConfiguration); and
// a balanced set lying one above each record of T has as many roots as T, the projection being
// one-to-one on it, and exposes the bits of T.
var ConfigurationsAbove = configurationsAboveThm{family.Add(registry.ProofEntry{
	Name: "ConfigurationsAbove",
	Key:  "prop_78351becdc89798a",
	Reading: "R holds the records of a knit of n terminals with terminal labels t (0 " +
		"for none), bits β and sockets κ, read at the input y. F holds the full records: " +
		"the full record j lies over the record π(j), whose terminal label and bit it has, " +
		"and carries at the port p the label ℓ(j, p) and the socket of π(j) labelled by it. " +
		"The lifts of T are the sets of full records DeckWeight and StubLabelWeight sum over.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t β:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀F:set(E). " +
			"∀π:(E → A). " +
			"∀ℓ:(E → num → num). " +
			"∀y:(num → num).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(F)",
			"image(π, F) ⊆ R",
		},
		Conclusion: "(∀S:set(E). " +
			"    S ∈ «full» ⇒ injective_on(S, π) ∧ image(π, S) ∈ disk_configurations(R, n, t, β, κ, y)) ∧ " +
			"(∀T:set(A). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
			"    {S:set(E) | S ∈ «full» ∧ image(π, S) = T} = disk_lifts(F, π, «sockets», T))",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "λj:E. λp:num. socket_label(κ(π(j), p), ℓ(j, p))"},
			{Name: "full", Text: "disk_configurations(F, n, λj:E. t(π(j)), λj:E. β(π(j)), «sockets», y)"},
		},
	},
		func(
			arg *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t, β *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			F *Expr[Set[E]],
			π *Arrow[E, A],
			ℓ *Arrow2[E, Nat, Nat],
			y *Arrow[Nat, Nat],
			knit, finite, over Fact,
		) {
			matched := arg.Have(
				"matched full sockets lie over matched sockets",
				Statement{
					Binders: "∀j h:E. ∀a b:num.",
					Hypotheses: []string{
						"socket_label(κ(π(j), a), ℓ(j, a)) = pair_swap(socket_label(κ(π(h), b), ℓ(h, b)))",
					},
					Conclusion: "κ(π(j), a) = pair_swap(κ(π(h), b))",
				},
				Derive(func(sub *Argument) {
					sub.FixAs[E]("j")
					sub.FixAs[E]("h")
					sub.FixAs[Nat]("a")
					sub.FixAs[Nat]("b")
					equal := sub.Assume()
					below := sub.TermAs[Prod[B, B]]("κ(π(h), b)")
					sub.Show(
						"the reverse of a labelled socket is the reversed socket with "+
							"its label, and labelled sockets are equal with their sockets",
						By(
							equal,
							At(disk_knit.SocketLabelSwap, below, sub.TermAs[Nat]("ℓ(h, b)")),
							At(
								disk_knit.SocketLabelEq,
								sub.TermAs[Prod[B, B]]("κ(π(j), a)"),
								sub.TermAs[Prod[B, B]]("pair_swap(κ(π(h), b))"),
								sub.TermAs[Nat]("ℓ(j, a)"),
								sub.TermAs[Nat]("ℓ(h, b)"))))
				}))
			projection := arg.Have(
				"the projection carries the full records into the records with their "+
					"terminal labels and bits, and matched full sockets to matched sockets",
				"knit_projection(F, λj:E. t(π(j)), λj:E. β(π(j)), «sockets», R, t, β, κ, π)",
				Unfold(disk_knit.KnitProjectionDef),
				By(over, matched))
			projects := arg.Have(
				"a configuration of full records lies one-to-one over a configuration of records",
				"∀S:set(E). S ∈ «full» ⇒ injective_on(S, π) ∧ image(π, S) ∈ disk_configurations(R, n, t, β, κ, y)",
				Derive(func(sub *Argument) {
					S := sub.FixAs[Set[E]]("S")
					configured := sub.Assume()
					sub.Show(
						"the projection keeps terminal labels and bits and carries matched sockets to matched sockets",
						By(
							knit,
							finite,
							projection,
							configured,
							At(
								disk_knit.ProjectConfiguration,
								F,
								n,
								sub.TermAs[Fun[E, Nat]]("λj:E. t(π(j))"),
								sub.TermAs[Fun[E, Nat]]("λj:E. β(π(j))"),
								sub.TermAs[Fun2[E, Nat, Prod[Prod[B, Nat], Prod[B, Nat]]]]("«sockets»"),
								R,
								t,
								β,
								κ,
								π,
								y,
								S)))
				}))
			fibres := arg.Have(
				"the configurations of full records over a configuration T are its lifts",
				Statement{
					Binders: "∀T:set(A).",
					Hypotheses: []string{
						"T ∈ disk_configurations(R, n, t, β, κ, y)",
					},
					Conclusion: "{S:set(E) | S ∈ «full» ∧ image(π, S) = T} = disk_lifts(F, π, «sockets», T)",
				},
				Derive(func(sub *Argument) {
					sub.FixAs[Set[A]]("T")
					configured := sub.Conjuncts(
						sub.Assume(),
						"T takes records of R",
						"its sockets balance",
						"it has one root",
						"and its terminals expose y")
					oneRootBelow, bitsBelow := configured[2], configured[3]
					members := sub.Have(
						"set by set",
						"∀S:set(E). S ∈ «full» ∧ image(π, S) = T ⇔ S ∈ disk_lifts(F, π, «sockets», T)",
						Derive(func(inner *Argument) {
							S := inner.FixAs[Set[E]]("S")
							inner.Iff()
							inner.Forward(
								"the projection is one-to-one on a configuration over T",
								func(fwd *Argument, given Fact) {
									fwd.Show(
										"which takes full records and balances",
										Simp(Fwd(disk_knit.DiskLiftsDef), Fwd(functions.BijectiveOnDef)),
										BySets(given, projects.At(S)))
								})
							inner.Backward(
								"a balanced set lying one above each record of T has the root and the bits of T",
								func(bwd *Argument, lying Fact) {
									parts := bwd.Conjuncts(
										lying,
										"S takes full records",
										"the projection maps it one-to-one onto T",
										"and its sockets balance")
									fullRecords, onto, balanced := parts[0], parts[1], parts[2]
									bijective := bwd.Conjuncts(
										bwd.Unfolded(onto, functions.BijectiveOnDef),
										"the projection is one-to-one on S",
										"and S lies over T")
									oneToOne, liesOver := bijective[0], bijective[1]
									marked := bwd.TermAs[Set[E]]("{j:E | j ∈ S ∧ t(π(j)) = 1}")
									rootsOver := bwd.Have(
										"the roots of S lie over the roots of T",
										"image(π, {j:E | j ∈ S ∧ t(π(j)) = 1}) = {q:A | q ∈ T ∧ t(q) = 1}",
										BySets(liesOver))
									inside := bwd.Have(
										"they are records of S, so full records",
										"{j:E | j ∈ S ∧ t(π(j)) = 1} ⊆ S ∧ {j:E | j ∈ S ∧ t(π(j)) = 1} ⊆ F",
										BySets(fullRecords))
									oneRoot := bwd.Have(
										"the projection is one-to-one on them, so S has the one root of T",
										"card({j:E | j ∈ S ∧ t(π(j)) = 1}) = 1",
										By(
											rootsOver,
											oneRootBelow,
											oneToOne,
											inside,
											finite,
											functions.InjectiveOnSubset.At(π, marked, S),
											finite_set.FiniteSubset.At(marked, F),
											cardinality.CardImageInj.At(π, marked)))
									bits := bwd.Have(
										"a terminal of S lies over a terminal of T, with its bit",
										"∀j:E. ∀z:num. j ∈ S ∧ z < n ∧ t(π(j)) = z + 1 ⇒ β(π(j)) = y(z)",
										BySets(bitsBelow, liesOver))
									bwd.Show(
										"so S is a configuration over T",
										By(fullRecords, balanced, oneRoot, bits, liesOver))
								})
						}))
					sub.Show(
						"so the two sets are one",
						BySets(members))
				}))
			arg.Show(
				"the projection of a configuration, and the configurations over one",
				By(projects, fibres))
		}),
})}
