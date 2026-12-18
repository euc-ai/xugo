package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// LocalNames — with distinct names below M there is a radius-one test over an
// alphabet of (M + 2)²⁰ letters that exactly one labeling passes, and the
// passing labeling reads off at every vertex the size of its component. The
// test is the spanning-tree test in base (M + 2)⁴, read off by the lowest
// digit: a passing labeling exists, recording the component sizes, and any
// two passing labelings are equal.
var LocalNames = localNamesThm{family.Add(registry.ProofEntry{
	Name: "LocalNames",
	Key:  "prop_4f374c4ab532a389",
	Reading: "With distinct vertex names below M, a radius-one check over an " +
		"alphabet of (M + 2)²⁰ letters is passed by exactly one labeling, and one " +
		"fixed function reads the size of each vertex's component off its label.",
	Build: family.Theorem(Statement{
		Binders: "∀M:num.",
		Hypotheses: []string{
			"0 < M",
		},
		Conclusion: "∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∃r:(num → num). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"    port_map_on(V, σ) ∧ port_names(V, M, p) ⇒ " +
			"    (∃!z:(num → num). port_checks(V, σ, p, (M + 2) ^ 20, t, z)) ∧ " +
			"    (∀z:(num → num). " +
			"        port_checks(V, σ, p, (M + 2) ^ 20, t, z) ⇒ " +
			"        ∀u:num. " +
			"            u ∈ V ⇒ r(z(u)) = card({v:num | v ∈ V ∧ graph_reachable(V, port_simple(σ), u, v)}))",
	}, func(a *Argument, M *Expr[Nat], positive Fact) {
		a.Take(a.Term("port_tree_test((M + 2) ^ 4)"))
		a.Take(a.Term("λy:num. rem(y, (M + 2) ^ 4)"))
		V := a.FixAs[Set[Nat]]("V")
		σ := a.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
		p := a.FixAs[Fun[Nat, Nat]]("p")
		given := a.Conjuncts(
			a.Assume(),
			"σ is a four-port map on V",
			"the names are distinct and below M")
		z, labels := a.ObtainAs[Fun[Nat, Nat]](
			"take a labeling that passes the tree checks and records the component sizes",
			"∃z:(num → num). "+
				"    port_checks(V, σ, p, (M + 2) ^ 20, port_tree_test((M + 2) ^ 4), z) ∧ "+
				"    (∀u:num. "+
				"        u ∈ V ⇒ "+
				"        rem(z(u), (M + 2) ^ 4) = "+
				"        card({v:num | v ∈ V ∧ graph_reachable(V, port_simple(σ), u, v)}))",
			By(positive, given[0], given[1], TreeLabelsExist.At(M, V, σ, p)))
		base := a.Have(
			"the base is positive",
			"0 < (M + 2) ^ 4",
			ByArith())
		unique := a.Have(
			"every labeling that passes is z",
			"∀y:(num → num). port_checks(V, σ, p, (M + 2) ^ 20, port_tree_test((M + 2) ^ 4), y) ⇒ y = z",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]("y")
				passes := b.Assume()
				b.Show(
					"two passing labelings are equal",
					By(
						passes,
						labels,
						given[0],
						base,
						TreeLabelsUnique.At(
							V,
							σ,
							p,
							b.TermAs[Nat]("(M + 2) ^ 20"),
							b.TermAs[Nat]("(M + 2) ^ 4"),
							y,
							z)))
			}))
		a.Do(SplitConj(
			Case(
				"z passes, and it is the only labeling that does",
				Witness(z),
				By(labels, unique)),
			Case(
				"a passing labeling is z, whose lowest digit is the component size",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Nat]]("y")
					passes := b.Assume()
					b.Show(
						"read the component sizes off z",
						By(passes, labels, unique.At(y)))
				}))))
	}),
})}
