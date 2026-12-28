package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PortTotalCongruence — the total of two dart functions over a set of vertices reads them on
// the darts of those vertices only: functions that agree there have the same local area at
// every vertex, and so the same total.
var PortTotalCongruence = portTotalCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PortTotalCongruence",
	Key:  "prop_157da33d3990af6d",
	Build: family.Theorem(Statement{
		Binders: "∀W:set(num). ∀f g u v:(prod(num, num) → real).",
		Hypotheses: []string{
			"∀d:prod(num, num). d ∈ port_darts(W) ⇒ f(d) = u(d) ∧ g(d) = v(d)",
		},
		Conclusion: "port_total(W, f, g) = port_total(W, u, v)",
	}, func(a *Argument, W *Expr[Set[Nat]], f, g, u, v *Arrow[dart, Real], agree Fact) {
		local := a.Have(
			"at a vertex of W the four ports carry the same values, so the local areas agree",
			Statement{
				Binders:    "∀w:num.",
				Hypotheses: []string{"w ∈ W"},
				Conclusion: "port_area(4, λi:num. f((w, i)), λi:num. g((w, i))) = " +
					"port_area(4, λi:num. u((w, i)), λi:num. v((w, i)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("w")
				inW := b.Assume()
				b.Show(
					"the ports of w are darts of W",
					By(agree, inW, PortAreaCongruence, PortDartAt))
			}))
		a.Show(
			"the totals add equal local areas",
			By(local, PortTotalDef, real_sum.Congruence))
	}),
})}

// PortTotalParts — a labelling q of finitely many vertices splits the total of two dart
// functions into the total over the vertices whose label lies outside J and, for each label j
// of J, the total over the vertices labelled j: the two sides are disjoint and finite, and the
// local areas of the vertices inside group by their labels.
var PortTotalParts = portTotalPartsThm{family.Add(registry.ProofEntry{
	Name: "PortTotalParts",
	Key:  "prop_cd24a8e5cfa6a1c4",
	Build: family.Theorem(Statement{
		Binders: "∀W:set(num). ∀q:(num → num). ∀J:set(num). ∀f g:(prod(num, num) → real).",
		Hypotheses: []string{
			"finite(W)",
		},
		Conclusion: "port_total(W, f, g) = " +
			"port_total(«outside», f, g) + Σ_{j∈J} port_total(«part»(j), f, g)",
		Abbrev: Abbrev{
			{Name: "outside", Text: "{v:num | v ∈ W ∧ q(v) ∉ J}"},
			{Name: "inside", Text: "{v:num | v ∈ W ∧ q(v) ∈ J}"},
			{Name: "part", Text: "λj:num. {v:num | v ∈ W ∧ q(v) = j}"},
			{Name: "area", Text: "λx:num. port_area(4, λi:num. f((x, i)), λi:num. g((x, i)))"},
		},
	}, func(
		a *Argument,
		W *Expr[Set[Nat]],
		q *Arrow[Nat, Nat],
		J *Expr[Set[Nat]],
		f, g *Arrow[dart, Real],
		finite Fact,
	) {
		outside := a.TermAs[Set[Nat]]("«outside»")
		inside := a.TermAs[Set[Nat]]("«inside»")
		cover := a.Have(
			"every vertex has its label outside J or in J",
			"«outside» ∪ «inside» = W",
			SetTacMembership())
		apart := a.Have(
			"the two sides are finite and disjoint",
			"finite(«outside») ∧ finite(«inside») ∧ disjoint(«outside», «inside»)",
			BySets(finite, finite_set.FiniteRestrict))
		split := a.Have(
			"the total splits over the two sides",
			"port_total(W, f, g) = port_total(«outside», f, g) + port_total(«inside», f, g)",
			By(cover, apart, PortTotalUnion.At(outside, inside, f, g)))
		labelled := a.Have(
			"the inside is finite and its labels lie in J",
			"finite(«inside») ∧ image(q, «inside») ⊆ J",
			BySets(finite, finite_set.FiniteRestrict))
		grouped := a.Have(
			"the local areas inside group by their labels",
			"port_total(«inside», f, g) = Σ_{j∈J} Σ_{x∈{x:num | x ∈ «inside» ∧ q(x) = j}} «area»(x)",
			By(
				labelled,
				PortTotalDef.At(inside, f, g),
				real_sum.Regroup.At(inside, q, a.TermAs[Fun[Nat, Real]]("«area»"), J)))
		perLabel := a.Have(
			"for a label j of J, the vertices inside labelled j are those of W labelled j",
			"∀j:num. j ∈ J ⇒ Σ_{x∈{x:num | x ∈ «inside» ∧ q(x) = j}} «area»(x) = port_total(«part»(j), f, g)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				inJ := b.Assume()
				same := b.Have(
					"labelled j, a vertex inside is a vertex of W labelled j",
					"{x:num | x ∈ «inside» ∧ q(x) = j} = «part»(j)",
					BySets(inJ))
				b.Show(
					"the total over the part adds its local areas",
					By(same, PortTotalDef.At(b.TermAs[Set[Nat]]("«part»(j)"), f, g)))
			}))
		a.Show(
			"the inside total is the sum of the totals of the parts",
			By(
				split,
				grouped,
				perLabel,
				real_sum.Congruence.At(
					J,
					a.TermAs[Fun[Nat, Real]]("λj:num. Σ_{x∈{x:num | x ∈ «inside» ∧ q(x) = j}} «area»(x)"),
					a.TermAs[Fun[Nat, Real]]("λj:num. port_total(«part»(j), f, g)"))))
	}),
})}
