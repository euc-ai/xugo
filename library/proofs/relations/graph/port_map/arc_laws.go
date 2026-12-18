package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// PortArcMember — a pair of labels is an arc of the quotient on S exactly when
// both labels are selected, they differ, and some dart crosses from the first
// cluster to the second: the arc definition read through the two projections.
var PortArcMember = portArcMemberThm{family.Add(registry.ProofEntry{
	Name: "PortArcMember",
	Key:  "prop_7c6473afbfaf92de",
	Build: family.Theorem("∀V:set(num). "+
		"∀σ:(prod(num, num) → prod(num, num)). "+
		"∀p:(num → num). "+
		"∀S:set(num). "+
		"∀e:prod(num, num). "+
		"    e ∈ port_arcs(V, σ, p, S) ⇔ "+
		"    fst(e) ∈ S ∧ "+
		"    snd(e) ∈ S ∧ "+
		"    fst(e) ≠ snd(e) ∧ "+
		"    (∃d:prod(num, num). d ∈ port_darts(V) ∧ p(fst(d)) = fst(e) ∧ p(fst(σ(d))) = snd(e))",
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[dart, dart],
			p *Arrow[Nat, Nat],
			S *Expr[Set[Nat]],
			e *Expr[dart],
		) {
			pair := a.Have(
				"the two projections characterize the label pair",
				"∀u v:num. e = (u, v) ⇔ u = fst(e) ∧ v = snd(e)",
				Derive(func(b *Argument) {
					u, v := b.FixAs[Nat]("u"), b.FixAs[Nat]("v")
					b.Show(
						"write the arc as the pair of its projections",
						By(pairs.PairEta.At(e), pairs.PairEq.At(u, v, b.TermAs[Nat]("fst(e)"), b.TermAs[Nat]("snd(e)"))))
				}))
			crossing := a.Have(
				"the label conditions identify the same crossing darts",
				"(∃d:prod(num, num). d ∈ port_darts(V) ∧ e = (p(fst(d)), p(fst(σ(d))))) ⇔ "+
					"(∃d:prod(num, num). d ∈ port_darts(V) ∧ p(fst(d)) = fst(e) ∧ p(fst(σ(d))) = snd(e))",
				Derive(func(b *Argument) {
					b.Iff()
					b.Forward(
						"read the coordinates of the displayed arc",
						func(c *Argument, exists Fact) {
							w, chosen := c.UnpackAs[dart](exists, "w")
							c.Take(w)
							c.Show(
								"retain the same crossing dart",
								By(chosen, pair.At(c.TermAs[Nat]("p(fst(w))"), c.TermAs[Nat]("p(fst(σ(w)))"))))
						})
					b.Backward(
						"form the arc from its two coordinates",
						func(c *Argument, exists Fact) {
							w, chosen := c.UnpackAs[dart](exists, "w")
							c.Take(w)
							c.Show(
								"retain the same crossing dart",
								By(chosen, pair.At(c.TermAs[Nat]("p(fst(w))"), c.TermAs[Nat]("p(fst(σ(w)))"))))
						})
				}))
			membership := a.Have(
				"read the three conditions in the arc definition",
				"e ∈ port_arcs(V, σ, p, S) ⇔ "+
					"e ∈ set_cross(S, S) ∧ "+
					"fst(e) ≠ snd(e) ∧ "+
					"(∃d:prod(num, num). d ∈ port_darts(V) ∧ e = (p(fst(d)), p(fst(σ(d)))))",
				Unfold(PortArcsDef),
				SetTacMembership())
			a.Show(
				"the product requires both labels to be selected",
				By(membership, crossing, set_product.InCrossProjections.At(S, S, e)))
		}),
})}

// PortArcsFinite — the arcs among finitely many selected labels are finitely
// many: each arc is a pair of selected labels.
var PortArcsFinite = portArcsFiniteThm{family.Add(registry.ProofEntry{
	Name: "PortArcsFinite",
	Key:  "prop_2d792e48a7da0e6f",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀S:set(num).",
		Hypotheses: []string{"finite(S)"},
		Conclusion: "finite(port_arcs(V, σ, p, S))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		p *Arrow[Nat, Nat],
		S *Expr[Set[Nat]],
		finite Fact,
	) {
		square := a.Have(
			"each arc is a pair of selected labels",
			"port_arcs(V, σ, p, S) ⊆ set_cross(S, S)",
			Unfold(PortArcsDef),
			Simp(Fwd(set_basic.SubsetDef)),
			BySets())
		a.Show(
			"a subset of the finite square of the labels is finite",
			By(
				finite,
				square,
				finite_set.FiniteProduct.At(S, S),
				finite_set.FiniteSubset.At(
					a.TermAs[dartSet]("port_arcs(V, σ, p, S)"), a.TermAs[dartSet]("set_cross(S, S)"))))
	}),
})}

// PortNeighboursFinite — in a finite set of arcs a vertex has finitely many
// neighbours: pairing with the vertex embeds them in the arcs.
var PortNeighboursFinite = portNeighboursFiniteThm{family.Add(registry.ProofEntry{
	Name: "PortNeighboursFinite",
	Key:  "prop_522f56e0293a2b63",
	Build: family.Theorem(Statement{
		Binders:    "∀A:set(prod(num, num)). ∀u:num.",
		Hypotheses: []string{"finite(A)"},
		Conclusion: "finite(port_neighbours(A, u))",
	}, func(a *Argument, A *Expr[dartSet], u *Expr[Nat], finite Fact) {
		row := a.TermAs[Set[Nat]]("port_neighbours(A, u)")
		embedded := a.Have(
			"pairing with u sends the neighbours into the arcs",
			"image(λv:num. (u, v), port_neighbours(A, u)) ⊆ A",
			Simp(Fwd(set_image.ImageSubsetIff)),
			BySets(PortNeighboursDef.At(A, u)))
		a.Show(
			"the neighbours inject into the finite arcs",
			By(
				finite,
				embedded,
				pairs.PairInjectiveRight.At(u, row),
				finite_set.FiniteImageInjEq.At(a.TermAs[Fun[Nat, dart]]("λv:num. (u, v)"), row),
				finite_set.FiniteSubset.At(a.TermAs[dartSet]("image(λv:num. (u, v), port_neighbours(A, u))"), A)))
	}),
})}
