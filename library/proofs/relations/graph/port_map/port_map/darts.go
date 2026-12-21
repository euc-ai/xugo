package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// PortMapDart — a port below 4 at a vertex of V is a dart, so σ sends it to a
// dart, a vertex of V with a port below 4, and sends that one back.
var PortMapDart = portMapDartThm{family.Add(registry.ProofEntry{
	Name: "PortMapDart",
	Key:  "prop_281facb4012b1b98",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀w i:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"w ∈ V",
			"i < 4",
		},
		Conclusion: "fst(σ((w, i))) ∈ V ∧ snd(σ((w, i))) < 4 ∧ σ(σ((w, i))) = (w, i)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		w, i *Expr[Nat],
		mapOn, wIn, iLess Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(mapOn, PortMapOnDef),
			"V is finite",
			"σ fixes what is not a dart",
			"σ is an involution of the darts")
		dart := a.Have(
			"(w, i) is a dart",
			"(w, i) ∈ port_darts(V)",
			BySets(wIn, iLess, PortDartsDef, set_product.InCross))
		image := a.TermAs[Prod[Nat, Nat]]("σ((w, i))")
		a.Show(
			"its image is a dart, whose components lie in V and below 4",
			BySets(
				dart,
				parts[2].At(a.TermAs[Prod[Nat, Nat]]("(w, i)")),
				PortDartsDef,
				set_product.InCrossProjections.At(V, a.TermAs[Set[Nat]]("{i:num | i < 4}"), image)))
	}),
})}

// PortSimpleSymmetric — the simple graph of a four-port involution is
// symmetric: an edge from x to y leaves x through a port that σ pairs with a
// port of y, and that port leads back to x.
var PortSimpleSymmetric = portSimpleSymmetricThm{family.Add(registry.ProofEntry{
	Name: "PortSimpleSymmetric",
	Key:  "prop_319e64b2f2c4c67a",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
		},
		Conclusion: "symmetric_on(V, port_simple(σ))",
	}, func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]], mapOn Fact) {
		a.Show(
			"an edge read backwards leaves through the paired port",
			Simp(Fwd(equivalence.SymmetricOnDef), Fwd(PortSimpleDef), Fwd(PortStepDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				b.FixAs[Nat]("y")
				edge := b.Conjuncts(
					b.Assume(),
					"x lies in V",
					"y lies in V",
					"x and y differ",
					"a port of x leads to y")
				i, port := b.UnpackAs[Nat](edge[3], "i")
				back := b.Have(
					"the port σ pairs with port i of x is a port of y leading back to x",
					"snd(σ((x, i))) < 4 ∧ fst(σ((y, snd(σ((x, i)))))) = x",
					By(
						port,
						mapOn,
						edge[0],
						PortMapDart.At(V, σ, x, i),
						pairs.PairEta.At(b.TermAs[Prod[Nat, Nat]]("σ((x, i))")),
						pairs.Fst))
				b.Show(
					"so y has an edge back to x",
					By(edge[2], back))
			}))
	}),
})}
