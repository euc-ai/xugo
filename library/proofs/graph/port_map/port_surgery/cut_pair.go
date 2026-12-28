package port_surgery

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/registry"
)

// PortMapCutPair — cutting the pair of a dart d out of a port map, d and its mate left fixed and
// σ kept elsewhere, leaves a port map in which d and its mate are open, and sewing the two to each
// other again gives σ back. A cut dart is fixed; any other dart keeps its mate, which is no cut
// dart either, σ pairing the darts.
var PortMapCutPair = portMapCutPairThm{family.Add(registry.ProofEntry{
	Name: "PortMapCutPair",
	Key:  "prop_d14ac8047aa5585",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"d ∈ port_darts(V)",
		},
		Conclusion: "port_map_on(V, «cut map») ∧ " +
			"d ∈ port_open(V, «cut map») ∧ " +
			"σ(d) ∈ port_open(V, «cut map») ∧ " +
			"(λe:prod(num, num). COND(e = d, σ(d), COND(e = σ(d), d, «cut map»(e)))) = σ",
		Abbrev: Abbrev{
			{Name: "cut map", Text: "λe:prod(num, num). COND(e = d ∨ e = σ(d), e, σ(e))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		d *Expr[portDart],
		mapped, dart Fact,
	) {
		cutMap := a.TermAs[Fun[portDart, portDart]]("«cut map»")
		laws := a.Have(
			"V is finite, and σ fixes the non-darts of V and pairs its darts",
			"finite(V) ∧ "+
				"(∀e:prod(num, num). e ∉ port_darts(V) ⇒ σ(e) = e) ∧ "+
				"(∀e:prod(num, num). e ∈ port_darts(V) ⇒ σ(e) ∈ port_darts(V) ∧ σ(σ(e)) = e)",
			By(mapped, port_map.PortMapOnDef))
		mate := a.Have(
			"the mate of d is a dart of V whose mate is d",
			"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
			By(dart, laws))
		offDarts := a.Have(
			"the cut map fixes every non-dart of V",
			"∀e:prod(num, num). e ∉ port_darts(V) ⇒ «cut map»(e) = e",
			By(laws))
		onDarts := a.Have(
			"on the darts of V the cut map is a pairing",
			"∀e:prod(num, num). e ∈ port_darts(V) ⇒ «cut map»(e) ∈ port_darts(V) ∧ «cut map»(«cut map»(e)) = e",
			Derive(func(b *Argument) {
				b.FixAs[portDart]("e")
				isDart := b.Assume()
				b.Cases(b.TermAs[Bool]("e = d ∨ e = σ(d)"))
				b.When(
					"a cut dart is fixed",
					func(c *Argument, isCut Fact) {
						c.Show(
							"and it is d or its mate, a dart of V",
							By(isCut, isDart, mate))
					})
				b.Otherwise(
					"any other dart keeps its mate, which is no cut dart either",
					func(c *Argument, notCut Fact) {
						c.Show(
							"so the cut map pairs e as σ does",
							By(notCut, isDart, mate, laws))
					})
			}))
		cutMapped := a.Have(
			"so the cut map is a port map on V",
			"port_map_on(V, «cut map»)",
			By(offDarts, onDarts, laws, port_map.PortMapOnDef.At(V, cutMap)))
		fixed := a.Have(
			"d and its mate are darts of V that the cut map fixes",
			"d ∈ port_darts(V) ∧ «cut map»(d) = d ∧ σ(d) ∈ port_darts(V) ∧ «cut map»(σ(d)) = σ(d)",
			By(dart, mate))
		opened := a.Have(
			"so both are open in the cut map",
			"d ∈ port_open(V, «cut map») ∧ σ(d) ∈ port_open(V, «cut map»)",
			BySets(fixed, port_map.PortOpenDef.At(V, cutMap)))
		resewn := a.Have(
			"sewing d to its mate again gives σ back",
			"(λe:prod(num, num). COND(e = d, σ(d), COND(e = σ(d), d, «cut map»(e)))) = σ",
			Funext(),
			By(mate))
		a.Show(
			"the cut map, its two open darts and the pair sewn again",
			By(resewn, cutMapped, opened))
	}),
})}
