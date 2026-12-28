package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// DartsByVertex — the darts leaving the vertices of key κ towards a key with
// property R are counted vertex by vertex: at each vertex, the ports whose far
// key has the property. A dart is a vertex and a port, so the darts at v are
// the image of its ports under i ↦ (v, i), and the count adds up over the
// fibres of the near end.
var DartsByVertex = dartsByVertexThm{family.Add(registry.ProofEntry{
	Name: "DartsByVertex",
	Key:  "prop_703cecf841a0b60e",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀R:(num → bool). " +
			"∀κ:num.",
		Hypotheses: []string{"port_map_on(V, σ)"},
		Conclusion: "card(«darts») = " +
			"sum(«members»(κ), λv:num. sum({i:num | i < 4}, λi:num. COND(R(q(fst(σ((v, i))))), 1, 0)))",
		Abbrev: Abbrev{
			{Name: "darts", Text: "{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = κ ∧ R(q(fst(σ(d))))}"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		q *Arrow[Nat, Nat],
		R *Arrow[Nat, Bool],
		κ *Expr[Nat],
		portMap Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(portMap, port_map.PortMapOnDef),
			"V is finite",
			"σ fixes what is not a dart",
			"σ is an involution of the darts")
		ports := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		finite := a.Have(
			"the darts counted are finitely many",
			"finite(«darts»)",
			By(
				parts[0],
				port_map.PortDartsFinite.At(V),
				finite_set.FiniteRestrict.At(
					a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
					a.TermAs[Fun[Prod[Nat, Nat], Bool]]("λd:prod(num, num). q(fst(d)) = κ ∧ R(q(fst(σ(d))))"))))
		nearEnd := a.Have(
			"each of them starts at exactly one vertex of key κ",
			"∀d:prod(num, num). d ∈ «darts» ⇒ ∃!v:num. v ∈ «members»(κ) ∧ fst(d) = v",
			Derive(func(b *Argument) {
				d := b.FixAs[Prod[Nat, Nat]]("d")
				counted := b.Assume()
				b.Take(b.TermAs[Nat]("fst(d)"))
				b.Show(
					"its near end",
					By(counted, port_map.PortDartMember.At(V, d)))
			}))
		fibre := a.Have(
			"the darts at a vertex are its ports towards the property",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ «members»(κ)"},
				Conclusion: "{d:prod(num, num) | d ∈ «darts» ∧ fst(d) = v} = " +
					"image(λi:num. (v, i), {i:num | i ∈ {i:num | i < 4} ∧ R(q(fst(σ((v, i)))))})",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				member := b.Assume()
				towards := b.TermAs[Set[Nat]]("{i:num | i ∈ {i:num | i < 4} ∧ R(q(fst(σ((v, i)))))}")
				b.Do(Simp(Fwd(set_basic.Extension)))
				d := b.FixAs[Prod[Nat, Nat]]("d")
				b.Iff()
				b.Forward(
					"a dart at v is v with one of its ports",
					func(c *Argument, at Fact) {
						c.Show(
							"its port is its second component",
							By(
								at,
								set_image.FunInImage.At(
									c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (v, i)"), towards, c.TermAs[Nat]("snd(d)")),
								pairs.PairEta.At(d),
								port_map.PortDartMember.At(V, d)))
					})
				b.Backward(
					"v with one of its ports is a dart at v",
					func(c *Argument, image Fact) {
						i, port := c.UnpackAs[Nat](c.Unfolded(image, set_basic.ImageDef), "i")
						sides := c.Conjuncts(
							port,
							"i is a port towards the property",
							"d is (v, i)")
						c.Show(
							"(v, i) is a dart of V starting at v",
							sides[1].Rw(),
							BySets(member, sides[0], port_map.PortDartAt.At(V, v, i), pairs.Fst))
					})
			}))
		sizes := a.Have(
			"the darts at a vertex number its ports towards the property",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ «members»(κ)"},
				Conclusion: "has_size({d:prod(num, num) | d ∈ «darts» ∧ fst(d) = v}, " +
					"    sum({i:num | i < 4}, λi:num. COND(R(q(fst(σ((v, i))))), 1, 0)))",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				member := b.Assume()
				towards := b.TermAs[Set[Nat]]("{i:num | i ∈ {i:num | i < 4} ∧ R(q(fst(σ((v, i)))))}")
				pairing := b.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (v, i)")
				property := b.TermAs[Fun[Nat, Bool]]("λi:num. R(q(fst(σ((v, i)))))")
				finitePorts := b.Have(
					"the ports towards the property are finitely many",
					"finite({i:num | i ∈ {i:num | i < 4} ∧ R(q(fst(σ((v, i)))))})",
					By(
						finite_set.FiniteRestrict.At(ports, property),
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("4"))))
				oneToOne := b.Have(
					"a port determines its dart",
					"injective_on({i:num | i ∈ {i:num | i < 4} ∧ R(q(fst(σ((v, i)))))}, λi:num. (v, i))",
					By(functions.InjectiveOnDef, pairs.PairEq))
				b.Show(
					"the image has as many darts as ports, counted by their indicator",
					By(
						finitePorts,
						fibre.At(v),
						member,
						oneToOne,
						cardinality.CardImageInj.At(pairing, towards),
						nat_sum.CountByIndicator.At(ports, property),
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("4")),
						finite_set.FiniteImage.At(pairing, towards),
						cardinality.FiniteHasSize.At(b.TermAs[Set[Prod[Nat, Nat]]](
							"image(λi:num. (v, i), {i:num | i ∈ {i:num | i < 4} ∧ R(q(fst(σ((v, i)))))})"))))
			}))
		a.Show(
			"the darts add up over the fibres of their near end",
			By(
				finite,
				sizes,
				nearEnd,
				nat_sum.CardByFibres.At(
					a.TermAs[Set[Prod[Nat, Nat]]]("«darts»"),
					a.TermAs[Set[Nat]]("«members»(κ)"),
					a.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λd:prod(num, num). λv:num. fst(d) = v"),
					a.TermAs[Fun[Nat, Nat]]("λv:num. sum({i:num | i < 4}, λi:num. COND(R(q(fst(σ((v, i))))), 1, 0))"))))
	}),
})}
