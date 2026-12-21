package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PortDartCount — finitely many vertices carry four darts each.
var PortDartCount = portDartCountThm{family.Add(registry.ProofEntry{
	Name: "PortDartCount",
	Key:  "prop_30cc186e72b70224",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num).",
		Hypotheses: []string{"finite(V)"},
		Conclusion: "finite(port_darts(V)) ∧ card(port_darts(V)) = 4 * card(V)",
	}, func(a *Argument, V *Expr[Set[Nat]], finite Fact) {
		ports := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		four := a.TermAs[Nat]("4")
		a.Show(
			"the darts are the pairs of a vertex and a port below 4",
			Simp(Fwd(PortDartsDef)),
			ByArith(
				finite,
				num_segment.FiniteBelowStrict.At(four),
				num_segment.CardBelowStrict.At(four),
				finite_set.FiniteProduct.At(V, ports),
				cardinality.CardProduct.At(V, ports)))
	}),
})}

// PortDartTally — counting the darts with a property vertex by vertex: the
// darts of V with the property are the disjoint union, over the vertices, of
// those at each vertex, and the darts at v with the property are the images
// of the ports below 4 where it holds.
var PortDartTally = portDartTallyThm{family.Add(registry.ProofEntry{
	Name: "PortDartTally",
	Key:  "prop_640993594b7337d2",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(num). ∀P:(prod(num, num) → bool).",
		Hypotheses: []string{"finite(V)"},
		Conclusion: "sum(V, λv:num. sum({j:num | j < 4}, λj:num. COND(P((v, j)), 1, 0))) = " +
			"card({d:prod(num, num) | d ∈ port_darts(V) ∧ P(d)})",
		Abbrev: Abbrev{
			{Name: "darts at", Text: "λv:num. {d:prod(num, num) | d ∈ port_darts(V) ∧ P(d) ∧ fst(d) = v}"},
		},
	}, func(a *Argument, V *Expr[Set[Nat]], P *Expr[Set[dart]], finite Fact) {
		S := a.TermAs[Fun[Nat, Set[dart]]]("«darts at»")
		union := a.Have(
			"the darts with the property are those at some vertex",
			"⋃image(«darts at», V) = {d:prod(num, num) | d ∈ port_darts(V) ∧ P(d)}",
			BySets(PortDartMember))
		apart := a.Have(
			"darts at distinct vertices are distinct",
			"∀v w:num. v ∈ V ∧ w ∈ V ∧ v ≠ w ⇒ disjoint(«darts at»(v), «darts at»(w))",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("v")
				a.FixAs[Nat]("w")
				a.Show(
					"a dart has one vertex",
					BySets(a.Assume()))
			}))
		each := a.Have(
			"at each vertex the darts with the property are finitely many, counted port by port",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ V"},
				Conclusion: "finite(«darts at»(v)) ∧ " +
					"card(«darts at»(v)) = sum({j:num | j < 4}, λj:num. COND(P((v, j)), 1, 0))",
			},
			Derive(func(a *Argument) {
				v := a.FixAs[Nat]("v")
				inside := a.Assume()
				ports := a.TermAs[Set[Nat]]("{j:num | j < 4 ∧ P((v, j))}")
				image := a.Have(
					"they are the pairs of v with the ports where the property holds",
					"«darts at»(v) = image(λj:num. (v, j), {j:num | j < 4 ∧ P((v, j))})",
					Derive(func(a *Argument) {
						a.Do(Simp(Fwd(set_basic.Extension)))
						d := a.FixAs[dart]("d")
						a.Show(
							"a pair is its vertex and its port",
							By(
								inside,
								set_basic.InImage.At(a.TermAs[Fun[Nat, dart]]("λj:num. (v, j)"), ports, d),
								PortDartMember.At(V, d),
								pairs.PairEta.At(d),
								pairs.Fst,
								pairs.Snd))
					}))
				fewPorts := a.Have(
					"the ports where it holds are finitely many",
					"finite({j:num | j < 4 ∧ P((v, j))})",
					By(
						num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4")),
						finite_set.FiniteRestrict.At(
							a.TermAs[Set[Nat]]("{j:num | j < 4}"), a.TermAs[Set[Nat]]("λj:num. P((v, j))"))))
				a.Show(
					"pairing with v is one-to-one, so the count is the number of those ports",
					By(
						image,
						fewPorts,
						finite_set.FiniteImage.At(a.TermAs[Fun[Nat, dart]]("λj:num. (v, j)"), ports),
						pairs.PairInjectiveRight.At(v, ports),
						cardinality.CardImageInj.At(a.TermAs[Fun[Nat, dart]]("λj:num. (v, j)"), ports),
						nat_sum.CountByIndicator.At(
							a.TermAs[Set[Nat]]("{j:num | j < 4}"), a.TermAs[Set[Nat]]("λj:num. P((v, j))")),
						num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4"))))
			}))
		a.Show(
			"add the counts over the vertices",
			By(
				union,
				finite,
				apart,
				each,
				nat_sum.CardOfDisjointFamily.At(S, V),
				nat_sum.Congruence.At(
					V,
					a.TermAs[Fun[Nat, Nat]]("λv:num. card(«darts at»(v))"),
					a.TermAs[Fun[Nat, Nat]]("λv:num. sum({j:num | j < 4}, λj:num. COND(P((v, j)), 1, 0))"))))
	}),
})}
