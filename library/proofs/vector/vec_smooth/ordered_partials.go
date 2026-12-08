package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// OrderedPartialTower — the ordered partial of order k along a word depends
// on the word's first k letters alone, and the ordered partials of a function
// smooth on U along letters below n are smooth on U. Both are inductions on
// k over the definition's equations: order zero is g whatever the word, and
// order k + 1 is the partial of order k along the letter w(k), which agreeing
// words share and which, below n, keeps a smooth function smooth.
var OrderedPartialTower = orderedPartialTowerThm{family.Add(registry.ProofEntry{
	Name: "OrderedPartialTower",
	Key:  "prop_f496d710d9040ce0",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g:((num → real) → real).",
		Conclusion: "(∀k:num. ∀w v:(num → num). " +
			"    (∀j:num. j < k ⇒ w(j) = v(j)) ⇒ " +
			"    ordered_partial_derivative(g, k, w) = ordered_partial_derivative(g, k, v)) ∧ " +
			"(vec_smooth_on⟨n⟩(U, g) ⇒ " +
			"    ∀k:num. ∀w:(num → num). " +
			"        (∀j:num. j < k ⇒ w(j) < n) ⇒ vec_smooth_on⟨n⟩(U, ordered_partial_derivative(g, k, w)))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		g *Arrow[Fun[Nat, Real], Real],
	) {
		type word = Fun[Nat, Nat]
		type scalar = Fun[Fun[Nat, Real], Real]
		a.Show(
			"the order-k partial reads the first k letters, and stays smooth along letters below n",
			SplitConj(
				Case(
					"only the first k letters enter the order-k partial",
					Derive(func(b *Argument) {
						b.Induct("k")
						b.Base(
							"every word gives g at order zero",
							func(c *Argument) {
								c.FixAs[word]("w")
								c.FixAs[word]("v")
								c.Do(Simp(Fwd(OrderedPartialDerivativeDef)), Basic())
							})
						b.Step(
							"words agreeing on k + 1 letters agree at order k and at the letter w(k)",
							func(c *Argument, ih Fact) {
								k := c.TermAs[Nat]("k")
								w := c.FixAs[word]("w")
								v := c.FixAs[word]("v")
								agrees := c.Assume()
								shorter := c.Have(
									"the words agree at every earlier letter",
									"∀j:num. j < k ⇒ w(j) = v(j)",
									Derive(func(d *Argument) {
										j := d.FixAs[Nat]("j")
										earlier := d.Assume()
										d.Do(ByArith(agrees.At(j), earlier))
									}))
								last := c.Have(
									"and at the letter k",
									"w(k) = v(k)",
									ByArith(agrees.At(k)))
								c.Do(Simp(Fwd(OrderedPartialDerivativeDef)), By(ih.At(w, v), shorter, last))
							})
					})),
				Case(
					"a partial along a letter below n keeps a smooth function smooth",
					Derive(func(b *Argument) {
						smoothG := b.Assume()
						b.Induct("k")
						b.Base(
							"order zero is g itself",
							func(c *Argument) {
								c.FixAs[word]("w")
								c.Assume()
								c.Do(Simp(Fwd(OrderedPartialDerivativeDef)), By(smoothG))
							})
						b.Step(
							"order k + 1 is the partial along w(k) of a smooth order-k partial",
							func(c *Argument, ih Fact) {
								k := c.TermAs[Nat]("k")
								w := c.FixAs[word]("w")
								active := c.Assume()
								shorter := c.Have(
									"every earlier letter is below n",
									"∀j:num. j < k ⇒ w(j) < n",
									Derive(func(d *Argument) {
										j := d.FixAs[Nat]("j")
										earlier := d.Assume()
										d.Do(ByArith(active.At(j), earlier))
									}))
								last := c.Have(
									"and so is the letter k",
									"w(k) < n",
									ByArith(active.At(k)))
								c.Do(
									Simp(Fwd(OrderedPartialDerivativeDef)),
									By(
										ih.At(w),
										shorter,
										last,
										SmoothPartial.At(
											n,
											U,
											c.TermAs[scalar]("ordered_partial_derivative(g, k, w)"),
											c.TermAs[Nat]("w(k)"))))
							})
					}))))
	}),
})}
