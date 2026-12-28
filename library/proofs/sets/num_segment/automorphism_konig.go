package num_segment

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// KonigLemma — König's lemma for a tower of finite levels: when every level
// S(n) is finite and nonempty, and every point of level n + 1 stands in R(n)
// to some point of level n, one sequence picks a point of every level, each
// standing in R to the point below it. Call a point of level k good when
// chains through it reach every level above k. Finitely many points cannot
// all fail: a chain reaching past every one of their failing levels passes
// through one of them. Every level reaches down to level 0, so level 0 has a
// good point; a good point's chains all pass through its finitely many
// children, so one child is good; dependent choice threads the good points.
var KonigLemma = konigLemmaThm{family.Add(registry.ProofEntry{
	Name: "KonigLemma",
	Key:  "prop_53281f913f48bac",
	Reading: "Only a relation R(n) between consecutive levels is asked, not a map from level n + 1 " +
		"to level n: a point may stand above several points, or above one in several ways. Finiteness " +
		"of the levels is what the lemma needs: infinitely many points at level 0, each the foot of " +
		"chains of its own finite height and no higher, admit no sequence through every level.",
	Build: family.Sections(Statement{
		Binders: "∀S:num → set(A). ∀R:num → A → A → bool.",
		Hypotheses: []string{
			"∀n:num. finite(S(n))",
			"∀n:num. ∃x:A. x ∈ S(n)",
			"∀n:num. ∀y:A. y ∈ S(n + 1) ⇒ ∃x:A. x ∈ S(n) ∧ R(n, y, x)",
		},
		Conclusion: "∃c:num → A. ∀n:num. c(n) ∈ S(n) ∧ R(n, c(n + 1), c(n))",
		Abbrev: Abbrev{
			{Name: "chain", Text: "λk:num. λm:num. λp:num → A. " +
				"    (∀i:num. k ≤ i ∧ i ≤ m ⇒ p(i) ∈ S(i)) ∧ (∀i:num. k ≤ i ∧ i < m ⇒ R(i, p(i + 1), p(i)))"},
			{Name: "good", Text: "λk:num. λx:A. ∀m:num. ∃p:num → A. p(k) = x ∧ «chain»(k, m, p)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		descent := ctx.Lemma(Statement{
			Binders: "∀S:num → set(A). ∀R:num → A → A → bool. ∀m:num. ∀z:A.",
			Hypotheses: []string{
				"∀n:num. ∀y:A. y ∈ S(n + 1) ⇒ ∃x:A. x ∈ S(n) ∧ R(n, y, x)",
				"z ∈ S(m)",
			},
			Conclusion: "∃p:num → A. p(m) = z ∧ «chain»(0, m, p)",
		}, func(a *Argument, S *Arrow2[Nat, A, Bool], R *Expr[Fun3[Nat, A, A, Bool]], parents Fact) {
			a.Induct("m")
			a.Base(
				"a point of level 0 is a chain by itself",
				func(b *Argument) {
					b.FixAs[A]("z")
					inLevel := b.Assume()
					b.Take(b.TermAs[Fun[Nat, A]]("λi:num. z"))
					b.Show(
						"the constant sequence at z stays in level 0",
						ByArith(inLevel))
				})
			a.Step(
				"a point of level m + 1 extends the chain below its parent",
				func(b *Argument, ih Fact) {
					m := b.TermAs[Nat]("m")
					z := b.FixAs[A]("z")
					inLevel := b.Assume()
					x, parent := b.ObtainAs[A](
						"z has a parent x in level m",
						"∃x:A. x ∈ S(m) ∧ R(m, z, x)",
						By(inLevel, parents.At(m, z), nat_arith.Add1.At(m)))
					_, below := b.ObtainAs[Fun[Nat, A]](
						"a chain q descends from x to level 0",
						"∃q:num → A. q(m) = x ∧ «chain»(0, m, q)",
						By(ih.At(x), parent))
					b.Take(b.TermAs[Fun[Nat, A]]("λi:num. COND(i = suc(m), z, q(i))"))
					levels := b.Have(
						"q with z put on top stays in its levels",
						"∀i:num. 0 ≤ i ∧ i ≤ suc(m) ⇒ COND(i = suc(m), z, q(i)) ∈ S(i)",
						By(inLevel, below, nat_order.LessEqSucClause))
					links := b.Have(
						"and each of its points stands in R to the point below",
						"∀i:num. 0 ≤ i ∧ i < suc(m) ⇒ R(i, COND(i + 1 = suc(m), z, q(i + 1)), COND(i = suc(m), z, q(i)))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							bounds := c.Assume()
							c.Cases(c.TermAs[Bool]("i = m"))
							c.When(
								"at the top the link is z's to its parent x",
								func(d *Argument, top Fact) {
									d.Show(
										"q(m) is x, and z stands in R to x",
										ByArith(top, below, parent))
								})
							c.Otherwise(
								"below the top the link is q's",
								func(d *Argument, lower Fact) {
									d.Show(
										"q is a chain up to level m",
										ByArith(lower, bounds, below))
								})
						}))
					b.Show(
						"the extended sequence is a chain from z down to level 0",
						By(levels, links))
				})
		})
		goodPoint := ctx.Lemma(Statement{
			Binders: "∀S:num → set(A). ∀R:num → A → A → bool. ∀n:num. ∀F:set(A).",
			Hypotheses: []string{
				"finite(F)",
				"∀m:num. ∃p:num → A. p(n) ∈ F ∧ «chain»(n, m, p)",
			},
			Conclusion: "∃x:A. x ∈ F ∧ «good»(n, x)",
		}, func(
			a *Argument,
			S *Arrow2[Nat, A, Bool],
			R *Expr[Fun3[Nat, A, A, Bool]],
			n *Expr[Nat],
			F *Expr[Set[A]],
			finiteF, chains Fact,
		) {
			noneGood := a.SupposeNot()
			fails := a.Have(
				"each point of F fails at some level",
				"∀x:A. x ∈ F ⇒ ∃m:num. ∀p:num → A. p(n) = x ⇒ ¬«chain»(n, m, p)",
				By(noneGood))
			level, failsAt := a.ObtainAs[Fun[A, Nat]](
				"choose a failing level μ(x) for each point x of F",
				"∃μ:A → num. ∀x:A. x ∈ F ⇒ ∀p:num → A. p(n) = x ⇒ ¬«chain»(n, μ(x), p)",
				By(fails))
			B, below := a.ObtainAs[Nat](
				"the finitely many failing levels lie in some segment 0 .. B",
				"∃B:num. image(μ, F) ⊆ 0 .. B",
				By(
					finiteF,
					finite_set.FiniteImage.At(level, F),
					FiniteIffBounded.At(a.TermAs[Set[Nat]]("image(μ, F)"))))
			bounded := a.Have(
				"every failing level is at most B",
				"∀x:A. x ∈ F ⇒ μ(x) ≤ B",
				BySets(below))
			p, reaching := a.ObtainAs[Fun[Nat, A]](
				"a chain p through F reaches level B",
				"∃p:num → A. p(n) ∈ F ∧ «chain»(n, B, p)",
				By(chains.At(B)))
			start := a.TermAs[A]("p(n)")
			shorter := a.Have(
				"p, a chain up to level B, is one up to the failing level μ(p(n)) ≤ B of its point p(n)",
				"«chain»(n, μ(p(n)), p)",
				ByArith(reaching, bounded.At(start)))
			a.Show(
				"while no chain through p(n), a point of F, reaches that level",
				By(shorter, reaching, failsAt.At(start, p)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Arrow2[Nat, A, Bool],
			R *Expr[Fun3[Nat, A, A, Bool]],
			finiteLevels, nonempty, parents Fact,
		) {
			zero := a.TermAs[Nat]("0")
			reach := a.Have(
				"every level holds a chain reaching down to level 0",
				"∀m:num. ∃p:num → A. p(0) ∈ S(0) ∧ «chain»(0, m, p)",
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					z, inLevel := b.ObtainAs[A](
						"level m has a point z",
						"∃z:A. z ∈ S(m)",
						By(nonempty.At(m)))
					p, descending := b.ObtainAs[Fun[Nat, A]](
						"a chain p descends from z to level 0",
						"∃p:num → A. p(m) = z ∧ «chain»(0, m, p)",
						By(parents, inLevel, At(descent, S, R, m, z)))
					b.Take(p)
					b.Show(
						"its point at level 0 lies in S(0)",
						ByArith(descending))
				}))
			r, root := a.ObtainAs[A](
				"so level 0 has a good point r",
				"∃r:A. r ∈ S(0) ∧ «good»(0, r)",
				By(finiteLevels.At(zero), reach, At(goodPoint, S, R, zero, a.TermAs[Set[A]]("S(0)"))))
			extend := a.Have(
				"every good point has a good child",
				"∀n:num. ∀x:A. x ∈ S(n) ∧ «good»(n, x) ⇒ ∃y:A. y ∈ S(n + 1) ∧ «good»(n + 1, y) ∧ R(n, y, x)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					b.FixAs[A]("x")
					good := b.Conjuncts(
						b.Assume(),
						"x lies in level n",
						"x is good")[1]
					next := b.TermAs[Nat]("n + 1")
					F, children := b.LetAs[Set[A]]("F", "{y:A | y ∈ S(n + 1) ∧ R(n, y, x)}")
					through := b.Have(
						"chains through x pass through its children",
						"∀m:num. ∃p:num → A. p(n + 1) ∈ F ∧ «chain»(n + 1, m, p)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("m")
							p, long := c.ObtainAs[Fun[Nat, A]](
								"a chain p through x reaches level m + n + 1",
								"∃p:num → A. p(n) = x ∧ «chain»(n, m + n + 1, p)",
								By(good.At(c.TermAs[Nat]("m + n + 1"))))
							c.Take(p)
							child := c.Have(
								"its point at level n + 1 is a child of x",
								"p(n + 1) ∈ S(n + 1) ∧ R(n, p(n + 1), x)",
								ByArith(long))
							inF := c.Have(
								"so p passes through F",
								"p(n + 1) ∈ F",
								BySets(child, children))
							rest := c.Have(
								"and is a chain from level n + 1 to level m",
								"«chain»(n + 1, m, p)",
								ByArith(long))
							c.Show(
								"p is a chain through F reaching level m",
								By(inF, rest))
						}))
					finiteF := b.Have(
						"F is finite, inside the finite level n + 1",
						"finite(F)",
						BySets(
							children,
							finiteLevels.At(next),
							finite_set.FiniteSubset.At(F, b.TermAs[Set[A]]("S(n + 1)"))))
					y, goodChild := b.ObtainAs[A](
						"so some child y of x is good",
						"∃y:A. y ∈ F ∧ «good»(n + 1, y)",
						By(finiteF, through, At(goodPoint, S, R, next, F)))
					b.Take(y)
					b.Show(
						"y lies in level n + 1, is good and is a child of x",
						BySets(children, goodChild))
				}))
			g, chosen := a.ObtainAs[Fun[Nat, A]](
				"dependent choice threads good points upward from r",
				"∃g:num → A. g(0) = r ∧ (∀n:num. (g(n) ∈ S(n) ∧ «good»(n, g(n))) ∧ R(n, g(n + 1), g(n)))",
				By(
					root,
					extend,
					nat_arith.DependentChoice.At(
						a.TermAs[Fun2[Nat, A, Bool]]("λn:num. λx:A. x ∈ S(n) ∧ «good»(n, x)"),
						a.TermAs[Fun3[Nat, A, A, Bool]]("λn:num. λx:A. λy:A. R(n, y, x)"),
						r)))
			a.Take(g)
			a.Show(
				"g picks a point of every level, each standing in R to the one below",
				By(chosen))
		})
	}),
})}
