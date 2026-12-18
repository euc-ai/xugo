package finite_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ModuleSumInterleaved — under a commutative monoid, the sum over the first
// s + 2t naturals is the sum over the first s combined with the sum, pair by
// pair, of the terms at s + 2l and s + 2l + 1. By induction on t: one more
// pair adds its two terms at the end, and associativity groups them as a pair.
var ModuleSumInterleaved = moduleSumInterleavedThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumInterleaved",
	Key:  "prop_257b6692f2ff594a",
	Build: comm_monoid.CommMonoid.Law(Statement{
		Binders: "∀s t:num. ∀F:(num → A).",
		Conclusion: "module_sum(op, e, {j:num | j < s + 2 * t}, F) = " +
			"op(module_sum(op, e, {i:num | i < s}, F), module_sum(op, e, {l:num | l < t}, «pairs»))",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "λl:num. op(F(s + 2 * l), F(s + 2 * l + 1))"},
		},
	}, func(a *Argument, monoid Fact, s, t *Expr[Nat], F *Arrow[Nat, A]) {
		op, e := a.TermAs[Op[A]]("op"), a.TermAs[A]("e")
		pairs := a.TermAs[Fun[Nat, A]]("«pairs»")
		onUniverse := a.Have(
			"the monoid is the monoid on its whole carrier",
			"comm_monoid_on(𝕌, op, e)",
			By(comm_monoid.CommMonoidOnUniverse.At(op, e), monoid))
		clauses := ModuleSumBelowClauses.Read(onUniverse)
		a.Induct(t)
		a.Base(
			"with no pairs the range is the first s naturals",
			func(c *Argument) {
				start := c.Have(
					"s + 2·0 = s",
					"s + 2 * 0 = s",
					ByArith())
				c.Show(
					"the empty sum of pairs is the identity",
					start.Rw(),
					By(
						clauses.At(pairs),
						comm_monoid.RightIdentity.Read(monoid).At(
							c.TermAs[A]("module_sum(op, e, {i:num | i < s}, F)"))))
			})
		a.Step(
			"one more pair adds its two terms at the end",
			func(c *Argument, ih Fact) {
				end := c.Have(
					"the first s + 2(t + 1) naturals are the first s + 2t and two more",
					"s + 2 * suc(t) = suc(suc(s + 2 * t))",
					ByArith())
				last := c.Have(
					"the last of them is s + 2t + 1",
					"suc(s + 2 * t) = s + 2 * t + 1",
					ByArith())
				before := c.Have(
					"the sum below s + 2t + 1 adds the term at s + 2t",
					"module_sum(op, e, {j:num | j < suc(s + 2 * t)}, F) = "+
						"op(module_sum(op, e, {j:num | j < s + 2 * t}, F), F(s + 2 * t))",
					By(clauses.At(F), set_basic.InUniv))
				newPair := c.Have(
					"the sum of pairs below t + 1 adds the pair at t",
					"module_sum(op, e, {l:num | l < suc(t)}, «pairs») = "+
						"op(module_sum(op, e, {l:num | l < t}, «pairs»), op(F(s + 2 * t), F(s + 2 * t + 1)))",
					By(clauses.At(pairs), set_basic.InUniv))
				front := c.TermAs[A]("module_sum(op, e, {i:num | i < s}, F)")
				paired := c.TermAs[A]("module_sum(op, e, {l:num | l < t}, «pairs»)")
				x := c.TermAs[A]("F(s + 2 * t)")
				y := c.TermAs[A]("F(s + 2 * t + 1)")
				c.Show(
					"peel the two terms off and group them as the new pair",
					CalcEq(
						Leg(
							c.TermAs[A]("module_sum(op, e, {j:num | j < suc(suc(s + 2 * t))}, F)"),
							"the range is the first s + 2t naturals and two more",
							end.Rw()),
						Leg(
							c.TermAs[A]("op(module_sum(op, e, {j:num | j < suc(s + 2 * t)}, F), F(suc(s + 2 * t)))"),
							"the last natural adds its term on the right",
							By(clauses.At(F), set_basic.InUniv)),
						Leg(
							c.TermAs[A]("op(op(module_sum(op, e, {j:num | j < s + 2 * t}, F), F(s + 2 * t)), "+
								"    F(suc(s + 2 * t)))"),
							"and so does the one before it",
							before.Rw()),
						Leg(
							c.TermAs[A]("op(op( "+
								"        op(module_sum(op, e, {i:num | i < s}, F), module_sum(op, e, {l:num | l < t}, «pairs»)), "+
								"        F(s + 2 * t)), "+
								"    F(s + 2 * t + 1))"),
							"the induction hypothesis, the last natural being s + 2t + 1",
							ih.Rw(),
							last.Rw()),
						Leg(
							c.TermAs[A](
								"op(module_sum(op, e, {i:num | i < s}, F), "+
									"    op(module_sum(op, e, {l:num | l < t}, «pairs»), op(F(s + 2 * t), F(s + 2 * t + 1))))"),
							"regroup",
							By(
								comm_monoid.Assoc.Read(monoid).At(
									c.TermAs[A](
										"op(module_sum(op, e, {i:num | i < s}, F), module_sum(op, e, {l:num | l < t}, «pairs»))"),
									x,
									y),
								comm_monoid.Assoc.Read(monoid).At(
									front, paired, c.TermAs[A]("op(F(s + 2 * t), F(s + 2 * t + 1))")))),
						FinalLeg(
							"the new pair is the last term of the sum of pairs below t + 1",
							newPair.Rw()),
					))
			})
	}),
})}
