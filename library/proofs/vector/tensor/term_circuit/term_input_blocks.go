package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// TermInputBlocks — finitely many input blocks can share one numbering
// while retaining their groups, sectors and readings. Number the pairs of
// block and local index, then recover both coordinates by decoding.
var TermInputBlocks = termInputBlocksThm{family.Add(registry.ProofEntry{
	Name: "TermInputBlocks",
	Key:  "prop_6a1b34d42ce2c551",
	Build: family.Theorem(Statement{
		Binders: "∀B:set(P). " +
			"∀N:set(num). " +
			"∀Z:(P → num → D → group_ops(num)). " +
			"∀S:(P → num → prod(real, real)). " +
			"∀l:(P → num → D → (num → num) → num).",
		Hypotheses: []string{
			"finite(B)",
			"finite(N)",
		},
		Conclusion: "∃σ:(P → num → num). " +
			"∃W:(num → D → group_ops(num)). " +
			"∃J:(num → prod(real, real)). " +
			"∃u:(num → D → (num → num) → num). " +
			"    (∀b:P. ∀m:num. " +
			"        b ∈ B ∧ m ∈ N ⇒ W(σ(b, m)) = Z(b, m) ∧ J(σ(b, m)) = S(b, m) ∧ u(σ(b, m)) = l(b, m)) ∧ " +
			"    (∀b c:P. b ∈ B ∧ c ∈ B ∧ b ≠ c ⇒ ∀v:num. ¬(v ∈ image(σ(b), N) ∧ v ∈ image(σ(c), N)))",
	},
		func(
			a *Argument,
			B *Expr[Set[P]],
			N *Expr[Set[Nat]],
			Z *Expr[Fun3[P, Nat, D, GroupOps[Nat]]],
			S *Arrow2[P, Nat, Prod[Real, Real]],
			l *Expr[Fun[P, Fun3[Nat, D, Fun[Nat, Nat], Nat]]],
			finiteB, finiteN Fact,
		) {
			type cell = Prod[P, Nat]
			cells := a.TermAs[Set[cell]]("set_cross(B, N)")
			_, _, inverse := a.Obtain2As[Fun[Nat, cell], Fun[cell, Nat]](
				"Number the input cells and retain a decoder",
				"∃δ:(num → prod(P, num)). ∃π:(prod(P, num) → num). ∀p:prod(P, num). "+
					"    p ∈ set_cross(B, N) ⇒ δ(π(p)) = p",
				By(finiteB, finiteN, finite_set.FiniteProduct.At(B, N), num_segment.FiniteListing.At(cells)),
				Named("δ", "π"))
			decode := a.Have(
				"Each address determines its block and its local index",
				"∀b:P. ∀m:num. b ∈ B ∧ m ∈ N ⇒ fst(δ(π((b, m)))) = b ∧ snd(δ(π((b, m)))) = m",
				Derive(func(d *Argument) {
					b := d.FixAs[P]("b")
					m := d.FixAs[Nat]("m")
					active := d.Assume()
					d.Show(
						"Project the inverse law at this cell",
						By(
							Normalized,
							active,
							inverse.At(d.TermAs[cell]("(b, m)")),
							set_product.InCross.At(B, N, b, m),
							pairs.Fst.At(b, m),
							pairs.Snd.At(b, m)))
				}))
			a.Take(a.TermAs[Fun2[P, Nat, Nat]]("λb:P. λm:num. π((b, m))"))
			a.Take(a.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("λk:num. Z(fst(δ(k)), snd(δ(k)))"))
			a.Take(a.TermAs[Fun[Nat, Prod[Real, Real]]]("λk:num. S(fst(δ(k)), snd(δ(k)))"))
			a.Take(a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("λk:num. l(fst(δ(k)), snd(δ(k)))"))
			a.Show(
				"The numbering preserves the data and separates the blocks",
				SplitConj(
					Case(
						"Each active cell retains all three assignments",
						Derive(func(d *Argument) {
							b := d.FixAs[P]("b")
							m := d.FixAs[Nat]("m")
							active := d.Assume()
							d.Show(
								"Read each assignment at the decoded coordinates",
								By(Normalized, active, decode.At(b, m)))
						})),
					Case(
						"Distinct blocks have disjoint address sets",
						Derive(func(d *Argument) {
							d.FixAs[P]("b")
							d.FixAs[P]("c")
							distinct := d.Assume()
							d.Show(
								"A shared address would decode to both block labels",
								BySets(distinct, decode))
						}))))
		}),
})}
