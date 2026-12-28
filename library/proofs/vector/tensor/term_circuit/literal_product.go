package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// LiteralProductAdditive — the two integer sums in a structure-constant
// product distribute over addition of either input.
var LiteralProductAdditive = literalProductAdditiveThm{family.Add(registry.ProofEntry{
	Name: "LiteralProductAdditive",
	Key:  "prop_d329affc4f6a4889",
	Build: family.Sections("∀γ:(num → num → num → int). ∀d:num. ∀x y z:(num → int). "+
		"    literal_product(γ, d, λc:num. x(c) + y(c), z) = "+
		"    (λc:num. literal_product(γ, d, x, z, c) + literal_product(γ, d, y, z, c)) ∧ "+
		"    literal_product(γ, d, x, λc:num. y(c) + z(c)) = "+
		"    (λc:num. literal_product(γ, d, x, y, c) + literal_product(γ, d, x, z, c))",
		func(ctx *Script, headline string) *GoalStackNode {
			split := ctx.Lemma("∀d:num. ∀f g:(num → int). "+
				"    int_sum({k:num | k < d}, λk:num. f(k) + g(k)) = "+
				"    int_sum({k:num | k < d}, f) + int_sum({k:num | k < d}, g)",
				func(a *Argument, d *Expr[Nat], f, g *Arrow[Nat, Int]) {
					a.Show(
						"Split a sum over the active coordinates",
						By(
							num_segment.FiniteBelowStrict.At(d),
							int_sum.Add.At(a.TermAs[Set[Nat]]("{k:num | k < d}"), f, g)))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				γ *Expr[Fun3[Nat, Nat, Nat, Int]],
				d *Expr[Nat],
				x, y, z *Arrow[Nat, Int],
			) {
				a.Show(
					"Distribute in each summand and split both sums",
					Simp(Fwd(LiteralProductDef), Fwd(int_ring.LeftDistrib), Fwd(int_ring.RightDistrib), Fwd(split)),
					Basic())
			})
		}),
})}

// LiteralProductCongruence — coordinates past the rank never enter a product.
var LiteralProductCongruence = literalProductCongruenceThm{family.Add(registry.ProofEntry{
	Name: "LiteralProductCongruence",
	Key:  "prop_9b5d9bdb7f04bb6c",
	Build: family.Theorem(Statement{
		Binders:    "∀γ:(num → num → num → int). ∀d:num. ∀x y u v:(num → int).",
		Hypotheses: []string{"∀c:num. c < d ⇒ x(c) = u(c)", "∀c:num. c < d ⇒ y(c) = v(c)"},
		Conclusion: "literal_product(γ, d, x, y) = literal_product(γ, d, u, v)",
		Abbrev: Abbrev{
			{Name: "row", Text: "λp q:(num → int). λc i:num. " +
				"    int_sum({j:num | j < d}, λj:num. p(i) * q(j) * γ(i, j, c))"},
		},
	}, func(
		a *Argument,
		γ *Expr[Fun3[Nat, Nat, Nat, Int]],
		d *Expr[Nat],
		x, y, u, v *Arrow[Nat, Int],
		left, right Fact,
	) {
		a.Do(Simp(Fwd(LiteralProductDef)))
		a.Do(Funext())
		a.FixAs[Nat]("c")
		indices := a.TermAs[Set[Nat]]("{k:num | k < d}")
		rows := a.Have(
			"Both inputs agree at every contributing pair of indices",
			"∀i:num. i ∈ {k:num | k < d} ⇒ «row»(x, y, c, i) = «row»(u, v, c, i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				active := b.Assume()
				b.Show(
					"Replace the row and column entries inside the sum",
					By(
						left.At(i),
						active,
						right,
						int_sum.Congruence.At(
							indices,
							b.TermAs[Fun[Nat, Int]]("λj:num. x(i) * y(j) * γ(i, j, c)"),
							b.TermAs[Fun[Nat, Int]]("λj:num. u(i) * v(j) * γ(i, j, c)"))))
			}))
		a.Show(
			"Sum the equal rows",
			By(
				rows,
				int_sum.Congruence.At(
					indices, a.TermAs[Fun[Nat, Int]]("«row»(x, y, c)"), a.TermAs[Fun[Nat, Int]]("«row»(u, v, c)"))))
	}),
})}

// LiteralProductBasis — the two unit vectors select a single row and
// a single column of the structure constants.
var LiteralProductBasis = literalProductBasisThm{family.Add(registry.ProofEntry{
	Name: "LiteralProductBasis",
	Key:  "prop_2a083bdd5d76096c",
	Build: family.Sections(Statement{
		Binders:    "∀γ:(num → num → num → int). ∀d a b:num.",
		Hypotheses: []string{"a < d", "b < d"},
		Conclusion: "literal_product(γ, d, «e»(a), «e»(b)) = γ(a, b)",
		Abbrev: Abbrev{
			{Name: "e", Text: "λa k:num. COND(k = a, int_of_num(1), int_of_num(0))"},
			{Name: "row", Text: "λi c:num. " +
				"    int_sum({j:num | j < d}, λj:num. «e»(a, i) * «e»(b, j) * γ(i, j, c))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		single := ctx.Lemma(Statement{
			Binders:    "∀d s:num. ∀f:(num → int).",
			Hypotheses: []string{"s < d", "∀i:num. i ≠ s ⇒ f(i) = int_of_num(0)"},
			Conclusion: "int_sum({i:num | i < d}, f) = f(s)",
		}, func(a *Argument, d, s *Expr[Nat], f *Arrow[Nat, Int], active, supported Fact) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < d}")
			delta := a.Have(
				"Only the selected index can have a nonzero value",
				"f = (λi:num. COND(i = s, f(i), int_of_num(0)))",
				Funext(),
				By(supported))
			a.Show(
				"Sum the single contribution",
				By(active, delta, int_sum.Delta.At(indices, f, s)))
		})
		return ctx.Theorem(headline, func(
			p *Argument,
			γ *Expr[Fun3[Nat, Nat, Nat, Int]],
			d, a, b *Expr[Nat],
			rowIn, colIn Fact,
		) {
			p.Do(Simp(Fwd(LiteralProductDef)))
			p.Do(Funext())
			p.FixAs[Nat]("c")
			columns := p.Have(
				"Only column b contributes to each row",
				"∀i:num. «row»(i, c) = «e»(a, i) * γ(i, b, c)",
				Derive(func(t *Argument) {
					t.FixAs[Nat]("i")
					contribution := t.TermAs[Fun[Nat, Int]]("λj:num. «e»(a, i) * «e»(b, j) * γ(i, j, c)")
					t.Show(
						"The second unit vector selects this column",
						By(
							colIn,
							int_ring.MulRightZero,
							int_ring.MulLeftZero,
							int_ring.MulRightIdentity,
							At(single, d, b, contribution)))
				}))
			row := p.TermAs[Fun[Nat, Int]]("λi:num. «row»(i, c)")
			p.Show(
				"Only row a remains and its entry is the structure constant",
				By(rowIn, columns, int_ring.MulLeftZero, int_ring.MulLeftIdentity, At(single, d, a, row)))
		})
	}),
})}
