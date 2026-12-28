package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// AdditiveAgreementByBasis — two additive maps from integer coordinates
// to complex sequences agree if they use only the first d coordinates
// and agree on the corresponding unit vectors. At each output index,
// agreement is unchanged by a unit step in either direction.
var AdditiveAgreementByBasis = additiveAgreementByBasisThm{family.Add(registry.ProofEntry{
	Name: "AdditiveAgreementByBasis",
	Key:  "prop_37170b4e90f3fa8d",
	Build: family.Sections(Statement{
		Binders: "∀d:num. ∀F G:((num → int) → num → complex). ∀x:(num → int).",
		Hypotheses: []string{
			"«additive»(F)",
			"«additive»(G)",
			"«depends»(d, F)",
			"«depends»(d, G)",
			"∀n:num. n < d ⇒ F(«e»(n)) = G(«e»(n))",
		},
		Conclusion: "F(x) = G(x)",
		Abbrev: Abbrev{
			{Name: "e", Text: "λa k:num. COND(k = a, int_of_num(1), int_of_num(0))"},
			{Name: "zero", Text: "λk:num. int_of_num(0)"},
			{Name: "sum", Text: "λu v:(num → int). λk:num. u(k) + v(k)"},
			{Name: "cut", Text: "λx:(num → int). λn k:num. COND(k < n, x(k), int_of_num(0))"},
			{Name: "append", Text: "λx:(num → int). λn:num. λz:int. λk:num. COND(k = n, z, «cut»(x, n, k))"},
			{Name: "additive", Text: "λF:((num → int) → num → complex). ∀u v:(num → int). " +
				"    F(«sum»(u, v)) = (λi:num. F(u, i) + F(v, i))"},
			{Name: "depends", Text: "λd:num. λF:((num → int) → num → complex). ∀u v:(num → int). " +
				"    (∀c:num. c < d ⇒ u(c) = v(c)) ⇒ F(u) = F(v)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			integers := ctx.Lemma(Statement{
				Binders:    "∀P:(int → bool). ∀m:int.",
				Hypotheses: []string{"P(int_of_num(0))", "∀z:int. P(z) ⇔ P(z + int_of_num(1))"},
				Conclusion: "P(m)",
			}, func(a *Argument, P *Arrow[Int, Bool], m *Expr[Int], origin, unitStep Fact) {
				bothSigns := a.Have(
					"Move out from zero in both directions",
					"∀n:num. P(int_of_num(n)) ∧ P(-int_of_num(n))",
					Derive(func(b *Argument) {
						b.Induct("n")
						b.Base(
							"The two signs coincide at zero",
							ByArith(origin))
						b.Step(
							"Increase the distance by one",
							func(c *Argument, previous Fact) {
								n := c.TermAs[Nat]("n")
								c.Show(
									"Use the equivalence forwards at n and backwards at the negative successor",
									ByArith(
										previous,
										unitStep.At(c.TermAs[Int]("int_of_num(n)")),
										unitStep.At(c.TermAs[Int]("-int_of_num(suc(n))")),
										int_embed.OfNumSuc.At(n)))
							})
					}))
				a.Show(
					"Every integer is a natural number or its negative",
					By(bothSigns, int_construction.Image.At(m)))
			})

			extend := ctx.Lemma(Statement{
				Binders:    "∀P:((num → int) → bool). ∀x:(num → int). ∀n:num.",
				Hypotheses: []string{"P(«cut»(x, n))", "∀u:(num → int). P(u) ⇔ P(«sum»(u, «e»(n)))"},
				Conclusion: "P(«cut»(x, suc(n)))",
			}, func(
				a *Argument,
				P *Arrow[Fun[Nat, Int], Bool],
				x *Arrow[Nat, Int],
				n *Expr[Nat],
				prefix, invariant Fact,
			) {
				start := a.Have(
					"Appending zero leaves the prefix unchanged",
					"«append»(x, n, int_of_num(0)) = «cut»(x, n)",
					ByArith())
				shift := a.Have(
					"The property is unchanged as the new coordinate increases by one",
					"∀z:int. P(«append»(x, n, z)) ⇔ P(«append»(x, n, z + int_of_num(1)))",
					Derive(func(b *Argument) {
						b.FixAs[Int]("z")
						increment := b.Have(
							"Only coordinate n changes",
							"«append»(x, n, z + int_of_num(1)) = «sum»(«append»(x, n, z), «e»(n))",
							ByArith())
						b.Show(
							"Apply invariance under the nth unit vector",
							increment.Rw(),
							By(invariant.At(b.TermAs[Fun[Nat, Int]]("«append»(x, n, z)"))))
					}))
				next := a.Have(
					"Appending the entry of x gives its next prefix",
					"«cut»(x, suc(n)) = «append»(x, n, x(n))",
					Funext(),
					StripQuant(),
					ByArith())
				a.Show(
					"Reach the prescribed integer in coordinate n",
					next.Rw(),
					By(
						prefix,
						shift,
						start,
						At(integers, a.TermAs[Fun[Int, Bool]]("λz:int. P(«append»(x, n, z))"), x.Apply(n))))
			})

			prefixes := ctx.Lemma(Statement{
				Binders:    "∀P:((num → int) → bool). ∀x:(num → int). ∀d:num.",
				Hypotheses: []string{"P(«zero»)", "∀n:num. n < d ⇒ ∀u:(num → int). P(u) ⇔ P(«sum»(u, «e»(n)))"},
				Conclusion: "P(«cut»(x, d))",
			}, func(
				a *Argument,
				P *Arrow[Fun[Nat, Int], Bool],
				x *Arrow[Nat, Int],
				d *Expr[Nat],
				origin, invariant Fact,
			) {
				each := a.Have(
					"Fill the active coordinates in order",
					"∀n:num. n ≤ d ⇒ P(«cut»(x, n))",
					Derive(func(b *Argument) {
						b.Induct("n")
						b.Base(
							"The empty prefix is the zero sequence",
							ByArith(origin))
						b.Step(
							"Fill the next coordinate while it lies below d",
							func(c *Argument, previous Fact) {
								n := c.TermAs[Nat]("n")
								c.Show(
									"Use invariance in that coordinate",
									ByArith(previous, invariant.At(n), At(extend, P, x, n)))
							})
					}))
				a.Show(
					"The prefix of length d includes every active coordinate",
					ByArith(each.At(d)))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				d *Expr[Nat],
				F, G *Arrow[Fun[Nat, Int], Fun[Nat, Complex]],
				x *Arrow[Nat, Int],
				addF, addG, dependsF, dependsG, basis Fact,
			) {
				a.Do(Funext())
				a.FixAs[Nat]("i")
				add := a.Have(
					"Both maps add pointwise at this output index",
					"∀u v:(num → int). F(«sum»(u, v), i) = F(u, i) + F(v, i) ∧ G(«sum»(u, v), i) = G(u, i) + G(v, i)",
					By(addF, addG))
				zero := a.TermAs[Fun[Nat, Int]]("«zero»")
				origin := a.Have(
					"Adding zero to itself forces both values to vanish",
					"F(«zero», i) = G(«zero», i)",
					ByArith(add.At(zero, zero)))
				invariant := a.Have(
					"Agreement is invariant under adding an active unit vector",
					Statement{
						Binders:    "∀n:num.",
						Hypotheses: []string{"n < d"},
						Conclusion: "∀u:(num → int). F(u, i) = G(u, i) ⇔ F(«sum»(u, «e»(n)), i) = G(«sum»(u, «e»(n)), i)",
					},
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						active := b.Assume()
						u := b.FixAs[Fun[Nat, Int]]("u")
						cancel := group.RightCancel.Read(abelian_group.Group.Read(complex_field.AddGroup))
						b.Show(
							"Add or cancel the common value on the unit vector",
							By(
								active,
								basis.At(n),
								add.At(u, b.TermAs[Fun[Nat, Int]]("«e»(n)")),
								cancel.At(
									b.TermAs[Complex]("F(«e»(n), i)"), b.TermAs[Complex]("F(u, i)"), b.TermAs[Complex]("G(u, i)"))))
					}))
				truncated := a.Have(
					"The values agree on the first d entries with zero padding",
					"F(«cut»(x, d), i) = G(«cut»(x, d), i)",
					By(
						origin,
						invariant,
						At(prefixes, a.TermAs[Fun[Fun[Nat, Int], Bool]]("λu:(num → int). F(u, i) = G(u, i)"), x, d)))
				cut := a.TermAs[Fun[Nat, Int]]("«cut»(x, d)")
				a.Show(
					"Restoring the remaining coordinates changes neither value",
					By(Normalized, truncated, dependsF.At(x, cut), dependsG.At(x, cut)))
			})
		}),
})}

// BatchProductByBasis — agreement on pairs of unit vectors makes an
// additive decoder preserve products. Write F for the decoded literal
// product and G for the batch product of the decoded inputs. Extend their
// agreement first along a row of the table and then in the first input.
var BatchProductByBasis = batchProductByBasisThm{family.Add(registry.ProofEntry{
	Name: "BatchProductByBasis",
	Key:  "prop_63870921cb258940",
	Build: family.Theorem(Statement{
		Binders: "∀N d:num. " +
			"∀δ:complex. " +
			"∀γ:(num → num → num → int). " +
			"∀D:((num → int) → num → complex). " +
			"∀x y:(num → int).",
		Hypotheses: []string{
			"∀u v:(num → int). D(«sum»(u, v)) = (λi:num. D(u, i) + D(v, i))",
			"∀u v:(num → int). (∀c:num. c < d ⇒ u(c) = v(c)) ⇒ D(u) = D(v)",
			"∀a b:num. a < d ∧ b < d ⇒ D(γ(a, b)) = «G»(«e»(a), «e»(b))",
		},
		Conclusion: "«F»(x, y) = «G»(x, y)",
		Abbrev: Abbrev{
			{Name: "e", Text: "λa k:num. COND(k = a, int_of_num(1), int_of_num(0))"},
			{Name: "sum", Text: "λu v:(num → int). λk:num. u(k) + v(k)"},
			{Name: "L", Text: "λu v:(num → int). literal_product(γ, d, u, v)"},
			{Name: "F", Text: "λu v:(num → int). D(«L»(u, v))"},
			{Name: "G", Text: "λu v:(num → int). batch_product(N, δ, D(u), D(v))"},
		},
	}, func(
		p *Argument,
		N, d *Expr[Nat],
		δ *Expr[Complex],
		γ *Expr[Fun3[Nat, Nat, Nat, Int]],
		D *Arrow[Fun[Nat, Int], Fun[Nat, Complex]],
		x, y *Arrow[Nat, Int],
		add, depends, table Fact,
	) {
		addFirst := p.Have(
			"Both products distribute over sums in the first input",
			"∀u v:(num → int). "+
				"    «F»(«sum»(u, v), y) = (λi:num. «F»(u, y, i) + «F»(v, y, i)) ∧ "+
				"    «G»(«sum»(u, v), y) = (λi:num. «G»(u, y, i) + «G»(v, y, i))",
			Derive(func(q *Argument) {
				u := q.FixAs[Fun[Nat, Int]]("u")
				v := q.FixAs[Fun[Nat, Int]]("v")
				q.Show(
					"Distribute before decoding in F and after decoding in G",
					By(
						add.At(q.TermAs[Fun[Nat, Int]]("«L»(u, y)"), q.TermAs[Fun[Nat, Int]]("«L»(v, y)")),
						add.At(u, v),
						term_circuit.LiteralProductAdditive.At(γ, d, u, v, y),
						BatchProductAdditive.At(N, δ, D.Apply(u), D.Apply(v), D.Apply(y))))
			}))
		first := p.Have(
			"The first input matters only through its first d entries",
			"∀u v:(num → int). (∀c:num. c < d ⇒ u(c) = v(c)) ⇒ «F»(u, y) = «F»(v, y) ∧ «G»(u, y) = «G»(v, y)",
			Derive(func(q *Argument) {
				u := q.FixAs[Fun[Nat, Int]]("u")
				v := q.FixAs[Fun[Nat, Int]]("v")
				same := q.Assume()
				q.Show(
					"The literal product and the decoded input are unchanged",
					By(same, depends.At(u, v), term_circuit.LiteralProductCongruence.At(γ, d, u, y, v, y)))
			}))
		row := p.Have(
			"Each active unit vector gives agreement for the entire second input",
			"∀a:num. a < d ⇒ «F»(«e»(a), y) = «G»(«e»(a), y)",
			Derive(func(q *Argument) {
				a := q.FixAs[Nat]("a")
				rowIn := q.Assume()
				unit := q.TermAs[Fun[Nat, Int]]("«e»(a)")
				addSecond := q.Have(
					"Both products distribute over sums in the second input",
					"∀u v:(num → int). "+
						"    «F»(«e»(a), «sum»(u, v)) = (λi:num. «F»(«e»(a), u, i) + «F»(«e»(a), v, i)) ∧ "+
						"    «G»(«e»(a), «sum»(u, v)) = (λi:num. «G»(«e»(a), u, i) + «G»(«e»(a), v, i))",
					Derive(func(r *Argument) {
						u := r.FixAs[Fun[Nat, Int]]("u")
						v := r.FixAs[Fun[Nat, Int]]("v")
						r.Show(
							"Distribute with the first factor fixed at the unit vector",
							By(
								add.At(r.TermAs[Fun[Nat, Int]]("«L»(«e»(a), u)"), r.TermAs[Fun[Nat, Int]]("«L»(«e»(a), v)")),
								add.At(u, v),
								term_circuit.LiteralProductAdditive.At(γ, d, unit, u, v),
								BatchProductAdditive.At(N, δ, D.Apply(unit), D.Apply(u), D.Apply(v))))
					}))
				second := q.Have(
					"The second input matters only through its first d entries",
					Statement{
						Binders:    "∀u v:(num → int).",
						Hypotheses: []string{"∀c:num. c < d ⇒ u(c) = v(c)"},
						Conclusion: "«F»(«e»(a), u) = «F»(«e»(a), v) ∧ «G»(«e»(a), u) = «G»(«e»(a), v)",
					},
					Derive(func(r *Argument) {
						u := r.FixAs[Fun[Nat, Int]]("u")
						v := r.FixAs[Fun[Nat, Int]]("v")
						same := r.Assume()
						r.Show(
							"Changing later entries affects neither product",
							By(same, depends.At(u, v), term_circuit.LiteralProductCongruence.At(γ, d, unit, u, unit, v)))
					}))
				column := q.Have(
					"The two products agree at every active column of row a",
					"∀b:num. b < d ⇒ «F»(«e»(a), «e»(b)) = «G»(«e»(a), «e»(b))",
					Derive(func(r *Argument) {
						b := r.FixAs[Nat]("b")
						colIn := r.Assume()
						r.Show(
							"The unit vectors select the given structure constant",
							By(rowIn, colIn, table.At(a, b), term_circuit.LiteralProductBasis.At(γ, d, a, b)))
					}))
				q.Show(
					"Extend agreement from the columns to y",
					By(
						addSecond,
						second,
						column,
						AdditiveAgreementByBasis.At(d,
							q.TermAs[Fun[Fun[Nat, Int], Fun[Nat, Complex]]]("«F»(«e»(a))"),
							q.TermAs[Fun[Fun[Nat, Int], Fun[Nat, Complex]]]("«G»(«e»(a))"),
							y)))
			}))
		p.Show(
			"Extend agreement from the rows to x",
			By(
				addFirst,
				first,
				row,
				AdditiveAgreementByBasis.At(d,
					p.TermAs[Fun[Fun[Nat, Int], Fun[Nat, Complex]]]("λu:(num → int). «F»(u, y)"),
					p.TermAs[Fun[Fun[Nat, Int], Fun[Nat, Complex]]]("λu:(num → int). «G»(u, y)"),
					x)))
	}),
})}
