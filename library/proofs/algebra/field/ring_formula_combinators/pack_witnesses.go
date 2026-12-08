package ring_formula_combinators

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// packPolynomialWitnesses puts two bounded families of polynomials into a
// single carrier-valued tuple, using disjoint injective coefficient addresses.
// Empty families and zero-length polynomials require no slots.
var packPolynomialWitnesses = packPolynomialWitnessesThm{family.Add(registry.ProofEntry{
	Name: "packPolynomialWitnesses", Key: "prop_2b6c79bf0278cec1", Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "I", Text: "set_cross(G,{j:num | j<d})"},
			{Name: "J", Text: "set_cross(E,{j:num | j<m})"},
			{Name: "left", Text: "λx:(num→A). λg:B. λj:num. COND(j<d,x(α((g,j))),F.zero)"},
			{Name: "right", Text: "λx:(num→A). λe:C. λj:num. COND(j<m,x(β((e,j))),F.zero)"},
		},
			Binders: "∀F:field_on(A). " +
				"∀G:set(B). " +
				"∀E:set(C). " +
				"∀d m:num. " +
				"∀α:(prod(B,num)→num). " +
				"∀β:(prod(C,num)→num). " +
				"∀u:(B→num→A). " +
				"∀v:(C→num→A).",
			Hypotheses: []string{
				"injective_on(«I»,α)",
				"injective_on(«J»,β)",
				"∀p:prod(C,num). p∈«J» ⇒ β(p)∉image(α,«I»)",
				"∀g:B. g∈G ⇒ polynomial_over(F.zero,F.carrier,u(g)) ∧ vec⟨d⟩(F.zero,u(g))",
				"∀e:C. e∈E ⇒ polynomial_over(F.zero,F.carrier,v(e)) ∧ vec⟨m⟩(F.zero,v(e))",
			},
			Conclusion: "∃x:(num→A). " +
				"    fo_env_ok(F.carrier,𝕌,x) ∧ (∀g:B. g∈G ⇒ «left»(x,g)=u(g)) ∧ (∀e:C. e∈E ⇒ «right»(x,e)=v(e))",
		}, func(
			a *Argument,
			F field.FieldFact[on.F],
			G *Expr[Set[B]],
			E *Expr[Set[C]],
			d, m *Expr[Nat],
			α *Arrow[Prod[B, Nat], Nat],
			β *Arrow[Prod[C, Nat], Nat],
			u *Arrow2[B, Nat, A],
			v *Arrow2[C, Nat, A],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"the left coefficient addresses are injective",
				"the right coefficient addresses are injective",
				"the two sets of addresses are disjoint",
				"the first polynomial family is bounded",
				"the second polynomial family is bounded")
			I := a.TermAs[Set[Prod[B, Nat]]]("«I»")
			J := a.TermAs[Set[Prod[C, Nat]]]("«J»")
			lb := a.TermAs[Set[Nat]]("{j:num|j<d}")
			rb := a.TermAs[Set[Nat]]("{j:num|j<m}")
			z := a.TermAs[A]("F.zero")
			K := a.TermAs[Set[A]]("F.carrier")
			Fops := a.TermAs[field.FieldOps[A]]("F")
			const cellL = "inverse_on(«I»,α,l)"
			const cellR = "inverse_on(«J»,β,l)"
			const selector = "λl:num. COND(l∈image(α,«I»),u(fst(" + cellL + "),snd(" + cellL + ")),COND(l∈image(β,«J»),v(fst(" + cellR + "),snd(" + cellR + ")),F.zero))"
			def := a.Let("x", a.Term(selector))
			x := a.TermAs[Fun[Nat, A]]("x")
			leftValues := a.Have(
				"all coefficients of the first family are field elements",
				"∀g:B. ∀j:num. g∈G ⇒ u(g,j)∈F.carrier",
				Derive(func(b *Argument) {
					g := b.FixAs[B]("g")
					b.FixAs[Nat]("j")
					active := b.Assume()
					b.Show(
						"read the coefficient of this field polynomial",
						By(active, h[3].At(g), polynomial.PolynomialOverDef.At(z, K, b.TermAs[Fun[Nat, A]]("u(g)"))))
				}))
			rightValues := a.Have(
				"all coefficients of the second family are field elements",
				"∀e:C. ∀j:num. e∈E ⇒ v(e,j)∈F.carrier",
				Derive(func(b *Argument) {
					e := b.FixAs[C]("e")
					b.FixAs[Nat]("j")
					active := b.Assume()
					b.Show(
						"read the coefficient of the second polynomial",
						By(active, h[4].At(e), polynomial.PolynomialOverDef.At(z, K, b.TermAs[Fun[Nat, A]]("v(e)"))))
				}))
			values := a.Have(
				"the extended tuple takes field values everywhere",
				"fo_env_ok(F.carrier,𝕌,x)",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(first_order.EnvOKDef)))
					l := b.FixAs[Nat]("l")
					b.Cases(b.Term("l∈image(α,«I»)"))
					b.When(
						"this is a coefficient of a left polynomial",
						func(c *Argument, inside Fact) {
							p := c.TermAs[Prod[B, Nat]](cellL)
							g := c.TermAs[B]("fst(" + cellL + ")")
							j := c.TermAs[Nat]("snd(" + cellL + ")")
							in := c.Have(
								"its preimage identifies a left row in range",
								"fst("+cellL+")∈G",
								By(inside, functions.InverseOnIn.At(I, α, l), set_product.InCrossProjections.At(G, lb, p)))
							c.Show(
								"read the field element in the first family",
								By(def, inside, in, leftValues.At(g, j)))
						})
					b.Otherwise(
						"the address is outside the first family",
						func(c *Argument, notLeft Fact) {
							c.Cases(c.Term("l∈image(β,«J»)"))
							c.When(
								"the second family uses this address",
								func(q *Argument, inside Fact) {
									p := q.TermAs[Prod[C, Nat]](cellR)
									e := q.TermAs[C]("fst(" + cellR + ")")
									j := q.TermAs[Nat]("snd(" + cellR + ")")
									in := q.Have(
										"its preimage identifies a right row in range",
										"fst("+cellR+")∈E",
										By(inside, functions.InverseOnIn.At(J, β, l), set_product.InCrossProjections.At(E, rb, p)))
									q.Show(
										"read the field element in the second family",
										By(def, notLeft, inside, in, rightValues.At(e, j)))
								})
							c.Otherwise(
								"no coefficient has this address",
								func(q *Argument, outside Fact) {
									q.Show(
										"the unassigned tuple value is zero",
										By(
											def,
											notLeft,
											outside,
											field.RingOn.Read(F),
											comm_ring.ZeroIn.At(q.TermAs[module_record.RingOps[A]]("field_ring(F)")),
											field.FieldRingDef.At(Fops)))
								})
						})
				}))
			left := a.Have(
				"reading the left slots recovers each polynomial",
				"∀g:B. g∈G ⇒ «left»(x,g)=u(g)",
				Derive(func(b *Argument) {
					row := b.FixAs[B]("g")
					active := b.Assume()
					pol := b.TermAs[Fun[Nat, A]]("u(g)")
					padding := b.Have(
						"this polynomial is zero past its bound",
						"∀j:num. d≤j ⇒ u(g,j)=F.zero",
						By(active, h[3].At(row), vec_space.VecDef.AsFact().At(z, d, pol)))
					b.Show(
						"compare one coefficient at a time",
						Funext(),
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							c.Cases(c.Term("j<d"))
							c.When(
								"this coefficient has an assigned address",
								func(q *Argument, inside Fact) {
									pair := q.TermAs[Prod[B, Nat]]("(g,j)")
									member := q.Have(
										"the row and degree give an active coefficient",
										"(g,j)∈«I»",
										BySets(active, inside, set_product.InCross.At(G, lb, row, j)))
									used := q.Have(
										"the coefficient address occurs in the image",
										"α((g,j))∈image(α,«I»)",
										By(member, set_image.FunInImage.At(α, I, pair)))
									back := q.Have(
										"the inverse address recovers this row and degree",
										"inverse_on(«I»,α,α((g,j)))=(g,j)",
										By(h[0], member, functions.InverseOnLeft.At(I, α, pair)))
									q.Show(
										"read the original coefficient",
										By(def, inside, used, back, pairs.Fst.At(row, j), pairs.Snd.At(row, j)))
								})
							c.Otherwise(
								"the polynomial is zero above its bound",
								func(q *Argument, out Fact) {
									past := q.Have(
										"this degree reaches the padding",
										"d≤j",
										ByArith(out))
									q.Show(
										"both coefficients are zero",
										By(out, past, padding.At(j)))
								})
						}))
				}))
			right := a.Have(
				"reading the right slots recovers each polynomial",
				"∀e:C. e∈E ⇒ «right»(x,e)=v(e)",
				Derive(func(b *Argument) {
					row := b.FixAs[C]("e")
					active := b.Assume()
					pol := b.TermAs[Fun[Nat, A]]("v(e)")
					padding := b.Have(
						"this polynomial is zero past its bound",
						"∀j:num. m≤j ⇒ v(e,j)=F.zero",
						By(active, h[4].At(row), vec_space.VecDef.AsFact().At(z, m, pol)))
					b.Show(
						"compare one coefficient at a time",
						Funext(),
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							c.Cases(c.Term("j<m"))
							c.When(
								"this coefficient has an assigned address",
								func(q *Argument, inside Fact) {
									pair := q.TermAs[Prod[C, Nat]]("(e,j)")
									member := q.Have(
										"the row and degree give an active coefficient",
										"(e,j)∈«J»",
										BySets(active, inside, set_product.InCross.At(E, rb, row, j)))
									used := q.Have(
										"the coefficient address occurs in the image",
										"β((e,j))∈image(β,«J»)",
										By(member, set_image.FunInImage.At(β, J, pair)))
									opposite := q.Have(
										"this right slot was not used by the first family",
										"β((e,j))∉image(α,«I»)",
										By(member, h[2].At(pair)))
									back := q.Have(
										"the inverse address recovers this row and degree",
										"inverse_on(«J»,β,β((e,j)))=(e,j)",
										By(h[1], member, functions.InverseOnLeft.At(J, β, pair)))
									q.Show(
										"read the original coefficient",
										By(def, inside, used, opposite, back, pairs.Fst.At(row, j), pairs.Snd.At(row, j)))
								})
							c.Otherwise(
								"the polynomial is zero above its bound",
								func(q *Argument, out Fact) {
									past := q.Have(
										"this degree reaches the padding",
										"m≤j",
										ByArith(out))
									q.Show(
										"both coefficients are zero",
										By(out, past, padding.At(j)))
								})
						}))
				}))
			a.Show(
				"the extended field tuple represents both polynomial families",
				Witness(x),
				By(values, left, right))
		}),
})}
