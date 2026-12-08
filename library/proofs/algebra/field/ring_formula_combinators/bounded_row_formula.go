package ring_formula_combinators

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// boundedPolynomialRowFormula expresses solvability of polynomial column
// equations with bounded weights and residuals by one field formula. The
// input polynomials keep their values when the witness block is assigned.
var boundedPolynomialRowFormula = boundedPolynomialRowFormulaThm{family.Add(registry.ProofEntry{
	Name: "boundedPolynomialRowFormula", Key: "prop_55bb3e4ec44976f7", Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "B", Text: "polynomial_ring(«parameterRing»(𝕌))"},
			{Name: "P", Text: "polynomial_ring(field_ring(F))"},
			{Name: "R", Text: "{i:num|i<r}"},
			{Name: "I", Text: "set_cross(G,{j:num|j<d})"},
			{Name: "J", Text: "set_cross(«R»,{j:num|j<m})"},
			{Name: "N", Text: "card(«I»)+card(«J»)"},
			{Name: "env", Text: "λρ:(num→A). λx:(num→A). fo_update_range(ρ,s,«N»,x)"},
			{Name: "valid", Text: "λx:(num→A). ∀j:num. j<«N» ⇒ x(j)∈F.carrier"},
			{Name: "row", Text: "λρ:(num→A). λu:(B→num→A). λv:(num→num→A). λi:num. " +
				"    «specialized»(field_ring(F),ρ,w(i))=«P».add( " +
				"        module_sum(«P».add,«P».zero,G,λg:B. «P».mul(u(g),«specialized»(field_ring(F),ρ,T(g,i)))),«P».mul( " +
				"            «specialized»(field_ring(F),ρ,q),v(i)))"},
			{Name: "short", Text: "λd:num. λp:(num→A). polynomial_over(F.zero,F.carrier,p) ∧ vec⟨d⟩(F.zero,p)"},
			{Name: "U", Text: "λα:(prod(B,num)→num). λg:B. λj:num. " +
				"    COND(j<d,polynomial_algebra_var(int_ring,s+α((g,j))),«parameterRing»(𝕌).zero)"},
			{Name: "V", Text: "λβ:(prod(num,num)→num). λi:num. λj:num. " +
				"    COND(j<m,polynomial_algebra_var(int_ring,s+β((i,j))),«parameterRing»(𝕌).zero)"},
			{Name: "left", Text: "λα:(prod(B,num)→num). λx:(num→A). λg:B. λj:num. " +
				"    COND(j<d,x(α((g,j))),F.zero)"},
			{Name: "right", Text: "λβ:(prod(num,num)→num). λx:(num→A). λi:num. λj:num. " +
				"    COND(j<m,x(β((i,j))),F.zero)"},
		},
			Binders: "∀F:field_on(A). " +
				"∀s r:num. " +
				"∀G:set(B). " +
				"∀d m:num. " +
				"∀T:(B→num→num→(num→num)→int). " +
				"∀w:(num→num→(num→num)→int). " +
				"∀q:(num→(num→num)→int).",
			Hypotheses: []string{
				"finite(G)",
				"q∈«B».carrier",
				"∀i:num. i<r ⇒ w(i)∈«B».carrier",
				"∀g:B. ∀i:num. g∈G ∧ i<r ⇒ T(g,i)∈«B».carrier",
				"∀ρ x:(num→A). " +
					"    fo_env_ok(F.carrier,𝕌,ρ) ∧ «valid»(x) ⇒ " +
					"    «specialized»(field_ring(F),«env»(ρ,x),q)=«specialized»(field_ring(F),ρ,q) ∧ " +
					"    (∀i:num. " +
					"        i<r ⇒ " +
					"        «specialized»(field_ring(F),«env»(ρ,x),w(i))=«specialized»(field_ring(F),ρ,w(i))) ∧ " +
					"    (∀g:B. ∀i:num. " +
					"        g∈G ∧ i<r ⇒ " +
					"        «specialized»(field_ring(F),«env»(ρ,x),T(g,i))=«specialized»(field_ring(F),ρ,T(g,i)))",
			},
			Conclusion: "∃φ:fo_formula((num→num)→int). " +
				"    polynomial_formula_wf(φ) ∧ " +
				"    (∀ρ:(num→A). " +
				"        fo_env_ok(F.carrier,𝕌,ρ) ⇒ " +
				"        (ring_formula_eval(F,ρ,φ) ⇔ " +
				"            ∃u:(B→num→A). ∃v:(num→num→A). " +
				"                (∀g:B. g∈G ⇒ «short»(d,u(g))) ∧ " +
				"                (∀i:num. i<r ⇒ «short»(m,v(i))) ∧ " +
				"                (∀i:num. i<r ⇒ «row»(ρ,u,v,i))))",
		}, func(
			a *Argument,
			F field.FieldFact[on.F],
			s, r *Expr[Nat],
			G *Expr[Set[B]],
			d, m *Expr[Nat],
			T *Arrow2[B, Nat, coefficientExpression],
			w *Arrow[Nat, coefficientExpression],
			q *Expr[coefficientExpression],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"the matrix has finitely many columns",
				"the modulus is polynomial",
				"the targets are polynomial",
				"the matrix entries are polynomial",
				"the witness slots preserve the input coefficients")
			Fops := a.TermAs[field.FieldOps[A]]("F")
			R := a.TermAs[Set[Nat]]("«R»")
			I := a.TermAs[Set[Prod[B, Nat]]]("«I»")
			J := a.TermAs[Set[Prod[Nat, Nat]]]("«J»")
			N := a.TermAs[Nat]("«N»")
			ld := a.TermAs[Set[Nat]]("{j:num|j<d}")
			rd := a.TermAs[Set[Nat]]("{j:num|j<m}")
			fi := a.Have(
				"the column coefficient positions are finite",
				"finite(«I»)",
				By(h[0], num_segment.FiniteBelowStrict.At(d), finite_set.FiniteProduct.At(G, ld)))
			fj := a.Have(
				"the residual coefficient positions are finite",
				"finite(«J»)",
				By(
					num_segment.FiniteBelowStrict.At(r),
					num_segment.FiniteBelowStrict.At(m),
					finite_set.FiniteProduct.At(R, rd)))
			alpha, leftNumbers := a.ObtainAs[Fun[Prod[B, Nat], Nat]](
				"number the column coefficient positions from zero",
				"∃α:(prod(B,num)→num). injective_on(«I»,α) ∧ (∀p:prod(B,num). p∈«I» ⇒ 0≤α(p) ∧ α(p)<0+card(«I»))",
				By(fi, At(num_segment.FiniteNumberingFrom, I, a.TermAs[Nat]("0"))),
				Named("α"))
			beta, rightNumbers := a.ObtainAs[Fun[Prod[Nat, Nat], Nat]](
				"number the residual coefficient positions after them",
				"∃β:(prod(num,num)→num). "+
					"    injective_on(«J»,β) ∧ (∀p:prod(num,num). p∈«J» ⇒ card(«I»)≤β(p) ∧ β(p)<card(«I»)+card(«J»))",
				By(fj, At(num_segment.FiniteNumberingFrom, J, a.TermAs[Nat]("card(«I»)"))),
				Named("β"))
			columns := a.Conjuncts(
				leftNumbers,
				"the column numbering is one-to-one",
				"it stays below card(«I»)")
			residuals := a.Conjuncts(
				rightNumbers,
				"the residual numbering is one-to-one",
				"it lies from card(«I») on, below «N»")
			below := a.Have(
				"a column address lies below card(«I»)",
				"∀p:prod(B,num). p∈«I» ⇒ α(p)<card(«I»)",
				Derive(func(b *Argument) {
					p := b.FixAs[Prod[B, Nat]]("p")
					in := b.Assume()
					b.Show(
						"the numbering starts at zero",
						ByArith(in, columns[1].At(p)))
				}))
			inBlock := a.Have(
				"a column address lies in the block",
				"∀p:prod(B,num). p∈«I» ⇒ α(p)<«N»",
				Derive(func(b *Argument) {
					p := b.FixAs[Prod[B, Nat]]("p")
					in := b.Assume()
					b.Show(
						"card(«I») is at most «N»",
						ByArith(in, below.At(p)))
				}))
			apart := a.Have(
				"a residual address is no column address",
				"∀p:prod(num,num). p∈«J» ⇒ β(p)∉image(α,«I»)",
				Derive(func(b *Argument) {
					p := b.FixAs[Prod[Nat, Nat]]("p")
					in := b.Assume()
					small := b.Have(
						"a column address lies below card(«I»)",
						"β(p)∈image(α,«I») ⇒ β(p)<card(«I»)",
						BySets(below))
					b.Show(
						"the residual address does not",
						ByArith(in, residuals[1].At(p), small))
				}))
			slots := a.Have(
				"the two numberings are disjoint addresses in one block",
				"injective_on(«I»,α) ∧ "+
					"injective_on(«J»,β) ∧ "+
					"(∀p:prod(B,num). p∈«I» ⇒ α(p)<«N») ∧ "+
					"(∀p:prod(num,num). p∈«J» ⇒ β(p)<«N» ∧ β(p)∉image(α,«I»))",
				By(columns[0], residuals[0], inBlock, residuals[1], apart))
			addresses := a.Conjuncts(
				slots,
				"left addresses are distinct",
				"right addresses are distinct",
				"left addresses are in the block",
				"right addresses are in the block and disjoint from the left")
			leftBound := a.Have(
				"each active column coefficient has an address in the block",
				"∀g:B. ∀j:num. g∈G ∧ j<d ⇒ α((g,j))<«N»",
				Derive(func(b *Argument) {
					g := b.FixAs[B]("g")
					j := b.FixAs[Nat]("j")
					in := b.Assume()
					pair := b.TermAs[Prod[B, Nat]]("(g,j)")
					p := b.Have(
						"this coefficient belongs to the left rectangle",
						"(g,j)∈«I»",
						BySets(in, set_product.InCross.At(G, ld, g, j)))
					b.Show(
						"use its assigned address",
						By(p, addresses[2].At(pair)))
				}))
			rightBound := a.Have(
				"each residual coefficient has an address in the block",
				"∀i j:num. i<r ∧ j<m ⇒ β((i,j))<«N»",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					in := b.Assume()
					pair := b.TermAs[Prod[Nat, Nat]]("(i,j)")
					p := b.Have(
						"this coefficient belongs to the right rectangle",
						"(i,j)∈«J»",
						BySets(in, set_product.InCross.At(R, rd, i, j)))
					b.Show(
						"use the residual address",
						By(p, addresses[3].At(pair)))
				}))
			const leftSem = "«U»(α,g)∈«B».carrier ∧ (∀ρ x:(num→A). «valid»(x) ⇒ " +
				"«specialized»(field_ring(F),«env»(ρ,x),«U»(α,g))=«left»(α,x,g) ∧ «short»(d,«left»(α,x,g)))"
			const rightSem = "«V»(β,i)∈«B».carrier ∧ (∀ρ x:(num→A). «valid»(x) ⇒ " +
				"«specialized»(field_ring(F),«env»(ρ,x),«V»(β,i))=«right»(β,x,i) ∧ «short»(m,«right»(β,x,i)))"
			left := a.Have(
				"the variable polynomial attached to each column reads its bounded coefficients",
				"∀g:B. g∈G ⇒ "+leftSem,
				Derive(func(b *Argument) {
					g := b.FixAs[B]("g")
					active := b.Assume()
					idx := b.TermAs[Fun[Nat, Nat]]("λj:num. α((g,j))")
					bound := b.Have(
						"all the slot indices for this column fit",
						"∀j:num. j<d ⇒ α((g,j))<«N»",
						b.ForEach(func(j *Expr[Nat]) Action { return By(active, leftBound.At(g, j)) }))
					b.Show(
						"read its coefficient variables",
						By(F, bound, At(polynomialWitnessSlots, Fops, s, N, d, idx)))
				}))
			right := a.Have(
				"the variable polynomial for each residual reads its bounded coefficients",
				"∀i:num. i<r ⇒ "+rightSem,
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					active := b.Assume()
					idx := b.TermAs[Fun[Nat, Nat]]("λj:num. β((i,j))")
					bound := b.Have(
						"all the slot indices for this residual fit",
						"∀j:num. j<m ⇒ β((i,j))<«N»",
						b.ForEach(func(j *Expr[Nat]) Action { return By(active, rightBound.At(i, j)) }))
					b.Show(
						"read its coefficient variables",
						By(F, bound, At(polynomialWitnessSlots, Fops, s, N, m, idx)))
				}))
			const leftWords = "λg:B. «specialized»(field_ring(F),«env»(ρ,x),«U»(α,g))"
			const rightWords = "λi:num. «specialized»(field_ring(F),«env»(ρ,x),«V»(β,i))"
			const symbolicRows = "(∀i:num. i<r ⇒ «row»(«env»(ρ,x)," + leftWords + "," + rightWords + ",i))"
			U := a.TermAs[Fun[B, coefficientExpression]]("«U»(α)")
			V := a.TermAs[Fun[Nat, coefficientExpression]]("«V»(β)")
			phi, compiled := a.ObtainAs[first_order.Formula[IntegerPolynomial]](
				"compile the symbolic rows with coefficient variables in the witness block",
				"∃φ:fo_formula((num→num)→int). polynomial_formula_wf(φ) ∧ (∀ρ:(num→A). fo_env_ok(F.carrier,𝕌,ρ) ⇒ (ring_formula_eval(F,ρ,φ) ⇔ ∃x:(num→A). «valid»(x) ∧ "+symbolicRows+"))",
				By(
					F,
					h[0],
					h[1],
					h[2],
					h[3],
					left,
					right,
					At(QuantifiedPolynomialRows, Fops, s, N, r, G, T, U, w, V, q)))
			leftAt := a.Have(
				"the left variable coefficients specialize at this assignment",
				Statement{
					Binders: "∀ρ x:(num → A). ∀g:B.",
					Hypotheses: []string{
						"«valid»(x)",
						"g ∈ G",
					},
					Conclusion: "«specialized»(field_ring(F),«env»(ρ, x), «U»(α, g)) = «left»(α, x, g) ∧ " +
						"«short»(d, «left»(α, x, g))",
				},
				Derive(func(b *Argument) {
					rho := b.FixAs[Fun[Nat, A]]("ρ")
					x := b.FixAs[Fun[Nat, A]]("x")
					idx := b.FixAs[B]("g")
					active := b.Assume()
					specializes := b.Have(
						"this polynomial reads its witness at every valid tuple",
						Statement{
							Binders: "∀ρ x:(num → A).",
							Hypotheses: []string{
								"«valid»(x)",
							},
							Conclusion: "«specialized»(field_ring(F), «env»(ρ, x), «U»(α, g)) = «left»(α, x, g) ∧ " +
								"«short»(d, «left»(α, x, g))",
						},
						By(active, left.At(idx)))
					b.Show(
						"read it at the given assignment",
						By(active, specializes.At(rho, x)))
				}))
			rightAt := a.Have(
				"the right variable coefficients specialize at this assignment",
				Statement{
					Binders: "∀ρ x:(num → A). ∀i:num.",
					Hypotheses: []string{
						"«valid»(x)",
						"i < r",
					},
					Conclusion: "«specialized»(field_ring(F),«env»(ρ, x), «V»(β, i)) = «right»(β, x, i) ∧ " +
						"«short»(m, «right»(β, x, i))",
				},
				Derive(func(b *Argument) {
					rho := b.FixAs[Fun[Nat, A]]("ρ")
					x := b.FixAs[Fun[Nat, A]]("x")
					idx := b.FixAs[Nat]("i")
					active := b.Assume()
					specializes := b.Have(
						"this polynomial reads its witness at every valid tuple",
						Statement{
							Binders: "∀ρ x:(num → A).",
							Hypotheses: []string{
								"«valid»(x)",
							},
							Conclusion: "«specialized»(field_ring(F),«env»(ρ, x), «V»(β, i)) = «right»(β, x, i) ∧ " +
								"«short»(m, «right»(β, x, i))",
						},
						By(active, right.At(idx)))
					b.Show(
						"read it at the given assignment",
						By(active, specializes.At(rho, x)))
				}))
			const matching = "(∀g:B. g∈G ⇒ «left»(α,x,g)=u(g)) ∧ (∀i:num. i<r ⇒ «right»(β,x,i)=v(i))"
			rows := a.Have(
				"the symbolic rows read exactly the bounded rows for any represented witnesses",
				"∀ρ x:(num→A). ∀u:(B→num→A). ∀v:(num→num→A). fo_env_ok(F.carrier,𝕌,ρ) ∧ «valid»(x) ∧ "+matching+" ⇒ ("+symbolicRows+" ⇔ (∀i:num. i<r ⇒ «row»(ρ,u,v,i)))",
				Derive(func(b *Argument) {
					rho := b.FixAs[Fun[Nat, A]]("ρ")
					x := b.FixAs[Fun[Nat, A]]("x")
					b.FixAs[Fun[B, Fun[Nat, A]]]("u")
					b.FixAs[Fun[Nat, Fun[Nat, A]]]("v")
					data := b.Assume()
					rep := b.Conjuncts(
						data,
						"the outer assignment is admissible",
						"the tuple has field values",
						"the left polynomials are represented",
						"the right polynomials are represented")
					fixed := b.Have(
						"the input values do not depend on the assigned witness coefficients",
						"«specialized»(field_ring(F),«env»(ρ,x),q)=«specialized»(field_ring(F),ρ,q) ∧ "+
							"(∀i:num. "+
							"    i<r ⇒ «specialized»(field_ring(F),«env»(ρ,x),w(i))=«specialized»(field_ring(F),ρ,w(i))) ∧ "+
							"(∀g:B. ∀i:num. "+
							"    g∈G ∧ i<r ⇒ "+
							"    «specialized»(field_ring(F),«env»(ρ,x),T(g,i))=«specialized»(field_ring(F),ρ,T(g,i)))",
						By(data, h[4].At(rho, x)))
					fixedParts := b.Conjuncts(
						fixed,
						"the modulus has the same value",
						"every target has the same value",
						"every column entry has the same value")
					row := b.Have(
						"each symbolic row reads its numerical polynomial equation",
						"∀i:num. i<r ⇒ («row»(«env»(ρ,x),"+leftWords+","+rightWords+",i) ⇔ «row»(ρ,u,v,i))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							active := c.Assume()
							const ls = "λg:B. " +
								"«P».mul(«specialized»(field_ring(F),«env»(ρ,x),«U»(α,g)),«specialized»(field_ring(F),«env»(ρ,x),T(g,i)))"
							const rs = "λg:B. «P».mul(u(g),«specialized»(field_ring(F),ρ,T(g,i)))"
							equal := c.Have(
								"each specialized summand has its original input and its represented coefficient",
								"∀g:B. g∈G ⇒ ("+ls+")(g)=("+rs+")(g)",
								c.ForEach(func(g *Expr[B]) Action {
									return By(rep[1], rep[2].At(g), active, leftAt.At(rho, x, g), fixedParts[2].At(g, i))
								}))
							sum := c.Have(
								"summing these equal terms gives equal polynomial rows",
								"module_sum(«P».add,«P».zero,G,"+ls+")=module_sum(«P».add,«P».zero,G,"+rs+")",
								By(
									equal,
									finite_sum.ModuleSumCongruence.At(
										c.TermAs[Op[Fun[Nat, A]]]("«P».add"),
										c.TermAs[Fun[Nat, A]]("«P».zero"),
										G,
										c.TermAs[Fun[B, Fun[Nat, A]]](ls),
										c.TermAs[Fun[B, Fun[Nat, A]]](rs))))
							c.Show(
								"the target, column sum and modulus term agree",
								By(rep[1], rep[3].At(i), active, sum, rightAt.At(rho, x, i), fixedParts[0], fixedParts[1].At(i)))
						}))
					b.Iff()
					b.Forward(
						"read the polynomial equation at each admissible row",
						func(c *Argument, sym Fact) {
							c.Show(
								"use the row equivalence at this index",
								c.ForEach(func(i *Expr[Nat]) Action { return By(sym.At(i), row.At(i)) }))
						})
					b.Backward(
						"read the symbolic equation at each admissible row",
						func(c *Argument, actual Fact) {
							c.Show(
								"use the converse row equivalence at this index",
								c.ForEach(func(i *Expr[Nat]) Action { return By(actual.At(i), row.At(i)) }))
						})
				}))
			const bounds = "(∀g:B. g∈G ⇒ «short»(d,u(g))) ∧ (∀i:num. i<r ⇒ «short»(m,v(i)))"
			const solve = "∃u:(B→num→A). ∃v:(num→num→A). " + bounds + " ∧ (∀i:num. i<r ⇒ «row»(ρ,u,v,i))"
			semantic := a.Have(
				"the formula is equivalent to existence of bounded polynomial witnesses",
				"∀ρ:(num→A). fo_env_ok(F.carrier,𝕌,ρ) ⇒ (ring_formula_eval(F,ρ,φ) ⇔ "+solve+")",
				Derive(func(b *Argument) {
					rho := b.FixAs[Fun[Nat, A]]("ρ")
					env := b.Assume()
					compiledAt := b.Have(
						"at this environment the formula supplies the symbolic row witness",
						"ring_formula_eval(F,ρ,φ) ⇔ ∃x:(num→A). «valid»(x) ∧ "+symbolicRows,
						By(env, compiled))
					b.Iff()
					b.Forward(
						"read bounded polynomial witnesses from the quantified coefficient slots",
						func(c *Argument, holds Fact) {
							x, data := c.ObtainAs[Fun[Nat, A]](
								"obtain the field tuple satisfying the symbolic rows",
								"∃x:(num→A). «valid»(x) ∧ "+symbolicRows,
								By(holds, compiledAt))
							u := c.TermAs[Fun[B, Fun[Nat, A]]]("«left»(α,x)")
							v := c.TermAs[Fun[Nat, Fun[Nat, A]]]("«right»(β,x)")
							ul := c.Have(
								"every decoded column coefficient family gives a bounded polynomial",
								"∀g:B. g∈G ⇒ «short»(d,«left»(α,x,g))",
								c.ForEach(func(g *Expr[B]) Action { return By(data, leftAt.At(rho, x, g)) }))
							vr := c.Have(
								"each decoded residual polynomial has its prescribed bound",
								"∀i:num. i<r ⇒ «short»(m,«right»(β,x,i))",
								c.ForEach(func(i *Expr[Nat]) Action { return By(data, rightAt.At(rho, x, i)) }))
							eq := c.Have(
								"the decoded polynomials solve every row",
								"∀i:num. i<r ⇒ «row»(ρ,«left»(α,x),«right»(β,x),i)",
								By(env, data, rows.At(rho, x, u, v)))
							c.Show(
								"use the polynomial families read from the tuple",
								Witness(u),
								Witness(v),
								By(ul, vr, eq))
						})
					b.Backward(
						"pack polynomial witnesses into the quantified tuple",
						func(c *Argument, solution Fact) {
							u, v, data := c.Unpack2As[Fun[B, Fun[Nat, A]], Fun[Nat, Fun[Nat, A]]](solution, "u", "v")
							sizes := c.Conjuncts(
								data,
								"the chosen column witnesses are bounded",
								"the chosen residual witnesses are bounded",
								"the polynomial witnesses solve every row")
							boundedRows := c.Have(
								"the residual polynomials are bounded on the row set",
								"∀i:num. i∈«R» ⇒ «short»(m,v(i))",
								BySets(sizes[1]))
							packed := c.Have(
								"one field tuple represents both families on their active sets",
								"∃x:(num→A). "+
									"    fo_env_ok(F.carrier,𝕌,x) ∧ "+
									"    (∀g:B. g∈G ⇒ «left»(α,x,g)=u(g)) ∧ "+
									"    (∀i:num. i∈«R» ⇒ «right»(β,x,i)=v(i))",
								By(
									F,
									addresses[0],
									addresses[1],
									apart,
									sizes[0],
									boundedRows,
									At(packPolynomialWitnesses, Fops, G, R, d, m, alpha, beta, u, v)))
							x, rep := c.UnpackAs[Fun[Nat, A]](packed, "x")
							rr := c.Have(
								"the tuple represents each residual coefficient sequence",
								"∀i:num. i<r ⇒ «right»(β,x,i)=v(i)",
								BySets(rep))
							ok := c.Have(
								"the packed tuple is carrier-valued on the quantified range",
								"«valid»(x)",
								BySets(rep, first_order.EnvOKDef))
							eq := c.Have(
								"the tuple satisfies the symbolic equations",
								symbolicRows,
								By(env, ok, rep, rr, sizes[2], rows.At(rho, x, u, v)))
							witness := c.Have(
								"the tuple witnesses the existential coefficient system",
								"∃x:(num→A). «valid»(x) ∧ "+symbolicRows,
								Witness(x),
								By(ok, eq))
							c.Show(
								"the quantified formula holds",
								By(compiledAt, witness))
						})
				}))
			a.Show(
				"use the quantified polynomial row formula",
				Witness(phi),
				By(compiled, semantic))
		}),
})}
