package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// Attaching readings to the left of a product puts the new variables after D.
// Keep the original C variables fixed and move the new block ahead of D.
func probeProductRotation(ctx *Script) (*GoalStackNode, *GoalStackNode) {
	extend := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C D H B:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f g:((num → num) → num).",
		Hypotheses: []string{
			"C.arity ≤ H.arity",
			"B.arity = H.arity + D.arity",
			"∀i:num. i < H.arity ⇒ H.alphabet(i) = B.alphabet(«keep»(i)) ∧ H.sector(i) = B.sector(«keep»(i))",
			"∀i:num. " +
				"    i < D.arity ⇒ D.alphabet(i) = B.alphabet(C.arity + i) ∧ D.sector(i) = B.sector(C.arity + i)",
		},
		Conclusion: "C.arity ≤ «afterH».arity ∧ " +
			"«afterB».arity = «afterH».arity + D.arity ∧ " +
			"(∀i:num. " +
			"    i < «afterH».arity ⇒ " +
			"    «afterH».alphabet(i) = «afterB».alphabet(«keep»(i)) ∧ " +
			"    «afterH».sector(i) = «afterB».sector(«keep»(i))) ∧ " +
			"(∀i:num. " +
			"    i < D.arity ⇒ " +
			"    D.alphabet(i) = «afterB».alphabet(C.arity + i) ∧ D.sector(i) = «afterB».sector(C.arity + i))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C, D, H, B *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			layout Fact) {
			left := a.Have(
				"the enlarged left context still skips the right block",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < «afterH».arity",
					},
					Conclusion: "«afterH».alphabet(i) = «afterB».alphabet(«keep»(i)) ∧ " +
						"«afterH».sector(i) = «afterB».sector(«keep»(i))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i < C.arity"))
					b.When(
						"an original left variable",
						func(c *Argument, old Fact) {
							c.Show(
								"its index stays fixed",
								Simp(
									Fwd(cone_probe.ProbeAttachDef),
									Fwd(cone_context.ConeArityDef),
									Fwd(cone_context.ConeAlphabetDef),
									Fwd(cone_context.ConeSectorDef)),
								ByArith(old, layout))
						})
					b.Otherwise(
						"a probe variable",
						func(c *Argument, extra Fact) {
							c.Do(Simp(
								Fwd(cone_probe.ProbeAttachDef),
								Fwd(cone_context.ConeArityDef),
								Fwd(cone_context.ConeAlphabetDef),
								Fwd(cone_context.ConeSectorDef)))
							c.Cases(c.TermAs[Bool]("i < H.arity"))
							c.When(
								"an earlier probe",
								func(d *Argument, prior Fact) {
									d.Show(
										"the old offset still applies",
										ByArith(extra, prior, layout))
								})
							c.Otherwise(
								"the new probe",
								func(d *Argument, next Fact) {
									d.Show(
										"both attachments use the same position in the probe",
										ByArith(extra, next, layout))
								})
						})
				}))
			right := a.Have(
				"the original right variables stay in place",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < D.arity",
					},
					Conclusion: "D.alphabet(i) = «afterB».alphabet(C.arity + i) ∧ " +
						"D.sector(i) = «afterB».sector(C.arity + i)",
				},
				StripQuant(),
				Simp(
					Fwd(cone_probe.ProbeAttachDef),
					Fwd(cone_context.ConeAlphabetDef),
					Fwd(cone_context.ConeSectorDef)),
				ByArith(layout))
			counts := a.Have(
				"the probe adds the same number of variables on each side",
				"C.arity ≤ «afterH».arity ∧ «afterB».arity = «afterH».arity + D.arity",
				Simp(Fwd(cone_probe.ProbeAttachDef), Fwd(cone_context.ConeArityDef)),
				ByArith(layout))
			a.Show(
				"the enlarged contexts have the required coordinates",
				By(counts, left, right))
		})
	base := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). ∀C D E:cone_context(A).",
		Hypotheses: []string{
			"E.arity = cone_product(K, C, D).arity",
			"E.alphabet = cone_product(K, C, D).alphabet",
			"E.sector = cone_product(K, C, D).sector",
			"E.legs = cone_product(K, C, D).legs",
			"E.site = cone_product(K, C, D).site",
		},
		Conclusion: "C.arity ≤ C.arity ∧ " +
			"E.arity = C.arity + D.arity ∧ " +
			"(∀i:num. " +
			"    i < C.arity ⇒ C.alphabet(i) = E.alphabet(«keep»(i)) ∧ C.sector(i) = E.sector(«keep»(i))) ∧ " +
			"(∀i:num. " +
			"    i < D.arity ⇒ D.alphabet(i) = E.alphabet(C.arity + i) ∧ D.sector(i) = E.sector(C.arity + i))",
	},
		func(a *Argument, K *Expr[FieldOps[A]], C, D, E *Expr[ConeContext[A]], product Fact) {
			left := a.Have(
				"left variables form the first block",
				"∀i:num. i < C.arity ⇒ C.alphabet(i) = E.alphabet(«keep»(i)) ∧ C.sector(i) = E.sector(«keep»(i))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					inside := b.Assume()
					b.Show(
						"the product reads the original coordinate",
						Simp(
							Fwd(product),
							Fwd(cone_product.ConeProductDef),
							Fwd(cone_context.ConeAlphabetDef),
							Fwd(cone_context.ConeSectorDef)),
						ByArith(inside))
				}))
			right := a.Have(
				"right variables follow the left block",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < D.arity",
					},
					Conclusion: "D.alphabet(i) = E.alphabet(C.arity + i) ∧ D.sector(i) = E.sector(C.arity + i)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					inside := b.Assume()
					b.Show(
						"the product subtracts the length of the left block",
						Simp(
							Fwd(product),
							Fwd(cone_product.ConeProductDef),
							Fwd(cone_context.ConeAlphabetDef),
							Fwd(cone_context.ConeSectorDef)),
						ByArith(inside))
				}))
			counts := a.Have(
				"the product concatenates the two blocks",
				"C.arity ≤ C.arity ∧ E.arity = C.arity + D.arity",
				Simp(Fwd(product), Fwd(cone_product.ConeProductDef), Fwd(cone_context.ConeArityDef)),
				ByArith())
			a.Show(
				"the original product has the required coordinates",
				By(counts, left, right))
		})
	list := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C D E:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀k:num.",
		Hypotheses: []string{
			"E.arity = cone_product(K, C, D).arity",
			"E.alphabet = cone_product(K, C, D).alphabet",
			"E.sector = cone_product(K, C, D).sector",
			"E.legs = cone_product(K, C, D).legs",
			"E.site = cone_product(K, C, D).site",
		},
		Conclusion: "C.arity ≤ «attached».arity ∧ " +
			"«full».arity = «attached».arity + D.arity ∧ " +
			"(∀i:num. " +
			"    i < «attached».arity ⇒ " +
			"    «attached».alphabet(i) = «full».alphabet(«keep»(i)) ∧ " +
			"    «attached».sector(i) = «full».sector(«keep»(i))) ∧ " +
			"(∀i:num. " +
			"    i < D.arity ⇒ " +
			"    D.alphabet(i) = «full».alphabet(C.arity + i) ∧ D.sector(i) = «full».sector(C.arity + i))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C, D, E *Expr[ConeContext[A]],
			F *Arrow[Nat, ConeProbe[A]],
			f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
			k *Expr[Nat],
			product Fact) {
			a.Induct(k)
			a.Base(
				"the empty list keeps the original product",
				func(b *Argument) {
					left := b.Have(
						"no probe changes C",
						"probe_list_attach(K, C, F, f, 0) = C",
						By(ProbeListAttachDef))
					both := b.Have(
						"no probe changes E",
						"probe_list_attach(K, E, F, g, 0) = E",
						By(ProbeListAttachDef))
					b.Show(
						"use the two original coordinate blocks",
						left.Rw(),
						both.Rw(),
						By(product, At(base, K, C, D, E)))
				})
			a.Step(
				"append the same reading to the left context and the product",
				func(b *Argument, previous Fact) {
					left := b.Have(
						"extend the left context",
						"probe_list_attach(K, C, F, f, suc(k)) = "+
							"probe_attach(K, «attached», F(k), λx:(num → num). f(k, «old»(x)))",
						By(ProbeListAttachDef))
					both := b.Have(
						"extend the product",
						"probe_list_attach(K, E, F, g, suc(k)) = "+
							"probe_attach(K, «full», F(k), λx:(num → num). g(k, «forget»(x)))",
						By(ProbeListAttachDef))
					b.Show(
						"the new variables again skip exactly the right block",
						left.Rw(),
						both.Rw(),
						By(
							previous,
							At(
								extend,
								K,
								C,
								D,
								b.TermAs[ConeContext[A]]("«attached»"),
								b.TermAs[ConeContext[A]]("«full»"),
								F.Apply(k),
								b.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). f(k, «old»(x))"),
								b.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). g(k, «forget»(x))"))))
				})
		})
	coordinates := ctx.Lemma("∀C:cone_context(A). ∀x:(num → num). "+
		"    x ∈ cone_assignments(C) ⇔ "+
		"    (∀i:num. i < C.arity ⇒ x(i) ∈ C.alphabet(i)) ∧ (∀i:num. ¬(i < C.arity) ⇒ x(i) = 0)",
		func(a *Argument, C *Expr[ConeContext[A]], x *Arrow[Nat, Nat]) {
			a.Show(
				"an assignment has allowed labels and vanishes outside the context",
				Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets())
		})
	reindex := ctx.Lemma(Statement{
		Binders: "∀P B:cone_context(A). ∀σ x:(num → num).",
		Hypotheses: []string{
			"∀i:num. " +
				"    (i < P.arity ⇔ σ(i) < B.arity) ∧ " +
				"    (i < P.arity ⇒ P.alphabet(i) = B.alphabet(σ(i)) ∧ P.sector(i) = B.sector(σ(i)))",
			"x ∈ cone_assignments(B)",
		},
		Conclusion: "(λi:num. x(σ(i))) ∈ cone_assignments(P)",
	},
		func(a *Argument, P, B *Expr[ConeContext[A]], σ, x *Arrow[Nat, Nat], layout, valid Fact) {
			labels := a.Have(
				"read off the coordinate conditions in B",
				"(∀i:num. i < B.arity ⇒ x(i) ∈ B.alphabet(i)) ∧ (∀i:num. ¬(i < B.arity) ⇒ x(i) = 0)",
				By(valid, At(coordinates, B, x)))
			a.Show(
				"the reindexed assignment meets both conditions in P",
				By(labels, layout, At(coordinates, P, a.TermAs[Fun[Nat, Nat]]("λi:num. x(σ(i))"))))
		})
	within := ctx.Lemma(Statement{
		Binders: "∀P B:cone_context(A). ∀σ:(num → num). ∀J:prod(real, real). ∀x y:(num → num). ∀i:num.",
		Hypotheses: []string{
			"∀i:num. " +
				"    (i < P.arity ⇔ σ(i) < B.arity) ∧ " +
				"    (i < P.arity ⇒ P.alphabet(i) = B.alphabet(σ(i)) ∧ P.sector(i) = B.sector(σ(i)))",
			"∀i:num. i < B.arity ∧ sector_within(B.sector(i), J) ⇒ x(i) = y(i)",
			"i < P.arity",
			"sector_within(P.sector(i), J)",
		},
		Conclusion: "x(σ(i)) = y(σ(i))",
	},
		func(
			a *Argument,
			P, B *Expr[ConeContext[A]],
			σ *Arrow[Nat, Nat],
			J *Expr[Prod[Real, Real]],
			x, y *Arrow[Nat, Nat],
			i *Expr[Nat],
			layout, agree, inside, sector Fact) {
			a.Show(
				"the corresponding variable lies in the same sector",
				By(Normalized, layout.At(i), agree.At(a.TermAs[Nat]("σ(i)")), inside, sector))
		})
	triangular := ctx.Lemma(Statement{
		Binders: "∀P B:cone_context(A). ∀σ τ:(num → num).",
		Hypotheses: []string{
			"∀i:num. " +
				"    (i < P.arity ⇔ σ(i) < B.arity) ∧ " +
				"    (i < P.arity ⇒ P.alphabet(i) = B.alphabet(σ(i)) ∧ P.sector(i) = B.sector(σ(i)))",
			"∀i:num. σ(τ(i)) = i ∧ τ(σ(i)) = i",
		},
		Conclusion: "cone_triangular(P, B, λx:(num → num). λi:num. x(σ(i)))",
	},
		func(a *Argument, P, B *Expr[ConeContext[A]], σ, τ *Arrow[Nat, Nat], layout, inverse Fact) {
			back := a.Have(
				"the inverse permutation also preserves alphabets and sectors",
				"∀i:num. "+
					"    (i < B.arity ⇔ τ(i) < P.arity) ∧ "+
					"    (i < B.arity ⇒ B.alphabet(i) = P.alphabet(τ(i)) ∧ B.sector(i) = P.sector(τ(i)))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Show(
						"apply the forward correspondence at the inverse image",
						By(Normalized, layout.At(b.TermAs[Nat]("τ(i)")), inverse.At(i)))
				}))
			cancel := a.Have(
				"the two reindexings cancel",
				"∀x:(num → num). (λi:num. x(σ(τ(i)))) = x ∧ (λi:num. x(τ(σ(i)))) = x",
				By(Normalized, inverse))
			into := a.Have(
				"the permutation carries assignments into the product",
				"∀x:(num → num). x ∈ cone_assignments(B) ⇒ (λi:num. x(σ(i))) ∈ cone_assignments(P)",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					valid := b.Assume()
					b.Show(
						"reindex the coordinates",
						By(valid, layout, At(reindex, P, B, σ, x)))
				}))
			onto := a.Have(
				"each product assignment comes from an assignment of B",
				Statement{
					Binders: "∀y:(num → num).",
					Hypotheses: []string{
						"y ∈ cone_assignments(P)",
					},
					Conclusion: "∃x:(num → num). x ∈ cone_assignments(B) ∧ (λi:num. x(σ(i))) = y",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Nat]]("y")
					valid := b.Assume()
					b.Take(b.TermAs[Fun[Nat, Nat]]("λi:num. y(τ(i))"))
					b.Show(
						"use the inverse permutation",
						By(cancel.At(y), back, valid, At(reindex, B, P, τ, y)))
				}))
			filtered := a.Have(
				"reindexing preserves agreement on the coordinates inside each sector",
				"∀J:prod(real, real). ∀x y:(num → num). "+
					"    (∀i:num. i < B.arity ∧ sector_within(B.sector(i), J) ⇒ x(i) = y(i)) ⇔ "+
					"    ∀i:num. i < P.arity ∧ sector_within(P.sector(i), J) ⇒ x(σ(i)) = y(σ(i))",
				Derive(func(b *Argument) {
					J := b.FixAs[Prod[Real, Real]]("J")
					x := b.FixAs[Fun[Nat, Nat]]("x")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					b.Iff()
					b.Forward(
						"follow each product variable into B",
						func(c *Argument, agree Fact) {
							c.Show(
								"the reindexed variables agree",
								By(agree, layout, At(within, P, B, σ, J, x, y)))
						})
					b.Backward(
						"follow each variable of B back into the product",
						func(c *Argument, agree Fact) {
							i := c.FixAs[Nat]("i")
							inside := c.Assume()
							original := c.Have(
								"the inverse image maps back to i",
								"σ(τ(i)) = i",
								By(inverse))
							c.Show(
								"use agreement at the inverse image",
								By(Normalized, agree.At(c.TermAs[Nat]("τ(i)")), back.At(i), original, inside))
						})
				}))
			a.Show(
				"this permutation defines a triangular map",
				By(
					into,
					onto,
					filtered,
					cone_reindex.ConeTriangularDef.At(
						P, B, a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λx:(num → num). λi:num. x(σ(i))"))))
		})
	permutation := ctx.Lemma(Statement{
		Binders: "∀C D H:cone_context(A). ∀i:num.",
		Hypotheses: []string{
			"C.arity ≤ H.arity",
		},
		Conclusion: "«move»(«restore»(i)) = i ∧ " +
			"«restore»(«move»(i)) = i ∧ " +
			"(i < H.arity + D.arity ⇔ «move»(i) < H.arity + D.arity)",
	},
		func(a *Argument, C, D, H *Expr[ConeContext[A]], i *Expr[Nat], size Fact) {
			a.Cases(a.TermAs[Bool]("i < C.arity"))
			a.When(
				"an original left variable",
				func(b *Argument, early Fact) {
					b.Show(
						"both maps fix its index",
						ByArith(early, size))
				})
			a.Otherwise(
				"the remaining coordinates",
				func(b *Argument, later Fact) {
					b.Show(
						"the two translations exchange adjacent blocks",
						ByArith(later, size))
				})
		})
	turn := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). ∀C D H B:cone_context(A).",
		Hypotheses: []string{
			"C.arity ≤ H.arity",
			"B.arity = H.arity + D.arity",
			"∀i:num. i < H.arity ⇒ H.alphabet(i) = B.alphabet(«keep»(i)) ∧ H.sector(i) = B.sector(«keep»(i))",
			"∀i:num. " +
				"    i < D.arity ⇒ D.alphabet(i) = B.alphabet(C.arity + i) ∧ D.sector(i) = B.sector(C.arity + i)",
		},
		Conclusion: "cone_triangular(cone_product(K, H, D), B, «rotate»)",
	},
		func(a *Argument, K *Expr[FieldOps[A]], C, D, H, B *Expr[ConeContext[A]], layout Fact) {
			inverse := a.Have(
				"the exchange is a permutation of the variable indices",
				"∀i:num. "+
					"    «move»(«restore»(i)) = i ∧ "+
					"    «restore»(«move»(i)) = i ∧ "+
					"    (i < H.arity + D.arity ⇔ «move»(i) < H.arity + D.arity)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Show(
						"apply the two index formulas",
						By(layout, At(permutation, C, D, H, i)))
				}))
			fields := a.Have(
				"the exchange matches alphabets and sectors",
				"∀i:num. "+
					"    (i < cone_product(K, H, D).arity ⇔ «move»(i) < B.arity) ∧ "+
					"    (i < cone_product(K, H, D).arity ⇒ "+
					"        cone_product(K, H, D).alphabet(i) = B.alphabet(«move»(i)) ∧ "+
					"        cone_product(K, H, D).sector(i) = B.sector(«move»(i)))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i < H.arity"))
					b.When(
						"an index in the enlarged left block",
						func(c *Argument, early Fact) {
							c.Show(
								"use the coordinates from H",
								Simp(
									Fwd(cone_product.ConeProductDef),
									Fwd(cone_context.ConeArityDef),
									Fwd(cone_context.ConeAlphabetDef),
									Fwd(cone_context.ConeSectorDef)),
								ByArith(early, layout))
						})
					b.Otherwise(
						"an index past the enlarged left block",
						func(c *Argument, later Fact) {
							c.Show(
								"the remaining variables come from D",
								Simp(
									Fwd(cone_product.ConeProductDef),
									Fwd(cone_context.ConeArityDef),
									Fwd(cone_context.ConeAlphabetDef),
									Fwd(cone_context.ConeSectorDef)),
								ByArith(later, layout))
						})
				}))
			a.Show(
				"reindexing gives a triangular map",
				By(
					fields,
					inverse,
					At(
						triangular,
						a.TermAs[ConeContext[A]]("cone_product(K, H, D)"),
						B,
						a.TermAs[Fun[Nat, Nat]]("«move»"),
						a.TermAs[Fun[Nat, Nat]]("«restore»"))))
		})
	projections := ctx.Lemma(Statement{
		Binders: "∀C D H B:cone_context(A). ∀x:(num → num).",
		Hypotheses: []string{
			"C.arity ≤ H.arity",
			"B.arity = H.arity + D.arity",
			"x ∈ cone_assignments(B)",
		},
		Conclusion: "(λi:num. COND(i < H.arity, «rotate»(x, i), 0)) = (λi:num. «omit»(x, i)) ∧ " +
			"(λi:num. «rotate»(x, H.arity + i)) = λi:num. «part»(x, i)",
	},
		func(a *Argument, C, D, H, B *Expr[ConeContext[A]], x *Arrow[Nat, Nat], valid Fact) {
			zero := a.Have(
				"the assignment vanishes beyond the last variable",
				"∀i:num. ¬(i < B.arity) ⇒ x(i) = 0",
				By(valid, At(coordinates, B, x)))
			parts := a.Have(
				"read the two projections coordinate by coordinate",
				"∀i:num. "+
					"    COND(i < H.arity, «rotate»(x, i), 0) = «omit»(x, i) ∧ «rotate»(x, H.arity + i) = «part»(x, i)",
				Simp(Fwd(cone_context.ConeAssignmentPullDef)),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i < H.arity"))
					b.When(
						"a position inside H",
						func(c *Argument, early Fact) {
							c.Show(
								"the left projection skips D",
								ByArith(zero, early, valid))
						})
					b.Otherwise(
						"a position outside H",
						func(c *Argument, later Fact) {
							c.Show(
								"the left projection is zero",
								ByArith(later, zero, valid))
						})
				}))
			a.Show(
				"both projections have the stated form",
				By(parts))
		})
	pair := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). ∀C D H B:cone_context(A).",
		Hypotheses: []string{
			"C.arity ≤ H.arity",
			"B.arity = H.arity + D.arity",
			"∀i:num. i < H.arity ⇒ H.alphabet(i) = B.alphabet(«keep»(i)) ∧ H.sector(i) = B.sector(«keep»(i))",
			"∀i:num. " +
				"    i < D.arity ⇒ D.alphabet(i) = B.alphabet(C.arity + i) ∧ D.sector(i) = B.sector(C.arity + i)",
		},
		Conclusion: "cone_triangular(cone_product(K, H, D), B, «rotate») ∧ " +
			"(∀x:(num → num). " +
			"    x ∈ cone_assignments(B) ⇒ " +
			"    (λi:num. «omit»(x, i)) ∈ cone_assignments(H) ∧ " +
			"    (λi:num. «part»(x, i)) ∈ cone_assignments(D) ∧ " +
			"    cone_product(K, H, D).body(λi:num. «rotate»(x, i)) = " +
			"    site_juxtapose(field_ring(K), " +
			"        H.legs, " +
			"        H.body(λi:num. «omit»(x, i)), " +
			"        D.body(λi:num. «part»(x, i))))",
	},
		func(a *Argument, K *Expr[FieldOps[A]], C, D, H, B *Expr[ConeContext[A]], layout Fact) {
			rotated := a.Have(
				"the block exchange is triangular",
				"cone_triangular(cone_product(K, H, D), B, «rotate»)",
				By(layout, At(turn, K, C, D, H, B)))
			separated := a.Have(
				"the product body separates along the two projections",
				Statement{
					Binders: "∀x:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(B)",
					},
					Conclusion: "(λi:num. «omit»(x, i)) ∈ cone_assignments(H) ∧ " +
						"(λi:num. «part»(x, i)) ∈ cone_assignments(D) ∧ " +
						"cone_product(K, H, D).body(λi:num. «rotate»(x, i)) = " +
						"site_juxtapose(field_ring(K), H.legs, H.body(λi:num. «omit»(x, i)), D.body(λi:num. «part»(x, i)))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					valid := b.Assume()
					parts := b.Have(
						"the rotated assignment has the stated projections",
						"(λi:num. COND(i < H.arity, «rotate»(x, i), 0)) = (λi:num. «omit»(x, i)) ∧ "+
							"(λi:num. «rotate»(x, H.arity + i)) = λi:num. «part»(x, i)",
						By(valid, layout, At(projections, C, D, H, B, x)))
					image := b.Have(
						"it belongs to the product",
						"(λi:num. «rotate»(x, i)) ∈ cone_assignments(cone_product(K, H, D))",
						By(valid, rotated, cone_reindex.ConeTriangularDef))
					b.Show(
						"evaluate the product on its component assignments",
						By(
							image,
							parts,
							cone_product.ConeProductAssignmentParts.At(
								K, H, D, b.TermAs[Fun[Nat, Nat]]("λi:num. «rotate»(x, i)")),
							cone_product.ConeProductFields.At(K, H, D)))
				}))
			a.Show(
				"combine the reindexing and the product formula",
				By(rotated, separated))
		})
	return list, pair
}

// A nonempty list contributes one common tensor factor to both attachments.
// Its context is the product of the probe contexts. The assignment records
// each probe's input along with its new variables.
func probeListFactor(ctx *Script, listShape, restrict *GoalStackNode) *GoalStackNode {
	argumentAlong := probePrefixArgument(ctx, restrict)
	arity := probeListArity(ctx)

	portCoordinates := ctx.Lemma(Statement{
		Binders:    "∀C D H B:cone_context(A). ∀g:((num → num) → num). ∀x:(num → num).",
		Hypotheses: []string{"C.arity ≤ H.arity ∧ B.arity = H.arity + D.arity"},
		Conclusion: "cone_assignment_pull(H.arity, λi:num. i, «omit»(x)) = «omit»(«beforeB»(x)) ∧ " +
			"(λi:num. COND(i = 0, g(«beforeB»(x)), «omit»(x, H.arity + i - 1))) = «portB»(x)",
	},
		func(
			a *Argument,
			C, D, H, B *Expr[ConeContext[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			x *Arrow[Nat, Nat],
			sizes Fact,
		) {

			prefix := a.Have(
				"removing D commutes with restriction to the preceding variables",
				"∀i:num. cone_assignment_pull(H.arity, λj:num. j, «omit»(x), i) = «omit»(«beforeB»(x), i)",
				Simp(Fwd(cone_context.ConeAssignmentPullDef)),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i < C.arity"))
					b.When(
						"i < C.arity",
						func(d *Argument, side Fact) {
							d.Show(
								"the initial variable stays fixed",
								ByArith(side, sizes))
						})
					b.Otherwise(
						"the remaining indices",
						func(d *Argument, side Fact) {
							d.Show(
								"the offset is the arity of D",
								ByArith(side, sizes))
						})
				}))
			port := a.Have(
				"both attachments use the same remaining variables",
				"∀i:num. COND(i = 0, g(«beforeB»(x)), «omit»(x, H.arity + i - 1)) = «portB»(x, i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i = 0"))
					b.When(
						"i = 0",
						func(d *Argument, side Fact) {
							d.Show(
								"the argument fills the first port",
								By(side))
						})
					b.Otherwise(
						"the remaining indices",
						func(d *Argument, side Fact) {
							d.Show(
								"the new variables follow the preceding block",
								ByArith(side, sizes))
						})
				}))
			a.Show(
				"identify both assignments pointwise",
				By(prefix, port))
		})

	appendBodies := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C D H B:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f g:((num → num) → num). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"C.arity ≤ H.arity ∧ B.arity = H.arity + D.arity",
			"∀x:(num → num). g(x) = f(«omit»(x))",
		},
		Conclusion: "«afterH».body(«omit»(x)) = " +
			"site_juxtapose(field_ring(K), " +
			"    H.legs, " +
			"    H.body(«omit»(«beforeB»(x))), " +
			"    F.context.body(«portB»(x))) ∧ " +
			"«afterB».body(x) = " +
			"site_juxtapose(field_ring(K), B.legs, B.body(«beforeB»(x)), F.context.body(«portB»(x)))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C, D, H, B *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			x *Arrow[Nat, Nat],
			prefix, width, reading Fact,
		) {

			coords := a.Have(
				"the old part and the probe input match",
				"cone_assignment_pull(H.arity, λi:num. i, «omit»(x)) = «omit»(«beforeB»(x)) ∧ "+
					"(λi:num. COND(i = 0, g(«beforeB»(x)), «omit»(x, H.arity + i - 1))) = «portB»(x)",
				By(prefix, width, At(portCoordinates, C, D, H, B, g, x)))
			input := a.Have(
				"the two readings choose the same port",
				"f(«omit»(«beforeB»(x))) = g(«beforeB»(x))",
				By(reading.At(a.TermAs[Fun[Nat, Nat]]("«beforeB»(x)"))))
			a.Show(
				"the new common factor is the body at this port",
				Simp(Fwd(cone_probe.ProbeAttachDef), Fwd(cone_context.ConeBodyDef), Fwd(input), Fwd(coords)),
				Basic())
		})

	appendFactor := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C Q R:cone_context(A). ∀u v w:(num → num).",
		Hypotheses: []string{
			"field_on(K) ∧ " +
				"cone_context_on(K, ν, C) ∧ " +
				"cone_context_on(K, ν, Q) ∧ " +
				"cone_context_on(K, ν, R) ∧ " +
				"(u) ∈ cone_assignments(C) ∧ " +
				"(v) ∈ cone_assignments(Q) ∧ " +
				"(w) ∈ cone_assignments(R)",
		},
		Conclusion: "(«combine»(v, w)) ∈ cone_assignments(cone_product(K, Q, R)) ∧ " +
			"site_juxtapose(field_ring(K), " +
			"    C.legs + Q.legs, " +
			"    site_juxtapose(field_ring(K), C.legs, C.body(u), Q.body(v)), " +
			"    R.body(w)) = " +
			"site_juxtapose(field_ring(K), C.legs, C.body(u), cone_product(K, Q, R).body(«combine»(v, w)))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, Q, R *Expr[ConeContext[A]],
			u, v, w *Arrow[Nat, Nat],
			contexts Fact,
		) {

			split := a.Have(
				"joining the assignments of Q and R recovers both projections",
				"(«combine»(v, w)) ∈ cone_assignments(cone_product(K, Q, R)) ∧ "+
					"(λi:num. COND(i < Q.arity, «combine»(v, w)(i), 0)) = v ∧ "+
					"(λi:num. «combine»(v, w, Q.arity + i)) = w",
				By(contexts, cone_product.ConeProductAssignmentJoin.At(K, Q, R, v, w)))
			body := a.Have(
				"the joined assignment evaluates to the juxtaposed bodies",
				"cone_product(K, Q, R).body(«combine»(v, w)) = "+
					"site_juxtapose(field_ring(K), Q.legs, Q.body(v), R.body(w))",
				By(split, cone_product.ConeProductFields.At(K, Q, R)))
			coefficients := a.Have(
				"the coefficients of all three bodies lie in the field",
				"∀y:(num → num → num). "+
					"    C.body(u).coeff(y) ∈ K.carrier ∧ "+
					"    Q.body(v).coeff(y) ∈ K.carrier ∧ "+
					"    R.body(w).coeff(y) ∈ K.carrier",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
					b.Show(
						"use each context at its assignment",
						By(
							contexts,
							cone_context.ConeCoeffInField.At(K, ν, C, u, y),
							cone_context.ConeCoeffInField.At(K, ν, Q, v, y),
							cone_context.ConeCoeffInField.At(K, ν, R, w, y)))
				}))
			a.Show(
				"associate the last two bodies",
				By(
					coefficients,
					body,
					split,
					contexts,
					field.RingOn.At(K),
					field.FieldRingDef.At(K),
					tensor_family.SiteJuxtaposeAssoc.At(a.TermAs[tensor_family.RingOps[A]]("field_ring(K)"),
						a.TermAs[Nat]("C.legs"),
						a.TermAs[Nat]("Q.legs"),
						a.TermAs[SiteTensor[A, Nat]]("C.body(u)"),
						a.TermAs[SiteTensor[A, Nat]]("Q.body(v)"),
						a.TermAs[SiteTensor[A, Nat]]("R.body(w)"))))
		})

	appendSites := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). ∀C H Q:cone_context(A). ∀F:cone_probe(A). ∀f:((num → num) → num).",
		Hypotheses: []string{
			"H.legs = C.legs + Q.legs",
			"∀j:num. H.site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))",
		},
		Conclusion: "«afterH».legs = C.legs + cone_product(K, Q, F.context).legs ∧ " +
			"(∀j:num. " +
			"    «afterH».site(j) = " +
			"    COND(j < C.legs, C.site(j), cone_product(K, Q, F.context).site(j - C.legs)))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C, H, Q *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			sites Fact,
		) {

			a.Have(
				"the sites occur in the order C, Q, F",
				"∀j:num. "+
					"    «afterH».site(j) = "+
					"    COND(j < C.legs, C.site(j), cone_product(K, Q, F.context).site(j - C.legs))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"j < C.legs",
						func(d *Argument, side Fact) {
							d.Show(
								"sites of C are unchanged",
								Simp(
									Fwd(cone_probe.ProbeAttachDef),
									Fwd(cone_product.ConeProductDef),
									Fwd(cone_context.ConeSiteDef),
									Fwd(sites)),
								ByArith(side))
						})
					b.Otherwise(
						"the remaining indices",
						func(d *Argument, side Fact) {
							d.Show(
								"read the product sites after the initial block",
								Simp(
									Fwd(cone_probe.ProbeAttachDef),
									Fwd(cone_product.ConeProductDef),
									Fwd(cone_context.ConeSiteDef),
									Fwd(sites)),
								ByArith(side))
						})
				}))
			a.Have(
				"the leg counts add",
				"«afterH».legs = C.legs + cone_product(K, Q, F.context).legs",
				Simp(
					Fwd(cone_probe.ProbeAttachDef),
					Fwd(cone_product.ConeProductDef),
					Fwd(cone_context.ConeLegsDef),
					Fwd(sites)),
				ByArith())
			a.Show(
				"these are precisely the sites after adjoining the new factor",
				Basic())
		})

	cutTwice := ctx.Lemma(Statement{
		Binders:    "∀C E B:cone_context(A). ∀x:(num → num).",
		Hypotheses: []string{"C.arity ≤ B.arity ∧ E.arity ≤ B.arity"},
		Conclusion: "«old»(«beforeB»(x)) = «old»(x) ∧ «forget»(«beforeB»(x)) = «forget»(x)",
	},
		func(a *Argument, C, E, B *Expr[ConeContext[A]], x *Arrow[Nat, Nat], bounds Fact) {

			indices := a.Have(
				"the second cut is within the first",
				"∀i:num. «old»(«beforeB»(x), i) = «old»(x, i) ∧ «forget»(«beforeB»(x), i) = «forget»(x, i)",
				Simp(Fwd(cone_context.ConeAssignmentPullDef)),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Show(
						"no additional coordinate is lost",
						ByArith(bounds))
				}))
			a.Show(
				"both restricted assignments are unchanged",
				By(indices, bounds))
		})

	factorBodies := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D E H B Q:cone_context(A). " +
			"∀r:((num → num) → num → num). " +
			"∀F:cone_probe(A). " +
			"∀f g:((num → num) → num). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"field_on(K) ∧ " +
				"cone_context_on(K, ν, C) ∧ " +
				"cone_context_on(K, ν, E) ∧ " +
				"cone_context_on(K, ν, Q) ∧ " +
				"cone_context_on(K, ν, F.context)",
			"C.arity ≤ H.arity ∧ B.arity = H.arity + D.arity ∧ E.arity ≤ B.arity",
			"H.legs = C.legs + Q.legs ∧ B.legs = E.legs + Q.legs",
			"∀x:(num → num). g(x) = f(«omit»(x))",
			"∀x:(num → num). " +
				"    (x) ∈ cone_assignments(B) ⇒ " +
				"    («old»(x)) ∈ cone_assignments(C) ∧ " +
				"    («forget»(x)) ∈ cone_assignments(E) ∧ " +
				"    (r(x)) ∈ cone_assignments(Q) ∧ " +
				"    H.body(«omit»(x)) = site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ " +
				"    B.body(x) = site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x)))",
			"«beforeB»(x) ∈ cone_assignments(B) ∧ «portB»(x) ∈ cone_assignments(F.context)",
		},
		Conclusion: "(«old»(x)) ∈ cone_assignments(C) ∧ " +
			"(«forget»(x)) ∈ cone_assignments(E) ∧ " +
			"(«together»(x)) ∈ cone_assignments(cone_product(K, Q, F.context)) ∧ " +
			"«afterH».body(«omit»(x)) = " +
			"site_juxtapose(field_ring(K), " +
			"    C.legs, " +
			"    C.body(«old»(x)), " +
			"    cone_product(K, Q, F.context).body(«together»(x))) ∧ " +
			"«afterB».body(x) = " +
			"site_juxtapose(field_ring(K), " +
			"    E.legs, " +
			"    E.body(«forget»(x)), " +
			"    cone_product(K, Q, F.context).body(«together»(x)))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D, E, H, B, Q *Expr[ConeContext[A]],
			r *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
			F *Expr[ConeProbe[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			x *Arrow[Nat, Nat],
			field, validC, validE, validQ, validF, sizes, counts, reading, previous, ports Fact,
		) {

			cuts := a.Have(
				"the original variables survive the restriction to B",
				"«old»(«beforeB»(x)) = «old»(x) ∧ «forget»(«beforeB»(x)) = «forget»(x)",
				ByArith(sizes, At(cutTwice, C, E, B, x)))
			added := a.Have(
				"the last reading adds identical bodies",
				"«afterH».body(«omit»(x)) = "+
					"site_juxtapose(field_ring(K), "+
					"    H.legs, "+
					"    H.body(«omit»(«beforeB»(x))), "+
					"    F.context.body(«portB»(x))) ∧ "+
					"«afterB».body(x) = "+
					"site_juxtapose(field_ring(K), B.legs, B.body(«beforeB»(x)), F.context.body(«portB»(x)))",
				By(sizes, reading, At(appendBodies, K, C, D, H, B, F, f, g, x)))
			prior := a.Have(
				"the preceding bodies already have the common factor Q",
				"(«old»(«beforeB»(x))) ∈ cone_assignments(C) ∧ "+
					"(«forget»(«beforeB»(x))) ∈ cone_assignments(E) ∧ "+
					"(r(«beforeB»(x))) ∈ cone_assignments(Q) ∧ "+
					"H.body(«omit»(«beforeB»(x))) = "+
					"site_juxtapose(field_ring(K), C.legs, C.body(«old»(«beforeB»(x))), Q.body(r(«beforeB»(x)))) ∧ "+
					"B.body(«beforeB»(x)) = "+
					"site_juxtapose(field_ring(K), E.legs, E.body(«forget»(«beforeB»(x))), Q.body(r(«beforeB»(x))))",
				By(previous.At(a.TermAs[Fun[Nat, Nat]]("«beforeB»(x)")), ports))
			seed := a.TermAs[ConeContext[A]]("F.context")
			input := a.TermAs[Fun[Nat, Nat]]("r(«beforeB»(x))")
			port := a.TermAs[Fun[Nat, Nat]]("«portB»(x)")

			left := a.Have(
				"adjoin the new body to Q after C",
				"(«together»(x)) ∈ cone_assignments(cone_product(K, Q, F.context)) ∧ "+
					"site_juxtapose(field_ring(K), "+
					"    C.legs + Q.legs, "+
					"    site_juxtapose(field_ring(K), "+
					"        C.legs, "+
					"        C.body(«old»(«beforeB»(x))), "+
					"        Q.body(r(«beforeB»(x)))), "+
					"    F.context.body(«portB»(x))) = "+
					"site_juxtapose(field_ring(K), "+
					"    C.legs, "+
					"    C.body(«old»(«beforeB»(x))), "+
					"    cone_product(K, Q, F.context).body(«together»(x)))",
				By(
					prior,
					ports,
					field,
					validC,
					validQ,
					validF,
					At(appendFactor, K, ν, C, Q, seed, a.TermAs[Fun[Nat, Nat]]("«old»(«beforeB»(x))"), input, port)))
			both := a.Have(
				"adjoin the new body to Q after E",
				"(«together»(x)) ∈ cone_assignments(cone_product(K, Q, F.context)) ∧ "+
					"site_juxtapose(field_ring(K), "+
					"    E.legs + Q.legs, "+
					"    site_juxtapose(field_ring(K), "+
					"        E.legs, "+
					"        E.body(«forget»(«beforeB»(x))), "+
					"        Q.body(r(«beforeB»(x)))), "+
					"    F.context.body(«portB»(x))) = "+
					"site_juxtapose(field_ring(K), "+
					"    E.legs, "+
					"    E.body(«forget»(«beforeB»(x))), "+
					"    cone_product(K, Q, F.context).body(«together»(x)))",
				By(
					prior,
					ports,
					field,
					validE,
					validQ,
					validF,
					At(appendFactor, K, ν, E, Q, seed, a.TermAs[Fun[Nat, Nat]]("«forget»(«beforeB»(x))"), input, port)))

			a.Show(
				"both bodies now have the enlarged common factor",
				By(cuts, counts, added, left, both, prior))
		})

	extendFactor := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C D E H B:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f g:((num → num) → num).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν) ∧ " +
				"cone_context_on(K, ν, C) ∧ " +
				"cone_context_on(K, ν, E) ∧ " +
				"probe_on(K, ν, X, I, F) ∧ " +
				"probe_argument(B, X, I, g) ∧ " +
				"C.arity ≤ H.arity ∧ " +
				"B.arity = H.arity + D.arity ∧ " +
				"E.arity ≤ B.arity ∧ " +
				"(∀x:(num → num). g(x) = f(«omit»(x)))",
			"∃Q:cone_context(A). ∃r:((num → num) → num → num). " +
				"    cone_context_on(K, ν, Q) ∧ " +
				"    H.legs = C.legs + Q.legs ∧ " +
				"    (∀j:num. H.site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))) ∧ " +
				"    B.legs = E.legs + Q.legs ∧ " +
				"    (∀j:num. B.site(j) = COND(j < E.legs, E.site(j), Q.site(j - E.legs))) ∧ " +
				"    (∀x:(num → num). " +
				"        (x) ∈ cone_assignments(B) ⇒ " +
				"        («old»(x)) ∈ cone_assignments(C) ∧ " +
				"        («forget»(x)) ∈ cone_assignments(E) ∧ " +
				"        (r(x)) ∈ cone_assignments(Q) ∧ " +
				"        H.body(«omit»(x)) = " +
				"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ " +
				"        B.body(x) = site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x))))",
		},
		Conclusion: "∃Q:cone_context(A). ∃r:((num → num) → num → num). " +
			"    cone_context_on(K, ν, Q) ∧ " +
			"    «afterH».legs = C.legs + Q.legs ∧ " +
			"    (∀j:num. «afterH».site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))) ∧ " +
			"    «afterB».legs = E.legs + Q.legs ∧ " +
			"    (∀j:num. «afterB».site(j) = COND(j < E.legs, E.site(j), Q.site(j - E.legs))) ∧ " +
			"    (∀x:(num → num). " +
			"        (x) ∈ cone_assignments(«afterB») ⇒ " +
			"        («old»(x)) ∈ cone_assignments(C) ∧ " +
			"        («forget»(x)) ∈ cone_assignments(E) ∧ " +
			"        (r(x)) ∈ cone_assignments(Q) ∧ " +
			"        «afterH».body(«omit»(x)) = " +
			"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ " +
			"        «afterB».body(x) = " +
			"        site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x))))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C, D, E, H, B *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			valuation, validC, validE, probe, argument, prefix, size, retained, reading, exists Fact,
		) {

			Q, r, factor := a.Unpack2As[ConeContext[A], Fun2[Fun[Nat, Nat], Nat, Nat]](exists, "Q", "r")
			a.Take(a.TermAs[ConeContext[A]]("cone_product(K, Q, F.context)"))
			a.Take(a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«together»"))
			seed := cone_probe.ProbeContextOn.Read(probe)
			a.Have(
				"adjoin that context to Q",
				"cone_context_on(K, ν, cone_product(K, Q, F.context))",
				By(
					valuation,
					factor,
					seed,
					cone_product.ConeProductContext.At(K, ν, Q, a.TermAs[ConeContext[A]]("F.context"))))
			a.Have(
				"the left sites acquire the same extra legs",
				"«afterH».legs = C.legs + cone_product(K, Q, F.context).legs ∧ "+
					"(∀j:num. "+
					"    «afterH».site(j) = "+
					"    COND(j < C.legs, C.site(j), cone_product(K, Q, F.context).site(j - C.legs)))",
				By(factor, At(appendSites, K, C, H, Q, F, f)))
			a.Have(
				"the product sites acquire the same extra legs",
				"«afterB».legs = E.legs + cone_product(K, Q, F.context).legs ∧ "+
					"(∀j:num. "+
					"    «afterB».site(j) = "+
					"    COND(j < E.legs, E.site(j), cone_product(K, Q, F.context).site(j - E.legs)))",
				By(factor, At(appendSites, K, E, B, Q, F, g)))
			a.Have(
				"each new assignment evaluates both bodies with the enlarged factor",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«afterB»)"},
					Conclusion: "(«old»(x)) ∈ cone_assignments(C) ∧ " +
						"(«forget»(x)) ∈ cone_assignments(E) ∧ " +
						"(«together»(x)) ∈ cone_assignments(cone_product(K, Q, F.context)) ∧ " +
						"«afterH».body(«omit»(x)) = " +
						"site_juxtapose(field_ring(K), " +
						"    C.legs, " +
						"    C.body(«old»(x)), " +
						"    cone_product(K, Q, F.context).body(«together»(x))) ∧ " +
						"«afterB».body(x) = " +
						"site_juxtapose(field_ring(K), " +
						"    E.legs, " +
						"    E.body(«forget»(x)), " +
						"    cone_product(K, Q, F.context).body(«together»(x)))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					assignment := b.Assume()
					parts := b.Have(
						"extract the preceding assignment and the probe input",
						"«beforeB»(x) ∈ cone_assignments(B) ∧ «portB»(x) ∈ cone_assignments(F.context)",
						By(assignment, probe, argument, cone_probe.ProbeAttachParts.At(K, ν, X, I, B, F, g, x)))
					field := b.Have(
						"the valuation is on a field",
						"field_on(K)",
						By(valuation, ultrametric_log_abs.LogAbsField))
					b.Show(
						"associate the last two probe factors",
						By(
							field,
							parts,
							validC,
							validE,
							prefix,
							size,
							retained,
							reading,
							factor,
							seed,
							At(factorBodies, K, ν, C, D, E, H, B, Q, r, F, f, g, x)))
				}))
			a.Show(
				"the enlarged context and joined assignment give the required factor",
				Basic())
		})

	firstFactor := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C D E:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f g:((num → num) → num).",
		Hypotheses: []string{
			"E.arity = C.arity + D.arity",
			"∀x:(num → num). x ∈ cone_assignments(E) ⇒ «old»(x) ∈ cone_assignments(C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(E, X, I, g)",
			"∀x:(num → num). g(x) = f(«omit»(x))",
		},
		Conclusion: "∃Q:cone_context(A). ∃r:((num → num) → num → num). " +
			"    cone_context_on(K, ν, Q) ∧ " +
			"    «leftOnce».legs = C.legs + Q.legs ∧ " +
			"    (∀j:num. «leftOnce».site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))) ∧ " +
			"    «fullOnce».legs = E.legs + Q.legs ∧ " +
			"    (∀j:num. «fullOnce».site(j) = COND(j < E.legs, E.site(j), Q.site(j - E.legs))) ∧ " +
			"    (∀x:(num → num). " +
			"        (x) ∈ cone_assignments(«fullOnce») ⇒ " +
			"        («old»(x)) ∈ cone_assignments(C) ∧ " +
			"        («forget»(x)) ∈ cone_assignments(E) ∧ " +
			"        (r(x)) ∈ cone_assignments(Q) ∧ " +
			"        «leftOnce».body(«omit»(x)) = " +
			"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ " +
			"        «fullOnce».body(x) = " +
			"        site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x))))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C, D, E *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			size, projection, probe, argument, reading Fact,
		) {

			a.Take(a.TermAs[ConeContext[A]]("F.context"))
			a.Take(a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«portE»"))
			a.Have(
				"use the first probe itself as the context",
				"cone_context_on(K, ν, F.context)",
				By(cone_probe.ProbeContextOn.Read(probe)))
			a.Have(
				"the new sites are those of the probe",
				"«leftOnce».legs = C.legs + F.context.legs ∧ "+
					"(∀j:num. «leftOnce».site(j) = COND(j < C.legs, C.site(j), F.context.site(j - C.legs))) ∧ "+
					"«fullOnce».legs = E.legs + F.context.legs ∧ "+
					"(∀j:num. «fullOnce».site(j) = COND(j < E.legs, E.site(j), F.context.site(j - E.legs)))",
				Simp(Fwd(cone_probe.ProbeAttachDef), Fwd(cone_context.ConeLegsDef), Fwd(cone_context.ConeSiteDef)),
				Basic())
			a.Have(
				"the last body in either attachment is the probe at the same assignment",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«fullOnce»)"},
					Conclusion: "(«old»(x)) ∈ cone_assignments(C) ∧ " +
						"(«forget»(x)) ∈ cone_assignments(E) ∧ " +
						"(«portE»(x)) ∈ cone_assignments(F.context) ∧ " +
						"«leftOnce».body(«omit»(x)) = " +
						"site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), F.context.body(«portE»(x))) ∧ " +
						"«fullOnce».body(x) = " +
						"site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), F.context.body(«portE»(x)))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					assignment := b.Assume()
					parts := b.Have(
						"split off the probe input",
						"«forget»(x) ∈ cone_assignments(E) ∧ «portE»(x) ∈ cone_assignments(F.context)",
						By(assignment, probe, argument, cone_probe.ProbeAttachParts.At(K, ν, X, I, E, F, g, x)))
					coords := b.Have(
						"deleting D leaves the original assignment of C",
						"∀i:num. «omit»(«forget»(x), i) = «old»(x, i)",
						Simp(Fwd(cone_context.ConeAssignmentPullDef)),
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							d.Cases(d.TermAs[Bool]("i < C.arity"))
							d.When(
								"i < C.arity",
								func(e *Argument, side Fact) {
									e.Show(
										"the variable is in the initial block",
										ByArith(side, size))
								})
							d.Otherwise(
								"the remaining indices",
								func(e *Argument, side Fact) {
									e.Show(
										"the omitted coordinate is past the end",
										ByArith(side, size))
								})
						}))
					bodies := b.Have(
						"both attachments use the same input",
						"«leftOnce».body(«omit»(x)) = "+
							"site_juxtapose(field_ring(K), "+
							"    C.legs, "+
							"    C.body(«omit»(«forget»(x))), "+
							"    F.context.body(«portE»(x))) ∧ "+
							"«fullOnce».body(x) = "+
							"site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), F.context.body(«portE»(x)))",
						By(size, reading, nat_order.LessEqRefl, At(appendBodies, K, C, D, C, E, F, f, g, x)))
					cut := b.Have(
						"restricting to E leaves the variables of C untouched",
						"«old»(«forget»(x)) = «old»(x)",
						ByArith(size, At(cutTwice, C, E, E, x)))
					old := b.Have(
						"the old part is admissible in C",
						"«old»(x) ∈ cone_assignments(C)",
						By(projection.At(b.TermAs[Fun[Nat, Nat]]("«forget»(x)")), cut, parts))
					b.Show(
						"the first probe gives the required factorization",
						By(coords, old, bodies, parts))
				}))
			a.Show(
				"the input map supplies the witness for this factor",
				Basic())
		})

	originalCut := ctx.Lemma(Statement{
		Binders: "∀C D E:cone_context(A). ∀x:(num → num).",
		Hypotheses: []string{
			"E.arity = C.arity + D.arity",
		},
		Conclusion: "«old»(«forget»(x)) = «old»(«omit»(x))",
	},
		func(a *Argument, C, D, E *Expr[ConeContext[A]], x *Arrow[Nat, Nat], sizes Fact) {

			coords := a.Have(
				"the two projections agree on C",
				"∀i:num. «old»(«forget»(x), i) = «old»(«omit»(x), i)",
				Simp(Fwd(cone_context.ConeAssignmentPullDef)),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i < C.arity"))
					b.When(
						"i < C.arity",
						func(d *Argument, side Fact) {
							d.Show(
								"the old index remains fixed",
								ByArith(side, sizes))
						})
					b.Otherwise(
						"the remaining indices",
						func(d *Argument, side Fact) {
							d.Show(
								"both projections return zero",
								ByArith(side, sizes))
						})
				}))
			a.Show(
				"the original input is independent of the order of restriction",
				By(coords))
		})

	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D E:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, E)",
			"E.arity = cone_product(K, C, D).arity ∧ " +
				"E.alphabet = cone_product(K, C, D).alphabet ∧ " +
				"E.sector = cone_product(K, C, D).sector ∧ " +
				"E.legs = cone_product(K, C, D).legs ∧ " +
				"E.site = cone_product(K, C, D).site",
			"∀x:(num → num). x ∈ cone_assignments(E) ⇒ «old»(x) ∈ cone_assignments(C)",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(E, X(i), I(i), g(i))",
			"∀i:num. i < k ⇒ ∀x:(num → num). g(i, x) = f(i, «old»(x))",
		},
		Conclusion: "k = 0 ∨ " +
			"(∃Q:cone_context(A). ∃r:((num → num) → num → num). " +
			"    cone_context_on(K, ν, Q) ∧ " +
			"    «attached».legs = C.legs + Q.legs ∧ " +
			"    (∀j:num. «attached».site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))) ∧ " +
			"    «full».legs = E.legs + Q.legs ∧ " +
			"    (∀j:num. «full».site(j) = COND(j < E.legs, E.site(j), Q.site(j - E.legs))) ∧ " +
			"    (∀x:(num → num). " +
			"        (x) ∈ cone_assignments(«full») ⇒ " +
			"        («old»(x)) ∈ cone_assignments(C) ∧ " +
			"        («forget»(x)) ∈ cone_assignments(E) ∧ " +
			"        (r(x)) ∈ cone_assignments(Q) ∧ " +
			"        «attached».body(«omit»(x)) = " +
			"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ " +
			"        «full».body(x) = " +
			"        site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x)))))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D, E *Expr[ConeContext[A]],
			F *Arrow[Nat, ConeProbe[A]],
			f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
			X *Arrow[Nat, GroupOps[Nat]],
			I *Arrow[Nat, Prod[Real, Real]],
			k *Expr[Nat],
		) {

			a.Induct(k)
			a.Base(
				"there is no probe factor for an empty list",
				Basic())
			a.Step(
				"adjoin the final probe to the common factor",
				func(b *Argument, previous Fact) {
					given := b.Assume()
					readsLeft := b.Have(
						"Every reading factors through the projection to C",
						"∀i:num. i < suc(k) ⇒ ∀x:(num → num). g(i, x) = f(i, «old»(x))",
						By(given))
					prefix := b.Have(
						"the preceding probes are valid on E",
						"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(E, X(i), I(i), g(i))",
						By(given, nat_order.LessThanSucClause))
					along := b.Have(
						"the preceding probes read only C",
						"∀i:num. i < k ⇒ ∀x:(num → num). g(i, x) = f(i, «old»(x))",
						By(readsLeft, nat_order.LessThanSucClause))
					factor := b.Have(
						"a nonempty prefix already has a common factor",
						"k = 0 ∨ "+
							"(∃Q:cone_context(A). ∃r:((num → num) → num → num). "+
							"    cone_context_on(K, ν, Q) ∧ "+
							"    «attached».legs = C.legs + Q.legs ∧ "+
							"    (∀j:num. «attached».site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))) ∧ "+
							"    «full».legs = E.legs + Q.legs ∧ "+
							"    (∀j:num. «full».site(j) = COND(j < E.legs, E.site(j), Q.site(j - E.legs))) ∧ "+
							"    (∀x:(num → num). "+
							"        (x) ∈ cone_assignments(«full») ⇒ "+
							"        («old»(x)) ∈ cone_assignments(C) ∧ "+
							"        («forget»(x)) ∈ cone_assignments(E) ∧ "+
							"        (r(x)) ∈ cone_assignments(Q) ∧ "+
							"        «attached».body(«omit»(x)) = "+
							"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ "+
							"        «full».body(x) = "+
							"        site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x)))))",
						By(along, prefix, previous, given))
					size := b.Have(
						"the product contains the variables of C and D",
						"E.arity = C.arity + D.arity",
						By(given, cone_product.ConeProductFields.At(K, C, D)))
					layout := b.Have(
						"the new variables are inserted after the original ones",
						"C.arity ≤ «attached».arity ∧ "+
							"«full».arity = «attached».arity + D.arity ∧ "+
							"(∀i:num. "+
							"    i < «attached».arity ⇒ "+
							"    «attached».alphabet(i) = «full».alphabet(«keep»(i)) ∧ "+
							"    «attached».sector(i) = «full».sector(«keep»(i))) ∧ "+
							"(∀i:num. "+
							"    i < D.arity ⇒ "+
							"    D.alphabet(i) = «full».alphabet(C.arity + i) ∧ D.sector(i) = «full».sector(C.arity + i))",
						By(given, At(listShape, K, C, D, E, F, f, g, k)))
					retained := b.Have(
						"all the original variables of E remain",
						"E.arity ≤ «full».arity",
						By(At(arity, K, E, F, g, k)))
					last := b.Have(
						"the last probe also reads only C",
						"∀x:(num → num). g(k, x) = f(k, «old»(x))",
						By(readsLeft, nat_order.LessThanSucClause))
					reading := b.Have(
						"it reads the same input after omitting D",
						"∀x:(num → num). g(k, «forget»(x)) = f(k, «old»(«omit»(x)))",
						Derive(func(d *Argument) {
							x := d.FixAs[Fun[Nat, Nat]]("x")
							d.Show(
								"restrict to the original variables",
								Simp(Fwd(last)),
								By(size, At(originalCut, C, D, E, x)))
						}))
					valid := b.Have(
						"the last probe and its argument are valid",
						"probe_on(K, ν, X(k), I(k), F(k)) ∧ probe_argument(E, X(k), I(k), g(k))",
						By(given, nat_order.LessThanSucClause))
					enlarged := b.Have(
						"the preceding probes extend E",
						"cone_context_on(K, ν, «full») ∧ (cone_extension(K, ν, E, «full», λi:num. i) ∨ «full» = E)",
						By(prefix, given, At(ProbeListExtension, K, ν, E, F, g, X, I, k)))
					left := b.TermAs[ConeContext[A]]("«attached»")
					full := b.TermAs[ConeContext[A]]("«full»")
					pulled := b.Have(
						"the last argument remains valid in the extension",
						"probe_argument(«full», X(k), I(k), «readE»)",
						By(
							enlarged,
							valid,
							At(
								argumentAlong, K, ν, E, full, X.Apply(k), I.Apply(k), b.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(k)"))))
					leftStep := b.Have(
						"append the last probe on C",
						"probe_list_attach(K, C, F, f, suc(k)) = probe_attach(K, «attached», F(k), «readC»)",
						By(ProbeListAttachDef))
					fullStep := b.Have(
						"append the same probe on E",
						"probe_list_attach(K, E, F, g, suc(k)) = probe_attach(K, «full», F(k), «readE»)",
						By(ProbeListAttachDef))
					onC := b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«readC»")
					onE := b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«readE»")
					b.Show(
						"now distinguish the first probe from subsequent probes",
						leftStep.Rw(),
						fullStep.Rw(),
						Derive(func(d *Argument) {
							d.Cases(d.TermAs[Bool]("k = 0"))
							d.When(
								"the prefix is empty",
								func(e *Argument, zero Fact) {
									empty := e.Have(
										"there are no previous variables to remove",
										"«attached» = C ∧ «full» = E",
										By(zero, ProbeListAttachDef))
									initial := e.Have(
										"the original pair of contexts admits the first reading",
										"E.arity = C.arity + D.arity ∧ "+
											"(∀x:(num → num). x ∈ cone_assignments(E) ⇒ «old»(x) ∈ cone_assignments(C)) ∧ "+
											"probe_on(K, ν, X(k), I(k), F(k)) ∧ "+
											"probe_argument(E, X(k), I(k), «readE») ∧ "+
											"(∀x:(num → num). g(k, «forget»(x)) = f(k, «old»(«omit»(x))))",
										By(reading, size, empty, given, valid, pulled))
									e.Show(
										"take the first probe context",
										By(empty, initial, At(firstFactor, K, ν, X.Apply(k), I.Apply(k), C, D, E, F.Apply(k), onC, onE)))
								})
							d.Otherwise(
								"the prefix is nonempty",
								func(e *Argument, positive Fact) {
									ready := e.Have(
										"the old factor and the last reading meet the extension hypotheses",
										"ultrametric_log_abs(K, ν) ∧ "+
											"cone_context_on(K, ν, C) ∧ "+
											"cone_context_on(K, ν, E) ∧ "+
											"probe_on(K, ν, X(k), I(k), F(k)) ∧ "+
											"probe_argument(«full», X(k), I(k), «readE») ∧ "+
											"C.arity ≤ «attached».arity ∧ "+
											"«full».arity = «attached».arity + D.arity ∧ "+
											"E.arity ≤ «full».arity ∧ "+
											"(∀x:(num → num). g(k, «forget»(x)) = f(k, «old»(«omit»(x)))) ∧ "+
											"(∃Q:cone_context(A). ∃r:((num → num) → num → num). "+
											"    cone_context_on(K, ν, Q) ∧ "+
											"    «attached».legs = C.legs + Q.legs ∧ "+
											"    (∀j:num. «attached».site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))) ∧ "+
											"    «full».legs = E.legs + Q.legs ∧ "+
											"    (∀j:num. «full».site(j) = COND(j < E.legs, E.site(j), Q.site(j - E.legs))) ∧ "+
											"    (∀x:(num → num). "+
											"        (x) ∈ cone_assignments(«full») ⇒ "+
											"        («old»(x)) ∈ cone_assignments(C) ∧ "+
											"        («forget»(x)) ∈ cone_assignments(E) ∧ "+
											"        (r(x)) ∈ cone_assignments(Q) ∧ "+
											"        «attached».body(«omit»(x)) = "+
											"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ "+
											"        «full».body(x) = "+
											"        site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x)))))",
										By(positive, reading, retained, layout, given, valid, factor, pulled))
									e.Show(
										"multiply the preceding factor by the final probe context",
										By(
											ready,
											At(extendFactor, K, ν, X.Apply(k), I.Apply(k), C, D, E, left, full, F.Apply(k), onC, onE)))
								})
						}))
				})
		})
}

// Reindex the product with the enlarged left factor. Its variables are
// now in the order of B, but its last two blocks of legs are reversed.
func probeListRotateValue(ctx *Script, rotatePair *GoalStackNode) *GoalStackNode {
	projections := probeProductProjections(ctx)

	legOrder := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). ∀C D E H B Q R:cone_context(A).",
		Hypotheses: []string{
			"E.legs = cone_product(K, C, D).legs",
			"E.site = cone_product(K, C, D).site",
			"H.legs = C.legs + Q.legs ∧ " +
				"(∀j:num. H.site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))) ∧ " +
				"B.legs = E.legs + Q.legs ∧ " +
				"(∀j:num. B.site(j) = COND(j < E.legs, E.site(j), Q.site(j - E.legs)))",
			"R.legs = cone_product(K, H, D).legs",
			"R.site = cone_product(K, H, D).site",
		},
		Conclusion: "B.legs = C.legs + D.legs + Q.legs ∧ " +
			"(∀j:num. " +
			"    B.site(j) = " +
			"    COND(j < C.legs + D.legs, " +
			"        COND(j < C.legs, C.site(j), D.site(j - C.legs)), " +
			"        Q.site(j - (C.legs + D.legs)))) ∧ " +
			"R.legs = C.legs + Q.legs + D.legs ∧ " +
			"(∀j:num. " +
			"    R.site(j) = " +
			"    COND(j < C.legs + Q.legs, " +
			"        COND(j < C.legs, C.site(j), Q.site(j - C.legs)), " +
			"        D.site(j - (C.legs + Q.legs))))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C, D, E, H, B, Q, R *Expr[ConeContext[A]],
			legs, sites, factor, rLegs, rSites Fact,
		) {

			original := a.Have(
				"E has the sites of C followed by those of D",
				"E.legs = C.legs + D.legs ∧ (∀j:num. E.site(j) = COND(j < C.legs, C.site(j), D.site(j - C.legs)))",
				By(legs, sites, cone_product.ConeProductFields.At(K, C, D)))
			moved := a.Have(
				"R has the sites of H followed by those of D",
				"R.legs = H.legs + D.legs ∧ (∀j:num. R.site(j) = COND(j < H.legs, H.site(j), D.site(j - H.legs)))",
				By(rLegs, rSites, cone_product.ConeProductFields.At(K, H, D)))
			a.Show(
				"the orders of the sites are C,D,Q and C,Q,D",
				By(Normalized, factor, original, moved))
		})

	productBody := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). ∀C D E:cone_context(A). ∀x:(num → num).",
		Hypotheses: []string{
			"E.arity = cone_product(K, C, D).arity ∧ " +
				"E.alphabet = cone_product(K, C, D).alphabet ∧ " +
				"(∀x:(num → num). " +
				"    x ∈ cone_assignments(cone_product(K, C, D)) ⇒ E.body(x) = cone_product(K, C, D).body(x))",
			"«forget»(x) ∈ cone_assignments(E)",
		},
		Conclusion: "E.body(«forget»(x)) = " +
			"site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), D.body(«part»(x)))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C, D, E *Expr[ConeContext[A]],
			x *Arrow[Nat, Nat],
			arity, alphabet, bodies, assignment Fact,
		) {

			assignments := a.Have(
				"E and the product have the same assignments",
				"cone_assignments(E) = cone_assignments(cone_product(K, C, D))",
				Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(arity), Fwd(alphabet)),
				Basic())
			size := a.Have(
				"E contains both blocks of variables",
				"E.arity = C.arity + D.arity",
				By(arity, cone_product.ConeProductFields.At(K, C, D)))
			cuts := a.Have(
				"splitting the assignment extracts the two original inputs",
				"«old»(«forget»(x)) = «old»(x) ∧ (λi:num. «forget»(x, C.arity + i)) = «part»(x)",
				By(size, At(projections, C, D, x)))
			body := a.Have(
				"the two bodies agree on the original input",
				"E.body(«forget»(x)) = cone_product(K, C, D).body(«forget»(x))",
				By(assignments, bodies, assignment))
			a.Show(
				"evaluate the product at the two inputs",
				body.Rw(),
				Simp(Fwd(cone_product.ConeProductDef), Fwd(cone_context.ConeBodyDef), Fwd(cuts)),
				By(
					cuts,
					cone_context.ConeAssignmentPullDef.At(
						a.TermAs[Nat]("C.arity"),
						a.TermAs[Fun[Nat, Nat]]("λi:num. i"),
						a.TermAs[Fun[Nat, Nat]]("«forget»(x)"))))
		})

	orderedBodies := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). ∀C D E H B Q R:cone_context(A). ∀r:((num → num) → num → num).",
		Hypotheses: []string{
			"E.arity = cone_product(K, C, D).arity ∧ " +
				"E.alphabet = cone_product(K, C, D).alphabet ∧ " +
				"E.sector = cone_product(K, C, D).sector ∧ " +
				"E.legs = cone_product(K, C, D).legs ∧ " +
				"E.site = cone_product(K, C, D).site ∧ " +
				"(∀x:(num → num). " +
				"    x ∈ cone_assignments(cone_product(K, C, D)) ⇒ E.body(x) = cone_product(K, C, D).body(x))",
			"H.legs = C.legs + Q.legs ∧ B.legs = E.legs + Q.legs",
			"R.arity = B.arity ∧ " +
				"R.alphabet = B.alphabet ∧ " +
				"R.sector = B.sector ∧ " +
				"R.legs = cone_product(K, H, D).legs ∧ " +
				"R.site = cone_product(K, H, D).site ∧ " +
				"(∀x:(num → num). R.body(x) = cone_product(K, H, D).body(«rotate»(x)))",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(B) ⇒ " +
				"    «omit»(x) ∈ cone_assignments(H) ∧ " +
				"    «part»(x) ∈ cone_assignments(D) ∧ " +
				"    cone_product(K, H, D).body(«rotate»(x)) = " +
				"    site_juxtapose(field_ring(K), H.legs, H.body(«omit»(x)), D.body(«part»(x)))",
			"∀x:(num → num). " +
				"    (x) ∈ cone_assignments(B) ⇒ " +
				"    («old»(x)) ∈ cone_assignments(C) ∧ " +
				"    («forget»(x)) ∈ cone_assignments(E) ∧ " +
				"    (r(x)) ∈ cone_assignments(Q) ∧ " +
				"    H.body(«omit»(x)) = site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ " +
				"    B.body(x) = site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x)))",
		},
		Conclusion: "∀x:(num → num). " +
			"    x ∈ cone_assignments(B) ⇒ " +
			"    ((«old»(x)) ∈ cone_assignments(C) ∧ " +
			"        («part»(x)) ∈ cone_assignments(D) ∧ " +
			"        (r(x)) ∈ cone_assignments(Q)) ∧ " +
			"    (B.body(x) = " +
			"        site_juxtapose(field_ring(K), " +
			"            C.legs + D.legs, " +
			"            site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), D.body(«part»(x))), " +
			"            Q.body(r(x))) ∧ " +
			"        R.body(x) = " +
			"        site_juxtapose(field_ring(K), " +
			"            C.legs + Q.legs, " +
			"            site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))), " +
			"            D.body(«part»(x))))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C, D, E, H, B, Q, R *Expr[ConeContext[A]],
			r *Arrow2[Fun[Nat, Nat], Nat, Nat],
			arity, alphabet, _, legs, _, bodies, counts, reordered, parts, factor Fact,
		) {

			size := a.Have(
				"the original leg counts add",
				"E.legs = C.legs + D.legs",
				By(legs, cone_product.ConeProductFields.At(K, C, D)))
			x := a.FixAs[Fun[Nat, Nat]]("x")
			input := a.Assume()
			original := a.Have(
				"the first two bodies come from the original product",
				"E.body(«forget»(x)) = site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), D.body(«part»(x)))",
				By(arity, alphabet, bodies, input, factor.At(x), At(productBody, K, C, D, E, x)))
			a.Show(
				"read off the same three bodies in their two orders",
				By(original, counts, size, reordered, parts.At(x), factor.At(x), input))
		})

	exchange := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D E H B Q R:cone_context(A). " +
			"∀r:((num → num) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_context_on(K, ν, B)",
			"cone_context_on(K, ν, R)",
			"E.arity = cone_product(K, C, D).arity ∧ " +
				"E.alphabet = cone_product(K, C, D).alphabet ∧ " +
				"E.sector = cone_product(K, C, D).sector ∧ " +
				"E.legs = cone_product(K, C, D).legs ∧ " +
				"E.site = cone_product(K, C, D).site ∧ " +
				"(∀x:(num → num). " +
				"    x ∈ cone_assignments(cone_product(K, C, D)) ⇒ E.body(x) = cone_product(K, C, D).body(x))",
			"R.arity = B.arity ∧ " +
				"R.alphabet = B.alphabet ∧ " +
				"R.sector = B.sector ∧ " +
				"R.legs = cone_product(K, H, D).legs ∧ " +
				"R.site = cone_product(K, H, D).site ∧ " +
				"(∀x:(num → num). R.body(x) = cone_product(K, H, D).body(«rotate»(x)))",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(B) ⇒ " +
				"    «omit»(x) ∈ cone_assignments(H) ∧ " +
				"    «part»(x) ∈ cone_assignments(D) ∧ " +
				"    cone_product(K, H, D).body(«rotate»(x)) = " +
				"    site_juxtapose(field_ring(K), H.legs, H.body(«omit»(x)), D.body(«part»(x)))",
			"cone_context_on(K, ν, Q) ∧ " +
				"H.legs = C.legs + Q.legs ∧ " +
				"(∀j:num. H.site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))) ∧ " +
				"B.legs = E.legs + Q.legs ∧ " +
				"(∀j:num. B.site(j) = COND(j < E.legs, E.site(j), Q.site(j - E.legs))) ∧ " +
				"(∀x:(num → num). " +
				"    (x) ∈ cone_assignments(B) ⇒ " +
				"    («old»(x)) ∈ cone_assignments(C) ∧ " +
				"    («forget»(x)) ∈ cone_assignments(E) ∧ " +
				"    (r(x)) ∈ cone_assignments(Q) ∧ " +
				"    H.body(«omit»(x)) = site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ " +
				"    B.body(x) = site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x))))",
		},
		Conclusion: "cone_value(K, p, R) = cone_value(K, p, B)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C, D, E, H, B, Q, R *Expr[ConeContext[A]],
			r *Arrow2[Fun[Nat, Nat], Nat, Nat],
			functional, validC, validD, validB, validR, product, reordered, parts, factor Fact,
		) {

			sites := a.Have(
				"the final two blocks of sites occur in opposite orders",
				"B.legs = C.legs + D.legs + Q.legs ∧ "+
					"(∀j:num. "+
					"    B.site(j) = "+
					"    COND(j < C.legs + D.legs, "+
					"        COND(j < C.legs, C.site(j), D.site(j - C.legs)), "+
					"        Q.site(j - (C.legs + D.legs)))) ∧ "+
					"R.legs = C.legs + Q.legs + D.legs ∧ "+
					"(∀j:num. "+
					"    R.site(j) = "+
					"    COND(j < C.legs + Q.legs, "+
					"        COND(j < C.legs, C.site(j), Q.site(j - C.legs)), "+
					"        D.site(j - (C.legs + Q.legs))))",
				By(product, factor, reordered, At(legOrder, K, C, D, E, H, B, Q, R)))
			inputs := a.Have(
				"all three inputs are admissible and both bodies have the stated order",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(B)"},
					Conclusion: "(«old»(x)) ∈ cone_assignments(C) ∧ " +
						"(«part»(x)) ∈ cone_assignments(D) ∧ " +
						"(r(x)) ∈ cone_assignments(Q) ∧ " +
						"(B.body(x) = " +
						"    site_juxtapose(field_ring(K), " +
						"        C.legs + D.legs, " +
						"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), D.body(«part»(x))), " +
						"        Q.body(r(x))) ∧ " +
						"    R.body(x) = " +
						"    site_juxtapose(field_ring(K), " +
						"        C.legs + Q.legs, " +
						"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))), " +
						"        D.body(«part»(x))))",
				},
				By(product, factor, reordered, parts, At(orderedBodies, K, C, D, E, H, B, Q, R, r)))
			a.Show(
				"Exchange the right factor and the probe readings on the same variables",
				By(
					sites,
					inputs,
					functional,
					validC,
					validD,
					validB,
					validR,
					reordered,
					factor,
					cone_restriction.ConeSwapReadings.At(K, ν, p, C, D, Q, B, R,
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«old»"),
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«part»"), r)))
		})
	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D E H B:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_context_on(K, ν, H)",
			"cone_context_on(K, ν, B)",
			"E.arity = cone_product(K, C, D).arity ∧ " +
				"E.alphabet = cone_product(K, C, D).alphabet ∧ " +
				"E.sector = cone_product(K, C, D).sector ∧ " +
				"E.legs = cone_product(K, C, D).legs ∧ " +
				"E.site = cone_product(K, C, D).site ∧ " +
				"(∀x:(num → num). " +
				"    x ∈ cone_assignments(cone_product(K, C, D)) ⇒ E.body(x) = cone_product(K, C, D).body(x))",
			"C.arity ≤ H.arity ∧ " +
				"B.arity = H.arity + D.arity ∧ " +
				"(∀i:num. " +
				"    i < H.arity ⇒ H.alphabet(i) = B.alphabet(«keep»(i)) ∧ H.sector(i) = B.sector(«keep»(i))) ∧ " +
				"(∀i:num. " +
				"    i < D.arity ⇒ D.alphabet(i) = B.alphabet(C.arity + i) ∧ D.sector(i) = B.sector(C.arity + i))",
			"∃Q:cone_context(A). ∃r:((num → num) → num → num). " +
				"    cone_context_on(K, ν, Q) ∧ " +
				"    H.legs = C.legs + Q.legs ∧ " +
				"    (∀j:num. H.site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))) ∧ " +
				"    B.legs = E.legs + Q.legs ∧ " +
				"    (∀j:num. B.site(j) = COND(j < E.legs, E.site(j), Q.site(j - E.legs))) ∧ " +
				"    (∀x:(num → num). " +
				"        (x) ∈ cone_assignments(B) ⇒ " +
				"        («old»(x)) ∈ cone_assignments(C) ∧ " +
				"        («forget»(x)) ∈ cone_assignments(E) ∧ " +
				"        (r(x)) ∈ cone_assignments(Q) ∧ " +
				"        H.body(«omit»(x)) = " +
				"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ " +
				"        B.body(x) = site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x))))",
		},
		Conclusion: "cone_value(K, p, B) = cone_value(K, p, H) + cone_value(K, p, D)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C, D, E, H, B *Expr[ConeContext[A]],
			functional, validC, validD, validH, validB, product, layout, exists Fact,
		) {

			sum := a.Have(
				"the enlarged left context still forms a product with D",
				"cone_context_on(K, ν, cone_product(K, H, D)) ∧ "+
					"cone_value(K, p, cone_product(K, H, D)) = cone_value(K, p, H) + cone_value(K, p, D)",
				By(functional, validH, validD, cone_product.ConeValueProduct.At(K, ν, p, H, D)))
			rotation := a.Have(
				"moving D past the new variables gives a triangular reindexing",
				"cone_triangular(cone_product(K, H, D), B, «rotate») ∧ "+
					"(∀x:(num → num). "+
					"    x ∈ cone_assignments(B) ⇒ "+
					"    «omit»(x) ∈ cone_assignments(H) ∧ "+
					"    «part»(x) ∈ cone_assignments(D) ∧ "+
					"    cone_product(K, H, D).body(«rotate»(x)) = "+
					"    site_juxtapose(field_ring(K), H.legs, H.body(«omit»(x)), D.body(«part»(x))))",
				By(layout, At(rotatePair, K, C, D, H, B)))
			reindexed := a.Have(
				"the reindexed product retains its value and has the variables of B",
				"cone_context_on(K, ν, «pivot») ∧ "+
					"cone_value(K, p, «pivot») = cone_value(K, p, cone_product(K, H, D)) ∧ "+
					"«pivot».arity = B.arity ∧ "+
					"«pivot».alphabet = B.alphabet ∧ "+
					"«pivot».sector = B.sector ∧ "+
					"«pivot».legs = cone_product(K, H, D).legs ∧ "+
					"«pivot».site = cone_product(K, H, D).site ∧ "+
					"(∀x:(num → num). «pivot».body(x) = cone_product(K, H, D).body(«rotate»(x)))",
				By(
					functional,
					cone_context.ConeAlphabets.Read(validB),
					sum,
					rotation,
					cone_reindex.ConeReindexedBody.At(K,
						ν,
						p,
						a.TermAs[ConeContext[A]]("cone_product(K, H, D)"),
						B,
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«rotate»"))))
			Q, r, factor := a.Unpack2As[ConeContext[A], Fun2[Fun[Nat, Nat], Nat, Nat]](exists, "Q", "r")
			equal := a.Have(
				"exchanging the last two blocks of legs now identifies the two values",
				"cone_value(K, p, «pivot») = cone_value(K, p, B)",
				By(
					reindexed,
					functional,
					validC,
					validD,
					validB,
					product,
					factor,
					rotation,
					At(exchange, K, ν, p, C, D, E, H, B, Q, a.TermAs[ConeContext[A]]("«pivot»"), r)))
			a.Show(
				"the contribution of D is unchanged",
				By(equal, reindexed, sum))
		})
}

// ProbeListCostProductLeft — a list reading only C costs the same on C and
// on any context agreeing with the product of C and D on its assignments.
// The probe variables and legs follow D in the latter. Move them before D
// to exhibit the product, then cancel the common contribution of D.
var ProbeListCostProductLeft = probeListCostProductLeftThm{family.Add(registry.ProofEntry{
	Name: "ProbeListCostProductLeft",
	Key:  "prop_be30bcdf1e640b98",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D E:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"E.arity = cone_product(K, C, D).arity ∧ " +
				"E.alphabet = cone_product(K, C, D).alphabet ∧ " +
				"E.sector = cone_product(K, C, D).sector ∧ " +
				"E.legs = cone_product(K, C, D).legs ∧ " +
				"E.site = cone_product(K, C, D).site ∧ " +
				"(∀x:(num → num). " +
				"    x ∈ cone_assignments(cone_product(K, C, D)) ⇒ E.body(x) = cone_product(K, C, D).body(x))",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
			"∀i:num. i < k ⇒ ∀x:(num → num). g(i, x) = f(i, «old»(x))",
		},
		Conclusion: "probe_list_cost(K, p, E, F, g, k) = probe_list_cost(K, p, C, F, f, k)",
		Abbrev: Abbrev{
			{Name: "right", Text: "λx:(num → num). λi:num. x(C.arity + i)"},

			{Name: "attached", Text: "probe_list_attach(K, C, F, f, k)"},
			{Name: "both", Text: "λx:(num → num). cone_assignment_pull(C.arity + D.arity, λi:num. i, x)"},
			{Name: "part", Text: "λx:(num → num). cone_assignment_pull(D.arity, λi:num. i, «right»(x))"},
			{Name: "joined", Text: "λx:(num → num). λi:num. " +
				"    COND(i < C.arity, «old»(x, i), «part»(x, i - C.arity))"},
			{Name: "move", Text: "λi:num. " +
				"    COND(i < C.arity, " +
				"        i, " +
				"        COND(i < H.arity, i + D.arity, COND(i < H.arity + D.arity, C.arity + (i - H.arity), i)))"},
			{Name: "restore", Text: "λi:num. " +
				"    COND(i < C.arity, " +
				"        i, " +
				"        COND(i < C.arity + D.arity, " +
				"            H.arity + (i - C.arity), " +
				"            COND(i < H.arity + D.arity, i - D.arity, i)))"},
			{Name: "keep", Text: "λi:num. COND(i < C.arity, i, i + D.arity)"},
			{Name: "rotate", Text: "λx:(num → num). λi:num. x(«move»(i))"},
			{Name: "omit", Text: "λx:(num → num). λi:num. x(«keep»(i))"},
			{Name: "afterH", Text: "probe_attach(K, H, F, f)"},
			{Name: "afterB", Text: "probe_attach(K, B, F, g)"},
			{Name: "full", Text: "probe_list_attach(K, E, F, g, k)"},
			{Name: "forget", Text: "λx:(num → num). cone_assignment_pull(E.arity, λi:num. i, x)"},
			{Name: "beforeB", Text: "λx:(num → num). cone_assignment_pull(B.arity, λi:num. i, x)"},
			{Name: "portB", Text: "λx:(num → num). λi:num. COND(i = 0, g(«beforeB»(x)), x(B.arity + i - 1))"},
			{Name: "combine", Text: "λv w:(num → num). λi:num. COND(i < Q.arity, v(i), w(i - Q.arity))"},

			{Name: "together", Text: "λx:(num → num). λi:num. " +
				"    COND(i < Q.arity, r(«beforeB»(x), i), «portB»(x, i - Q.arity))"},
			{Name: "leftOnce", Text: "probe_attach(K, C, F, f)"},
			{Name: "fullOnce", Text: "probe_attach(K, E, F, g)"},
			{Name: "portE", Text: "λx:(num → num). λi:num. COND(i = 0, g(«forget»(x)), x(E.arity + i - 1))"},
			{Name: "readC", Text: "λx:(num → num). f(k, «old»(x))"},
			{Name: "readE", Text: "λx:(num → num). g(k, «forget»(x))"},
			{Name: "pivot", Text: "cone_context_of(B.arity, " +
				"    B.alphabet, " +
				"    B.sector, " +
				"    cone_product(K, H, D).legs, " +
				"    cone_product(K, H, D).site, " +
				"    λx:(num → num). cone_product(K, H, D).body(«rotate»(x)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			restrict := probeRestrictionArgument(ctx)
			sameValue := probeListSameValue(ctx)
			layout, rotatePair := probeProductRotation(ctx)
			commonFactor := probeListFactor(ctx, layout, restrict)
			rotateValue := probeListRotateValue(ctx, rotatePair)

			prefix := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). ∀C D E:cone_context(A).",
				Hypotheses: []string{
					"E.arity = cone_product(K, C, D).arity ∧ " +
						"E.alphabet = cone_product(K, C, D).alphabet ∧ " +
						"E.sector = cone_product(K, C, D).sector ∧ " +
						"E.legs = cone_product(K, C, D).legs ∧ " +
						"E.site = cone_product(K, C, D).site ∧ " +
						"(∀x:(num → num). " +
						"    x ∈ cone_assignments(cone_product(K, C, D)) ⇒ E.body(x) = cone_product(K, C, D).body(x))",
				},
				Conclusion: "(∀x:(num → num). x ∈ cone_assignments(E) ⇒ «old»(x) ∈ cone_assignments(C)) ∧ " +
					"(∀i:num. i < C.arity ⇒ i < E.arity ∧ E.sector(i) = C.sector(i))",
			},
				func(a *Argument, K *Expr[FieldOps[A]], C, D, E *Expr[ConeContext[A]], product Fact) {

					a.Have(
						"the sector of each old variable stays fixed",
						"∀i:num. i < C.arity ⇒ i < E.arity ∧ E.sector(i) = C.sector(i)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							index := b.Assume()
							b.Show(
								"the initial variables precede D",
								Simp(
									Fwd(product),
									Fwd(cone_product.ConeProductDef),
									Fwd(cone_context.ConeArityDef),
									Fwd(cone_context.ConeAlphabetDef),
									Fwd(cone_context.ConeSectorDef)),
								ByArith(index))
						}))
					assignments := a.Have(
						"the product has the assignments of E",
						"cone_assignments(E) = cone_assignments(cone_product(K, C, D))",
						Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(product)),
						Basic())
					a.Have(
						"projection to C gives an admissible assignment",
						"∀x:(num → num). x ∈ cone_assignments(E) ⇒ «old»(x) ∈ cone_assignments(C)",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							input := b.Assume()
							b.Show(
								"split the product assignment",
								Simp(Fwd(cone_context.ConeAssignmentPullDef)),
								By(assignments, input, cone_product.ConeProductAssignmentParts.At(K, C, D, x)))
						}))
					a.Show(
						"each reading on C can therefore be used on E",
						Basic())
				})

			return ctx.Theorem(headline,
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C, D, E *Expr[ConeContext[A]],
					F *Arrow[Nat, ConeProbe[A]],
					f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
					X *Arrow[Nat, GroupOps[Nat]],
					I *Arrow[Nat, Prod[Real, Real]],
					k *Expr[Nat],
					functional, validC, validD, product, valid, along Fact,
				) {

					valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
					sum := a.Have(
						"the initial product has additive value",
						"cone_context_on(K, ν, cone_product(K, C, D)) ∧ "+
							"cone_value(K, p, cone_product(K, C, D)) = cone_value(K, p, C) + cone_value(K, p, D)",
						By(functional, validC, validD, cone_product.ConeValueProduct.At(K, ν, p, C, D)))
					original := a.Have(
						"the same value holds for E",
						"cone_context_on(K, ν, E) ∧ cone_value(K, p, E) = cone_value(K, p, C) + cone_value(K, p, D)",
						By(
							sum,
							product,
							functional,
							At(sameValue, K, ν, p, a.TermAs[ConeContext[A]]("cone_product(K, C, D)"), E)))
					projection := a.Have(
						"projection to C preserves assignments and sectors",
						"(∀x:(num → num). x ∈ cone_assignments(E) ⇒ «old»(x) ∈ cone_assignments(C)) ∧ "+
							"(∀i:num. i < C.arity ⇒ i < E.arity ∧ E.sector(i) = C.sector(i))",
						By(product, At(prefix, K, C, D, E)))
					pulled := a.Have(
						"every reading is valid on E",
						"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(E, X(i), I(i), g(i))",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							index := b.Assume()
							input := b.Have(
								"this argument only uses the original variables",
								"g(i) = λx:(num → num). f(i, «old»(x))",
								By(index, along.At(i)))
							b.Show(
								"read the restriction to C",
								input.Rw(),
								By(
									index,
									projection,
									valid.At(i),
									At(restrict, C, E, X.Apply(i), I.Apply(i), b.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)"))))
						}))
					factor := a.Have(
						"a nonempty list supplies one common factor",
						"k = 0 ∨ "+
							"(∃Q:cone_context(A). ∃r:((num → num) → num → num). "+
							"    cone_context_on(K, ν, Q) ∧ "+
							"    «attached».legs = C.legs + Q.legs ∧ "+
							"    (∀j:num. «attached».site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))) ∧ "+
							"    «full».legs = E.legs + Q.legs ∧ "+
							"    (∀j:num. «full».site(j) = COND(j < E.legs, E.site(j), Q.site(j - E.legs))) ∧ "+
							"    (∀x:(num → num). "+
							"        (x) ∈ cone_assignments(«full») ⇒ "+
							"        («old»(x)) ∈ cone_assignments(C) ∧ "+
							"        («forget»(x)) ∈ cone_assignments(E) ∧ "+
							"        (r(x)) ∈ cone_assignments(Q) ∧ "+
							"        «attached».body(«omit»(x)) = "+
							"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ "+
							"        «full».body(x) = "+
							"        site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x)))))",
						By(
							pulled,
							valuation,
							projection,
							product,
							validC,
							original,
							along,
							At(commonFactor, K, ν, C, D, E, F, f, g, X, I, k)))
					attached := a.Have(
						"the value after attachment still splits off D",
						"cone_value(K, p, «full») = cone_value(K, p, «attached») + cone_value(K, p, D)",
						Derive(func(b *Argument) {
							b.Cases(b.TermAs[Bool]("k = 0"))
							b.When(
								"the list is empty",
								func(d *Argument, zero Fact) {
									empty := d.Have(
										"the two attachments are the original contexts",
										"«attached» = C ∧ «full» = E",
										By(zero, ProbeListAttachDef))
									d.Show(
										"use the initial value",
										By(Normalized, empty, original))
								})
							b.Otherwise(
								"there is at least one reading",
								func(d *Argument, positive Fact) {
									shape := d.Have(
										"the variable blocks admit the rotation",
										"C.arity ≤ «attached».arity ∧ "+
											"«full».arity = «attached».arity + D.arity ∧ "+
											"(∀i:num. "+
											"    i < «attached».arity ⇒ "+
											"    «attached».alphabet(i) = «full».alphabet(«keep»(i)) ∧ "+
											"    «attached».sector(i) = «full».sector(«keep»(i))) ∧ "+
											"(∀i:num. "+
											"    i < D.arity ⇒ "+
											"    D.alphabet(i) = «full».alphabet(C.arity + i) ∧ D.sector(i) = «full».sector(C.arity + i))",
										By(product, At(layout, K, C, D, E, F, f, g, k)))
									left := d.Have(
										"the attachment on C is a context",
										"cone_context_on(K, ν, «attached»)",
										By(valuation, validC, valid, At(ProbeListExtension, K, ν, C, F, f, X, I, k)))
									full := d.Have(
										"the attachment on E is a context",
										"cone_context_on(K, ν, «full»)",
										By(pulled, valuation, original, At(ProbeListExtension, K, ν, E, F, g, X, I, k)))
									common := d.Have(
										"both attachments carry the same factor",
										"∃Q:cone_context(A). ∃r:((num → num) → num → num). "+
											"    cone_context_on(K, ν, Q) ∧ "+
											"    «attached».legs = C.legs + Q.legs ∧ "+
											"    (∀j:num. «attached».site(j) = COND(j < C.legs, C.site(j), Q.site(j - C.legs))) ∧ "+
											"    «full».legs = E.legs + Q.legs ∧ "+
											"    (∀j:num. «full».site(j) = COND(j < E.legs, E.site(j), Q.site(j - E.legs))) ∧ "+
											"    (∀x:(num → num). "+
											"        (x) ∈ cone_assignments(«full») ⇒ "+
											"        («old»(x)) ∈ cone_assignments(C) ∧ "+
											"        («forget»(x)) ∈ cone_assignments(E) ∧ "+
											"        (r(x)) ∈ cone_assignments(Q) ∧ "+
											"        «attached».body(«omit»(x)) = "+
											"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), Q.body(r(x))) ∧ "+
											"        «full».body(x) = "+
											"        site_juxtapose(field_ring(K), E.legs, E.body(«forget»(x)), Q.body(r(x))))",
										By(positive, factor))
									d.Show(
										"move this factor before D",
										By(
											common,
											shape,
											functional,
											validC,
											validD,
											product,
											left,
											full,
											At(
												rotateValue,
												K,
												ν,
												p,
												C,
												D,
												E,
												d.TermAs[ConeContext[A]]("«attached»"),
												d.TermAs[ConeContext[A]]("«full»"))))
								})
						}))
					a.Show(
						"cancel the value of D and the identical seed sums",
						Simp(Fwd(ProbeListCostDef)),
						ByArith(attached, original))
				})
		}),
})}
