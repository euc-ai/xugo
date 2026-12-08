// indexed_product_maps.go — the linear maps an indexed product carries by
// its coordinatewise operations: evaluation at an index out of it, a family
// of linear maps into it, and finite sums computed coordinate by coordinate.

package function_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedProductEvaluation — at an index of J, evaluation is a linear map
// from the product onto the factor there, the operations being taken
// coordinate by coordinate.
var IndexedProductEvaluation = indexedProductEvaluationThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductEvaluation",
	Key:  "prop_f4ce0b42ef111a27",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(I). ∀M:(I → module_ops(A, B)). ∀j:I.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀i:I. i ∈ J ⇒ module_on(R, M(i))",
			"j ∈ J",
		},
		Conclusion: "module_homomorphism(R, indexed_product_module(J, M), M(j), λc:(I → B). c(j))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[I]],
		M *Arrow[I, ModuleOps[A, B]],
		j *Expr[I],
		ring, factors, active Fact,
	) {
		a.Show(
			"the operations of the product are taken coordinate by coordinate",
			module_homomorphism.ModuleHomomorphismDef.Intro(
				Case(
					"the product is a module",
					By(ring, factors, IndexedProductModule.At(R, J, M))),
				Case(
					"and so is the factor at j",
					By(active, factors)),
				Case(
					"a member of the product takes its value at j in M(j)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(active)),
				Case(
					"the value of a sum is the sum of the values",
					Basic()),
				Case(
					"the value of a multiple is the multiple of the value",
					Basic()),
			))
	}),
})}

// IndexedProductSumApply — a finite sum in the product is computed
// coordinate by coordinate: at an index of J its value is the sum, in the
// factor there, of the values of the summands.
var IndexedProductSumApply = indexedProductSumApplyThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductSumApply",
	Key:  "prop_970491a2084641bc",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(I). " +
			"∀M:(I → module_ops(A, B)). " +
			"∀s:set(D). " +
			"∀G:(D → I → B). " +
			"∀j:I.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀i:I. i ∈ J ⇒ module_on(R, M(i))",
			"finite(s)",
			"∀x:D. x ∈ s ⇒ G(x) ∈ indexed_product_module(J, M).carrier",
			"j ∈ J",
		},
		Conclusion: "module_sum(indexed_product_module(J, M).add, " +
			"    indexed_product_module(J, M).zero, " +
			"    s, " +
			"    G, " +
			"    j) = " +
			"module_sum(M(j).add, M(j).zero, s, λx:D. G(x, j))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[I]],
		M *Arrow[I, ModuleOps[A, B]],
		s *Expr[Set[D]],
		G *Arrow[D, Fun[I, B]],
		j *Expr[I],
		ring, factors, finite, summands, active Fact,
	) {
		a.Show(
			"evaluation at j is linear, so it carries the sum to the sum of the values",
			By(
				At(IndexedProductEvaluation, R, J, M, j),
				ring,
				factors,
				active,
				finite,
				summands,
				module_homomorphism.HomSum.At(R,
					a.TermAs[ModuleOps[A, Fun[I, B]]]("indexed_product_module(J, M)"),
					M.Apply(j),
					a.TermAs[Fun[Fun[I, B], B]]("λc:(I → B). c(j)"),
					s,
					G)))
	}),
})}

// IndexedFamilyHom — linear maps g(t): P → N(t), one at each point t of K,
// make one linear map from P into the product of the N(t) over a set L
// containing K, x ↦ (t ↦ g(t, x) on K, zero elsewhere): the universal
// property of the product, its laws those of each g(t), coordinate by
// coordinate.
var IndexedFamilyHom = indexedFamilyHomThm{family.Add(registry.ProofEntry{
	Name: "IndexedFamilyHom",
	Key:  "prop_3a07bbc7c96f46c8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀P:module_ops(A, B). " +
			"∀L K:set(E). " +
			"∀N:(E → module_ops(A, C)). " +
			"∀g:(E → B → C).",
		Hypotheses: []string{
			"module_on(R, P)",
			"∀t:E. t ∈ L ⇒ module_on(R, N(t))",
			"K ⊆ L",
			"∀t:E. t ∈ K ⇒ module_homomorphism(R, P, N(t), g(t))",
		},
		Conclusion: "module_homomorphism(R, " +
			"    P, " +
			"    indexed_product_module(L, N), " +
			"    λx:B. λt:E. COND(t ∈ K, g(t, x), N(t).zero))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		P *Expr[ModuleOps[A, B]],
		L, K *Expr[Set[E]],
		N *Arrow[E, ModuleOps[A, C]],
		g *Arrow2[E, B, C],
		source module.ModuleFact[on.R, on.P],
		factors, inside, homs Fact,
	) {
		target := a.Have(
			"the product of the N(t) over L is a module",
			"module_on(R, indexed_product_module(L, N))",
			By(module.RingOn.Read(source), factors, IndexedProductModule.At(R, L, N)))
		a.Show(
			"the map is linear coordinate by coordinate",
			module_homomorphism.ModuleHomomorphismDef.Intro(
				Case(
					"P is a module",
					By(source)),
				Case(
					"and so is the product",
					By(target)),
				Case(
					"the image of a vector of P lies in N(t) at every t of L and is zero off L",
					Derive(func(b *Argument) {
						b.FixAs[B]("x")
						member := b.Assume()
						images := b.Have(
							"on K the value g(t, x) lies in N(t)",
							"∀t:E. t ∈ K ⇒ g(t, x) ∈ N(t).carrier",
							By(member, homs, module_homomorphism.HomIn))
						zeros := b.Have(
							"each N(t) over L holds its zero",
							"∀t:E. t ∈ L ⇒ N(t).zero ∈ N(t).carrier",
							Derive(func(c *Argument) {
								c.FixAs[E]("t")
								local := c.Have(
									"N(t) is a module",
									"module_on(R, N(t))",
									By(c.Assume(), factors))
								c.Show(
									"the zero of a module lies in it",
									By(group.OneIn.Read(module.AddGroupOn.Read(local))))
							}))
						b.Show(
							"and elsewhere the value is the zero of N(t), which lies in N(t) on L",
							Simp(
								Fwd(IndexedProductModuleDef),
								Fwd(module_record.ModCarrierDef),
								Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(images, zeros, inside))
					})),
				Case(
					"the map is additive, coordinate by coordinate",
					Derive(func(b *Argument) {
						b.FixAs[B]("x")
						b.FixAs[B]("y")
						members := b.Assume()
						b.Do(Funext())
						t := b.FixAs[E]("t")
						b.Cases(b.Term("t ∈ K"))
						b.When(
							"on K, g(t) is additive",
							func(c *Argument, inK Fact) {
								inL := c.Have(
									"t lies in L",
									"t ∈ L",
									BySets(inK, inside))
								c.Show(
									"g(t) at a sum",
									By(members, inK, inL, homs.At(t), module_homomorphism.HomAdd))
							})
						b.Otherwise(
							"off K both summands are zero",
							func(c *Argument, offK Fact) {
								c.Cases(c.Term("t ∈ L"))
								c.When(
									"on L, zero plus zero is zero",
									func(d *Argument, inL Fact) {
										additive := module.AddGroupOn.Read(d.Have(
											"N(t) is a module",
											"module_on(R, N(t))",
											By(inL, factors)))
										d.Show(
											"the zero of N(t) is its additive identity",
											By(offK, inL, group.RightIdentityOn.Read(additive), group.OneIn.Read(additive)))
									})
								c.Otherwise(
									"off L both sides are the zero of N(t)",
									func(d *Argument, offL Fact) {
										d.Show(
											"the prescribed zero",
											By(offK, offL))
									})
							})
					})),
				Case(
					"the map commutes with scaling, coordinate by coordinate",
					Derive(func(b *Argument) {
						b.FixAs[A]("r")
						b.FixAs[B]("x")
						members := b.Assume()
						b.Do(Funext())
						t := b.FixAs[E]("t")
						b.Cases(b.Term("t ∈ K"))
						b.When(
							"on K, g(t) commutes with scaling",
							func(c *Argument, inK Fact) {
								inL := c.Have(
									"t lies in L",
									"t ∈ L",
									BySets(inK, inside))
								c.Show(
									"g(t) at a multiple",
									By(members, inK, inL, homs.At(t), module_homomorphism.HomSmul))
							})
						b.Otherwise(
							"off K the value is zero",
							func(c *Argument, offK Fact) {
								c.Cases(c.Term("t ∈ L"))
								c.When(
									"on L, a multiple of zero is zero",
									func(d *Argument, inL Fact) {
										local := d.Have(
											"N(t) is a module",
											"module_on(R, N(t))",
											By(inL, factors))
										d.Show(
											"scaling the zero of N(t)",
											By(offK, inL, members, local, module.SmulZero))
									})
								c.Otherwise(
									"off L both sides are the zero of N(t)",
									func(d *Argument, offL Fact) {
										d.Show(
											"the prescribed zero",
											By(offK, offL))
									})
							})
					})),
			))
	}),
})}
