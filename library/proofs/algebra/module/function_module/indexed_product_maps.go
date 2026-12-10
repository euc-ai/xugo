// indexed_product_maps.go — the linear maps an indexed product carries by
// its coordinatewise operations: evaluation at an index out of it, a family
// of linear maps into it, finite sums computed coordinate by coordinate, and
// the restriction that identifies a module of functions with the product of
// its values on J.

package function_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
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

// IndexedRestrictionIsomorphism — a module P of functions on I is the
// product of modules M(i) over J, by restriction to J padded with the zero
// of M(i) off J, once evaluation at each index of J is linear into M(i), a
// member of P is determined by its values on J, and every family of values
// in the M(i) over J is the restriction of a member: the restriction is
// linear by the universal property of the product, one-to-one because its
// values on J are the member's, and onto because a member of the product is
// zero off J.
var IndexedRestrictionIsomorphism = indexedRestrictionIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "IndexedRestrictionIsomorphism",
	Key:  "prop_ac2e006a25f0945e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀P:module_ops(A, I → B). ∀J:set(I). ∀M:(I → module_ops(A, B)).",
		Hypotheses: []string{
			"module_on(R, P)",
			"∀i:I. i ∈ J ⇒ module_homomorphism(R, P, M(i), λu:(I → B). u(i))",
			"∀u v:(I → B). u ∈ P.carrier ∧ v ∈ P.carrier ∧ (∀i:I. i ∈ J ⇒ u(i) = v(i)) ⇒ u = v",
			"∀w:(I → B). " +
				"    (∀i:I. i ∈ J ⇒ w(i) ∈ M(i).carrier) ⇒ ∃u:(I → B). u ∈ P.carrier ∧ (∀i:I. i ∈ J ⇒ u(i) = w(i))",
		},
		Conclusion: "module_isomorphism(R, P, indexed_product_module(J, M), «restrict»)",
		Abbrev: Abbrev{
			{Name: "restrict", Text: "λu:(I → B). λi:I. COND(i ∈ J, u(i), M(i).zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		P *Expr[ModuleOps[A, Fun[I, B]]],
		J *Expr[Set[I]],
		M *Arrow[I, ModuleOps[A, B]],
		source module.ModuleFact[on.R, on.P],
		evaluations, determined, attained Fact,
	) {
		factors := a.Have(
			"each M(i) over J is a module, the target of the evaluation at i",
			"∀i:I. i ∈ J ⇒ module_on(R, M(i))",
			By(evaluations, module_homomorphism.HomTarget))
		linear := a.Have(
			"the restriction is linear, its coordinate at i being the evaluation at i",
			"module_homomorphism(R, P, indexed_product_module(J, M), «restrict»)",
			By(
				source,
				factors,
				evaluations,
				set_order.SubsetRefl,
				IndexedFamilyHom.At(R, P, J, J, M, a.TermAs[Fun2[I, Fun[I, B], B]]("λi:I. λu:(I → B). u(i)"))))
		oneToOne := a.Have(
			"members of P with one restriction agree on J, so they are equal",
			"injective_on(P.carrier, «restrict»)",
			By(determined, functions.InjectiveOnDef))
		onto := a.Have(
			"the restriction carries P onto the product",
			"image(«restrict», P.carrier) = indexed_product_module(J, M).carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[I, B]]("w")
				b.Iff()
				b.Forward(
					"the restriction of a member of P lies in the product",
					func(c *Argument, in Fact) {
						_, from := c.UnpackAs[Fun[I, B]](c.Simplified(in, Fwd(set_basic.InImage)), "u")
						c.Show(
							"the restriction is linear into the product",
							By(from, IndexedProductModuleDef, module_homomorphism.HomIn.Read(linear)))
					})
				b.Backward(
					"a member of the product is the restriction of a member of P with its values on J",
					func(c *Argument, in Fact) {
						values := c.Conjuncts(
							c.Simplified(in, Fwd(IndexedProductModuleDef), Fwd(indexed_functions.IndexedFunctionsDef)),
							"w takes its values in the M(i) on J",
							"w is zero off J")
						c.Show(
							"a member of P with the values of w on J restricts to w",
							By(values[0], values[1], attained.At(w), set_basic.InImage))
					})
			}))
		a.Show(
			"a linear bijection is an isomorphism",
			By(linear, oneToOne, onto, module_homomorphism.ModuleIsomorphismDef))
	}),
})}

// IndexedProductReindexing — a product over N of factors that are all the
// module P is the module of P-valued functions on T, for u mapping T one to
// one onto N, by reading a member at u(t) on T and taking the zero of P off
// T: the reading is linear, its value at t being the evaluation at u(t); it
// is one-to-one because u reaches every index of N and a member of the
// product is zero off N; and it is onto because a function on T, carried to
// N along the inverse of u, is a member of the product that reads as it.
var IndexedProductReindexing = indexedProductReindexingThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductReindexing",
	Key:  "prop_10efc51edfb25186",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀N:set(I). " +
			"∀M:(I → module_ops(A, B)). " +
			"∀P:module_ops(A, B). " +
			"∀T:set(E). " +
			"∀u:(E → I).",
		Hypotheses: []string{
			"module_on(R, P)",
			"∀i:I. i ∈ N ⇒ M(i) = P",
			"injective_on(T, u)",
			"image(u, T) = N",
		},
		Conclusion: "module_isomorphism(R, indexed_product_module(N, M), function_module(P, T), «reindex»)",
		Abbrev: Abbrev{
			{Name: "reindex", Text: "λβ:(I → B). λt:E. COND(t ∈ T, β(u(t)), P.zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		N *Expr[Set[I]],
		M *Arrow[I, ModuleOps[A, B]],
		P *Expr[ModuleOps[A, B]],
		T *Expr[Set[E]],
		u *Arrow[E, I],
		source module.ModuleFact[on.R, on.P],
		factors, injective, covers Fact,
	) {
		modules := a.Have(
			"each factor over N is the module P",
			"∀i:I. i ∈ N ⇒ module_on(R, M(i))",
			By(Normalized, source, factors))
		into := a.Have(
			"u carries T into N",
			"∀t:E. t ∈ T ⇒ u(t) ∈ N",
			BySets(covers))
		evaluations := a.Have(
			"at a point t of T, reading a member at u(t) is linear into P",
			"∀t:E. t ∈ T ⇒ module_homomorphism(R, indexed_product_module(N, M), P, λβ:(I → B). β(u(t)))",
			Derive(func(b *Argument) {
				t := b.FixAs[E]("t")
				inT := b.Assume()
				ut := b.TermAs[I]("u(t)")
				b.Show(
					"evaluation at the index u(t), whose factor is P",
					By(
						Normalized,
						inT,
						into.At(t),
						factors.At(ut),
						module.RingOn.Read(source),
						modules,
						IndexedProductEvaluation.At(R, N, M, ut)))
			}))
		linear := a.Have(
			"the reading is linear, its value at t being the evaluation at u(t)",
			"module_homomorphism(R, indexed_product_module(N, M), function_module(P, T), «reindex»)",
			By(
				source,
				evaluations,
				module.RingOn.Read(source),
				modules,
				IndexedProductModule.At(R, N, M),
				PaddedFamilyHom.At(R,
					a.TermAs[ModuleOps[A, Fun[I, B]]]("indexed_product_module(N, M)"),
					P,
					T,
					a.TermAs[Fun2[E, Fun[I, B], B]]("λt:E. λβ:(I → B). β(u(t))"))))
		oneToOne := a.Have(
			"members of the product that read alike are equal",
			"injective_on(indexed_product_module(N, M).carrier, «reindex»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[I, B]]("β")
				b.FixAs[Fun[I, B]]("γ")
				given := b.Conjuncts(
					b.Assume(),
					"β is a member of the product",
					"so is γ",
					"β and γ read alike")
				βParts := b.Conjuncts(
					b.Simplified(given[0], Fwd(IndexedProductModuleDef), Fwd(indexed_functions.IndexedFunctionsDef)),
					"β takes its values in the factors on N",
					"β is zero off N")
				γParts := b.Conjuncts(
					b.Simplified(given[1], Fwd(IndexedProductModuleDef), Fwd(indexed_functions.IndexedFunctionsDef)),
					"γ takes its values in the factors on N",
					"γ is zero off N")
				b.Do(Funext())
				i := b.FixAs[I]("i")
				b.Cases(b.Term("i ∈ N"))
				b.When(
					"on N, i is u(t) for a t of T, where β and γ are read alike",
					func(c *Argument, inN Fact) {
						_, at := c.ObtainAs[E](
							"i is the image of a point of T",
							"∃t:E. t ∈ T ∧ i = u(t)",
							By(inN, covers, set_basic.InImage))
						same := c.Have(
							"β and γ read alike at t",
							"«reindex»(β, t) = «reindex»(γ, t)",
							given[2].CongrArg(c.Term("λf:(E → B). f(t)")),
							Basic())
						c.Show(
							"so their values at u(t), which is i, agree",
							By(Normalized, at, same))
					})
				b.Otherwise(
					"off N both are the zero of M(i)",
					func(c *Argument, offN Fact) {
						c.Show(
							"the prescribed zero",
							By(Normalized, offN, βParts[1].At(i), γParts[1].At(i)))
					})
			}))
		onto := a.Have(
			"the reading carries the product onto the functions on T",
			"image(«reindex», indexed_product_module(N, M).carrier) = function_module(P, T).carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[E, B]]("w")
				b.Iff()
				b.Forward(
					"the reading of a member of the product is a function on T",
					func(c *Argument, in Fact) {
						_, from := c.UnpackAs[Fun[I, B]](c.Simplified(in, Fwd(set_basic.InImage)), "β")
						c.Show(
							"the reading is linear into the functions on T",
							By(from, module_homomorphism.HomIn.Read(linear)))
					})
				b.Backward(
					"a function on T is the reading of its transport to N along the inverse of u",
					func(c *Argument, in Fact) {
						values := c.Conjuncts(
							c.Simplified(in, Fwd(FunModuleDef)),
							"w takes its values in P",
							"w is zero off T")
						_, vDef := c.LetAs[Fun[I, B]]("v", "λi:I. COND(i ∈ N, w(inverse_on(T, u, i)), M(i).zero)")
						member := c.Have(
							"v is a member of the product",
							"v ∈ indexed_product_module(N, M).carrier",
							Simp(Fwd(IndexedProductModuleDef), Fwd(indexed_functions.IndexedFunctionsDef)),
							By(values[0], factors, vDef))
						reads := c.Have(
							"v reads as w",
							"«reindex»(v) = w",
							Funext(),
							Derive(func(d *Argument) {
								t := d.FixAs[E]("t")
								d.Cases(d.Term("t ∈ T"))
								d.When(
									"on T, u(t) lies in N and the inverse of u takes it back to t",
									func(e *Argument, inT Fact) {
										e.Show(
											"the value of w at t",
											By(vDef, inT, into.At(t), injective, functions.InverseOnLeft.At(T, u, t)))
									})
								d.Otherwise(
									"off T both are the zero of P",
									func(e *Argument, offT Fact) {
										e.Show(
											"the prescribed zero",
											By(offT, values[1].At(t)))
									})
							}))
						c.Show(
							"w is the reading of a member of the product",
							By(member, reads, set_basic.InImage))
					})
			}))
		a.Show(
			"a linear bijection is an isomorphism",
			By(linear, oneToOne, onto, module_homomorphism.ModuleIsomorphismDef))
	}),
})}
