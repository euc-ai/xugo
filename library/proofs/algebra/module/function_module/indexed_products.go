// Coordinate maps preserve products, exactness and finite sums.

package function_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedProductModule — the normalized sections of a family of modules form a
// module over their common scalar ring. The operations use each factor on J
// and return its prescribed zero off J.
var IndexedProductModule = indexedProductModuleThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductModule",
	Key:  "prop_2699d1318b2fa5c0",
	Reading: "The scalar ring hypothesis is needed only for J empty, when the " +
		"product is the singleton zero module and the factor hypothesis is " +
		"vacuous. For J nonempty, module_on of an active factor already contains it.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(I). ∀M:(I → module_ops(A, B)).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀i:I. i ∈ J ⇒ module_on(R, M(i))",
		},
		Conclusion: "module_on(R, indexed_product_module(J, M))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[I]],
		M *Arrow[I, ModuleOps[A, B]],
		ring, factors Fact,
	) {
		factorLaws := a.Simplified(factors, Fwd(module.ModuleOn))
		membership := Simp(Fwd(indexed_functions.IndexedFunctionsDef))
		a.Show(
			"the ring and the coordinate laws give the product module axioms",
			Simp(Fwd(module.ModuleOn)),
			SplitConjAll(
				Case(
					"the scalars form the given commutative ring",
					By(ring)),
				Case(
					"the vectors form a group under coordinatewise addition",
					Derive(func(b *Argument) {
						additiveLaws := b.Simplified(
							factorLaws,
							Fwd(module_record.ModuleAdditiveGroupDef),
							Fwd(group.GroupOn))
						b.Show(
							"the additive group laws hold at each coordinate",
							Simp(Fwd(group.GroupOn), Fwd(module_record.ModuleAdditiveGroupDef)),
							SplitConjAll(
								Case(
									"the zero section takes the zero of each active factor",
									membership,
									By(additiveLaws)),
								Case(
									"sums stay in each active factor and take zero elsewhere",
									membership,
									By(additiveLaws)),
								Case(
									"negatives stay in each active factor and take zero elsewhere",
									membership,
									By(additiveLaws)),
								Case(
									"addition associates in each active factor and both sums vanish outside J",
									Funext(),
									membership,
									By(additiveLaws)),
								Case(
									"the zero section acts as a left identity on J and each section already vanishes off J",
									Funext(),
									membership,
									Derive(func(c *Argument) {
										zeroActs := c.Have(
											"the zero of an active factor is its left additive identity",
											"∀i:I. ∀v:B. i ∈ J ∧ v ∈ M(i).carrier ⇒ M(i).add(M(i).zero, v) = v",
											By(additiveLaws))
										c.Show(
											"each coordinate is unchanged by adding the zero section",
											By(Normalized, zeroActs))
									})),
								Case(
									"a section added to its negative gives the zero section at every coordinate",
									Funext(),
									membership,
									By(additiveLaws))))
					})),
				Case(
					"addition commutes in each active factor and both sums vanish outside J",
					Funext(),
					membership,
					By(factorLaws)),
				Case(
					"scaling preserves membership on J and returns zero off J",
					membership,
					By(factorLaws)),
				Case(
					"scalar multiplication distributes over sums of sections at each active coordinate",
					Funext(),
					membership,
					By(factorLaws)),
				Case(
					"a sum of scalars distributes at each active coordinate",
					Funext(),
					membership,
					By(factorLaws)),
				Case(
					"successive scalings multiply their scalars at each active coordinate",
					Funext(),
					membership,
					By(factorLaws)),
				Case(
					"one fixes every active coordinate and sections already take zero elsewhere",
					Funext(),
					membership,
					By(factorLaws))))
	}),
})}

// IndexedMapHom — maps of the factors that are homomorphisms give a
// homomorphism of the products: at an active index the coordinate is the
// factor map, off J both sides are the target zero.
var IndexedMapHom = indexedMapHomThm{family.Add(registry.ProofEntry{
	Name: "IndexedMapHom",
	Key:  "prop_1decb08b5099c6af",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(I). " +
			"∀M:(I → module_ops(A, B)). " +
			"∀N:(I → module_ops(A, C)). " +
			"∀f:(I → B → C).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀i:I. i ∈ J ⇒ module_homomorphism(R, M(i), N(i), f(i))",
		},
		Conclusion: "module_homomorphism(R, " +
			"    indexed_product_module(J, M), " +
			"    indexed_product_module(J, N), " +
			"    indexed_module_map(J, N, f))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[I]],
		M *Arrow[I, ModuleOps[A, B]],
		N *Arrow[I, ModuleOps[A, C]],
		f *Arrow2[I, B, C],
		ring, maps Fact,
	) {
		sourceOn := a.Have(
			"the source product is a module",
			"module_on(R, indexed_product_module(J, M))",
			By(ring, maps, module_homomorphism.HomSource, IndexedProductModule.At(R, J, M)))
		targetOn := a.Have(
			"the target product is a module",
			"module_on(R, indexed_product_module(J, N))",
			By(ring, maps, module_homomorphism.HomTarget, IndexedProductModule.At(R, J, N)))
		carrier := RuleSet(
			Fwd(IndexedProductModuleDef),
			Fwd(module_record.ModCarrierDef),
			Fwd(indexed_functions.IndexedFunctionsDef))
		preserves := a.Have(
			"the map carries the source product into the target product",
			Statement{
				Binders:    "∀s:(I → B).",
				Hypotheses: []string{"s ∈ indexed_product_module(J, M).carrier"},
				Conclusion: "indexed_module_map(J, N, f, s) ∈ indexed_product_module(J, N).carrier",
			},
			Simp(carrier, Fwd(IndexedModuleMapDef)),
			By(maps, module_homomorphism.HomIn))
		adds := a.Have(
			"the map preserves sums",
			Statement{
				Binders: "∀s t:(I → B).",
				Hypotheses: []string{
					"s ∈ indexed_product_module(J, M).carrier",
					"t ∈ indexed_product_module(J, M).carrier",
				},
				Conclusion: "indexed_module_map(J, N, f, indexed_product_module(J, M).add(s, t)) = " +
					"indexed_product_module(J, N).add(indexed_module_map(J, N, f, s), indexed_module_map(J, N, f, t))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[I, B]]("s")
				b.FixAs[Fun[I, B]]("t")
				coordinates := b.Simplified(b.Assume(), carrier)
				b.Do(Simp(
					Fwd(IndexedModuleMapDef),
					Fwd(IndexedProductModuleDef),
					Fwd(module_record.ModAddDef)), Funext())
				j := b.FixAs[I]("j")
				b.Cases(b.Term("j ∈ J"))
				b.When(
					"at an active index the factor map preserves the sum",
					func(c *Argument, active Fact) {
						c.Show(
							"the factor map is additive",
							By(
								active,
								coordinates,
								maps.At(j),
								module_homomorphism.HomAdd.At(R, M.Apply(j), N.Apply(j),
									c.TermAs[Fun[B, C]]("f(j)"), c.TermAs[B]("s(j)"), c.TermAs[B]("t(j)"))))
					})
				b.Otherwise(
					"off J both sides are the target zero",
					func(c *Argument, inactive Fact) {
						c.Show(
							"both coordinates are the zero of N(j)",
							By(inactive))
					})
			}))
		scales := a.Have(
			"the map preserves scalar multiples",
			Statement{
				Binders:    "∀r:A. ∀s:(I → B).",
				Hypotheses: []string{"r ∈ R.carrier", "s ∈ indexed_product_module(J, M).carrier"},
				Conclusion: "indexed_module_map(J, N, f, indexed_product_module(J, M).smul(r, s)) = " +
					"indexed_product_module(J, N).smul(r, indexed_module_map(J, N, f, s))",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[A]("r")
				b.FixAs[Fun[I, B]]("s")
				in := b.Conjuncts(
					b.Assume(),
					"the scalar",
					"the source family")
				coordinates := b.Simplified(in[1], carrier)
				b.Do(Simp(
					Fwd(IndexedModuleMapDef),
					Fwd(IndexedProductModuleDef),
					Fwd(module_record.ModSmulDef)), Funext())
				j := b.FixAs[I]("j")
				b.Cases(b.Term("j ∈ J"))
				b.When(
					"at an active index the factor map preserves the scalar multiple",
					func(c *Argument, active Fact) {
						c.Show(
							"the factor map is linear",
							By(
								active,
								in[0],
								coordinates,
								maps.At(j),
								module_homomorphism.HomSmul.At(R, M.Apply(j), N.Apply(j),
									c.TermAs[Fun[B, C]]("f(j)"), r, c.TermAs[B]("s(j)"))))
					})
				b.Otherwise(
					"off J both sides are the target zero",
					func(c *Argument, inactive Fact) {
						c.Show(
							"both coordinates are the zero of N(j)",
							By(inactive))
					})
			}))
		a.Show(
			"the two modules and the three laws make the map a homomorphism",
			By(
				sourceOn,
				targetOn,
				preserves,
				adds,
				scales,
				module_homomorphism.ModuleHomomorphismDef.At(
					R,
					a.TermAs[ModuleOps[A, Fun[I, B]]]("indexed_product_module(J, M)"),
					a.TermAs[ModuleOps[A, Fun[I, C]]]("indexed_product_module(J, N)"),
					a.TermAs[Fun[Fun[I, B], Fun[I, C]]]("indexed_module_map(J, N, f)"))))
	}),
})}

// IndexedMapIsomorphism — maps of the factors that are isomorphisms give an
// isomorphism of the products: the product map is linear (IndexedMapHom);
// two families with one image agree at every active index, f(i) being
// one-to-one there, and so agree, both vanishing off J; and a target family
// is the image of the family taking a preimage at each active index and the
// source zero at the others.
var IndexedMapIsomorphism = indexedMapIsomorphismThm{family.Add(registry.ProofEntry{
	Name:    "IndexedMapIsomorphism",
	Key:     "prop_65352fca7f788d4c",
	Reading: "No finiteness of J is required; choosing simultaneous component preimages uses choice.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(I). " +
			"∀M:(I → module_ops(A, B)). " +
			"∀N:(I → module_ops(A, C)). " +
			"∀f:(I → B → C).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀i:I. i ∈ J ⇒ module_isomorphism(R, M(i), N(i), f(i))",
		},
		Conclusion: "module_isomorphism(R, " +
			"    indexed_product_module(J, M), " +
			"    indexed_product_module(J, N), " +
			"    indexed_module_map(J, N, f))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[I]],
		M *Arrow[I, ModuleOps[A, B]],
		N *Arrow[I, ModuleOps[A, C]],
		f *Arrow2[I, B, C],
		ring, isomorphisms Fact,
	) {
		laws := a.Unfolded(isomorphisms, module_homomorphism.ModuleIsomorphismDef)
		carrier := RuleSet(
			Fwd(IndexedProductModuleDef),
			Fwd(module_record.ModCarrierDef),
			Fwd(indexed_functions.IndexedFunctionsDef))
		hom := a.Have(
			"the product map is linear",
			"module_homomorphism(R, "+
				"    indexed_product_module(J, M), "+
				"    indexed_product_module(J, N), "+
				"    indexed_module_map(J, N, f))",
			By(ring, laws, IndexedMapHom.At(R, J, M, N, f)))
		injective := a.Have(
			"the product map is one-to-one",
			"injective_on(indexed_product_module(J, M).carrier, indexed_module_map(J, N, f))",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[I, B]]("s")
				b.FixAs[Fun[I, B]]("t")
				given := b.Conjuncts(
					b.Assume(),
					"s is in the source product",
					"t is in the source product",
					"the images of s and t are equal")
				agree := b.Have(
					"s and t agree at every active index",
					"∀i:I. i ∈ J ⇒ s(i) = t(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[I]("i")
						active := c.Assume()
						image := c.Have(
							"the coordinates of the images agree",
							"f(i)(s(i)) = f(i)(t(i))",
							By(active, c.Simplified(given[2], Fwd(IndexedModuleMapDef))))
						c.Show(
							"and f(i) is one-to-one on M(i).carrier, where both coordinates lie",
							By(
								laws.At(i),
								image,
								active,
								given[0],
								given[1],
								indexed_functions.IndexedFunctionsCoordinate,
								functions.InjectiveOnDef.At(c.TermAs[Set[B]]("M(i).carrier"), c.TermAs[Fun[B, C]]("f(i)"))))
					}))
				b.Show(
					"both vanishing off J, s and t are equal",
					By(agree, given[0], given[1], indexed_functions.IndexedFunctionsExtensional))
			}))
		onto := a.Have(
			"the product map is onto",
			"image(indexed_module_map(J, N, f), indexed_product_module(J, M).carrier) = "+
				"indexed_product_module(J, N).carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[I, C]]("t")
				b.Iff()
				b.Forward(
					"an image of a linear map lies in its target",
					func(c *Argument, in Fact) {
						c.Show(
							"the product map maps into the target product",
							BySets(in, module_homomorphism.HomIn.Read(hom)))
					})
				b.Backward(
					"a family in the target product is the image of a family of chosen preimages",
					func(c *Argument, in Fact) {
						coordinates := c.Conjuncts(
							c.Simplified(in, Fwd(indexed_functions.IndexedFunctionsDef)),
							"at an active index t(i) lies in N(i)",
							"off J t(i) is the zero of N(i)")
						images := c.Have(
							"on J each coordinate of t is an image under f(j), which is onto",
							"∀j:I. j ∈ J ⇒ t(j) ∈ image(f(j), M(j).carrier)",
							By(Normalized, coordinates[0], laws))
						_, pick := c.LetAs[Fun[I, B]](
							"s", "λj:I. COND(j ∈ J, inverse_on(M(j).carrier, f(j), t(j)), M(j).zero)")
						support := c.Have(
							"the chosen preimages form a family of the source product",
							"s ∈ indexed_product_module(J, M).carrier",
							Simp(carrier),
							By(images, pick, functions.InverseOnIn))
						image := c.Have(
							"the product map takes s to t",
							"indexed_module_map(J, N, f, s) = t",
							Simp(Fwd(IndexedModuleMapDef)),
							Funext(),
							Derive(func(d *Argument) {
								j := d.FixAs[I]("j")
								d.Cases(d.Term("j ∈ J"))
								d.When(
									"on J, f(j) takes the chosen preimage back to t(j)",
									func(e *Argument, active Fact) {
										e.Show(
											"the chosen preimage maps back",
											By(active, pick, images.At(j), functions.InverseOnRight))
									})
								d.Otherwise(
									"off J both coordinates are the zero of N(j)",
									func(e *Argument, inactive Fact) {
										e.Show(
											"t is zero off J",
											By(inactive, coordinates[1].At(j)))
									})
							}))
						c.Show(
							"so t is in the image of the product map",
							BySets(support, image))
					})
			}))
		a.Show(
			"linear, one-to-one and onto: the product map is an isomorphism",
			By(
				hom,
				injective,
				onto,
				module_homomorphism.ModuleIsomorphismDef.At(R,
					a.TermAs[ModuleOps[A, Fun[I, B]]]("indexed_product_module(J, M)"),
					a.TermAs[ModuleOps[A, Fun[I, C]]]("indexed_product_module(J, N)"),
					a.TermAs[Fun[Fun[I, B], Fun[I, C]]]("indexed_module_map(J, N, f)"))))
	}),
})}

// IndexedProductExact — a product of exact sequences is exact: the image of a
// source vector lies in the target product and the product map of g kills it,
// coordinate by coordinate; and a target vector that map kills is the image of
// the source vector taking a chosen preimage at each active index and the
// source zero at the others.
var IndexedProductExact = indexedProductExactThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductExact",
	Key:  "prop_a49fdd74f7d465c7",
	Reading: "Only exactness of the components is read: no linearity of the " +
		"maps, no module law and no scalar ring. Products are exact using choice, " +
		"even for infinite J. Equality off J is forced by the prescribed zeros.",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). " +
			"∀M:(I → module_ops(A, B)). " +
			"∀N:(I → module_ops(A, C)). " +
			"∀f:(I → B → C). " +
			"∀P:(I → module_ops(A, D)). " +
			"∀g:(I → C → D).",
		Hypotheses: []string{
			"∀i:I. i ∈ J ⇒ exact_at(P(i).zero, M(i).carrier, N(i).carrier, f(i), g(i))",
		},
		Conclusion: "exact_at(indexed_product_module(J, P).zero, " +
			"    indexed_product_module(J, M).carrier, " +
			"    indexed_product_module(J, N).carrier, " +
			"    indexed_module_map(J, N, f), " +
			"    indexed_module_map(J, P, g))",
	}, func(
		a *Argument,
		J *Expr[Set[I]],
		M *Arrow[I, ModuleOps[A, B]],
		N *Arrow[I, ModuleOps[A, C]],
		f *Arrow2[I, B, C],
		P *Arrow[I, ModuleOps[A, D]],
		g *Arrow2[I, C, D],
		exact Fact,
	) {
		pointwise := a.Have(
			"at an active index, y is an image under f(i) exactly when it lies in N(i) and g(i) kills it",
			"∀i:I. ∀y:C. i ∈ J ⇒ (y ∈ image(f(i), M(i).carrier) ⇔ y ∈ N(i).carrier ∧ g(i, y) = P(i).zero)",
			BySets(a.Unfolded(exact, module_homomorphism.ExactAtDef), group_homomorphism.GroupKernelDef))
		a.Do(
			Unfold(module_homomorphism.ExactAtDef),
			Simp(Fwd(set_basic.Extension), Fwd(set_basic.InImage), Fwd(group_homomorphism.GroupKernelDef)))
		a.FixAs[Fun[I, C]]("t")
		a.Iff()
		a.Forward(
			"the image of a source vector lies in the target product, and the product map of g kills it",
			func(b *Argument, image Fact) {
				_, preimage := b.UnpackAs[Fun[I, B]](image, "s")
				parts := b.Conjuncts(
					preimage,
					"t is the image of s",
					"s lies in the source product")
				killedCoordinates := b.Have(
					"at an active index f(i, s(i)) is an image under f(i), so it lies in N(i) and g(i) kills it",
					"∀i:I. i ∈ J ⇒ f(i, s(i)) ∈ N(i).carrier ∧ g(i, f(i, s(i))) = P(i).zero",
					By(pointwise, parts[1], indexed_functions.IndexedFunctionsCoordinate, set_basic.InImage))
				inTarget := b.Have(
					"the image of s lies in the target product, the target zero standing off J",
					"indexed_module_map(J, N, f, s) ∈ indexed_functions(J, λi:I. N(i).zero, λi:I. N(i).carrier)",
					Simp(Fwd(IndexedModuleMapDef), Fwd(indexed_functions.IndexedFunctionsDef)),
					By(killedCoordinates))
				killed := b.Have(
					"the product map of g kills the image of s: g(i) kills "+
						"f(i, s(i)) on J, and the map is the zero of P(i) off J",
					"indexed_module_map(J, P, g, indexed_module_map(J, N, f, s)) = (λi:I. P(i).zero)",
					Simp(Fwd(IndexedModuleMapDef)),
					Funext(),
					By(killedCoordinates))
				b.Show(
					"so t lies in the kernel of the product map of g",
					By(parts[0], killed, inTarget))
			})
		a.Backward(
			"a target vector the product map of g kills is the image of a preimage chosen at each active index",
			func(b *Argument, kernel Fact) {
				parts := b.Conjuncts(
					kernel,
					"t lies in the target product",
					"the product map of g kills t")
				coordinates := b.Conjuncts(
					b.Unfolded(parts[0], indexed_functions.IndexedFunctionsDef),
					"at an active index t(i) lies in N(i)",
					"off J t(i) is the zero of N(i)")
				images := b.Have(
					"at an active index t(i) lies in N(i) and g(i) kills it, so it is an image under f(i)",
					"∀i:I. i ∈ J ⇒ t(i) ∈ image(f(i), M(i).carrier)",
					By(pointwise, coordinates[0], parts[1], IndexedModuleMapDef))
				s, sDef := b.LetAs[Fun[I, B]](
					"s", "λi:I. COND(i ∈ J, inverse_on(M(i).carrier, f(i), t(i)), M(i).zero)")
				sIn := b.Have(
					"s lies in the source product: a preimage in M(i) on J, the zero of M(i) off it",
					"s ∈ indexed_functions(J, λi:I. M(i).zero, λi:I. M(i).carrier)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(images, sDef, functions.InverseOnIn))
				mapsTo := b.Have(
					"the product map of f takes s to t",
					"indexed_module_map(J, N, f, s) = t",
					Simp(Fwd(IndexedModuleMapDef)),
					Funext(),
					Derive(func(c *Argument) {
						i := c.FixAs[I]("i")
						c.Cases(c.Term("i ∈ J"))
						c.When(
							"on J, f(i) takes the chosen preimage of t(i) back to t(i)",
							func(d *Argument, active Fact) {
								d.Show(
									"t(i) being an image under f(i), inverse_on picks a preimage that f(i) maps back to it",
									By(active, sDef, images.At(i), functions.InverseOnRight))
							})
						c.Otherwise(
							"off J both sides are the zero of N(i)",
							func(d *Argument, inactive Fact) {
								d.Show(
									"t being normalized off J",
									By(inactive, coordinates[1].At(i)))
							})
					}))
				b.Take(s)
				b.Show(
					"s is a preimage of t in the source product",
					By(Normalized, mapsTo, sIn))
			})
	}),
})}

// IndexedProductShortExact — a product of short exact sequences of modules
// is short exact: the product maps are linear (IndexedMapHom), exact in the
// middle (IndexedProductExact), injective and onto coordinate by
// coordinate, a preimage chosen at each active index.
var IndexedProductShortExact = indexedProductShortExactThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductShortExact",
	Key:  "prop_50247eb07c5bb95a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(I). " +
			"∀L:(I → module_ops(A, B)). " +
			"∀M:(I → module_ops(A, C)). " +
			"∀N:(I → module_ops(A, D)). " +
			"∀f:(I → B → C). " +
			"∀g:(I → C → D).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀i:I. i ∈ J ⇒ short_exact_modules(R, L(i), M(i), N(i), f(i), g(i))",
		},
		Conclusion: "short_exact_modules(R, " +
			"    indexed_product_module(J, L), " +
			"    indexed_product_module(J, M), " +
			"    indexed_product_module(J, N), " +
			"    indexed_module_map(J, M, f), " +
			"    indexed_module_map(J, N, g))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[I]],
		L *Arrow[I, ModuleOps[A, B]],
		M *Arrow[I, ModuleOps[A, C]],
		N *Arrow[I, ModuleOps[A, D]],
		f *Arrow2[I, B, C],
		g *Arrow2[I, C, D],
		ring, rows Fact,
	) {
		laws := a.Unfolded(rows, module_homomorphism.ShortExactModules)
		carrier := RuleSet(
			Fwd(IndexedProductModuleDef),
			Fwd(module_record.ModCarrierDef),
			Fwd(indexed_functions.IndexedFunctionsDef))
		inclusion := a.Have(
			"the product of the inclusions is linear",
			"module_homomorphism(R, "+
				"    indexed_product_module(J, L), "+
				"    indexed_product_module(J, M), "+
				"    indexed_module_map(J, M, f))",
			By(ring, laws, IndexedMapHom.At(R, J, L, M, f)))
		projection := a.Have(
			"the product of the projections is linear",
			"module_homomorphism(R, "+
				"    indexed_product_module(J, M), "+
				"    indexed_product_module(J, N), "+
				"    indexed_module_map(J, N, g))",
			By(ring, laws, IndexedMapHom.At(R, J, M, N, g)))
		exact := a.Have(
			"the product sequence is exact in the middle",
			"exact_at(indexed_product_module(J, N).zero, "+
				"    indexed_product_module(J, L).carrier, "+
				"    indexed_product_module(J, M).carrier, "+
				"    indexed_module_map(J, M, f), "+
				"    indexed_module_map(J, N, g))",
			By(laws, IndexedProductExact.At(J, L, M, f, N, g)))
		injective := a.Have(
			"the product of the inclusions is injective",
			"injective_on(indexed_product_module(J, L).carrier, indexed_module_map(J, M, f))",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[I, B]]("s")
				b.FixAs[Fun[I, B]]("t")
				given := b.Conjuncts(
					b.Assume(),
					"s is in the source product",
					"t is in the source product",
					"the images of s and t are equal")
				coordinates := b.Have(
					"on J both families lie in the factors, off J both are zero",
					"(∀j:I. j ∈ J ⇒ s(j) ∈ L(j).carrier ∧ t(j) ∈ L(j).carrier) ∧ "+
						"(∀j:I. j ∉ J ⇒ s(j) = L(j).zero ∧ t(j) = L(j).zero)",
					By(b.Simplified(given[0], carrier), b.Simplified(given[1], carrier)))
				b.Do(Funext())
				j := b.FixAs[I]("j")
				b.Cases(b.Term("j ∈ J"))
				b.When(
					"at an active index the inclusion f(j) is injective",
					func(c *Argument, active Fact) {
						image := c.Have(
							"the coordinates of the images agree",
							"f(j, s(j)) = f(j, t(j))",
							By(active, c.Simplified(given[2], Fwd(IndexedModuleMapDef))))
						c.Show(
							"so the coordinates of s and t agree",
							By(
								active,
								coordinates,
								image,
								laws.At(j),
								functions.InjectiveOnDef.At(c.TermAs[Set[B]]("L(j).carrier"), c.TermAs[Fun[B, C]]("f(j)"))))
					})
				b.Otherwise(
					"off J both coordinates are the zero of L(j)",
					func(c *Argument, inactive Fact) {
						c.Show(
							"both coordinates are zero",
							By(Normalized, inactive, coordinates))
					})
			}))
		onto := a.Have(
			"the product of the projections is onto",
			"image(indexed_module_map(J, N, g), indexed_product_module(J, M).carrier) = "+
				"indexed_product_module(J, N).carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[I, D]]("t")
				b.Iff()
				b.Forward(
					"an image of a linear map lies in its target",
					func(c *Argument, in Fact) {
						c.Show(
							"the product projection maps into the target product",
							BySets(in, module_homomorphism.HomIn.Read(projection)))
					})
				b.Backward(
					"a family in the target product is the image of a family of chosen preimages",
					func(c *Argument, in Fact) {
						coordinates := c.Simplified(in, carrier)
						images := c.Have(
							"on J each coordinate of t is an image under g(j)",
							"∀j:I. j ∈ J ⇒ t(j) ∈ image(g(j), M(j).carrier)",
							By(coordinates, laws))
						_, pick := c.LetAs[Fun[I, C]](
							"s", "λj:I. COND(j ∈ J, inverse_on(M(j).carrier, g(j), t(j)), M(j).zero)")
						support := c.Have(
							"the chosen preimages form a family of the source product",
							"s ∈ indexed_product_module(J, M).carrier",
							Simp(
								Fwd(IndexedProductModuleDef),
								Fwd(module_record.ModCarrierDef),
								Fwd(indexed_functions.IndexedFunctionsDef)),
							By(images, pick, functions.InverseOnIn))
						image := c.Have(
							"the product projection takes s to t",
							"indexed_module_map(J, N, g, s) = t",
							Simp(Fwd(IndexedModuleMapDef)),
							Funext(),
							Derive(func(d *Argument) {
								j := d.FixAs[I]("j")
								d.Cases(d.Term("j ∈ J"))
								d.When(
									"on J, g(j) takes the chosen preimage back to t(j)",
									func(e *Argument, active Fact) {
										e.Show(
											"the chosen preimage maps back",
											By(active, pick, images.At(j), functions.InverseOnRight))
									})
								d.Otherwise(
									"off J both coordinates are the zero of N(j)",
									func(e *Argument, inactive Fact) {
										e.Show(
											"t is zero off J",
											By(inactive, coordinates))
									})
							}))
						c.Show(
							"so t is in the image of the product projection",
							BySets(support, image))
					})
			}))
		a.Show(
			"linear, injective, exact in the middle and onto: the product sequence is short exact",
			By(
				inclusion,
				projection,
				exact,
				injective,
				onto,
				module_homomorphism.ShortExactModules.At(R,
					a.TermAs[ModuleOps[A, Fun[I, B]]]("indexed_product_module(J, L)"),
					a.TermAs[ModuleOps[A, Fun[I, C]]]("indexed_product_module(J, M)"),
					a.TermAs[ModuleOps[A, Fun[I, D]]]("indexed_product_module(J, N)"),
					a.TermAs[Fun[Fun[I, B], Fun[I, C]]]("indexed_module_map(J, M, f)"),
					a.TermAs[Fun[Fun[I, C], Fun[I, D]]]("indexed_module_map(J, N, g)"))))
	}),
})}

var IndexedProductSumHom = indexedProductSumHomThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductSumHom",
	Key:  "prop_dadf49e1b3899574",
	Reading: "Finiteness is required for the total module_sum to express a finite linear " +
		"combination. The target module hypothesis supplies the ring laws even when J is empty.",
	Deps: []registry.EntryLike{
		IndexedProductModule,
		module_homomorphism.ModuleHomomorphismDef,
		finite_sum.ModuleSumAdd,
		module.ModuleSumSmul,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(I). " +
			"∀M:(I → module_ops(A, B)). " +
			"∀P:module_ops(A, C). " +
			"∀f:(I → B → C).",
		Hypotheses: []string{
			"finite(J)",
			"module_on(R, P)",
			"∀i:I. i ∈ J ⇒ module_homomorphism(R, M(i), P, f(i))",
		},
		Conclusion: "module_homomorphism(R, " +
			"    indexed_product_module(J, M), " +
			"    P, " +
			"    (λs:(I → B). module_sum(P.add, P.zero, J, (λi:I. f(i, s(i))))))",
	},
		"Each coordinate followed by its given map is linear. Sum these maps over the "+
			"finite index set using the module sum laws; the empty sum is the zero homomorphism."),
})}
