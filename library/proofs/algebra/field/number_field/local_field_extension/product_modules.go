// product_modules.go — products of rings and fields. The product of rings Tᵢ, each a module
// over R through a ring map uᵢ: R → Tᵢ: multiplication there is R-linear and commutative, a
// span is closed under a commutative bilinear map that closes its generators, and an element
// lies in the span of finitely many vectors exactly when one family of coefficients in R
// reproduces it in every coordinate. In a finite product of fields, a set of tuples closed
// under sums and products that separates the indices realizes every tuple.

package local_field_extension

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// BilinearSpanClosure — a map m that is linear in its second argument, symmetric on M and
// sends pairs of generators into the span of G sends pairs from the span into the span:
// m(g, ·) is linear for a generator g, so it carries the span into the span, and by
// symmetry so does m(x, ·) for every x of the span.
var BilinearSpanClosure = bilinearSpanClosureThm{family.Add(registry.ProofEntry{
	Name: "BilinearSpanClosure",
	Key:  "prop_f5af9ad6c1affcdc",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀G:set(B). ∀m:(B → B → B). ∀x y:B.",
		Hypotheses: []string{
			"module_on(R, M)",
			"G ⊆ M.carrier",
			"∀u:B. u ∈ M.carrier ⇒ module_homomorphism(R, M, M, m(u))",
			"∀u v:B. u ∈ M.carrier ∧ v ∈ M.carrier ⇒ m(u, v) = m(v, u)",
			"∀g k:B. g ∈ G ∧ k ∈ G ⇒ m(g, k) ∈ module_span(R, M, G)",
			"x ∈ module_span(R, M, G)",
			"y ∈ module_span(R, M, G)",
		},
		Conclusion: "m(x, y) ∈ module_span(R, M, G)",
	},
		func(
			a *Argument,
			R, M Term,
			G *Expr[Set[B]],
			m *Arrow2[B, B, B],
			x, y *Expr[B],
			moduleOn, generators, linear, symmetric, closed, xIn, yIn Fact,
		) {
			span := a.Have(
				"the span of G is a submodule of M",
				"submodule(R, M, module_span(R, M, G)) ∧ module_span(R, M, G) ⊆ M.carrier",
				By(
					moduleOn,
					generators,
					At(submodule.SpanSubmodule.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, M, G),
					At(
						submodule.SubmoduleSubset.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						M,
						a.TermAs[Set[B]]("module_span(R, M, G)"))),
			)
			leftGenerator := a.Have(
				"a generator times an element of the span lies in the span",
				"∀g:B. g ∈ G ⇒ ∀x:B. x ∈ module_span(R, M, G) ⇒ m(g, x) ∈ module_span(R, M, G)",
				Derive(func(b *Argument) {
					g := b.FixAs[B]("g")
					gIn := b.Assume()
					products := b.Have(
						"m(g, ·) carries G into the span",
						"image(m(g), G) ⊆ module_span(R, M, G)",
						By(
							closed.At(g),
							gIn,
							At(
								set_image.ImageSubsetIff.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[B]()),
								b.TermAs[Fun[B, B]]("m(g)"),
								G,
								b.TermAs[Set[B]]("module_span(R, M, G)"))),
					)
					gInM := b.Have(
						"g lies in M",
						"g ∈ M.carrier",
						BySets(gIn, generators),
					)
					b.Show(
						"m(g, ·) is linear, so it carries the span of G into the submodule spanned by G",
						By(
							linear.At(g),
							gInM,
							generators,
							products,
							span,
							At(
								linear_independence.HomSpanInSubmodule.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
								R,
								M,
								M,
								b.TermAs[Fun[B, B]]("m(g)"),
								G,
								b.TermAs[Set[B]]("module_span(R, M, G)")),
							At(
								set_image.ImageSubsetIff.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[B]()),
								b.TermAs[Fun[B, B]]("m(g)"),
								b.TermAs[Set[B]]("module_span(R, M, G)"),
								b.TermAs[Set[B]]("module_span(R, M, G)"))),
					)
				}),
			)
			inM := a.Have(
				"x and y lie in M",
				"x ∈ M.carrier ∧ y ∈ M.carrier",
				BySets(xIn, yIn, span),
			)
			rightGenerator := a.Have(
				"x times a generator lies in the span",
				"∀g:B. g ∈ G ⇒ m(x, g) ∈ module_span(R, M, G)",
				Derive(func(b *Argument) {
					g := b.FixAs[B]("g")
					gIn := b.Assume()
					gInM := b.Have(
						"g lies in M",
						"g ∈ M.carrier",
						BySets(gIn, generators),
					)
					b.Show(
						"by symmetry m(x, g) is m(g, x), which lies in the span",
						By(Normalized, leftGenerator.At(g, x), symmetric.At(x, g), gIn, gInM, inM, xIn),
					)
				}),
			)
			products := a.Have(
				"m(x, ·) carries G into the span",
				"image(m(x), G) ⊆ module_span(R, M, G)",
				By(
					rightGenerator,
					At(
						set_image.ImageSubsetIff.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[B]()),
						a.TermAs[Fun[B, B]]("m(x)"),
						G,
						a.TermAs[Set[B]]("module_span(R, M, G)"))),
			)
			a.Show(
				"m(x, ·) is linear, so it carries y in the span of G into the span",
				By(
					linear.At(x),
					generators,
					products,
					inM,
					xIn,
					yIn,
					span,
					At(
						linear_independence.HomSpanInSubmodule.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
						R,
						M,
						M,
						a.TermAs[Fun[B, B]]("m(x)"),
						G,
						a.TermAs[Set[B]]("module_span(R, M, G)")),
					At(
						set_image.ImageSubsetIff.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[B]()),
						a.TermAs[Fun[B, B]]("m(x)"),
						a.TermAs[Set[B]]("module_span(R, M, G)"),
						a.TermAs[Set[B]]("module_span(R, M, G)"))),
			)
		}),
})}

// ProductMultiplicationLinear — the product of the rings T(i), each an R-module through
// u(i), is an R-module, multiplication by an element of it is R-linear, and multiplying y
// by x is multiplying x by y: each holds coordinate by coordinate.
var ProductMultiplicationLinear = productMultiplicationLinearThm{family.Add(registry.ProofEntry{
	Name: "ProductMultiplicationLinear",
	Key:  "prop_5eef19c6ae2f5172",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(I). ∀T:(I → ring_ops(B)). ∀u:(I → A → B).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀i:I. i ∈ J ⇒ ring_homomorphism(R, T(i), u(i))",
		},
		Conclusion: "module_on(R, «product») ∧ " +
			"(∀x:(I → B). " +
			"    x ∈ «product».carrier ⇒ " +
			"    module_homomorphism(R, " +
			"        «product», " +
			"        «product», " +
			"        indexed_module_map(J, «factors», λi:I. T(i).mul(x(i))))) ∧ " +
			"(∀x y:(I → B). " +
			"    x ∈ «product».carrier ∧ y ∈ «product».carrier ⇒ " +
			"    indexed_module_map(J, «factors», λi:I. T(i).mul(x(i)), y) = " +
			"    indexed_module_map(J, «factors», λi:I. T(i).mul(y(i)), x))",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λi:I. scalar_restriction(u(i), regular_module(T(i)))"},
			{Name: "product", Text: "indexed_product_module(J, «factors»)"},
		},
	},
		func(a *Argument, R, J, T, u Term, ring, homomorphisms Fact) {
			ctx := a.Ctx()
			factorModules := a.Have(
				"each factor is an R-module through u(i)",
				"∀i:I. i ∈ J ⇒ module_on(R, «factors»(i))",
				Derive(func(b *Argument) {
					i := b.Fix("i")
					member := b.Assume()
					b.Show(
						"a ring map makes the regular module of T(i) an R-module",
						By(
							member,
							homomorphisms.At(i),
							At(
								ring_homomorphism.RingHomomorphism.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								b.Term("T(i)"),
								b.Term("u(i)")),
							At(module.RegularModuleOn.Inst[B](), b.Term("T(i)")),
							At(
								hom_module.RestrictScalarsModuleOn.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindC[B](), TypeBinder.BindD[B]()),
								R,
								b.Term("T(i)"),
								b.Term("u(i)"),
								b.Term("regular_module(T(i))"))),
					)
				}),
			)
			coordinates := a.Have(
				"an element of the product has its i-th coordinate in T(i)",
				"∀x:(I → B). ∀i:I. x ∈ «product».carrier ∧ i ∈ J ⇒ x(i) ∈ T(i).carrier",
				Derive(func(b *Argument) {
					b.Fix("x")
					i := b.Fix("i")
					inProduct := b.Assume()
					evaluation := b.Have(
						"evaluation at i is R-linear from the product to the i-th factor",
						"module_homomorphism(R, «product», «factors»(i), λx:(I → B). x(i))",
						By(
							factorModules,
							ring,
							inProduct,
							At(
								ctx.AtTypes(
									ctx.Dep(function_module.IndexedProductEvaluation),
									MakeVarType("A"),
									MakeVarType("I"),
									MakeVarType("B")),
								R,
								J,
								b.Term("«factors»"),
								i)),
					)
					b.Show(
						"a linear map sends the product into the factor, whose carrier is T(i)'s",
						By(
							inProduct,
							evaluation,
							At(
								ctx.AtTypes(
									ctx.Dep(module_homomorphism.ModuleHomomorphismDef),
									MakeVarType("A"),
									MakeVarType("B"),
									MakeFun(MakeVarType("I"), MakeVarType("B"))),
								R,
								b.Term("«product»"),
								b.Term("«factors»(i)"),
								b.Term("λx:(I → B). x(i)")),
							At(
								module_record.ScalarRestrictionDef.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
								b.Term("u(i)"),
								b.Term("regular_module(T(i))")),
							At(module_record.RegularModuleDef.Inst[B](), b.Term("T(i)")),
							module_record.ModCarrierDef),
					)
				}),
			)
			multiplicationLinear := a.Have(
				"multiplication by an element of the product is R-linear",
				Statement{
					Binders: "∀x:(I → B).",
					Hypotheses: []string{
						"x ∈ «product».carrier",
					},
					Conclusion: "module_homomorphism(R, " +
						"    «product», " +
						"    «product», " +
						"    indexed_module_map(J, «factors», λi:I. T(i).mul(x(i))))",
				},
				Derive(func(b *Argument) {
					x := b.Fix("x")
					xIn := b.Assume()
					factorwise := b.Have(
						"in each factor multiplication by x(i) is R-linear",
						Statement{
							Binders: "∀i:I.",
							Hypotheses: []string{
								"i ∈ J",
							},
							Conclusion: "module_homomorphism(R, " +
								"    scalar_restriction(u(i), regular_module(T(i))), " +
								"    scalar_restriction(u(i), regular_module(T(i))), " +
								"    T(i).mul(x(i)))",
						},
						Derive(func(c *Argument) {
							i := c.Fix("i")
							member := c.Assume()
							c.Show(
								"multiplication by an element of T(i) is linear over R acting through u(i)",
								By(
									coordinates.At(x, i),
									member,
									xIn,
									ring,
									homomorphisms.At(i),
									At(
										hom_module.ScalarRestrictedProductLinear.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
										R,
										c.Term("T(i)"),
										c.Term("u(i)"),
										c.Term("x(i)"))),
							)
						}),
					)
					b.Show(
						"so multiplication by x is linear coordinate by coordinate",
						By(
							factorwise,
							ring,
							At(
								ctx.AtTypes(
									ctx.Dep(function_module.IndexedMapHom),
									MakeVarType("A"),
									MakeVarType("I"),
									MakeVarType("B"),
									MakeVarType("B")),
								R,
								J,
								b.Term("«factors»"),
								b.Term("«factors»"),
								b.Term("λi:I. T(i).mul(x(i))"))),
					)
				}),
			)
			commutative := a.Have(
				"multiplying y by x is multiplying x by y",
				Statement{
					Binders: "∀x y:(I → B).",
					Hypotheses: []string{
						"x ∈ «product».carrier",
						"y ∈ «product».carrier",
					},
					Conclusion: "indexed_module_map(J, «factors», λi:I. T(i).mul(x(i)), y) = " +
						"indexed_module_map(J, «factors», λi:I. T(i).mul(y(i)), x)",
				},
				Derive(func(b *Argument) {
					x := b.Fix("x")
					y := b.Fix("y")
					both := b.Assume()
					b.Do(Funext())
					i := b.Fix("i")
					b.Cases(b.Term("i ∈ J"))
					b.When(
						"at an index of J both are the product x(i)·y(i) in the commutative ring T(i)",
						func(c *Argument, member Fact) {
							c.Show(
								"T(i) is commutative",
								By(
									coordinates.At(x, i),
									coordinates.At(y, i),
									member,
									both,
									homomorphisms.At(i),
									At(
										ctx.AtTypes(
											ctx.Dep(function_module.IndexedModuleMapDef),
											MakeVarType("I"),
											MakeVarType("A"),
											MakeVarType("B"),
											MakeVarType("B")),
										J,
										c.Term("«factors»"),
										c.Term("λi:I. T(i).mul(x(i))"),
										y),
									At(
										ctx.AtTypes(
											ctx.Dep(function_module.IndexedModuleMapDef),
											MakeVarType("I"),
											MakeVarType("A"),
											MakeVarType("B"),
											MakeVarType("B")),
										J,
										c.Term("«factors»"),
										c.Term("λi:I. T(i).mul(y(i))"),
										x),
									At(
										ring_homomorphism.RingHomomorphism.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
										R,
										c.Term("T(i)"),
										c.Term("u(i)")),
									At(comm_ring.MulCommOn.Inst[B](), c.Term("T(i)"), c.Term("x(i)"), c.Term("y(i)"))),
							)
						})
					b.Otherwise(
						"off J both maps give the zero of the factor",
						func(c *Argument, outside Fact) {
							c.Show(
								"an indexed map is zero off its index set",
								By(
									outside,
									At(
										ctx.AtTypes(
											ctx.Dep(function_module.IndexedModuleMapDef),
											MakeVarType("I"),
											MakeVarType("A"),
											MakeVarType("B"),
											MakeVarType("B")),
										J,
										c.Term("«factors»"),
										c.Term("λi:I. T(i).mul(x(i))"),
										y),
									At(
										ctx.AtTypes(
											ctx.Dep(function_module.IndexedModuleMapDef),
											MakeVarType("I"),
											MakeVarType("A"),
											MakeVarType("B"),
											MakeVarType("B")),
										J,
										c.Term("«factors»"),
										c.Term("λi:I. T(i).mul(y(i))"),
										x)),
							)
						})
				}),
			)
			a.Show(
				"the product of R-modules is an R-module",
				By(
					factorModules,
					commutative,
					multiplicationLinear,
					ring,
					homomorphisms,
					At(
						ctx.AtTypes(
							ctx.Dep(function_module.IndexedProductModule),
							MakeVarType("A"),
							MakeVarType("I"),
							MakeVarType("B")),
						R,
						J,
						a.Term("«factors»"))),
			)
		}),
})}

// IndexedProductSpanCoordinates — in the product of the rings T(i), each an R-module through
// u(i), an element lies in the span of b(0), …, b(n−1) exactly when one family of
// coefficients c(k) in R gives it in every coordinate i as Σₖ u(i, c(k))·b(k, i): a span of
// finitely many vectors consists of their combinations, and the product's operations are
// coordinatewise.
var IndexedProductSpanCoordinates = indexedProductSpanCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductSpanCoordinates",
	Key:  "prop_2ccd1e780fb0408c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(I). " +
			"∀T:(I → ring_ops(B)). " +
			"∀u:(I → A → B). " +
			"∀n:num. " +
			"∀b:(num → I → B). " +
			"∀y:(I → B).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀i:I. i ∈ J ⇒ ring_homomorphism(R, T(i), u(i))",
			"∀k:num. k < n ⇒ b(k) ∈ «product».carrier",
			"y ∈ «product».carrier",
		},
		Conclusion: "y ∈ module_span(R, «product», image(b, {k:num | k < n})) ⇔ " +
			"∃c:(num → A). " +
			"    (∀k:num. k < n ⇒ c(k) ∈ R.carrier) ∧ " +
			"    (∀i:I. " +
			"        i ∈ J ⇒ " +
			"        y(i) = " +
			"        module_sum(T(i).add, T(i).zero, {k:num | k < n}, λk:num. T(i).mul(u(i, c(k)), b(k, i))))",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λi:I. scalar_restriction(u(i), regular_module(T(i)))"},
			{Name: "product", Text: "indexed_product_module(J, «factors»)"},
		},
	},
		func(
			a *Argument,
			R, J, T, u Term,
			n *Expr[Nat],
			b, y Term,
			ring, homomorphisms, vectors, inProduct Fact,
		) {
			ctx := a.Ctx()
			factorModules := a.Have(
				"each factor is an R-module through u(i)",
				"∀i:I. i ∈ J ⇒ module_on(R, «factors»(i))",
				Derive(func(c *Argument) {
					i := c.Fix("i")
					member := c.Assume()
					c.Show(
						"a ring map makes the regular module of T(i) an R-module",
						By(
							member,
							homomorphisms.At(i),
							At(
								ring_homomorphism.RingHomomorphism.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								c.Term("T(i)"),
								c.Term("u(i)")),
							At(module.RegularModuleOn.Inst[B](), c.Term("T(i)")),
							At(
								hom_module.RestrictScalarsModuleOn.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindC[B](), TypeBinder.BindD[B]()),
								R,
								c.Term("T(i)"),
								c.Term("u(i)"),
								c.Term("regular_module(T(i))"))),
					)
				}),
			)
			productModule := a.Have(
				"the product is an R-module holding the finitely many vectors b(k)",
				"module_on(R, «product») ∧ "+
					"finite({k:num | k < n}) ∧ "+
					"(∀k:num. k ∈ {k:num | k < n} ⇒ b(k) ∈ «product».carrier)",
				BySets(
					factorModules,
					ring,
					vectors,
					At(
						ctx.AtTypes(
							ctx.Dep(function_module.IndexedProductModule),
							MakeVarType("A"),
							MakeVarType("I"),
							MakeVarType("B")),
						R,
						J,
						a.Term("«factors»")),
					At(num_segment.FiniteBelowStrict, n)),
			)
			coordinatewise := a.Have(
				"a combination of the b(k) is y exactly when it is y in every coordinate of J",
				Statement{
					Binders: "∀c:(num → A).",
					Hypotheses: []string{
						"∀k:num. k ∈ {k:num | k < n} ⇒ c(k) ∈ R.carrier",
					},
					Conclusion: "y = " +
						"module_sum(«product».add, " +
						"    «product».zero, " +
						"    {k:num | k < n}, " +
						"    λk:num. «product».smul(c(k), b(k))) ⇔ " +
						"∀i:I. " +
						"    i ∈ J ⇒ " +
						"    y(i) = " +
						"    module_sum(T(i).add, T(i).zero, {k:num | k < n}, λk:num. T(i).mul(u(i, c(k)), b(k, i)))",
				},
				Derive(func(d *Argument) {
					d.FixAs[Fun[Nat, A]]("c")
					scalars := d.Assume()
					terms := d.Have(
						"each term c(k)·b(k) lies in the product",
						"∀k:num. k ∈ {k:num | k < n} ⇒ (λk:num. «product».smul(c(k), b(k)))(k) ∈ «product».carrier",
						Derive(func(e *Argument) {
							e.FixAs[Nat]("k")
							index := e.Assume()
							e.Show(
								"a scalar multiple of a vector of the module lies in it",
								By(
									scalars,
									index,
									productModule,
									At(
										ctx.AtTypes(ctx.Dep(module.SmulIn), MakeVarType("A"), MakeFun(MakeVarType("I"), MakeVarType("B"))),
										R,
										e.Term("«product»"),
										e.Term("c(k)"),
										e.Term("b(k)"))),
							)
						}),
					)
					sumIn := d.Have(
						"so the combination lies in the product",
						"module_sum(«product».add, "+
							"    «product».zero, "+
							"    {k:num | k < n}, "+
							"    λk:num. «product».smul(c(k), b(k))) ∈ "+
							"«product».carrier",
						By(
							terms,
							productModule,
							At(
								ctx.AtTypes(
									ctx.Dep(module.ModuleSumIn),
									MakeVarType("A"),
									MakeFun(MakeVarType("I"), MakeVarType("B")),
									NumType),
								R,
								d.Term("«product»"),
								d.TermAs[Set[Nat]]("{k:num | k < n}"),
								d.Term("λk:num. «product».smul(c(k), b(k))"))),
					)
					pointwise := d.Have(
						"in each coordinate the combination is the combination of the coordinates",
						Statement{
							Binders: "∀i:I.",
							Hypotheses: []string{
								"i ∈ J",
							},
							Conclusion: "module_sum(«product».add, " +
								"    «product».zero, " +
								"    {k:num | k < n}, " +
								"    λk:num. «product».smul(c(k), b(k)), " +
								"    i) = " +
								"module_sum(T(i).add, T(i).zero, {k:num | k < n}, λk:num. T(i).mul(u(i, c(k)), b(k, i)))",
						},
						Derive(func(e *Argument) {
							i := e.Fix("i")
							member := e.Assume()
							evaluated := e.Have(
								"a sum in the product is evaluated coordinatewise",
								"module_sum(«product».add, "+
									"    «product».zero, "+
									"    {k:num | k < n}, "+
									"    λk:num. «product».smul(c(k), b(k)), "+
									"    i) = "+
									"module_sum(«factors»(i).add, "+
									"    «factors»(i).zero, "+
									"    {k:num | k < n}, "+
									"    λk:num. (λk:num. «product».smul(c(k), b(k)))(k, i))",
								By(
									factorModules,
									terms,
									member,
									productModule,
									ring,
									At(
										ctx.AtTypes(
											ctx.Dep(function_module.IndexedProductSumApply),
											MakeVarType("A"),
											MakeVarType("I"),
											MakeVarType("B"),
											NumType),
										R,
										J,
										e.Term("«factors»"),
										e.TermAs[Set[Nat]]("{k:num | k < n}"),
										e.Term("λk:num. «product».smul(c(k), b(k))"),
										i)),
							)
							terms := e.Have(
								"in coordinate i the term c(k)·b(k) is u(i, c(k)) times b(k, i)",
								"∀k:num. (λk:num. «product».smul(c(k), b(k)))(k, i) = T(i).mul(u(i, c(k)), b(k, i))",
								e.ForEach(func(k *Expr[Nat]) Action {
									return By(
										member,
										At(
											ctx.AtTypes(
												ctx.Dep(function_module.IndexedProductModuleDef),
												MakeVarType("I"),
												MakeVarType("A"),
												MakeVarType("B")),
											J,
											e.Term("«factors»")),
										At(
											module_record.ScalarRestrictionDef.Inst(
												TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
											e.TermAs[Fun[A, B]]("u(i)"),
											e.Term("regular_module(T(i))")),
										At(module_record.RegularModuleDef.Inst[B](), e.Term("T(i)")),
										module_record.ModSmulDef)
								}),
							)
							factor := e.Have(
								"the i-th factor adds as T(i) does and has its zero",
								"«factors»(i).add = T(i).add ∧ «factors»(i).zero = T(i).zero",
								By(
									At(
										module_record.ScalarRestrictionDef.Inst(
											TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
										e.TermAs[Fun[A, B]]("u(i)"),
										e.Term("regular_module(T(i))")),
									At(module_record.RegularModuleDef.Inst[B](), e.Term("T(i)")),
									module_record.ModAddDef,
									module_record.ModZeroDef),
							)
							congruent := e.Have(
								"the two sums over k agree term by term",
								"module_sum(T(i).add, "+
									"    T(i).zero, "+
									"    {k:num | k < n}, "+
									"    λk:num. (λk:num. «product».smul(c(k), b(k)))(k, i)) = "+
									"module_sum(T(i).add, T(i).zero, {k:num | k < n}, λk:num. T(i).mul(u(i, c(k)), b(k, i)))",
								By(
									terms,
									At(
										finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[B](), TypeBinder.BindD[Nat]()),
										e.TermAs[Op[B]]("T(i).add"),
										e.TermAs[B]("T(i).zero"),
										e.TermAs[Set[Nat]]("{k:num | k < n}"),
										e.TermAs[Fun[Nat, B]]("λk:num. (λk:num. «product».smul(c(k), b(k)))(k, i)"),
										e.TermAs[Fun[Nat, B]]("λk:num. T(i).mul(u(i, c(k)), b(k, i))"))),
							)
							e.Show(
								"the evaluated sum is the sum of the coordinates",
								By(congruent, evaluated, factor),
							)
						}),
					)
					d.Iff()
					d.Forward(
						"equal tuples have equal coordinates",
						func(e *Argument, combination Fact) {
							e.Show(
								"read the combination at each index of J",
								By(pointwise, combination))
						})
					d.Backward(
						"tuples of the product that agree on J are equal",
						func(e *Argument, agree Fact) {
							atEachIndex := e.Have(
								"y agrees with the combination at every index of J",
								Statement{
									Binders: "∀i:I.",
									Hypotheses: []string{
										"i ∈ J",
									},
									Conclusion: "y(i) = " +
										"module_sum(«product».add, «product».zero, {k:num | k < n}, λk:num. «product».smul(c(k), b(k)), i)",
								},
								By(agree, pointwise),
							)
							tuples := e.Have(
								"the product's carrier is the tuples supported on J with entries in the factors",
								"«product».carrier = indexed_functions(J, λi:I. «factors»(i).zero, λi:I. «factors»(i).carrier)",
								By(
									At(
										ctx.AtTypes(
											ctx.Dep(function_module.IndexedProductModuleDef),
											MakeVarType("I"),
											MakeVarType("A"),
											MakeVarType("B")),
										J,
										e.Term("«factors»")),
									module_record.ModCarrierDef),
							)
							e.Show(
								"two such tuples agreeing on J are equal",
								By(
									atEachIndex,
									tuples,
									sumIn,
									inProduct,
									At(
										ctx.AtTypes(
											ctx.Dep(indexed_functions.IndexedFunctionsExtensional), MakeVarType("I"), MakeVarType("B")),
										J,
										e.Term("λi:I. «factors»(i).zero"),
										e.Term("λi:I. «factors»(i).carrier"),
										y,
										e.Term(
											"module_sum(«product».add, «product».zero, {k:num | k < n}, λk:num. «product».smul(c(k), b(k)))"))),
							)
						})
				}),
			)
			spanCombinations := a.Have(
				"the span of finitely many vectors consists of their combinations",
				"y ∈ module_span(R, «product», image(b, {k:num | k < n})) ⇔ "+
					"∃c:(num → A). "+
					"    (∀k:num. k ∈ {k:num | k < n} ⇒ c(k) ∈ R.carrier) ∧ "+
					"    y = "+
					"    module_sum(«product».add, "+
					"        «product».zero, "+
					"        {k:num | k < n}, "+
					"        λk:num. «product».smul(c(k), b(k)))",
				By(
					productModule,
					At(
						ctx.AtTypes(
							ctx.Dep(module_dimension.FiniteFamilySpan),
							MakeVarType("A"),
							MakeFun(MakeVarType("I"), MakeVarType("B")),
							NumType),
						R,
						a.Term("«product»"),
						a.TermAs[Set[Nat]]("{k:num | k < n}"),
						b,
						y)),
			)
			a.Iff()
			a.Forward(
				"the coefficients of y in the span give y in every coordinate",
				func(d *Argument, inSpan Fact) {
					c, combination := d.ObtainAs[Fun[Nat, A]](
						"y is a combination of the b(k) with coefficients in R",
						"∃c:(num → A). "+
							"    (∀k:num. k ∈ {k:num | k < n} ⇒ c(k) ∈ R.carrier) ∧ "+
							"    y = "+
							"    module_sum(«product».add, "+
							"        «product».zero, "+
							"        {k:num | k < n}, "+
							"        λk:num. «product».smul(c(k), b(k)))",
						By(inSpan, spanCombinations),
						Named("c"),
					)
					d.Take(c)
					d.Show(
						"read the combination coordinate by coordinate",
						BySets(coordinatewise.At(c), combination),
					)
				})
			a.Backward(
				"coefficients giving y in every coordinate make y their combination, so in the span",
				func(d *Argument, coefficients Fact) {
					c, onJ := d.UnpackAs[Fun[Nat, A]](coefficients, "c")
					combination := d.Have(
						"y is the combination of the b(k) with coefficients c",
						"∃c:(num → A). "+
							"    (∀k:num. k ∈ {k:num | k < n} ⇒ c(k) ∈ R.carrier) ∧ "+
							"    y = "+
							"    module_sum(«product».add, "+
							"        «product».zero, "+
							"        {k:num | k < n}, "+
							"        λk:num. «product».smul(c(k), b(k)))",
						Derive(func(e *Argument) {
							e.Take(c)
							e.Show(
								"agreement in every coordinate is equality",
								BySets(coordinatewise.At(c), onJ),
							)
						}),
					)
					d.Show(
						"a combination of the b(k) lies in their span",
						By(combination, spanCombinations),
					)
				})
		}),
})}

// RealizeProductCoordinates — any coefficients c(k) in R give an element of the span of
// b(0), …, b(n−1) whose i-th coordinate is Σₖ u(i, c(k))·b(k, i): the tuple of those sums,
// zero off J, lies in the product and has these coordinates.
var RealizeProductCoordinates = realizeProductCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "RealizeProductCoordinates",
	Key:  "prop_5fac0b35e823ef04",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(I). " +
			"∀T:(I → ring_ops(B)). " +
			"∀u:(I → A → B). " +
			"∀n:num. " +
			"∀b:(num → I → B). " +
			"∀c:(num → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀i:I. i ∈ J ⇒ ring_homomorphism(R, T(i), u(i))",
			"∀k:num. k < n ⇒ b(k) ∈ «product».carrier",
			"∀k:num. k < n ⇒ c(k) ∈ R.carrier",
		},
		Conclusion: "∃y:(I → B). " +
			"    y ∈ module_span(R, «product», image(b, {k:num | k < n})) ∧ " +
			"    (∀i:I. " +
			"        i ∈ J ⇒ " +
			"        y(i) = " +
			"        module_sum(T(i).add, T(i).zero, {k:num | k < n}, λk:num. T(i).mul(u(i, c(k)), b(k, i))))",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λi:I. scalar_restriction(u(i), regular_module(T(i)))"},
			{Name: "product", Text: "indexed_product_module(J, «factors»)"},
		},
	},
		func(
			a *Argument,
			R, J, T, u Term,
			n *Expr[Nat],
			b Term,
			c *Arrow[Nat, A],
			ring, homomorphisms, vectors, scalars Fact,
		) {
			ctx := a.Ctx()
			tuples := a.Have(
				"the product's carrier is the tuples supported on J with entries in the factors",
				"«product».carrier = indexed_functions(J, λi:I. «factors»(i).zero, λi:I. «factors»(i).carrier)",
				By(
					At(
						ctx.AtTypes(
							ctx.Dep(function_module.IndexedProductModuleDef),
							MakeVarType("I"),
							MakeVarType("A"),
							MakeVarType("B")),
						J,
						a.Term("«factors»")),
					module_record.ModCarrierDef),
			)
			factorCarriers := a.Have(
				"the i-th factor has the carrier of T(i)",
				"∀i:I. «factors»(i).carrier = T(i).carrier",
				Derive(func(d *Argument) {
					d.Fix("i")
					d.Show(
						"restricting scalars keeps the carrier of the regular module",
						By(
							At(
								module_record.ScalarRestrictionDef.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
								d.Term("u(i)"),
								d.Term("regular_module(T(i))")),
							At(module_record.RegularModuleDef.Inst[B](), d.Term("T(i)")),
							module_record.ModCarrierDef),
					)
				}),
			)
			sumsIn := a.Have(
				"the coordinate sums lie in the factors",
				Statement{
					Binders: "∀i:I.",
					Hypotheses: []string{
						"i ∈ J",
					},
					Conclusion: "module_sum(T(i).add, " +
						"    T(i).zero, " +
						"    {k:num | k < n}, " +
						"    λk:num. T(i).mul(u(i, c(k)), b(k, i))) ∈ " +
						"T(i).carrier",
				},
				Derive(func(d *Argument) {
					i := d.Fix("i")
					member := d.Assume()
					homomorphism := d.Have(
						"u(i) is a ring map into the commutative ring T(i)",
						"ring_homomorphism(R, T(i), u(i)) ∧ comm_ring_on(T(i))",
						By(
							member,
							homomorphisms,
							At(
								ring_homomorphism.RingHomomorphism.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								d.Term("T(i)"),
								d.TermAs[Fun[A, B]]("u(i)"))),
					)
					terms := d.Have(
						"each term u(i, c(k))·b(k, i) lies in T(i)",
						"∀k:num. k ∈ {k:num | k < n} ⇒ (λk:num. T(i).mul(u(i, c(k)), b(k, i)))(k) ∈ T(i).carrier",
						Derive(func(e *Argument) {
							e.FixAs[Nat]("k")
							index := e.Assume()
							entries := e.Have(
								"c(k) lies in R and b(k) is a tuple of the product",
								"c(k) ∈ R.carrier ∧ "+
									"b(k) ∈ indexed_functions(J, λi:I. «factors»(i).zero, λi:I. «factors»(i).carrier)",
								BySets(index, scalars, vectors),
							)
							e.Show(
								"a product of elements of T(i) lies in T(i)",
								By(
									factorCarriers,
									member,
									entries,
									homomorphism,
									At(
										ctx.AtTypes(
											ctx.Dep(indexed_functions.IndexedFunctionsCoordinate), MakeVarType("I"), MakeVarType("B")),
										J,
										e.Term("λi:I. «factors»(i).zero"),
										e.Term("λi:I. «factors»(i).carrier"),
										i,
										e.Term("b(k)")),
									At(
										ring_homomorphism.MapIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
										R,
										e.Term("T(i)"),
										e.TermAs[Fun[A, B]]("u(i)"),
										e.Term("c(k)")),
									At(comm_ring.MulIn.Inst[B](), e.Term("T(i)"), e.Term("u(i, c(k))"), e.Term("b(k, i)"))),
							)
						}),
					)
					regular := d.Have(
						"the regular module of T(i) adds as T(i) does, with its zero and carrier",
						"regular_module(T(i)).add = T(i).add ∧ "+
							"regular_module(T(i)).zero = T(i).zero ∧ "+
							"regular_module(T(i)).carrier = T(i).carrier",
						By(
							At(module_record.RegularModuleDef.Inst[B](), d.Term("T(i)")),
							module_record.ModAddDef,
							module_record.ModZeroDef,
							module_record.ModCarrierDef),
					)
					d.Show(
						"a finite sum of elements of T(i) lies in T(i)",
						By(
							terms,
							regular,
							homomorphism,
							At(module.RegularModuleOn.Inst[B](), d.Term("T(i)")),
							At(num_segment.FiniteBelowStrict, n),
							At(
								module.ModuleSumIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[B](), TypeBinder.BindD[Nat]()),
								d.Term("T(i)"),
								d.Term("regular_module(T(i))"),
								d.TermAs[Set[Nat]]("{k:num | k < n}"),
								d.TermAs[Fun[Nat, B]]("λk:num. T(i).mul(u(i, c(k)), b(k, i))"))),
					)
				}),
			)
			yDef := a.Let(
				"y",
				a.Term("override_on(J, "+
					"    λi:I. "+
					"        module_sum(T(i).add, "+
					"            T(i).zero, "+
					"            {k:num | k < n}, "+
					"            λk:num. T(i).mul(u(i, c(k)), b(k, i))), "+
					"    λi:I. «factors»(i).zero)"))
			y := a.Term("y")
			yIn := a.Have(
				"y lies in the product",
				"y ∈ «product».carrier",
				By(
					factorCarriers,
					sumsIn,
					yDef,
					tuples,
					At(
						ctx.AtTypes(
							ctx.Dep(indexed_functions.OverrideIndexedFunctions), MakeVarType("I"), MakeVarType("B")),
						J,
						a.Term(
							"λi:I. module_sum(T(i).add, T(i).zero, {k:num | k < n}, λk:num. T(i).mul(u(i, c(k)), b(k, i)))"),
						a.Term("λi:I. «factors»(i).zero"),
						a.Term("λi:I. «factors»(i).carrier"))),
			)
			onJ := a.Have(
				"on J the coordinates of y are the sums",
				Statement{
					Binders: "∀i:I.",
					Hypotheses: []string{
						"i ∈ J",
					},
					Conclusion: "y(i) = " +
						"(λi:I. " +
						"    module_sum(T(i).add, T(i).zero, {k:num | k < n}, λk:num. T(i).mul(u(i, c(k)), b(k, i))))(i)",
				},
				By(
					yDef,
					At(
						ctx.AtTypes(ctx.Dep(functions.OverrideOnDef), MakeVarType("I"), MakeVarType("B")),
						J,
						a.Term(
							"λi:I. module_sum(T(i).add, T(i).zero, {k:num | k < n}, λk:num. T(i).mul(u(i, c(k)), b(k, i)))"),
						a.Term("λi:I. «factors»(i).zero"))),
			)
			coefficients := a.Have(
				"y has coefficients in R in every coordinate",
				"∃d:(num → A). "+
					"    (∀k:num. k < n ⇒ d(k) ∈ R.carrier) ∧ "+
					"    (∀i:I. "+
					"        i ∈ J ⇒ "+
					"        y(i) = "+
					"        module_sum(T(i).add, T(i).zero, {k:num | k < n}, λk:num. T(i).mul(u(i, d(k)), b(k, i))))",
				Derive(func(d *Argument) {
					d.Take(c)
					d.Show(
						"namely c",
						By(onJ, scalars))
				}),
			)
			a.Take(y)
			a.Show(
				"so y lies in the span of the b(k)",
				By(
					onJ,
					coefficients,
					yIn,
					ring,
					homomorphisms,
					vectors,
					At(IndexedProductSpanCoordinates, R, J, T, u, n, b, y)),
			)
		}),
})}

// SeparatingTuplesRealizeAll — a set S of tuples over finitely many fields K(i), closed
// under coordinatewise sums and products, onto each field and separating every two indices
// by a tuple nonzero at one and zero at the other, realizes every tuple: a value at one index
// with zeros at finitely many others is a separator times a corrected value, and adding such
// corrections one index at a time matches the whole tuple.
var SeparatingTuplesRealizeAll = separatingTuplesRealizeAllThm{family.Add(registry.ProofEntry{
	Name: "SeparatingTuplesRealizeAll",
	Key:  "prop_cc71b4838f375414",
	Build: family.Sections(Statement{
		Binders: "∀J:set(D). ∀K:(D → field_ops(A)). ∀S:set(D → A). ∀y:(D → A).",
		Hypotheses: []string{
			"finite(J)", "∃x:(D → A). x ∈ S", "∀i:D. i ∈ J ⇒ field_on(K(i))",
			"∀x:(D → A). ∀i:D. x ∈ S ∧ i ∈ J ⇒ x(i) ∈ K(i).carrier",
			"∀x z:(D → A). x ∈ S ∧ z ∈ S ⇒ ∃v:(D → A). v ∈ S ∧ (∀i:D. i ∈ J ⇒ v(i) = K(i).add(x(i), z(i)))",
			"∀x z:(D → A). x ∈ S ∧ z ∈ S ⇒ ∃v:(D → A). v ∈ S ∧ (∀i:D. i ∈ J ⇒ v(i) = K(i).mul(x(i), z(i)))",
			"∀i:D. ∀a:A. i ∈ J ∧ a ∈ K(i).carrier ⇒ ∃x:(D → A). x ∈ S ∧ x(i) = a",
			"∀i j:D. i ∈ J ∧ j ∈ J ∧ i ≠ j ⇒ ∃x:(D → A). x ∈ S ∧ x(i) ≠ K(i).zero ∧ x(j) = K(j).zero",
			"∀i:D. i ∈ J ⇒ y(i) ∈ K(i).carrier",
		},
		Conclusion: "∃x:(D → A). x ∈ S ∧ (∀i:D. i ∈ J ⇒ x(i) = y(i))",
	},
		func(ctx *Script, headline string) *GoalStackNode {

			// A value at one index, with zeros on a finite set of other indices, is realized in S.
			supported := ctx.Lemma(Statement{
				Binders: "∀J:set(D). ∀K:(D → field_ops(A)). ∀S:set(D → A). ∀w:D. ∀T:set(D). ∀a:A.",
				Hypotheses: []string{
					"finite(T)", "T ⊆ J ∖ {w}", "w ∈ J", "a ∈ K(w).carrier",
					"∀i:D. i ∈ J ⇒ field_on(K(i))",
					"∀x:(D → A). ∀i:D. x ∈ S ∧ i ∈ J ⇒ x(i) ∈ K(i).carrier",
					"∀x y:(D → A). x ∈ S ∧ y ∈ S ⇒ ∃z:(D → A). z ∈ S ∧ (∀i:D. i ∈ J ⇒ z(i) = K(i).mul(x(i), y(i)))",
					"∀b:A. b ∈ K(w).carrier ⇒ ∃x:(D → A). x ∈ S ∧ x(w) = b",
					"∀i:D. i ∈ J ∧ i ≠ w ⇒ ∃x:(D → A). x ∈ S ∧ x(w) ≠ K(w).zero ∧ x(i) = K(i).zero",
				},
				Conclusion: "∃x:(D → A). x ∈ S ∧ x(w) = a ∧ (∀i:D. i ∈ T ⇒ x(i) = K(i).zero)",
			}, func(
				arg *Argument, J *Expr[Set[D]], K *Arrow[D, FieldOps[A]], S *Expr[Set[Fun[D, A]]],
				w *Expr[D], T *Expr[Set[D]], a *Expr[A], given Fact,
			) {
				finite := arg.Have(
					"the set of coordinates to be kept fixed is finite",
					"finite(T)",
					By(given))
				property := arg.TermAs[Set[Set[D]]](
					"λU:set(D). " +
						"    U ⊆ J ∖ {w} ⇒ " +
						"    ∀b:A. b ∈ K(w).carrier ⇒ ∃x:(D → A). x ∈ S ∧ x(w) = b ∧ (∀i:D. i ∈ U ⇒ x(i) = K(i).zero)")
				support := arg.Have(
					"every value at w can be realized with zeros throughout T",
					Statement{
						Hypotheses: []string{"T ⊆ J ∖ {w}"},
						Conclusion: "∀b:A. " +
							"    b ∈ K(w).carrier ⇒ ∃x:(D → A). x ∈ S ∧ x(w) = b ∧ (∀i:D. i ∈ T ⇒ x(i) = K(i).zero)",
					},
					ByInduction(
						At(finite_set.FiniteInduct, property),
						finite,
						Case(
							"with no coordinates to zero out, use surjectivity at w",
							BySets(given)),
						Case(
							"multiply by a separator that vanishes at the newly added coordinate",
							Derive(func(b *Argument) {
								b.FixAs[D]("x")
								b.FixAs[Set[D]]("U")
								previous := b.Assume()
								within := b.Assume()
								z := b.FixAs[A]("b")
								desired := b.Assume()
								_, separate := b.ObtainAs[Fun[D, A]](
									"choose an element nonzero at w and zero at the new index",
									"∃u:(D → A). u ∈ S ∧ u(w) ≠ K(w).zero ∧ u(x) = K(x).zero",
									BySets(given, within))
								Kw := b.TermAs[FieldOps[A]]("K(w)")
								uw := b.TermAs[A]("u(w)")
								quotient := b.Have(
									"divide by the nonzero separator at w",
									"U ⊆ J ∖ {w} ∧ K(w).div(b, u(w)) ∈ K(w).carrier ∧ K(w).mul(u(w), K(w).div(b, u(w))) = b",
									BySets(
										given,
										within,
										desired,
										separate,
										At(field.DivIn, Kw, z, uw),
										At(field.DivLeftMulOn, Kw, z, uw)))
								_, correction := b.ObtainAs[Fun[D, A]](
									"realize the quotient, keeping all previous coordinates zero",
									"∃v:(D → A). v ∈ S ∧ v(w) = K(w).div(b, u(w)) ∧ (∀i:D. i ∈ U ⇒ v(i) = K(i).zero)",
									By(previous, quotient))
								p, product := b.ObtainAs[Fun[D, A]](
									"take the coordinatewise product of the separator and the correction",
									"∃p:(D → A). p ∈ S ∧ (∀i:D. i ∈ J ⇒ p(i) = K(i).mul(u(i), v(i)))",
									By(given, separate, correction))
								valueAtW := b.Have(
									"multiplication restores the prescribed value at w",
									"p ∈ S ∧ p(w) = b",
									By(given, separate, correction, product, quotient))
								zeros := b.Have(
									"at each protected index one factor is zero",
									"∀i:D. i ∈ insert(x, U) ⇒ p(i) = K(i).zero",
									Derive(func(c *Argument) {
										c.FixAs[D]("i")
										protected := c.Assume()
										Ki := c.TermAs[FieldOps[A]]("K(i)")
										Ri := c.TermAs[RingOps[A]]("field_ring(K(i))")
										ui := c.TermAs[A]("u(i)")
										vi := c.TermAs[A]("v(i)")
										fieldData := c.Have(
											"the selected coordinate lies in its field",
											"i ∈ J ∧ field_on(K(i)) ∧ u(i) ∈ K(i).carrier ∧ v(i) ∈ K(i).carrier",
											BySets(given, separate, correction, within, protected))
										vanishes := c.Have(
											"one factor vanishes at the selected coordinate",
											"u(i) = K(i).zero ∨ v(i) = K(i).zero",
											BySets(protected, separate, correction))
										c.Show(
											"a product with a zero factor is zero",
											By(
												fieldData,
												vanishes,
												product,
												At(field.RingOn, Ki),
												At(comm_ring.MulRightZeroOn, Ri, ui),
												At(comm_ring.MulLeftZeroOn, Ri, vi),
												field.FieldRingDef.At(Ki),
												module_record.RingCarrierDef,
												module_record.RingZeroDef,
												module_record.RingMulDef))
									}))
								b.Take(p)
								b.Show(
									"the product has the required value and zeros",
									By(valueAtW, zeros))
							})),
					))
				arg.Show(
					"specialize the correction to the requested coordinate value",
					By(given, At(support, a)))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				J *Expr[Set[D]],
				K *Arrow[D, FieldOps[A]],
				S *Expr[Set[Fun[D, A]]],
				y *Arrow[D, A],
				given Fact,
			) {
				finite := a.Have(
					"the fibre has finitely many coordinates",
					"finite(J)",
					By(given))
				property := a.TermAs[Set[Set[D]]](
					"λU:set(D). U ⊆ J ⇒ ∃x:(D → A). x ∈ S ∧ (∀i:D. i ∈ U ⇒ x(i) = y(i))")
				assembled := a.Have(
					"every finite subset of the fibre can be matched simultaneously",
					"J ⊆ J ⇒ ∃x:(D → A). x ∈ S ∧ (∀i:D. i ∈ J ⇒ x(i) = y(i))",
					ByInduction(
						At(finite_set.FiniteInductFresh, property),
						finite,
						Case(
							"an arbitrary element already matches the empty set",
							BySets(given)),
						Case(
							"add a correction at the new coordinate while fixing the old ones",
							Derive(func(b *Argument) {
								x := b.FixAs[D]("x")
								t := b.FixAs[Set[D]]("t")
								previous := b.Assume()
								within := b.Assume()
								_, matches := b.ObtainAs[Fun[D, A]](
									"choose an element matching all earlier coordinates",
									"∃u:(D → A). u ∈ S ∧ (∀i:D. i ∈ t ⇒ u(i) = y(i))",
									BySets(previous, within))
								Kx := b.TermAs[FieldOps[A]]("K(x)")
								Rx := b.TermAs[RingOps[A]]("field_ring(K(x))")
								target := b.TermAs[A]("y(x)")
								old := b.TermAs[A]("u(x)")
								difference, differenceDef := b.LetAs[A]("d", "K(x).sub(y(x), u(x))")
								correctionData := b.Have(
									"the difference is a field element and adding it gives the desired coordinate",
									"t ⊆ J ∖ {x} ∧ x ∈ J ∧ finite(t) ∧ d ∈ K(x).carrier ∧ K(x).add(d, u(x)) = y(x)",
									BySets(
										given,
										previous,
										within,
										matches,
										differenceDef,
										At(field.RingOn, Kx),
										At(comm_ring.SubIn, Rx, target, old),
										At(comm_ring.SubAddCancelOn, Rx, target, old),
										field.FieldRingDef.At(Kx),
										module_record.RingCarrierDef,
										module_record.RingSubDef,
										module_record.RingAddDef))
								_, corrects := b.ObtainAs[Fun[D, A]](
									"choose a supported correction of the new coordinate",
									"∃v:(D → A). v ∈ S ∧ v(x) = d ∧ (∀i:D. i ∈ t ⇒ v(i) = K(i).zero)",
									By(given, correctionData, At(supported, J, K, S, x, t, difference)))
								p, added := b.ObtainAs[Fun[D, A]](
									"sum the old element and the supported correction",
									"∃p:(D → A). p ∈ S ∧ (∀i:D. i ∈ J ⇒ p(i) = K(i).add(v(i), u(i)))",
									By(given, matches, corrects))
								newCoordinate := b.Have(
									"the corrected new coordinate equals the target",
									"p(x) = y(x)",
									By(Normalized, added, corrects, correctionData))
								oldCoordinates := b.Have(
									"all previous coordinates are unchanged",
									"∀i:D. i ∈ t ⇒ p(i) = y(i)",
									Derive(func(c *Argument) {
										c.FixAs[D]("i")
										oldIndex := c.Assume()
										Ki := c.TermAs[FieldOps[A]]("K(i)")
										fieldData := c.Have(
											"the old coordinate belongs to its field",
											"i ∈ J ∧ field_on(K(i)) ∧ u(i) ∈ K(i).carrier",
											BySets(given, within, oldIndex, matches))
										additive := c.Have(
											"addition at the old coordinate has zero as identity",
											"comm_monoid_on(K(i).carrier, K(i).add, K(i).zero)",
											By(
												fieldData,
												At(field.RingOn, Ki),
												comm_ring.AddMonoidOn,
												field.FieldRingDef.At(Ki),
												module_record.RingCarrierDef))
										c.Show(
											"the correction vanishes at the previously matched index",
											By(fieldData, additive, oldIndex, matches, corrects, added, comm_monoid.LeftIdentityOn))
									}))
								b.Take(p)
								b.Show(
									"the sum matches every coordinate in the enlarged set",
									BySets(added, newCoordinate, oldCoordinates))
							})),
					))
				a.Show(
					"the full fibre is a subset of itself",
					BySets(assembled))
			})
		}),
})}

// ProductExpansionCoordinates — in the product of the rings T(i), each an R-module through
// u(i), let b(0), …, b(n−1) be an indexed basis and let y have, in every coordinate i, the
// expansion Σₖ u(i, c(k))·b(k, i) with c(k) in R. Then c(k) is the b(k)-coordinate of y:
// the combination Σₖ c(k)·b(k) has the coordinates c(k), and it agrees with y coordinate by
// coordinate, the product's operations being coordinatewise.
var ProductExpansionCoordinates = productExpansionCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "ProductExpansionCoordinates",
	Key:  "prop_c63eba4f22c2052b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(I). " +
			"∀T:(I → ring_ops(B)). " +
			"∀u:(I → A → B). " +
			"∀n:num. " +
			"∀b:(num → I → B). " +
			"∀y:(I → B). " +
			"∀c:(num → A). " +
			"∀k:num.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀i:I. i ∈ J ⇒ ring_homomorphism(R, T(i), u(i))",
			"indexed_module_basis(R, «product», n, b)",
			"y ∈ «product».carrier",
			"∀j:num. j < n ⇒ c(j) ∈ R.carrier",
			"∀i:I. " +
				"    i ∈ J ⇒ " +
				"    y(i) = " +
				"    module_sum(T(i).add, T(i).zero, {j:num | j < n}, λj:num. T(i).mul(u(i, c(j)), b(j, i)))",
			"k < n",
		},
		Conclusion: "module_basis_coordinates(R, «product», {b(j):I → B | j:num | j < n}, y, b(k)) = c(k)",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λi:I. scalar_restriction(u(i), regular_module(T(i)))"},
			{Name: "product", Text: "indexed_product_module(J, «factors»)"},
			{Name: "combination", Text: "module_sum(«product».add, " +
				"    «product».zero, " +
				"    {j:num | j < n}, " +
				"    λj:num. «product».smul(c(j), b(j)))"},
		},
	},
		func(
			a *Argument,
			R, J, T, u Term,
			n *Expr[Nat],
			b, y Term,
			c *Arrow[Nat, A],
			ring, homomorphisms, basis, inProduct, coefficients, expansion Fact,
		) {
			ctx := a.Ctx()
			product := a.Term("«product»")
			segment := a.TermAs[Set[Nat]]("{k:num | k < n}")
			productModule := a.Have(
				"the product is an R-module",
				"module_on(R, «product»)",
				By(
					ring,
					homomorphisms,
					At(
						ctx.AtTypes(
							ctx.Dep(ProductMultiplicationLinear), MakeVarType("A"), MakeVarType("I"), MakeVarType("B")),
						R,
						J,
						T,
						u)),
			)
			basisImage := a.Have(
				"the basis vectors are the image of b on the indices below n",
				"{b(j):I → B | j:num | j < n} = image(b, {k:num | k < n})",
				BySets(),
			)
			combinationCoordinates := a.Have(
				"the combination Σₖ c(k)·b(k) lies in the product and has the coordinates c(k)",
				"«combination» ∈ «product».carrier ∧ "+
					"(∀k:num. "+
					"    k < n ⇒ "+
					"    module_basis_coordinates(R, «product», {b(j):I → B | j:num | j < n}, «combination», b(k)) = "+
					"    c(k))",
				By(
					basisImage,
					productModule,
					basis,
					coefficients,
					At(
						module_dimension.IndexedBasisSumCoordinates.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]]()),
						R,
						product,
						n,
						b,
						c)),
			)
			termsIn := a.Have(
				"each term c(k)·b(k) lies in the product",
				"∀k:num. k ∈ {k:num | k < n} ⇒ (λk:num. «product».smul(c(k), b(k)))(k) ∈ «product».carrier",
				Derive(func(d *Argument) {
					k := d.Fix("k")
					inSegment := d.Assume()
					d.Show(
						"a scalar multiple of a basis vector lies in the module",
						BySets(
							productModule,
							inSegment,
							basis,
							coefficients,
							At(
								linear_independence.IndexedBasisInCarrier.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]]()),
								R,
								product,
								n,
								b,
								k),
							At(module.SmulIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]]()),
								R, product, d.Term("c(k)"), d.Term("b(k)"))),
					)
				}),
			)
			factorModules := a.Have(
				"each factor is an R-module through u(i)",
				"∀i:I. i ∈ J ⇒ module_on(R, «factors»(i))",
				Derive(func(d *Argument) {
					i := d.Fix("i")
					inJ := d.Assume()
					ringT := d.Term("T(i)")
					mapU := d.Term("u(i)")
					d.Show(
						"a ring map makes the regular module of T(i) an R-module",
						By(
							inJ,
							homomorphisms.At(i),
							At(
								hom_module.RestrictScalarsModuleOn.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindC[B](), TypeBinder.BindD[B]()),
								R,
								ringT,
								mapU,
								d.Term("regular_module(T(i))")),
							At(module.RegularModuleOn.Inst[B](), ringT),
							At(
								ring_homomorphism.RingHomomorphism.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								ringT,
								mapU)),
					)
				}),
			)
			coordinatewise := a.Have(
				"the combination agrees with y at every index of J",
				"∀i:I. i ∈ J ⇒ «combination»(i) = y(i)",
				Derive(func(d *Argument) {
					i := d.Fix("i")
					inJ := d.Assume()
					atIndex := d.Have(
						"at i the combination is the sum of the i-th coordinates of its terms",
						"«combination»(i) = "+
							"module_sum(«factors»(i).add, "+
							"    «factors»(i).zero, "+
							"    {k:num | k < n}, "+
							"    λk:num. (λk:num. «product».smul(c(k), b(k)))(k, i))",
						By(
							num_segment.FiniteBelowStrict.At(n),
							factorModules,
							termsIn,
							inJ,
							ring,
							homomorphisms,
							At(function_module.IndexedProductSumApply.Inst(
								TypeBinder.BindA[A](), TypeBinder.BindI[I](), TypeBinder.BindB[B](), TypeBinder.BindD[Nat]()),
								R, J, d.Term("«factors»"), segment, d.Term("λk:num. «product».smul(c(k), b(k))"), i)),
					)
					termsAtIndex := d.Have(
						"whose terms are u(i, c(k))·b(k, i) in T(i)",
						"module_sum(«factors»(i).add, "+
							"    «factors»(i).zero, "+
							"    {k:num | k < n}, "+
							"    λk:num. (λk:num. «product».smul(c(k), b(k)))(k, i)) = "+
							"module_sum(T(i).add, T(i).zero, {k:num | k < n}, λk:num. T(i).mul(u(i, c(k)), b(k, i)))",
						Simp(
							Fwd(inJ),
							Fwd(function_module.IndexedProductModuleDef),
							Fwd(module_record.ModSmulDef),
							Fwd(module_record.ModAddDef),
							Fwd(module_record.ModZeroDef),
							Fwd(module_record.ScalarRestrictionDef),
							Fwd(module_record.RegularModuleDef)),
						Basic(),
					)
					d.Show(
						"which is the given expansion of y(i)",
						By(termsAtIndex, atIndex, inJ, expansion, combinationCoordinates),
					)
				}),
			)
			productCarrier := a.Have(
				"the product consists of the tuples in the factors that vanish off J",
				"«product».carrier = indexed_functions(J, λi:I. «factors»(i).zero, λi:I. «factors»(i).carrier)",
				By(
					At(
						ctx.AtTypes(
							ctx.Dep(function_module.IndexedProductModuleDef),
							MakeVarType("I"),
							MakeVarType("A"),
							MakeVarType("B")),
						J,
						a.Term("«factors»")),
					module_record.ModCarrierDef),
			)
			agree := a.Have(
				"so y is the combination",
				"y = «combination»",
				By(
					coordinatewise,
					productCarrier,
					combinationCoordinates,
					inProduct,
					At(
						ctx.AtTypes(
							ctx.Dep(indexed_functions.IndexedFunctionsExtensional), MakeVarType("I"), MakeVarType("B")),
						J,
						a.Term("λi:I. «factors»(i).zero"),
						a.Term("λi:I. «factors»(i).carrier"),
						a.Term("«combination»"),
						y)),
			)
			a.Show(
				"and its b(k)-coordinate is c(k)",
				By(agree, combinationCoordinates),
			)
		}),
})}
