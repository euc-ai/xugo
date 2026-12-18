// dimensions.go — dimensions of modules over a field. A family of dim M vectors spanning M is
// an indexed basis; restricting scalars along a one-to-one ring map keeps finite dimension; the
// product over insert(a, J) is the factor at a times the product over J, so the product of
// finitely many finite-dimensional modules has the sum of their dimensions.

package local_field_extension

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// SpanningFullIndexedBasis — over a field, dim M vectors b(0), …, b(n − 1) that span M form an
// indexed basis: a finite spanning set has at least dim M elements, so the n values are
// distinct, and a spanning set of dim M elements is a basis.
var SpanningFullIndexedBasis = spanningFullIndexedBasisThm{family.Add(registry.ProofEntry{
	Name: "SpanningFullIndexedBasis",
	Key:  "prop_fe0253470b4a4fba",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀inv:(A → A). ∀n:num. ∀b:(num → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"ring_subfield(R, inv, R.carrier)",
			"n = module_dim(R, M)",
			"module_span(R, M, image(b, {i:num | i < n})) = M.carrier",
		},
		Conclusion: "indexed_module_basis(R, M, n, b)",
	},
		func(
			a *Argument,
			R, M Term,
			inv *Arrow[A, A],
			n *Expr[Nat],
			b *Arrow[Nat, B],
			moduleOn, field, dimension, spans Fact,
		) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
			values := a.TermAs[Set[B]]("image(b, {i:num | i < n})")
			indexCount := a.Have(
				"there are n indices below n",
				"finite({i:num | i < n}) ∧ card({i:num | i < n}) = n",
				By(At(num_segment.HasSizeBelowStrict, n), At(cardinality.HasSizeDef.Inst[Nat](), indices, n)),
			)
			finiteValues := a.Have(
				"so b takes finitely many values on them",
				"finite(image(b, {i:num | i < n}))",
				By(
					indexCount,
					At(finite_set.FiniteImage.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[B]()), b, indices)),
			)
			atMost := a.Have(
				"at most n of them",
				"card(image(b, {i:num | i < n})) ≤ n",
				By(
					finiteValues,
					indexCount,
					At(cardinality.CardImageLe.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[B]()), b, indices)),
			)
			atLeast := a.Have(
				"a finite spanning set has at least dim M = n elements",
				"n ≤ card(image(b, {i:num | i < n}))",
				By(
					finiteValues,
					moduleOn,
					field,
					dimension,
					spans,
					At(
						module_dimension.SpanningBound.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						M,
						inv,
						values)),
			)
			exactly := a.Have(
				"so the values number exactly n",
				"card(image(b, {i:num | i < n})) = n",
				ByArith(atMost, atLeast),
			)
			injective := a.Have(
				"so b is one to one on the indices",
				"injective_on({i:num | i < n}, b)",
				By(
					exactly,
					indexCount,
					At(
						cardinality.SameCountIffInjective.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[B]()),
						b,
						indices)),
			)
			size := a.Have(
				"the values form a set of dim M elements",
				"has_size(image(b, {i:num | i < n}), module_dim(R, M))",
				By(
					finiteValues,
					exactly,
					dimension,
					At(cardinality.HasSizeDef.Inst[B](), values, a.TermAs[Nat]("module_dim(R, M)"))),
			)
			basis := a.Have(
				"a spanning set of dim M elements is a basis",
				"module_basis(R, M, image(b, {i:num | i < n}))",
				By(
					size,
					moduleOn,
					field,
					spans,
					At(
						module_dimension.SpanningFullBasis.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						M,
						inv,
						values)),
			)
			valueSet := a.Have(
				"the image is the set of the values b(i)",
				"image(b, {i:num | i < n}) = {b(i):B | i:num | i < n}",
				BySets(),
			)
			a.Show(
				"b is one to one on the indices and its values form a basis",
				Unfold(linear_independence.IndexedModuleBasisDef),
				By(valueSet, injective, basis),
			)
		}),
})}

// ScalarRestrictionBasis — restricting scalars along a one-to-one ring map f: R → T, a set of
// vectors of a module N over T is a basis over R through f exactly when it is a basis over the
// image of f: the two scalar rings have the same submodules, hence the same spans, and f being
// one to one the same independent sets.
var ScalarRestrictionBasis = scalarRestrictionBasisThm{family.Add(registry.ProofEntry{
	Name: "ScalarRestrictionBasis",
	Key:  "prop_3c87882b8a8cbb76",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(C). ∀f:(A → C). ∀N:module_ops(C, D). ∀S:set(D).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"injective_on(R.carrier, f)",
		},
		Conclusion: "module_basis(R, scalar_restriction(f, N), S) ⇔ " +
			"module_basis(restrict_ring(T, image(f, R.carrier)), N, S)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[C]],
			f *Arrow[A, C],
			N *Expr[ModuleOps[C, D]],
			S *Expr[Set[D]],
			homomorphism, injective Fact,
		) {
			restricted := a.TermAs[ModuleOps[A, D]]("scalar_restriction(f, N)")
			imageRing := a.TermAs[RingOps[C]]("restrict_ring(T, image(f, R.carrier))")
			sameSubmodules := a.Have(
				"a set is a submodule over R exactly when it is one over the image of R",
				"∀V:set(D). "+
					"    submodule(R, scalar_restriction(f, N), V) ⇔ "+
					"    submodule(restrict_ring(T, image(f, R.carrier)), N, V)",
				Simp(
					Fwd(submodule.SubmoduleDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[D]())),
					Fwd(submodule.SubmoduleDef.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[D]())),
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.ScalarRestrictionDef),
					Fwd(module_record.ModuleAdditiveGroupDef),
					Fwd(module_record.ModSmulDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModNegDef),
					Fwd(module_record.ModCarrierDef)),
				BySets(),
			)
			sameSpan := a.Have(
				"so S spans the same submodule over either ring",
				"module_span(R, scalar_restriction(f, N), S) = "+
					"module_span(restrict_ring(T, image(f, R.carrier)), N, S)",
				Simp(Fwd(submodule.ModuleSpanDef)),
				Simp(Fwd(sameSubmodules)),
				Basic(),
			)
			a.Show(
				"f being one to one, S is independent over R exactly when it is over the image of R",
				By(
					sameSpan,
					homomorphism,
					injective,
					linear_independence.ModuleBasisDef.At(R, restricted, S),
					linear_independence.ModuleBasisDef.At(imageRing, N, S),
					hom_module.ScalarRestrictionIndependent.At(R, T, f, N, S),
					module_record.ScalarRestrictionDef.At(f, N)),
			)
		}),
})}

// ScalarRestrictionFiniteDimensional — a module N over T, finite-dimensional over the image of a
// one-to-one ring map f: R → T, is finite-dimensional over R through f: a finite basis over the
// image of f is one over R.
var ScalarRestrictionFiniteDimensional = scalarRestrictionFiniteDimensionalThm{family.Add(registry.ProofEntry{
	Name: "ScalarRestrictionFiniteDimensional",
	Key:  "prop_b4e36a3b0517f44e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(C). ∀f:(A → C). ∀N:module_ops(C, D).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"injective_on(R.carrier, f)",
			"finite_dimensional(restrict_ring(T, image(f, R.carrier)), N)",
		},
		Conclusion: "finite_dimensional(R, scalar_restriction(f, N))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[C]],
			f *Arrow[A, C],
			N *Expr[ModuleOps[C, D]],
			homomorphism, injective, finiteOverImage Fact,
		) {
			basis, overImage := a.UnpackAs[Set[D]](
				a.Unfolded(finiteOverImage, module_dimension.FiniteDimensionalDef), "B")
			a.Show(
				"a finite basis B over the image of R is a finite basis over R",
				Simp(Fwd(module_dimension.FiniteDimensionalDef)),
				Witness(basis),
				By(overImage, homomorphism, injective, At(ScalarRestrictionBasis, R, T, f, N, basis)),
			)
		}),
})}

// IndexedProductInsertIsomorphism — for an index a outside J, putting x in at a turns a pair
// (x, v) of M(a) and the product over J into a member of the product over insert(a, J), and
// this is an isomorphism: it is linear coordinate by coordinate, one to one since reading off
// the value at a and zeroing it recovers the pair, and onto.
var IndexedProductInsertIsomorphism = indexedProductInsertIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductInsertIsomorphism",
	Key:  "prop_6f01f149dde925d0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(I). ∀M:(I → module_ops(A, B)). ∀a:I.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"a ∉ J",
			"∀i:I. i ∈ insert(a, J) ⇒ module_on(R, M(i))",
		},
		Conclusion: "module_isomorphism(R, «pairs», indexed_product_module(insert(a, J), M), «putAtA»)",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "product_module(M(a), indexed_product_module(J, M))"},
			{Name: "putAtA", Text: "λp:prod(B, I → B). λk:I. COND(k = a, fst(p), snd(p, k))"},
		},
	},
		func(arg *Argument, R, J, M, a Term, ring, fresh, modules Fact) {
			functionsOnJ := arg.Term("indexed_functions(J, λi:I. M(i).zero, λi:I. M(i).carrier)")
			carrierOverJ := arg.Have(
				"the product over J is the set of functions into the M(i) on J that vanish off J",
				"indexed_product_module(J, M).carrier = indexed_functions(J, λi:I. M(i).zero, λi:I. M(i).carrier)",
				Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModCarrierDef)),
				Basic(),
			)
			carrierOverInsert := arg.Have(
				"and the product over insert(a, J) the same over insert(a, J)",
				"indexed_product_module(insert(a, J), M).carrier = "+
					"indexed_functions(insert(a, J), λi:I. M(i).zero, λi:I. M(i).carrier)",
				Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModCarrierDef)),
				Basic(),
			)
			pairCarrier := arg.Have(
				"the pairs are M(a) crossed with the product over J",
				"«pairs».carrier = set_cross(M(a).carrier, indexed_product_module(J, M).carrier)",
				Simp(Fwd(module_record.ProductModuleDef), Fwd(module_record.ModCarrierDef)),
				Basic(),
			)
			onto := arg.Have(
				"putting x in at a sends the pairs onto the product over insert(a, J)",
				"image(«putAtA», «pairs».carrier) = indexed_product_module(insert(a, J), M).carrier",
				Simp(
					Fwd(pairCarrier),
					Fwd(carrierOverInsert),
					Fwd(carrierOverJ),
					Fwd(indexed_functions.IndexedFunctionsInsert)),
				By(
					At(
						set_product.ImageCrossPairwise.Inst(
							TypeBinder.BindA[B](),
							TypeBinder.BindB[Fun[I, B]](),
							TypeBinder.BindC[Fun[I, B]](),
							TypeBinder.BindD[Fun[I, B]]()),
						arg.Term("λv:B. λg:(I → B). λi:I. COND(i = a, v, g(i))"),
						arg.Term("λg:(I → B). g"),
						arg.TermAs[Set[B]]("M(a).carrier"),
						functionsOnJ),
					At(set_image.ImageIdentity.Inst[Fun[I, B]](), functionsOnJ)),
			)
			vanishAtA := arg.Have(
				"the second coordinate of a pair vanishes at a, which lies outside J",
				"∀z:prod(B, I → B). z ∈ «pairs».carrier ⇒ snd(z, a) = M(a).zero",
				Derive(func(b *Argument) {
					z := b.FixAs[Prod[B, Fun[I, B]]]("z")
					pair := b.Assume()
					b.Show(
						"snd(z) lies in the product over J, whose members are zero off J",
						By(
							carrierOverJ,
							pairCarrier,
							pair,
							fresh,
							At(
								set_product.InCrossProjections.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[Fun[I, B]]()),
								b.TermAs[Set[B]]("M(a).carrier"),
								b.Term("indexed_product_module(J, M).carrier"),
								z),
							At(
								indexed_functions.IndexedFunctionsInactive.Inst(TypeBinder.BindI[I](), TypeBinder.BindA[B]()),
								J,
								b.Term("λi:I. M(i).zero"),
								b.Term("λi:I. M(i).carrier"),
								a,
								b.Term("snd(z)"))),
					)
				}),
			)
			recovered := arg.Have(
				"reading off the value at a and zeroing it there recovers the pair",
				Statement{
					Binders: "∀z:prod(B, I → B).",
					Hypotheses: []string{
						"z ∈ «pairs».carrier",
					},
					Conclusion: "(λv:(I → B). (v(a), λi:I. COND(i = a, M(a).zero, v(i))))(«putAtA»(z)) = z",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[Prod[B, Fun[I, B]]]("z")
					pair := b.Assume()
					secondCoordinate := b.Have(
						"zeroing the value at a gives back the second coordinate",
						"(λi:I. COND(i = a, M(a).zero, «putAtA»(z, i))) = snd(z)",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[I]("i")
							c.Cases(c.Term("i = a"))
							c.When(
								"at a both sides are the zero of M(a)",
								func(d *Argument, atA Fact) {
									d.Show(
										"snd(z) vanishes at a",
										By(vanishAtA, atA, pair))
								})
							c.Otherwise(
								"off a both sides are the value of snd(z)",
								func(d *Argument, offA Fact) {
									d.Show(
										"putting x in at a leaves the other values alone",
										By(offA))
								})
						}),
					)
					b.Show(
						"so the pair is rebuilt from its two coordinates",
						By(
							secondCoordinate,
							At(pairs.PairEta.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[Fun[I, B]]()), z)),
					)
				}),
			)
			injective := arg.Have(
				"so putting x in at a is one to one on the pairs",
				"injective_on(«pairs».carrier, «putAtA»)",
				Simp(Fwd(functions.InjectiveOnLeftInverse)),
				Witness(arg.Term("λv:(I → B). (v(a), λi:I. COND(i = a, M(a).zero, v(i)))")),
				By(recovered),
			)
			additive := arg.Have(
				"it carries sums of pairs to sums, coordinate by coordinate",
				"∀u v:prod(B, I → B). "+
					"    «putAtA»(«pairs».add(u, v)) = "+
					"    indexed_product_module(insert(a, J), M).add(«putAtA»(u), «putAtA»(v))",
				Simp(
					Fwd(function_module.IndexedProductModuleDef),
					Fwd(module_record.ProductModuleDef),
					Fwd(module_record.ModAddDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Prod[B, Fun[I, B]]]())),
					Fwd(module_record.ModAddDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]]())),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Fwd(set_basic.InInsert)),
				Funext(),
				Derive(func(b *Argument) {
					b.Fix("u")
					b.Fix("v")
					b.FixAs[I]("i")
					b.Cases(b.Term("i = a"))
					b.When(
						"at a both sides add the first coordinates",
						func(c *Argument, atA Fact) {
							c.Show(
								"the value at a is the sum of the values at a",
								By(Normalized, atA))
						})
					b.Otherwise(
						"off a both sides add the second coordinates there",
						func(c *Argument, offA Fact) {
							c.Show(
								"the value off a is the sum of the values there",
								By(offA))
						})
				}),
			)
			homogeneous := arg.Have(
				"and scalar multiples of pairs to scalar multiples",
				"∀c:A. ∀u:prod(B, I → B). "+
					"    «putAtA»(«pairs».smul(c, u)) = indexed_product_module(insert(a, J), M).smul(c, «putAtA»(u))",
				Simp(
					Fwd(function_module.IndexedProductModuleDef),
					Fwd(module_record.ProductModuleDef),
					Fwd(module_record.ModSmulDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Prod[B, Fun[I, B]]]())),
					Fwd(module_record.ModSmulDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]]())),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Fwd(set_basic.InInsert)),
				Funext(),
				Derive(func(b *Argument) {
					b.Fix("c")
					b.Fix("u")
					b.FixAs[I]("i")
					b.Cases(b.Term("i = a"))
					b.When(
						"at a both sides scale the first coordinate",
						func(d *Argument, atA Fact) {
							d.Show(
								"the value at a is the scaled value at a",
								By(Normalized, atA))
						})
					b.Otherwise(
						"off a both sides scale the second coordinate there",
						func(d *Argument, offA Fact) {
							d.Show(
								"the value off a is the scaled value there",
								By(offA))
						})
				}),
			)
			splitModules := arg.Have(
				"M(a) and every M(i), i in J, are modules",
				"(∀i:I. i ∈ J ⇒ module_on(R, M(i))) ∧ module_on(R, M(a))",
				By(modules, At(set_basic.ForallInInsert.Inst[I](), arg.Term("λi:I. module_on(R, M(i))"), a, J)),
			)
			products := arg.Have(
				"so the products over J and over insert(a, J) are modules",
				"module_on(R, indexed_product_module(J, M)) ∧ "+
					"module_on(R, indexed_product_module(insert(a, J), M))",
				By(
					splitModules,
					ring,
					modules,
					At(
						function_module.IndexedProductModule.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindI[I](), TypeBinder.BindB[B]()),
						R,
						J,
						M),
					At(
						function_module.IndexedProductModule.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindI[I](), TypeBinder.BindB[B]()),
						R,
						arg.Term("insert(a, J)"),
						M)),
			)
			pairModule := arg.Have(
				"and so are the pairs",
				"module_on(R, «pairs»)",
				By(
					splitModules,
					products,
					At(
						module_homomorphism.ProductModuleOn.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[Fun[I, B]]()),
						R,
						arg.Term("M(a)"),
						arg.Term("indexed_product_module(J, M)"))),
			)
			intoProduct := arg.Have(
				"a pair goes into the product over insert(a, J)",
				Statement{
					Binders: "∀u:prod(B, I → B).",
					Hypotheses: []string{
						"u ∈ «pairs».carrier",
					},
					Conclusion: "«putAtA»(u) ∈ indexed_product_module(insert(a, J), M).carrier",
				},
				By(onto, set_image.FunInImage),
			)
			linear := arg.Have(
				"so putting x in at a is linear",
				"module_homomorphism(R, «pairs», indexed_product_module(insert(a, J), M), «putAtA»)",
				By(
					homogeneous,
					additive,
					intoProduct,
					pairModule,
					products,
					At(
						module_homomorphism.ModuleHomomorphismDef.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[Prod[B, Fun[I, B]]](), TypeBinder.BindC[Fun[I, B]]()),
						R,
						arg.Term("«pairs»"),
						arg.Term("indexed_product_module(insert(a, J), M)"),
						arg.Term("«putAtA»"))),
			)
			arg.Show(
				"a one-to-one linear map onto the product is an isomorphism",
				By(
					onto,
					injective,
					linear,
					At(
						module_homomorphism.ModuleIsomorphismDef.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[Prod[B, Fun[I, B]]](), TypeBinder.BindC[Fun[I, B]]()),
						R,
						arg.Term("«pairs»"),
						arg.Term("indexed_product_module(insert(a, J), M)"),
						arg.Term("«putAtA»"))),
			)
		}),
})}

// DimIndexedProduct — the product of finitely many finite-dimensional modules over a field is
// finite-dimensional, of the sum of their dimensions: by induction on the index set, the
// product over ∅ is the zero module, and the product over insert(x, t) is M(x) times the
// product over t.
var DimIndexedProduct = dimIndexedProductThm{family.Add(registry.ProofEntry{
	Name: "DimIndexedProduct",
	Key:  "prop_400dec2f44741c4f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀inv:(A → A). ∀M:(I → module_ops(A, B)). ∀J:set(I).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"ring_subfield(R, inv, R.carrier)",
			"finite(J)",
			"∀i:I. i ∈ J ⇒ module_on(R, M(i)) ∧ finite_dimensional(R, M(i))",
		},
		Conclusion: "finite_dimensional(R, indexed_product_module(J, M)) ∧ " +
			"module_dim(R, indexed_product_module(J, M)) = Σ_{i∈J} module_dim(R, M(i))",
	},
		func(a *Argument, R Term, inv *Arrow[A, A], M, J Term, ring, field, finite, factors Fact) {
			a.Show(
				"by induction on the finite index set J",
				ByInduction(
					finite_set.FiniteInductFreshOn.Inst[I](),
					finite,
					factors,
					Case(
						"over no index the product is the zero module, of dimension zero",
						Derive(func(b *Argument) {
							empty := b.Term("indexed_product_module(∅⟨A:I⟩, M)")
							zeroOnly := b.Have(
								"the product over ∅ holds its zero alone",
								"indexed_product_module(∅⟨A:I⟩, M).carrier = "+
									"insert(indexed_product_module(∅⟨A:I⟩, M).zero, ∅⟨A:I → B⟩)",
								Simp(
									Fwd(function_module.IndexedProductModuleDef),
									Fwd(module_record.ModCarrierDef),
									Fwd(module_record.ModZeroDef),
									Fwd(set_basic.NotInEmpty.Inst[I]()),
									Fwd(indexed_functions.IndexedFunctionsDef)),
								BySets(),
							)
							module := b.Have(
								"it is a module",
								"module_on(R, indexed_product_module(∅⟨A:I⟩, M))",
								BySets(
									ring,
									At(
										function_module.IndexedProductModule.Inst(
											TypeBinder.BindA[A](), TypeBinder.BindI[I](), TypeBinder.BindB[B]()),
										R,
										b.Term("∅⟨A:I⟩"),
										M)),
							)
							finiteCarrier := b.Have(
								"with a finite carrier",
								"finite(indexed_product_module(∅⟨A:I⟩, M).carrier)",
								By(
									zeroOnly,
									At(finite_set.FiniteSing.Inst[Fun[I, B]](), b.Term("indexed_product_module(∅⟨A:I⟩, M).zero"))),
							)
							finiteDimension := b.Have(
								"so it is finite-dimensional",
								"finite_dimensional(R, indexed_product_module(∅⟨A:I⟩, M))",
								By(
									finiteCarrier,
									module,
									field,
									At(
										module_dimension.FiniteCarrierFiniteDimensional.Inst(
											TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]]()),
										R,
										empty,
										inv)),
							)
							dimensionZero := b.Have(
								"and a module holding its zero alone has dimension zero",
								"module_dim(R, indexed_product_module(∅⟨A:I⟩, M)) = 0",
								By(
									zeroOnly,
									finiteDimension,
									module,
									field,
									At(
										module_dimension.DimZero.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[I, B]]()),
										R,
										empty,
										inv)),
							)
							b.Show(
								"the empty sum is zero",
								By(
									dimensionZero,
									finiteDimension,
									nat_sum.Clauses.Inst(TypeBinder.BindA[I](), TypeBinder.BindC[I]())),
							)
						}),
					),
					Case(
						"one more index adds the dimension of its factor",
						Derive(func(b *Argument) {
							x := b.FixAs[I]("x")
							t := b.FixAs[Set[I]]("t")
							step := b.Assume()
							productOverT := b.Have(
								"the product over t is a module",
								"module_on(R, indexed_product_module(t, M))",
								By(
									ring,
									step,
									At(
										function_module.IndexedProductModule.Inst(
											TypeBinder.BindA[A](), TypeBinder.BindI[I](), TypeBinder.BindB[B]()),
										R,
										t,
										M)),
							)
							pairDimension := b.Have(
								"M(x) times the product over t has the sum of their dimensions",
								"finite_dimensional(R, product_module(M(x), indexed_product_module(t, M))) ∧ "+
									"module_dim(R, product_module(M(x), indexed_product_module(t, M))) = "+
									"module_dim(R, M(x)) + module_dim(R, indexed_product_module(t, M))",
								By(
									productOverT,
									field,
									step,
									At(
										module_dimension.DimProduct.Inst(
											TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[Fun[I, B]]()),
										R,
										b.Term("M(x)"),
										inv,
										b.Term("indexed_product_module(t, M)"))),
							)
							modulesOverInsert := b.Have(
								"every factor over insert(x, t) is a module",
								"∀i:I. i ∈ insert(x, t) ⇒ module_on(R, M(i))",
								By(step, At(set_basic.ForallInInsert.Inst[I](), b.Term("λi:I. module_on(R, M(i))"), x, t)),
							)
							isomorphic := b.Have(
								"putting x in at x identifies that pair module with the product over insert(x, t)",
								"module_isomorphism(R, "+
									"    product_module(M(x), indexed_product_module(t, M)), "+
									"    indexed_product_module(insert(x, t), M), "+
									"    λz:prod(B, I → B). λi:I. COND(i = x, fst(z), snd(z, i)))",
								By(modulesOverInsert, ring, step, At(IndexedProductInsertIsomorphism, R, t, M, x)),
							)
							insertDimension := b.Have(
								"so the product over insert(x, t) has the dimension of the pair module",
								"finite_dimensional(R, indexed_product_module(insert(x, t), M)) ∧ "+
									"module_dim(R, indexed_product_module(insert(x, t), M)) = "+
									"module_dim(R, product_module(M(x), indexed_product_module(t, M)))",
								By(
									pairDimension,
									field,
									isomorphic,
									At(
										module_dimension.IsomorphismDim.Inst(
											TypeBinder.BindA[A](),
											TypeBinder.BindB[Prod[B, Fun[I, B]]](),
											TypeBinder.BindC[Fun[I, B]]()),
										R,
										b.Term("product_module(M(x), indexed_product_module(t, M))"),
										inv,
										b.Term("indexed_product_module(insert(x, t), M)"),
										b.Term("λz:prod(B, I → B). λi:I. COND(i = x, fst(z), snd(z, i))"))),
							)
							sumOverInsert := b.Have(
								"the sum over insert(x, t) adds the term at x, which is not in t",
								"Σ_{i∈insert(x, t)} module_dim(R, M(i)) = module_dim(R, M(x)) + Σ_{i∈t} module_dim(R, M(i))",
								By(step, nat_sum.Clauses.Inst(TypeBinder.BindA[I](), TypeBinder.BindC[I]())),
							)
							b.Show(
								"with the induction hypothesis at t the dimensions add up",
								By(sumOverInsert, insertDimension, pairDimension, step),
							)
						}),
					),
				),
			)
		}),
})}
