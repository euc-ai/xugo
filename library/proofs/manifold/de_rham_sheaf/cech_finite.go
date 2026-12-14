// Čech cohomology on finite smooth good covers.

package de_rham_sheaf

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/manifold/good_cover"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// GoodCoverCechFiniteDimensional — for a finite smooth good cover of U, the
// Čech cochain module and Čech cohomology module of the locally constant real
// functions are finite-dimensional over ℝ in every degree.
var GoodCoverCechFiniteDimensional = goodCoverCechFiniteDimensionalThm{family.Add(registry.ProofEntry{
	Name: "GoodCoverCechFiniteDimensional",
	Key:  "prop_6fcb3b2cb653b798",
	Build: family.Sections(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀U:set(A). ∀𝒮:set(set(A)). ∀k:num.",
		Hypotheses: []string{
			"smooth_good_cover(M, U, 𝒮)",
			"finite(𝒮)",
		},
		Conclusion: "finite_dimensional(real_ring, complex_module(«cech», k)) ∧ " +
			"finite_dimensional(real_ring, cohomology_module(«cech», k))",
		Abbrev: Abbrev{
			{Name: "cech", Text: "site_cech_complex(real_ring, " +
				"    open_site(M.topology), " +
				"    «realConstants», " +
				"    «constantRestrict», " +
				"    open_inclusions(U, 𝒮))"},
			{Name: "degree indices", Text: "{j:num | j ≤ k}"},
			{Name: "member sources", Text: "λf:(num → morphism_triple(set(A), bool)). " +
				"    {f(j).source | j:num | j ≤ k}"},
			{Name: "scalar factors", Text: "λi:I. regular_module(real_ring)"},
			{Name: "representatives", Text: "{open_overlap_tuple(k, f) | " +
				"    f:(num → morphism_triple(set(A), bool)) | " +
				"    ∀j:num. j ≤ k ⇒ f(j) ∈ open_inclusions(U, 𝒮)}"},
			{Name: "source", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"    overlap_source(open_site(M.topology), t)"},
			{Name: "overlap factors", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"    «realConstants»(«source»(t))"},
			{Name: "overlap product", Text: "indexed_product_module(«representatives», «overlap factors»)"},
			{Name: "cochain coordinates", Text: "λα:(prod(num, " +
				"            num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))) → " +
				"        A → " +
				"        real). " +
				"λt:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"    COND(t ∈ «representatives», α(t), «overlap factors»(t).zero)"},
			{Name: "cech cocycle module", Text: "restrict_module(complex_module(«cech», k), " +
				"    cocycles(«cech», k))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			realScalars := func(a *Argument) Fact {
				return a.Have(
					"the real scalars form a field",
					"ring_subfield(real_ring, real_field_ops.inv, real_ring.carrier)",
					By(Normalized, field.FieldRingSubfield.Read(real_field.FieldOn), real_field.RealFieldRing))
			}
			tupleCongruence := ctx.Lemma(Statement{
				Binders:    "∀k:num. ∀f g:(num → morphism_triple(set(A), bool)).",
				Hypotheses: []string{"∀j:num. j ≤ k ⇒ f(j) = g(j)"},
				Conclusion: "open_overlap_tuple(k, f) = open_overlap_tuple(k, g)",
			}, func(a *Argument, k *Expr[Nat], f, g *Arrow[Nat, openArrow], agree Fact) {
				degree := a.TermAs[Set[Nat]]("«degree indices»")
				fSources := a.TermAs[Fun[Nat, Set[A]]]("λi:num. f(i).source")
				gSources := a.TermAs[Fun[Nat, Set[A]]]("λi:num. g(i).source")
				sameIntersection := a.Have(
					"the retained sources have the same intersection",
					"⋂«member sources»(f) = ⋂«member sources»(g)",
					Simp(Fwd(set_image.SimpleImageGen)),
					Derive(func(b *Argument) {
						sameSources := b.Have(
							"the two images of the degree indices are equal",
							"image(λi:num. f(i).source, «degree indices») = image(λi:num. g(i).source, «degree indices»)",
							By(agree, set_image.ImageCongruence.At(fSources, gSources, degree)))
						b.Show(
							"take their common intersection",
							By(sameSources))
					}))
				a.Show(
					"the representatives have the same degree and coordinates",
					Simp(Fwd(open_site.OpenOverlapTupleDef)),
					Simp(Fwd(pairs.PairEq)),
					Funext(),
					SplitConj(
						Case(
							"the first projection records k",
							Basic()),
						Case(
							"each retained pair agrees and both other entries are junk",
							Derive(func(b *Argument) {
								j := b.FixAs[Nat]("j")
								b.Show(
									"use agreement at j and the common intersection",
									By(agree.At(j), sameIntersection))
							}))))
			})
			finiteRepresentatives := ctx.Lemma(Statement{
				Binders:    "∀S:set(morphism_triple(set(A), bool)). ∀k:num.",
				Hypotheses: []string{"finite(S)"},
				Conclusion: "finite(«overlap indices»)",
				Abbrev: Abbrev{
					{Name: "overlap indices", Text: "{open_overlap_tuple(k, f) | " +
						"    f:(num → morphism_triple(set(A), bool)) | " +
						"    ∀j:num. j ≤ k ⇒ f(j) ∈ S}"},
					{Name: "padded tuples", Text: "indexed_functions(«degree indices», λj:num. junk, λj:num. S)"},
					{Name: "tuple map", Text: "λf:(num → morphism_triple(set(A), bool)). open_overlap_tuple(k, f)"},
				},
			}, func(a *Argument, S *Expr[Set[openArrow]], k *Expr[Nat], finiteInclusions Fact) {
				degree := a.TermAs[Set[Nat]]("«degree indices»")
				filler := a.TermAs[Fun[Nat, openArrow]]("λj:num. junk")
				factors := a.TermAs[Fun[Nat, Set[openArrow]]]("λj:num. S")
				padded := a.TermAs[Set[Fun[Nat, openArrow]]]("«padded tuples»")
				asTuple := a.TermAs[Fun[Fun[Nat, openArrow], overlapTuple]]("«tuple map»")
				count := a.Have(
					"there are finitely many tuples padded by junk",
					"finite(«padded tuples»)",
					By(
						finiteInclusions,
						num_segment.FiniteBelow.At(k),
						indexed_functions.IndexedFunctionsFinite.At(degree, filler, factors)))
				represented := a.Have(
					"every representative is the image of a padded tuple",
					"«overlap indices» ⊆ image(«tuple map», «padded tuples»)",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(b *Argument) {
						b.FixAs[overlapTuple]("t")
						member := b.Assume()
						f, form := b.ObtainAs[Fun[Nat, openArrow]](
							"choose the member inclusions that give t",
							"∃f:(num → morphism_triple(set(A), bool)). "+
								"    t = open_overlap_tuple(k, f) ∧ (∀j:num. j ≤ k ⇒ f(j) ∈ S)",
							BySets(member))
						tuple := b.Conjuncts(
							form,
							"f represents t",
							"the active entries of f lie in S")
						p := b.TermAs[Fun[Nat, openArrow]]("override_on(«degree indices», f, λj:num. junk)")
						inPadded := b.Have(
							"padding f gives one of the indexed functions",
							"override_on(«degree indices», f, λj:num. junk) ∈ «padded tuples»",
							By(tuple[1], indexed_functions.OverrideIndexedFunctions.At(degree, f, filler, factors)))
						agree := b.Have(
							"padding preserves every retained coordinate",
							"∀j:num. j ≤ k ⇒ f(j) = override_on(«degree indices», f, λj:num. junk, j)",
							Simp(Fwd(functions.OverrideOnDef)),
							Derive(func(c *Argument) {
								c.FixAs[Nat]("j")
								c.Show(
									"on the degree indices the override uses f",
									BySets(c.Assume()))
							}))
						same := b.Have(
							"the padded tuple still represents t",
							"t = «tuple map»(override_on(«degree indices», f, λj:num. junk))",
							By(tuple[0], agree, At(tupleCongruence, k, f, p)))
						b.Show(
							"thus t lies in the finite image",
							BySets(inPadded, same))
					}))
				a.Show(
					"the set of representatives is finite",
					By(
						count,
						represented,
						finite_set.FiniteImage.At(asTuple, padded),
						finite_set.FiniteSubset.At(a.TermAs[Set[overlapTuple]]("«overlap indices»"),
							a.TermAs[Set[overlapTuple]]("image(«tuple map», «padded tuples»)"))))
			})
			dropSingletons := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀J N:set(I). ∀F:(I → module_ops(A, B)).",
				Hypotheses: []string{
					"comm_ring_on(R)",
					"J ⊆ N",
					"∀i:I. i ∈ N ⇒ module_on(R, F(i))",
					"∀i:I. i ∈ N ∧ i ∉ J ⇒ F(i).carrier = {F(i).zero}",
				},
				Conclusion: "module_isomorphism(R, " +
					"    indexed_product_module(N, F), " +
					"    indexed_product_module(J, F), " +
					"    «restriction»)",
				Abbrev: Abbrev{
					{Name: "factor zeros", Text: "λi:I. F(i).zero"},
					{Name: "factor carriers", Text: "λi:I. F(i).carrier"},
					{Name: "restriction", Text: "λu:(I → B). λi:I. COND(i ∈ J, u(i), F(i).zero)"},
				},
			}, func(a *Argument, R, J, N, F Term, ring, inside, factors, singletons Fact) {
				full := a.Term("indexed_product_module(N, F)")
				zeros, carriers := a.Term("«factor zeros»"), a.Term("«factor carriers»")
				carrier := a.Have(
					"the retained values and the padding describe the full product carrier",
					"indexed_product_module(N, F).carrier = indexed_functions(J, «factor zeros», «factor carriers»)",
					Simp(Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModCarrierDef)),
					By(
						inside,
						singletons,
						At(indexed_functions.IndexedFunctionsSingletonFactors, J, N, zeros, carriers)))
				source := a.Have(
					"the full product is a module",
					"module_on(R, indexed_product_module(N, F))",
					By(ring, factors, At(function_module.IndexedProductModule, R, N, F)))
				evaluate := a.Have(
					"evaluation at each retained coordinate is linear",
					"∀i:I. i ∈ J ⇒ module_homomorphism(R, indexed_product_module(N, F), F(i), λu:(I → B). u(i))",
					Derive(func(b *Argument) {
						i := b.Fix("i")
						inJ := b.Assume()
						inN := b.Have(
							"the retained index belongs to the full product",
							"i ∈ N",
							BySets(inJ, inside))
						b.Show(
							"evaluation inherits the operations of its factor",
							By(inN, ring, factors, At(function_module.IndexedProductEvaluation, R, N, F, i)))
					}))
				determined := a.Have(
					"the retained coordinates determine a vector",
					Statement{
						Binders: "∀u v:(I → B).",
						Hypotheses: []string{
							"u ∈ indexed_product_module(N, F).carrier",
							"v ∈ indexed_product_module(N, F).carrier",
							"∀i:I. i ∈ J ⇒ u(i) = v(i)",
						},
						Conclusion: "u = v",
					},
					Derive(func(b *Argument) {
						u, v := b.Fix("u"), b.Fix("v")
						given := b.Assume()
						b.Show(
							"both vectors have the same padding off J",
							By(given, carrier, At(indexed_functions.IndexedFunctionsExtensional, J, zeros, carriers, u, v)))
					}))
				attained := a.Have(
					"every family of values in the retained factors has a lift",
					Statement{
						Binders:    "∀w:(I → B).",
						Hypotheses: []string{"∀i:I. i ∈ J ⇒ w(i) ∈ F(i).carrier"},
						Conclusion: "∃u:(I → B). u ∈ indexed_product_module(N, F).carrier ∧ (∀i:I. i ∈ J ⇒ u(i) = w(i))",
					},
					Derive(func(b *Argument) {
						w := b.Fix("w")
						values := b.Assume()
						b.Take(b.Term("override_on(J, w, «factor zeros»)"))
						b.Show(
							"pad the retained family by the other zeros",
							SplitConj(
								Case(
									"the padded family lies in the carrier",
									By(values, carrier, At(indexed_functions.OverrideIndexedFunctions, J, w, zeros, carriers))),
								Case(
									"the padding keeps the coordinates on J",
									Simp(Fwd(functions.OverrideOnDef)),
									Derive(func(c *Argument) {
										c.Fix("i")
										c.Show(
											"the override uses w at a retained index",
											By(c.Assume()))
									}))))
					}))
				a.Show(
					"restriction is a linear bijection onto the retained factors",
					By(
						source,
						evaluate,
						determined,
						attained,
						At(function_module.IndexedRestrictionIsomorphism, R, full, J, F)))
			})
			finiteScalarProduct := ctx.Lemma(Statement{
				Binders:    "∀J:set(I).",
				Hypotheses: []string{"finite(J)"},
				Conclusion: "finite_dimensional(real_ring, indexed_product_module(J, «scalar factors»))",
				Abbrev: Abbrev{
					{Name: "free coordinates", Text: "λu:(I → real). λi:I. " +
						"    COND(i ∈ J, u(i), regular_module(real_ring).zero)"},
				},
			}, func(a *Argument, J Term, finite Fact) {
				R := a.Term("real_ring")
				free := a.Term("free_module_record(real_ring, J)")
				scalars := a.Term("indexed_product_module(J, «scalar factors»)")
				coordinates := a.Term("«free coordinates»")
				source := a.Have(
					"the free module is a real module",
					"module_on(real_ring, free_module_record(real_ring, J))",
					By(real_ring.CommRingOn, At(free_module.FreeModuleOn, R, J)))
				evaluations := a.Have(
					"at each index the free-module coordinate is linear",
					Statement{
						Binders:    "∀i:I.",
						Hypotheses: []string{"i ∈ J"},
						Conclusion: "module_homomorphism(real_ring, " +
							"    free_module_record(real_ring, J), " +
							"    regular_module(real_ring), " +
							"    λu:(I → real). u(i))",
					},
					By(real_ring.CommRingOn, At(free_module.CoordinateProjectionLinear, R, J)))
				determined := a.Have(
					"the coordinates on J determine a member of the free module",
					Statement{
						Binders: "∀u v:(I → real).",
						Hypotheses: []string{
							"u ∈ free_module_record(real_ring, J).carrier",
							"v ∈ free_module_record(real_ring, J).carrier",
							"∀i:I. i ∈ J ⇒ u(i) = v(i)",
						},
						Conclusion: "u = v",
					},
					Derive(func(b *Argument) {
						u, v := b.Fix("u"), b.Fix("v")
						agree := b.Assume()
						b.Do(Funext())
						b.Fix("i")
						b.Show(
							"both members are zero off J",
							By(
								finite,
								agree,
								At(free_module.FiniteFreeModuleMember, R, J, u),
								At(free_module.FiniteFreeModuleMember, R, J, v)))
					}))
				attained := a.Have(
					"every scalar family on J extends to a free-module member",
					Statement{
						Binders:    "∀w:(I → real).",
						Hypotheses: []string{"∀i:I. i ∈ J ⇒ w(i) ∈ regular_module(real_ring).carrier"},
						Conclusion: "∃u:(I → real). " +
							"    u ∈ free_module_record(real_ring, J).carrier ∧ (∀i:I. i ∈ J ⇒ u(i) = w(i))",
					},
					Derive(func(b *Argument) {
						b.Fix("w")
						values := b.Assume()
						scalarValues := b.Have(
							"values in the regular module are scalars",
							"∀i:I. i ∈ J ⇒ w(i) ∈ real_ring.carrier",
							By(values, module_record.RegularModuleDef, module_record.ModCarrierDef))
						p := b.Term("λi:I. COND(i ∈ J, w(i), real_ring.zero)")
						b.Take(p)
						b.Show(
							"extend the family by zero off J",
							SplitConj(
								Case(
									"the extension has all its support in the finite set J",
									By(
										finite,
										scalarValues,
										comm_ring.ZeroIn.Read(real_ring.CommRingOn),
										At(free_module.FiniteFreeModuleMember, R, J, p))),
								Case(
									"on J the extension agrees with the original family",
									Derive(func(c *Argument) {
										c.Fix("i")
										c.Show(
											"the conditional uses w on J",
											By(c.Assume()))
									}))))
					}))
				isomorphism := a.Have(
					"the free module is isomorphic to the scalar product",
					"module_isomorphism(real_ring, "+
						"    free_module_record(real_ring, J), "+
						"    indexed_product_module(J, «scalar factors»), "+
						"    «free coordinates»)",
					By(
						source,
						evaluations,
						determined,
						attained,
						At(function_module.IndexedRestrictionIsomorphism, R, free, J, a.Term("«scalar factors»"))))
				field := realScalars(a)
				inv := a.Term("real_field_ops.inv")
				a.Show(
					"finite dimensionality of the free module transfers to the scalar product",
					By(
						field,
						finite,
						isomorphism,
						At(module_dimension.FreeModuleFiniteDim, R, inv, J),
						At(module_dimension.IsomorphismDim, R, free, inv, scalars, coordinates)))
			})
			finiteSections := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). ∀N:set(I). ∀W:(I → set(A)).",
				Hypotheses: []string{
					"is_topology(T)",
					"finite(N)",
					"∀i:I. i ∈ N ⇒ W(i) ∈ T ∧ (¬(W(i) = ∅) ⇒ connected_in(T, W(i)))",
				},
				Conclusion: "finite_dimensional(real_ring, indexed_product_module(N, «section factors»))",
				Abbrev: Abbrev{
					{Name: "nonempty overlaps", Text: "{i:I | i ∈ N ∧ ¬(W(i) = ∅)}"},
					{Name: "section factors", Text: "λi:I. locally_constant_sheaf(T, regular_module(real_ring), W(i))"},
					{Name: "nonempty product", Text: "indexed_product_module(«nonempty overlaps», «section factors»)"},
					{Name: "scalar product", Text: "indexed_product_module(«nonempty overlaps», «scalar factors»)"},
					{Name: "constant sections", Text: "λi:I. λr:real. λx:A. " +
						"    COND(x ∈ W(i), r, regular_module(real_ring).zero)"},
					{Name: "drop empty", Text: "λu:(I → A → real). λi:I. " +
						"    COND(i ∈ «nonempty overlaps», u(i), «section factors»(i).zero)"},
					{Name: "constant family", Text: "indexed_module_map(«nonempty overlaps», " +
						"    «section factors», " +
						"    «constant sections»)"},
				},
			}, func(a *Argument, T *Expr[Set[Set[A]]], N, W Term, topology, finite, overlaps Fact) {
				R := a.TermAs[module_record.RingOps[Real]]("real_ring")
				regular := a.TermAs[module_record.ModuleOps[Real, Real]]("regular_module(real_ring)")
				inv := a.TermAs[Fun[Real, Real]]("real_field_ops.inv")
				J := a.Term("«nonempty overlaps»")
				factors := a.Term("«section factors»")
				full := a.Term("indexed_product_module(N, «section factors»)")
				kept := a.Term("«nonempty product»")
				drop := a.Term("«drop empty»")
				laws := open_site.LocallyConstantSheaf.At(R, T, regular)
				regularOn := module.RegularModuleOn.Read(real_ring.CommRingOn)
				inside := a.Have(
					"the nonempty overlaps form a subset of N",
					"«nonempty overlaps» ⊆ N",
					BySets())
				finiteJ := a.Have(
					"the nonempty overlaps are finite",
					"finite(«nonempty overlaps»)",
					By(inside, finite, At(finite_set.FiniteSubset, J, N)))
				presheaf := a.Have(
					"the locally constant real sections form a presheaf of modules",
					"module_site_presheaf(real_ring, open_site(T), «constants», «constantRestrict»)",
					By(topology, open_site.LocallyConstantRealSheaf.At(T), site.ModuleSheafPresheaf))
				modules := a.Have(
					"every overlap factor is a module",
					"∀i:I. i ∈ N ⇒ module_on(real_ring, «section factors»(i))",
					Derive(func(b *Argument) {
						i := b.Fix("i")
						member := b.Assume()
						object := b.Have(
							"the overlap is an open-site object",
							"W(i) ∈ open_site(T).objects",
							By(member, overlaps.At(i), open_site.OpenSiteParts.At(T)))
						b.Show(
							"the presheaf gives a module on this overlap",
							By(
								object,
								site.ModulePresheafModule.Read(presheaf).At(b.MemberOf[on.Any](b.TermAs[Set[A]]("W(i)"), object))))
					}))
				emptyFactors := a.Have(
					"an empty overlap factor consists of its zero alone",
					Statement{
						Binders:    "∀i:I.",
						Hypotheses: []string{"i ∈ N", "i ∉ «nonempty overlaps»"},
						Conclusion: "«section factors»(i).carrier = {«section factors»(i).zero}",
					},
					Derive(func(b *Argument) {
						b.Fix("i")
						discarded := b.Assume()
						empty := b.Have(
							"a discarded overlap is empty",
							"W(i) = ∅",
							BySets(discarded))
						zero := b.Have(
							"the zero section takes the value zero everywhere",
							"«section factors»(i).zero = (λx:A. regular_module(real_ring).zero)",
							Simp(
								Fwd(open_site.LocallyConstantSheafDef),
								Fwd(module_record.RestrictModuleDef),
								Fwd(function_module.IndexedProductModuleDef),
								Fwd(module_record.ModZeroDef)),
							Basic())
						unique := b.Have(
							"the empty overlap has only the everywhere-zero section",
							"«section factors»(i).carrier = {λx:A. regular_module(real_ring).zero}",
							By(empty, topology, real_ring.CommRingOn, regularOn, laws))
						b.Show(
							"this unique section is the factor’s zero",
							By(zero, unique))
					}))
				restricted := a.Have(
					"dropping the singleton factors gives an isomorphism",
					"module_isomorphism(real_ring, "+
						"    indexed_product_module(N, «section factors»), "+
						"    «nonempty product», "+
						"    «drop empty»)",
					By(real_ring.CommRingOn, inside, modules, emptyFactors, At(dropSingletons, R, J, N, factors)))
				constants := a.Have(
					"each nonempty overlap factor is isomorphic to the reals",
					Statement{
						Binders:    "∀i:I.",
						Hypotheses: []string{"i ∈ «nonempty overlaps»"},
						Conclusion: "module_isomorphism(real_ring, " +
							"    regular_module(real_ring), " +
							"    «section factors»(i), " +
							"    «constant sections»(i))",
					},
					Derive(func(b *Argument) {
						i := b.Fix("i")
						retained := b.Assume()
						openConnected := b.Have(
							"this overlap is open, nonempty and connected",
							"W(i) ∈ T ∧ ¬(W(i) = ∅) ∧ connected_in(T, W(i))",
							BySets(retained, overlaps.At(i)))
						b.Show(
							"the constant-section map is an isomorphism",
							By(openConnected, topology, real_ring.CommRingOn, regularOn, laws))
					}))
				collected := a.Have(
					"the constant-section maps give an isomorphism of products",
					"module_isomorphism(real_ring, «scalar product», «nonempty product», «constant family»)",
					By(
						real_ring.CommRingOn,
						constants,
						At(
							function_module.IndexedMapIsomorphism,
							R,
							J,
							a.Term("«scalar factors»"),
							factors,
							a.Term("«constant sections»"))))
				finiteScalars := a.Have(
					"the product of scalars on the finite index set is finite dimensional",
					"finite_dimensional(real_ring, «scalar product»)",
					By(finiteJ, At(finiteScalarProduct, J)))
				field := realScalars(a)
				finiteKept := a.Have(
					"the product over the nonempty overlaps is finite dimensional",
					"finite_dimensional(real_ring, «nonempty product»)",
					By(
						field,
						finiteScalars,
						collected,
						At(
							module_dimension.IsomorphismDim,
							R,
							a.Term("«scalar product»"),
							inv,
							kept,
							a.Term("«constant family»"))))
				a.Show(
					"the inverse restriction brings finite dimensionality back to the whole product",
					By(
						field,
						finiteKept,
						restricted,
						At(module_homomorphism.IsomorphismInverse, R, full, kept, drop),
						At(module_dimension.IsomorphismDim, R, kept, inv, full,
							a.Term("inverse_on(indexed_product_module(N, «section factors»).carrier, «drop empty»)"))))
			})
			overlapSources := ctx.Lemma(Statement{
				Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A). ∀𝒮:set(set(A)). ∀k:num.",
				Hypotheses: []string{"smooth_good_cover(M, U, 𝒮)"},
				Conclusion: "∀t:prod(num, " +
					"        num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
					"    t ∈ «representatives» ⇒ " +
					"    «source»(t) ∈ M.topology ∧ (¬(«source»(t) = ∅) ⇒ connected_in(M.topology, «source»(t)))",
			}, func(
				a *Argument,
				manifold Fact,
				U *Expr[Set[A]],
				𝒮 *Expr[Set[Set[A]]],
				k *Expr[Nat],
				good Fact,
				t *Expr[overlapTuple],
				member Fact,
			) {
				_, representation := a.ObtainAs[Fun[Nat, openArrow]](
					"choose the tuple of inclusions represented by t",
					"∃f:(num → morphism_triple(set(A), bool)). "+
						"    t = open_overlap_tuple(k, f) ∧ (∀j:num. j ≤ k ⇒ f(j) ∈ open_inclusions(U, 𝒮))",
					BySets(member))
				tuple := a.Conjuncts(
					representation,
					"f represents t",
					"the retained entries of f are inclusions of members")
				source := a.Have(
					"the source of t is the intersection of its member sources",
					"«source»(t) = ⋂«member sources»(f)",
					Simp(
						Fwd(tuple[0]),
						Fwd(cech_complex.OverlapSourceDef),
						Fwd(open_site.OpenOverlapTupleDef),
						Fwd(pairs.Snd)),
					By(nat_order.ZeroLessEq.At(k), pairs.Snd, category.TripleSourceDef))
				members := a.Have(
					"each retained coordinate has a cover member as its source",
					"∀j:num. j ≤ k ⇒ f(j).source ∈ 𝒮",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						below := b.Assume()
						_, inclusion := b.ObtainAs[Set[A]](
							"the coordinate is the inclusion of V",
							"∃V:set(A). f(j) = mk_morphism(V, U, ⊤) ∧ V ∈ 𝒮",
							BySets(below, tuple[1].At(j), open_site.OpenInclusionsDef.At(U, 𝒮)))
						parts := b.Conjuncts(
							inclusion,
							"f(j) is the inclusion of V",
							"V belongs to the cover")
						b.Show(
							"the inclusion has source V",
							Simp(Fwd(parts[0]), Fwd(category.TripleSourceDef)),
							By(parts[1]))
					}))
				sources := a.TermAs[Set[Set[A]]]("«member sources»(f)")
				finite := a.Have(
					"the sources are an image of the finite degree indices",
					"finite(«member sources»(f))",
					BySets(
						num_segment.FiniteBelow.At(k),
						finite_set.FiniteImageExpand.At(
							a.TermAs[Fun[Nat, Set[A]]]("λj:num. f(j).source"), a.TermAs[Set[Nat]]("«degree indices»"))))
				nonempty := a.Have(
					"the family includes the source at coordinate zero",
					"¬(«member sources»(f) = ∅)",
					BySets(nat_order.ZeroLessEq.At(k)))
				inCover := a.Have(
					"the family lies in the cover",
					"«member sources»(f) ⊆ 𝒮",
					BySets(members))
				cover := a.Conjuncts(
					a.Unfolded(good, good_cover.SmoothGoodCoverDef),
					"the members are open",
					"the members cover U",
					"nonempty finite intersections are connected and contractible in a chart")
				openFamily := a.Have(
					"the source family consists of open sets",
					"«member sources»(f) ⊆ M.topology",
					BySets(inCover, cover[0]))
				openMeet := a.Have(
					"the intersection of the finite nonempty family is open",
					"⋂«member sources»(f) ∈ M.topology",
					By(
						finite,
						nonempty,
						openFamily,
						topological_space.IntersOpen.Read(smooth_manifold.SmoothManifoldTopology.Read(manifold)).At(
							sources)))
				a.Show(
					"the overlap is open and is connected whenever nonempty",
					SplitConj(
						Case(
							"openness follows from the source equation",
							By(source, openMeet)),
						Case(
							"a nonempty source is a connected good-cover intersection",
							Derive(func(b *Argument) {
								nonemptySource := b.Assume()
								b.Show(
									"apply the good-cover condition to the member sources",
									By(nonemptySource, source, finite, nonempty, inCover, cover[2].At(sources)))
							}))))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				manifold Fact,
				U *Expr[Set[A]],
				𝒮 *Expr[Set[Set[A]]],
				k *Expr[Nat],
				good, finite Fact,
			) {
				M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
				T := a.TermAs[Set[Set[A]]]("M.topology")
				R := a.TermAs[module_record.RingOps[Real]]("real_ring")
				inv := a.TermAs[Fun[Real, Real]]("real_field_ops.inv")
				S := a.TermAs[Set[openArrow]]("open_inclusions(U, 𝒮)")
				N := a.TermAs[Set[overlapTuple]]("«representatives»")
				W := a.TermAs[Fun[overlapTuple, Set[A]]]("«source»")
				topology := smooth_manifold.SmoothManifoldTopology.Read(manifold)
				asImage := a.Have(
					"the cover is the set of all of its members",
					"{V:set(A) | V ∈ 𝒮} = 𝒮",
					BySets())
				finiteInclusions := a.Have(
					"the inclusions are an image of the finite cover",
					"finite(open_inclusions(U, 𝒮))",
					Simp(Fwd(open_site.OpenInclusionsDef), Fwd(set_image.SimpleImageGen), Fwd(asImage)),
					By(
						finite,
						finite_set.FiniteImage.At(a.TermAs[Fun[Set[A], openArrow]]("λV:set(A). mk_morphism(V, U, ⊤)"), 𝒮)))
				finiteTuples := a.Have(
					"there are finitely many representative overlaps of degree k",
					"finite(«representatives»)",
					By(finiteInclusions, At(finiteRepresentatives, S, k)))
				cover := a.Conjuncts(
					a.Unfolded(good, good_cover.SmoothGoodCoverDef),
					"the members are open",
					"the members cover U",
					"nonempty finite intersections are connected and contractible in a chart")
				open, union := cover[0], cover[1]
				uOpen := a.Have(
					"U is open as a union of open sets",
					"U ∈ M.topology",
					By(Normalized, open, union, topological_space.UnionsOpen.Read(topology).At(𝒮)))
				covers := a.Have(
					"the inclusions form a covering family of the open site",
					"open_inclusions(U, 𝒮) ∈ open_site_coverage(M.topology, U)",
					By(uOpen, open, union, open_site.OpenCoverInclusions.At(T, U, 𝒮)))
				arrows := a.Have(
					"every member inclusion is a morphism into U",
					Statement{
						Binders:    "∀f:morphism_triple(set(A), bool).",
						Hypotheses: []string{"f ∈ open_inclusions(U, 𝒮)"},
						Conclusion: "f ∈ open_site(M.topology).morphisms ∧ f.target = U",
					},
					BySets(a.Simplified(covers, Fwd(open_site.OpenSiteCoverageDef))))
				overlapDecomposition := a.Have(
					"the representative overlaps give a decomposition in degree k",
					"overlap_decomposition(open_site(M.topology), open_inclusions(U, 𝒮), k, «representatives»)",
					By(arrows, topology, open_site.OpenCoverOverlapComponents.At[A, openArrow](T)))
				morphisms := a.Have(
					"the inclusions belong to the site's morphisms",
					"open_inclusions(U, 𝒮) ⊆ open_site(M.topology).morphisms",
					BySets(arrows))
				presheaf := a.Have(
					"the locally constant real sections form a presheaf of modules",
					"module_site_presheaf(real_ring, open_site(M.topology), «realConstants», «constantRestrict»)",
					By(topology, open_site.LocallyConstantRealSheaf.At(T), site.ModuleSheafPresheaf))
				comparison := At(cech_complex.SiteCechComplex, R, a.Term("open_site(M.topology)"),
					a.Term("«realConstants»"), a.Term("«constantRestrict»"), S)
				complex := a.Have(
					"the Čech construction gives a cochain complex",
					"cochain_complex(real_ring, «cech»)",
					By(presheaf, morphisms, comparison))
				cochains := a.Term("complex_module(«cech», k)")
				product := a.Term("«overlap product»")
				coordinates := a.Term("«cochain coordinates»")
				iso := a.Have(
					"the cochains of degree k are isomorphic to the product over the representatives",
					"module_isomorphism(real_ring, "+
						"    complex_module(«cech», k), "+
						"    «overlap product», "+
						"    «cochain coordinates»)",
					By(presheaf, morphisms, overlapDecomposition, comparison))
				geometric := a.Have(
					"the overlap sources are open and connected whenever nonempty",
					Statement{
						Binders: "∀t:prod(num, " +
							"        num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))).",
						Hypotheses: []string{"t ∈ «representatives»"},
						Conclusion: "«source»(t) ∈ M.topology ∧ " +
							"(¬(«source»(t) = ∅) ⇒ connected_in(M.topology, «source»(t)))",
					},
					By(manifold, good, At(overlapSources, M, U, 𝒮, k)))
				finiteProduct := a.Have(
					"the product of sections over the representatives is finite dimensional",
					"finite_dimensional(real_ring, «overlap product»)",
					By(topology, finiteTuples, geometric, At(finiteSections, T, N, W)))
				field := realScalars(a)
				finiteCochains := a.Have(
					"finite dimensionality transfers back to the cochains",
					"finite_dimensional(real_ring, complex_module(«cech», k))",
					By(
						field,
						finiteProduct,
						iso,
						At(module_homomorphism.IsomorphismInverse, R, cochains, product, coordinates),
						At(module_dimension.IsomorphismDim, R, product, inv, cochains,
							a.Term("inverse_on(complex_module(«cech», k).carrier, «cochain coordinates»)"))))
				cocycleSet := a.TermAs[Set[Fun[overlapTuple, Fun[A, Real]]]]("cocycles(«cech», k)")
				coboundarySet := a.TermAs[Set[Fun[overlapTuple, Fun[A, Real]]]]("coboundaries(«cech», k)")
				ambient := a.Have(
					"the degree k cochains form a module",
					"module_on(real_ring, complex_module(«cech», k))",
					By(cochain_complex.CochainModules.Read(complex).At(k)))
				cocycles := a.Have(
					"the cocycles are a submodule of the cochains",
					"submodule(real_ring, complex_module(«cech», k), cocycles(«cech», k))",
					By(cochain_complex.CocyclesSubmodule.Read(complex).At(k)))
				cocycleModule := a.Have(
					"the cocycles form a module under the cochain operations",
					"module_on(real_ring, «cech cocycle module»)",
					By(cocycles, submodule.SubmoduleModuleOn.Read(ambient).At(cocycleSet)))
				finiteCocycles := a.Have(
					"the cocycle submodule inherits finite dimensionality",
					"finite_dimensional(real_ring, «cech cocycle module»)",
					By(
						field,
						finiteCochains,
						cocycles,
						module_dimension.SubmoduleDim.Read(ambient).At(inv, cocycleSet)))
				coboundaries := a.Have(
					"the coboundaries are a submodule of the cocycles",
					"submodule(real_ring, «cech cocycle module», coboundaries(«cech», k))",
					By(cochain_complex.CoboundariesSubmodule.Read(complex).At(k)))
				a.Show(
					"the cochains and the quotient of the cocycles are finite dimensional",
					SplitConj(
						Case(
							"the cochains inherit finite dimensionality from the overlap product",
							By(finiteCochains)),
						Case(
							"the quotient by the coboundaries inherits finite dimensionality from the cocycles",
							Simp(Fwd(cochain_complex.CohomologyModuleDef)),
							By(
								field,
								finiteCocycles,
								coboundaries,
								module_dimension.DimFiniteIffSubAndQuotient.Read(cocycleModule).At(inv, coboundarySet)))))
			})
		}),
	Reading: "Empty covers and empty members are allowed: when 𝒮 is empty the " +
		"decomposition N is empty and the cochain and cohomology modules are zero. Combined " +
		"with GoodCoverDeRhamAcyclic, DeRhamAcyclicCoverLeray and DeRhamSheafTheorem, this " +
		"yields finite-dimensional de Rham cohomology for every manifold admitting a finite " +
		"smooth good cover, in particular every compact smooth manifold.",
})}
