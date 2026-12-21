package linear_independence

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

var IndexedModuleBasisDef = indexedModuleBasisDefThm{family.Define(registry.DefEntry{
	Name: "IndexedModuleBasisDef",
	Key:  "prop_be528a0854b737bf",
	Reading: "Injective indexing preserves the number of basis vectors; replacing " +
		"an indexed family by its image set must not silently drop repeated columns.",
	Deps:  []registry.EntryLike{ModuleBasisDef},
	Const: "indexed_module_basis",
	Type:  "ring_ops(A) → module_ops(A, B) → num → (num → B) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e:(num → B). " +
			"    indexed_module_basis(R, M, n, e) ⇔ " +
			"    injective_on({i:num | i < n}, e) ∧ module_basis(R, M, {e(i) | i:num | i < n})",
	},
})}

// IndexedBasisImage — the vectors of an indexed basis of length n form a
// finite basis of n members, indexed one-to-one: the set is a basis and
// the indexing injective by definition, and the set is the image of the
// n numbers below n under an injective map, so it has n members.
var IndexedBasisImage = indexedBasisImageThm{family.Add(registry.ProofEntry{
	Name: "IndexedBasisImage",
	Key:  "prop_3306e16d03fe04cb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e:(num → B).",
		Hypotheses: []string{
			"indexed_module_basis(R, M, n, e)",
		},
		Conclusion: "finite({e(i) | i:num | i < n}) ∧ " +
			"card({e(i) | i:num | i < n}) = n ∧ " +
			"module_basis(R, M, {e(i) | i:num | i < n}) ∧ " +
			"injective_on({i:num | i < n}, e)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			n *Expr[Nat],
			e *Vec[B, DimN],
			indexed Fact,
		) {
			image := a.Have(
				"the vectors of the basis are the image of the indexing",
				"{e(i):B | i:num | i < n} = image(e, {i:num | i < n})",
				BySets())
			E := a.TermAs[Set[B]]("{e(i):B | i:num | i < n}")
			indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
			a.Show(
				"injective indexing preserves the size of the initial segment",
				By(
					image,
					indexed,
					IndexedModuleBasisDef.At(R, M, n, e),
					num_segment.HasSizeBelowStrict.At(n),
					cardinality.HasSizeImageInj.At(e, indices, n),
					cardinality.HasSizeDef.At(E, n)))
		}),
})}

// IndexedBasisInCarrier — the vectors of an indexed basis lie in the
// module: they form a basis (IndexedBasisImage), which lies in M's carrier.
var IndexedBasisInCarrier = indexedBasisInCarrierThm{family.Add(registry.ProofEntry{
	Name: "IndexedBasisInCarrier",
	Key:  "prop_88157e6224129a1a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e:(num → B). ∀i:num.",
		Hypotheses: []string{
			"indexed_module_basis(R, M, n, e)",
			"i < n",
		},
		Conclusion: "e(i) ∈ M.carrier",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			n *Expr[Nat],
			e *Vec[B, DimN],
			indexed Fact,
		) {
			a.Show(
				"every indexed vector lies in the basis they form, and hence in M",
				BySets(
					indexed,
					IndexedBasisImage.At(R, M, n, e),
					BasisInCarrier.At(R, M, a.TermAs[Set[B]]("{e(k):B | k:num | k < n}"))))
		}),
})}

// FiniteBasisIndexed — a finite basis E is indexed one-to-one by the numbers
// below its size: two finite sets of one size are matched by a bijection
// (cardinality.CardEqBijection), and the enumeration of E it gives is an
// indexed basis of card(E) vectors.
var FiniteBasisIndexed = finiteBasisIndexedThm{family.Add(registry.ProofEntry{
	Name: "FiniteBasisIndexed",
	Key:  "prop_ede77f11aaa8bb13",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀E:set(B).",
		Hypotheses: []string{"finite(E)", "module_basis(R, M, E)"},
		Conclusion: "∃e:(num → B). indexed_module_basis(R, M, card(E), e)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		E *Expr[Set[B]],
		assumptions Fact,
	) {
		I := a.TermAs[Set[Nat]]("{i:num | i < card(E)}")
		count := a.TermAs[Nat]("card(E)")
		e, bijection := a.ObtainAs[Fun[Nat, B]](
			"enumerate the finite basis by its cardinality",
			"∃e:(num → B). "+
				"    (∀i:num. i ∈ {j:num | j < card(E)} ⇒ e(i) ∈ E) ∧ "+
				"    (∀v:B. v ∈ E ⇒ ∃i:num. i ∈ {j:num | j < card(E)} ∧ e(i) = v) ∧ "+
				"    injective_on({i:num | i < card(E)}, e)",
			By(
				num_segment.FiniteBelowStrict.At(count),
				num_segment.CardBelowStrict.At(count),
				assumptions,
				cardinality.CardEqBijection.At(I, E)),
			Named("e"))
		image := a.Have(
			"the indexed comprehension equals the basis set",
			"{e(i):B | i:num | i < card(E)} = E",
			BySets(bijection))
		a.Take(e)
		a.Show(
			"the injective enumeration carries the given basis",
			By(assumptions, bijection, image, IndexedModuleBasisDef.At(R, M, a.TermAs[Nat]("card(E)"), e)))
	}),
})}

// IndependentImageCriterion — a family one-to-one on X has an independent
// image once its combinations over the finite parts of X are tested: a
// finite part V of the image lifts to a finite part T of X, on which e is
// still one-to-one, so a vanishing combination of V reads over T with the
// coefficients taken through e (finite_sum.ModuleSumImage), and the test clears them.
var IndependentImageCriterion = independentImageCriterionThm{family.Add(registry.ProofEntry{
	Name: "IndependentImageCriterion",
	Key:  "prop_2e2ccb5b2a4cd0ad",
	Build: module.ModuleOn.Law(Statement{
		Binders: "∀e:(C → B). ∀X:set(C).",
		Hypotheses: []string{
			"∀x:C. x ∈ X ⇒ e(x) ∈ M.carrier",
			"injective_on(X, e)",
			"∀T:set(C). ∀c:(C → A). " +
				"    finite(T) ∧ " +
				"    T ⊆ X ∧ " +
				"    (∀x:C. x ∈ T ⇒ c(x) ∈ R.carrier) ∧ " +
				"    module_sum(M.add, M.zero, T, λx:C. c(x) • e(x)) = M.zero ⇒ " +
				"    (∀x:C. x ∈ T ⇒ c(x) = R.zero)",
		},
		Conclusion: "module_independent(R, M, image(e, X))",
	},
		func(
			a *Argument,
			moduleOn module.ModuleFact[on.R, on.M],
			e *Arrow[C, B],
			X *Expr[Set[C]],
			hypotheses Fact,
		) {
			given := a.Conjuncts(
				hypotheses,
				"e sends X into M",
				"e is one-to-one on X",
				"over a finite part of X only the zero combination vanishes")
			vectors, oneToOne, clears := given[0], given[1], given[2]
			vanishing := a.Have(
				"a combination of the image of X that vanishes has every coefficient zero",
				Statement{
					Binders: "∀V:set(B). ∀c:(B → A).",
					Hypotheses: []string{
						"finite(V)",
						"V ⊆ image(e, X)",
						"∀v:B. v ∈ V ⇒ c(v) ∈ R.carrier",
						"module_sum(M.add, M.zero, V, λv:B. c(v) • v) = M.zero",
					},
					Conclusion: "∀v:B. v ∈ V ⇒ c(v) = R.zero",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[B]]("V")
					b.FixAs[Fun[B, A]]("c")
					onV := b.Conjuncts(
						b.Assume(),
						"V is finite",
						"V lies in the image of X",
						"c is a scalar on V",
						"the combination vanishes")
					T, lifted := b.ObtainAs[Set[C]](
						"V is the image of a finite part T of X",
						"∃T:set(C). finite(T) ∧ V = image(e, T) ∧ T ⊆ X",
						By(onV[0], onV[1], finite_set.FiniteSubsetImage.At(e, X, V)))
					onT := b.Conjuncts(
						lifted,
						"T is finite",
						"V is the image of T",
						"T lies in X")
					inX := b.Unfolded(onT[2], set_basic.SubsetDef)
					intoV := b.Have(
						"e carries T into V",
						"∀x:C. x ∈ T ⇒ e(x) ∈ V",
						b.ForEach(func(x *Expr[C]) Action {
							return By(Normalized, onT[1], set_image.FunInImage.At(e, T, x))
						}))
					scalarsT := b.Have(
						"so c(e(x)) is a scalar on T",
						"∀x:C. x ∈ T ⇒ c(e(x)) ∈ R.carrier",
						b.ForEach(func(x *Expr[C]) Action {
							return By(intoV.At(x), onV[2].At(e.Apply(x)))
						}))
					terms := b.Have(
						"each c(e(x)) • e(x) lies in M",
						"∀x:C. x ∈ T ⇒ c(e(x)) • e(x) ∈ M.carrier",
						b.ForEach(func(x *Expr[C]) Action {
							return By(inX.At(x), vectors.At(x), scalarsT.At(x), module.SmulIn.Read(moduleOn))
						}))
					reindexed := b.Have(
						"read over T, the combination takes its coefficients through e",
						"module_sum(M.add, M.zero, T, λx:C. c(e(x)) • e(x)) = M.zero",
						By(
							onT[0],
							onT[1],
							oneToOne,
							onT[2],
							terms,
							onV[3],
							functions.InjectiveOnSubset.At(e, T, X),
							finite_sum.ModuleSumImage.Read(module.AddMonoidOn.Read(moduleOn)).At(
								T, e, b.TermAs[Fun[B, B]]("λv:B. c(v) • v"))))
					cleared := b.Have(
						"the test on T clears the coefficients c(e(x))",
						"∀x:C. x ∈ T ⇒ c(e(x)) = R.zero",
						By(onT[0], onT[2], scalarsT, reindexed, clears.At(T, b.TermAs[Fun[C, A]]("λx:C. c(e(x))"))))
					b.Do(onT[1].Rw())
					b.Show(
						"and so c vanishes on V",
						Simp(Fwd(set_image.ForallInImage)),
						By(cleared))
				}))
			a.Show(
				"the image lies in M, and only its zero combination vanishes",
				By(
					vectors,
					set_image.ImageSubsetIff.At(e, X, a.TermAs[Set[B]]("M.carrier")),
					vanishing,
					ModuleIndependentDef))
		}),
})}

// FiniteFamilyIndependence — over a ring with 1 ≠ 0, a family of vectors
// indexed by a finite set X whose only vanishing combination over X is the
// zero one is one-to-one, and its vectors are independent. A combination over
// a part T of X extended by 0 off T is one over X, so the test holds on every
// part of X; two indices x ≠ y with e(x) = e(y) would give the vanishing
// combination 1·e(x) + (−1)·e(y) over {x, y}, and so 1 = 0; and a family
// one-to-one on X passing the test on the finite parts of X has an independent
// image (IndependentImageCriterion).
var FiniteFamilyIndependence = finiteFamilyIndependenceThm{family.Add(registry.ProofEntry{
	Name: "FiniteFamilyIndependence",
	Key:  "prop_32f12ef9890ceded",
	Build: module.ModuleOn.Law(Statement{
		Binders: "∀e:(C → B). ∀X:set(C).",
		Hypotheses: []string{
			"R.one ≠ R.zero",
			"finite(X)",
			"∀x:C. x ∈ X ⇒ e(x) ∈ M.carrier",
			"∀c:(C → A). " +
				"    (∀x:C. x ∈ X ⇒ c(x) ∈ R.carrier) ∧ " +
				"    module_sum(M.add, M.zero, X, λx:C. c(x) • e(x)) = M.zero ⇒ " +
				"    (∀x:C. x ∈ X ⇒ c(x) = R.zero)",
		},
		Conclusion: "injective_on(X, e) ∧ module_independent(R, M, image(e, X))",
	},
		func(
			a *Argument,
			moduleOn module.ModuleFact[on.R, on.M],
			e *Arrow[C, B],
			X *Expr[Set[C]],
			hypotheses Fact,
		) {
			given := a.Conjuncts(
				hypotheses,
				"1 ≠ 0",
				"X is finite",
				"e sends X into M",
				"over X only the zero combination vanishes")
			nontrivial, finite, vectors, clears := given[0], given[1], given[2], given[3]
			ring := module.RingOn.Read(moduleOn)
			monoid := module.AddMonoidOn.Read(moduleOn)
			parts := a.Have(
				"over a finite part of X, too, only the zero combination vanishes",
				Statement{
					Binders: "∀T:set(C). ∀c:(C → A).",
					Hypotheses: []string{
						"finite(T)",
						"T ⊆ X",
						"∀x:C. x ∈ T ⇒ c(x) ∈ R.carrier",
						"module_sum(M.add, M.zero, T, λx:C. c(x) • e(x)) = M.zero",
					},
					Conclusion: "∀x:C. x ∈ T ⇒ c(x) = R.zero",
				},
				Derive(func(b *Argument) {
					T := b.FixAs[Set[C]]("T")
					b.FixAs[Fun[C, A]]("c")
					onT := b.Conjuncts(
						b.Assume(),
						"T is finite",
						"T lies in X",
						"c is a scalar on T",
						"the combination over T vanishes")
					extension := b.TermAs[Fun[C, A]]("λx:C. COND(x ∈ T, c(x), R.zero)")
					term := b.TermAs[Fun[C, B]]("λx:C. COND(x ∈ T, c(x), R.zero) • e(x)")
					extended := b.Have(
						"c extended by 0 off T is a scalar on X",
						"∀x:C. x ∈ X ⇒ COND(x ∈ T, c(x), R.zero) ∈ R.carrier",
						By(onT[2], comm_ring.ZeroIn.Read(ring)))
					terms := b.Have(
						"the terms of its combination lie in M",
						"∀x:C. x ∈ X ⇒ COND(x ∈ T, c(x), R.zero) • e(x) ∈ M.carrier",
						By(extended, vectors, module.SmulIn.Read(moduleOn)))
					outside := b.Have(
						"and vanish off T",
						"∀x:C. x ∈ X ∧ x ∉ T ⇒ COND(x ∈ T, c(x), R.zero) • e(x) = M.zero",
						By(vectors, module.ZeroSmul.Read(moduleOn)))
					vanishes := b.Have(
						"so its combination over X is the one over T, which vanishes",
						"module_sum(M.add, M.zero, X, λx:C. COND(x ∈ T, c(x), R.zero) • e(x)) = M.zero",
						By(
							finite,
							onT[1],
							terms,
							outside,
							onT[3],
							finite_sum.ModuleSumSupport.Read(monoid).At(X, T, term),
							finite_sum.ModuleSumCongruence.At(
								b.TermAs[Op[B]]("M.add"),
								b.TermAs[B]("M.zero"),
								T,
								term,
								b.TermAs[Fun[C, B]]("λx:C. c(x) • e(x)"))))
					b.Show(
						"the test on X clears the extended coefficients, which are c on T",
						BySets(clears.At(extension), extended, vanishes, onT[1]))
				}))
			injective := a.Have(
				"e is one-to-one on X",
				"injective_on(X, e)",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[C]("x")
					y := b.FixAs[C]("y")
					pair := b.Conjuncts(
						b.Assume(),
						"x lies in X",
						"y lies in X",
						"e(x) = e(y)")
					distinct := b.SupposeNot()
					single := b.TermAs[Set[C]]("{y}")
					signs := b.TermAs[Fun[C, B]]("λz:C. COND(z = x, R.one, -R.one) • e(z)")
					combination := b.Have(
						"the combination over {x, y} with coefficients 1 at x and −1 at y is 1·e(x) + (−1)·e(y)",
						"module_sum(M.add, M.zero, {x, y}, λz:C. COND(z = x, R.one, -R.one) • e(z)) = "+
							"R.one • e(x) + -R.one • e(y)",
						BySets(
							distinct,
							pair[0],
							pair[1],
							vectors,
							module.SmulIn.Read(moduleOn),
							comm_ring.OneIn.Read(ring),
							comm_ring.NegIn.Read(ring),
							finite_set.FiniteSing.At(y),
							finite_sum.ModuleSumInsert.Read(monoid).At(single, x, signs),
							finite_sum.ModuleSumSingle.Read(monoid).At(single, y, signs)))
					vanishes := b.Have(
						"which vanishes, e(x) and e(y) being equal",
						"R.one • e(x) + -R.one • e(y) = M.zero",
						ByChase(Depth(0), moduleOn, pair[2], vectors.At(x), pair[0]))
					b.Show(
						"so the test on {x, y} gives 1 = 0",
						BySets(
							parts.At(b.TermAs[Set[C]]("{x, y}"), b.TermAs[Fun[C, A]]("λz:C. COND(z = x, R.one, -R.one)")),
							combination,
							vanishes,
							pair[0],
							pair[1],
							nontrivial,
							comm_ring.OneIn.Read(ring),
							comm_ring.NegIn.Read(ring),
							finite_set.FiniteSing.At(y),
							finite_set.FiniteInsert.At(x, single)))
				}))
			a.Show(
				"one-to-one, and the test on the finite parts of X gives an independent image",
				By(vectors, parts, injective, IndependentImageCriterion.Read(moduleOn).At(e, X)))
		}),
})}

// IndexedBasisTransport — an isomorphism of modules carries an indexed basis
// to an indexed basis: f ∘ e is one-to-one below n, since e is and f is
// one-to-one on M, where the vectors of e lie; and its values are the image
// under f of the basis of M, a basis of the image of f, which is N.
var IndexedBasisTransport = indexedBasisTransportThm{family.Add(registry.ProofEntry{
	Name: "IndexedBasisTransport",
	Key:  "prop_80a2bfba4732f39d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, C). " +
			"∀f:(B → C). " +
			"∀n:num. " +
			"∀e:(num → B).",
		Hypotheses: []string{
			"module_isomorphism(R, M, N, f)",
			"indexed_module_basis(R, M, n, e)",
		},
		Conclusion: "indexed_module_basis(R, N, n, f ∘ e)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, C]],
		f *Arrow[B, C],
		n *Expr[Nat],
		e *Arrow[Nat, B],
		iso, basis Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef),
			"f is linear",
			"f is one-to-one on M",
			"f maps M onto N")
		hom, injective, onto := parts[0], parts[1], parts[2]
		vectors := a.TermAs[Set[B]]("{e(i) | i:num | i < n}")
		transported := a.Have(
			"f carries the vectors of e to a basis of its image, which is N",
			"module_basis(R, N, image(f, {e(i) | i:num | i < n}))",
			By(
				onto,
				injective,
				basis,
				hom,
				IndexedBasisImage.At(R, M, n, e),
				InjectiveImageBasis.At(R, M, N, f, vectors),
				module_record.RestrictModuleCarrier.At(N)))
		images := a.Have(
			"that image is the set of values of f ∘ e below n",
			"image(f, {e(i) | i:num | i < n}) = {f(e(i)) | i:num | i < n}",
			BySets())
		a.Show(
			"f ∘ e is one-to-one below n, and its values form a basis of N",
			Simp(Fwd(IndexedModuleBasisDef)),
			SplitConj(
				Case(
					"f ∘ e is one-to-one below n: e is, and f is one-to-one on M, where the vectors of e lie",
					By(
						injective,
						basis,
						IndexedBasisImage.At(R, M, n, e),
						functions.InjectiveOnCompose.At(
							f, e, a.TermAs[Set[Nat]]("{i:num | i < n}"), a.TermAs[Set[B]]("M.carrier")),
						At(IndexedBasisInCarrier, R, M, n, e))),
				Case(
					"its values are the image of the vectors of e, a basis of N",
					Simp(Fwd(functions.ComposeApply)),
					By(images, transported))))
	}),
})}
