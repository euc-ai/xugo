package indexed_functions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedFunctionsDef — Functions are normalized outside the active index carrier.
var IndexedFunctionsDef = indexedFunctionsDefThm{family.Define(registry.DefEntry{
	Name:  "IndexedFunctionsDef",
	Key:   "prop_5e7d8d1025c78be0",
	Const: "indexed_functions",
	Type:  "set(I) → (I → A) → (I → set(A)) → set(I → A)",
	Equations: []string{
		"∀J:set(I). ∀z:(I → A). ∀X:(I → set(A)). " +
			"    indexed_functions(J, z, X) = " +
			"    {f:I → A | (∀i:I. i ∈ J ⇒ f(i) ∈ X(i)) ∧ (∀i:I. i ∉ J ⇒ f(i) = z(i))}",
	},
	Reading: "Functions are normalized outside the active index carrier.",
})}

// FiniteCoordinateDependenceDef — One fixed finite set of active coordinates determines the output on the source carrier.
var FiniteCoordinateDependenceDef = finiteCoordinateDependenceDefThm{family.Define(registry.DefEntry{
	Name:  "FiniteCoordinateDependenceDef",
	Key:   "prop_2a568918828bfc2d",
	Const: "finite_coordinate_dependence",
	Type:  "set(I) → set(I → A) → ((I → A) → B) → bool",
	Equations: []string{
		"∀J:set(I). ∀C:set(I → A). ∀f:((I → A) → B). " +
			"    finite_coordinate_dependence(J, C, f) ⇔ " +
			"    ∃K:set(I). " +
			"        finite(K) ∧ " +
			"        K ⊆ J ∧ " +
			"        (∀x y:(I → A). x ∈ C ∧ y ∈ C ∧ (∀i:I. i ∈ K ⇒ x(i) = y(i)) ⇒ f(x) = f(y))",
	},
	Reading: "The finite support may depend on f and C, but is fixed for every pair of inputs " +
		"in C. No restriction is imposed on values outside C, and no topology or algebra is assumed.",
})}

// IndexedFunctionsCoordinate — an indexed function sends each active
// coordinate into its factor: this is the first clause of the
// definition, read at one index.
var IndexedFunctionsCoordinate = indexedFunctionsCoordinateThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsCoordinate",
	Key:  "prop_430d2028efc3fa4f",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). ∀z:(I → A). ∀X:(I → set(A)). ∀i:I. ∀f:(I → A).",
		Hypotheses: []string{
			"f ∈ indexed_functions(J, z, X)",
			"i ∈ J",
		},
		Conclusion: "f(i) ∈ X(i)",
	}, func(
		a *Argument,
		J *Expr[Set[I]],
		z *Arrow[I, A],
		X *Arrow[I, Set[A]],
		i *Expr[I],
		f *Arrow[I, A],
		given Fact,
	) {
		a.Show(
			"an active coordinate of an indexed function lies in its factor",
			BySets(given, IndexedFunctionsDef.At(J, z, X)))
	}),
})}

// IndexedFunctionsInactive — an indexed function takes the prescribed value
// at each inactive coordinate: this is the second clause of the definition,
// read at one index.
var IndexedFunctionsInactive = indexedFunctionsInactiveThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsInactive",
	Key:  "prop_184d17709e4b699e",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). ∀z:(I → A). ∀X:(I → set(A)). ∀i:I. ∀f:(I → A).",
		Hypotheses: []string{
			"f ∈ indexed_functions(J, z, X)",
			"i ∉ J",
		},
		Conclusion: "f(i) = z(i)",
	}, func(
		a *Argument,
		J *Expr[Set[I]],
		z *Arrow[I, A],
		X *Arrow[I, Set[A]],
		i *Expr[I],
		f *Arrow[I, A],
		given, inactive Fact,
	) {
		a.Show(
			"an inactive coordinate of an indexed function holds the prescribed value",
			BySets(given, inactive, IndexedFunctionsDef.At(J, z, X)))
	}),
})}

// IndexedFunctionsExtensional — two indexed functions over the same
// carriers are equal once they agree on the active indices: off the
// index set both take the prescribed value.
var IndexedFunctionsExtensional = indexedFunctionsExtensionalThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsExtensional",
	Key:  "prop_cc0d8040a66a32f",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). ∀z:(I → A). ∀X:(I → set(A)). ∀f g:(I → A).",
		Hypotheses: []string{
			"f ∈ indexed_functions(J, z, X)",
			"g ∈ indexed_functions(J, z, X)",
			"∀i:I. i ∈ J ⇒ f(i) = g(i)",
		},
		Conclusion: "f = g",
	}, func(
		a *Argument,
		J *Expr[Set[I]],
		z *Arrow[I, A],
		X *Arrow[I, Set[A]],
		f, g *Arrow[I, A],
		given Fact,
	) {
		a.Show(
			"active coordinates agree by hypothesis and inactive coordinates both equal z",
			Funext(),
			StripQuant(),
			BySets(given, IndexedFunctionsDef.At(J, z, X)))
	}),
})}

// IndexedFunctionsCongruence — the indexed functions depend on the
// factors only at the active indices: factors that agree there give the
// same set, since the off-index condition does not read them.
var IndexedFunctionsCongruence = indexedFunctionsCongruenceThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsCongruence",
	Key:  "prop_aa301669578e2d54",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). ∀z:(I → A). ∀X Y:(I → set(A)).",
		Hypotheses: []string{
			"∀i:I. i ∈ J ⇒ X(i) = Y(i)",
		},
		Conclusion: "indexed_functions(J, z, X) = indexed_functions(J, z, Y)",
	}, func(a *Argument, J *Expr[Set[I]], z *Arrow[I, A], X, Y *Arrow[I, Set[A]], equal Fact) {
		a.Do(Unfold(IndexedFunctionsDef), Simp(Fwd(set_basic.Extension)))
		a.FixAs[Fun[I, A]]("f")
		a.Iff()
		a.Forward(
			"an indexed function over X is one over Y",
			func(b *Argument, source Fact) {
				b.Show(
					"the active coordinate conditions transfer to Y",
					BySets(equal, source))
			})
		a.Backward(
			"an indexed function over Y is one over X",
			func(b *Argument, target Fact) {
				b.Show(
					"the active coordinate conditions transfer to X",
					BySets(equal, target))
			})
	}),
})}

// IndexedFunctionsChangedCoordinates — when the prescribed value at each
// active index lies in its factor, a function is an indexed function
// exactly when it departs from the prescribed values only at active
// indices, and there within the factor.
var IndexedFunctionsChangedCoordinates = indexedFunctionsChangedCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsChangedCoordinates",
	Key:  "prop_6a7ded2b142b9a6e",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). ∀z:(I → A). ∀X:(I → set(A)). ∀f:(I → A).",
		Hypotheses: []string{
			"∀i:I. i ∈ J ⇒ z(i) ∈ X(i)",
		},
		Conclusion: "f ∈ indexed_functions(J, z, X) ⇔ (∀i:I. f(i) ≠ z(i) ⇒ i ∈ J ∧ f(i) ∈ X(i))",
	}, func(
		a *Argument,
		J *Expr[Set[I]],
		z *Arrow[I, A],
		X *Arrow[I, Set[A]],
		f *Arrow[I, A],
		admissible Fact,
	) {
		a.Show(
			"an unchanged active coordinate takes the admissible prescribed value",
			BySets(admissible, IndexedFunctionsDef.At(J, z, X)))
	}),
})}

// IndexedFunctionsSingletonFactors — the active indices may be enlarged by
// indices whose factor holds the prescribed value alone: at such an index
// an indexed function over the larger set has only that value to take,
// which is what the smaller set prescribes there.
var IndexedFunctionsSingletonFactors = indexedFunctionsSingletonFactorsThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsSingletonFactors",
	Key:  "prop_4716f1c860cc2963",
	Build: family.Theorem(Statement{
		Binders: "∀J K:set(I). ∀z:(I → A). ∀X:(I → set(A)).",
		Hypotheses: []string{
			"J ⊆ K",
			"∀i:I. i ∈ K ∧ i ∉ J ⇒ X(i) = {z(i)}",
		},
		Conclusion: "indexed_functions(J, z, X) = indexed_functions(K, z, X)",
	}, func(
		a *Argument,
		J, K *Expr[Set[I]],
		z *Arrow[I, A],
		X *Arrow[I, Set[A]],
		larger, singletons Fact,
	) {
		a.Do(Unfold(IndexedFunctionsDef), Simp(Fwd(set_basic.Extension)))
		a.FixAs[Fun[I, A]]("f")
		a.Iff()
		a.Forward(
			"over J: on K outside J the value is z, the one value its factor admits",
			func(b *Argument, overJ Fact) {
				b.Show(
					"f lies over K",
					BySets(larger, singletons, overJ))
			})
		a.Backward(
			"over K: on K outside J the factor admits z alone, so the value is z",
			func(b *Argument, overK Fact) {
				b.Show(
					"f lies over J",
					BySets(larger, singletons, overK))
			})
	}),
})}

// OverrideIndexedFunctions — restricting v to J with the prescribed values z
// off J gives an indexed function: on J it is v, in the factors by
// hypothesis; off J it is z.
var OverrideIndexedFunctions = overrideIndexedFunctionsThm{family.Add(registry.ProofEntry{
	Name: "OverrideIndexedFunctions",
	Key:  "prop_d22a3c6f5a78bcc4",
	Build: family.Theorem(Statement{
		Binders:    "∀J:set(I). ∀v z:(I → A). ∀X:(I → set(A)).",
		Hypotheses: []string{"∀i:I. i ∈ J ⇒ v(i) ∈ X(i)"},
		Conclusion: "override_on(J, v, z) ∈ indexed_functions(J, z, X)",
	}, func(
		a *Argument,
		J *Expr[Set[I]],
		v, z *Arrow[I, A],
		X *Arrow[I, Set[A]],
		values Fact,
	) {
		a.Show(
			"on J the override is v, in the factors, and off J it is z",
			BySets(values, functions.OverrideOnDef.At(J, v, z), IndexedFunctionsDef.At(J, z, X)))
	}),
})}

// IndexedFunctionsEmpty — with no active index every value is prescribed,
// so the prescribed function is the one indexed function.
var IndexedFunctionsEmpty = indexedFunctionsEmptyThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsEmpty",
	Key:  "prop_7af4a8d11a2dc455",
	Build: family.Theorem(
		"∀z:(I → A). ∀X:(I → set(A)). indexed_functions(∅, z, X) = {z}",
		func(a *Argument, z *Arrow[I, A], X *Arrow[I, Set[A]]) {
			a.Show(
				"a function over no index takes the prescribed value everywhere, so it is z",
				BySets(IndexedFunctionsDef.At(a.TermAs[Set[I]]("∅"), z, X)))
		}),
})}

// IndexedFunctionsInsert — the indexed functions over insert(a, K) are the
// functions over K with a value of X(a) laid at a. A function f over
// insert(a, K) is laid from its own value f(a), which lies in X(a), over its
// restriction to K, the function that is f on K and z off it. Conversely, a
// value of X(a) laid at a over a function over K takes its value in X(a)
// at a, and agrees with the function over K at every other index. The index
// a need not be new to K: when it is not, laying only changes a value
// within its factor.
var IndexedFunctionsInsert = indexedFunctionsInsertThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsInsert",
	Key:  "prop_4d8b7761ccd70019",
	Build: family.Theorem(
		"∀K:set(I). ∀a:I. ∀z:(I → A). ∀X:(I → set(A)). "+
			"    indexed_functions(insert(a, K), z, X) = "+
			"    {λi:I. COND(i = a, v, g(i)) | v:A, g:(I → A) | v ∈ X(a) ∧ g ∈ indexed_functions(K, z, X)}",
		func(arg *Argument, K *Expr[Set[I]], a *Expr[I], z *Arrow[I, A], X *Arrow[I, Set[A]]) {
			arg.Do(Simp(Fwd(set_basic.Extension)))
			f := arg.FixAs[Fun[I, A]]("f")
			arg.Iff()
			arg.Forward(
				"a function over insert(a, K) is its value at a laid over its restriction to K",
				func(b *Argument, member Fact) {
					values := b.Unfolded(member, IndexedFunctionsDef)
					r := b.TermAs[Fun[I, A]]("override_on(K, f, z)")
					restricted := b.Have(
						"the restriction of f to K lies over K, f lying in the factors on K",
						"override_on(K, f, z) ∈ indexed_functions(K, z, X)",
						BySets(values, OverrideIndexedFunctions.At(K, f, z, X)))
					laid := b.Have(
						"f is a value of X(a) laid at a over a function over K",
						"∃v:A. ∃g:(I → A). v ∈ X(a) ∧ g ∈ indexed_functions(K, z, X) ∧ f = (λi:I. COND(i = a, v, g(i)))",
						Derive(func(c *Argument) {
							c.Take(c.Term("f(a)"))
							c.Take(r)
							c.Do(SplitConj(
								Case(
									"f(a) lies in X(a), a being an index of insert(a, K), and the restriction lies over K",
									BySets(restricted, values)),
								Case(
									"at a both sides are f(a), on K both are f, and off insert(a, K) both are z",
									Funext(),
									BySets(functions.OverrideOnDef.At(K, f, z), values))))
						}))
					b.Show(
						"so f is one of the laid functions",
						By(laid))
				})
			arg.Backward(
				"a value of X(a) laid at a over a function over K is a function over insert(a, K)",
				func(b *Argument, member Fact) {
					_, _, laid := b.Unpack2(member, "v", "g")
					parts := b.Conjuncts(
						laid,
						"v lies in X(a)",
						"g is a function over K",
						"f is v laid at a over g")
					b.Show(
						"at a it is v, in X(a); at the other indices of K it is g, "+
							"in the factors; off insert(a, K) it is g, which is z there",
						parts[2].Rw(),
						Simp(Fwd(IndexedFunctionsDef)),
						BySets(parts[0], parts[1], IndexedFunctionsDef.At(K, z, X)))
				})
		}),
})}

// IndexedFunctionsFinite — a finite product of finite factors is finite:
// over a finite set of active indices whose factors are finite there are
// finitely many indexed functions. By induction on the active indices.
// With none, z is the only indexed function. A new index x adds the factor
// X(x): the functions over insert(x, t) are the values of X(x) laid at x
// over the functions over t, finitely many choices of each.
var IndexedFunctionsFinite = indexedFunctionsFiniteThm{family.Add(registry.ProofEntry{
	Name: "IndexedFunctionsFinite",
	Reading: "finite(J) is load-bearing: an infinite J with two-point factors " +
		"gives uncountably many maps. An empty factor on J makes the set empty.",
	Key: "prop_b0805b3594c93f78",
	Build: family.Theorem(Statement{
		Binders:    "∀J:set(I). ∀z:(I → A). ∀X:(I → set(A)).",
		Hypotheses: []string{"finite(J)", "∀i:I. i ∈ J ⇒ finite(X(i))"},
		Conclusion: "finite(indexed_functions(J, z, X))",
	}, func(
		a *Argument,
		J *Expr[Set[I]],
		z *Arrow[I, A],
		X *Arrow[I, Set[A]],
		finiteJ, finiteFactors Fact,
	) {
		a.Show(
			"by induction on the finite set of active indices, each of whose factors is finite",
			ByInduction(finite_set.FiniteInductFreshOn, finiteJ, finiteFactors,
				Case(
					"with no active index z is the one indexed function, and a singleton is finite",
					By(Normalized, IndexedFunctionsEmpty.At(z, X), finite_set.FiniteSing.At(z))),
				Case(
					"a new index x adds its finite factor to the finitely many functions over t",
					Derive(func(b *Argument) {
						x := b.FixAs[I]("x")
						t := b.FixAs[Set[I]]("t")
						carried := b.Conjuncts(
							b.Assume(),
							"the functions over t are finitely many",
							"x is new to t",
							"t is finite",
							"the factor X(x) is finite",
							"every factor over t is finite")
						b.Show(
							"the functions over insert(x, t) are the values of X(x) laid "+
								"at x over the functions over t, finitely many choices of each",
							By(
								carried[0],
								carried[3],
								At(IndexedFunctionsInsert, t, x, z, X),
								finite_set.FiniteProductDependent.At(
									b.TermAs[Fun2[A, Fun[I, A], Fun[I, A]]]("λv:A. λg:(I → A). λi:I. COND(i = x, v, g(i))"),
									b.TermAs[Set[A]]("X(x)"),
									b.TermAs[Fun2[A, Fun[I, A], Bool]]("λv:A. indexed_functions(t, z, X)"))))
					}))))
	}),
})}

// SplicedWord — splicing two words of the same labels along a set S, reading the first word on S and
// the second off it, gives a word of those labels.
var SplicedWord = splicedWordThm{family.Add(registry.ProofEntry{
	Name: "SplicedWord",
	Key:  "prop_629597f55b60ded",
	Build: family.Theorem(Statement{
		Binders: "∀J S:set(B). ∀L:(B → set(num → num)). ∀x y:(B → num → num).",
		Hypotheses: []string{
			"x ∈ «words»(J, L)",
			"y ∈ «words»(J, L)",
		},
		Conclusion: "«splice»(S, x, y) ∈ «words»(J, L)",
		Abbrev: Abbrev{
			{Name: "words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λt:B. λk:num. 0, L)"},
			{Name: "splice", Text: "λS:set(B). λx y:(B → num → num). λt:B. COND(t ∈ S, x(t), y(t))"},
		},
	}, func(
		a *Argument,
		J, S *Expr[Set[B]],
		L *Arrow2[B, Fun[Nat, Nat], Bool],
		x, y *Arrow2[B, Nat, Nat],
		first, second Fact,
	) {
		a.Show(
			"at each site the splice takes the label of x or the label of y",
			first.Simp(Fwd(IndexedFunctionsDef)),
			second.Simp(Fwd(IndexedFunctionsDef)),
			Simp(Fwd(IndexedFunctionsDef)),
			BySets(first, second))
	}),
})}

// WordCount counts the words of length card(S) over a finite alphabet L, the functions from S into L held
// at one letter off S: there are card(L)^card(S) of them, the function space from S into L read through the
// definition of the indexed functions.
var WordCount = wordCountThm{family.Add(registry.ProofEntry{
	Name: "WordCount",
	Key:  "prop_61641d0eac86acd4",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀L:set(B). ∀d:B.",
		Hypotheses: []string{
			"finite(S)",
			"finite(L)",
		},
		Conclusion: "finite(indexed_functions(S, λi:A. d, λi:A. L)) ∧ " +
			"card(indexed_functions(S, λi:A. d, λi:A. L)) = card(L) ^ card(S)",
	},
		func(a *Argument, S *Expr[Set[A]], L *Expr[Set[B]], d *Expr[B], finiteS, finiteL Fact) {
			a.Show(
				"the words are the functions from S into L that take the letter d off S",
				Simp(Fwd(IndexedFunctionsDef)),
				By(finiteS, finiteL, cardinality.FiniteFunspace.At(S, L, d), cardinality.CardFunspace.At(S, L, d)),
			)
		}),
})}
