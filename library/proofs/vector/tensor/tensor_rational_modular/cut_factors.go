package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

// CutJoinBijection: joining a word on U with a word on S ∖ U — the first read on U, the second off it — maps the
// pairs of such words one-to-one onto the words on S, and restricting a word to the two sides of the cut undoes
// the join.
var CutJoinBijection = cutJoinBijectionThm{family.Add(registry.ProofEntry{
	Name: "CutJoinBijection",
	Key:  "prop_3cf97c74fb6ad2ad",
	Build: family.Theorem(Statement{
		Binders: "∀S U:set(B). ∀z:A. ∀L:(B → A → bool).",
		Hypotheses: []string{
			"U ⊆ S",
		},
		Conclusion: "injective_on(«wordPairs», «join») ∧ " +
			"image(«join», «wordPairs») = indexed_functions(S, λi:B. z, L)",
		Abbrev: Abbrev{
			{Name: "wordPairs", Text: "set_cross(indexed_functions(U, λi:B. z, L), " +
				"    indexed_functions(S ∖ U, λi:B. z, L))"},
			{Name: "join", Text: "λp:prod(B → A, B → A). λi:B. COND(i ∈ U, fst(p, i), snd(p, i))"},
		},
	},
		func(a *Argument, S, U *Expr[Set[B]], z *Expr[A], L *Arrow2[B, A, Bool], UInS Fact) {
			I, IDef := a.LetAs[Set[Fun[B, A]]]("I", "indexed_functions(U, λi:B. z, L)")
			J, JDef := a.LetAs[Set[Fun[B, A]]]("J", "indexed_functions(S ∖ U, λi:B. z, L)")
			_, XDef := a.LetAs[Set[Fun[B, A]]]("X", "indexed_functions(S, λi:B. z, L)")
			_, jDef := a.LetAs[Fun[Prod[Fun[B, A], Fun[B, A]], Fun[B, A]]](
				"j", "λp:prod(B → A, B → A). λi:B. COND(i ∈ U, fst(p, i), snd(p, i))")
			complementInS := a.Have(
				"the complement of the cut lies in S",
				"S ∖ U ⊆ S",
				BySets(),
			)
			restrictionsUndo := a.Have(
				"restricting the join of a pair to the two sides of the cut gives the pair back",
				Statement{
					Binders: "∀x:prod(B → A, B → A).",
					Hypotheses: []string{
						"x ∈ set_cross(I, J)",
					},
					Conclusion: "(normalize_on(U, z, j(x)), normalize_on(S ∖ U, z, j(x))) = x",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Prod[Fun[B, A], Fun[B, A]]]("x")
					inPairs := b.Assume()
					sides := b.Have(
						"its components are a word on U and a word on S ∖ U",
						"fst(x) ∈ I ∧ snd(x) ∈ J",
						By(inPairs, set_product.InCrossProjections.At(I, J, x)),
					)
					b.Do(Simp(Fwd(jDef)))
					b.Show(
						"each restriction of the join is the component read on that side",
						By(
							IDef,
							JDef,
							sides,
							CutJoinRestrictions.At(S, U, z, L, b.TermAs[Fun[B, A]]("fst(x)"), b.TermAs[Fun[B, A]]("snd(x)")),
							pairs.PairEta),
					)
				}),
			)
			oneToOne := a.Have(
				"the join is one-to-one, the two restrictions its left inverse",
				"injective_on(set_cross(I, J), j)",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(functions.InjectiveOnLeftInverse)))
					b.Take(b.TermAs[Fun[Fun[B, A], Prod[Fun[B, A], Fun[B, A]]]](
						"λv:(B → A). (normalize_on(U, z, v), normalize_on(S ∖ U, z, v))"))
					b.Show(
						"the restrictions undo the join",
						By(restrictionsUndo),
					)
				}),
			)
			joinsAreWords := a.Have(
				"the join of a word on U and a word on S ∖ U is a word on S",
				"∀x:prod(B → A, B → A). x ∈ set_cross(I, J) ⇒ j(x) ∈ X",
				Derive(func(b *Argument) {
					x := b.FixAs[Prod[Fun[B, A], Fun[B, A]]]("x")
					inPairs := b.Assume()
					sides := b.Have(
						"its components are a word on U and a word on S ∖ U",
						"fst(x) ∈ I ∧ snd(x) ∈ J",
						By(inPairs, set_product.InCrossProjections.At(I, J, x)),
					)
					b.Do(Simp(Fwd(jDef)))
					b.Show(
						"their join is a word on S",
						By(
							IDef,
							JDef,
							XDef,
							UInS,
							sides,
							CutJoin.At(S, U, z, L, b.TermAs[Fun[B, A]]("fst(x)"), b.TermAs[Fun[B, A]]("snd(x)"))),
					)
				}),
			)
			wordsAreJoins := a.Have(
				"every word on S is the join of its two restrictions",
				"∀x:(B → A). x ∈ X ⇒ x ∈ image(j, set_cross(I, J))",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[B, A]]("x")
					inX := b.Assume()
					onCut := b.Have(
						"its restriction to U is a word on U",
						"normalize_on(U, z, x) ∈ I",
						By(Normalized, inX, XDef, IDef, UInS, CutRestriction.At(S, U, z, L, x)),
					)
					offCut := b.Have(
						"its restriction off U is a word on S ∖ U",
						"normalize_on(S ∖ U, z, x) ∈ J",
						By(
							Normalized,
							inX,
							XDef,
							JDef,
							complementInS,
							CutRestriction.At(S, b.TermAs[Set[B]]("S ∖ U"), z, L, x)),
					)
					restrictionPair := b.Have(
						"so the two restrictions form a pair of side words",
						"(normalize_on(U, z, x), normalize_on(S ∖ U, z, x)) ∈ set_cross(I, J)",
						By(
							onCut,
							offCut,
							set_product.InCross.At(
								I,
								J,
								b.TermAs[Fun[B, A]]("normalize_on(U, z, x)"),
								b.TermAs[Fun[B, A]]("normalize_on(S ∖ U, z, x)"))),
					)
					rejoined := b.Have(
						"and their join is x",
						"j((normalize_on(U, z, x), normalize_on(S ∖ U, z, x))) = x",
						Simp(Fwd(jDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						By(Normalized, inX, UInS, XDef, CutRecombine.At(S, U, z, L, x)),
					)
					b.Do(Simp(Fwd(set_basic.InImage)))
					b.Take(b.TermAs[Prod[Fun[B, A], Fun[B, A]]]("(normalize_on(U, z, x), normalize_on(S ∖ U, z, x))"))
					b.Show(
						"x is the image of its restrictions",
						By(rejoined, restrictionPair),
					)
				}),
			)
			onto := a.Have(
				"so the join maps the pairs onto the words on S",
				"image(j, set_cross(I, J)) = X",
				BySets(Normalized, joinsAreWords, wordsAreJoins),
			)
			a.Show(
				"the join is a bijection of the pairs onto the words on S",
				By(oneToOne, onto),
			)
		}),
})}

// ModularTermCutFactors: a modular term of a tensor that splits across the cut U into r separated terms splits
// there into r separated terms too — the sum over the indices of T is reindexed by the pairs of side words, the
// product of the local maps splits along the cut, and each separated coefficient contracts on its own side.
var ModularTermCutFactors = modularTermCutFactorsThm{family.Add(registry.ProofEntry{
	Name: "ModularTermCutFactors",
	Key:  "prop_6a84345aaa4ed505",
	Build: family.Sections(Statement{
		Binders: "∀S U:set(B). " +
			"∀T:site_tensor(complex, B). " +
			"∀r:num. " +
			"∀L:(B → (num → num) → (num → num) → complex).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, T)",
			"U ⊆ S",
			"modular_cut(S, U, T, r)",
		},
		Conclusion: "∃A B:(num → (B → num → num) → complex). ∀x:(B → num → num). " +
			"    modular_term(S, T, L, x) = " +
			"    module_sum(complex_add, " +
			"        &0, " +
			"        {i:num | i < r}, " +
			"        λi:num. A(i, normalize_on(U, λk:num. 0, x)) * B(i, normalize_on(S ∖ U, λk:num. 0, x)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			complexRing := comm_ring.RingOn.Read(complex_field.CommRingOn)
			// Contracting a sum of separated terms against a product weight gives, term by term, the product of
			// the two one-sided contractions.
			contractSeparated := ctx.Lemma(Statement{
				Binders: "∀I:set(A). " +
					"∀J:set(B). " +
					"∀K:set(D). " +
					"∀a:(D → A → complex). " +
					"∀b:(D → B → complex). " +
					"∀l:(A → complex). " +
					"∀r:(B → complex).",
				Hypotheses: []string{
					"finite(I)",
					"finite(J)",
					"finite(K)",
				},
				Conclusion: "module_sum(complex_add, " +
					"    &0, " +
					"    set_cross(I, J), " +
					"    λp:prod(A, B). " +
					"        module_sum(complex_add, &0, K, λk:D. a(k, fst(p)) * b(k, snd(p))) * " +
					"        (l(fst(p)) * r(snd(p)))) = " +
					"module_sum(complex_add, " +
					"    &0, " +
					"    K, " +
					"    λk:D. " +
					"        module_sum(complex_add, &0, I, λi:A. a(k, i) * l(i)) * " +
					"        module_sum(complex_add, &0, J, λj:B. b(k, j) * r(j)))",
			},
				func(
					arg *Argument,
					I *Expr[Set[A]],
					J *Expr[Set[B]],
					K *Expr[Set[D]],
					a *Arrow2[D, A, Complex],
					b *Arrow2[D, B, Complex],
					l *Arrow[A, Complex],
					r *Arrow[B, Complex],
					finiteI, finiteJ, finiteK Fact,
				) {
					weightDistributes := arg.Have(
						"the weight of a pair distributes over the sum of separated terms",
						Statement{
							Binders: "∀p:prod(A, B).",
							Hypotheses: []string{
								"p ∈ set_cross(I, J)",
							},
							Conclusion: "(λp:prod(A, B). " +
								"    module_sum(complex_add, &0, K, λk:D. a(k, fst(p)) * b(k, snd(p))) * " +
								"    (l(fst(p)) * r(snd(p))))(p) = " +
								"(λp:prod(A, B). " +
								"    module_sum(complex_add, " +
								"        &0, " +
								"        K, " +
								"        λk:D. a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p)))))(p)",
						},
						Derive(func(c *Argument) {
							c.FixAs[Prod[A, B]]("p")
							c.Assume()
							c.Show(
								"a factor on the right distributes over a finite sum",
								By(
									finiteK,
									ring.RightDistribSumOn.Read(complexRing).AsFact().At(
										K,
										c.TermAs[Complex]("l(fst(p)) * r(snd(p))"),
										c.TermAs[Fun[D, Complex]]("λk:D. a(k, fst(p)) * b(k, snd(p))")),
									set_basic.InUniv),
							)
						}),
					)
					distributed := arg.Have(
						"so the contraction is the sum over pairs of the distributed sums",
						"module_sum(complex_add, "+
							"    &0, "+
							"    set_cross(I, J), "+
							"    λp:prod(A, B). "+
							"        module_sum(complex_add, &0, K, λk:D. a(k, fst(p)) * b(k, snd(p))) * "+
							"        (l(fst(p)) * r(snd(p)))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    set_cross(I, J), "+
							"    λp:prod(A, B). "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            K, "+
							"            λk:D. a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p)))))",
						By(
							weightDistributes,
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Prod[A, B]]()).At(
								arg.TermAs[Op[Complex]]("complex_add"),
								arg.TermAs[Complex]("complex_of_real(&0)"),
								arg.TermAs[Set[Prod[A, B]]]("set_cross(I, J)"),
								arg.TermAs[Fun[Prod[A, B], Complex]](
									"λp:prod(A, B). "+
										"    module_sum(complex_add, &0, K, λk:D. a(k, fst(p)) * b(k, snd(p))) * (l(fst(p)) * r(snd(p)))"),
								arg.TermAs[Fun[Prod[A, B], Complex]](
									"λp:prod(A, B). "+
										"    module_sum(complex_add, "+
										"        &0, "+
										"        K, "+
										"        λk:D. a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p))))"))),
					)
					finitePairs := arg.Have(
						"the pairs form a finite set",
						"finite(set_cross(I, J))",
						By(finiteI, finiteJ, finite_set.FiniteProduct.At(I, J)),
					)
					exchanged := arg.Have(
						"exchange the sum over pairs with the sum over terms",
						"module_sum(complex_add, "+
							"    &0, "+
							"    set_cross(I, J), "+
							"    λp:prod(A, B). "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            K, "+
							"            λk:D. a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p))))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    K, "+
							"    λk:D. "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            set_cross(I, J), "+
							"            λp:prod(A, B). a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p)))))",
						BySets(
							Normalized,
							finiteK,
							finitePairs,
							At(
								finite_sum.ModuleSumSwap.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
								arg.TermAs[Set[Prod[A, B]]]("set_cross(I, J)"),
								K,
								arg.TermAs[Fun2[Prod[A, B], D, Complex]](
									"λp:prod(A, B). λk:D. a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p)))"))),
					)
					regroup := arg.Have(
						"each product regroups by side",
						"∀p:prod(A, B). ∀k:D. "+
							"    a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p))) = "+
							"    a(k, fst(p)) * l(fst(p)) * (b(k, snd(p)) * r(snd(p)))",
						Derive(func(c *Argument) {
							c.FixAs[Prod[A, B]]("p")
							c.FixAs[D]("k")
							c.Show(
								"interchange the middle factors",
								By(comm_monoid.Interchange.Read(comm_ring.MulMonoid.Read(complex_field.CommRing))),
							)
						}),
					)
					factorsPerTerm := arg.Have(
						"for each term the sum over pairs is the product of the two side sums",
						Statement{
							Binders: "∀k:D.",
							Hypotheses: []string{
								"k ∈ K",
							},
							Conclusion: "(λk:D. " +
								"    module_sum(complex_add, " +
								"        &0, " +
								"        set_cross(I, J), " +
								"        λp:prod(A, B). a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p)))))(k) = " +
								"(λk:D. " +
								"    module_sum(complex_add, &0, I, λi:A. a(k, i) * l(i)) * " +
								"    module_sum(complex_add, &0, J, λj:B. b(k, j) * r(j)))(k)",
						},
						Derive(func(c *Argument) {
							c.FixAs[D]("k")
							c.Assume()
							regrouped := c.Have(
								"regroup each summand by side",
								"module_sum(complex_add, "+
									"    &0, "+
									"    set_cross(I, J), "+
									"    λp:prod(A, B). a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p)))) = "+
									"module_sum(complex_add, "+
									"    &0, "+
									"    set_cross(I, J), "+
									"    λp:prod(A, B). a(k, fst(p)) * l(fst(p)) * (b(k, snd(p)) * r(snd(p))))",
								By(
									regroup,
									finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Prod[A, B]]()).At(
										c.TermAs[Op[Complex]]("complex_add"),
										c.TermAs[Complex]("complex_of_real(&0)"),
										c.TermAs[Set[Prod[A, B]]]("set_cross(I, J)"),
										c.TermAs[Fun[Prod[A, B], Complex]](
											"λp:prod(A, B). a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p)))"),
										c.TermAs[Fun[Prod[A, B], Complex]](
											"λp:prod(A, B). a(k, fst(p)) * l(fst(p)) * (b(k, snd(p)) * r(snd(p)))"))),
							)
							product := c.Have(
								"the product of the two side sums is the sum over pairs",
								"module_sum(complex_add, &0, I, λi:A. a(k, i) * l(i)) * "+
									"module_sum(complex_add, &0, J, λj:B. b(k, j) * r(j)) = "+
									"module_sum(complex_add, "+
									"    &0, "+
									"    set_cross(I, J), "+
									"    λp:prod(A, B). a(k, fst(p)) * l(fst(p)) * (b(k, snd(p)) * r(snd(p))))",
								By(
									finiteI,
									finiteJ,
									complex_field.SumTimesSum.At(
										I,
										J,
										c.TermAs[Fun[A, Complex]]("λi:A. a(k, i) * l(i)"),
										c.TermAs[Fun[B, Complex]]("λj:B. b(k, j) * r(j)"))),
							)
							c.Show(
								"chain the two equations",
								By(product, regrouped),
							)
						}),
					)
					factored := arg.Have(
						"so the sum over terms of the sums over pairs is the sum of the products of side sums",
						"module_sum(complex_add, "+
							"    &0, "+
							"    K, "+
							"    λk:D. "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            set_cross(I, J), "+
							"            λp:prod(A, B). a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p))))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    K, "+
							"    λk:D. "+
							"        module_sum(complex_add, &0, I, λi:A. a(k, i) * l(i)) * "+
							"        module_sum(complex_add, &0, J, λj:B. b(k, j) * r(j)))",
						By(
							factorsPerTerm,
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[D]()).At(
								arg.TermAs[Op[Complex]]("complex_add"),
								arg.TermAs[Complex]("complex_of_real(&0)"),
								K,
								arg.TermAs[Fun[D, Complex]](
									"λk:D. "+
										"    module_sum(complex_add, "+
										"        &0, "+
										"        set_cross(I, J), "+
										"        λp:prod(A, B). a(k, fst(p)) * b(k, snd(p)) * (l(fst(p)) * r(snd(p))))"),
								arg.TermAs[Fun[D, Complex]](
									"λk:D. "+
										"    module_sum(complex_add, &0, I, λi:A. a(k, i) * l(i)) * "+
										"    module_sum(complex_add, &0, J, λj:B. b(k, j) * r(j))"))),
					)
					arg.Show(
						"chain the distribution, the exchange and the factorization",
						By(factored, distributed, exchanged),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					S, U *Expr[Set[B]],
					T *Expr[SiteTensor[Complex, B]],
					r *Expr[Nat],
					L *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]],
					onT, UInS, cutT Fact,
				) {
					tensorLeftFactor, tensorRightFactor, coefficientSplits :=
						a.Unpack2As[Fun2[Nat, Fun2[B, Nat, Nat], Complex], Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
							a.Simplified(cutT, Fwd(ModularCutDef)),
							"tensorLeftFactor",
							"tensorRightFactor",
						)
					finiteS := a.Have(
						"the sites of T are finitely many",
						"finite(S)",
						By(onT, site_tensor.OnFinite.At(a.TermAs[RingOps[Complex]]("field_ring(modular_base)"), S, T)),
					)
					labelsFinite := a.Have(
						"T has finitely many labels at each site",
						"∀s:B. finite(T.labels(s))",
						By(
							onT,
							At(
								site_tensor.OnLabelsFinite.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
								a.Term("field_ring(modular_base)"),
								S,
								T)),
					)
					sidesFinite := a.Have(
						"both sides of the cut are finite",
						"finite(U) ∧ finite(S ∖ U)",
						By(finiteS, UInS, finite_set.FiniteSubset, finite_set.FiniteDiff),
					)
					I, IDef := a.LetAs[Set[Fun2[B, Nat, Nat]]]("I", "indexed_functions(U, λs:B. λk:num. 0, T.labels)")
					J, JDef := a.LetAs[Set[Fun2[B, Nat, Nat]]](
						"J", "indexed_functions(S ∖ U, λs:B. λk:num. 0, T.labels)")
					_, WDef := a.LetAs[Set[Fun2[B, Nat, Nat]]]("W", "modular_indices(S, T)")
					j, jDef := a.LetAs[Fun[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]], Fun2[B, Nat, Nat]]](
						"j", "λp:prod(B → num → num, B → num → num). λi:B. COND(i ∈ U, fst(p, i), snd(p, i))")
					finiteI := a.Have(
						"there are finitely many words on U",
						"finite(I)",
						By(
							Normalized,
							IDef,
							sidesFinite,
							labelsFinite,
							indexed_functions.IndexedFunctionsFinite.At(
								U,
								a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0"),
								a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels"))),
					)
					finiteJ := a.Have(
						"and finitely many words on S ∖ U",
						"finite(J)",
						By(
							Normalized,
							JDef,
							sidesFinite,
							labelsFinite,
							indexed_functions.IndexedFunctionsFinite.At(
								a.TermAs[Set[B]]("S ∖ U"),
								a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0"),
								a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels"))),
					)
					finitePairs := a.Have(
						"so finitely many pairs of side words",
						"finite(set_cross(I, J))",
						By(finiteI, finiteJ, finite_set.FiniteProduct.At(I, J)),
					)
					a.Take(a.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
						"λi:num. λx:(B → num → num). " +
							"    module_sum(complex_add, " +
							"        &0, " +
							"        I, " +
							"        λw:(B → num → num). " +
							"            tensorLeftFactor(i, w) * " +
							"            (λw:(B → num → num). module_sum(complex_mul, &1, U, λj:B. L(j, x(j), w(j))))(w))"))
					a.Take(a.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
						"λi:num. λx:(B → num → num). " +
							"    module_sum(complex_add, " +
							"        &0, " +
							"        J, " +
							"        λw:(B → num → num). " +
							"            tensorRightFactor(i, w) * " +
							"            (λw:(B → num → num). module_sum(complex_mul, &1, S ∖ U, λj:B. L(j, x(j), w(j))))(w))"))
					x := a.FixAs[Fun2[B, Nat, Nat]]("x")
					joinBijective := a.Have(
						"joining side words lists the indices of T once each",
						"injective_on(set_cross(I, J), j) ∧ image(j, set_cross(I, J)) = W",
						Simp(Fwd(WDef), Fwd(tensor_local_price.ModularIndicesDef)),
						By(
							UInS,
							IDef,
							JDef,
							jDef,
							CutJoinBijection.At(
								S,
								U,
								a.TermAs[Fun[Nat, Nat]]("λk:num. 0"),
								a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels"))),
					)
					join := a.Conjuncts(
						joinBijective,
						"the join is one-to-one on the pairs",
						"and onto the indices of T")
					termExpanded := a.Have(
						"the modular term is the sum over the indices of T",
						"modular_term(S, T, L, x) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    W, "+
							"    λy:(B → num → num). T.coeff(y) * module_sum(complex_mul, &1, S, λi:B. L(i, x(i), y(i))))",
						By(WDef, ModularTermDef.At(S, T, L, x)),
					)
					reindexed := a.Have(
						"reindex it by the pairs of side words",
						"module_sum(complex_add, "+
							"    &0, "+
							"    W, "+
							"    λy:(B → num → num). T.coeff(y) * module_sum(complex_mul, &1, S, λi:B. L(i, x(i), y(i)))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    set_cross(I, J), "+
							"    λp:prod(B → num → num, B → num → num). "+
							"        (λy:(B → num → num). "+
							"            T.coeff(y) * module_sum(complex_mul, &1, S, λi:B. L(i, x(i), y(i))))(j(p)))",
						BySets(
							Normalized,
							finitePairs,
							join[0],
							join[1],
							At(
								finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
								a.TermAs[Set[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]]]]("set_cross(I, J)"),
								j,
								a.TermAs[Fun[Fun2[B, Nat, Nat], Complex]](
									"λy:(B → num → num). T.coeff(y) * module_sum(complex_mul, &1, S, λi:B. L(i, x(i), y(i)))"))),
					)
					productSplits := a.Have(
						"the product of the local maps at a join splits along the cut",
						"∀p:prod(B → num → num, B → num → num). "+
							"    module_sum(complex_mul, &1, S, λi:B. L(i, x(i), j(p, i))) = "+
							"    module_sum(complex_mul, &1, U, λi:B. L(i, normalize_on(U, λk:num. 0, x, i), fst(p, i))) * "+
							"    module_sum(complex_mul, "+
							"        &1, "+
							"        S ∖ U, "+
							"        λi:B. L(i, normalize_on(S ∖ U, λk:num. 0, x, i), snd(p, i)))",
						Derive(func(b *Argument) {
							b.FixAs[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]]]("p")
							b.Do(Simp(Fwd(jDef)))
							b.Show(
								"split the product over S into the products over U and S ∖ U",
								By(
									finiteS,
									UInS,
									CutProductSplit.At(
										S,
										U,
										b.TermAs[Fun[Nat, Nat]]("λk:num. 0"),
										L,
										x,
										b.TermAs[Fun2[B, Nat, Nat]]("fst(p)"),
										b.TermAs[Fun2[B, Nat, Nat]]("snd(p)"))),
							)
						}),
					)
					joinCoefficient := a.Have(
						"the coefficient of T at a join is its sum of r separated terms at the two side words",
						Statement{
							Binders: "∀p:prod(B → num → num, B → num → num).",
							Hypotheses: []string{
								"p ∈ set_cross(I, J)",
							},
							Conclusion: "T.coeff(j(p)) = " +
								"module_sum(complex_add, " +
								"    &0, " +
								"    {i:num | i < r}, " +
								"    λi:num. tensorLeftFactor(i, fst(p)) * tensorRightFactor(i, snd(p)))",
						},
						Derive(func(b *Argument) {
							p := b.FixAs[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]]]("p")
							inPairs := b.Assume()
							sides := b.Have(
								"its components are a word on U and a word on S ∖ U",
								"fst(p) ∈ I ∧ snd(p) ∈ J",
								By(inPairs, set_product.InCrossProjections.At(I, J, p)),
							)
							joined := b.Have(
								"the join is an index of T",
								"j(p) ∈ W",
								BySets(Normalized, inPairs, join[1], set_basic.InImage),
							)
							separated := b.Have(
								"so its coefficient is the sum of r separated terms at its two restrictions",
								"T.coeff(j(p)) = "+
									"module_sum(complex_add, "+
									"    &0, "+
									"    {i:num | i < r}, "+
									"    λi:num. "+
									"        tensorLeftFactor(i, λj₀:B. COND(j₀ ∈ U, j(p, j₀), λk:num. 0)) * "+
									"        tensorRightFactor(i, λj₀:B. COND(j₀ ∈ U, λk:num. 0, j(p, j₀))))",
								By(joined, WDef, coefficientSplits.At(b.TermAs[Fun2[B, Nat, Nat]]("j(p)"))),
							)
							restrictions := b.Conjuncts(
								b.Have(
									"the restrictions of the join are its components",
									"normalize_on(U, λk:num. 0, j(p)) = fst(p) ∧ normalize_on(S ∖ U, λk:num. 0, j(p)) = snd(p)",
									Simp(Fwd(jDef)),
									By(
										IDef,
										JDef,
										sides,
										CutJoinRestrictions.At(
											S,
											U,
											b.TermAs[Fun[Nat, Nat]]("λk:num. 0"),
											b.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels"),
											b.TermAs[Fun2[B, Nat, Nat]]("fst(p)"),
											b.TermAs[Fun2[B, Nat, Nat]]("snd(p)"))),
								),
								"the restriction to U is the first component",
								"the restriction off U is the second")
							joinWord := b.Have(
								"the join is a word on S",
								"j(p) ∈ indexed_functions(S, λs:B. λk:num. 0, T.labels)",
								BySets(Normalized, joined, WDef, tensor_local_price.ModularIndicesDef.At(S, T)),
							)
							offU := b.Have(
								"padding the join over U leaves the second component",
								"(λi:B. COND(i ∈ U, λk:num. 0, j(p, i))) = snd(p)",
								By(
									joinWord,
									restrictions[1],
									CutComplement.At(
										S,
										U,
										b.TermAs[Fun[Nat, Nat]]("λk:num. 0"),
										b.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels"),
										b.TermAs[Fun2[B, Nat, Nat]]("j(p)"))),
							)
							onU := b.Have(
								"padding it off U leaves the first",
								"(λi:B. COND(i ∈ U, j(p, i), λk:num. 0)) = fst(p)",
								By(
									restrictions[0],
									functions.NormalizeOnDef.At(
										U,
										b.TermAs[Fun[Nat, Nat]]("λk:num. 0"),
										b.TermAs[Fun2[B, Nat, Nat]]("j(p)"))),
							)
							b.Show(
								"read the separated terms at the two components",
								Simp(Fwd(separated), Fwd(onU), Fwd(offU)),
								Basic(),
							)
						}),
					)
					summandsSplit := a.Have(
						"each summand is the separated coefficient times the two side products",
						Statement{
							Binders: "∀p:prod(B → num → num, B → num → num).",
							Hypotheses: []string{
								"p ∈ set_cross(I, J)",
							},
							Conclusion: "(λp:prod(B → num → num, B → num → num). " +
								"    T.coeff(j(p)) * module_sum(complex_mul, &1, S, λi:B. L(i, x(i), j(p, i))))(p) = " +
								"(λp:prod(B → num → num, B → num → num). " +
								"    module_sum(complex_add, " +
								"        &0, " +
								"        {i:num | i < r}, " +
								"        λi:num. tensorLeftFactor(i, fst(p)) * tensorRightFactor(i, snd(p))) * " +
								"    (module_sum(complex_mul, &1, U, λi:B. L(i, normalize_on(U, λk:num. 0, x, i), fst(p, i))) * " +
								"        module_sum(complex_mul, " +
								"            &1, " +
								"            S ∖ U, " +
								"            λi:B. L(i, normalize_on(S ∖ U, λk:num. 0, x, i), snd(p, i)))))(p)",
						},
						Derive(func(b *Argument) {
							p := b.FixAs[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]]]("p")
							inPairs := b.Assume()
							b.Show(
								"by the coefficient at the join and the split of the product",
								By(inPairs, joinCoefficient.At(p), productSplits.At(p)),
							)
						}),
					)
					separatedSum := a.Have(
						"so the reindexed sum is the sum over pairs of separated coefficients times side products",
						"module_sum(complex_add, "+
							"    &0, "+
							"    set_cross(I, J), "+
							"    λp:prod(B → num → num, B → num → num). "+
							"        T.coeff(j(p)) * module_sum(complex_mul, &1, S, λi:B. L(i, x(i), j(p, i)))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    set_cross(I, J), "+
							"    λp:prod(B → num → num, B → num → num). "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            {i:num | i < r}, "+
							"            λi:num. tensorLeftFactor(i, fst(p)) * tensorRightFactor(i, snd(p))) * "+
							"        (module_sum(complex_mul, "+
							"                &1, "+
							"                U, "+
							"                λi:B. L(i, normalize_on(U, λk:num. 0, x, i), fst(p, i))) * "+
							"            module_sum(complex_mul, "+
							"                &1, "+
							"                S ∖ U, "+
							"                λi:B. L(i, normalize_on(S ∖ U, λk:num. 0, x, i), snd(p, i)))))",
						By(
							summandsSplit,
							finite_sum.ModuleSumCongruence.Inst(
								TypeBinder.BindB[Complex](), TypeBinder.BindD[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]]]()).At(
								a.TermAs[Op[Complex]]("complex_add"),
								a.TermAs[Complex]("complex_of_real(&0)"),
								a.TermAs[Set[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]]]]("set_cross(I, J)"),
								a.TermAs[Fun[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]], Complex]](
									"λp:prod(B → num → num, B → num → num). "+
										"    T.coeff(j(p)) * module_sum(complex_mul, &1, S, λi:B. L(i, x(i), j(p, i)))"),
								a.TermAs[Fun[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]], Complex]](
									"λp:prod(B → num → num, B → num → num). "+
										"    module_sum(complex_add, "+
										"        &0, "+
										"        {i:num | i < r}, "+
										"        λi:num. tensorLeftFactor(i, fst(p)) * tensorRightFactor(i, snd(p))) * "+
										"    (module_sum(complex_mul, &1, U, λi:B. L(i, normalize_on(U, λk:num. 0, x, i), fst(p, i))) * "+
										"        module_sum(complex_mul, "+
										"            &1, "+
										"            S ∖ U, "+
										"            λi:B. L(i, normalize_on(S ∖ U, λk:num. 0, x, i), snd(p, i))))"))),
					)
					finiteTerms := a.Have(
						"the term indices are finitely many",
						"finite({i:num | i < r})",
						By(At(num_segment.FiniteBelowStrict, r)),
					)
					contracted := a.Have(
						"each separated term contracts on its own side",
						"module_sum(complex_add, "+
							"    &0, "+
							"    set_cross(I, J), "+
							"    λp:prod(B → num → num, B → num → num). "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            {i:num | i < r}, "+
							"            λi:num. tensorLeftFactor(i, fst(p)) * tensorRightFactor(i, snd(p))) * "+
							"        (module_sum(complex_mul, "+
							"                &1, "+
							"                U, "+
							"                λs:B. L(s, normalize_on(U, λk:num. 0, x, s), fst(p, s))) * "+
							"            module_sum(complex_mul, "+
							"                &1, "+
							"                S ∖ U, "+
							"                λs:B. L(s, normalize_on(S ∖ U, λk:num. 0, x, s), snd(p, s))))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < r}, "+
							"    λk:num. "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            I, "+
							"            λi:(B → num → num). "+
							"                tensorLeftFactor(k, i) * "+
							"                module_sum(complex_mul, "+
							"                    &1, "+
							"                    U, "+
							"                    λs:B. L(s, normalize_on(U, λk:num. 0, x, s), i(s)))) * "+
							"        module_sum(complex_add, "+
							"            &0, "+
							"            J, "+
							"            λj:(B → num → num). "+
							"                tensorRightFactor(k, j) * "+
							"                module_sum(complex_mul, "+
							"                    &1, "+
							"                    S ∖ U, "+
							"                    λs:B. L(s, normalize_on(S ∖ U, λk:num. 0, x, s), j(s)))))",
						By(
							finiteI,
							finiteJ,
							finiteTerms,
							At(
								ctx.AtTypeVars(
									contractSeparated,
									TypeBinder.BindA[Fun2[B, Nat, Nat]](),
									TypeBinder.BindB[Fun2[B, Nat, Nat]](),
									TypeBinder.BindD[Nat]()),
								I,
								J,
								a.TermAs[Set[Nat]]("{i:num | i < r}"),
								tensorLeftFactor,
								tensorRightFactor,
								a.TermAs[Fun[Fun2[B, Nat, Nat], Complex]](
									"λw:(B → num → num). "+
										"    module_sum(complex_mul, &1, U, λs:B. L(s, normalize_on(U, λk:num. 0, x, s), w(s)))"),
								a.TermAs[Fun[Fun2[B, Nat, Nat], Complex]](
									"λw:(B → num → num). "+
										"    module_sum(complex_mul, &1, S ∖ U, λs:B. L(s, normalize_on(S ∖ U, λk:num. 0, x, s), w(s)))"))),
					)
					a.Show(
						"chain the expansion, the reindexing, the split and the contraction",
						By(termExpanded, reindexed, separatedSum, contracted),
					)
				})
		}),
})}

// MixtureCutFactors: a weighted sum of m modular terms of a tensor that splits across the cut U into r
// separated terms splits there into the m · r terms indexed by the pairs of a copy and a term — each modular
// term factors on its own, and its weight joins its left factor.
var MixtureCutFactors = mixtureCutFactorsThm{family.Add(registry.ProofEntry{
	Name: "MixtureCutFactors",
	Key:  "prop_4ef9ae78753f68c5",
	Build: family.Theorem(Statement{
		Binders: "∀S U:set(B). " +
			"∀T:site_tensor(complex, B). " +
			"∀m r:num. " +
			"∀a:(num → complex). " +
			"∀L:(num → B → (num → num) → (num → num) → complex).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, T)",
			"U ⊆ S",
			"modular_cut(S, U, T, r)",
		},
		Conclusion: "∃A B:(prod(num, num) → (B → num → num) → complex). ∀x:(B → num → num). " +
			"    module_sum(complex_add, &0, {i:num | i < m}, λi:num. a(i) * modular_term(S, T, L(i), x)) = " +
			"    module_sum(complex_add, " +
			"        &0, " +
			"        set_cross({i:num | i < m}, {i:num | i < r}), " +
			"        λp:prod(num, num). " +
			"            A(p, normalize_on(U, λk:num. 0, x)) * B(p, normalize_on(S ∖ U, λk:num. 0, x)))",
	},
		func(
			arg *Argument,
			S, U *Expr[Set[B]],
			T *Expr[SiteTensor[Complex, B]],
			m, r *Expr[Nat],
			a *Arrow[Nat, Complex],
			L *Expr[Fun[Nat, Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]]],
			onT, UInS, cutT Fact,
		) {
			complexRing := comm_ring.RingOn.Read(complex_field.CommRingOn)
			eachFactors := arg.Have(
				"each modular term of the mixture splits across the cut into r separated terms",
				"∀i:num. "+
					"∃p:prod(num → (B → num → num) → complex, num → (B → num → num) → complex). "+
					"∀x:(B → num → num). "+
					"    modular_term(S, T, L(i), x) = "+
					"    module_sum(complex_add, "+
					"        &0, "+
					"        {i:num | i < r}, "+
					"        λk:num. "+
					"            fst(p, k, normalize_on(U, λk:num. 0, x)) * "+
					"            snd(p, k, normalize_on(S ∖ U, λk:num. 0, x)))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					_, _, factors := b.Obtain2(
						"the factors of the i-th modular term",
						"∃F G:(num → (B → num → num) → complex). ∀x:(B → num → num). "+
							"    modular_term(S, T, L(i), x) = "+
							"    module_sum(complex_add, "+
							"        &0, "+
							"        {i:num | i < r}, "+
							"        λk:num. F(k, normalize_on(U, λk:num. 0, x)) * G(k, normalize_on(S ∖ U, λk:num. 0, x)))",
						By(
							UInS,
							onT,
							cutT,
							ModularTermCutFactors.At(
								S, U, T, r, b.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]]("L(i)"))),
						Named("F", "G"),
					)
					b.Take(b.TermAs[Prod[Fun2[Nat, Fun2[B, Nat, Nat], Complex], Fun2[Nat, Fun2[B, Nat, Nat], Complex]]](
						"(F, G)"))
					b.Show(
						"the pair of them",
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
						By(factors),
					)
				}),
			)
			_, chosen := arg.Obtain(
				"choose the factors of all the copies at once",
				"∃p:(num → prod(num → (B → num → num) → complex, num → (B → num → num) → complex)). "+
					"∀i:num. "+
					"∀x:(B → num → num). "+
					"    modular_term(S, T, L(i), x) = "+
					"    module_sum(complex_add, "+
					"        &0, "+
					"        {i:num | i < r}, "+
					"        λk:num. "+
					"            fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
					"            snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x)))",
				By(eachFactors),
				Named("p"),
			)
			arg.Take(arg.TermAs[Fun2[Prod[Nat, Nat], Fun2[B, Nat, Nat], Complex]](
				"λq:prod(num, num). λu:(B → num → num). a(fst(q)) * fst(p(fst(q)), snd(q), u)"))
			arg.Take(arg.TermAs[Fun2[Prod[Nat, Nat], Fun2[B, Nat, Nat], Complex]](
				"λq:prod(num, num). λv:(B → num → num). snd(p(fst(q)), snd(q), v)"))
			x := arg.FixAs[Fun2[B, Nat, Nat]]("x")
			finiteCopies := arg.Have(
				"the copies are finitely many",
				"finite({i:num | i < m})",
				By(At(num_segment.FiniteBelowStrict, m)),
			)
			finiteTerms := arg.Have(
				"and so are the terms",
				"finite({i:num | i < r})",
				By(At(num_segment.FiniteBelowStrict, r)),
			)
			weightedCopy := arg.Have(
				"a weighted copy is the sum of its r separated terms, the weight joining the left factor",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ {i:num | i < m}",
					},
					Conclusion: "(λi:num. a(i) * modular_term(S, T, L(i), x))(i) = " +
						"(λi:num. " +
						"    module_sum(complex_add, " +
						"        &0, " +
						"        {i:num | i < r}, " +
						"        λk:num. " +
						"            a(i) * " +
						"            fst(p(i), k, normalize_on(U, λk:num. 0, x)) * " +
						"            snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x))))(i)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Assume()
					copyTerms := b.Have(
						"the i-th modular term is its sum of separated terms",
						"modular_term(S, T, L(i), x) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < r}, "+
							"    λk:num. "+
							"        fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
							"        snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x)))",
						By(chosen.At(i, x)),
					)
					weighted := b.Have(
						"the weight distributes over that sum",
						"a(i) * "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < r}, "+
							"    λk:num. "+
							"        fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
							"        snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < r}, "+
							"    λk:num. "+
							"        a(i) * "+
							"        (fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
							"            snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x))))",
						By(
							finiteTerms,
							ring.LeftDistribSumOn.Read(complexRing).AsFact().At(
								b.TermAs[Set[Nat]]("{i:num | i < r}"),
								b.TermAs[Complex]("a(i)"),
								b.TermAs[Fun[Nat, Complex]](
									"λk:num. "+
										"    fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
										"    snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x))")),
							set_basic.InUniv),
					)
					leftWeighted := b.Have(
						"the weight joins the left factor of each term",
						Statement{
							Binders: "∀k:num.",
							Hypotheses: []string{
								"k ∈ {i:num | i < r}",
							},
							Conclusion: "(λk:num. " +
								"    a(i) * " +
								"    (fst(p(i), k, normalize_on(U, λk:num. 0, x)) * " +
								"        snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x))))(k) = " +
								"(λk:num. " +
								"    a(i) * " +
								"    fst(p(i), k, normalize_on(U, λk:num. 0, x)) * " +
								"    snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x)))(k)",
						},
						By(comm_monoid.Assoc.Read(comm_ring.MulMonoid.Read(complex_field.CommRing))),
					)
					regrouped := b.Have(
						"so the weighted sum regroups term by term",
						"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < r}, "+
							"    λk:num. "+
							"        a(i) * "+
							"        (fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
							"            snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x)))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < r}, "+
							"    λk:num. "+
							"        a(i) * "+
							"        fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
							"        snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x)))",
						By(
							leftWeighted,
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()).At(
								b.TermAs[Op[Complex]]("complex_add"),
								b.TermAs[Complex]("complex_of_real(&0)"),
								b.TermAs[Set[Nat]]("{i:num | i < r}"),
								b.TermAs[Fun[Nat, Complex]](
									"λk:num. "+
										"    a(i) * "+
										"    (fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
										"        snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x)))"),
								b.TermAs[Fun[Nat, Complex]](
									"λk:num. "+
										"    a(i) * "+
										"    fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
										"    snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x))"))),
					)
					b.Show(
						"chain the expansion, the distribution and the regrouping",
						By(weighted, copyTerms, regrouped),
					)
				}),
			)
			mixture := arg.Have(
				"so the mixture is a double sum over copies and terms",
				"module_sum(complex_add, &0, {i:num | i < m}, λi:num. a(i) * modular_term(S, T, L(i), x)) = "+
					"module_sum(complex_add, "+
					"    &0, "+
					"    {i:num | i < m}, "+
					"    λi:num. "+
					"        module_sum(complex_add, "+
					"            &0, "+
					"            {i:num | i < r}, "+
					"            λk:num. "+
					"                a(i) * "+
					"                fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
					"                snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x))))",
				By(
					weightedCopy,
					finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()).At(
						arg.TermAs[Op[Complex]]("complex_add"),
						arg.TermAs[Complex]("complex_of_real(&0)"),
						arg.TermAs[Set[Nat]]("{i:num | i < m}"),
						arg.TermAs[Fun[Nat, Complex]]("λi:num. a(i) * modular_term(S, T, L(i), x)"),
						arg.TermAs[Fun[Nat, Complex]](
							"λi:num. "+
								"    module_sum(complex_add, "+
								"        &0, "+
								"        {i:num | i < r}, "+
								"        λk:num. "+
								"            a(i) * "+
								"            fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
								"            snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x)))"))),
			)
			arg.Show(
				"the double sum is the sum over the pairs of a copy and a term",
				BySets(
					Normalized,
					finiteCopies,
					finiteTerms,
					mixture,
					At(
						finite_sum.ModuleSumCross.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
						arg.TermAs[Set[Nat]]("{i:num | i < m}"),
						arg.TermAs[Set[Nat]]("{i:num | i < r}"),
						arg.TermAs[Fun2[Nat, Nat, Complex]](
							"λi:num. λk:num. "+
								"    a(i) * "+
								"    fst(p(i), k, normalize_on(U, λk:num. 0, x)) * "+
								"    snd(p(i), k, normalize_on(S ∖ U, λk:num. 0, x))"))),
			)
		}),
})}
