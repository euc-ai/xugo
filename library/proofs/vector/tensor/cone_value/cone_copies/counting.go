// counting.go — counting over the assignments of a product of two contexts and of N copies of a
// context: a sum over the assignments of a product of a weight of the first part times a weight of
// the second is the product of the two sums; an assignment of N + 1 copies is an assignment of N
// copies followed by one of the context; so a sum over the assignments of N copies of a product of
// weights of the N parts is the product of the N sums, the assignments of N copies number the N-th
// power of those of the context, and those with every part in a prescribed set number the product
// of the sizes of those sets.
//
// The assignments of a context counted from its alphabets: with finite nonempty alphabets their
// number is the product of the sizes of the alphabets.

package cone_copies

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeProductAssignmentsSum — over the assignments of the product of C and D,
// finitely many when C and D have finitely many, the sum of a weight of the
// first part times a weight of the second part is the sum of the first weight
// over the assignments of C times the sum of the second over those of D: the
// two parts map the assignments of the product one to one onto the pairs of an
// assignment of C and one of D, the join of a pair being the inverse.
var ConeProductAssignmentsSum = coneProductAssignmentsSumThm{family.Add(registry.ProofEntry{
	Name: "ConeProductAssignmentsSum",
	Key:  "prop_5e20cc044c20b209",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀C D:cone_context(A). ∀φ ψ:((num → num) → real).",
		Hypotheses: []string{
			"finite(cone_assignments(C))",
			"finite(cone_assignments(D))",
		},
		Conclusion: "finite(cone_assignments(cone_product(K, C, D))) ∧ " +
			"Σ_{x∈cone_assignments(cone_product(K, C, D))} φ(«left»(x)) * ψ(«right»(x)) = " +
			"(Σ_{u∈cone_assignments(C)} φ(u)) * (Σ_{v∈cone_assignments(D)} ψ(v))",
		Abbrev: Abbrev{
			{Name: "left", Text: "λx:(num → num). λi:num. COND(i < C.arity, x(i), 0)"},
			{Name: "right", Text: "λx:(num → num). λi:num. x(C.arity + i)"},
			{Name: "joined", Text: "λu v:(num → num). λi:num. COND(i < C.arity, u(i), v(i - C.arity))"},
			{Name: "parts", Text: "λx:(num → num). («left»(x), «right»(x))"},
			{Name: "pairs", Text: "set_cross(cone_assignments(C), cone_assignments(D))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C, D *Expr[ConeContext[A]],
		φ, ψ *Arrow[Fun[Nat, Nat], Real],
		finiteC, finiteD Fact,
	) {
		ofC := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		ofD := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(D)")
		ofProduct := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(cone_product(K, C, D))")
		parts := a.TermAs[Fun[Fun[Nat, Nat], Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]]("«parts»")
		rejoined := a.Have(
			"joining the two parts of x gives x back",
			"∀x:(num → num). «joined»(«left»(x), «right»(x)) = x",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]()
				b.Do(Funext())
				b.FixAs[Nat]()
				b.Cases(b.TermAs[Bool]("i < C.arity"))
				b.When(
					"on a variable of C",
					func(c *Argument, first Fact) {
						c.Show(
							"the first part reads x",
							ByArith(first))
					})
				b.Otherwise(
					"past the variables of C",
					func(c *Argument, past Fact) {
						back := c.Have(
							"the second part is read at i - C.arity, which is read back as i",
							"C.arity + (i - C.arity) = i",
							ByArith(past))
						c.Show(
							"where it reads x",
							By(Normalized, past, back))
					})
			}))
		partsIn := a.Have(
			"the two parts of an assignment of the product are an assignment of C and one of D",
			"∀x:(num → num). x ∈ cone_assignments(cone_product(K, C, D)) ⇒ («left»(x), «right»(x)) ∈ «pairs»",
			By(At(cone_product.ConeProductAssignmentParts, K, C, D), set_product.InCross))
		joinIn := a.Have(
			"a pair of assignments joins into an assignment of the product, whose two parts are the pair",
			Statement{
				Binders:    "∀p:prod(num → num, num → num).",
				Hypotheses: []string{"p ∈ «pairs»"},
				Conclusion: "«joined»(fst(p), snd(p)) ∈ cone_assignments(cone_product(K, C, D)) ∧ " +
					"(«left»(«joined»(fst(p), snd(p))), «right»(«joined»(fst(p), snd(p)))) = p",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]()
				inPairs := b.Assume()
				components := b.Have(
					"its components are an assignment of C and one of D",
					"fst(p) ∈ cone_assignments(C) ∧ snd(p) ∈ cone_assignments(D)",
					By(inPairs, set_product.InCrossProjections.At(ofC, ofD, p)))
				b.Show(
					"which join, the parts of the join being the components",
					By(
						components,
						At(
							cone_product.ConeProductAssignmentJoin,
							K,
							C,
							D,
							b.TermAs[Fun[Nat, Nat]]("fst(p)"),
							b.TermAs[Fun[Nat, Nat]]("snd(p)")),
						pairs.PairEta.At(p)))
			}))
		onto := a.Have(
			"so the parts map the assignments of the product onto the pairs",
			"image(«parts», cone_assignments(cone_product(K, C, D))) = «pairs»",
			Derive(func(b *Argument) {
				inclusions := b.Have(
					"the parts land among the pairs and the joins among the assignments of the product",
					"image(«parts», cone_assignments(cone_product(K, C, D))) ⊆ «pairs» ∧ "+
						"image(λp:prod(num → num, num → num). «joined»(fst(p), snd(p)), «pairs») ⊆ "+
						"cone_assignments(cone_product(K, C, D))",
					By(partsIn, joinIn, set_image.ImageSubsetIff))
				b.Show(
					"and the parts of a join are the pair joined",
					By(
						joinIn,
						inclusions,
						set_image.ImageEqOfSection.At(
							parts,
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]](
								"λp:prod(num → num, num → num). «joined»(fst(p), snd(p))"),
							b.TermAs[Set[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]]("«pairs»"),
							ofProduct)))
			}))
		oneToOne := a.Have(
			"and they determine the assignment",
			"injective_on(cone_assignments(cone_product(K, C, D)), «parts»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]()
				y := b.FixAs[Fun[Nat, Nat]]()
				samePair := b.Assume()
				sameParts := b.Have(
					"two assignments with one pair of parts have the same first part and the same second part",
					"«left»(x) = «left»(y) ∧ «right»(x) = «right»(y)",
					By(
						samePair,
						pairs.PairEq.At(
							b.TermAs[Fun[Nat, Nat]]("«left»(x)"),
							b.TermAs[Fun[Nat, Nat]]("«right»(x)"),
							b.TermAs[Fun[Nat, Nat]]("«left»(y)"),
							b.TermAs[Fun[Nat, Nat]]("«right»(y)"))))
				b.Show(
					"and each is the join of its parts",
					By(rejoined.At(x), rejoined.At(y), sameParts))
			}))
		finiteProduct := a.Have(
			"the product has finitely many assignments, as there are finitely many pairs",
			"finite(cone_assignments(cone_product(K, C, D)))",
			By(
				onto,
				oneToOne,
				finiteC,
				finiteD,
				finite_set.FiniteProduct.At(ofC, ofD),
				finite_set.FiniteImageInjEq.At(parts, ofProduct)))
		overPairs := a.Have(
			"the product of the two sums is the sum over the pairs",
			"(Σ_{u∈cone_assignments(C)} φ(u)) * (Σ_{v∈cone_assignments(D)} ψ(v)) = "+
				"Σ_{p∈«pairs»} φ(fst(p)) * ψ(snd(p))",
			By(finiteC, finiteD, real_sum.ProductOfSums.At(ofC, ofD, φ, ψ)))
		overProduct := a.Have(
			"and the sum over the image of the parts is the sum over the assignments of the product",
			"Σ_{p∈image(«parts», cone_assignments(cone_product(K, C, D)))} φ(fst(p)) * ψ(snd(p)) = "+
				"Σ_{x∈cone_assignments(cone_product(K, C, D))} φ(«left»(x)) * ψ(«right»(x))",
			Simp(Fwd(real_sum.Image), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(functions.ComposeApply)),
			Refl())
		a.Show(
			"the pairs being that image",
			SplitConj(
				Case(
					"the assignments of the product are finitely many",
					By(finiteProduct)),
				Case(
					"and the sum over them is the sum over the pairs",
					By(onto, overPairs, overProduct))))
	}),
})}

// ConeCopiesAssignmentSplit — an assignment x of N + 1 copies of C splits into
// its first N copies, an assignment of N copies, and its last part, an
// assignment of C that is the tail of x past the first N copies; a part before
// the last is the same part of the first N copies.
var ConeCopiesAssignmentSplit = coneCopiesAssignmentSplitThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesAssignmentSplit",
	Key:  "prop_4fbca7d8c1120697",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀C:cone_context(A). ∀N:num. ∀x:(num → num).",
		Hypotheses: []string{"x ∈ cone_assignments(cone_copies(K, C, suc(N)))"},
		Conclusion: "«first»(N, x) ∈ cone_assignments(cone_copies(K, C, N)) ∧ " +
			"«part»(N, x) ∈ cone_assignments(C) ∧ " +
			"«part»(N, x) = (λk:num. x(N * C.arity + k)) ∧ " +
			"(∀i:num. i < N ⇒ «part»(i, «first»(N, x)) = «part»(i, x))",
		Abbrev: Abbrev{
			{Name: "first", Text: "λn:num. λx:(num → num). λk:num. COND(k < n * C.arity, x(k), 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		N *Expr[Nat],
		x *Arrow[Nat, Nat],
		inNext Fact,
	) {
		halves := a.Have(
			"x is an assignment of the product of N copies and C: its first "+
				"part is an assignment of the N copies, its second part one of C",
			"«first»(N, x) ∈ cone_assignments(cone_copies(K, C, N)) ∧ "+
				"(λk:num. x(N * C.arity + k)) ∈ cone_assignments(C)",
			By(
				inNext,
				ConeCopiesDef,
				copiesClauses(a, At(ConeCopiesFields, K, C, N)).arity,
				At(
					cone_product.ConeProductAssignmentParts,
					K,
					a.TermAs[ConeContext[A]]("cone_copies(K, C, N)"),
					C,
					x)))
		zeros := a.Have(
			"the second part reads 0 past the variables of C",
			"∀j:num. ¬(j < C.arity) ⇒ x(N * C.arity + j) = 0",
			Derive(func(b *Argument) {
				both := b.Conjuncts(
					halves,
					"the first N copies of x form an assignment of N copies",
					"the tail of x is an assignment of C")
				letters := b.Simplified(
					both[1],
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(indexed_functions.IndexedFunctionsDef))
				b.Show(
					"as every assignment of C does",
					BySets(letters))
			}))
		last := a.Have(
			"so the last part of x, which pads the tail with 0 past the variables of C, is the tail",
			"«part»(N, x) = (λk:num. x(N * C.arity + k))",
			Funext(),
			ByArith(zeros))
		earlier := a.Have(
			"a part before the last reads variables of the first N copies only",
			"∀i:num. i < N ⇒ «part»(i, «first»(N, x)) = «part»(i, x)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				before := b.Assume()
				fits := b.Have(
					"the copies up to the i-th fit within the first N",
					"(i + 1) * C.arity ≤ N * C.arity",
					ByArith(before))
				b.Show(
					"so do the variables of the copy i",
					Funext(),
					ByArith(fits))
			}))
		a.Show(
			"the tail, an assignment of C, is the last part",
			By(earlier, last, halves))
	}),
})}

// ConeCopiesAssignmentParts — every part of an assignment of N copies of C is
// an assignment of C: by induction, an assignment of N + 1 copies splits into
// an assignment of N copies, which holds the parts before the last, and the
// last part, an assignment of C.
var ConeCopiesAssignmentParts = coneCopiesAssignmentPartsThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesAssignmentParts",
	Key:  "prop_9736bed83f12e474",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀C:cone_context(A). ∀N:num. ∀x:(num → num). ∀i:num.",
		Hypotheses: []string{"x ∈ cone_assignments(cone_copies(K, C, N))", "i < N"},
		Conclusion: "«part»(i, x) ∈ cone_assignments(C)",
		Abbrev: Abbrev{
			{Name: "first", Text: "λn:num. λx:(num → num). λk:num. COND(k < n * C.arity, x(k), 0)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[A]], C *Expr[ConeContext[A]]) {
		a.Induct("N")
		a.Base(
			"no copy has no part",
			ByArith())
		a.Step(
			"with one more copy",
			func(b *Argument, fewer Fact) {
				N := b.TermAs[Nat]("N")
				x := b.FixAs[Fun[Nat, Nat]]()
				i := b.FixAs[Nat]()
				given := b.Assume()
				split := b.Have(
					"x splits into an assignment of N copies, which holds its "+
						"parts before the last, and its last part, an assignment of C",
					"«first»(N, x) ∈ cone_assignments(cone_copies(K, C, N)) ∧ "+
						"«part»(N, x) ∈ cone_assignments(C) ∧ "+
						"(∀m:num. m < N ⇒ «part»(m, «first»(N, x)) = «part»(m, x))",
					By(given, At(ConeCopiesAssignmentSplit, K, C, N, x)))
				b.Cases(b.TermAs[Bool]("i < N"))
				b.When(
					"for a part before the last",
					func(c *Argument, before Fact) {
						c.Show(
							"it is a part of the first N copies, an assignment of C by induction",
							By(fewer.At(c.TermAs[Fun[Nat, Nat]]("«first»(N, x)"), i), before, split))
					})
				b.Otherwise(
					"for the last part",
					func(c *Argument, notBefore Fact) {
						isLast := c.Have(
							"i is N",
							"i = N",
							ByArith(notBefore, given))
						c.Show(
							"the split gives it",
							By(isLast, split))
					})
			})
	}),
})}

// ConeCopiesAssignmentsSum — over the assignments of N copies of C, finitely
// many when C has finitely many, the sum of the product of weights g(i, ·) of
// the N parts is the product over i < N of the sums of g(i, ·) over the
// assignments of C: by induction, the assignments of N + 1 copies being those
// of the product of N copies and C, where the sum of a weight of the first N
// copies times a weight of the last part is the product of the two sums.
var ConeCopiesAssignmentsSum = coneCopiesAssignmentsSumThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesAssignmentsSum",
	Key:  "prop_c123dc20efe08d18",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀C:cone_context(A). ∀g:(num → (num → num) → real). ∀N:num.",
		Hypotheses: []string{"finite(cone_assignments(C))"},
		Conclusion: "finite(cone_assignments(cone_copies(K, C, N))) ∧ " +
			"Σ_{x∈cone_assignments(cone_copies(K, C, N))} (Π_{i<N} g(i, «part»(i, x))) = " +
			"Π_{i<N} Σ_{z∈cone_assignments(C)} g(i, z)",
		Abbrev: Abbrev{
			{Name: "first", Text: "λn:num. λx:(num → num). λk:num. COND(k < n * C.arity, x(k), 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		g *Arrow2[Nat, Fun[Nat, Nat], Real],
		finiteC Fact,
	) {
		a.Induct("N")
		a.Base(
			"no copy has one assignment, whose weight is the empty product",
			func(b *Argument) {
				zero := b.TermAs[Fun[Nat, Nat]]("λi:num. 0")
				one := b.Have(
					"no copy has no variable, so its one assignment reads 0 everywhere",
					"cone_assignments(cone_copies(K, C, 0)) = {λi:num. 0}",
					Simp(
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(ConeCopiesDef),
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeAlphabetDef),
						Fwd(num_segment.BelowStrictClauses),
						Fwd(indexed_functions.IndexedFunctionsEmpty)),
					Basic())
				b.Show(
					"and the sum of 1 over one assignment is 1, the empty product of sums",
					one.Rw(),
					Simp(Fwd(real_product.BelowClauses), Fwd(finite_set.FiniteSing)),
					By(
						real_sum.CardAsSum.At(b.TermAs[Set[Fun[Nat, Nat]]]("{λi:num. 0}")),
						cardinality.CardSing.At(zero),
						finite_set.FiniteSing.At(zero)))
			})
		a.Step(
			"one more copy multiplies the sum by the sum over the assignments of C",
			func(b *Argument, fewer Fact) {
				N := b.TermAs[Nat]("N")
				below := b.TermAs[Set[Nat]]("{i:num | i < N}")
				factored := b.Have(
					"over the assignments of N + 1 copies, the weight of the first N "+
						"copies times the weight of the tail sums to the product of the two sums",
					"finite(cone_assignments(cone_copies(K, C, suc(N)))) ∧ "+
						"Σ_{x∈cone_assignments(cone_copies(K, C, suc(N)))} (Π_{i<N} g(i, «part»(i, «first»(N, x)))) * "+
						"g(N, λk:num. x(N * C.arity + k)) = "+
						"(Σ_{u∈cone_assignments(cone_copies(K, C, N))} (Π_{i<N} g(i, «part»(i, u)))) * "+
						"(Σ_{v∈cone_assignments(C)} g(N, v))",
					By(
						finiteC,
						fewer,
						copiesClauses(b, At(ConeCopiesFields, K, C, N)).arity,
						ConeCopiesDef,
						At(
							ConeProductAssignmentsSum,
							K,
							b.TermAs[ConeContext[A]]("cone_copies(K, C, N)"),
							C,
							b.TermAs[Fun[Fun[Nat, Nat], Real]]("λu:(num → num). Π_{i<N} g(i, «part»(i, u))"),
							b.TermAs[Fun[Fun[Nat, Nat], Real]]("λv:(num → num). g(N, v)"))))
				splitWeight := b.Have(
					"at an assignment of N + 1 copies the product of the N + 1 weights "+
						"is the weight of the first N copies times the weight of the tail",
					Statement{
						Binders:    "∀x:(num → num).",
						Hypotheses: []string{"x ∈ cone_assignments(cone_copies(K, C, suc(N)))"},
						Conclusion: "Π_{i<suc(N)} g(i, «part»(i, x)) = " +
							"(Π_{i<N} g(i, «part»(i, «first»(N, x)))) * g(N, λk:num. x(N * C.arity + k))",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Nat]]()
						inNext := c.Assume()
						split := c.Conjuncts(
							GroupPremises(inNext, At(ConeCopiesAssignmentSplit, K, C, N, x)),
							"the first N copies of x form an assignment of N copies",
							"the last part of x is an assignment of C",
							"the last part of x is its tail",
							"a part before the last is the same part of the first N copies")
						agree := c.Have(
							"the weights before the last read the first N copies",
							"∀i:num. i ∈ {i:num | i < N} ⇒ g(i, «part»(i, «first»(N, x))) = g(i, «part»(i, x))",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]()
								before := d.Assume()
								samePart := d.Have(
									"the part i of the first N copies is the part i of x",
									"«part»(i, «first»(N, x)) = «part»(i, x)",
									BySets(before, split[3].At(i)))
								d.Show(
									"so the two weights are one",
									samePart.Rw(),
									Basic())
							}))
						firstWeights := c.Have(
							"so their product is the weight of the first N copies",
							"Π_{i<N} g(i, «part»(i, «first»(N, x))) = Π_{i<N} g(i, «part»(i, x))",
							By(
								agree,
								real_product.Congruence.At(
									below,
									c.TermAs[Fun[Nat, Real]]("λi:num. g(i, «part»(i, «first»(N, x)))"),
									c.TermAs[Fun[Nat, Real]]("λi:num. g(i, «part»(i, x))"))))
						c.Show(
							"and the last weight is the weight of the tail",
							Simp(Fwd(real_product.BelowClauses)),
							By(split[2], firstWeights))
					}))
				regrouped := b.Have(
					"so the sum over N + 1 copies is the sum of those products",
					"Σ_{x∈cone_assignments(cone_copies(K, C, suc(N)))} (Π_{i<suc(N)} g(i, «part»(i, x))) = "+
						"Σ_{x∈cone_assignments(cone_copies(K, C, suc(N)))} (Π_{i<N} g(i, «part»(i, «first»(N, x)))) * "+
						"g(N, λk:num. x(N * C.arity + k))",
					By(splitWeight, real_sum.Congruence))
				lastSum := b.Have(
					"the product of the N + 1 sums is the product of the first N times the last",
					"Π_{i<suc(N)} Σ_{z∈cone_assignments(C)} g(i, z) = "+
						"(Π_{i<N} Σ_{z∈cone_assignments(C)} g(i, z)) * Σ_{z∈cone_assignments(C)} g(N, z)",
					By(real_product.BelowClauses))
				b.Show(
					"which the sum over N copies and the sum over C multiply to",
					By(lastSum, regrouped, fewer, factored))
			})
	}),
})}

// ConeCopiesAssignmentsCard — the assignments of N copies of a context with
// finitely many assignments are finitely many, and number the N-th power of
// the number of assignments of the context: the sum of the weight one over
// them is the product of N sums of one over the assignments of the context.
var ConeCopiesAssignmentsCard = coneCopiesAssignmentsCardThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesAssignmentsCard",
	Key:  "prop_c0144bb2bde94763",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀C:cone_context(A). ∀N:num.",
		Hypotheses: []string{"finite(cone_assignments(C))"},
		Conclusion: "finite(cone_assignments(cone_copies(K, C, N))) ∧ " +
			"card(cone_assignments(cone_copies(K, C, N))) = card(cone_assignments(C)) ^ N",
	}, func(a *Argument, K *Expr[FieldOps[A]], C *Expr[ConeContext[A]], N *Expr[Nat], finiteC Fact) {
		below := a.TermAs[Set[Nat]]("{i:num | i < N}")
		summed := a.Have(
			"the sum over the assignments of the copies of a product of ones "+
				"is the product of the sums of ones over the assignments of C",
			"finite(cone_assignments(cone_copies(K, C, N))) ∧ "+
				"Σ_{x∈cone_assignments(cone_copies(K, C, N))} (Π_{i<N} &1) = Π_{i<N} Σ_{z∈cone_assignments(C)} &1",
			By(
				finiteC,
				At(
					ConeCopiesAssignmentsSum,
					K,
					C,
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("λi:num. λz:(num → num). &1"),
					N)))
		counted := a.Have(
			"a product of ones is one, and the sum of one over the assignments of the copies counts them",
			"Σ_{x∈cone_assignments(cone_copies(K, C, N))} (Π_{i<N} &1) = "+
				"&card(cone_assignments(cone_copies(K, C, N)))",
			By(
				summed,
				real_sum.CardAsSum.At(a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(cone_copies(K, C, N))")),
				real_product.EqOne.At(below, a.TermAs[Fun[Nat, Real]]("λi:num. &1"))))
		power := a.Have(
			"each of the N sums of one counts the assignments of C",
			"Π_{i<N} Σ_{z∈cone_assignments(C)} &1 = &card(cone_assignments(C)) ^ N",
			By(
				finiteC,
				real_sum.CardAsSum.At(a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")),
				real_product.ProductConst.At(below, a.TermAs[Real]("&card(cone_assignments(C))")),
				num_segment.FiniteBelowStrict.At(N),
				num_segment.CardBelowStrict.At(N)))
		asReals := a.Have(
			"so the two counts agree as real numbers",
			"&card(cone_assignments(cone_copies(K, C, N))) = &card(cone_assignments(C)) ^ N",
			By(power, counted, summed))
		a.Show(
			"and so as natural numbers",
			ByArith(asReals, summed, real_pow.OfNumPow.At(a.TermAs[Nat]("card(cone_assignments(C))"), N)))
	}),
})}

// ConeCopiesBoxCard — the assignments of N copies of C whose part i has the
// property B(i, ·), for every i < N, number the product over i < N of the
// numbers of assignments of C with the property B(i, ·): the indicator of the
// box is the product of the indicators of its sides at the parts, and the sum
// of a product of weights of the parts is the product of the sums.
var ConeCopiesBoxCard = coneCopiesBoxCardThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesBoxCard",
	Key:  "prop_cb8903da55d8fd85",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀C:cone_context(A). ∀B:(num → (num → num) → bool). ∀N:num.",
		Hypotheses: []string{"finite(cone_assignments(C))"},
		Conclusion: "&card({y:num → num | " +
			"        y ∈ cone_assignments(cone_copies(K, C, N)) ∧ ∀i:num. i < N ⇒ B(i, «part»(i, y))}) = " +
			"Π_{i<N} &card({z:num → num | z ∈ cone_assignments(C) ∧ B(i, z)})",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		B *Arrow2[Nat, Fun[Nat, Nat], Bool],
		N *Expr[Nat],
		finiteC Fact,
	) {
		below := a.TermAs[Set[Nat]]("{i:num | i < N}")
		summed := a.Have(
			"over the assignments of the copies, the products of the "+
				"indicators of the sides sum to the product of their sums",
			"finite(cone_assignments(cone_copies(K, C, N))) ∧ "+
				"Σ_{x∈cone_assignments(cone_copies(K, C, N))} (Π_{i<N} COND(B(i, «part»(i, x)), &1, &0)) = "+
				"Π_{i<N} Σ_{z∈cone_assignments(C)} COND(B(i, z), &1, &0)",
			By(
				finiteC,
				At(
					ConeCopiesAssignmentsSum,
					K,
					C,
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("λi:num. λz:(num → num). COND(B(i, z), &1, &0)"),
					N)))
		inBox := a.Have(
			"at an assignment the product of the indicators is the indicator of the box",
			"∀x:(num → num). "+
				"    Π_{i<N} COND(B(i, «part»(i, x)), &1, &0) = COND(∀i:num. i < N ⇒ B(i, «part»(i, x)), &1, &0)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]()
				b.Show(
					"a product of indicators over the finitely many indices below N",
					By(
						real_product.ProductOfIndicators.At(below, b.TermAs[Set[Nat]]("λi:num. B(i, «part»(i, x))")),
						num_segment.FiniteBelowStrict.At(N)))
			}))
		boxCounted := a.Have(
			"so the first sum counts the box",
			"Σ_{x∈cone_assignments(cone_copies(K, C, N))} (Π_{i<N} COND(B(i, «part»(i, x)), &1, &0)) = "+
				"&card({y:num → num | "+
				"        y ∈ cone_assignments(cone_copies(K, C, N)) ∧ ∀i:num. i < N ⇒ B(i, «part»(i, y))})",
			Derive(func(b *Argument) {
				indicators := b.Have(
					"its summands are the indicators of the box",
					"Σ_{x∈cone_assignments(cone_copies(K, C, N))} (Π_{i<N} COND(B(i, «part»(i, x)), &1, &0)) = "+
						"Σ_{x∈cone_assignments(cone_copies(K, C, N))} COND(∀i:num. i < N ⇒ B(i, «part»(i, x)), &1, &0)",
					By(inBox, real_sum.CongruenceEverywhere))
				b.Show(
					"and the sum of an indicator over a finite set counts where it holds",
					By(
						indicators,
						summed,
						real_sum.IndicatorSum.At(
							b.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(cone_copies(K, C, N))"),
							b.TermAs[Set[Fun[Nat, Nat]]]("λx:(num → num). ∀i:num. i < N ⇒ B(i, «part»(i, x))"))))
			}))
		sidesCounted := a.Have(
			"and each sum of indicators counts a side",
			"Π_{i<N} Σ_{z∈cone_assignments(C)} COND(B(i, z), &1, &0) = "+
				"Π_{i<N} &card({z:num → num | z ∈ cone_assignments(C) ∧ B(i, z)})",
			By(
				finiteC,
				real_product.Congruence.At(
					below,
					a.TermAs[Fun[Nat, Real]]("λi:num. Σ_{z∈cone_assignments(C)} COND(B(i, z), &1, &0)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. &card({z:num → num | z ∈ cone_assignments(C) ∧ B(i, z)})")),
				real_sum.IndicatorSum))
		a.Show(
			"so the box numbers the product of its sides",
			By(sidesCounted, boxCounted, summed))
	}),
})}

// ConeCopiesCodeShare — among the assignments of N copies of a context with
// finitely many assignments, at least one, those whose parts have the values of f of the
// parts of x make up the product of the shares of the parts of x, the share of
// an assignment of C being the proportion of the assignments of C with its
// value: they form a box whose side i holds the assignments of C with the
// value of the part i of x, and the assignments of the copies number the N-th
// power of those of C.
var ConeCopiesCodeShare = coneCopiesCodeShareThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesCodeShare",
	Key:  "prop_f080a32b2b92cdd6",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀C:cone_context(A). ∀f:((num → num) → num). ∀N:num. ∀x:(num → num).",
		Hypotheses: []string{"finite(cone_assignments(C))", "cone_assignments(C) ≠ ∅"},
		Conclusion: "&card(«box») / &card(cone_assignments(cone_copies(K, C, N))) = " +
			"Π_{i<N} «share»(«part»(i, x))",
		Abbrev: Abbrev{
			{Name: "share", Text: "λz:(num → num). " +
				"    &card({y:num → num | y ∈ cone_assignments(C) ∧ f(y) = f(z)}) / &card(cone_assignments(C))"},
			{Name: "box", Text: "{y:num → num | " +
				"    y ∈ cone_assignments(cone_copies(K, C, N)) ∧ " +
				"    ∀i:num. i < N ⇒ f(«part»(i, y)) = f(«part»(i, x))}"},
			{Name: "side", Text: "λi:num. {z:num → num | z ∈ cone_assignments(C) ∧ f(z) = f(«part»(i, x))}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		N *Expr[Nat],
		x *Arrow[Nat, Nat],
		finiteC, nonempty Fact,
	) {
		below := a.TermAs[Set[Nat]]("{i:num | i < N}")
		total := a.TermAs[Real]("&card(cone_assignments(C))")
		boxCount := a.Have(
			"the box numbers the product of its sides",
			"&card(«box») = Π_{i<N} &card(«side»(i))",
			By(
				finiteC,
				At(
					ConeCopiesBoxCard,
					K,
					C,
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("λi:num. λz:(num → num). f(z) = f(«part»(i, x))"),
					N)))
		allCount := a.Have(
			"the assignments of the copies number the N-th power of those of C",
			"&card(cone_assignments(cone_copies(K, C, N))) = &card(cone_assignments(C)) ^ N",
			ByArith(
				finiteC,
				At(ConeCopiesAssignmentsCard, K, C, N),
				real_pow.OfNumPow.At(a.TermAs[Nat]("card(cone_assignments(C))"), N)))
		atLeastOne := a.Have(
			"C has an assignment",
			"1 ≤ card(cone_assignments(C))",
			ByArith(
				finiteC,
				nonempty,
				cardinality.CardEqZero.At(a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"))))
		sideShare := a.Have(
			"a share, times the number of assignments of C, is the size of a side",
			"∀i:num. «share»(«part»(i, x)) * &card(cone_assignments(C)) = &card(«side»(i))",
			ByArith(atLeastOne))
		sides := a.Have(
			"so the product of those multiples is the product of the sides",
			"Π_{i<N} «share»(«part»(i, x)) * &card(cone_assignments(C)) = Π_{i<N} &card(«side»(i))",
			By(
				sideShare,
				real_product.Congruence.At(
					below,
					a.TermAs[Fun[Nat, Real]]("λi:num. «share»(«part»(i, x)) * &card(cone_assignments(C))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. &card(«side»(i))"))))
		factored := a.Have(
			"and it is the product of the shares times the N-th power of the number of assignments of C",
			"Π_{i<N} «share»(«part»(i, x)) * &card(cone_assignments(C)) = "+
				"(Π_{i<N} «share»(«part»(i, x))) * &card(cone_assignments(C)) ^ N",
			By(
				real_product.Pointwise.At(
					below,
					a.TermAs[Fun[Nat, Real]]("λi:num. «share»(«part»(i, x))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. &card(cone_assignments(C))")),
				real_product.ProductConst.At(below, total),
				num_segment.FiniteBelowStrict.At(N),
				num_segment.CardBelowStrict.At(N)))
		powerSign := a.Have(
			"that power is positive",
			"&0 < &card(cone_assignments(C)) ^ N",
			ByArith(atLeastOne, real_pow.PowPos.At(total, N)))
		a.Show(
			"so the box, divided by the number of assignments of the copies, is the product of the shares",
			ByArith(allCount, boxCount, factored, sides, powerSign))
	}),
})}

// ConeAssignmentsLogCard — the logarithm of the number of assignments of a
// context with finite nonempty alphabets is the sum over its variables of the
// logarithms of the sizes of their alphabets: an assignment picks a letter of
// each alphabet, so the assignments number the product of the sizes, each of
// them positive.
var ConeAssignmentsLogCard = coneAssignmentsLogCardThm{family.Add(registry.ProofEntry{
	Name: "ConeAssignmentsLogCard",
	Key:  "prop_dbbd70fac930ea12",
	Build: family.Theorem(Statement{
		Binders:    "∀C:cone_context(A).",
		Hypotheses: []string{"∀i:num. i < C.arity ⇒ finite(C.alphabet(i)) ∧ C.alphabet(i) ≠ ∅"},
		Conclusion: "log(&card(cone_assignments(C))) = Σ_{i<C.arity} log(&card(C.alphabet(i)))",
	}, func(a *Argument, C *Expr[ConeContext[A]], alphabets Fact) {
		variables := a.TermAs[Set[Nat]]("{i:num | i < C.arity}")
		finiteAlphabets := a.Have(
			"there are finitely many variables, each with a finite alphabet",
			"finite({i:num | i < C.arity}) ∧ (∀i:num. i ∈ {i:num | i < C.arity} ⇒ finite(C.alphabet(i)))",
			BySets(alphabets, num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("C.arity"))))
		product := a.Have(
			"so the assignments, which pick a letter for each "+
				"variable, number the product of the sizes of the alphabets",
			"&card(cone_assignments(C)) = Π_{i<C.arity} &card(C.alphabet(i))",
			By(
				finiteAlphabets,
				cone_context.ConeAssignmentsDef.At(C),
				nat_product.HasSizeIndexedFunctions.At(
					variables,
					a.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet")),
				cardinality.HasSizeDef.At(
					a.TermAs[Set[Fun[Nat, Nat]]]("indexed_functions({i:num | i < C.arity}, λi:num. 0, C.alphabet)"),
					a.TermAs[Nat]("product({i:num | i < C.arity}, λi:num. card(C.alphabet(i)))")),
				real_product.RealOfNatProduct.At(
					variables, a.TermAs[Fun[Nat, Nat]]("λi:num. card(C.alphabet(i))"))))
		sizes := a.Have(
			"every alphabet has a letter, so its size is positive",
			"∀i:num. i ∈ {i:num | i < C.arity} ⇒ &0 < &card(C.alphabet(i))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				isVariable := b.Assume()
				inhabited := b.Have(
					"the alphabet of the variable i is finite and has a letter",
					"finite(C.alphabet(i)) ∧ C.alphabet(i) ≠ ∅",
					BySets(alphabets, isVariable))
				atLeastOne := b.Have(
					"so it has at least one letter",
					"1 ≤ card(C.alphabet(i))",
					ByArith(inhabited, cardinality.CardEqZero.At(b.TermAs[Set[Nat]]("C.alphabet(i)"))))
				b.Show(
					"and its size is positive as a real number",
					ByArith(atLeastOne))
			}))
		a.Show(
			"and the logarithm of a product of positive numbers is the sum of their logarithms",
			By(
				sizes,
				product,
				finiteAlphabets,
				real_exp_log.LogProduct.At(variables, a.TermAs[Fun[Nat, Real]]("λi:num. &card(C.alphabet(i))"))))
	}),
})}
