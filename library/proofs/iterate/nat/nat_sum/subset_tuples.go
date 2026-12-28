package nat_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// SubsetTupleCount — the tuples choosing a subset of R(i) at every index i of a finite J, of at
// most N elements in all, number at most 2^(N + card J) m^N when every R(i) has at most m ≥ 1
// elements. By induction on J, and for a fresh index x by induction on N: a tuple takes no element
// at x, and is a tuple over the other indices, or it takes an element r at x, and is r beside the
// tuple with r removed, which has an element fewer and determines it. So the count with N + 1
// elements is at most the count over the other indices plus m times the count with N elements.
var SubsetTupleCount = subsetTupleCountThm{family.Add(registry.ProofEntry{
	Name: "SubsetTupleCount",
	Key:  "prop_ba9ed509ab76de86",
	Build: family.Sections(Statement{
		Binders: "∀J:set(B). ∀R:(B → set(A)). ∀m N:num.",
		Hypotheses: []string{
			"finite(J)",
			"0 < m",
			"∀i:B. i ∈ J ⇒ finite(R(i)) ∧ card(R(i)) ≤ m",
		},
		Conclusion: "finite(«tuples»(J, N)) ∧ card(«tuples»(J, N)) ≤ 2 ^ (N + card(J)) * m ^ N",
		Abbrev: Abbrev{
			{Name: "tuples", Text: "λK:set(B). λn:num. " +
				"    {C:B → set(A) | " +
				"        C ∈ indexed_functions(K, λi:B. ∅, λi:B. {S:set(A) | S ⊆ R(i)}) ∧ Σ_{i∈K} card(C(i)) ≤ n}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Over finitely many indices, each R(i) finite, the tuples are finitely many: they are
		// among the choices of a subset of R(i) at each index i.
		finitely := ctx.Lemma(Statement{
			Binders: "∀R:(B → set(A)). ∀K:set(B). ∀n:num.",
			Hypotheses: []string{
				"finite(K)",
				"∀i:B. i ∈ K ⇒ finite(R(i))",
			},
			Conclusion: "finite(«tuples»(K, n))",
		}, func(
			arg *Argument,
			R *Arrow[B, Set[A]],
			K *Expr[Set[B]],
			n *Expr[Nat],
			finiteK, finiteElements Fact,
		) {
			nothing := arg.TermAs[Fun[B, Set[A]]]("λi:B. ∅")
			subsets := arg.TermAs[Fun[B, Set[Set[A]]]]("λi:B. {S:set(A) | S ⊆ R(i)}")
			tuples := arg.TermAs[Set[Fun[B, Set[A]]]]("«tuples»(K, n)")
			choices := arg.TermAs[Set[Fun[B, Set[A]]]](
				"indexed_functions(K, λi:B. ∅, λi:B. {S:set(A) | S ⊆ R(i)})")
			among := arg.Have(
				"they are among the choices of a subset of R(i) at each index i",
				"«tuples»(K, n) ⊆ indexed_functions(K, λi:B. ∅, λi:B. {S:set(A) | S ⊆ R(i)})",
				BySets())
			powersets := arg.Have(
				"each R(i) has finitely many subsets",
				"∀i:B. i ∈ K ⇒ finite({S:set(A) | S ⊆ R(i)})",
				Derive(func(sub *Argument) {
					sub.FixAs[B]("i")
					atIndex := sub.Assume()
					sub.Show(
						"a finite set has finitely many subsets",
						By(finiteElements, atIndex, finite_set.FinitePowerset.At(sub.TermAs[Set[A]]("R(i)"))))
				}))
			finiteChoices := arg.Have(
				"so the choices are finitely many",
				"finite(indexed_functions(K, λi:B. ∅, λi:B. {S:set(A) | S ⊆ R(i)}))",
				By(finiteK, powersets, indexed_functions.IndexedFunctionsFinite.At(K, nothing, subsets)))
			arg.Show(
				"and so are the tuples among them",
				By(among, finiteChoices, finite_set.FiniteSubset.At(tuples, choices)))
		})

		// A tuple with no element takes nothing at any index: its subsets are finite and their
		// sizes sum to zero.
		withoutElements := ctx.Lemma(Statement{
			Binders: "∀R:(B → set(A)). ∀K:set(B).",
			Hypotheses: []string{
				"finite(K)",
				"∀i:B. i ∈ K ⇒ finite(R(i))",
			},
			Conclusion: "«tuples»(K, 0) ⊆ {λi:B. ∅}",
		}, func(arg *Argument, R *Arrow[B, Set[A]], K *Expr[Set[B]], finiteK, elementsFinite Fact) {
			nothing := arg.TermAs[Fun[B, Set[A]]]("λi:B. ∅")
			subsets := arg.TermAs[Fun[B, Set[Set[A]]]]("λi:B. {S:set(A) | S ⊆ R(i)}")
			empty := arg.Have(
				"taking nothing at every index is a tuple",
				"(λi:B. ∅) ∈ indexed_functions(K, λi:B. ∅, λi:B. {S:set(A) | S ⊆ R(i)})",
				Unfold(indexed_functions.IndexedFunctionsDef),
				BySets())
			only := arg.Have(
				"a tuple with no element takes nothing at any index",
				"∀C:B → set(A). C ∈ «tuples»(K, 0) ⇒ C = (λi:B. ∅)",
				Derive(func(sub *Argument) {
					C := sub.FixAs[Fun[B, Set[A]]]("C")
					inTuples := sub.Assume()
					atMost := sub.Have(
						"it has no element",
						"Σ_{i∈K} card(C(i)) ≤ 0",
						BySets(inTuples))
					zero := sub.Have(
						"so its count of elements is zero",
						"Σ_{i∈K} card(C(i)) = 0",
						ByArith(atMost))
					none := sub.Have(
						"so it takes no element at an index of K",
						"∀i:B. i ∈ K ⇒ card(C(i)) = 0",
						By(zero, finiteK, EqZero.At(K, sub.TermAs[Fun[B, Nat]]("λi:B. card(C(i))"))))
					emptyAt := sub.Have(
						"so it takes the empty set there, C(i) being finite",
						"∀i:B. i ∈ K ⇒ C(i) = ∅",
						Derive(func(inner *Argument) {
							i := inner.FixAs[B]("i")
							atIndex := inner.Assume()
							within := inner.Have(
								"C(i) is a finite subset of R(i)",
								"C(i) ⊆ R(i) ∧ finite(C(i))",
								By(
									inTuples,
									atIndex,
									elementsFinite.At(i),
									indexed_functions.IndexedFunctionsCoordinate.At(K, nothing, subsets, i, C),
									finite_set.FiniteSubset.At(inner.TermAs[Set[A]]("C(i)"), inner.TermAs[Set[A]]("R(i)"))))
							inner.Show(
								"a finite set with no element is empty",
								By(within, none.At(i), atIndex, cardinality.CardEqZero.At(inner.TermAs[Set[A]]("C(i)"))))
						}))
					sub.Show(
						"two tuples taking the same at every index are one",
						By(
							inTuples,
							empty,
							emptyAt,
							indexed_functions.IndexedFunctionsExtensional.At(K, nothing, subsets, C, nothing)))
				}))
			arg.Show(
				"so the tuples with no element are at most the one taking nothing",
				BySets(only))
		})

		// The recurrence of the count on a fresh index x: a tuple with at most n + 1 elements takes
		// no element at x, and is a tuple over the other indices, or it takes one, and is that
		// element beside the tuple without it, which has an element fewer and determines it.
		recurrence := ctx.Lemma(Statement{
			Binders: "∀R:(B → set(A)). ∀x:B. ∀t:set(B). ∀n:num.",
			Hypotheses: []string{
				"finite(t)",
				"x ∉ t",
				"finite(R(x))",
				"∀i:B. i ∈ t ⇒ finite(R(i))",
			},
			Conclusion: "card(«tuples»(insert(x, t), suc(n))) ≤ " +
				"card(«tuples»(t, suc(n))) + card(R(x)) * card(«tuples»(insert(x, t), n))",
			Abbrev: Abbrev{
				{Name: "taken", Text: "λC:(B → set(A)). εr:A. r ∈ C(x)"},
				{Name: "rest", Text: "λC:(B → set(A)). λi:B. COND(i = x, delete(C(x), «taken»(C)), C(i))"},
				{Name: "split", Text: "λC:(B → set(A)). («taken»(C), «rest»(C))"},
				{Name: "sparing", Text: "{C:B → set(A) | C ∈ «tuples»(insert(x, t), suc(n)) ∧ C(x) = ∅}"},
				{Name: "taking", Text: "{C:B → set(A) | C ∈ «tuples»(insert(x, t), suc(n)) ∧ ¬(C(x) = ∅)}"},
			},
		}, func(
			arg *Argument,
			R *Arrow[B, Set[A]],
			x *Expr[B],
			t *Expr[Set[B]],
			n *Expr[Nat],
			finiteT, outside, finiteX, finiteOnT Fact,
		) {
			nothing := arg.TermAs[Fun[B, Set[A]]]("λi:B. ∅")
			subsets := arg.TermAs[Fun[B, Set[Set[A]]]]("λi:B. {S:set(A) | S ⊆ R(i)}")
			indices := arg.TermAs[Set[B]]("insert(x, t)")
			finiteIndices := arg.Have(
				"with x the indices are still finitely many",
				"finite(insert(x, t))",
				By(finiteT, finite_set.FiniteInsert.At(x, t)))
			xIn := arg.Have(
				"x is an index of insert(x, t)",
				"x ∈ insert(x, t)",
				BySets())
			elementsFinite := arg.Have(
				"every R(i) on insert(x, t) is finite",
				"∀i:B. i ∈ insert(x, t) ⇒ finite(R(i))",
				BySets(finiteX, finiteOnT))
			full := arg.TermAs[Set[Fun[B, Set[A]]]]("«tuples»(insert(x, t), suc(n))")
			finiteFull := arg.Have(
				"the tuples with at most n + 1 elements are finitely many",
				"finite(«tuples»(insert(x, t), suc(n)))",
				By(finiteIndices, elementsFinite, At(finitely, R, indices, arg.TermAs[Nat]("suc(n)"))))
			split := arg.Have(
				"they either take no element at x or some",
				"card(«sparing») + card(«taking») = card(«tuples»(insert(x, t), suc(n)))",
				By(
					finiteFull,
					cardinality.CardOfPredicateParts.At(
						full,
						arg.TermAs[Fun[Fun[B, Set[A]], Bool]]("λC:B → set(A). C(x) = ∅"))))
			restricted := arg.Have(
				"a tuple taking nothing at x is a tuple over t",
				"∀C:B → set(A). C ∈ «tuples»(insert(x, t), suc(n)) ∧ C(x) = ∅ ⇒ C ∈ «tuples»(t, suc(n))",
				Derive(func(sub *Argument) {
					sub.FixAs[Fun[B, Set[A]]]("C")
					given := sub.Conjuncts(
						sub.Assume(),
						"C is a tuple over insert(x, t) with at most n + 1 elements",
						"taking nothing at x")
					inChoices := sub.Have(
						"C chooses a subset of R(i) at each index i of insert(x, t)",
						"C ∈ indexed_functions(insert(x, t), λi:B. ∅, λi:B. {S:set(A) | S ⊆ R(i)})",
						BySets(given[0]))
					coordinates := sub.Unfolded(inChoices, indexed_functions.IndexedFunctionsDef)
					size := sub.Have(
						"C has at most n + 1 elements",
						"Σ_{i∈insert(x, t)} card(C(i)) ≤ suc(n)",
						BySets(given[0]))
					split := sub.Have(
						"those at x and those over t",
						"Σ_{i∈insert(x, t)} card(C(i)) = card(C(x)) + Σ_{i∈t} card(C(i))",
						By(finiteT, outside, Clauses))
					overT := sub.Have(
						"so its elements all lie over t",
						"Σ_{i∈t} card(C(i)) ≤ suc(n)",
						ByArith(size, split, given[1], cardinality.CardClauses))
					sub.Show(
						"and it chooses a subset of R(i) at each index i of t, nothing elsewhere",
						Unfold(indexed_functions.IndexedFunctionsDef),
						BySets(coordinates, given[1], overT))
				}))
			inside := arg.Have(
				"so they are among the tuples over t",
				"«sparing» ⊆ «tuples»(t, suc(n))",
				BySets(restricted))
			restrictedCount := arg.Have(
				"so they are at most the tuples over t",
				"card(«sparing») ≤ card(«tuples»(t, suc(n)))",
				By(
					inside,
					finiteT,
					finiteOnT,
					At(finitely, R, t, arg.TermAs[Nat]("suc(n)")),
					cardinality.CardSubset.At(
						arg.TermAs[Set[Fun[B, Set[A]]]](
							"«sparing»"),
						arg.TermAs[Set[Fun[B, Set[A]]]]("«tuples»(t, suc(n))"))))
			taking := arg.TermAs[Set[Fun[B, Set[A]]]](
				"«taking»")
			separate := arg.TermAs[Fun[Fun[B, Set[A]], Prod[A, Fun[B, Set[A]]]]](
				"«split»")
			removed := arg.Have(
				"a tuple taking an element at x is that element beside the tuple without it",
				Statement{
					Binders:    "∀C:B → set(A).",
					Hypotheses: []string{"C ∈ «tuples»(insert(x, t), suc(n)) ∧ ¬(C(x) = ∅)"},
					Conclusion: "«taken»(C) ∈ R(x) ∧ «rest»(C) ∈ «tuples»(insert(x, t), n)",
				},
				Derive(func(sub *Argument) {
					C := sub.FixAs[Fun[B, Set[A]]]("C")
					given := sub.Conjuncts(
						sub.Assume(),
						"C is a tuple with at most n + 1 elements",
						"taking some element at x")
					some := sub.Have(
						"C takes some element at x",
						"∃r:A. r ∈ C(x)",
						BySets(given[1]))
					_, chosen := sub.ObtainChosen(
						"the element r it takes at x",
						"∃r:A. r ∈ C(x)",
						some)
					elementsAtX := sub.Have(
						"C(x) is a subset of R(x)",
						"C(x) ⊆ R(x)",
						By(given[0], xIn, indexed_functions.IndexedFunctionsCoordinate.At(indices, nothing, subsets, x, C)))
					atX := sub.Have(
						"a finite one",
						"C(x) ⊆ R(x) ∧ finite(C(x))",
						By(
							elementsAtX,
							finiteX,
							finite_set.FiniteSubset.At(sub.TermAs[Set[A]]("C(x)"), sub.TermAs[Set[A]]("R(x)"))))
					removedCount := sub.Have(
						"removing r from C(x) leaves card(C(x)) - 1 elements",
						"card(delete(C(x), «taken»(C))) = card(C(x)) - 1",
						By(chosen, atX, cardinality.CardDelete.At(sub.TermAs[Set[A]]("C(x)"), sub.TermAs[A]("«taken»(C)"))))
					occupied := sub.Have(
						"and C(x), not being empty, has an element",
						"¬(card(C(x)) = 0)",
						By(Normalized, atX, given[1], cardinality.CardEqZero.At(sub.TermAs[Set[A]]("C(x)"))))
					smaller := sub.Have(
						"so removing r leaves an element fewer at x",
						"card(delete(C(x), «taken»(C))) + 1 = card(C(x))",
						ByArith(removedCount, occupied))
					before := sub.Have(
						"the elements of C are those at x and those over t",
						"Σ_{i∈insert(x, t)} card(C(i)) = card(C(x)) + Σ_{i∈t} card(C(i))",
						By(finiteT, outside, Clauses))
					rest := sub.TermAs[Fun[B, Nat]]("λi:B. card(«rest»(C, i))")
					afterSplit := sub.Have(
						"the elements of the tuple without r are those at x and those over t",
						"Σ_{i∈insert(x, t)} card(«rest»(C, i)) = "+
							"card(delete(C(x), «taken»(C))) + Σ_{i∈t} card(«rest»(C, i))",
						By(finiteT, outside, Clauses))
					agree := sub.Have(
						"over t it agrees with C, x not being an index of t",
						"∀i:B. i ∈ t ⇒ card(«rest»(C, i)) = card(C(i))",
						BySets(outside))
					after := sub.Have(
						"so its elements are those of C over t and those left at x",
						"Σ_{i∈insert(x, t)} card(«rest»(C, i)) = card(delete(C(x), «taken»(C))) + Σ_{i∈t} card(C(i))",
						By(afterSplit, agree, Congruence.At(t, rest, sub.TermAs[Fun[B, Nat]]("λi:B. card(C(i))"))))
					inChoices := sub.Have(
						"C chooses a subset of R(i) at each index i of insert(x, t)",
						"C ∈ indexed_functions(insert(x, t), λi:B. ∅, λi:B. {S:set(A) | S ⊆ R(i)})",
						BySets(given[0]))
					coordinates := sub.Unfolded(inChoices, indexed_functions.IndexedFunctionsDef)
					size := sub.Have(
						"C has at most n + 1 elements",
						"Σ_{i∈insert(x, t)} card(C(i)) ≤ suc(n)",
						BySets(given[0]))
					restChooses := sub.Have(
						"the rest chooses a subset of R(i) at each index i, removing r only at x",
						"«rest»(C) ∈ indexed_functions(insert(x, t), λi:B. ∅, λi:B. {S:set(A) | S ⊆ R(i)})",
						Unfold(indexed_functions.IndexedFunctionsDef),
						BySets(coordinates))
					restFew := sub.Have(
						"and has an element fewer, at most n",
						"Σ_{i∈insert(x, t)} card(«rest»(C, i)) ≤ n",
						ByArith(size, before, after, smaller))
					sub.Show(
						"r is an element of R(x), and the rest is a tuple with at most n elements",
						SplitConj(
							Case(
								"r is an element of R(x)",
								BySets(chosen, atX)),
							Case(
								"the rest is a tuple with at most n elements",
								BySets(restChooses, restFew))))
				}))
			apart := arg.Have(
				"the element taken at x and the rest determine the tuple",
				"injective_on(«taking», «split»)",
				Derive(func(sub *Argument) {
					sub.Do(Simp(Fwd(functions.InjectiveOnDef)))
					sub.FixAs[Fun[B, Set[A]]]("C")
					sub.FixAs[Fun[B, Set[A]]]("D")
					given := sub.Conjuncts(
						sub.Assume(),
						"C takes an element at x",
						"so does D",
						"and they split alike")
					someC := sub.Have(
						"C takes some element at x",
						"∃r:A. r ∈ C(x)",
						BySets(given[0]))
					someD := sub.Have(
						"so does D",
						"∃r:A. r ∈ D(x)",
						BySets(given[1]))
					_, inC := sub.ObtainChosen(
						"the element C takes at x",
						"∃r:A. r ∈ C(x)",
						someC)
					_, inD := sub.ObtainChosen(
						"the element D takes at x",
						"∃r:A. r ∈ D(x)",
						someD)
					same := sub.Have(
						"they take the same element at x",
						"«taken»(C) = «taken»(D)",
						By(given[2], pairs.PairEq))
					rest := sub.Have(
						"and agree after removing it",
						"∀i:B. «rest»(C, i) = «rest»(D, i)",
						By(given[2], pairs.PairEq))
					sub.Do(Funext())
					i := sub.FixAs[B]("i")
					sub.Show(
						"at x each is the removed element put back, and elsewhere they agree",
						By(
							same,
							rest.At(i),
							inC,
							inD,
							set_algebra.InsertDelete.At(sub.TermAs[Set[A]]("C(x)"), sub.TermAs[A]("«taken»(C)")),
							set_algebra.InsertDelete.At(sub.TermAs[Set[A]]("D(x)"), sub.TermAs[A]("«taken»(D)"))))
				}))
			smallerTuples := arg.TermAs[Set[Fun[B, Set[A]]]]("«tuples»(insert(x, t), n)")
			pointsAtX := arg.TermAs[Set[A]]("R(x)")
			finiteSmaller := arg.Have(
				"the tuples with at most n elements are finitely many",
				"finite(«tuples»(insert(x, t), n))",
				By(finiteIndices, elementsFinite, At(finitely, R, indices, n)))
			pairsFinite := arg.Have(
				"and so are the pairs of an element of R(x) and such a tuple",
				"finite(set_cross(R(x), «tuples»(insert(x, t), n)))",
				Unfold(set_product.SetCrossDef),
				By(
					finiteX,
					finiteSmaller,
					finite_set.FiniteProductDependent.At(
						arg.TermAs[Fun2[A, Fun[B, Set[A]], Prod[A, Fun[B, Set[A]]]]]("λ(r:A) (D:B → set(A)). (r, D)"),
						pointsAtX,
						arg.TermAs[Fun[A, Set[Fun[B, Set[A]]]]]("λr:A. «tuples»(insert(x, t), n)"))))
			pairsOfTaking := arg.Have(
				"each tuple taking an element at x gives an element of R(x) and a tuple with at most n elements",
				Statement{
					Binders: "∀C:(B → set(A)).",
					Hypotheses: []string{
						"C ∈ «taking»",
					},
					Conclusion: "(«taken»(C), «rest»(C)) ∈ set_cross(R(x), «tuples»(insert(x, t), n))",
				},
				Derive(func(sub *Argument) {
					C := sub.FixAs[Fun[B, Set[A]]]("C")
					inTaking := sub.Assume()
					split := sub.Have(
						"C takes an element at x",
						"C ∈ «tuples»(insert(x, t), suc(n)) ∧ ¬(C(x) = ∅)",
						BySets(inTaking))
					sub.Show(
						"its element and its rest lie in the two factors",
						By(
							split,
							removed.At(C),
							set_product.InCross.At(
								pointsAtX,
								smallerTuples,
								sub.TermAs[A]("«taken»(C)"),
								sub.TermAs[Fun[B, Set[A]]]("«rest»(C)"))))
				}))
			mapped := arg.Have(
				"so the pairs they give lie in the pairs of an element of R(x) and a tuple with at most n elements",
				"image(«split», «taking») ⊆ set_cross(R(x), «tuples»(insert(x, t), n))",
				By(
					pairsOfTaking,
					set_image.ImageSubsetIff.At(
						separate,
						taking,
						arg.TermAs[Set[Prod[A, Fun[B, Set[A]]]]]("set_cross(R(x), «tuples»(insert(x, t), n))"))))
			image := arg.TermAs[Set[Prod[A, Fun[B, Set[A]]]]]("image(«split», «taking»)")
			cross := arg.TermAs[Set[Prod[A, Fun[B, Set[A]]]]]("set_cross(R(x), «tuples»(insert(x, t), n))")
			amongFull := arg.Have(
				"the tuples taking an element at x are among the tuples",
				"«taking» ⊆ «tuples»(insert(x, t), suc(n))",
				BySets())
			finiteTaking := arg.Have(
				"so they are finitely many",
				"finite(«taking»)",
				By(finiteFull, amongFull, finite_set.FiniteSubset.At(taking, full)))
			asMany := arg.Have(
				"and as many as the pairs they give",
				"card(image(«split», «taking»)) = card(«taking»)",
				By(apart, finiteTaking, cardinality.CardImageInj.At(separate, taking)))
			atMostPairs := arg.Have(
				"which are at most the pairs of an element of R(x) and a tuple with at most n elements",
				"card(image(«split», «taking»)) ≤ card(set_cross(R(x), «tuples»(insert(x, t), n)))",
				By(mapped, pairsFinite, cardinality.CardSubset.At(image, cross)))
			pairCount := arg.Have(
				"those are card(R(x)) times the tuples with at most n elements",
				"card(set_cross(R(x), «tuples»(insert(x, t), n))) = card(R(x)) * card(«tuples»(insert(x, t), n))",
				By(finiteX, finiteSmaller, cardinality.CardProduct.At(pointsAtX, smallerTuples)))
			takingCount := arg.Have(
				"so the tuples taking an element at x are at most "+
					"card(R(x)) times the tuples with at most n elements",
				"card(«taking») ≤ card(R(x)) * card(«tuples»(insert(x, t), n))",
				ByArith(asMany, atMostPairs, pairCount))
			arg.Show(
				"the tuples taking no element at x and the tuples taking one, together",
				ByArith(split, restrictedCount, takingCount))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			J *Expr[Set[B]],
			R *Arrow[B, Set[A]],
			m, N *Expr[Nat],
			finiteJ, positive, bounded Fact,
		) {
			nothing := arg.TermAs[Fun[B, Set[A]]]("λi:B. ∅")
			subsets := arg.TermAs[Fun[B, Set[Set[A]]]]("λi:B. {S:set(A) | S ⊆ R(i)}")
			counted := arg.Have(
				"the count over every finite set of indices, each R(i) with at most m elements",
				Statement{
					Binders: "∀K:set(B).",
					Hypotheses: []string{
						"finite(K)",
						"∀i:B. i ∈ K ⇒ finite(R(i)) ∧ card(R(i)) ≤ m",
					},
					Conclusion: "∀n:num. card(«tuples»(K, n)) ≤ 2 ^ (n + card(K)) * m ^ n",
				},
				Derive(func(sub *Argument) {
					sub.FixAs[Set[B]]("K")
					given := sub.Conjuncts(
						sub.Assume(),
						"K is finite",
						"each R(i) on K is finite, with at most m elements")
					sub.Show(
						"induct on the indices, adjoining a fresh one at a time",
						ByInduction(finite_set.FiniteInductFreshOn, given[0], given[1],
							Case(
								"with no index there is one tuple, taking nothing",
								Derive(func(inner *Argument) {
									n := inner.FixAs[Nat]("n")
									only := inner.Have(
										"a tuple over no index takes nothing at any index",
										"«tuples»(∅, n) ⊆ {λi:B. ∅}",
										BySets(indexed_functions.IndexedFunctionsEmpty.At(nothing, subsets)))
									one := inner.Have(
										"so there is at most one",
										"finite(«tuples»(∅, n)) ∧ card(«tuples»(∅, n)) ≤ 1",
										By(
											only,
											cardinality.AtMostOneIffInSingleton.At(inner.TermAs[Set[Fun[B, Set[A]]]]("«tuples»(∅, n)"))))
									inner.Show(
										"and the bound is at least one",
										ByArith(
											one,
											positive,
											cardinality.CardClauses,
											nat_order.PowPositive.At(inner.TermAs[Nat]("2"), inner.TermAs[Nat]("n + card(∅)")),
											nat_order.PowPositive.At(m, n)))
								})),
							Case(
								"a fresh index x beside the indices t",
								Derive(func(inner *Argument) {
									x := inner.FixAs[B]("x")
									t := inner.FixAs[Set[B]]("t")
									fresh := inner.Conjuncts(
										inner.Assume(),
										"the count holds over t",
										"x is not an index of t",
										"t is finite",
										"R(x) is finite",
										"at most m",
										"and so is every R(i) on t")
									earlier, outside, finiteT, finiteX, fewX, onT :=
										fresh[0], fresh[1], fresh[2], fresh[3], fresh[4], fresh[5]
									indices := inner.TermAs[Set[B]]("insert(x, t)")
									grown := inner.Have(
										"adjoining x adds an index",
										"finite(insert(x, t)) ∧ card(insert(x, t)) = suc(card(t))",
										By(finiteT, outside, finite_set.FiniteInsert, cardinality.InsertCountsOneMore.At(t, x)))
									elementsFinite := inner.Have(
										"every R(i) on insert(x, t) is finite",
										"∀i:B. i ∈ insert(x, t) ⇒ finite(R(i))",
										BySets(finiteX, onT))
									inner.Show(
										"induct on the number of elements",
										ByInduction(peano.Induction,
											Case(
												"with no element a tuple takes nothing",
												Derive(func(deep *Argument) {
													single := deep.Have(
														"the tuples with no element are at most the one taking nothing",
														"«tuples»(insert(x, t), 0) ⊆ {λi:B. ∅}",
														By(grown, elementsFinite, At(withoutElements, R, indices)))
													one := deep.Have(
														"so there is at most one",
														"finite(«tuples»(insert(x, t), 0)) ∧ card(«tuples»(insert(x, t), 0)) ≤ 1",
														By(
															single,
															cardinality.AtMostOneIffInSingleton.At(
																deep.TermAs[Set[Fun[B, Set[A]]]]("«tuples»(insert(x, t), 0)"))))
													deep.Show(
														"and the bound is at least one",
														ByArith(
															one,
															nat_arith.NatPow,
															nat_order.PowPositive.At(deep.TermAs[Nat]("2"), deep.TermAs[Nat]("0 + card(insert(x, t))"))))
												})),
											Case(
												"one element more",
												Derive(func(deep *Argument) {
													n := deep.FixAs[Nat]("n")
													fewer := deep.Assume()
													step := deep.Have(
														"a tuple with at most n + 1 elements is a tuple over t, or "+
															"an element of R(x) beside a tuple with at most n elements",
														"card(«tuples»(insert(x, t), suc(n))) ≤ "+
															"card(«tuples»(t, suc(n))) + card(R(x)) * card(«tuples»(insert(x, t), n))",
														By(finiteT, outside, finiteX, onT, At(recurrence, R, x, t, n)))
													grows := deep.Have(
														"with one index more the exponent grows by one",
														"suc(n) + card(insert(x, t)) = suc(suc(n) + card(t))",
														ByArith(grown))
													doubled := deep.Have(
														"so the power of two doubles",
														"2 ^ (suc(n) + card(insert(x, t))) = 2 * 2 ^ (suc(n) + card(t))",
														By(grows, nat_arith.NatPow))
													trades := deep.Have(
														"one element fewer with one index more keeps the exponent",
														"n + card(insert(x, t)) = suc(n) + card(t)",
														ByArith(grown))
													shifted := deep.Have(
														"and so keeps the power of two",
														"2 ^ (n + card(insert(x, t))) = 2 ^ (suc(n) + card(t))",
														By(Normalized, trades))
													scaled := deep.Have(
														"m elements of R(x) times the tuples with at most n elements are within the bound for n, times m",
														"card(R(x)) * card(«tuples»(insert(x, t), n)) ≤ m * (2 ^ (suc(n) + card(t)) * m ^ n)",
														ByArith(fewX, fewer, shifted))
													both := deep.Have(
														"the two parts together",
														"card(«tuples»(insert(x, t), suc(n))) ≤ "+
															"2 ^ (suc(n) + card(t)) * m ^ suc(n) + m * (2 ^ (suc(n) + card(t)) * m ^ n)",
														ByArith(step, scaled, earlier.At(deep.TermAs[Nat]("suc(n)"))))
													power := deep.Have(
														"one element more multiplies the power of m by m",
														"m ^ suc(n) = m * m ^ n",
														By(nat_arith.NatPow))
													twice := deep.Have(
														"the bound with one index more is twice the bound over t",
														"2 ^ (suc(n) + card(insert(x, t))) * m ^ suc(n) = 2 * (2 ^ (suc(n) + card(t)) * m ^ suc(n))",
														ByArith(doubled))
													again := deep.Have(
														"and m times the bound for n is the bound for n + 1",
														"m * (2 ^ (suc(n) + card(t)) * m ^ n) = 2 ^ (suc(n) + card(t)) * m ^ suc(n)",
														power.Rw(),
														ByArith())
													deep.Show(
														"so the two parts together are within it",
														ByArith(both, twice, again))
												}))))
								}))))
				}))
			arg.Show(
				"the tuples over J are finitely many and within the bound",
				SplitConj(
					Case(
						"finitely many",
						By(finiteJ, bounded, At(finitely, R, J, N))),
					Case(
						"within the bound",
						By(finiteJ, bounded, counted.At(J)))))
		})
	}),
})}

// SubsetTupleCountPowerOfTwo — the tuples choosing a subset of R(i) at every index i of a finite J, of at
// most N elements in all, number at most 2^(2wN) when J has at most N indices and every R(i) fewer
// than 2^w elements. SubsetTupleCount bounds them by 2^(N + card J) (2^w - 1)^N; at w = 1 the power
// of 2^w - 1 is one and the first factor at most 2^(2N), and from w = 2 on the two factors are at
// most 2^(2N) and 2^(wN), whose product is at most 2^(2wN).
var SubsetTupleCountPowerOfTwo = subsetTupleCountPowerOfTwoThm{family.Add(registry.ProofEntry{
	Name: "SubsetTupleCountPowerOfTwo",
	Key:  "prop_68dbc8246a04685d",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(B). ∀R:(B → set(A)). ∀w N:num.",
		Hypotheses: []string{
			"finite(J)",
			"card(J) ≤ N",
			"0 < w",
			"∀i:B. i ∈ J ⇒ finite(R(i)) ∧ card(R(i)) < 2 ^ w",
		},
		Conclusion: "finite(«tuples») ∧ card(«tuples») ≤ 2 ^ (2 * w * N)",
		Abbrev: Abbrev{
			{Name: "tuples", Text: "{C:B → set(A) | " +
				"    C ∈ indexed_functions(J, λi:B. ∅, λi:B. {S:set(A) | S ⊆ R(i)}) ∧ Σ_{i∈J} card(C(i)) ≤ N}"},
		},
	},
		func(
			arg *Argument,
			J *Expr[Set[B]],
			R *Arrow[B, Set[A]],
			w, N *Expr[Nat],
			finiteJ, fewIndices, positive, fewElements Fact,
		) {
			perIndex := arg.TermAs[Nat]("2 ^ w - 1")
			wide := arg.Have(
				"2^w is at least two",
				"2 ≤ 2 ^ w",
				ByArith(positive, nat_order.LessThanPowTwoSelf.At(w)))
			atMost := arg.Have(
				"every R(i) has at most 2^w - 1 elements, and 2^w - 1 is positive",
				"0 < 2 ^ w - 1 ∧ (∀i:B. i ∈ J ⇒ finite(R(i)) ∧ card(R(i)) ≤ 2 ^ w - 1)",
				ByArith(wide, fewElements))
			bounds := arg.Conjuncts(
				atMost,
				"2^w - 1 is positive",
				"and bounds the size of every R(i)")
			positiveBound, indexBound := bounds[0], bounds[1]
			counted := arg.Have(
				"so the tuples are at most 2^(N + card J) (2^w - 1)^N",
				"finite(«tuples») ∧ card(«tuples») ≤ 2 ^ (N + card(J)) * (2 ^ w - 1) ^ N",
				By(finiteJ, positiveBound, indexBound, At(SubsetTupleCount, J, R, perIndex, N)))
			parts := arg.Conjuncts(
				counted,
				"the tuples are finitely many",
				"at most 2^(N + card J) (2^w - 1)^N")
			finiteTuples, product := parts[0], parts[1]
			within := arg.Have(
				"and that product is at most 2^(2wN)",
				"card(«tuples») ≤ 2 ^ (2 * w * N)",
				Derive(func(sub *Argument) {
					sub.Cases(sub.TermAs[Bool]("w = 1"))
					sub.When(
						"at w = 1 the power of 2^w - 1 is one",
						func(yes *Argument, one Fact) {
							unit := yes.Have(
								"2^w - 1 is one",
								"(2 ^ w - 1) ^ N = 1",
								ByArith(one, nat_arith.OnePow.At(N)))
							yes.Show(
								"and N + card J is at most 2wN",
								ByArith(
									product,
									unit,
									one,
									fewIndices,
									nat_order.PowTwoMonotone.At(yes.TermAs[Nat]("N + card(J)"), yes.TermAs[Nat]("2 * w * N"))))
						})
					sub.Otherwise(
						"from w = 2 on, 2^w - 1 is at most 2^w",
						func(no *Argument, larger Fact) {
							base := no.Have(
								"(2^w - 1)^N is at most (2^w)^N = 2^(wN)",
								"(2 ^ w - 1) ^ N ≤ 2 ^ (w * N)",
								ByArith(
									nat_order.PowBaseMonotone.At(perIndex, no.TermAs[Nat]("2 ^ w"), N),
									nat_arith.PowPow.At(no.TermAs[Nat]("2"), w, N)))
							two := no.Have(
								"w is at least two",
								"2 ≤ w",
								ByArith(positive, larger))
							twice := no.Have(
								"so wN is at least 2N",
								"2 * N ≤ w * N",
								ByArith(two))
							exponent := no.Have(
								"so N + card J + wN is at most 2wN",
								"N + card(J) + w * N ≤ 2 * w * N",
								ByArith(fewIndices, twice))
							no.Show(
								"so the product is at most 2^(N + card J + wN) ≤ 2^(2wN)",
								ByArith(
									product,
									base,
									nat_arith.PowAdd.At(no.TermAs[Nat]("2"), no.TermAs[Nat]("N + card(J)"), no.TermAs[Nat]("w * N")),
									nat_order.PowTwoMonotone.At(no.TermAs[Nat]("N + card(J) + w * N"), no.TermAs[Nat]("2 * w * N")),
									exponent))
						})
				}))
			arg.Show(
				"the tuples are finitely many, at most 2^(2wN)",
				By(finiteTuples, within))
		}),
})}
