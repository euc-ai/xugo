package nat_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// HasSizeIndexedFunctions is the multiplication principle for varying
// finite factors. Each fresh coordinate contributes its own factor,
// and with no active coordinates the prescribed function is unique.
var HasSizeIndexedFunctions = hasSizeIndexedFunctionsThm{family.Add(registry.ProofEntry{
	Name: "HasSizeIndexedFunctions",
	Key:  "prop_6bdf8ff2c935957c",
	Build: family.Sections(Statement{
		Binders: "∀J:set(I). ∀z:(I → A). ∀X:(I → set(A)).",
		Hypotheses: []string{
			"finite(J)",
			"∀i:I. i ∈ J ⇒ finite(X(i))",
		},
		Conclusion: "has_size(indexed_functions(J, z, X), product(J, λi:I. card(X(i))))",
		Abbrev: Abbrev{
			{Name: "extend", Text: "λi:I. λv:A. λg:(I → A). λj:I. COND(j = i, v, g(j))"},
			{Name: "extensions", Text: "λi:I. λS:set(I). " +
				"    {«extend»(i, v, g) | v:A, g:(I → A) | v ∈ X(i) ∧ g ∈ indexed_functions(S, z, X)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		extensions := ctx.Lemma(Statement{
			Binders:    "∀S:set(I). ∀z:(I → A). ∀X:(I → set(A)). ∀i:I.",
			Hypotheses: []string{"i ∉ S"},
			Conclusion: "indexed_functions(insert(i, S), z, X) = «extensions»(i, S)",
		}, func(
			a *Argument,
			S *Expr[Set[I]],
			z *Expr[Fun[I, A]],
			X *Arrow[I, Set[A]],
			i *Expr[I],
			fresh Fact,
		) {
			a.Do(Simp(Fwd(set_basic.Extension)))
			a.FixAs[Fun[I, A]]("f")
			a.Iff()
			a.Forward(
				"split off the value at the new coordinate",
				func(b *Argument, inBigger Fact) {
					values := b.Unfolded(inBigger, indexed_functions.IndexedFunctionsDef)
					atI := b.Have(
						"the value at i belongs to its factor",
						"f(i) ∈ X(i)",
						BySets(values))
					onOld := b.Have(
						"resetting i to z(i) gives a normalized map on S",
						"«extend»(i, z(i), f) ∈ indexed_functions(S, z, X)",
						Unfold(indexed_functions.IndexedFunctionsDef),
						BySets(fresh, values))
					b.Show(
						"the value and reset map exhibit f as an extension",
						BySets(atI, onOld))
				})
			a.Backward(
				"extend a map by an independent value at i",
				func(b *Argument, fromFactors Fact) {
					_, _, factors := b.Obtain2As[A, Fun[I, A]](
						"choose the value and the map on S",
						"∃v:A. ∃g:(I → A). v ∈ X(i) ∧ g ∈ indexed_functions(S, z, X) ∧ f = «extend»(i, v, g)",
						BySets(fromFactors))
					parts := b.Conjuncts(
						factors,
						"the value is in its factor",
						"the map is normalized on S",
						"f is the extension")
					values := b.Unfolded(parts[1], indexed_functions.IndexedFunctionsDef)
					b.Show(
						"the extension lies in each factor and follows z elsewhere",
						Unfold(indexed_functions.IndexedFunctionsDef),
						BySets(fresh, parts[0], values, parts[2]))
				})
		})

		unique := ctx.Lemma(Statement{
			Binders:    "∀S:set(I). ∀z:(I → A). ∀X:(I → set(A)). ∀i:I.",
			Hypotheses: []string{"i ∉ S"},
			Conclusion: "∀v w:A. ∀g h:(I → A). " +
				"    v ∈ X(i) ∧ " +
				"    g ∈ indexed_functions(S, z, X) ∧ " +
				"    w ∈ X(i) ∧ " +
				"    h ∈ indexed_functions(S, z, X) ∧ " +
				"    «extend»(i, v, g) = «extend»(i, w, h) ⇒ " +
				"    v = w ∧ g = h",
		}, func(
			a *Argument,
			S *Expr[Set[I]],
			z *Expr[Fun[I, A]],
			X *Arrow[I, Set[A]],
			i *Expr[I],
			fresh Fact,
		) {
			a.FixAs[A]("v")
			a.FixAs[A]("w")
			g := a.FixAs[Fun[I, A]]("g")
			h := a.FixAs[Fun[I, A]]("h")
			same := a.Assume()
			atEach := a.Have(
				"equal extensions agree pointwise",
				"∀j:I. COND(j = i, v, g(j)) = COND(j = i, w, h(j))",
				By(Normalized, same))
			a.Do(SplitConj(
				Case(
					"evaluate the extensions at i",
					BySets(atEach.At(i))),
				Case(
					"on S they agree with the original maps",
					Derive(func(b *Argument) {
						onS := b.Have(
							"every coordinate of S is different from i",
							"∀j:I. j ∈ S ⇒ g(j) = h(j)",
							b.ForEach(func(j *Expr[I]) Action {
								return Derive(func(c *Argument) {
									inS := c.Assume()
									c.Show(
										"evaluate the extensions away from i",
										BySets(fresh, inS, atEach.At(j)))
								})
							}))
						b.Show(
							"the normalized maps are determined by their values on S",
							By(same, onS, indexed_functions.IndexedFunctionsExtensional.At(S, z, X, g, h)))
					})),
			))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			J *Expr[Set[I]],
			z *Expr[Fun[I, A]],
			X *Arrow[I, Set[A]],
			finiteJ, finiteFactors Fact,
		) {
			a.Show(
				"induct over the finite index set",
				ByInduction(finite_set.FiniteInductFresh, finiteJ, Generalizing(finiteFactors),
					Case(
						"with no coordinates there is one map and the product is 1",
						Derive(func(b *Argument) {
							b.Assume()
							product := b.Have(
								"the empty product is one",
								"product(∅, λi:I. card(X(i))) = 1",
								By(NatProductClauses))
							singleton := b.TermAs[Set[Fun[I, A]]]("{z}")
							b.Show(
								"the size of the singleton matches the empty product",
								Simp(Fwd(indexed_functions.IndexedFunctionsEmpty)),
								product.Rw(),
								By(
									cardinality.HasSizeDef.At(singleton, b.TermAs[Nat]("1")),
									cardinality.CardSing.At(z),
									finite_set.FiniteSing.At(z)))
						})),
					Case(
						"a fresh coordinate adds a choice from its own factor",
						Derive(func(b *Argument) {
							i := b.FixAs[I]("i")
							S := b.FixAs[Set[I]]("S")
							parts := b.Conjuncts(
								b.Assume(),
								"the size formula on S",
								"i is new",
								"S is finite")
							factors := b.Assume()
							oldFactors := b.Have(
								"all old factors remain finite",
								"∀j:I. j ∈ S ⇒ finite(X(j))",
								b.ForEach(func(j *Expr[I]) Action {
									return Derive(func(c *Argument) {
										inS := c.Assume()
										c.Show(
											"j lies in the enlarged index set",
											BySets(inS, factors.At(j)))
									})
								}))
							oldSize := b.Have(
								"the induction hypothesis counts maps on S",
								"has_size(indexed_functions(S, z, X), product(S, λj:I. card(X(j))))",
								By(parts[0], oldFactors))
							newSize := b.Have(
								"the new factor is finite, so it has size card(X(i))",
								"has_size(X(i), card(X(i)))",
								BySets(
									factors.At(i),
									cardinality.HasSizeDef.At(b.TermAs[Set[A]]("X(i)"), b.TermAs[Nat]("card(X(i))"))))
							enlarged := b.Have(
								"the independent choices give the product of the two sizes",
								"has_size(«extensions»(i, S), card(X(i)) * product(S, λj:I. card(X(j))))",
								By(
									newSize,
									oldSize,
									parts[1],
									At(unique, S, z, X, i),
									cardinality.HasSizeProductImage.At(
										b.TermAs[Fun2[A, Fun[I, A], Fun[I, A]]]("«extend»(i)"),
										b.TermAs[Set[A]]("X(i)"),
										b.TermAs[Set[Fun[I, A]]]("indexed_functions(S, z, X)"),
										b.TermAs[Nat]("card(X(i))"),
										b.TermAs[Nat]("product(S, λj:I. card(X(j)))"))))
							image := b.Have(
								"the assembled maps are exactly the enlarged family",
								"indexed_functions(insert(i, S), z, X) = «extensions»(i, S)",
								By(parts[1], At(extensions, S, z, X, i)))
							product := b.Have(
								"the product picks up the factor at i",
								"product(insert(i, S), λj:I. card(X(j))) = card(X(i)) * product(S, λj:I. card(X(j)))",
								BySets(parts[1], parts[2], NatProductClauses))
							b.Show(
								"substitute the size and the set of extensions",
								By(enlarged, image, product))
						})),
				))
		})
	}),
})}

// SmallSubsetFamilyCount — indices naming distinct subsets of a finite set R, each holding at least
// one and at most m elements of R, are finitely many, at most card(R)^m of them. The elements of a
// subset, listed and padded with the first of them to length m, are the letters of a word of length
// m over R; a word so chosen for each index tells the indices apart, and the words of length m over
// R are card(R)^m (WordCount).
var SmallSubsetFamilyCount = smallSubsetFamilyCountThm{family.Add(registry.ProofEntry{
	Name: "SmallSubsetFamilyCount",
	Key:  "prop_86202eafb8e1af0f",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). ∀X₀:set(C). ∀rows:(C → set(A)). ∀m:num.",
		Hypotheses: []string{
			"finite(R)",
			"∀x:C. x ∈ X₀ ⇒ rows(x) ≠ ∅ ∧ rows(x) ⊆ R ∧ card(rows(x)) ≤ m",
			"injective_on(X₀, rows)",
		},
		Conclusion: "finite(X₀) ∧ card(X₀) ≤ card(R) ^ m",
		Abbrev: Abbrev{
			{Name: "words", Text: "indexed_functions({i:num | i < m}, λi:num. εa:A. a ∈ R, λi:num. R)"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			X0 *Expr[Set[C]],
			rows *Arrow[C, Set[A]],
			m *Expr[Nat],
			finiteR, descriptors, distinct Fact,
		) {
			below := a.TermAs[Set[Nat]]("{i:num | i < m}")
			words := a.TermAs[Set[Fun[Nat, A]]]("«words»")
			listed := a.Have(
				"the records of a descriptor are the letters of a word of length m over R",
				"∀x:C. x ∈ X₀ ⇒ ∃w:(num → A). w ∈ «words» ∧ image(w, {i:num | i < m}) = rows(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[C]("x")
					inX := b.Assume()
					given := b.Conjuncts(
						GroupPremises(inX, descriptors.At(x)),
						"x holds a record",
						"its records lie in R",
						"and they are at most m")
					held := b.TermAs[Set[A]]("rows(x)")
					finiteRows := b.Have(
						"x holds finitely many records, lying in R",
						"finite(rows(x))",
						By(given[1], finiteR, finite_set.FiniteSubset.At(held, R)))
					_, enumerated := b.ObtainAs[Fun[Nat, A]](
						"list the records of x as f(0), f(1), …, below card(rows(x))",
						"∃f:(num → A). "+
							"    (∀i:num. i < card(rows(x)) ⇒ f(i) ∈ rows(x)) ∧ "+
							"    (∀y:A. y ∈ rows(x) ⇒ ∃i:num. i < card(rows(x)) ∧ f(i) = y)",
						By(finiteRows, num_segment.FiniteEnumeration.At(held)))
					first := b.Have(
						"the list has a first entry, x holding a record",
						"0 < card(rows(x))",
						By(finiteRows, given[0], cardinality.CardEqZero.At(held), nat_order.PosIffNonzero))
					padded := b.TermAs[Fun[Nat, A]]("λi:num. COND(i < card(rows(x)), f(i), f(0))")
					entries := b.Have(
						"padding the list with its first entry keeps every entry a record of x",
						"∀i:num. COND(i < card(rows(x)), f(i), f(0)) ∈ rows(x)",
						By(first, enumerated))
					inside := b.Have(
						"the list fits in length m",
						"∀i:num. i < card(rows(x)) ⇒ i < m",
						By(given[2], nat_order.LessThanLessEqTrans))
					spelled := b.Have(
						"so its first m entries are the records of x",
						"image(λi:num. COND(i < card(rows(x)), f(i), f(0)), {i:num | i < m}) = rows(x)",
						BySets(entries, inside, enumerated))
					word := b.TermAs[Fun[Nat, A]](
						"override_on({i:num | i < m}, λi:num. COND(i < card(rows(x)), f(i), f(0)), λi:num. εa:A. a ∈ R)")
					agree := b.Have(
						"cut to length m, the padded list is a word that reads it below m",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i < m}"},
							Conclusion: "override_on({i:num | i < m}, " +
								"    λi:num. COND(i < card(rows(x)), f(i), f(0)), " +
								"    λi:num. εa:A. a ∈ R, " +
								"    i) = " +
								"COND(i < card(rows(x)), f(i), f(0))",
						},
						By(functions.OverrideOnDef))
					b.Take(word)
					b.Show(
						"that word lies over R, and its letters are the records of x",
						SplitConj(
							Case(
								"its letters are records of x, so of R",
								BySets(entries, given[1], indexed_functions.OverrideIndexedFunctions)),
							Case(
								"and it spells the records of x",
								By(agree, spelled, set_image.ImageCongruence.At(word, padded, below)))))
				}))
			count := a.Have(
				"the words of length m over R are card(R)^m",
				"finite(«words») ∧ card(«words») = card(R) ^ m",
				By(
					finiteR,
					num_segment.FiniteBelowStrict.At(m),
					num_segment.CardBelowStrict.At(m),
					indexed_functions.WordCount.At(below, R, a.TermAs[A]("εa:A. a ∈ R"))))
			W, chosen := a.ObtainAs[Fun[C, Fun[Nat, A]]](
				"choose such a word W(x) for every descriptor x",
				"∃W:(C → num → A). ∀x:C. x ∈ X₀ ⇒ W(x) ∈ «words» ∧ image(W(x), {i:num | i < m}) = rows(x)",
				By(listed))
			apart := a.Have(
				"distinct descriptors get distinct words, the "+
					"letters of a word being the records of its descriptor",
				"injective_on(X₀, W)",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(functions.InjectiveOnDef)))
					x := b.FixAs[C]("x")
					y := b.FixAs[C]("y")
					same := b.Assume()
					sameRows := b.Have(
						"x and y hold the letters of one word",
						"rows(x) = rows(y)",
						By(chosen.At(x), chosen.At(y), same))
					b.Show(
						"so they are one descriptor",
						By(sameRows, distinct, same, functions.InjectiveOnDef))
				}))
			inWords := a.Have(
				"the chosen words are words of length m over R",
				"image(W, X₀) ⊆ «words»",
				BySets(chosen))
			bounded := a.Have(
				"so they are finitely many, at most card(R)^m",
				"finite(image(W, X₀)) ∧ card(image(W, X₀)) ≤ card(R) ^ m",
				By(
					inWords,
					count,
					nat_order.LessEqRefl,
					cardinality.BoundedCountOfSubset.At(
						a.TermAs[Set[Fun[Nat, A]]]("image(W, X₀)"),
						words,
						a.TermAs[Nat]("card(R) ^ m"))))
			finiteX := a.Have(
				"the descriptors are finitely many, distinct descriptors having distinct words",
				"finite(X₀)",
				By(apart, bounded, finite_set.FiniteImageInjEq.At(W, X0)))
			a.Show(
				"and as many as their words",
				By(Normalized, finiteX, bounded, apart, cardinality.CardImageInj.At(W, X0)))
		}),
})}
