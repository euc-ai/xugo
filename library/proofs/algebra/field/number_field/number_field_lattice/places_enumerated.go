// places_enumerated.go — the archimedean places listed: the real places
// first, the complex places after them, and [K:ℚ] = s + 2t.

package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// PlacesEnumerated — the archimedean places of a number field inside ℂ are
// listed as s real places p(0), …, p(s − 1) followed by t complex places
// p(s), …, p(s + t − 1), with [K:ℚ] = s + 2t, and a product over the places
// is the product along the list. The real and the complex places are
// finitely many and disjoint, each kind is enumerated without repetition,
// and counting the embeddings place by place — a real place once, a complex
// place with its conjugate twice — gives [K:ℚ] = s + 2t.
var PlacesEnumerated = placesEnumeratedThm{family.Add(registry.ProofEntry{
	Name: "PlacesEnumerated",
	Key:  "prop_6bcb42bc157fce07",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "∃s t:num. ∃p:(num → complex → complex). " +
			"    nf_degree(K) = s + 2 * t ∧ " +
			"    (∀i:num. i < s ⇒ p(i) ∈ nf_arch(K) ∧ nf_mult(p(i)) = 1) ∧ " +
			"    (∀l:num. l < t ⇒ p(s + l) ∈ nf_arch(K) ∧ nf_mult(p(s + l)) = 2) ∧ " +
			"    (∀u:(complex → complex). " +
			"        u ∈ nf_arch(K) ⇒ (∃i:num. i < s ∧ u = p(i)) ∨ (∃l:num. l < t ∧ u = p(s + l))) ∧ " +
			"    (∀f:((complex → complex) → real). " +
			"        Π_{u∈nf_arch(K)} f(u) = (Π_{i<s} f(p(i))) * Π_{l<t} f(p(s + l)))",
		Abbrev: Abbrev{
			{Name: "list", Text: "λi:num. " +
				"    COND(i < card(nf_real_places(K)), e(i), d(i - card(nf_real_places(K))))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		type place = Fun[Complex, Complex]
		embeddings := a.Have(
			"there are [K:ℚ] embeddings into ℂ",
			"finite(nf_embeddings(K)) ∧ card(nf_embeddings(K)) = nf_degree(K)",
			By(host, number_field_places.EmbeddingCount.At(K)))
		inside := a.Conjuncts(
			ArchPlaces.At(K),
			"the places are embeddings",
			"each embedding or its conjugate is a place")[0]
		weights := a.Have(
			"every place has weight 1 or 2",
			"∀u:(complex → complex). nf_mult(u) = 1 ∨ nf_mult(u) = 2",
			By(NfMultDef))
		complexPlaces, complexDef := a.LetAs[Set[place]](
			"C", "{u:complex → complex | u ∈ nf_arch(K) ∧ nf_mult(u) = 2}")
		distinct := a.Have(
			"no place has both weights",
			"∀u:(complex → complex). nf_mult(u) = 1 ⇒ nf_mult(u) ≠ 2",
			Derive(func(b *Argument) {
				b.FixAs[place]("u")
				single := b.Assume()
				b.Show(
					"1 ≠ 2",
					ByArith(single))
			}))
		partition := a.Have(
			"the places are the real ones and the complex ones, and no place is both",
			"nf_real_places(K) ∪ C = nf_arch(K) ∧ disjoint(nf_real_places(K), C)",
			BySets(weights, distinct, complexDef, NfRealPlacesDef))
		finite := a.Have(
			"there are finitely many of each",
			"finite(nf_real_places(K)) ∧ finite(C)",
			BySets(embeddings, inside, complexDef, NfRealPlacesDef, finite_set.FiniteSubset))
		realPlaces := a.TermAs[Set[place]]("nf_real_places(K)")
		e, realList := a.UnpackAs[Fun[Nat, place]](
			GroupPremises(finite, num_segment.FiniteEnumeration.At(realPlaces)), "e")
		d, complexList := a.UnpackAs[Fun[Nat, place]](
			GroupPremises(finite, num_segment.FiniteEnumeration.At(complexPlaces)), "d")
		realImage := a.Have(
			"e lists the real places",
			"image(e, {i:num | i < card(nf_real_places(K))}) = nf_real_places(K)",
			BySets(realList))
		complexImage := a.Have(
			"d lists the complex places",
			"image(d, {l:num | l < card(C)}) = C",
			BySets(complexList))

		one := a.TermAs[Fun[place, Real]]("λu:(complex → complex). &1")
		weighted := a.TermAs[Fun[place, Real]]("λu:(complex → complex). &nf_mult(u) * &1")
		counted := a.Have(
			"counting the embeddings by their places",
			"Σ_{u∈nf_embeddings(K)} &1 = Σ_{u∈nf_arch(K)} &nf_mult(u) * &1",
			By(host, ArchSum.At(K, one)))
		realWeight := a.Have(
			"a real place has weight 1",
			"∀u:(complex → complex). u ∈ nf_real_places(K) ⇒ &nf_mult(u) * &1 = &1",
			Derive(func(b *Argument) {
				b.FixAs[place]("u")
				real := b.Assume()
				b.Show(
					"its weight is 1",
					ByArith(b.Have(
						"u is a place of weight 1",
						"nf_mult(u) = 1",
						BySets(real, NfRealPlacesDef))))
			}))
		complexWeight := a.Have(
			"a complex place has weight 2",
			"∀u:(complex → complex). u ∈ C ⇒ &nf_mult(u) * &1 = &2",
			Derive(func(b *Argument) {
				b.FixAs[place]("u")
				complexPlace := b.Assume()
				b.Show(
					"its weight is 2",
					ByArith(b.Have(
						"u is a place of weight 2",
						"nf_mult(u) = 2",
						BySets(complexPlace, complexDef))))
			}))
		realCount := a.Have(
			"a real place counts once",
			"Σ_{u∈nf_real_places(K)} &nf_mult(u) * &1 = &card(nf_real_places(K))",
			By(
				finite,
				realWeight,
				real_sum.Congruence.At(realPlaces, weighted, one),
				real_sum.CardAsSum.At(realPlaces)))
		complexCount := a.Have(
			"a complex place counts twice",
			"Σ_{u∈C} &nf_mult(u) * &1 = &card(C) * &2",
			By(
				finite,
				complexWeight,
				real_sum.Congruence.At(
					complexPlaces, weighted, a.TermAs[Fun[place, Real]]("λu:(complex → complex). &2")),
				real_sum.Const.At(complexPlaces, a.TermAs[Real]("&2"))))
		degree := a.Have(
			"so [K:ℚ] = s + 2t",
			"nf_degree(K) = card(nf_real_places(K)) + 2 * card(C)",
			ByArith(
				embeddings,
				counted,
				realCount,
				complexCount,
				real_sum.CardAsSum.At(a.TermAs[Set[place]]("nf_embeddings(K)")),
				GroupPremises(partition, finite, real_sum.Union.At(realPlaces, complexPlaces, weighted))))

		reindexed := a.Have(
			"a product over a set listed without repetition is the product along the list",
			Statement{
				Binders: "∀q:(num → complex → complex). ∀n:num. ∀f:((complex → complex) → real).",
				Hypotheses: []string{
					"injective_on({i:num | i < n}, q)",
				},
				Conclusion: "Π_{u∈image(q, {i:num | i < n})} f(u) = Π_{i<n} f(q(i))",
			},
			Simp(Fwd(real_product.RealProductDef)),
			By(monoidal.Image, real_ring.MonoidalMul, functions.ComposeApply))

		a.Take(a.TermAs[Nat]("card(nf_real_places(K))"))
		a.Take(a.TermAs[Nat]("card(C)"))
		a.Take(a.TermAs[Fun[Nat, place]]("«list»"))
		realEntries := a.Have(
			"the list begins with the real places",
			"∀i:num. i < card(nf_real_places(K)) ⇒ «list»(i) = e(i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				below := b.Assume()
				b.Show(
					"below s the list reads e",
					ByArith(below))
			}))
		complexEntries := a.Have(
			"and continues with the complex places",
			"∀l:num. «list»(card(nf_real_places(K)) + l) = d(l)",
			a.ForEach(func(l *Expr[Nat]) Action { return ByArith() }))
		listedReal := a.Have(
			"the first s entries are real places",
			"∀i:num. i < card(nf_real_places(K)) ⇒ «list»(i) ∈ nf_arch(K) ∧ nf_mult(«list»(i)) = 1",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				below := b.Assume()
				inR := b.Have(
					"e(i) is a real place",
					"e(i) ∈ nf_real_places(K)",
					By(below, realList))
				b.Show(
					"and the list reads e(i) there",
					By(
						GroupPremises(below, realEntries),
						b.Have(
							"a real place is a place of weight 1",
							"e(i) ∈ nf_arch(K) ∧ nf_mult(e(i)) = 1",
							BySets(inR, NfRealPlacesDef))))
			}))
		listedComplex := a.Have(
			"the next t entries are complex places",
			Statement{
				Binders: "∀l:num.",
				Hypotheses: []string{
					"l < card(C)",
				},
				Conclusion: "«list»(card(nf_real_places(K)) + l) ∈ nf_arch(K) ∧ " +
					"nf_mult(«list»(card(nf_real_places(K)) + l)) = 2",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("l")
				below := b.Assume()
				inC := b.Have(
					"d(l) is a complex place",
					"d(l) ∈ C",
					By(below, complexList))
				b.Show(
					"and the list reads d(l) there",
					By(
						complexEntries,
						b.Have(
							"a complex place is a place of weight 2",
							"d(l) ∈ nf_arch(K) ∧ nf_mult(d(l)) = 2",
							BySets(inC, complexDef))))
			}))
		covered := a.Have(
			"every place is listed",
			Statement{
				Binders: "∀u:(complex → complex).",
				Hypotheses: []string{
					"u ∈ nf_arch(K)",
				},
				Conclusion: "(∃i:num. i < card(nf_real_places(K)) ∧ u = «list»(i)) ∨ " +
					"(∃l:num. l < card(C) ∧ u = «list»(card(nf_real_places(K)) + l))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[place]("u")
				place := b.Assume()
				b.Cases(b.Term("nf_mult(u) = 1"))
				b.When(
					"a place of weight 1 is real, so e lists it",
					func(c *Argument, single Fact) {
						inR := c.Have(
							"u is a real place",
							"u ∈ nf_real_places(K)",
							BySets(place, single, NfRealPlacesDef))
						i, at := c.UnpackAs[Nat](
							GroupPremises(inR, c.Conjuncts(
								realList,
								"e lists real places",
								"e reaches every real place",
								"e is one-to-one")[1].At(u)),
							"i")
						c.Show(
							"it is «list»(i) for the i with e(i) = u",
							By(at, realEntries.At(i)))
					})
				b.Otherwise(
					"a place of weight 2 is complex, so d lists it",
					func(c *Argument, notSingle Fact) {
						inC := c.Have(
							"u is a complex place",
							"u ∈ C",
							BySets(place, notSingle, weights.At(u), complexDef))
						l, at := c.UnpackAs[Nat](
							GroupPremises(inC, c.Conjuncts(
								complexList,
								"d lists complex places",
								"d reaches every complex place",
								"d is one-to-one")[1].At(u)),
							"l")
						c.Show(
							"it is «list»(s + l) for the l with d(l) = u",
							By(at, complexEntries.At(l)))
					})
			}))
		products := a.Have(
			"a product over the places is the product along the list",
			"∀f:((complex → complex) → real). "+
				"    Π_{u∈nf_arch(K)} f(u) = "+
				"    (Π_{i<card(nf_real_places(K))} f(«list»(i))) * "+
				"    Π_{l<card(C)} f(«list»(card(nf_real_places(K)) + l))",
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[place, Real]]("f")
				realBelow := b.TermAs[Set[Nat]]("{i:num | i < card(nf_real_places(K))}")
				complexBelow := b.TermAs[Set[Nat]]("{l:num | l < card(C)}")
				union := b.Have(
					"the places split into the real and the complex ones",
					"Π_{u∈nf_arch(K)} f(u) = (Π_{u∈nf_real_places(K)} f(u)) * Π_{u∈C} f(u)",
					By(
						partition,
						GroupPremises(partition, finite, real_product.Union.At(realPlaces, complexPlaces, f))))
				realPart := b.Have(
					"the real part read along e is read along the list",
					"Π_{u∈nf_real_places(K)} f(u) = Π_{i<card(nf_real_places(K))} f(«list»(i))",
					By(
						realImage,
						realList,
						reindexed.At(e, b.TermAs[Nat]("card(nf_real_places(K))"), f),
						realEntries,
						real_product.Congruence.At(
							realBelow,
							b.TermAs[Fun[Nat, Real]]("λi:num. f(e(i))"),
							b.TermAs[Fun[Nat, Real]]("λi:num. f(«list»(i))"))))
				complexPart := b.Have(
					"the complex part read along d is read along the list from s on",
					"Π_{u∈C} f(u) = Π_{l<card(C)} f(«list»(card(nf_real_places(K)) + l))",
					By(
						complexImage,
						complexList,
						reindexed.At(d, b.TermAs[Nat]("card(C)"), f),
						complexEntries,
						real_product.Congruence.At(
							complexBelow,
							b.TermAs[Fun[Nat, Real]]("λl:num. f(d(l))"),
							b.TermAs[Fun[Nat, Real]]("λl:num. f(«list»(card(nf_real_places(K)) + l))"))))
				b.Show(
					"so the product over the places is the product along the list",
					By(union, realPart, complexPart))
			}))
		a.Show(
			"the list has these properties",
			By(degree, listedReal, listedComplex, covered, products))
	}),
})}
