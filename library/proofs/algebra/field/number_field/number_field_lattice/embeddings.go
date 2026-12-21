// embeddings.go — the embeddings of a number field in ℂ and its
// archimedean places: an integral basis of the right size, complex
// conjugation on the embeddings, the chosen set of places, and a sum over
// the embeddings read as a weighted sum over the places.

package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ArchPlaces — the archimedean places are embeddings, one from each
// conjugate pair: every embedding or its conjugate is a place, and an
// embedding that is a place together with its conjugate is real. Such a
// set exists — keep an embedding exactly when the choice made from its
// pair {u, ū} falls on it; the pair of ū is the pair of u, so the two
// choices agree, and both members are kept only when u = ū — and the
// places are the set the definition chooses.
var ArchPlaces = archPlacesThm{family.Add(registry.ProofEntry{
	Name: "ArchPlaces",
	Key:  "prop_39518497d0fdf7ce",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Conclusion: "nf_arch(K) ⊆ nf_embeddings(K) ∧ " +
			"(∀u:(complex → complex). " +
			"    u ∈ nf_embeddings(K) ⇒ " +
			"    (u ∈ nf_arch(K) ∨ (λx:complex. conj(u(x))) ∈ nf_arch(K)) ∧ " +
			"    (u ∈ nf_arch(K) ∧ (λx:complex. conj(u(x))) ∈ nf_arch(K) ⇒ ∀x:complex. im(u(x)) = &0))",
		Abbrev: Abbrev{
			{Name: "kept", Text: "{u:(complex → complex) | " +
				"    u ∈ nf_embeddings(K) ∧ (εv:(complex → complex). v = u ∨ v = (λx:complex. conj(u(x)))) = u}"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]]) {
		pairs := a.Have(
			"conjugating twice gives back u, so the pair {ū, ū̄} is the pair {u, ū}",
			"∀u:(complex → complex). "+
				"    (λv:(complex → complex). "+
				"        v = (λx:complex. conj(u(x))) ∨ v = (λx:complex. conj(conj(u(x))))) = "+
				"    (λv:(complex → complex). v = u ∨ v = (λx:complex. conj(u(x))))",
			By(complex_field.ConjConj))
		places := a.Have(
			"keeping the choice from each conjugate pair gives such a set",
			"∃T:set(complex → complex). "+
				"    T ⊆ nf_embeddings(K) ∧ "+
				"    (∀u:(complex → complex). "+
				"        u ∈ nf_embeddings(K) ⇒ "+
				"        (u ∈ T ∨ (λx:complex. conj(u(x))) ∈ T) ∧ "+
				"        (u ∈ T ∧ (λx:complex. conj(u(x))) ∈ T ⇒ ∀x:complex. im(u(x)) = &0))",
			Derive(func(b *Argument) {
				b.Take(b.TermAs[Set[Fun[Complex, Complex]]]("«kept»"))
				inside := b.Have(
					"a kept embedding is an embedding",
					"«kept» ⊆ nf_embeddings(K)",
					BySets())
				eachPair := b.Have(
					"from each pair one member is kept, and both only when the embedding is real",
					Statement{
						Binders: "∀u:(complex → complex).",
						Hypotheses: []string{
							"u ∈ nf_embeddings(K)",
						},
						Conclusion: "(u ∈ «kept» ∨ (λx:complex. conj(u(x))) ∈ «kept») ∧ " +
							"(u ∈ «kept» ∧ (λx:complex. conj(u(x))) ∈ «kept» ⇒ ∀x:complex. im(u(x)) = &0)",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[Fun[Complex, Complex]]("u")
						embedding := c.Assume()
						conjugate := c.Have(
							"ū is an embedding",
							"(λx:complex. conj(u(x))) ∈ nf_embeddings(K)",
							By(embedding, number_field_places.ConjugateEmbedding.At(K, u)))
						candidate := c.Have(
							"u is a member of its pair",
							"∃v:(complex → complex). v = u ∨ v = (λx:complex. conj(u(x)))",
							Derive(func(d *Argument) {
								d.Take(u)
								d.Show(
									"u is u",
									Basic())
							}))
						chosen := c.Have(
							"so the choice from the pair is u or ū",
							"(εv:(complex → complex). v = u ∨ v = (λx:complex. conj(u(x)))) = u ∨ "+
								"(εv:(complex → complex). v = u ∨ v = (λx:complex. conj(u(x)))) = (λx:complex. conj(u(x)))",
							By(candidate))
						oneKept := c.Have(
							"the chosen member of the pair is kept, since ū's pair makes the same choice",
							"u ∈ «kept» ∨ (λx:complex. conj(u(x))) ∈ «kept»",
							By(pairs.At(u), embedding, conjugate, chosen))
						bothReal := c.Have(
							"if both are kept the two choices are u and ū at once, so u is real",
							"u ∈ «kept» ∧ (λx:complex. conj(u(x))) ∈ «kept» ⇒ ∀x:complex. im(u(x)) = &0",
							Derive(func(d *Argument) {
								both := d.Assume()
								fixed := d.Have(
									"the choice is both u and ū, so ū = u",
									"(λx:complex. conj(u(x))) = u",
									By(pairs.At(u), both))
								d.Show(
									"a number equal to its conjugate has no imaginary part",
									Derive(func(e *Argument) {
										e.FixAs[Complex]("x")
										point := e.Have(
											"at x, conj(u(x)) = u(x)",
											"conj(u(x)) = u(x)",
											By(Normalized, fixed))
										e.Show(
											"im(u(x)) = −im(u(x))",
											ByArith(point, complex_field.PartsConj.At(e.TermAs[Complex]("u(x)"))))
									}))
							}))
						c.Show(
							"both clauses hold",
							By(oneKept, bothReal))
					}))
				b.Show(
					"the kept embeddings are such a set",
					By(inside, eachPair))
			}))
		a.Show(
			"the places are the set the definition chooses among these",
			By(HilbertDenoted, places, NfArchDef.At(K)))
	}),
})}

// ArchSum — a function on the embeddings that does not see complex
// conjugation sums over the embeddings as its weighted sum over the
// places, each complex place counted twice. The embeddings that are not
// places are the conjugates of the complex places, met once each, so the
// sum over the embeddings is the sum over the places plus the sum over the
// complex places — which is the sum over the places weighted by
// nf_mult.
var ArchSum = archSumThm{family.Add(registry.ProofEntry{
	Name: "ArchSum",
	Key:  "prop_704fd020d1f1d2a7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀f:((complex → complex) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ f(λx:complex. conj(u(x))) = f(u)",
		},
		Conclusion: "Σ_{u∈nf_embeddings(K)} f(u) = Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * f(u)",
		Abbrev: Abbrev{
			{Name: "conjugate", Text: "λu:(complex → complex). λx:complex. conj(u(x))"},
			{Name: "complexPlaces", Text: "{u:(complex → complex) | " +
				"    u ∈ nf_arch(K) ∧ ¬(∀x:complex. im(u(x)) = &0)}"},
			{Name: "others", Text: "nf_embeddings(K) ∖ nf_arch(K)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		f *Arrow[Fun[Complex, Complex], Real],
		host, symmetric Fact,
	) {
		places := a.Conjuncts(
			ArchPlaces.At(K),
			"the places are embeddings",
			"each embedding or its conjugate is a place, both only when real")
		inside, pairs := places[0], places[1]
		finiteEmbeddings := a.Have(
			"there are finitely many embeddings, [K:ℚ] of them",
			"finite(nf_embeddings(K))",
			By(host, number_field_places.EmbeddingCount.At(K)))
		involution := a.Have(
			"conjugating twice gives back the embedding",
			"∀u:(complex → complex). (λx:complex. conj(conj(u(x)))) = u",
			By(complex_field.ConjConj))
		realNumber := a.Have(
			"conjugation fixes a real number",
			"∀z:complex. im(z) = &0 ⇒ conj(z) = z",
			ByArith(complex_field.ComplexEq, complex_field.PartsConj))
		realFixed := a.Have(
			"and so a real embedding",
			"∀u:(complex → complex). (∀x:complex. im(u(x)) = &0) ⇒ (λx:complex. conj(u(x))) = u",
			By(realNumber))
		split := a.Have(
			"the embeddings are the places and the others, finitely many of each",
			"nf_arch(K) ∪ «others» = nf_embeddings(K) ∧ finite(nf_arch(K)) ∧ finite(«others»)",
			BySets(finiteEmbeddings, inside, finite_set.FiniteSubset, finite_set.FiniteDiff))
		disjoint := a.Have(
			"no place is among the others",
			"disjoint(nf_arch(K), «others»)",
			BySets())
		bySplit := a.Have(
			"so the sum over the embeddings splits",
			"Σ_{u∈nf_embeddings(K)} f(u) = Σ_{u∈nf_arch(K)} f(u) + Σ_{u∈«others»} f(u)",
			By(
				disjoint,
				split,
				real_sum.Union.At(
					a.TermAs[Set[Fun[Complex, Complex]]]("nf_arch(K)"),
					a.TermAs[Set[Fun[Complex, Complex]]]("«others»"),
					f)))
		others := a.Have(
			"the other embeddings are the conjugates of the complex places",
			"«others» = image(«conjugate», «complexPlaces»)",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Complex, Complex]]("v")
				vBar := b.TermAs[Fun[Complex, Complex]]("λx:complex. conj(v(x))")
				b.Iff()
				b.Forward(
					"an embedding that is not a place has a place for conjugate, complex since v is not that place",
					func(c *Argument, other Fact) {
						c.Show(
							"v is the conjugate of the complex place v̄",
							BySets(other, pairs.At(v), realFixed.At(vBar), involution.At(v)))
					})
				b.Backward(
					"the conjugate of a complex place is an embedding and not a place",
					func(c *Argument, conjugateOfComplex Fact) {
						c.Show(
							"were it a place, the place it conjugates would be real",
							BySets(conjugateOfComplex, pairs, inside, number_field_places.ConjugateEmbedding))
					})
			}))
		injective := a.Have(
			"conjugation is one-to-one",
			"injective_on(«complexPlaces», «conjugate»)",
			By(functions.InjectiveOnDef, involution))
		conjugated := a.Have(
			"so the sum over the others is the sum of f(ū) over the complex places",
			"Σ_{u∈«others»} f(u) = Σ_{u∈«complexPlaces»} f(λx:complex. conj(u(x)))",
			By(
				others,
				injective,
				real_sum.Image.At(
					a.TermAs[Set[Fun[Complex, Complex]]]("«complexPlaces»"),
					a.TermAs[Fun2[Fun[Complex, Complex], Complex, Complex]]("«conjugate»"),
					f),
				functions.ComposeApply))
		unseen := a.Have(
			"f does not see conjugation on the complex places",
			"∀u:(complex → complex). u ∈ «complexPlaces» ⇒ f(λx:complex. conj(u(x))) = f(u)",
			BySets(symmetric, inside))
		complexSum := a.Have(
			"so the others contribute the sum of f over the complex places",
			"Σ_{u∈«others»} f(u) = Σ_{u∈«complexPlaces»} f(u)",
			By(
				unseen,
				conjugated,
				real_sum.Congruence.At(
					a.TermAs[Set[Fun[Complex, Complex]]]("«complexPlaces»"),
					a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). f(λx:complex. conj(u(x)))"),
					f)))
		weights := a.Have(
			"a weight of 2 is f(u) counted once more",
			"∀u:(complex → complex). &nf_mult(u) * f(u) = f(u) + COND(¬(∀x:complex. im(u(x)) = &0), f(u), &0)",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Complex, Complex]]("u")
				b.Cases(b.Term("∀x:complex. im(u(x)) = &0"))
				b.When(
					"a real place has weight 1",
					func(c *Argument, real Fact) {
						c.Show(
							"f(u) = f(u) + 0",
							ByArith(real, NfMultDef.At(u)))
					})
				b.Otherwise(
					"a complex place has weight 2",
					func(c *Argument, complexPlace Fact) {
						two := c.Have(
							"its weight is 2",
							"nf_mult(u) = 2",
							By(complexPlace, NfMultDef.At(u)))
						c.Show(
							"2 f(u) = f(u) + f(u)",
							ByArith(complexPlace, two))
					})
			}))
		a.Show(
			"the weighted sum is the sum over the places plus the sum over the complex places",
			By(
				weights,
				bySplit,
				complexSum,
				split,
				real_sum.Restrict.At(
					a.TermAs[Set[Fun[Complex, Complex]]]("nf_arch(K)"),
					a.TermAs[Fun[Fun[Complex, Complex], Bool]]("λu:(complex → complex). ¬(∀x:complex. im(u(x)) = &0)"),
					f),
				real_sum.Add.At(
					f,
					a.TermAs[Fun[Fun[Complex, Complex], Real]](
						"λu:(complex → complex). COND(¬(∀x:complex. im(u(x)) = &0), f(u), &0)"),
					a.TermAs[Set[Fun[Complex, Complex]]]("nf_arch(K)"))))
	}),
})}
