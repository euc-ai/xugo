// algebraic_extension_embedding.go — a field map from D into a closed field
// extends across an algebraic extension E of D, finite or not, by Zorn's lemma
// on the partial extensions.

package algebraic_closure

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// AlgebraicExtensionEmbedding — a field map from D into a closed field T
// extends across any extension E of D algebraic over D: the pairs of an
// intermediate field and a map of it extending f, ordered by extension, have
// an upper bound along every chain, their union; a maximal one is defined on
// all of E, for it extends to the field adjoining any further element of E
// (AdjoinEmbeddingClosed).
var AlgebraicExtensionEmbedding = algebraicExtensionEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicExtensionEmbedding",
	Key:  "prop_919be7febd3afe09",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀T:field_on(B). ∀D E:set(A). ∀f:(A → B).",
		Hypotheses: []string{
			"algebraically_closed_field(T)",
			"subfield(L, D)",
			"subfield(L, E)",
			"D ⊆ E",
			"∀x:A. x ∈ E ⇒ algebraic_over(L, D, x)",
			"ring_homomorphism(restrict_ring(field_ring(L), D), field_ring(T), f)",
		},
		Conclusion: "∃g:(A → B). " +
			"    ring_homomorphism(restrict_ring(field_ring(L), E), field_ring(T), g) ∧ " +
			"    (∀x:A. x ∈ D ⇒ g(x) = f(x))",
		Abbrev: Abbrev{
			{Name: "partialEmbeddings", Text: "{u:prod(set(A), A → B) | " +
				"    subfield(L, fst(u)) ∧ " +
				"    D ⊆ fst(u) ∧ " +
				"    fst(u) ⊆ E ∧ " +
				"    ring_homomorphism(restrict_ring(field_ring(L), fst(u)), field_ring(T), snd(u)) ∧ " +
				"    (∀x:A. x ∈ D ⇒ snd(u)(x) = f(x))}"},
			{Name: "extends", Text: "λu:prod(set(A), A → B). λv:prod(set(A), A → B). " +
				"    fst(u) ⊆ fst(v) ∧ (∀x:A. x ∈ fst(u) ⇒ snd(u)(x) = snd(v)(x))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		T field.FieldFact[on.T],
		D, E *Expr[Set[A]],
		f *Arrow[A, B],
		closed, subD, subE, nested, algebraic, hom Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("L")
		target := a.TermAs[FieldOps[B]]("T")
		P := a.TermAs[Set[Prod[Set[A], Fun[A, B]]]]("«partialEmbeddings»")
		initial := a.Have(
			"f on D is a partial embedding",
			"(D, f) ∈ «partialEmbeddings»",
			BySets(subD, nested, hom, pairs.Fst, pairs.Snd, set_order.SubsetRefl.At(D)))
		preorder := a.Have(
			"extension of partial embeddings is a preorder",
			"preorder(«extends»)",
			Simp(Fwd(order.Preorder), Fwd(equivalence.ReflexiveDef), Fwd(equivalence.TransitiveDef)),
			BySets())
		upper := a.Have(
			"every chain of partial embeddings has an upper bound",
			Statement{
				Binders: "∀C:set(prod(set(A), A → B)).",
				Hypotheses: []string{
					"C ⊆ «partialEmbeddings»",
					"chain(«extends», C)",
				},
				Conclusion: "∃v:prod(set(A), A → B). v ∈ «partialEmbeddings» ∧ upper_bound(«extends», C, v)",
			},
			Derive(func(b *Argument) {
				C := b.FixAs[Set[Prod[Set[A], Fun[A, B]]]]("C")
				chain := b.Conjuncts(
					b.Assume(),
					"the chain consists of partial embeddings",
					"the embeddings form a chain")
				nonempty := b.Unless(
					b.Term("C = ∅"),
					"the empty chain is bounded by the initial embedding",
					Given(func(c *Argument, empty Fact) {
						c.Take(c.TermAs[Prod[Set[A], Fun[A, B]]]("(D, f)"))
						c.Show(
							"the empty chain has no agreement conditions",
							Simp(Fwd(order.UpperBoundDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							BySets(empty, initial))
					}))
				comparable := b.Unfolded(chain[1], order.ChainDef)
				t, tInC := b.ObtainAs[Prod[Set[A], Fun[A, B]]](
					"choose one member of the nonempty chain",
					"∃t:prod(set(A), A → B). t ∈ C",
					BySets(nonempty))
				domains, domainsDef := b.LetAs[Set[Set[A]]]("domains", "image(λu:prod(set(A), A → B). fst(u), C)")
				U, unionDef := b.LetAs[Set[A]]("U", "⋃domains")
				_, vDef := b.LetAs[Fun[A, B]]("v",
					"λx:A. εy:B. ∃u:prod(set(A), A → B). u ∈ C ∧ x ∈ fst(u) ∧ y = snd(u)(x)")
				vTerm := b.TermAs[Prod[Set[A], Fun[A, B]]]("(U, v)")
				domainOfT := b.TermAs[Set[A]]("fst(t)")
				properties := b.Have(
					"each member of the chain is a partial embedding",
					Statement{
						Binders: "∀u:prod(set(A), A → B).",
						Hypotheses: []string{
							"u ∈ C",
						},
						Conclusion: "subfield(L, fst(u)) ∧ " +
							"D ⊆ fst(u) ∧ " +
							"fst(u) ⊆ E ∧ " +
							"ring_homomorphism(restrict_ring(field_ring(L), fst(u)), field_ring(T), snd(u)) ∧ " +
							"(∀x:A. x ∈ D ⇒ snd(u)(x) = f(x))",
					},
					BySets(chain[0]))
				domainWitness := b.Have(
					"each element of the union lies in a member's domain",
					"∀x:A. x ∈ U ⇔ (∃u:prod(set(A), A → B). u ∈ C ∧ x ∈ fst(u))",
					unionDef.Rw(),
					domainsDef.Rw(),
					Simp(Fwd(set_basic.InUnions), Fwd(set_image.ExistsInImage)),
					Basic())
				domainOf := b.TermAs[Fun[Prod[Set[A], Fun[A, B]], Set[A]]]("λu:prod(set(A), A → B). fst(u)")
				directed := b.Have(
					"of two members of the chain, the larger domain holds both",
					"∀u w:prod(set(A), A → B). u ∈ C ∧ w ∈ C ⇒ ∃Z:set(A). Z ∈ domains ∧ fst(u) ⊆ Z ∧ fst(w) ⊆ Z",
					Derive(func(c *Argument) {
						u := c.FixAs[Prod[Set[A], Fun[A, B]]]("u")
						w := c.FixAs[Prod[Set[A], Fun[A, B]]]("w")
						both := c.Assume()
						inDomains := c.Have(
							"their domains are domains of the chain",
							"fst(u) ∈ domains ∧ fst(w) ∈ domains",
							domainsDef.Rw(),
							By(both, set_image.FunInImage.At(domainOf, C, u), set_image.FunInImage.At(domainOf, C, w)))
						c.Cases(c.Term("fst(u) ⊆ fst(w)"))
						c.When(
							"w's domain holds u's",
							func(d *Argument, smaller Fact) {
								larger := d.TermAs[Set[A]]("fst(w)")
								d.Take(larger)
								d.Show(
									"and its own",
									By(inDomains, smaller, set_order.SubsetRefl.At(larger)))
							})
						c.Otherwise(
							"then u's domain holds w's, the chain comparing the two",
							func(d *Argument, notSmaller Fact) {
								larger := d.TermAs[Set[A]]("fst(u)")
								d.Take(larger)
								d.Show(
									"and its own",
									BySets(inDomains, notSmaller, both, comparable.At(u, w), set_order.SubsetRefl.At(larger)))
							})
					}))
				fields := b.Have(
					"the domains are nonempty as a family, consist of subfields, and are directed",
					"(∃X:set(A). X ∈ domains) ∧ "+
						"(∀X:set(A). X ∈ domains ⇒ subfield(L, X)) ∧ "+
						"(∀X Y:set(A). X ∈ domains ∧ Y ∈ domains ⇒ ∃Z:set(A). Z ∈ domains ∧ X ⊆ Z ∧ Y ⊆ Z)",
					SplitConjAll(
						Case(
							"the domain of t is one",
							Witness(domainOfT),
							domainsDef.Rw(),
							By(tInC, set_image.FunInImage.At(domainOf, C, t))),
						Case(
							"each is a subfield",
							domainsDef.Rw(),
							Simp(Fwd(set_image.ForallInImage)),
							By(properties)),
						Case(
							"two of them lie in the larger",
							domainsDef.Rw(),
							Simp(Fwd(set_image.ForallInImagePair)),
							By(directed, domainsDef))))
				subfieldU := b.Have(
					"the directed union of subfields is a subfield",
					"subfield(L, U)",
					unionDef.Rw(),
					By(fields, field.DirectedUnionSubfield.At(ambient, domains)))
				boundsU := b.Have(
					"the union lies between D and E",
					"D ⊆ U ∧ U ⊆ E",
					BySets(tInC, properties.At(t), properties, domainWitness))
				unionField := b.Have(
					"the union is an intermediate field",
					"subfield(L, U) ∧ D ⊆ U ∧ U ⊆ E",
					By(subfieldU, boundsU))
				agrees := b.Have(
					"the patched map agrees with each embedding on its domain",
					"∀u:prod(set(A), A → B). ∀x:A. u ∈ C ∧ x ∈ fst(u) ⇒ v(x) = snd(u)(x)",
					Derive(func(c *Argument) {
						u := c.FixAs[Prod[Set[A], Fun[A, B]]]("u")
						c.FixAs[A]("x")
						there := c.Assume()
						value := c.Have(
							"a map in the chain gives a value at x",
							"∃y:B. ∃u:prod(set(A), A → B). u ∈ C ∧ x ∈ fst(u) ∧ y = snd(u)(x)",
							Witness(c.TermAs[B]("snd(u)(x)")),
							Witness(u),
							By(there))
						_, chosen := c.ObtainChosen(
							"the chosen value comes from a map in the chain",
							"∃y:B. ∃u:prod(set(A), A → B). u ∈ C ∧ x ∈ fst(u) ∧ y = snd(u)(x)",
							value)
						w, source := c.UnpackAs[Prod[Set[A], Fun[A, B]]](chosen, "w")
						c.Show(
							"comparable embeddings agree on their common domain",
							vDef.Rw(),
							BySets(there, source, comparable.At(u, w)))
					}))
				maps := b.Have(
					"the patched map takes U into T and agrees with f on D",
					"(∀x:A. x ∈ U ⇒ v(x) ∈ T.carrier) ∧ (∀x:A. x ∈ D ⇒ v(x) = f(x))",
					Derive(func(c *Argument) {
						c.Show(
							"read the map on a stage containing the given point",
							SplitConj(
								Case(
									"the stage embeds its domain in T",
									Derive(func(d *Argument) {
										x := d.FixAs[A]("x")
										inU := d.Assume()
										u, stage := d.ObtainAs[Prod[Set[A], Fun[A, B]]](
											"choose a domain containing x",
											"∃u:prod(set(A), A → B). u ∈ C ∧ x ∈ fst(u)",
											By(inU, domainWitness.At(x)))
										stageHom := d.Have(
											"the stage is a homomorphism",
											"ring_homomorphism(restrict_ring(field_ring(L), fst(u)), field_ring(T), snd(u))",
											By(stage, properties.At(u)))
										d.Show(
											"the stage value belongs to T",
											By(Normalized, stage, agrees.At(u, x), ring_homomorphism.MapIn.Read(stageHom).AsFact().At(x)))
									})),
								Case(
									"every stage extends f on D",
									BySets(tInC, agrees.At(t), properties.At(t)))))
					}))
				unit := b.Have(
					"the patched map keeps one",
					"v(L.one) = T.one",
					Derive(func(c *Argument) {
						stageHom := c.Have(
							"the chosen stage is a homomorphism",
							"ring_homomorphism(restrict_ring(field_ring(L), fst(t)), field_ring(T), snd(t))",
							By(tInC, properties.At(t)))
						oneIn := c.Have(
							"the chosen stage contains one",
							"L.one ∈ fst(t)",
							By(tInC, properties.At(t), field.SubfieldOne.At(ambient, domainOfT)))
						c.Show(
							"the patched value is the chosen stage value",
							By(
								Normalized,
								tInC,
								oneIn,
								agrees.At(t, c.TermAs[A]("L.one")),
								ring_homomorphism.MapOne.Read(stageHom)))
					}))
				operations := b.Have(
					"the union map respects sums and products",
					"∀x y:A. x ∈ U ∧ y ∈ U ⇒ v(L.add(x, y)) = T.add(v(x), v(y)) ∧ v(L.mul(x, y)) = T.mul(v(x), v(y))",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						y := c.FixAs[A]("y")
						here := c.Assume()
						u, stage := c.ObtainAs[Prod[Set[A], Fun[A, B]]](
							"take a common stage containing x and y",
							"∃u:prod(set(A), A → B). u ∈ C ∧ x ∈ fst(u) ∧ y ∈ fst(u)",
							BySets(here, domainWitness.At(x), domainWitness.At(y), comparable))
						domain := c.TermAs[Set[A]]("fst(u)")
						stageHom := c.Have(
							"the common stage is a homomorphism",
							"ring_homomorphism(restrict_ring(field_ring(L), fst(u)), field_ring(T), snd(u))",
							By(stage, properties.At(u)))
						inStage := c.Have(
							"the stage contains the sum and product",
							"L.add(x, y) ∈ fst(u) ∧ L.mul(x, y) ∈ fst(u)",
							By(
								stage,
								properties.At(u),
								field.SubfieldAdd.At(ambient, domain, x, y),
								field.SubfieldMul.At(ambient, domain, x, y)))
						c.Show(
							"all four values can be read in the common stage",
							By(
								Normalized,
								stage,
								inStage,
								agrees.At(u, x),
								agrees.At(u, y),
								agrees.At(u, c.TermAs[A]("L.add(x, y)")),
								agrees.At(u, c.TermAs[A]("L.mul(x, y)")),
								ring_homomorphism.MapAdd.Read(stageHom).AsFact().At(x, y),
								ring_homomorphism.MapMul.Read(stageHom).AsFact().At(x, y)))
					}))
				rings := b.Have(
					"U and T are commutative rings",
					"comm_ring_on(restrict_ring(field_ring(L), U)) ∧ comm_ring_on(field_ring(T))",
					By(unionField, field.SubfieldCommRing.Read(L).At(U), field.RingOn.Read(T)))
				isHom := b.Have(
					"the patched map is a ring homomorphism",
					"ring_homomorphism(restrict_ring(field_ring(L), U), field_ring(T), v)",
					Simp(
						Fwd(ring_homomorphism.RingHomomorphism),
						Fwd(module_record.RestrictRingDef),
						Fwd(field.FieldRingDef)),
					By(
						b.Simplified(rings, Fwd(module_record.RestrictRingDef), Fwd(field.FieldRingDef)),
						unit,
						maps,
						operations))
				b.Take(vTerm)
				b.Show(
					"the patched embedding extends every stage in the chain",
					Simp(Fwd(order.UpperBoundDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					BySets(unionField, isHom, maps, agrees, domainWitness, pairs.Fst, pairs.Snd))
			}))
		_, maximality := a.ObtainAs[Prod[Set[A], Fun[A, B]]](
			"choose a maximal partial embedding",
			"∃m:prod(set(A), A → B). maximal(«extends», «partialEmbeddings», m)",
			By(upper, At(Read(order.Zorn, preorder), P)))
		maximalParts := a.Conjuncts(
			a.Unfolded(maximality, order.MaximalDef),
			"m is a partial embedding",
			"any extension of m is below m in turn")
		source := a.TermAs[Set[A]]("fst(m)")
		mapOfM := a.TermAs[Fun[A, B]]("snd(m)")
		maxProps := a.Have(
			"the maximal pair is a partial embedding",
			"subfield(L, fst(m)) ∧ "+
				"D ⊆ fst(m) ∧ "+
				"fst(m) ⊆ E ∧ "+
				"ring_homomorphism(restrict_ring(field_ring(L), fst(m)), field_ring(T), snd(m)) ∧ "+
				"(∀x:A. x ∈ D ⇒ snd(m)(x) = f(x))",
			BySets(maximalParts[0]))
		whole := a.Have(
			"the maximal domain is E",
			"fst(m) = E",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(set_order.SubsetAntisymEq)))
				contains := b.Have(
					"every element of E belongs to the maximal domain",
					"E ⊆ fst(m)",
					Derive(func(c *Argument) {
						c.Do(Simp(Fwd(set_basic.SubsetDef)))
						x := c.FixAs[A]("x")
						inE := c.Assume()
						ambientIn := c.Have(
							"x lies in L and is algebraic over the maximal domain",
							"x ∈ L.carrier ∧ algebraic_over(L, fst(m), x)",
							BySets(
								subE,
								algebraic,
								maxProps,
								inE,
								field.SubfieldSubset.At(ambient, E),
								algebraic_element.AlgebraicOverMono.Read(L).At(D, source, x)))
						adjoined := c.Have(
							"adjoining x gives an intermediate field",
							"subfield(L, field_adjoin(L, fst(m), {x})) ∧ "+
								"fst(m) ⊆ field_adjoin(L, fst(m), {x}) ∧ "+
								"field_adjoin(L, fst(m), {x}) ⊆ E ∧ "+
								"x ∈ field_adjoin(L, fst(m), {x})",
							By(subE, maxProps, inE, algebraic_element.AdjoinElementBetween.Read(L).AsFact().At(source, E, x)))
						_, embedding := c.ObtainAs[Fun[A, B]](
							"extend the embedding to the field adjoining x",
							"∃g:(A → B). "+
								"    ring_homomorphism(restrict_ring(field_ring(L), field_adjoin(L, fst(m), {x})), "+
								"        field_ring(T), "+
								"        g) ∧ "+
								"    (∀y:A. y ∈ fst(m) ⇒ g(y) = snd(m)(y))",
							By(L, T, closed, maxProps, ambientIn, AdjoinEmbeddingClosed.At(ambient, target, source, x, mapOfM)))
						extendsMaximal := c.Have(
							"the new pair extends the maximal one",
							"(field_adjoin(L, fst(m), {x}), g) ∈ «partialEmbeddings» ∧ "+
								"«extends»(m, (field_adjoin(L, fst(m), {x}), g))",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							BySets(maxProps, adjoined, embedding, pairs.Fst, pairs.Snd))
						extension := c.TermAs[Prod[Set[A], Fun[A, B]]]("(field_adjoin(L, fst(m), {x}), g)")
						back := c.Have(
							"maximality puts the new domain back inside the maximal domain",
							"field_adjoin(L, fst(m), {x}) ⊆ fst(m)",
							By(extendsMaximal, maximalParts[1].At(extension), pairs.Fst))
						c.Show(
							"x belongs to the maximal domain",
							BySets(adjoined, back))
					}))
				b.Show(
					"the two domains contain one another",
					By(maxProps, contains))
			}))
		a.Take(mapOfM)
		a.Show(
			"the maximal partial embedding is defined on all of E",
			By(Normalized, whole, maxProps))
	}),
})}
