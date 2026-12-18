package separable_trace_norm

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// EmbeddingFibres counts the extensions of a prescribed embedding into a closed field.
var EmbeddingFibres = embeddingFibresThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingFibres",
	Key:  "prop_7ec645d9341998b4",
	Reading: "A specified embedding of the base field into an algebraically " +
		"closed field has [E:F] extensions in characteristic zero. Restriction " +
		"through an intermediate field has fibers of the corresponding relative degree.",
	Build: family.Sections(Statement{
		Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u:(A → B).",
		Hypotheses: []string{
			"field_on(L)",
			"characteristic_zero(field_ring(L))",
			"subfield(L, T)",
			"finite_extension(L, T, L.carrier)",
			"algebraically_closed_field_on(O)",
			"ring_homomorphism(«baseRing», field_ring(O), u)",
		},
		Conclusion: "finite(«extensions») ∧ " +
			"card(«extensions») = extension_degree(L, T, L.carrier) ∧ " +
			"(∀S:set(A). ∀v:(A → B). " +
			"    subfield(L, S) ∧ T ⊆ S ∧ v ∈ separable_embeddings(restrict_field(L, S), O, T, u) ⇒ " +
			"    card(separable_embeddings(L, O, S, v)) = extension_degree(L, S, L.carrier))",
		Abbrev: Abbrev{
			{Name: "baseRing", Text: "restrict_ring(field_ring(L), T)"},
			{Name: "extensions", Text: "separable_embeddings(L, O, T, u)"},
			{Name: "transported", Text: "λi:num. u(minimal_polynomial(L, T, a, i))"},
			{Name: "conjugates", Text: "polynomial_roots(O.carrier, «transported»)"},
			{Name: "evaluate", Text: "λg:(A → B). g(a)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		transportEvaluation := ctx.Lemma(Statement{
			Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u g:(A → B). ∀a:A. ∀p:(num → A).",
			Hypotheses: []string{
				"T ⊆ L.carrier",
				"a ∈ L.carrier",
				"ring_homomorphism(field_ring(L), field_ring(O), g)",
				"∀x:A. x ∈ T ⇒ g(x) = u(x)",
				"polynomial_over(T, p)",
			},
			Conclusion: "g(polynomial_eval(p, a)) = polynomial_eval(λi:num. u(p(i)), g(a))",
		}, func(b *Argument, L *Expr[FieldOps[A]], O *Expr[FieldOps[B]], T *Expr[Set[A]], u, g *Arrow[A, B],
			a *Expr[A], p *Arrow[Nat, A], nested, generatorIn, hom, agrees, over Fact) {
			coefficients := b.Have(
				"the coefficient maps agree on p",
				"(λi:num. g(p(i))) = λi:num. u(p(i))",
				Derive(func(c *Argument) {
					c.Do(Funext())
					c.FixAs[Nat]("i")
					c.Do(By(
						over,
						agrees.At(c.TermAs[A]("p(i)")),
						polynomial.PolynomialOverDef.At(c.TermAs[A]("L.zero"), T, p)))
				}))
			overL := b.Have(
				"p is also a polynomial over L",
				"polynomial_over(L.carrier, p)",
				By(nested, over, polynomial.PolynomialOverMono))
			evaluates := b.Have(
				"g carries evaluation at a to evaluation at g(a)",
				"g(polynomial_eval(p, a)) = polynomial_eval(λi:num. g(p(i)), g(a))",
				By(
					generatorIn,
					hom,
					overL,
					field.FieldRingDef.At(L),
					field.FieldRingDef.At(O),
					polynomial_evaluation.EvalAlongHomomorphism.At(
						b.TermAs[module_record.RingOps[A]]("field_ring(L)"),
						b.TermAs[module_record.RingOps[B]]("field_ring(O)"),
						g,
						p,
						a)))
			b.Show(
				"use the prescribed coefficient map",
				coefficients.RwRev(),
				By(evaluates))
		})

		generatorInjective := ctx.Lemma(Statement{
			Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u:(A → B). ∀a:A.",
			Hypotheses: []string{
				"field_on(L)", "subfield(L, T)", "a ∈ L.carrier",
				"algebraic_over(L, T, a)", "field_adjoin(L, T, {a}) = L.carrier",
			},
			Conclusion: "injective_on(«extensions», «evaluate»)",
		}, func(b *Argument, L *Expr[FieldOps[A]], O *Expr[FieldOps[B]], T *Expr[Set[A]], u *Arrow[A, B],
			a *Expr[A], fieldL, subfield, generatorIn, algebraic, generates Fact) {
			nested := b.Have(
				"the base field lies inside L",
				"T ⊆ L.carrier",
				By(fieldL, subfield, field.SubfieldSubset.At(L, T)))
			polynomialImage := b.Have(
				"L consists of polynomial values at a over T",
				"L.carrier = polynomial_image(field_ring(L), T, a)",
				By(
					Normalized,
					fieldL,
					subfield,
					generatorIn,
					algebraic,
					generates,
					algebraic_element.AdjoinEqImage.At(L, T, a)))
			b.Do(Unfold(functions.InjectiveOnDef))
			g := b.FixAs[Fun[A, B]]("g")
			h := b.FixAs[Fun[A, B]]("h")
			pair := b.Assume()
			maps := b.Have(
				"both maps extend u on T and vanish outside L",
				"ring_homomorphism(field_ring(L), field_ring(O), g) ∧ "+
					"ring_homomorphism(field_ring(L), field_ring(O), h) ∧ "+
					"(∀x:A. x ∈ T ⇒ g(x) = u(x)) ∧ "+
					"(∀x:A. x ∈ T ⇒ h(x) = u(x)) ∧ "+
					"(∀x:A. x ∉ L.carrier ⇒ g(x) = O.zero) ∧ "+
					"(∀x:A. x ∉ L.carrier ⇒ h(x) = O.zero)",
				BySets(pair, SeparableEmbeddingsDef.At(L, O, T, u)))
			b.Do(Funext())
			b.FixAs[A]("ẋ")
			b.Cases(b.TermAs[Bool]("ẋ ∈ L.carrier"))
			b.When(
				"an element of L is a polynomial value at a",
				func(c *Argument, inCarrier Fact) {
					p, representation := c.ObtainAs[Fun[Nat, A]](
						"write the element as p(a) with coefficients in T",
						"∃p:(num → A). polynomial_over(T, p) ∧ ẋ = polynomial_eval(p, a)",
						BySets(
							inCarrier,
							polynomialImage,
							algebraic_element.PolynomialImageDef.At(c.TermAs[module_record.RingOps[A]]("field_ring(L)"), T, a)))
					values := c.Have(
						"g and h evaluate the same transported polynomial",
						"g(polynomial_eval(p, a)) = polynomial_eval(λi:num. u(p(i)), g(a)) ∧ "+
							"h(polynomial_eval(p, a)) = polynomial_eval(λi:num. u(p(i)), h(a))",
						By(
							nested,
							generatorIn,
							maps,
							representation,
							At(transportEvaluation, L, O, T, u, g, a, p),
							At(transportEvaluation, L, O, T, u, h, a, p)))
					c.Show(
						"the common generator image gives equal values",
						By(pair, representation, values))
				})
			b.Otherwise(
				"both maps vanish away from L",
				func(c *Argument, outside Fact) {
					c.Do(By(Normalized, outside, maps))
				})
		})

		generatorImage := ctx.Lemma(Statement{
			Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u:(A → B). ∀a:A.",
			Hypotheses: []string{
				"field_on(L)", "field_on(O)", "subfield(L, T)", "a ∈ L.carrier",
				"algebraic_over(L, T, a)", "field_adjoin(L, T, {a}) = L.carrier",
				"ring_homomorphism(«baseRing», field_ring(O), u)",
			},
			Conclusion: "image(«evaluate», «extensions») = «conjugates»",
		}, func(b *Argument, L *Expr[FieldOps[A]], O *Expr[FieldOps[B]], T *Expr[Set[A]], u *Arrow[A, B],
			a *Expr[A], fieldL, fieldO, subfield, generatorIn, algebraic, generates, baseHom Fact) {
			source := b.TermAs[module_record.RingOps[A]]("field_ring(L)")
			target := b.TermAs[module_record.RingOps[B]]("field_ring(O)")
			transported := b.TermAs[Fun[Nat, B]]("«transported»")
			rootDefinition := polynomial_roots.PolynomialRootsDef.At(
				b.TermAs[Op[B]]("O.add"), b.TermAs[B]("O.zero"), b.TermAs[Op[B]]("O.mul"),
				b.TermAs[B]("O.one"), b.TermAs[Set[B]]("O.carrier"), transported)
			nested := b.Have(
				"T is contained in the source field",
				"T ⊆ L.carrier",
				By(fieldL, subfield, field.SubfieldSubset.At(L, T)))
			minimal := b.TermAs[Fun[Nat, A]]("minimal_polynomial(L, T, a)")
			minimalData := b.Have(
				"the minimal polynomial over T vanishes at a",
				"polynomial_over(T, minimal_polynomial(L, T, a)) ∧ "+
					"polynomial_eval(minimal_polynomial(L, T, a), a) = L.zero",
				By(fieldL, subfield, generatorIn, algebraic, algebraic_element.MinimalPolynomialSpec.At(L, T, a)))
			imagesAreRoots := b.Have(
				"every extension sends a to a root of the transported polynomial",
				"∀g:(A → B). g ∈ «extensions» ⇒ g(a) ∈ «conjugates»",
				Derive(func(c *Argument) {
					g := c.FixAs[Fun[A, B]]("g")
					inExtensions := c.Assume()
					hom := c.Have(
						"g is a field homomorphism",
						"ring_homomorphism(field_ring(L), field_ring(O), g)",
						BySets(inExtensions, SeparableEmbeddingsDef.At(L, O, T, u)))
					agrees := c.Have(
						"g extends u",
						"∀x:A. x ∈ T ⇒ g(x) = u(x)",
						BySets(inExtensions, SeparableEmbeddingsDef.At(L, O, T, u)))
					imageData := c.Have(
						"g(a) lies in O and g preserves zero",
						"g(a) ∈ O.carrier ∧ g(L.zero) = O.zero",
						By(
							generatorIn,
							hom,
							field.FieldRingDef.At(L),
							field.FieldRingDef.At(O),
							At(ring_homomorphism.MapIn.Read(hom), a),
							ring_homomorphism.MapZero.Read(hom)))
					root := c.Have(
						"the transported polynomial vanishes at g(a)",
						"polynomial_eval(«transported», g(a)) = O.zero",
						By(
							nested,
							generatorIn,
							hom,
							agrees,
							minimalData,
							imageData,
							At(transportEvaluation, L, O, T, u, g, a, minimal)))
					c.Show(
						"g(a) is a conjugate of a",
						BySets(imageData, root, rootDefinition))
				}))
			fullRing := b.Have(
				"the simple adjunction has the full source ring",
				"restrict_ring(field_ring(L), field_adjoin(L, T, {a})) = field_ring(L)",
				By(Normalized, generates, field.FieldRingDef.At(L), module_record.RestrictRingCarrier.At(source)))
			rootsAreImages := b.Have(
				"every root occurs as the value of a under a normalized extension",
				"∀r:B. r ∈ «conjugates» ⇒ ∃g:(A → B). g ∈ «extensions» ∧ g(a) = r",
				Derive(func(c *Argument) {
					r := c.FixAs[B]("r")
					inRoots := c.Assume()
					root := c.Have(
						"r lies in O and is a root of the transported polynomial",
						"r ∈ O.carrier ∧ polynomial_eval(«transported», r) = O.zero",
						BySets(inRoots, rootDefinition))
					g, extension := c.ObtainAs[Fun[A, B]](
						"extend u to the adjunction by sending a to r",
						"∃g:(A → B). "+
							"    ring_homomorphism(field_ring(L), field_ring(O), g) ∧ (∀x:A. x ∈ T ⇒ g(x) = u(x)) ∧ g(a) = r",
						By(
							fieldL,
							fieldO,
							subfield,
							generatorIn,
							algebraic,
							baseHom,
							root,
							fullRing,
							algebraic_element.AdjoinEmbeddingAtRoot.At(L, O, T, u, a, r)))
					h, normalization := c.LetAs[Fun[A, B]]("h", "λx:A. COND(x ∈ L.carrier, g(x), O.zero)")
					values := c.Have(
						"normalization preserves the values on L and sets every other value to zero",
						"(∀x:A. x ∈ L.carrier ⇒ h(x) = g(x)) ∧ "+
							"(∀x:A. x ∈ T ⇒ h(x) = u(x)) ∧ "+
							"h(a) = r ∧ "+
							"(∀x:A. x ∉ L.carrier ⇒ h(x) = O.zero)",
						BySets(normalization, nested, generatorIn, extension))
					hom := c.Have(
						"the normalized map is a homomorphism",
						"ring_homomorphism(field_ring(L), field_ring(O), h)",
						By(
							extension,
							values,
							field.FieldRingDef.At(L),
							ring_homomorphism.RingHomCongruence.At(source, target, g, h)))
					c.Take(h)
					c.Show(
						"the normalized map is the required extension",
						BySets(values, hom, SeparableEmbeddingsDef.At(L, O, T, u)))
				}))
			b.Show(
				"the image of evaluation is exactly the conjugate roots",
				BySets(imagesAreRoots, rootsAreImages))
		})

		baseInfinite := ctx.Lemma(Statement{
			Binders:    "∀L:field_ops(A). ∀T:set(A).",
			Hypotheses: []string{"field_on(L)", "characteristic_zero(field_ring(L))", "subfield(L, T)"},
			Conclusion: "infinite(T)",
		}, func(b *Argument, L *Expr[FieldOps[A]], T *Expr[Set[A]], fieldL, charZero, subfield Fact) {
			source := b.TermAs[module_record.RingOps[A]]("field_ring(L)")
			baseField := b.TermAs[FieldOps[A]]("restrict_field(L, T)")
			ringT := b.Have(
				"the restriction is the ring of the subfield T",
				"comm_ring_on(«baseRing»)",
				By(
					Normalized,
					fieldL,
					subfield,
					field.SubfieldFieldOn.At(L, T),
					field.RestrictFieldRing.At(L, T),
					field.RingOn.At(baseField)))
			ringL := b.Have(
				"L has the underlying ring laws",
				"ring_on(field_ring(L))",
				By(fieldL, field.RingOn.At(L), comm_ring.RingOn.At(source)))
			addition := b.Have(
				"T contains one and is a commutative monoid under addition",
				"comm_monoid_on(T, L.add, L.zero) ∧ L.one ∈ T",
				By(
					ringT,
					field.FieldRingDef.At(L),
					module_record.RestrictRingDef.At(source, T),
					module_record.RingAddDef,
					comm_ring.AddMonoidOn.Read(ringT),
					comm_ring.OneIn.Read(ringT)))
			parts := b.Conjuncts(
				addition,
				"the additive monoid on T",
				"one belongs to T")
			m, multiple := b.LetAs[Fun[Nat, A]]("m", "λn:num. monoid_pow(L.add, L.zero, L.one, n)")
			naturals := b.TermAs[Set[Nat]]("𝕌⟨A:num⟩")
			injective := b.Have(
				"distinct natural numbers give distinct multiples of one",
				"injective_on(𝕌⟨A:num⟩, m)",
				Unfold(functions.InjectiveOnDef),
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					d := c.FixAs[Nat]("d")
					equal := c.Assume()
					c.Do(By(
						Normalized,
						charZero,
						multiple,
						equal,
						field.FieldRingDef.At(L),
						ring.CharacteristicZeroMultipleOfOneInjective.Read(ringL).At(n, d)))
				}))
			multiplesIn := b.Have(
				"each multiple of one belongs to T",
				"∀n:num. m(n) ∈ T",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					c.Do(By(
						Normalized,
						multiple,
						parts[1],
						At(comm_monoid.PowIn.Read(parts[0]), c.TermAs[A]("L.one"), n)))
				}))
			inside := b.Have(
				"T contains the image of all these multiples",
				"image(m, 𝕌⟨A:num⟩) ⊆ T",
				By(multiplesIn, set_image.ImageSubsetIff.At(m, naturals, T)))
			b.Show(
				"an injective image of the naturals is infinite",
				By(
					injective,
					inside,
					num_segment.Infinite,
					finite_set.InfiniteImageInj.At(m, naturals),
					finite_set.InfiniteSuperset.At(b.TermAs[Set[A]]("image(m, 𝕌⟨A:num⟩)"), T)))
		})

		rootCount := ctx.Lemma(Statement{
			Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u:(A → B). ∀a:A.",
			Hypotheses: []string{
				"field_on(L)", "characteristic_zero(field_ring(L))", "algebraically_closed_field_on(O)",
				"subfield(L, T)", "a ∈ L.carrier", "algebraic_over(L, T, a)",
				"ring_homomorphism(«baseRing», field_ring(O), u)",
			},
			Conclusion: "has_size(«conjugates», polynomial_degree(minimal_polynomial(L, T, a)))",
		}, func(b *Argument, L *Expr[FieldOps[A]], O *Expr[FieldOps[B]], T *Expr[Set[A]], u *Arrow[A, B],
			a *Expr[A], fieldL, charZero, closed, subfield, generatorIn, algebraic, baseHom Fact) {
			source := b.TermAs[module_record.RingOps[A]]("field_ring(L)")
			target := b.TermAs[module_record.RingOps[B]]("field_ring(O)")
			base := b.TermAs[module_record.RingOps[A]]("«baseRing»")
			minimal := b.TermAs[Fun[Nat, A]]("minimal_polynomial(L, T, a)")
			mapped := b.TermAs[Fun[Nat, B]]("«transported»")
			sourceZero := b.TermAs[A]("L.zero")
			targetZero := b.TermAs[B]("O.zero")
			carrierO := b.TermAs[Set[B]]("O.carrier")
			closedData := b.Have(
				"O is a field and is algebraically closed",
				"field_on(O) ∧ algebraically_closed_field(O)",
				By(closed, algebraic_closure.AlgebraicallyClosedFieldOnIff.At(O)))
			separable := b.Have(
				"the minimal polynomial over T is separable by characteristic zero",
				"polynomial_over(T, minimal_polynomial(L, T, a)) ∧ "+
					"polynomial_separable(«baseRing», minimal_polynomial(L, T, a))",
				By(
					fieldL,
					charZero,
					subfield,
					generatorIn,
					algebraic,
					algebraic_element.MinimalPolynomialSpec.At(L, T, a),
					algebraic_element.MinimalPolynomialIrreducible.At(L, T, a),
					separable_polynomial.CharZeroIrreducibleSeparable.At(L, T, minimal)))
			baseData := b.Have(
				"the base ring has carrier T and the same zero as L",
				"«baseRing».carrier = T ∧ «baseRing».zero = L.zero",
				By(
					field.FieldRingDef.At(L),
					module_record.RestrictRingDef.At(source, T),
					module_record.RingCarrierDef,
					module_record.RingZeroDef))
			mapData := b.Have(
				"the coefficient map sends T into O and preserves zero",
				"u(L.zero) = O.zero ∧ (∀x:A. x ∈ T ⇒ u(x) ∈ O.carrier)",
				By(
					baseData,
					baseHom,
					field.FieldRingDef.At(O),
					ring_homomorphism.MapZero.Read(baseHom),
					ring_homomorphism.MapIn.Read(baseHom)))
			transportedData := b.Have(
				"the transported polynomial is separable over O",
				"polynomial_over(O.carrier, «transported») ∧ polynomial_separable(field_ring(O), «transported»)",
				By(
					baseHom,
					baseData,
					mapData,
					separable,
					polynomial.PolynomialOverMap.At(u, sourceZero, targetZero, T, carrierO, minimal),
					separable_polynomial.SeparableCoefficientMap.At(base, target, u, minimal)))
			baseField := b.TermAs[FieldOps[A]]("restrict_field(L, T)")
			injective := b.Have(
				"the base map is injective on T and T contains zero",
				"injective_on(T, u) ∧ L.zero ∈ T",
				By(
					fieldL,
					closedData,
					subfield,
					baseHom,
					field.SubfieldFieldOn.At(L, T),
					field.RestrictFieldRing.At(L, T),
					field.RestrictFieldDef.At(L, T),
					field.FieldCarrierDef,
					field.FieldRingDef.At(L),
					field.SubfieldSubring.At(L, T),
					comm_ring.SubringZero.At(source, T),
					ring_homomorphism.FieldHomomorphismInjective.At(baseField, O, u)))
			degree := b.Have(
				"the injective coefficient map preserves the degree",
				"polynomial_degree(O.zero, «transported») = polynomial_degree(minimal_polynomial(L, T, a))",
				By(
					injective,
					mapData,
					separable,
					polynomial.PolynomialMapDegree.At(u, sourceZero, targetZero, T, minimal)))
			b.Show(
				"the separable polynomial splits in O and has as many roots as its degree",
				By(
					closedData,
					transportedData,
					degree,
					algebraic_closure.ClosedFieldSplits.At(O, mapped),
					separable_polynomial.SeparableSplitsRoots.At(O, mapped)))
		})

		extensionCount := ctx.Lemma(Statement{
			Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u:(A → B).",
			Hypotheses: []string{
				"field_on(L)", "characteristic_zero(field_ring(L))", "subfield(L, T)",
				"finite_extension(L, T, L.carrier)", "algebraically_closed_field_on(O)",
				"ring_homomorphism(«baseRing», field_ring(O), u)",
			},
			Conclusion: "has_size(«extensions», extension_degree(L, T, L.carrier))",
		}, func(b *Argument, L *Expr[FieldOps[A]], O *Expr[FieldOps[B]], T *Expr[Set[A]], u *Arrow[A, B],
			fieldL, charZero, subfield, finiteExtension, closed, baseHom Fact) {
			carrier := b.TermAs[Set[A]]("L.carrier")
			tower := b.Have(
				"the carrier is a subfield containing T",
				"subfield(L, L.carrier) ∧ T ⊆ L.carrier",
				By(fieldL, subfield, field.CarrierSubfield.At(L), field.SubfieldSubset.At(L, T)))
			infinite := b.Have(
				"T is infinite in characteristic zero",
				"infinite(T)",
				By(fieldL, charZero, subfield, At(baseInfinite, L, T)))
			separable := b.Have(
				"every element is separable over T",
				"∀z:A. z ∈ L.carrier ⇒ separable_over(L, T, z)",
				Derive(func(c *Argument) {
					z := c.FixAs[A]("z")
					inCarrier := c.Assume()
					algebraic := c.Have(
						"finiteness makes z algebraic over T",
						"algebraic_over(L, T, z)",
						By(
							fieldL,
							subfield,
							tower,
							finiteExtension,
							inCarrier,
							algebraic_element.FiniteExtensionAlgebraic.At(L, T, carrier, z)))
					p := c.TermAs[Fun[Nat, A]]("minimal_polynomial(L, T, z)")
					c.Show(
						"the minimal polynomial of z is separable in characteristic zero",
						By(
							fieldL,
							subfield,
							charZero,
							inCarrier,
							algebraic,
							algebraic_element.MinimalPolynomialIrreducible.At(L, T, z),
							separable_polynomial.CharZeroIrreducibleSeparable.At(L, T, p),
							galois_correspondence.SeparableOverDef.At(L, T, z)))
				}))
			a, generator := b.ObtainAs[A](
				"choose a primitive generator a of L over T",
				"∃a:A. a ∈ L.carrier ∧ field_adjoin(L, T, {a}) = L.carrier",
				By(
					fieldL,
					subfield,
					tower,
					finiteExtension,
					infinite,
					separable,
					algebraic_closure.PrimitiveElement.At(L, T, carrier)))
			algebraic := b.Have(
				"the generator is algebraic over T",
				"algebraic_over(L, T, a)",
				By(
					fieldL,
					subfield,
					tower,
					finiteExtension,
					generator,
					algebraic_element.FiniteExtensionAlgebraic.At(L, T, carrier, a)))
			fieldO := b.Have(
				"the target O is a field",
				"field_on(O)",
				By(closed, algebraic_closure.FieldOn.At(O)))
			injective := b.Have(
				"evaluation at a separates the extensions",
				"injective_on(«extensions», «evaluate»)",
				By(fieldL, subfield, generator, algebraic, At(generatorInjective, L, O, T, u, a)))
			image := b.Have(
				"the evaluation image is the conjugate root set",
				"image(«evaluate», «extensions») = «conjugates»",
				By(fieldL, fieldO, subfield, generator, algebraic, baseHom, At(generatorImage, L, O, T, u, a)))
			count := b.Have(
				"the conjugates are counted by the degree of the minimal polynomial",
				"has_size(«conjugates», polynomial_degree(minimal_polynomial(L, T, a)))",
				By(fieldL, charZero, closed, subfield, generator, algebraic, baseHom, At(rootCount, L, O, T, u, a)))
			extensions := b.Have(
				"the same number counts the extensions",
				"has_size(«extensions», polynomial_degree(minimal_polynomial(L, T, a)))",
				By(
					injective,
					image,
					count,
					cardinality.HasSizeImageInjEq.At(
						b.TermAs[Fun[Fun[A, B], B]]("«evaluate»"), b.TermAs[Set[Fun[A, B]]]("«extensions»"),
						b.TermAs[Nat]("polynomial_degree(minimal_polynomial(L, T, a))"))))
			b.Show(
				"the minimal polynomial has degree equal to the simple extension degree",
				By(
					Normalized,
					fieldL,
					subfield,
					generator,
					algebraic,
					extensions,
					algebraic_element.AdjoinDegree.At(L, T, a)))
		})

		return ctx.Theorem(headline, func(
			b *Argument,
			L *Expr[FieldOps[A]],
			O *Expr[FieldOps[B]],
			T *Expr[Set[A]],
			u *Arrow[A, B],
			fieldL, charZero, subfield, finiteExtension, closed, baseHom Fact,
		) {
			carrier := b.TermAs[Set[A]]("L.carrier")
			count := b.Have(
				"all extensions of u are counted by the degree of L over T",
				"finite(«extensions») ∧ card(«extensions») = extension_degree(L, T, L.carrier)",
				By(
					fieldL,
					charZero,
					subfield,
					finiteExtension,
					closed,
					baseHom,
					At(extensionCount, L, O, T, u),
					cardinality.HasSizeDef.At(b.TermAs[Set[Fun[A, B]]]("«extensions»"),
						b.TermAs[Nat]("extension_degree(L, T, L.carrier)"))))
			fibres := b.Have(
				"each intermediate embedding extends in the relative degree many ways",
				Statement{
					Binders: "∀S:set(A). ∀v:(A → B).",
					Hypotheses: []string{
						"subfield(L, S)",
						"T ⊆ S",
						"v ∈ separable_embeddings(restrict_field(L, S), O, T, u)",
					},
					Conclusion: "card(separable_embeddings(L, O, S, v)) = extension_degree(L, S, L.carrier)",
				},
				Derive(func(c *Argument) {
					S := c.FixAs[Set[A]]("S")
					v := c.FixAs[Fun[A, B]]("v")
					intermediate := c.Assume()
					hom := c.Have(
						"v is an embedding of the intermediate field",
						"ring_homomorphism(field_ring(restrict_field(L, S)), field_ring(O), v)",
						BySets(
							intermediate,
							SeparableEmbeddingsDef.At(c.TermAs[FieldOps[A]]("restrict_field(L, S)"), O, T, u)))
					finite := c.Have(
						"L is finite over S by the finite tower law",
						"finite_extension(L, S, L.carrier)",
						By(
							fieldL,
							subfield,
							finiteExtension,
							intermediate,
							field.CarrierSubfield.At(L),
							field.SubfieldSubset.At(L, S),
							field_extension.TowerFinite.At(L, T, S, carrier)))
					c.Show(
						"apply the extension count to v over the intermediate field",
						By(
							fieldL,
							charZero,
							closed,
							intermediate,
							hom,
							finite,
							At(extensionCount, L, O, S, v),
							field.RestrictFieldRing.At(L, S),
							cardinality.HasSizeDef.At(c.TermAs[Set[Fun[A, B]]]("separable_embeddings(L, O, S, v)"),
								c.TermAs[Nat]("extension_degree(L, S, L.carrier)"))))
				}))
			b.Show(
				"both counts hold",
				By(count, fibres))
		})
	}),
})}
