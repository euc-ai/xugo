package kummer_pair

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// KummerTransport — transport along a chart automorphism f of the field
// is an automorphism of the group of Kummer classes of each level; it
// commutes with forgetting the function, where it is the transport of
// lattice pairs, and with the transition between levels.
var KummerTransport = kummerTransportThm{family.Add(registry.ProofEntry{
	Name: "KummerTransport",
	Key:  "prop_cc99b3b39b305dd3",
	Reading: "f keeps the field operations, is a bijection of the field and maps each " +
		"chart and the overlap onto itself, so it permutes the nonzero functions and, " +
		"through invertible_lattice_pair.InvertiblePairsImage, the invertible lattice pairs; " +
		"KummerFrobenius reads it at the Frobenius. Such a map carries a Kummer pair (I, u) " +
		"to (f(I), f(u)) and the multiple by g to the multiple by f(g), so it acts on the " +
		"classes, and forgetting u or raising I to a power commutes with taking images.",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀n l:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"«chartsBiaffine»",
			"chart_automorphism(L, A₀, A₁, A₀₁, f)",
		},
		Conclusion: "group_isomorphism(«kummer»(n), «kummer»(n), image(kummer_pair_image(f))) ∧ " +
			"(∀X:set(prod(prod(set(A), set(A)), A)). " +
			"    X ∈ «kummer»(n).carrier ⇒ " +
			"    image(fst, image(kummer_pair_image(f), X)) = image(lattice_pair_image(f), image(fst, X))) ∧ " +
			"(∀X:set(prod(prod(set(A), set(A)), A)). " +
			"    X ∈ «kummer»(l * n).carrier ⇒ " +
			"    kummer_transition(L, A₀, A₁, n, l, image(kummer_pair_image(f), X)) = " +
			"    image(kummer_pair_image(f), kummer_transition(L, A₀, A₁, n, l, X)))",
		Abbrev: Abbrev{
			{Name: "fRespectsRing", Text: "ring_homomorphism(field_ring(L), field_ring(L), f)"},
			{Name: "nonzero", Text: "L.carrier ∖ {L.zero}"},
			{Name: "invertibles", Text: "{I:prod(set(A), set(A)) | «invertible»(I)}"},
			{Name: "chartsBiaffine", Text: "biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		first := forgetAfterImage(ctx)
		below := pairsInKummerClass(ctx)
		inField := kummerPairInField(ctx)
		transition := transitionAsUnion(ctx)
		injective := kummerTransportInjective(ctx, inField)
		kummerPairs := transportKummerPairs(ctx)
		pairProduct := transportPairProduct(ctx, inField)
		pairClass := transportPairClass(ctx)
		carrier := transportClassCarrier(ctx, kummerPairs, pairClass, inField)
		product := transportClassProduct(ctx, below, pairProduct)
		iso := kummerTransportIsomorphism(ctx, below, injective, carrier, product)
		powered := transportPoweredPairClass(ctx, pairClass)
		transitionMap := transportTransitions(ctx, below, powered, transition)
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			f *Arrow[A, A],
			A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			n, l *Expr[Nat],
			inL, biaffine, automorphism Fact,
		) {
			fieldOps := a.TermAs[FieldOps[A]]("L")
			maps := invertible_lattice_pair.ChartAutomorphismParts.Read(automorphism)
			a.Do(SplitConjAll(
				Case(
					"transport is an automorphism of the Kummer classes",
					By(L, inL, biaffine, automorphism, At(iso, fieldOps, f, A0, A1, A01, t, n))),
				Case(
					"the first projection commutes with transport",
					Derive(func(b *Argument) {
						X := b.FixAs[Set[_KummerPair]]("X")
						b.Assume()
						b.Show(
							"forgetting the function commutes with transport",
							By(At(first, f, X)))
					})),
				Case(
					"transport commutes with the level transition",
					Derive(func(b *Argument) {
						X := b.FixAs[Set[_KummerPair]]("X")
						in := b.Assume()
						b.Show(
							"transport commutes with the transition on each class",
							By(L, inL, biaffine, maps, in, At(transitionMap, fieldOps, f, A0, A1, A01, t, n, l, X)))
					}))))
		})
	}),
})}

// ---------------------------------------------------------------------------
// Transport is an automorphism of the Kummer classes
// ---------------------------------------------------------------------------

// Transport is an automorphism of the group of Kummer classes of level n:
// a homomorphism, one-to-one since it is one-to-one on the Kummer pairs,
// of which the classes are sets, and onto because it permutes the Kummer
// pairs.
func kummerTransportIsomorphism(
	ctx *Script,
	below, injective, carrier, product *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀n:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"«chartsBiaffine»",
			"chart_automorphism(L, A₀, A₁, A₀₁, f)",
		},
		Conclusion: "group_isomorphism(«kummer»(n), «kummer»(n), image(kummer_pair_image(f)))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		f *Arrow[A, A],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n *Expr[Nat],
		inL, biaffine, automorphism Fact,
	) {
		K := a.TermAs[group.GroupOps[Set[_KummerPair]]]("«kummer»(n)")
		fieldOps := a.TermAs[FieldOps[A]]("L")
		h := a.TermAs[Fun[Set[_KummerPair], Set[_KummerPair]]]("image(kummer_pair_image(f))")
		c := a.TermAs[Set[Set[_KummerPair]]]("«kummer»(n).carrier")
		maps := invertible_lattice_pair.ChartAutomorphismParts.Read(automorphism)
		abelian := a.Have(
			"the Kummer classes form an abelian group",
			"abelian_group_on(«kummer»(n))",
			By(inL, biaffine, KummerClassGroup.Read(L).At(A0, A1, A01, t, n)))
		groupOn := abelian_group.GroupOn.Read(abelian)
		onPairs := a.Have(
			"transport is one-to-one on the Kummer pairs, so on sets of them",
			Statement{
				Binders: "∀s u:set(prod(prod(set(A), set(A)), A)).",
				Hypotheses: []string{
					"s ⊆ «kummerPairs»(n)",
					"u ⊆ «kummerPairs»(n)",
					"image(kummer_pair_image(f), s) = image(kummer_pair_image(f), u)",
				},
				Conclusion: "s = u",
			},
			By(
				L,
				inL,
				maps,
				At(injective, fieldOps, f, A0, A1, A01, n),
				set_image.InjectiveOnImage.At(
					a.TermAs[Fun[_KummerPair, _KummerPair]]("kummer_pair_image(f)"),
					a.TermAs[Set[_KummerPair]]("«kummerPairs»(n)"))))
		separates := a.Have(
			"a Kummer class is a set of Kummer pairs, so transport separates the classes",
			"injective_on(«kummer»(n).carrier, image(kummer_pair_image(f)))",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				X, Y := b.FixAs[Set[_KummerPair]]("X"), b.FixAs[Set[_KummerPair]]("Y")
				given := b.Assume()
				b.Show(
					"two classes with one transport are one class",
					By(
						given,
						At(below, fieldOps, A0, A1, A01, n, X),
						At(below, fieldOps, A0, A1, A01, n, Y),
						onPairs.At(X, Y)))
			}))
		onto := a.Have(
			"the image is the whole class group",
			"image(image(kummer_pair_image(f)), «kummer»(n).carrier) = «kummer»(n).carrier",
			By(L, inL, biaffine, automorphism, At(carrier, fieldOps, f, A0, A1, A01, t, n)))
		mapsInto := a.Have(
			"the image of each class is a class",
			Statement{
				Binders:    "∀X:set(prod(prod(set(A), set(A)), A)).",
				Hypotheses: []string{"X ∈ «kummer»(n).carrier"},
				Conclusion: "image(kummer_pair_image(f), X) ∈ «kummer»(n).carrier",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[Set[_KummerPair]]("X")
				in := b.Assume()
				b.Show(
					"the image belongs to the full image of the carrier",
					By(in, onto, set_image.FunInImage.At(h, c, X)))
			}))
		mul := a.Have(
			"class transport respects multiplication",
			Statement{
				Binders:    "∀X Y:set(prod(prod(set(A), set(A)), A)).",
				Hypotheses: []string{"X ∈ «kummer»(n).carrier", "Y ∈ «kummer»(n).carrier"},
				Conclusion: "image(kummer_pair_image(f), «kummer»(n).mul(X, Y)) = " +
					"«kummer»(n).mul(image(kummer_pair_image(f), X), image(kummer_pair_image(f), Y))",
			},
			Derive(func(b *Argument) {
				X, Y := b.FixAs[Set[_KummerPair]]("X"), b.FixAs[Set[_KummerPair]]("Y")
				in := b.Assume()
				b.Show(
					"transport preserves the product of two classes",
					By(L, inL, biaffine, maps, in, At(product, fieldOps, f, A0, A1, A01, t, n, X, Y)))
			}))
		hom := a.Have(
			"transport is a homomorphism of the class group",
			"group_homomorphism(«kummer»(n), «kummer»(n), image(kummer_pair_image(f)))",
			By(groupOn, mapsInto, mul, group_homomorphism.GroupHomomorphism.At(K, K, h)))
		a.Show(
			"the homomorphism is injective and onto",
			By(hom, separates, onto, group_homomorphism.GroupIsomorphismDef.At(K, K, h)))
	})
}

// Transport maps the Kummer classes of level n onto themselves: it permutes
// the Kummer pairs and commutes with taking their classes.
func transportClassCarrier(
	ctx *Script,
	kummerPairs, pairClass, inField *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀n:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"«chartsBiaffine»",
			"chart_automorphism(L, A₀, A₁, A₀₁, f)",
		},
		Conclusion: "image(image(kummer_pair_image(f)), «kummer»(n).carrier) = «kummer»(n).carrier",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		f *Arrow[A, A],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n *Expr[Nat],
		inL, biaffine, automorphism Fact,
	) {
		fieldOps := a.TermAs[FieldOps[A]]("L")
		kummerPairSet := a.TermAs[Set[_KummerPair]]("«kummerPairs»(n)")
		class := a.TermAs[Fun[_KummerPair, Set[_KummerPair]]]("kummer_pair_class(L, n)")
		h := a.TermAs[Fun[_KummerPair, _KummerPair]]("kummer_pair_image(f)")
		classMap := a.TermAs[Fun[Set[_KummerPair], Set[_KummerPair]]]("image(kummer_pair_image(f))")
		maps := invertible_lattice_pair.ChartAutomorphismParts.Read(automorphism)
		onto := a.Have(
			"every Kummer class is the class of a Kummer pair",
			"image(kummer_pair_class(L, n), «kummerPairs»(n)) = «kummer»(n).carrier",
			By(inL, biaffine, KummerClassProjection.Read(L).At(A0, A1, A01, t, n)))
		repImage := a.Have(
			"transport permutes the Kummer pairs",
			"image(kummer_pair_image(f), «kummerPairs»(n)) = «kummerPairs»(n)",
			By(L, inL, biaffine, automorphism, At(kummerPairs, fieldOps, f, A0, A1, A01, t, n)))
		agrees := a.Have(
			"transport commutes with taking the class of a Kummer pair",
			Statement{
				Binders:    "∀P:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ «kummerPairs»(n)"},
				Conclusion: "image(kummer_pair_image(f), kummer_pair_class(L, n, P)) = " +
					"kummer_pair_class(L, n, kummer_pair_image(f, P))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[_KummerPair]("P")
				in := b.Assume()
				rep := b.Have(
					"P satisfies the Kummer equation",
					"kummer_pair(L, A₀, A₁, A₀₁, n, P)",
					BySets(in))
				bounds := b.Have(
					"the coordinates of P lie in the field",
					"fst(fst(P)) ⊆ L.carrier ∧ snd(fst(P)) ⊆ L.carrier ∧ snd(P) ∈ L.carrier",
					By(L, inL, rep, At(inField, fieldOps, A0, A1, A01, n, P)))
				b.Show(
					"the transport of the class of P is the class of its transport",
					By(L, maps, bounds, At(pairClass, fieldOps, f, n, P)))
			}))
		a.Show(
			"take images of the surjective class map in the commutative square",
			By(onto, repImage, agrees, set_image.ImageSquare.At(class, classMap, h, class, kummerPairSet)))
	})
}

// Transport of the product of two Kummer classes is the product of their
// transports, since transport preserves the product of two Kummer pairs.
func transportClassProduct(ctx *Script, below, pairProduct *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). " +
			"∀f:(A → A). " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀n:num. " +
			"∀X Y:set(prod(prod(set(A), set(A)), A)).",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"«chartsBiaffine»",
			"«fRespectsRing»",
			"image(f, A₀) = A₀",
			"image(f, A₁) = A₁",
			"X ∈ «kummer»(n).carrier",
			"Y ∈ «kummer»(n).carrier",
		},
		Conclusion: "image(kummer_pair_image(f), «kummer»(n).mul(X, Y)) = " +
			"«kummer»(n).mul(image(kummer_pair_image(f), X), image(kummer_pair_image(f), Y))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		f *Arrow[A, A],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n *Expr[Nat],
		X, Y *Expr[Set[_KummerPair]],
		data Fact,
	) {
		fieldOps := a.TermAs[FieldOps[A]]("L")
		subsets := a.Have(
			"both classes consist of Kummer pairs",
			"X ⊆ «kummerPairs»(n) ∧ Y ⊆ «kummerPairs»(n)",
			By(data, At(below, fieldOps, A0, A1, A01, n, X), At(below, fieldOps, A0, A1, A01, n, Y)))
		law := a.Have(
			"transport preserves the product of a member of each class",
			Statement{
				Binders:    "∀P Q:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ X", "Q ∈ Y"},
				Conclusion: "kummer_pair_image(f, «product»(P, Q)) = " +
					"«product»(kummer_pair_image(f, P), kummer_pair_image(f, Q))",
			},
			Derive(func(b *Argument) {
				P, Q := b.FixAs[_KummerPair]("P"), b.FixAs[_KummerPair]("Q")
				members := b.Assume()
				inPairs := b.Have(
					"the two members are Kummer pairs",
					"P ∈ «kummerPairs»(n) ∧ Q ∈ «kummerPairs»(n)",
					BySets(subsets, members))
				b.Show(
					"transport preserves the product of two Kummer pairs",
					By(L, data, inPairs, At(pairProduct, fieldOps, f, A0, A1, A01, t, n, P, Q)))
			}))
		product := a.TermAs[Fun2[_KummerPair, _KummerPair, _KummerPair]]("«product»")
		transport := a.TermAs[Fun[_KummerPair, _KummerPair]]("kummer_pair_image(f)")
		a.Show(
			"multiplication of classes takes the full set of products",
			Simp(Fwd(KummerClassGroupDef)),
			By(law, set_image.ImageOfProducts.At(transport, product, product, X, Y)))
	})
}

// Transport permutes the Kummer pairs of level n: they are the fiber product
// of the n-th power and the principal pair map, and transport, which
// permutes the invertible pairs and the nonzero functions, preserves and
// reflects the equation between the two.
func transportKummerPairs(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀n:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"«chartsBiaffine»",
			"chart_automorphism(L, A₀, A₁, A₀₁, f)",
		},
		Conclusion: "image(kummer_pair_image(f), «kummerPairs»(n)) = «kummerPairs»(n)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		f *Arrow[A, A],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n *Expr[Nat],
		inL, biaffine, automorphism Fact,
	) {
		lattices := a.TermAs[Fun[_Lattice, _Lattice]]("lattice_pair_image(f)")
		nonzero := a.TermAs[Set[A]]("«nonzero»")
		invertibles := a.TermAs[Set[_Lattice]]("«invertibles»")
		kummerPairSet := a.TermAs[Set[_KummerPair]]("«kummerPairs»(n)")
		structure := a.TermAs[_Lattice]("(A₀, A₁)")
		maps := invertible_lattice_pair.ChartAutomorphismParts.Read(automorphism)
		charts := invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)
		monoid := a.Have(
			"the invertible lattice pairs form a commutative monoid",
			"comm_monoid_on(«invertibles», «pairMul», (A₀, A₁))",
			By(inL, biaffine, invertible_lattice_pair.InvertiblePairsCommMonoid.Read(L).At(A0, A1, A01, t)))
		bounds := a.Have(
			"the two charts lie in the field",
			"A₀ ⊆ L.carrier ∧ A₁ ⊆ L.carrier",
			BySets(inL, biaffine, charts))
		permuted := a.Have(
			"f permutes the invertible pairs",
			"image(lattice_pair_image(f), «invertibles») = «invertibles»",
			By(
				inL,
				biaffine,
				charts,
				automorphism,
				invertible_lattice_pair.InvertiblePairsImage.Read(L).At(f, A0, A1, A01)))
		separates := a.Unfolded(
			a.Have(
				"transport tells apart pairs of subsets of the field",
				"injective_on({N:prod(set(A), set(A)) | fst(N) ⊆ L.carrier ∧ snd(N) ⊆ L.carrier}, "+
					"    lattice_pair_image(f))",
				By(maps, invertible_lattice_pair.LatticePairImageInjective.At(f, a.TermAs[Set[A]]("L.carrier")))),
			functions.InjectiveOnDef)
		stable := a.Have(
			"the trivialization condition is preserved and reflected",
			Statement{
				Binders:    "∀I:prod(set(A), set(A)). ∀z:A.",
				Hypotheses: []string{"I ∈ «invertibles»", "z ∈ «nonzero»"},
				Conclusion: "«pairPower»(lattice_pair_image(f, I), n) = «principalPair»(f(z)) ⇔ " +
					"«pairPower»(I, n) = «principalPair»(z)",
			},
			Derive(func(b *Argument) {
				I, z := b.FixAs[_Lattice]("I"), b.FixAs[A]("z")
				point := b.Assume()
				member := b.Have(
					"I is invertible and z is a nonzero member of the field",
					"«invertible»(I) ∧ z ∈ L.carrier ∧ z ≠ L.zero",
					BySets(point))
				power := b.TermAs[_Lattice]("«pairPower»(I, n)")
				principal := b.TermAs[_Lattice]("«principalPair»(z)")
				fixed := b.Have(
					"the chart images are the structure pair",
					"lattice_pair_image(f, (A₀, A₁)) = (A₀, A₁)",
					By(
						Normalized,
						maps,
						invertible_lattice_pair.LatticePairImageDef.At(f, structure),
						pairs.Fst.At(A0, A1),
						pairs.Snd.At(A0, A1)))
				powerImage := b.Have(
					"the power goes to the same power of the image",
					"lattice_pair_image(f, «pairPower»(I, n)) = «pairPower»(lattice_pair_image(f, I), n)",
					By(
						inL,
						biaffine,
						maps,
						member,
						invertible_lattice_pair.LatticePairImagePow.Read(L).At(f, A0, A1, A01, t, I, n)))
				principalImage := b.Have(
					"the principal pair of z goes to the principal pair of f(z)",
					"lattice_pair_image(f, «principalPair»(z)) = «principalPair»(f(z))",
					By(
						maps,
						member,
						bounds,
						fixed,
						invertible_lattice_pair.LatticePairImageScale.Read(L).AsFact().At(f, z, structure),
						pairs.Fst.At(A0, A1),
						pairs.Snd.At(A0, A1)))
				powerIn := b.Have(
					"the power of I is invertible, so its charts lie in the field",
					"fst(«pairPower»(I, n)) ⊆ L.carrier ∧ snd(«pairPower»(I, n)) ⊆ L.carrier",
					By(
						point,
						comm_monoid.PowIn.Read(monoid).AsFact().At(I, n),
						invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, power)))
				principalIn := b.Have(
					"the principal pair of z is invertible, so its charts lie in the field",
					"fst(«principalPair»(z)) ⊆ L.carrier ∧ snd(«principalPair»(z)) ⊆ L.carrier",
					By(
						inL,
						biaffine,
						member,
						bounds,
						invertible_lattice_pair.StructurePairInvertible.Read(L).At(A0, A1, A01, t),
						invertible_lattice_pair.InvertibleLatticeScale.Read(L).AsFact().At(A0, A1, A01, t, z, structure),
						pairs.Fst.At(A0, A1),
						pairs.Snd.At(A0, A1),
						invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, principal)))
				b.Show(
					"the two target lattices agree exactly when their two sources agree",
					By(powerImage, principalImage, powerIn, principalIn, separates.At(power, principal)))
			}))
		relation := a.TermAs[Fun2[_Lattice, A, Bool]](
			"λI:prod(set(A), set(A)). λz:A. «pairPower»(I, n) = «principalPair»(z)")
		preserves := a.Have(
			"transport, read on the two components, maps the fiber product onto itself",
			"image(λP:prod(prod(set(A), set(A)), A). (lattice_pair_image(f, fst(P)), f(snd(P))), "+
				"    «fiberProduct») = "+
				"«fiberProduct»",
			By(
				maps,
				permuted,
				stable,
				set_product.ImageRelatedPairs.At(lattices, f, invertibles, nonzero, relation)))
		represents := a.Have(
			"the Kummer pairs are the fiber product",
			"«kummerPairs»(n) = «fiberProduct»",
			Simp(Fwd(set_basic.Extension), Fwd(KummerPairDef)),
			BySets())
		sameMap := a.Have(
			"transport of a pair is the transport of its two components",
			"image(kummer_pair_image(f), «kummerPairs»(n)) = "+
				"image(λP:prod(prod(set(A), set(A)), A). (lattice_pair_image(f, fst(P)), f(snd(P))), "+
				"    «kummerPairs»(n))",
			By(
				At(KummerPairImageDef, f),
				set_image.ImageCongruence.At(
					a.TermAs[Fun[_KummerPair, _KummerPair]]("kummer_pair_image(f)"),
					a.TermAs[Fun[_KummerPair, _KummerPair]](
						"λP:prod(prod(set(A), set(A)), A). (lattice_pair_image(f, fst(P)), f(snd(P)))"),
					kummerPairSet)))
		a.Show(
			"transport permutes the Kummer pairs",
			By(preserves, represents, sameMap))
	})
}

// Transport preserves the product of two Kummer pairs.
func transportPairProduct(ctx *Script, inField *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). " +
			"∀f:(A → A). " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀n:num. " +
			"∀P Q:prod(prod(set(A), set(A)), A).",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"«chartsBiaffine»",
			"«fRespectsRing»",
			"image(f, A₀) = A₀",
			"image(f, A₁) = A₁",
			"P ∈ «kummerPairs»(n)",
			"Q ∈ «kummerPairs»(n)",
		},
		Conclusion: "kummer_pair_image(f, «product»(P, Q)) = " +
			"«product»(kummer_pair_image(f, P), kummer_pair_image(f, Q))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		f *Arrow[A, A],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n *Expr[Nat],
		P, Q *Expr[_KummerPair],
		data Fact,
	) {
		parts := a.Conjuncts(
			data,
			"the overlap lies in L",
			"the charts are biaffine",
			"f is a ring homomorphism",
			"f fixes the first chart",
			"f fixes the second chart",
			"P is a Kummer pair",
			"Q is a Kummer pair")
		fieldOps := a.TermAs[FieldOps[A]]("L")
		first := a.Have(
			"P satisfies the Kummer condition",
			"kummer_pair(L, A₀, A₁, A₀₁, n, P)",
			BySets(parts[5]))
		firstBounds := a.Have(
			"the lattices and the function of P lie in L",
			"fst(fst(P)) ⊆ L.carrier ∧ snd(fst(P)) ⊆ L.carrier ∧ snd(P) ∈ L.carrier",
			By(L, parts[0], first, At(inField, fieldOps, A0, A1, A01, n, P)))
		second := a.Have(
			"Q satisfies the Kummer condition",
			"kummer_pair(L, A₀, A₁, A₀₁, n, Q)",
			BySets(parts[6]))
		secondBounds := a.Have(
			"the lattices and the function of Q lie in L",
			"fst(fst(Q)) ⊆ L.carrier ∧ snd(fst(Q)) ⊆ L.carrier ∧ snd(Q) ∈ L.carrier",
			By(L, parts[0], second, At(inField, fieldOps, A0, A1, A01, n, Q)))
		charts := a.Have(
			"the two charts are subrings",
			"subring(field_ring(L), A₀) ∧ subring(field_ring(L), A₁)",
			By(data, invertible_lattice_pair.ChartRingsInField.Read(L).At(A0, A1, A01, t)))
		a.Show(
			"transport preserves the product of the lattice pairs and of the functions",
			Simp(Fwd(KummerPairImageDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(
				data,
				charts,
				firstBounds,
				secondBounds,
				invertible_lattice_pair.LatticePairImageMul.Read(L).At(
					f, A0, A1, a.TermAs[_Lattice]("fst(P)"), a.TermAs[_Lattice]("fst(Q)")),
				ring_homomorphism.MapMul.Read(parts[2]).AsFact().At(a.TermAs[A]("snd(P)"), a.TermAs[A]("snd(Q)"))))
	})
}

// Transport carries the class of a pair, its scalings by the nonzero
// functions, to the class of its image.
func transportPairClass(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀n:num. ∀P:prod(prod(set(A), set(A)), A).",
		Hypotheses: []string{
			"«fRespectsRing»",
			"image(f, «nonzero») = «nonzero»",
			"fst(fst(P)) ⊆ L.carrier",
			"snd(fst(P)) ⊆ L.carrier",
			"snd(P) ∈ L.carrier",
		},
		Conclusion: "image(kummer_pair_image(f), kummer_pair_class(L, n, P)) = " +
			"kummer_pair_class(L, n, kummer_pair_image(f, P))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		f *Arrow[A, A],
		n *Expr[Nat],
		P *Expr[_KummerPair],
		data Fact,
	) {
		parts := a.Conjuncts(
			data,
			"f respects the ring operations",
			"f maps the field units onto themselves",
			"the first lattice lies in L",
			"the second lattice lies in L",
			"the trivialization lies in L")
		carrier := a.TermAs[Set[A]]("«nonzero»")
		transport := a.TermAs[Fun[_KummerPair, _KummerPair]]("kummer_pair_image(f)")
		scaling := a.TermAs[Fun[A, _KummerPair]]("λg:A. «scaling»(g, P)")
		scalingOfImage := a.TermAs[Fun[A, _KummerPair]]("λg:A. «scaling»(g, kummer_pair_image(f, P))")
		multiplicative := a.Have(
			"multiplication in L gives a commutative monoid",
			"comm_monoid_on(L.carrier, L.mul, L.one)",
			By(comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))))
		square := a.Have(
			"transport commutes with the simultaneous scaling of both coordinates",
			Statement{
				Binders:    "∀g:A.",
				Hypotheses: []string{"g ∈ «nonzero»"},
				Conclusion: "kummer_pair_image(f, «scaling»(g, P)) = «scaling»(f(g), kummer_pair_image(f, P))",
			},
			Derive(func(b *Argument) {
				g := b.FixAs[A]("g")
				unit := b.Assume()
				power := b.TermAs[A]("monoid_pow(L.mul, L.one, g, n)")
				members := b.Have(
					"g and its n-th power lie in L",
					"g ∈ L.carrier ∧ monoid_pow(L.mul, L.one, g, n) ∈ L.carrier",
					BySets(unit, comm_monoid.PowIn.Read(multiplicative).AsFact().At(g, n)))
				lattice := b.Have(
					"the image scales the lattice by f(g)",
					"lattice_pair_image(f, lattice_pair_scale(L.mul, g, fst(P))) = "+
						"lattice_pair_scale(L.mul, f(g), lattice_pair_image(f, fst(P)))",
					By(
						members,
						data,
						invertible_lattice_pair.LatticePairImageScale.Read(L).AsFact().At(
							f, g, b.TermAs[_Lattice]("fst(P)"))))
				trivialization := b.Have(
					"the image multiplies the trivialization by the n-th power of f(g)",
					"f(L.mul(monoid_pow(L.mul, L.one, g, n), snd(P))) = "+
						"L.mul(monoid_pow(L.mul, L.one, f(g), n), f(snd(P)))",
					By(
						members,
						parts[4],
						ring_homomorphism.MapMul.Read(parts[0]).AsFact().At(power, b.TermAs[A]("snd(P)")),
						ring_homomorphism.RingMapPower.Read(parts[0]).AsFact().At(n, g)))
				b.Show(
					"the two scaled pairs have these coordinates",
					Simp(Fwd(KummerPairImageDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(lattice, trivialization))
			}))
		comp := a.Have(
			"the two maps of the units have the same image",
			"image(kummer_pair_image(f) ∘ λg:A. «scaling»(g, P), «nonzero») = "+
				"image((λg:A. «scaling»(g, kummer_pair_image(f, P))) ∘ f, «nonzero»)",
			Simp(Fwd(functions.ComposeApply)),
			By(
				square,
				set_image.ImageCongruence.At(
					a.TermAs[Fun[A, _KummerPair]]("λg:A. kummer_pair_image(f, «scaling»(g, P))"),
					a.TermAs[Fun[A, _KummerPair]]("λg:A. «scaling»(f(g), kummer_pair_image(f, P))"),
					carrier)))
		classes := a.Have(
			"the class of a pair is the set of its scalings by the nonzero functions",
			"∀Q:prod(prod(set(A), set(A)), A). "+
				"    kummer_pair_class(L, n, Q) = image(λg:A. «scaling»(g, Q), «nonzero»)",
			Simp(Fwd(set_basic.Extension), Fwd(set_basic.InImage), Fwd(InKummerPairClass)),
			BySets())
		a.Show(
			"f permutes the units, so the transported class is the class of the transport",
			By(
				comp,
				parts[1],
				set_image.ImageCompose.At(transport, scaling, carrier),
				set_image.ImageCompose.At(scalingOfImage, f, carrier),
				classes.At(P),
				classes.At(a.TermAs[_KummerPair]("kummer_pair_image(f, P)"))))
	})
}

// A Kummer class of level n consists of Kummer pairs of level n.
func pairsInKummerClass(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀L:field_ops(A). ∀A₀ A₁ A₀₁:set(A). ∀n:num. ∀X:set(prod(prod(set(A), set(A)), A)).",
		Hypotheses: []string{"X ∈ «kummer»(n).carrier"},
		Conclusion: "X ⊆ «kummerPairs»(n)",
	}, func(
		a *Argument,
		L *Expr[FieldOps[A]],
		A0, A1, A01 *Expr[Set[A]],
		n *Expr[Nat],
		X *Expr[Set[_KummerPair]],
		member Fact,
	) {
		class := a.Have(
			"X is a class for the multiple relation restricted to Kummer pairs",
			"∃P:prod(prod(set(A), set(A)), A). "+
				"    X = equivalence_class(relation_on(«kummerPairs»(n), kummer_pair_multiple(L, n)), P) ∧ "+
				"    P ∈ «kummerPairs»(n)",
			By(
				member,
				KummerClassGroupDef.At(L, A0, A1, A01, n),
				equivalence.InQuotientOn.At(
					a.TermAs[Set[_KummerPair]]("«kummerPairs»(n)"),
					a.TermAs[Fun2[_KummerPair, _KummerPair, Bool]]("kummer_pair_multiple(L, n)"),
					X)))
		P, rep := a.UnpackAs[_KummerPair](class, "P")
		a.Do(Simp(Fwd(set_basic.SubsetDef)))
		Q := a.FixAs[_KummerPair]("Q")
		in := a.Assume()
		a.Show(
			"the restricted relation requires Q to lie in its carrier",
			By(
				in,
				rep,
				equivalence.InClassOn.At(
					a.TermAs[Set[_KummerPair]]("«kummerPairs»(n)"),
					a.TermAs[Fun2[_KummerPair, _KummerPair, Bool]]("kummer_pair_multiple(L, n)"),
					P,
					Q)))
	})
}

// The lattice pair of a Kummer pair is invertible, and its two lattices
// and its function lie in the field.
func kummerPairInField(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀n:num. ∀P:prod(prod(set(A), set(A)), A).",
		Hypotheses: []string{"A₀₁ ⊆ L.carrier", "kummer_pair(L, A₀, A₁, A₀₁, n, P)"},
		Conclusion: "«invertible»(fst(P)) ∧ " +
			"fst(fst(P)) ⊆ L.carrier ∧ " +
			"snd(fst(P)) ⊆ L.carrier ∧ " +
			"snd(P) ∈ L.carrier",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		A0, A1, A01 *Expr[Set[A]],
		n *Expr[Nat],
		P *Expr[_KummerPair],
		data Fact,
	) {
		pair := a.Have(
			"a Kummer pair has an invertible lattice pair and a function in L",
			"«invertible»(fst(P)) ∧ snd(P) ∈ L.carrier",
			By(data, KummerPairDef.At(a.TermAs[FieldOps[A]]("L"), A0, A1, A01, n, P)))
		a.Show(
			"both charts of its invertible lattice lie in the field",
			By(
				data,
				pair,
				invertible_lattice_pair.InvertibleChartsInField.Read(L).At(
					A0, A1, A01, a.TermAs[_Lattice]("fst(P)"))))
	})
}

// Transport is one-to-one on the Kummer pairs: their lattice pairs are pairs
// of subsets of the field and their functions lie in it, where f is
// one-to-one (invertible_lattice_pair.LatticePairImageInjective).
func kummerTransportInjective(ctx *Script, inField *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀A₀ A₁ A₀₁:set(A). ∀n:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"injective_on(L.carrier, f)",
		},
		Conclusion: "injective_on(«kummerPairs»(n), kummer_pair_image(f))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		f *Arrow[A, A],
		A0, A1, A01 *Expr[Set[A]],
		n *Expr[Nat],
		inL, injective Fact,
	) {
		fieldOps := a.TermAs[FieldOps[A]]("L")
		lattices := a.Unfolded(
			a.Have(
				"transport tells apart pairs of subsets of the field",
				"injective_on({N:prod(set(A), set(A)) | fst(N) ⊆ L.carrier ∧ snd(N) ⊆ L.carrier}, "+
					"    lattice_pair_image(f))",
				By(
					injective,
					invertible_lattice_pair.LatticePairImageInjective.At(f, a.TermAs[Set[A]]("L.carrier")))),
			functions.InjectiveOnDef)
		points := a.Unfolded(injective, functions.InjectiveOnDef)
		a.Show(
			"a Kummer pair is determined by the transports of its lattice pair and of its function",
			Simp(Fwd(functions.InjectiveOnDef), Fwd(KummerPairImageDef)),
			Derive(func(b *Argument) {
				x, y := b.FixAs[_KummerPair]("x"), b.FixAs[_KummerPair]("y")
				given := b.Assume()
				kummer := b.Have(
					"x and y are Kummer pairs",
					"kummer_pair(L, A₀, A₁, A₀₁, n, x) ∧ kummer_pair(L, A₀, A₁, A₀₁, n, y)",
					BySets(given))
				xIn := b.Have(
					"the lattices and the function of x lie in the field",
					"fst(fst(x)) ⊆ L.carrier ∧ snd(fst(x)) ⊆ L.carrier ∧ snd(x) ∈ L.carrier",
					By(L, inL, kummer, At(inField, fieldOps, A0, A1, A01, n, x)))
				yIn := b.Have(
					"and so do those of y",
					"fst(fst(y)) ⊆ L.carrier ∧ snd(fst(y)) ⊆ L.carrier ∧ snd(y) ∈ L.carrier",
					By(L, inL, kummer, At(inField, fieldOps, A0, A1, A01, n, y)))
				b.Show(
					"both coordinates agree before transport",
					By(
						given,
						xIn,
						yIn,
						lattices.At(b.TermAs[_Lattice]("fst(x)"), b.TermAs[_Lattice]("fst(y)")),
						points.At(b.TermAs[A]("snd(x)"), b.TermAs[A]("snd(y)")),
						pairs.PairEq.At(
							b.TermAs[_Lattice]("lattice_pair_image(f, fst(x))"),
							b.TermAs[A]("f(snd(x))"),
							b.TermAs[_Lattice]("lattice_pair_image(f, fst(y))"),
							b.TermAs[A]("f(snd(y))")),
						pairs.PairEta.At(x),
						pairs.PairEta.At(y)))
			}))
	})
}

// ---------------------------------------------------------------------------
// Transport commutes with the projection and the transition
// ---------------------------------------------------------------------------

// Forgetting the function commutes with transport, on every set of pairs.
func forgetAfterImage(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀f:(A → A). ∀X:set(prod(prod(set(A), set(A)), A)).",
		Conclusion: "image(fst, image(kummer_pair_image(f), X)) = " +
			"image(lattice_pair_image(f), image(fst, X))",
	}, func(a *Argument, f *Arrow[A, A], X *Expr[Set[_KummerPair]]) {
		underlying := a.TermAs[Fun[_KummerPair, _Lattice]]("fst")
		onPairs := a.TermAs[Fun[_KummerPair, _KummerPair]]("kummer_pair_image(f)")
		onLattices := a.TermAs[Fun[_Lattice, _Lattice]]("lattice_pair_image(f)")
		first := a.TermAs[Fun[_KummerPair, _Lattice]]("fst ∘ kummer_pair_image(f)")
		second := a.TermAs[Fun[_KummerPair, _Lattice]]("lattice_pair_image(f) ∘ fst")
		points := a.Have(
			"the first component is the image of the underlying lattice",
			"∀P:prod(prod(set(A), set(A)), A). "+
				"    (fst ∘ kummer_pair_image(f))(P) = (lattice_pair_image(f) ∘ fst)(P)",
			Simp(Fwd(functions.ComposeApply), Fwd(KummerPairImageDef), Fwd(pairs.Fst)),
			Basic())
		a.Show(
			"the two composites therefore have the same image on X",
			By(
				points,
				set_image.ImageCongruence.At(first, second, X),
				set_image.ImageCompose.At(underlying, onPairs, X),
				set_image.ImageCompose.At(onLattices, underlying, X)))
	})
}

// Transport commutes with the transition from level l·n to level n: the
// transition is the union of the classes of the powered pairs, and transport
// carries each to the class of the powered pair of the image.
func transportTransitions(ctx *Script, below, powered, transition *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). " +
			"∀f:(A → A). " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀n l:num. " +
			"∀X:set(prod(prod(set(A), set(A)), A)).",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"«chartsBiaffine»",
			"«fRespectsRing»",
			"image(f, A₀) = A₀",
			"image(f, A₁) = A₁",
			"image(f, «nonzero») = «nonzero»",
			"X ∈ «kummer»(l * n).carrier",
		},
		Conclusion: "kummer_transition(L, A₀, A₁, n, l, image(kummer_pair_image(f), X)) = " +
			"image(kummer_pair_image(f), kummer_transition(L, A₀, A₁, n, l, X))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		f *Arrow[A, A],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n, l *Expr[Nat],
		X *Expr[Set[_KummerPair]],
		data Fact,
	) {
		fieldOps := a.TermAs[FieldOps[A]]("L")
		consists := a.Have(
			"the class consists of Kummer pairs of level l·n",
			"X ⊆ «kummerPairs»(l * n)",
			By(data, At(below, fieldOps, A0, A1, A01, a.TermAs[Nat]("l * n"), X)))
		agrees := a.Have(
			"on each member, transport commutes with the class of the powered pair",
			Statement{
				Binders:    "∀P:prod(prod(set(A), set(A)), A).",
				Hypotheses: []string{"P ∈ X"},
				Conclusion: "image(kummer_pair_image(f), kummer_pair_class(L, n, «powerPair»(l, P))) = " +
					"kummer_pair_class(L, n, «powerPair»(l, kummer_pair_image(f, P)))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[_KummerPair]("P")
				in := b.Assume()
				rep := b.Have(
					"P represents a class at the source level",
					"kummer_pair(L, A₀, A₁, A₀₁, l * n, P)",
					BySets(in, consists))
				b.Show(
					"transport the class of the powered pair",
					By(L, data, rep, At(powered, fieldOps, f, A0, A1, A01, t, n, l, P)))
			}))
		h := a.TermAs[Fun[_KummerPair, _KummerPair]]("kummer_pair_image(f)")
		d := a.TermAs[Fun[_KummerPair, Set[_KummerPair]]](
			"λP:prod(prod(set(A), set(A)), A). kummer_pair_class(L, n, «powerPair»(l, P))")
		a.Show(
			"the transition is the union of these classes",
			By(
				agrees,
				set_image.UnionsImageSquare.At(h, d, d, X),
				At(transition, fieldOps, A0, A1, n, l, X),
				At(
					transition, fieldOps, A0, A1, n, l, a.TermAs[Set[_KummerPair]]("image(kummer_pair_image(f), X)"))))
	})
}

// Transport carries the class of level n of the powered pair of a Kummer
// pair of level l·n to the class of the powered pair of its image.
func transportPoweredPairClass(ctx *Script, pairClass *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). " +
			"∀f:(A → A). " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀n l:num. " +
			"∀P:prod(prod(set(A), set(A)), A).",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"«chartsBiaffine»",
			"«fRespectsRing»",
			"image(f, A₀) = A₀",
			"image(f, A₁) = A₁",
			"image(f, «nonzero») = «nonzero»",
			"kummer_pair(L, A₀, A₁, A₀₁, l * n, P)",
		},
		Conclusion: "image(kummer_pair_image(f), kummer_pair_class(L, n, «powerPair»(l, P))) = " +
			"kummer_pair_class(L, n, «powerPair»(l, kummer_pair_image(f, P)))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		f *Arrow[A, A],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		n, l *Expr[Nat],
		P *Expr[_KummerPair],
		data Fact,
	) {
		fieldOps := a.TermAs[FieldOps[A]]("L")
		I := a.TermAs[_Lattice]("fst(P)")
		power := a.TermAs[_Lattice]("«pairPower»(fst(P), l)")
		powered := a.TermAs[_KummerPair]("«powerPair»(l, P)")
		base := a.Have(
			"P has an invertible lattice pair and a function in L",
			"«invertible»(fst(P)) ∧ snd(P) ∈ L.carrier",
			By(data, KummerPairDef.At(fieldOps, A0, A1, A01, a.TermAs[Nat]("l * n"), P)))
		monoid := a.Have(
			"invertible lattice pairs form a commutative monoid",
			"comm_monoid_on(«invertibles», «pairMul», (A₀, A₁))",
			By(data, invertible_lattice_pair.InvertiblePairsCommMonoid.Read(L).At(A0, A1, A01, t)))
		invertible := a.Have(
			"the powered lattice is invertible",
			"«invertible»(«pairPower»(fst(P), l))",
			BySets(base, comm_monoid.PowIn.Read(monoid).AsFact().At(I, l)))
		bounds := a.Have(
			"the powered lattice has both coordinates in L",
			"fst(«pairPower»(fst(P), l)) ⊆ L.carrier ∧ snd(«pairPower»(fst(P), l)) ⊆ L.carrier",
			By(
				data,
				invertible,
				invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, power)))
		powerMap := a.Have(
			"the lattice image preserves this power",
			"lattice_pair_image(f, «pairPower»(fst(P), l)) = «pairPower»(lattice_pair_image(f, fst(P)), l)",
			By(data, base, invertible_lattice_pair.LatticePairImagePow.Read(L).At(f, A0, A1, A01, t, I, l)))
		commutes := a.Have(
			"taking the powered pair commutes with transport",
			"kummer_pair_image(f, «powerPair»(l, P)) = «powerPair»(l, kummer_pair_image(f, P))",
			Simp(Fwd(KummerPairImageDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(powerMap))
		inside := a.Have(
			"the lattices and the function of the powered pair lie in L",
			"fst(fst(«powerPair»(l, P))) ⊆ L.carrier ∧ "+
				"snd(fst(«powerPair»(l, P))) ⊆ L.carrier ∧ "+
				"snd(«powerPair»(l, P)) ∈ L.carrier",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(bounds, base))
		class := a.Have(
			"transport commutes with the class of the powered pair",
			"image(kummer_pair_image(f), kummer_pair_class(L, n, «powerPair»(l, P))) = "+
				"kummer_pair_class(L, n, kummer_pair_image(f, «powerPair»(l, P)))",
			By(L, data, inside, At(pairClass, fieldOps, f, n, powered)))
		a.Show(
			"substitute the transport of the powered pair",
			By(class, commutes))
	})
}

// The transition of a set of pairs is the union of the classes of level n of
// their powered pairs.
func transitionAsUnion(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_ops(A). ∀A₀ A₁:set(A). ∀n l:num. ∀X:set(prod(prod(set(A), set(A)), A)).",
		Conclusion: "kummer_transition(L, A₀, A₁, n, l, X) = " +
			"⋃image(λP:prod(prod(set(A), set(A)), A). kummer_pair_class(L, n, «powerPair»(l, P)), X)",
	}, func(a *Argument) {
		a.Show(
			"unpack the multiple relation at the powered pair",
			Simp(
				Fwd(KummerTransitionDef),
				Fwd(set_image.UnionsImage),
				Fwd(KummerPairClassDef),
				Fwd(equivalence.InClass)),
			BySets())
	})
}

// ---------------------------------------------------------------------------
// The Frobenius of the geometric curve
// ---------------------------------------------------------------------------

// KummerFrobenius — the Frobenius of the geometric curve acts on its Kummer
// classes by transport, compatibly with the projection to classes of pairs
// and with the transition maps: the geometric charts are a curve over the
// line of the geometric function field
// (geometric_curve.GeometricCurveOverLine), the Frobenius is a chart
// automorphism of it (geometric_curve.GeometricFrobeniusChartAutomorphism),
// and KummerTransport applies.
var KummerFrobenius = kummerFrobeniusThm{family.Add(registry.ProofEntry{
	Name: "KummerFrobenius",
	Key:  "prop_efddac199dfd3e4",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n l:num.",
		Conclusion: "group_isomorphism(«geometricKummer»(n), " +
			"    «geometricKummer»(n), " +
			"    «frobeniusOnKummer») ∧ " +
			"(∀C:set(prod(prod(set(A), set(A)), A)). " +
			"    C ∈ «geometricKummer»(n).carrier ⇒ " +
			"    image(fst, «frobeniusOnKummer»(C)) = «frobeniusOnClasses»(image(fst, C))) ∧ " +
			"(∀C:set(prod(prod(set(A), set(A)), A)). " +
			"    C ∈ «geometricKummer»(l * n).carrier ⇒ " +
			"    «geometricKummerTransition»(n, l, «frobeniusOnKummer»(C)) = " +
			"    «frobeniusOnKummer»(«geometricKummerTransition»(n, l, C)))",
	}, func(
		a *Argument,
		x Fact,
		n, l *Expr[Nat],
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		C0, C1, C01 :=
			a.TermAs[Set[A]]("«geometricChart0»"),
			a.TermAs[Set[A]]("«geometricChart1»"),
			a.TermAs[Set[A]]("«geometricOverlap»")
		f := a.TermAs[Fun[A, A]](
			"permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants))")
		curve := a.Conjuncts(
			GroupPremises(
				fieldK, smooth, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
			"the geometric field is a subfield of M",
			"so its function field is a field",
			"and the geometric charts are a curve over the line of the algebraic constants",
			"the overlap lies in the geometric field",
			"and the charts are biaffine")
		a.Show(
			"transport along the Frobenius, a chart automorphism of the curve",
			By(
				curve[1],
				curve[2],
				closed,
				fieldK,
				smooth,
				algebraic_curve.CurveLatticeData.Read(curve[1]).At(constants, C0, C1, C01, t),
				geometric_curve.GeometricFrobeniusChartAutomorphism.Read(x),
				KummerTransport.Read(curve[1]).At(f, C0, C1, C01, t, n, l)))
	}),
	Reading: "Transport replaces each subset by its image and the function by its value; the " +
		"classes fixed by it are those of pairs defined over the field of constants, which no " +
		"member here states. The three conjuncts are what makes the comparison with the classes of " +
		"degree zero, and its passage to the limit over the levels ℓ^j, commute with the Frobenius.",
})}
