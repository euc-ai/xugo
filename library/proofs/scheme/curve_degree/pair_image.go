// pair_image.go — classes of pairs carried along a ring endomorphism of
// the field that keeps its nonzero elements: the class of a pair goes to
// the class of the transported pair, and a pair of degree at least the
// genus goes to one of nonnegative degree; and a chart automorphism of a
// curve over the line acting on the invertible pairs and on their classes.

package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// PairClassImage — a ring endomorphism f of the field that carries its
// nonzero elements onto themselves carries the class of a pair N inside
// the field to the class of the transported pair. A class is the set of
// nonzero multiples a · N, and f carries a · N to f(a) · f(N)
// (LatticePairImageScale); as a runs over the nonzero elements so does
// f(a).
var PairClassImage = pairClassImageThm{family.Add(registry.ProofEntry{
	Name: "PairClassImage",
	Key:  "prop_5e99c89b782d1914",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀N:prod(set(A), set(A)).",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(L), field_ring(L), f)",
			"image(f, L.carrier ∖ {L.zero}) = L.carrier ∖ {L.zero}",
			"fst(N) ⊆ L.carrier",
			"snd(N) ⊆ L.carrier",
		},
		Conclusion: "image(lattice_pair_image(f), curve_pair_class(field_ring(L), N)) = " +
			"curve_pair_class(field_ring(L), lattice_pair_image(f, N))",
	},
		func(a *Argument, L field.FieldFact[on.L], f *Arrow[A, A], N *Expr[_LatticePair], h Fact) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
			units := a.TermAs[Set[A]]("L.carrier ∖ {L.zero}")
			transport := a.TermAs[Fun[_LatticePair, _LatticePair]]("lattice_pair_image(f)")
			scaleN := a.TermAs[Fun[A, _LatticePair]]("λa:A. lattice_pair_scale(L.mul, a, N)")
			scaleImage := a.TermAs[Fun[A, _LatticePair]](
				"λa:A. lattice_pair_scale(L.mul, a, lattice_pair_image(f, N))")
			orbits := a.Have(
				"a class is the set of nonzero multiples of its pair",
				"∀P:prod(set(A), set(A)). "+
					"    curve_pair_class(field_ring(L), P) = "+
					"    image(λa:A. lattice_pair_scale(L.mul, a, P), L.carrier ∖ {L.zero})",
				Derive(func(b *Argument) {
					P := b.FixAs[_LatticePair]("P")
					b.Show(
						"a member of the class is a nonzero multiple of P",
						BySets(At(InPairClass.Inst[A](), fieldRing, P)))
				}))
			scalarSquare := a.Have(
				"f carries each nonzero multiple of N to the image multiple of the transport",
				Statement{
					Binders: "∀a:A.",
					Hypotheses: []string{
						"a ∈ L.carrier ∖ {L.zero}",
					},
					Conclusion: "lattice_pair_image(f, lattice_pair_scale(L.mul, a, N)) = " +
						"lattice_pair_scale(L.mul, f(a), lattice_pair_image(f, N))",
				},
				Derive(func(b *Argument) {
					scalar := b.FixAs[A]("a")
					nonzero := b.Assume()
					inField := b.Have(
						"a nonzero element is an element",
						"a ∈ L.carrier",
						BySets(nonzero))
					b.Show(
						"f carries a · N to f(a) · f(N)",
						By(
							h,
							invertible_lattice_pair.LatticePairImageScale.Read(L).At(f, b.MemberOf[on.L](scalar, inField), N)))
				}))
			images := a.Have(
				"the two composites have the same image on the nonzero elements",
				"image(lattice_pair_image(f) ∘ (λa:A. lattice_pair_scale(L.mul, a, N)), L.carrier ∖ {L.zero}) = "+
					"image((λa:A. lattice_pair_scale(L.mul, a, lattice_pair_image(f, N))) ∘ f, L.carrier ∖ {L.zero})",
				By(
					scalarSquare,
					set_image.ImageCongruence.At(
						a.TermAs[Fun[A, _LatticePair]]("lattice_pair_image(f) ∘ λa:A. lattice_pair_scale(L.mul, a, N)"),
						a.TermAs[Fun[A, _LatticePair]](
							"(λa:A. lattice_pair_scale(L.mul, a, lattice_pair_image(f, N))) ∘ f"),
						units),
					functions.ComposeApply.At(transport, scaleN),
					functions.ComposeApply.At(scaleImage, f)))
			a.Show(
				"so the image of the class of N is the class of the transport",
				By(
					h,
					images,
					set_image.ImageCompose.At(transport, scaleN, units),
					set_image.ImageCompose.At(scaleImage, f, units),
					orbits.At(N),
					orbits.At(a.TermAs[_LatticePair]("lattice_pair_image(f, N)"))))
		}),
})}

// LargeDegreeImageNonneg — a map of the field that keeps its nonzero
// elements nonzero carries an invertible pair of degree at least the
// genus, whose transport is invertible, to a pair of nonnegative degree:
// the pair has a nonzero section a (LargeDegreeHasSection), and f(a) is a
// nonzero section of the transport (SectionDegreeNonneg).
var LargeDegreeImageNonneg = largeDegreeImageNonnegThm{family.Add(registry.ProofEntry{
	Name: "LargeDegreeImageNonneg",
	Key:  "prop_efd20b1af64d09a3",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀f:(A → A). ∀N:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«wcDatum»",
			"image(f, L.carrier ∖ {L.zero}) ⊆ L.carrier ∖ {L.zero}",
			"«wdInvertible»(N)",
			"«wdInvertible»(lattice_pair_image(f, N))",
			"«wdGenus» ≤ «wdDegree»(N)",
		},
		Conclusion: "&0 ≤ «wdDegree»(lattice_pair_image(f, N))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			f *Arrow[A, A],
			N *Expr[_LatticePair],
			h Fact,
		) {
			section, nonzero := a.ObtainAs[A](
				"a pair of degree at least the genus has a nonzero section a",
				"∃a:A. a ∈ lattice_pair_h0(«wcField», N).carrier ∧ a ≠ L.zero",
				By(h, LargeDegreeHasSection.Read(L).At(k, A0, A1, A01, t, N)))
			inBoth := a.Have(
				"the section lies in both chart modules",
				"a ∈ fst(N) ∧ a ∈ snd(N)",
				BySets(nonzero))
			unit := a.Have(
				"so it is a nonzero element of the field",
				"a ∈ L.carrier ∖ {L.zero}",
				BySets(nonzero, h, invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, N)))
			imageUnit := a.Have(
				"and its image is one",
				"f(a) ∈ L.carrier ∖ {L.zero}",
				BySets(h, unit, set_image.FunInImage.At(f, a.TermAs[Set[A]]("L.carrier ∖ {L.zero}"), section)))
			imageSection := a.Have(
				"the image lies in both charts of the transport: it is a section of it",
				"f(a) ∈ lattice_pair_h0(«wcField», lattice_pair_image(f, N)).carrier",
				BySets(
					inBoth,
					set_image.FunInImage.At(f, a.TermAs[Set[A]]("fst(N)"), section),
					set_image.FunInImage.At(f, a.TermAs[Set[A]]("snd(N)"), section),
					invertible_lattice_pair.LatticePairImageComponents.At(f, N)))
			nonzeroImage := a.Have(
				"so the image of the section is not zero",
				"f(a) ≠ L.zero",
				BySets(imageUnit))
			a.Show(
				"a pair with a nonzero section has nonnegative degree",
				By(
					h,
					imageSection,
					nonzeroImage,
					SectionDegreeNonneg.Read(L).At(
						k,
						A0,
						A1,
						A01,
						t,
						a.TermAs[A]("f(a)"),
						a.TermAs[_LatticePair]("lattice_pair_image(f, N)"))))
		}),
})}

// ChartAutomorphismAction — a chart automorphism f of a curve over the line
// acts by transport on the invertible pairs, on their classes and on the
// classes of degree zero, by automorphisms of the three groups that keep
// invertibility and the degree and carry the class of each pair to the
// class of its image. f permutes the invertible pairs
// (invertible_lattice_pair.InvertiblePairsImage) and is multiplicative on
// them, so it is an automorphism of their group, which descends to the
// classes, a class being the nonzero multiples of a pair (PairClassImage).
// It keeps the degree by the degree's rigidity: the degree d and the
// degree e of the image are homomorphisms to ℤ taking the same values;
// where d reaches the genus a pair has a nonzero section, whose image is a
// nonzero section of the image pair, so e is nonnegative there; and two
// such homomorphisms are equal (int_lattice.IntegerHomomorphismsAgree).
// Keeping the degree, the action keeps the classes of degree zero.
var ChartAutomorphismAction = chartAutomorphismActionThm{family.Add(registry.ProofEntry{
	Name: "ChartAutomorphismAction",
	Key:  "prop_2f0fa4ef1ea8e116",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀f:(A → A).",
		Hypotheses: []string{
			"«wcDatum»",
			"chart_automorphism(L, A₀, A₁, A₀₁, f)",
		},
		Conclusion: "group_isomorphism(«pairGroup», «pairGroup», lattice_pair_image(f)) ∧ " +
			"group_isomorphism(«pic», «pic», image(lattice_pair_image(f))) ∧ " +
			"group_isomorphism(«picZero», «picZero», image(lattice_pair_image(f))) ∧ " +
			"(∀N:prod(set(A), set(A)). " +
			"    «wdInvertible»(N) ⇒ " +
			"    «wdInvertible»(lattice_pair_image(f, N)) ∧ " +
			"    «wdDegree»(lattice_pair_image(f, N)) = «wdDegree»(N) ∧ " +
			"    image(lattice_pair_image(f), curve_pair_class(field_ring(L), N)) = " +
			"    curve_pair_class(field_ring(L), lattice_pair_image(f, N)))",
		Abbrev: Abbrev{
			{Name: "pairGroup", Text: "invertible_pair_group(field_ring(L), A₀, A₁, A₀₁)"},
			{Name: "pic", Text: "curve_pic_group(field_ring(L), A₀, A₁, A₀₁)"},
			{Name: "picZero", Text: "curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁)"},
			{Name: "invertiblePairs", Text: "{N:prod(set(A), set(A)) | «wdInvertible»(N)}"},
			{Name: "degreeZeroPairs", Text: "{N:prod(set(A), set(A)) | " +
				"    «wdInvertible»(N) ∧ «wdDegree»(N) = &0}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The action on the invertible pairs and on their classes.
		onPairs := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀f:(A → A).",
			Hypotheses: []string{
				"«wcDatum»",
				"chart_automorphism(L, A₀, A₁, A₀₁, f)",
			},
			Conclusion: "group_isomorphism(«pairGroup», «pairGroup», lattice_pair_image(f)) ∧ " +
				"group_isomorphism(«pic», «pic», image(lattice_pair_image(f))) ∧ " +
				"(∀N:prod(set(A), set(A)). " +
				"    «wdInvertible»(N) ⇒ " +
				"    «wdInvertible»(lattice_pair_image(f, N)) ∧ " +
				"    image(lattice_pair_image(f), curve_pair_class(field_ring(L), N)) = " +
				"    curve_pair_class(field_ring(L), lattice_pair_image(f, N)))",
		},
			func(
				a *Argument,
				L field.FieldFact[on.L],
				k, A0, A1, A01 *Expr[Set[A]],
				t *Expr[A],
				f *Arrow[A, A],
				curve, automorphism Fact,
			) {
				fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
				classMap := a.TermAs[Fun[_LatticePair, Set[_LatticePair]]]("curve_pair_class(field_ring(L))")
				transport := a.TermAs[Fun[_LatticePair, _LatticePair]]("lattice_pair_image(f)")
				classTransport := a.TermAs[Fun[Set[_LatticePair], Set[_LatticePair]]](
					"image(lattice_pair_image(f))")
				pairGroup := a.TermAs[group.GroupOps[_LatticePair]]("«pairGroup»")
				pic := a.TermAs[group.GroupOps[Set[_LatticePair]]]("«pic»")
				invertiblePairs := a.TermAs[Set[_LatticePair]]("«invertiblePairs»")
				pairRecord := invertible_lattice_pair.InvertiblePairGroupDef.At(fieldRing, A0, A1, A01)
				maps := a.Conjuncts(
					invertible_lattice_pair.ChartAutomorphismParts.Read(automorphism),
					"f is a ring homomorphism of the field",
					"one-to-one on it",
					"onto it",
					"keeping the nonzero elements",
					"keeping the first chart",
					"the second",
					"and the overlap")
				datum := a.Have(
					"the charts are biaffine, their overlap in the field",
					"A₀₁ ⊆ L.carrier ∧ biaffine(«wcOverlap», A₀, A₁, t, L.inv(t))",
					By(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
				classes := a.Conjuncts(
					GroupPremises(datum, PairClassHomomorphism.Read(L).At(A0, A1, A01, t)),
					"passing to classes is a homomorphism of groups",
					"onto the Picard group")
				pairsGroup := a.Have(
					"the invertible pairs form a group",
					"group_on(«pairGroup»)",
					By(
						datum,
						invertible_lattice_pair.InvertiblePairsGroup.Read(L).At(A0, A1, A01, t),
						abelian_group.GroupOn.At(pairGroup)))
				charts := a.Have(
					"the charts and the overlap are subrings of the field",
					"subring(field_ring(L), A₀) ∧ subring(field_ring(L), A₁) ∧ subring(field_ring(L), A₀₁)",
					By(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
				invariant := a.Have(
					"so f permutes the invertible pairs",
					"image(lattice_pair_image(f), «invertiblePairs») = «invertiblePairs»",
					By(charts, automorphism, invertible_lattice_pair.InvertiblePairsImage.Read(L).At(f, A0, A1, A01)))
				bounds := a.Have(
					"both chart modules of each invertible pair lie in the field",
					"∀N:prod(set(A), set(A)). N ∈ «invertiblePairs» ⇒ fst(N) ⊆ L.carrier ∧ snd(N) ⊆ L.carrier",
					BySets(invertible_lattice_pair.InvertibleChartsInField.Read(L).AsFact().At(A0, A1, A01)))
				imagesInvertible := a.Have(
					"so f carries invertible pairs to invertible pairs",
					"∀N:prod(set(A), set(A)). N ∈ «invertiblePairs» ⇒ lattice_pair_image(f, N) ∈ «invertiblePairs»",
					BySets(
						invariant,
						At(
							set_image.FunInImage.Inst(TypeBinder.BindA[_LatticePair](), TypeBinder.BindB[_LatticePair]()),
							transport,
							invertiblePairs)))
				imageClass := a.Have(
					"and the class of an invertible pair to the class of its image",
					Statement{
						Binders: "∀N:prod(set(A), set(A)).",
						Hypotheses: []string{
							"N ∈ «invertiblePairs»",
						},
						Conclusion: "image(lattice_pair_image(f), curve_pair_class(field_ring(L), N)) = " +
							"curve_pair_class(field_ring(L), lattice_pair_image(f, N))",
					},
					Derive(func(b *Argument) {
						N := b.FixAs[_LatticePair]("N")
						member := b.Assume()
						inField := b.Have(
							"both chart modules of the pair lie in the field",
							"fst(N) ⊆ L.carrier ∧ snd(N) ⊆ L.carrier",
							By(member, bounds))
						b.Show(
							"f keeps the nonzero elements, so it carries the class to the class",
							By(maps[0], maps[3], inField, PairClassImage.Read(L).At(f, N)))
					}))
				imageProduct := a.Have(
					"f carries a product of invertible pairs to the product of the images",
					Statement{
						Binders: "∀U V:prod(set(A), set(A)).",
						Hypotheses: []string{
							"U ∈ «invertiblePairs»",
							"V ∈ «invertiblePairs»",
						},
						Conclusion: "lattice_pair_image(f, «wdMul»(U, V)) = " +
							"«wdMul»(lattice_pair_image(f, U), lattice_pair_image(f, V))",
					},
					By(
						maps[0],
						maps[4],
						maps[5],
						charts,
						bounds,
						invertible_lattice_pair.LatticePairImageMul.Read(L).AsFact().At(f, A0, A1)))
				pairHom := a.Have(
					"so its action on the invertible pairs is a homomorphism",
					"group_homomorphism(«pairGroup», «pairGroup», lattice_pair_image(f))",
					By(
						pairsGroup,
						imagesInvertible,
						imageProduct,
						pairRecord,
						group_homomorphism.GroupHomomorphism.At(pairGroup, pairGroup, transport)))
				fieldPairs := a.TermAs[Set[_LatticePair]](
					"{N:prod(set(A), set(A)) | fst(N) ⊆ L.carrier ∧ snd(N) ⊆ L.carrier}")
				inFieldPairs := a.Have(
					"the invertible pairs are pairs of subsets of the field",
					"«invertiblePairs» ⊆ {N:prod(set(A), set(A)) | fst(N) ⊆ L.carrier ∧ snd(N) ⊆ L.carrier}",
					BySets(bounds))
				pairInjective := a.Have(
					"f is one-to-one on the field, so its action is one-to-one on the invertible pairs",
					"injective_on(«invertiblePairs», lattice_pair_image(f))",
					By(
						maps[1],
						inFieldPairs,
						invertible_lattice_pair.LatticePairImageInjective.At(f, a.TermAs[Set[A]]("L.carrier")),
						functions.InjectiveOnSubset.At(transport, invertiblePairs, fieldPairs)))
				multiples := a.Have(
					"a nonzero multiple of an invertible pair is invertible",
					Statement{
						Binders: "∀U V:prod(set(A), set(A)).",
						Hypotheses: []string{
							"«wdInvertible»(U)",
							"curve_pair_multiple(field_ring(L), U, V)",
						},
						Conclusion: "«wdInvertible»(V)",
					},
					By(
						curve,
						algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t),
						PairMultipleInvertible.Read(L).AsFact().At(A0, A1, A01, t)))
				classesOfPairs := a.Have(
					"a Picard class consists of invertible pairs",
					"∀X:set(prod(set(A), set(A))). X ∈ «pic».carrier ⇒ X ⊆ «invertiblePairs»",
					Derive(func(b *Argument) {
						X := b.FixAs[Set[_LatticePair]]("X")
						member := b.Assume()
						N, represented := b.ObtainAs[_LatticePair](
							"it is the class of an invertible pair N",
							"∃N:prod(set(A), set(A)). N ∈ «invertiblePairs» ∧ X = curve_pair_class(field_ring(L), N)",
							By(member, classes[1], set_basic.InImage.At(classMap, invertiblePairs, X)))
						b.Show(
							"a member of the class of N is a nonzero multiple of N",
							BySets(
								represented,
								multiples,
								CurvePairClassDef.At(fieldRing, N),
								At(
									equivalence.InClass.Inst[_LatticePair](),
									b.TermAs[Fun2[_LatticePair, _LatticePair, Bool]]("curve_pair_multiple(field_ring(L))"),
									N)))
					}))
				separated := a.Have(
					"so it tells apart sets of invertible pairs by their images",
					Statement{
						Binders: "∀s u:set(prod(set(A), set(A))).",
						Hypotheses: []string{
							"s ⊆ «invertiblePairs»",
							"u ⊆ «invertiblePairs»",
							"image(lattice_pair_image(f), s) = image(lattice_pair_image(f), u)",
						},
						Conclusion: "s = u",
					},
					By(pairInjective, set_image.InjectiveOnImage.At(transport, invertiblePairs)))
				classInjective := a.Have(
					"and its action on classes is one-to-one on the Picard group",
					"injective_on(«pic».carrier, image(lattice_pair_image(f)))",
					Simp(Fwd(functions.InjectiveOnDef)),
					Derive(func(b *Argument) {
						X, Y := b.FixAs[Set[_LatticePair]]("X"), b.FixAs[Set[_LatticePair]]("Y")
						given := b.Assume()
						b.Show(
							"two Picard classes are sets of invertible pairs",
							By(given, classesOfPairs.At(X), classesOfPairs.At(Y), separated.At(X, Y)))
					}))
				pairAutomorphism := a.Have(
					"the action on the invertible pairs is an automorphism",
					"group_isomorphism(«pairGroup», «pairGroup», lattice_pair_image(f))",
					By(
						invariant,
						pairHom,
						pairInjective,
						pairRecord,
						group_homomorphism.GroupIsomorphismDef.At(pairGroup, pairGroup, transport)))
				picAutomorphism := a.Have(
					"it descends along the class map to an automorphism of the Picard group",
					"group_isomorphism(«pic», «pic», image(lattice_pair_image(f)))",
					By(
						classes[0],
						classes[1],
						pairAutomorphism,
						classInjective,
						imageClass,
						pairRecord,
						group_homomorphism.DescendAutomorphism.At(pairGroup, pic, classMap, transport, classTransport)))
				onRepresentatives := a.Have(
					"each invertible pair goes to an invertible pair, its class to the class of the image",
					Statement{
						Binders: "∀N:prod(set(A), set(A)).",
						Hypotheses: []string{
							"«wdInvertible»(N)",
						},
						Conclusion: "«wdInvertible»(lattice_pair_image(f, N)) ∧ " +
							"image(lattice_pair_image(f), curve_pair_class(field_ring(L), N)) = " +
							"curve_pair_class(field_ring(L), lattice_pair_image(f, N))",
					},
					BySets(imageClass, imagesInvertible))
				a.Show(
					"the action on pairs, on classes, and on each pair",
					By(pairAutomorphism, picAutomorphism, onRepresentatives))
			})
		// The action keeps the degree of each invertible pair.
		onDegrees := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀f:(A → A).",
			Hypotheses: []string{
				"«wcDatum»",
				"chart_automorphism(L, A₀, A₁, A₀₁, f)",
			},
			Conclusion: "∀N:prod(set(A), set(A)). " +
				"    «wdInvertible»(N) ⇒ «wdDegree»(lattice_pair_image(f, N)) = «wdDegree»(N)",
		},
			func(
				a *Argument,
				L field.FieldFact[on.L],
				k, A0, A1, A01 *Expr[Set[A]],
				t *Expr[A],
				f *Arrow[A, A],
				curve, automorphism Fact,
			) {
				fieldOps := a.TermAs[FieldOps[A]]("L")
				transport := a.TermAs[Fun[_LatticePair, _LatticePair]]("lattice_pair_image(f)")
				pairGroup := a.TermAs[group.GroupOps[_LatticePair]]("«pairGroup»")
				pairCarrier := a.TermAs[Set[_LatticePair]]("«pairGroup».carrier")
				integers := a.TermAs[group.GroupOps[Int]]("additive_group(int_ring)")
				degree := a.TermAs[Fun[_LatticePair, Int]]("«wdDegree»")
				imageDegree := a.TermAs[Fun[_LatticePair, Int]]("«wdDegree» ∘ lattice_pair_image(f)")
				pairIso := a.Have(
					"the action on the invertible pairs is an automorphism",
					"group_isomorphism(«pairGroup», «pairGroup», lattice_pair_image(f))",
					By(L, curve, automorphism, At(onPairs, fieldOps, k, A0, A1, A01, t, f)))
				onto := a.Have(
					"the action is a homomorphism of the invertible pairs onto themselves",
					"group_homomorphism(«pairGroup», «pairGroup», lattice_pair_image(f)) ∧ "+
						"image(lattice_pair_image(f), «pairGroup».carrier) = «pairGroup».carrier",
					By(pairIso, group_homomorphism.GroupIsomorphismDef.At(pairGroup, pairGroup, transport)))
				keeps := a.Have(
					"the invertible pairs form a group, which the action keeps",
					"group_on(«pairGroup») ∧ "+
						"(∀N:prod(set(A), set(A)). "+
						"    N ∈ «pairGroup».carrier ⇒ lattice_pair_image(f, N) ∈ «pairGroup».carrier)",
					By(
						onto,
						group_homomorphism.Source.At(pairGroup, pairGroup, transport),
						At(
							group_homomorphism.MapIn.Inst(TypeBinder.BindA[_LatticePair](), TypeBinder.BindB[_LatticePair]()),
							pairGroup,
							pairGroup,
							transport)))
				sums := a.Have(
					"the degree of a product of invertible pairs is the sum of the degrees",
					Statement{
						Binders: "∀U V:prod(set(A), set(A)).",
						Hypotheses: []string{
							"U ∈ «pairGroup».carrier",
							"V ∈ «pairGroup».carrier",
						},
						Conclusion: "«wdDegree»(«pairGroup».mul(U, V)) = " +
							"additive_group(int_ring).mul(«wdDegree»(U), «wdDegree»(V))",
					},
					BySets(curve, DegreeAdditive.Read(L).AsFact().At(k, A0, A1, A01, t)))
				integerValues := a.Have(
					"every degree is an integer",
					Statement{
						Binders: "∀N:prod(set(A), set(A)).",
						Hypotheses: []string{
							"N ∈ «pairGroup».carrier",
						},
						Conclusion: "«wdDegree»(N) ∈ additive_group(int_ring).carrier",
					},
					BySets())
				degreeHomomorphism := a.Have(
					"so the degree is a homomorphism to the integers",
					"group_homomorphism(«pairGroup», additive_group(int_ring), «wdDegree»)",
					By(
						keeps,
						int_real_lift.AddGroupOn,
						sums,
						integerValues,
						group_homomorphism.GroupHomomorphism.At(pairGroup, integers, degree)))
				imageDegreeHomomorphism := a.Have(
					"and so is the degree of the image",
					"group_homomorphism(«pairGroup», additive_group(int_ring), «wdDegree» ∘ lattice_pair_image(f))",
					By(
						onto,
						degreeHomomorphism,
						group_homomorphism.ComposeHom.At(pairGroup, pairGroup, transport, integers, degree)))
				sameValues := a.Have(
					"the two take the same values, the action being onto",
					"image(«wdDegree» ∘ lattice_pair_image(f), «pairGroup».carrier) = "+
						"image(«wdDegree», «pairGroup».carrier)",
					By(onto, set_image.ImageCompose.At(degree, transport, pairCarrier)))
				nonzeroKept := a.Have(
					"f keeps the nonzero elements nonzero",
					"image(f, L.carrier ∖ {L.zero}) ⊆ L.carrier ∖ {L.zero}",
					BySets(invertible_lattice_pair.ChartAutomorphismParts.Read(automorphism)))
				nonnegative := a.Have(
					"where the degree reaches the genus, the degree of the image is nonnegative",
					Statement{
						Binders: "∀N:prod(set(A), set(A)).",
						Hypotheses: []string{
							"N ∈ «pairGroup».carrier",
							"«wdGenus» ≤ «wdDegree»(N)",
						},
						Conclusion: "&0 ≤ («wdDegree» ∘ lattice_pair_image(f))(N)",
					},
					Derive(func(b *Argument) {
						N := b.FixAs[_LatticePair]("N")
						given := b.Assume()
						invertibles := b.Have(
							"the pair and its image are invertible",
							"«wdInvertible»(N) ∧ «wdInvertible»(lattice_pair_image(f, N))",
							BySets(given, keeps))
						b.Show(
							"a nonzero section of the pair goes to a nonzero section of the image",
							By(
								curve,
								nonzeroKept,
								invertibles,
								given,
								LargeDegreeImageNonneg.Read(L).At(k, A0, A1, A01, t, f, N),
								functions.ComposeApply.At(degree, transport)))
					}))
				a.Show(
					"two homomorphisms to the integers with the same values "+
						"agree, one nonnegative where the other reaches the genus",
					Derive(func(b *Argument) {
						N := b.FixAs[_LatticePair]("N")
						invertible := b.Assume()
						member := b.Have(
							"the pair is a point of the group of invertible pairs",
							"N ∈ «pairGroup».carrier",
							BySets(invertible))
						b.Show(
							"so the degree of its image is its degree",
							By(
								degreeHomomorphism,
								imageDegreeHomomorphism,
								sameValues,
								nonnegative,
								member,
								functions.ComposeApply.At(degree, transport),
								int_lattice.IntegerHomomorphismsAgree.At(
									pairGroup,
									degree,
									imageDegree,
									b.TermAs[Nat]("curve_genus(field_ring(L), k, A₀, A₁, A₀₁)"),
									N)))
					}))
			})
		// Keeping the degree, the action keeps the classes of degree zero.
		onPicZero := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀f:(A → A).",
			Hypotheses: []string{
				"«wcDatum»",
				"chart_automorphism(L, A₀, A₁, A₀₁, f)",
			},
			Conclusion: "group_isomorphism(«picZero», «picZero», image(lattice_pair_image(f)))",
		},
			func(
				a *Argument,
				L field.FieldFact[on.L],
				k, A0, A1, A01 *Expr[Set[A]],
				t *Expr[A],
				f *Arrow[A, A],
				curve, automorphism Fact,
			) {
				fieldOps := a.TermAs[FieldOps[A]]("L")
				fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
				classMap := a.TermAs[Fun[_LatticePair, Set[_LatticePair]]]("curve_pair_class(field_ring(L))")
				transport := a.TermAs[Fun[_LatticePair, _LatticePair]]("lattice_pair_image(f)")
				classTransport := a.TermAs[Fun[Set[_LatticePair], Set[_LatticePair]]](
					"image(lattice_pair_image(f))")
				pairGroup := a.TermAs[group.GroupOps[_LatticePair]]("«pairGroup»")
				pic := a.TermAs[group.GroupOps[Set[_LatticePair]]]("«pic»")
				invertiblePairs := a.TermAs[Set[_LatticePair]]("«invertiblePairs»")
				picZeroCarrier := a.TermAs[Set[Set[_LatticePair]]]("«picZero».carrier")
				degreeZeroPairs := a.TermAs[Set[_LatticePair]]("«degreeZeroPairs»")
				action := a.Conjuncts(
					GroupPremises(L, curve, automorphism, At(onPairs, fieldOps, k, A0, A1, A01, t, f)),
					"f is an automorphism of the invertible pairs",
					"and of the Picard group",
					"carrying each invertible pair to an invertible pair, its class to the class of the image")
				degrees := a.Have(
					"f keeps the degree of each invertible pair",
					"∀N:prod(set(A), set(A)). «wdInvertible»(N) ⇒ «wdDegree»(lattice_pair_image(f, N)) = «wdDegree»(N)",
					By(L, curve, automorphism, At(onDegrees, fieldOps, k, A0, A1, A01, t, f)))
				groups := a.Conjuncts(
					GroupPremises(curve, PicGroups.Read(L).At(k, A0, A1, A01, t)),
					"the classes form an abelian group",
					"so do those of degree zero",
					"a subgroup")
				restriction := a.Have(
					"the group of degree zero is the Picard group restricted to its carrier",
					"restrict_group(«pic», «picZero».carrier) = «picZero»",
					By(
						CurvePicGroupDef.At(fieldRing, A0, A1, A01),
						CurvePicZeroGroupDef.At(fieldRing, k, A0, A1, A01),
						group.RestrictGroupDef.At(pic, picZeroCarrier)))
				pairBijection := a.Have(
					"the action is a bijection of the invertible pairs",
					"image(lattice_pair_image(f), «invertiblePairs») = «invertiblePairs» ∧ "+
						"injective_on(«invertiblePairs», lattice_pair_image(f))",
					By(
						action[0],
						invertible_lattice_pair.InvertiblePairGroupDef.At(fieldRing, A0, A1, A01),
						group_homomorphism.GroupIsomorphismDef.At(pairGroup, pairGroup, transport)))
				fewerPairs := a.Have(
					"pairs of degree zero are invertible pairs",
					"«degreeZeroPairs» ⊆ «invertiblePairs»",
					BySets())
				degreeZeroKept := a.Have(
					"an invertible pair has degree zero exactly when its image has",
					Statement{
						Binders: "∀N:prod(set(A), set(A)).",
						Hypotheses: []string{
							"N ∈ «invertiblePairs»",
						},
						Conclusion: "N ∈ «degreeZeroPairs» ⇔ lattice_pair_image(f, N) ∈ «degreeZeroPairs»",
					},
					BySets(action[2], degrees))
				degreeZeroPermuted := a.Have(
					"so the action permutes the pairs of degree zero",
					"image(lattice_pair_image(f), «degreeZeroPairs») = «degreeZeroPairs»",
					By(
						pairBijection,
						fewerPairs,
						degreeZeroKept,
						set_image.BijectionRestricts.At(
							transport, invertiblePairs, degreeZeroPairs, invertiblePairs, degreeZeroPairs)))
				classesCommute := a.Have(
					"on a pair of degree zero the action commutes with passing to the class",
					Statement{
						Binders: "∀N:prod(set(A), set(A)).",
						Hypotheses: []string{
							"N ∈ «degreeZeroPairs»",
						},
						Conclusion: "image(lattice_pair_image(f), curve_pair_class(field_ring(L), N)) = " +
							"curve_pair_class(field_ring(L), lattice_pair_image(f, N))",
					},
					BySets(action[2]))
				imagesCommute := a.Have(
					"so the image of their classes is the set of classes of their images",
					"image(image(lattice_pair_image(f)), "+
						"    image(curve_pair_class(field_ring(L)), «degreeZeroPairs»)) = "+
						"image(curve_pair_class(field_ring(L)), image(lattice_pair_image(f), «degreeZeroPairs»))",
					By(
						classesCommute,
						set_image.ImageSquare.At(classMap, classTransport, transport, classMap, degreeZeroPairs)))
				invariant := a.Have(
					"Pic⁰ is the set of those classes, so the action keeps it",
					"image(image(lattice_pair_image(f)), «picZero».carrier) = «picZero».carrier",
					By(imagesCommute, degreeZeroPermuted, curve, PicZeroImage.Read(L).At(k, A0, A1, A01, t)))
				a.Show(
					"an automorphism of the Picard group keeping the subgroup Pic⁰ restricts to it",
					By(
						action[1],
						groups[2],
						invariant,
						restriction,
						group_homomorphism.RestrictAutomorphism.At(pic, picZeroCarrier, classTransport)))
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			f *Arrow[A, A],
			curve, automorphism Fact,
		) {
			fieldOps := a.TermAs[FieldOps[A]]("L")
			a.Show(
				"the action on the pairs and their classes, on the degree, and on the classes of degree zero",
				By(
					L,
					curve,
					automorphism,
					At(onPairs, fieldOps, k, A0, A1, A01, t, f),
					At(onDegrees, fieldOps, k, A0, A1, A01, t, f),
					At(onPicZero, fieldOps, k, A0, A1, A01, t, f)))
		})
	}),
})}
