// class_degree.go — the degree of a class of pairs: the degree its members
// share, a homomorphism from the Picard group to the integers whose kernel
// is Pic⁰.

package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CurveClassDegreeDef — `curve_class_degree(L, k, A₀, A₁, A₀₁, X)`: the
// degree of a member of the class X, chosen. On a class of invertible pairs
// every member has one degree (ClassDegree), so the choice picks that degree.
var CurveClassDegreeDef = curveClassDegreeDefThm{family.Define(registry.DefEntry{
	Name:  "CurveClassDegreeDef",
	Key:   "prop_e6a4f27bdce73ada",
	Const: "curve_class_degree",
	Type:  "ring_ops(A) → set(A) → set(A) → set(A) → set(A) → set(prod(set(A), set(A))) → int",
	Equations: []string{
		"∀R:ring_ops(A). ∀k A₀ A₁ A₀₁:set(A). ∀X:set(prod(set(A), set(A))). " +
			"    curve_class_degree(R, k, A₀, A₁, A₀₁, X) = " +
			"    εd:int. ∃M:prod(set(A), set(A)). M ∈ X ∧ curve_degree(R, k, A₀, A₁, A₀₁, M) = d",
	},
	Reading: "A choice among the degrees of the members of X. On a class of the " +
		"Picard group they are one degree, nonzero multiples of an invertible pair " +
		"having its degree; on any other set of pairs nothing is said about the value.",
	Deps: []registry.EntryLike{CurveDegreeDef},
})}

// ClassDegree — the degree of a class of invertible pairs is the degree of
// any of its members. The class is that of an invertible pair N, a member is
// a nonzero multiple of N and so has N's degree (DegreeScale), and the
// degree the definition chooses is the degree of some member.
var ClassDegree = classDegreeThm{family.Add(registry.ProofEntry{
	Name: "ClassDegree",
	Key:  "prop_43ffa0585cdc7374",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). " +
			"∀k A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀X:set(prod(set(A), set(A))). " +
			"∀M:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«wcDatum»",
			"X ∈ curve_pic_group(field_ring(L), A₀, A₁, A₀₁).carrier",
			"M ∈ X",
		},
		Conclusion: "curve_class_degree(field_ring(L), k, A₀, A₁, A₀₁, X) = «wdDegree»(M)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		X *Expr[Set[_LatticePair]],
		M *Expr[_LatticePair],
		curve, inPic, member Fact,
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		N, represented := a.ObtainAs[_LatticePair](
			"X is the class of an invertible pair N",
			"∃N:prod(set(A), set(A)). «wdInvertible»(N) ∧ X = curve_pair_class(field_ring(L), N)",
			By(
				curve,
				inPic,
				algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t),
				PairClassHomomorphism.Read(L).At(A0, A1, A01, t),
				set_basic.InImage.At(
					a.TermAs[Fun[_LatticePair, Set[_LatticePair]]]("curve_pair_class(field_ring(L))"),
					a.TermAs[Set[_LatticePair]]("{M:prod(set(A), set(A)) | «wdInvertible»(M)}"),
					X)))
		sameDegree := a.Have(
			"every member of X is a nonzero multiple of N, so it has N's degree",
			"∀P:prod(set(A), set(A)). P ∈ X ⇒ «wdDegree»(P) = «wdDegree»(N)",
			Derive(func(b *Argument) {
				P := b.FixAs[_LatticePair]("P")
				inX := b.Assume()
				u, multiple := b.ObtainAs[A](
					"P is u · N for a nonzero u of the field",
					"∃u:A. u ∈ L.carrier ∧ u ≠ L.zero ∧ P = lattice_pair_scale(L.mul, u, N)",
					By(inX, represented, InPairClass.At(fieldRing, N, P)))
				scaling := b.Conjuncts(
					multiple,
					"u lies in the field",
					"u is not zero",
					"P is u · N")
				b.Show(
					"scaling by a nonzero u keeps the degree",
					By(
						curve,
						represented,
						scaling[1],
						scaling[2],
						DegreeScale.Read(L).At(k, A0, A1, A01, t, b.MemberOf[on.L](u, scaling[0]), N)))
			}))
		a.Show(
			"the chosen degree is the degree of a member of X, which is N's, as M's is",
			Simp(Fwd(CurveClassDegreeDef)),
			By(sameDegree, member))
	}),
})}

// ClassDegreeHomomorphism — on a curve over the line the degree of classes is
// a homomorphism from the Picard group to the integers, sending the class of an
// invertible pair to the pair's degree, and its kernel is Pic⁰. A class is the
// class of an invertible pair and holds it, so its degree is the pair's
// (ClassDegree); the product of the classes of M and N is the class of M · N
// (PairClassMul), of degree deg M + deg N (DegreeAdditive); and a class has
// degree zero exactly when it is the class of an invertible pair of degree
// zero, a member of Pic⁰ (InPicZero).
var ClassDegreeHomomorphism = classDegreeHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "ClassDegreeHomomorphism",
	Key:  "prop_b7fa1c313ce0f0ed",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"«wcDatum»"},
		Conclusion: "(∀M:prod(set(A), set(A)). " +
			"    «wdInvertible»(M) ⇒ «classDegree»(curve_pair_class(field_ring(L), M)) = «wdDegree»(M)) ∧ " +
			"group_homomorphism(«pic», additive_group(int_ring), «classDegree») ∧ " +
			"group_kernel(&0, «pic».carrier, «classDegree») = " +
			"curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁).carrier",
		Abbrev: Abbrev{
			{Name: "pic", Text: "curve_pic_group(field_ring(L), A₀, A₁, A₀₁)"},
			{Name: "classDegree", Text: "curve_class_degree(field_ring(L), k, A₀, A₁, A₀₁)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve Fact,
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		classMap := a.TermAs[Fun[_LatticePair, Set[_LatticePair]]]("curve_pair_class(field_ring(L))")
		invertiblePairs := a.TermAs[Set[_LatticePair]]("{M:prod(set(A), set(A)) | «wdInvertible»(M)}")
		pic := a.TermAs[group.GroupOps[Set[_LatticePair]]]("«pic»")
		picCarrier := a.TermAs[Set[Set[_LatticePair]]]("«pic».carrier")
		degree := a.TermAs[Fun[Set[_LatticePair], Int]]("«classDegree»")
		datum := a.Have(
			"the charts are biaffine, their overlap in the field",
			"A₀₁ ⊆ L.carrier ∧ biaffine(«wcOverlap», A₀, A₁, t, L.inv(t))",
			By(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		onto := a.Have(
			"the Picard group is the set of classes of invertible pairs",
			"image(curve_pair_class(field_ring(L)), {M:prod(set(A), set(A)) | «wdInvertible»(M)}) = "+
				"«pic».carrier",
			By(datum, PairClassHomomorphism.Read(L).At(A0, A1, A01, t)))
		ownClass := a.Have(
			"the class of an invertible pair lies in the Picard group and holds the pair, one times itself",
			Statement{
				Binders:    "∀M:prod(set(A), set(A)).",
				Hypotheses: []string{"«wdInvertible»(M)"},
				Conclusion: "curve_pair_class(field_ring(L), M) ∈ «pic».carrier ∧ " +
					"M ∈ curve_pair_class(field_ring(L), M)",
			},
			Derive(func(b *Argument) {
				M := b.FixAs[_LatticePair]("M")
				invertible := b.Assume()
				inPic := b.Have(
					"the class is a value of the class map on the invertible pairs",
					"curve_pair_class(field_ring(L), M) ∈ «pic».carrier",
					By(invertible, onto, set_image.FunInImage.At(classMap, invertiblePairs, M)))
				b.Show(
					"the charts of M lie in the field, where one · M is M",
					By(
						inPic,
						invertible,
						invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, M),
						invertible_lattice_pair.ScaleOne.Read(L).At(M),
						field.OneNotZeroOn.Read(L),
						comm_ring.OneIn.Read(field.RingOn.Read(L)),
						InPairClass.At(fieldRing, M, M)))
			}))
		representatives := a.Have(
			"a member of the Picard group is the class of an invertible pair",
			Statement{
				Binders:    "∀X:set(prod(set(A), set(A))).",
				Hypotheses: []string{"X ∈ «pic».carrier"},
				Conclusion: "∃M:prod(set(A), set(A)). «wdInvertible»(M) ∧ X = curve_pair_class(field_ring(L), M)",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[Set[_LatticePair]]("X")
				inPic := b.Assume()
				b.Show(
					"it lies in the image of the class map",
					By(onto, inPic, set_basic.InImage.At(classMap, invertiblePairs, X)))
			}))
		degrees := a.Have(
			"the degree of the class of an invertible pair is the pair's",
			Statement{
				Binders:    "∀M:prod(set(A), set(A)).",
				Hypotheses: []string{"«wdInvertible»(M)"},
				Conclusion: "«classDegree»(curve_pair_class(field_ring(L), M)) = «wdDegree»(M)",
			},
			Derive(func(b *Argument) {
				M := b.FixAs[_LatticePair]("M")
				invertible := b.Assume()
				b.Show(
					"M lies in its class, a member of the Picard group",
					By(
						curve,
						invertible,
						ownClass.At(M),
						At(
							Read(ClassDegree, L),
							k,
							A0,
							A1,
							A01,
							t,
							b.TermAs[Set[_LatticePair]]("curve_pair_class(field_ring(L), M)"),
							M)))
			}))
		products := a.Have(
			"the degree of a product of classes is the sum of their degrees",
			Statement{
				Binders:    "∀X Y:set(prod(set(A), set(A))).",
				Hypotheses: []string{"X ∈ «pic».carrier", "Y ∈ «pic».carrier"},
				Conclusion: "«classDegree»(«pic».mul(X, Y)) = «classDegree»(X) + «classDegree»(Y)",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[Set[_LatticePair]]("X")
				Y := b.FixAs[Set[_LatticePair]]("Y")
				classes := b.Conjuncts(
					b.Assume(),
					"X is a class",
					"so is Y")
				M, ofM := b.ObtainAs[_LatticePair](
					"X is the class of an invertible pair M",
					"∃M:prod(set(A), set(A)). «wdInvertible»(M) ∧ X = curve_pair_class(field_ring(L), M)",
					By(classes[0], representatives.At(X)))
				N, ofN := b.ObtainAs[_LatticePair](
					"Y is the class of an invertible pair N",
					"∃N:prod(set(A), set(A)). «wdInvertible»(N) ∧ Y = curve_pair_class(field_ring(L), N)",
					By(classes[1], representatives.At(Y)))
				b.Show(
					"X · Y is the class of M · N, whose degree is deg M + deg N",
					By(
						ofM,
						ofN,
						datum,
						curve,
						degrees.At(M),
						degrees.At(N),
						degrees.At(b.TermAs[_LatticePair]("«wdMul»(M, N)")),
						CurvePicGroupDef.At(fieldRing, A0, A1, A01),
						invertible_lattice_pair.InvertibleLatticeProduct.Read(L).At(A0, A1, A01, t, M, N),
						PairClassMul.Read(L).At(A0, A1, A01, t, M, N),
						DegreeAdditive.Read(L).At(k, A0, A1, A01, t, M, N)))
			}))
		picGroup := a.Have(
			"the Picard group is a group",
			"group_on(«pic»)",
			By(curve, PicGroups.Read(L).At(k, A0, A1, A01, t), abelian_group.GroupOn.At(pic)))
		integers := a.Have(
			"every degree is an integer",
			Statement{
				Binders:    "∀X:set(prod(set(A), set(A))).",
				Hypotheses: []string{"X ∈ «pic».carrier"},
				Conclusion: "«classDegree»(X) ∈ additive_group(int_ring).carrier",
			},
			BySets())
		homomorphism := a.Have(
			"so the degree of classes is a homomorphism to the integers",
			"group_homomorphism(«pic», additive_group(int_ring), «classDegree»)",
			By(
				picGroup,
				products,
				integers,
				int_real_lift.AddGroupOn,
				group_homomorphism.GroupHomomorphism.At(
					pic, a.TermAs[group.GroupOps[Int]]("additive_group(int_ring)"), degree)))
		kernel := a.Have(
			"a class has degree zero exactly when it lies in Pic⁰",
			"∀X:set(prod(set(A), set(A))). "+
				"    X ∈ group_kernel(&0, «pic».carrier, «classDegree») ⇔ "+
				"    X ∈ curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁).carrier",
			Derive(func(b *Argument) {
				X := b.FixAs[Set[_LatticePair]]("X")
				inKernel := group_homomorphism.InKernel.At(b.TermAs[Int]("&0"), picCarrier, degree, X)
				inPicZero := InPicZero.Read(L).At(k, A0, A1, A01, t, X)
				b.Iff()
				b.Forward(
					"a class of degree zero is the class of an invertible pair of degree zero",
					func(c *Argument, zero Fact) {
						M, ofM := c.ObtainAs[_LatticePair](
							"X is the class of an invertible pair M",
							"∃M:prod(set(A), set(A)). «wdInvertible»(M) ∧ X = curve_pair_class(field_ring(L), M)",
							By(zero, representatives.At(X), inKernel))
						c.Show(
							"M has the degree of X, zero",
							By(curve, zero, ofM, degrees.At(M), inKernel, inPicZero))
					})
				b.Backward(
					"the class of an invertible pair of degree zero has degree zero",
					func(c *Argument, picZero Fact) {
						M, ofM := c.ObtainAs[_LatticePair](
							"X is the class of an invertible pair M of degree zero",
							"∃M:prod(set(A), set(A)). "+
								"    «wdInvertible»(M) ∧ «wdDegree»(M) = &0 ∧ X = curve_pair_class(field_ring(L), M)",
							By(curve, picZero, inPicZero))
						c.Show(
							"X is a class of degree deg M, zero",
							By(ofM, degrees.At(M), ownClass.At(M), inKernel))
					})
			}))
		a.Show(
			"the degree of classes is the degree of pairs, a homomorphism with kernel Pic⁰",
			By(
				degrees,
				homomorphism,
				kernel,
				set_basic.Extension.At(
					a.TermAs[Set[Set[_LatticePair]]]("group_kernel(&0, «pic».carrier, «classDegree»)"),
					a.TermAs[Set[Set[_LatticePair]]]("curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁).carrier"))))
	}),
})}
