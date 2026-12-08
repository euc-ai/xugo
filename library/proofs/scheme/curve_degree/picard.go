// picard.go — Pic⁰ of a curve over the projective line: the quotient of
// the invertible pairs by "is a nonzero multiple of" — up to isomorphism,
// by InvertibleIsoIffScale — with the product of classes, the classes of
// degree zero, the Picard group and Pic⁰ as group records, and the class
// O(P − E) of a regular point P against a regular base point E, the twist
// of E's ideal pair at P.

package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// ---------------------------------------------------------------------------
// Classes of pairs and Pic⁰ of a curve
// ---------------------------------------------------------------------------

// curvePairMultipleDef — `curve_pair_multiple(L, M, N)`: N is a nonzero
// multiple a · M of the pair M by a member a of the field. On the
// invertible pairs it is an equivalence (PairMultipleEquivalenceOn), and
// its classes are the points of the Picard group.
var curvePairMultipleDef = curvePairMultipleDefThm{family.Define(registry.DefEntry{
	Name:     "curvePairMultipleDef",
	Key:      "prop_cdd55f259672cfb2",
	Const:    "curve_pair_multiple",
	Type:     "ring_ops(A) → prod(set(A), set(A)) → prod(set(A), set(A)) → bool",
	Implicit: []string{},
	Bundles:  []string{},
	Equations: []string{
		"∀R:ring_ops(A). ∀M:prod(set(A), set(A)). ∀N:prod(set(A), set(A)). " +
			"    curve_pair_multiple(R, M, N) ⇔ " +
			"    (∃a:A. a ∈ R.carrier ∧ a ≠ R.zero ∧ N = lattice_pair_scale(R.mul, a, M))",
	},
})}

// CurvePairClassDef — `curve_pair_class(L, M)`: the class of the pair M
// under curve_pair_multiple, the nonzero multiples a · M of M by members
// a of the field.
var CurvePairClassDef = curvePairClassDefThm{family.Define(registry.DefEntry{
	Name:     "CurvePairClassDef",
	Key:      "prop_111bbb7ca8096726",
	Const:    "curve_pair_class",
	Type:     "ring_ops(A) → prod(set(A), set(A)) → set(prod(set(A), set(A)))",
	Implicit: []string{},
	Bundles:  []string{},
	Equations: []string{
		"∀R:ring_ops(A). ∀M:prod(set(A), set(A)). " +
			"    curve_pair_class(R, M) = equivalence_class(curve_pair_multiple(R), M)",
	},
	Reading: "For an invertible M the nonzero multiples are exactly the pairs " +
		"isomorphic to M (InvertibleIsoIffScale), so the class is M's isomorphism " +
		"class: a point of the Picard group, no representative chosen. M itself is " +
		"a member when its charts lie in the field, as one · M = M there.",
	Deps: []registry.EntryLike{curvePairMultipleDef},
})}

// InPairClass — a lattice pair belongs to the class of M precisely when
// it is obtained by scaling both components of M by one nonzero scalar.
var InPairClass = inPairClassThm{family.Add(registry.ProofEntry{
	Name: "InPairClass",
	Key:  "prop_7b1c2a3f59db663a",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀M N:prod(set(A), set(A)). "+
			"    N ∈ curve_pair_class(R, M) ⇔ "+
			"    ∃u:A. u ∈ R.carrier ∧ u ≠ R.zero ∧ N = lattice_pair_scale(R.mul, u, M)",
		func(a *Argument) {
			a.Do(
				Simp(Fwd(CurvePairClassDef), Fwd(equivalence.EquivalenceClassDef), Fwd(curvePairMultipleDef)),
				BySets())
		}),
})}

// CurveClassMulDef — `curve_class_mul(L, A₀, A₁, X, Y)`: the products
// M · N of a member M of X and a member N of Y.
var CurveClassMulDef = curveClassMulDefThm{family.Define(registry.DefEntry{
	Name:  "CurveClassMulDef",
	Key:   "prop_2cd2dbd84c11db2d",
	Const: "curve_class_mul",
	Type: "ring_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"set(prod(set(A), set(A))) → " +
		"set(prod(set(A), set(A))) → " +
		"set(prod(set(A), set(A)))",
	Implicit: []string{},
	Bundles:  []string{},
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀A₀:set(A). " +
			"∀A₁:set(A). " +
			"∀X:set(prod(set(A), set(A))). " +
			"∀Y:set(prod(set(A), set(A))). " +
			"    curve_class_mul(R, A₀, A₁, X, Y) = " +
			"    {lattice_pair_mul(R, A₀, A₁, M, N) | " +
			"        M:prod(set(A), set(A)), " +
			"        N:prod(set(A), set(A)) | " +
			"        M ∈ X ∧ N ∈ Y}",
	},
	Reading: "On two classes this is a class: (a · M) · (b · N) = (a·b) " +
		"· (M · N), and a·b runs over the nonzero members of the field, so the " +
		"class of M times the class of N is the class of M · N (PairClassMul).",
})}

// CurveClassInverseDef — `curve_class_inverse(L, A₀, A₁, X)`: the inverses
// M⁻¹ of the members M of X.
var CurveClassInverseDef = curveClassInverseDefThm{family.Define(registry.DefEntry{
	Name:     "CurveClassInverseDef",
	Key:      "prop_be13c23cad42e0c1",
	Const:    "curve_class_inverse",
	Type:     "ring_ops(A) → set(A) → set(A) → set(prod(set(A), set(A))) → set(prod(set(A), set(A)))",
	Implicit: []string{},
	Bundles:  []string{},
	Equations: []string{
		"∀R:ring_ops(A). ∀A₀:set(A). ∀A₁:set(A). ∀X:set(prod(set(A), set(A))). " +
			"    curve_class_inverse(R, A₀, A₁, X) = " +
			"    {lattice_pair_inverse(R, A₀, A₁, M) | M:prod(set(A), set(A)) | M ∈ X}",
	},
	Reading: "On a class this is a class: (a · M)⁻¹ = inv(a) · M⁻¹ chart by " +
		"chart, so the inverse of the class of M is the class of M⁻¹ (PairClassInverse).",
})}

// CurvePicZeroDef — `curve_pic_zero(L, k, A₀, A₁, A₀₁)`, written Pic⁰: the
// quotient of the invertible pairs of degree zero by curve_pair_multiple,
// relations/equivalence's quotient_on — the classes of those pairs.
var CurvePicZeroDef = curvePicZeroDefThm{family.Define(registry.DefEntry{
	Name:     "CurvePicZeroDef",
	Key:      "prop_8abc8ca702f64d4b",
	Const:    "curve_pic_zero",
	Type:     "ring_ops(A) → set(A) → set(A) → set(A) → set(A) → set(set(prod(set(A), set(A))))",
	Implicit: []string{},
	Bundles:  []string{},
	Equations: []string{
		"∀R:ring_ops(A). ∀k:set(A). ∀A₀:set(A). ∀A₁:set(A). ∀A₀₁:set(A). " +
			"    curve_pic_zero(R, k, A₀, A₁, A₀₁) = " +
			"    quotient_on({M:prod(set(A), set(A)) | " +
			"            invertible_lattice_pair(R, A₀, A₁, A₀₁, M) ∧ " +
			"            curve_degree(R, k, A₀, A₁, A₀₁, M) = &0}, " +
			"        curve_pair_multiple(R))",
	},
	Reading: "A notion of every curve over the projective line, not of the Weierstrass curve " +
		"alone. A nonzero multiple of an invertible pair of degree zero is one (PairMultipleInvertible, " +
		"DegreeScale), so a member is the class curve_pair_class of such a pair (InPicZero). The group " +
		"law is the product of classes, its unit the class of the structure pair (PicZeroGroupOn).",
	Deps: []registry.EntryLike{curvePairMultipleDef},
})}

// CurvePicGroupDef — `curve_pic_group(R, A₀, A₁, A₀₁)`: the classes of the
// invertible pairs, with the product and the inverse of classes.
var CurvePicGroupDef = curvePicGroupDefThm{family.Define(registry.DefEntry{
	Name:  "CurvePicGroupDef",
	Key:   "prop_55f01aeff9e40d23",
	Const: "curve_pic_group",
	Type:  "ring_ops(A) → set(A) → set(A) → set(A) → group_ops(set(prod(set(A), set(A))))",
	Equations: []string{
		"∀R:ring_ops(A). ∀A₀ A₁ A₀₁:set(A). " +
			"    curve_pic_group(R, A₀, A₁, A₀₁) = " +
			"    mk_group(λX:set(prod(set(A), set(A))). λY:set(prod(set(A), set(A))). " +
			"            curve_class_mul(R, A₀, A₁, X, Y), " +
			"        curve_pair_class(R, (A₀, A₁)), " +
			"        λX:set(prod(set(A), set(A))). curve_class_inverse(R, A₀, A₁, X), " +
			"        quotient_on({N:prod(set(A), set(A)) | invertible_lattice_pair(R, A₀, A₁, A₀₁, N)}, " +
			"            curve_pair_multiple(R)))",
	},
	Reading: "The Picard group of the curve as a group record: a point is a class " +
		"of invertible pairs under nonzero multiples, no degree asked. The operations " +
		"are those of curve_pic_zero_group, whose carrier is the classes of degree zero.",
	Deps: []registry.EntryLike{
		curvePairMultipleDef,
		CurvePairClassDef,
		CurveClassMulDef,
		CurveClassInverseDef,
	},
})}

// CurvePicZeroGroupDef — `curve_pic_zero_group(R, k, A₀, A₁, A₀₁)`: Pic⁰
// with the product and the inverse of classes.
var CurvePicZeroGroupDef = curvePicZeroGroupDefThm{family.Define(registry.DefEntry{
	Name:  "CurvePicZeroGroupDef",
	Key:   "prop_ed1bde1dfcf61381",
	Const: "curve_pic_zero_group",
	Type:  "ring_ops(A) → set(A) → set(A) → set(A) → set(A) → group_ops(set(prod(set(A), set(A))))",
	Equations: []string{
		"∀R:ring_ops(A). ∀k A₀ A₁ A₀₁:set(A). " +
			"    curve_pic_zero_group(R, k, A₀, A₁, A₀₁) = " +
			"    mk_group(λX:set(prod(set(A), set(A))). λY:set(prod(set(A), set(A))). " +
			"            curve_class_mul(R, A₀, A₁, X, Y), " +
			"        curve_pair_class(R, (A₀, A₁)), " +
			"        λX:set(prod(set(A), set(A))). curve_class_inverse(R, A₀, A₁, X), " +
			"        curve_pic_zero(R, k, A₀, A₁, A₀₁))",
	},
	Reading: "Pic⁰ as a group record, a group by PicZeroGroupOn and an abelian " +
		"one by PicZeroAbelian: the unit is the class of the structure pair and the " +
		"carrier is curve_pic_zero. The constants k enter only through the degree.",
	Deps: []registry.EntryLike{
		CurvePairClassDef,
		CurveClassMulDef,
		CurveClassInverseDef,
		CurvePicZeroDef,
	},
})}

// PairMultipleEquivalenceOn — being a nonzero multiple is an equivalence
// on the invertible pairs over any two charts. The charts of an invertible
// pair lie in L, where scaling by one changes nothing, dividing by a nonzero a
// undoes scaling by it, and scaling twice is scaling by the product: M is
// one · M; N = a · M gives M = inv(a) · N; and
// N = a · M, P = b · N give P = (b · a) · M, with inv(a) and b · a nonzero.
var PairMultipleEquivalenceOn = pairMultipleEquivalenceOnThm{family.Add(registry.ProofEntry{
	Name: "PairMultipleEquivalenceOn",
	Key:  "prop_9fd16e4640963fa4",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A).",
		Conclusion: "equivalence_on( " +
			"    {M:prod(set(A), set(A)) | invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁, M)}, " +
			"    curve_pair_multiple(field_ring(L)))",
	},
		func(a *Argument, L field.FieldFact[on.L], A0, A1, A01 *Expr[Set[A]]) {
			reflexive := a.Have(
				"an invertible pair is one times itself",
				"∀M:prod(set(A), set(A)). «wdInvertible»(M) ⇒ curve_pair_multiple(field_ring(L), M, M)",
				Derive(func(b *Argument) {
					M := b.FixAs[_LatticePair]("M")
					charts := b.Conjuncts(
						GroupPremises(
							b.Assume(), invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, M)),
						"M being invertible, its first chart lies in L",
						"and so does its second")
					b.Show(
						"one is a nonzero member of L, and one · M = M",
						Unfold(curvePairMultipleDef),
						Witness(b.TermAs[A]("L.one")),
						By(
							comm_ring.OneIn.Read(field.RingOn.Read(L)),
							field.OneNotZeroOn.Read(L),
							charts[0],
							charts[1],
							invertible_lattice_pair.ScaleOne.Read(L).At(M)))
				}))
			symmetric := a.Have(
				"N = a · M gives M = inv(a) · N",
				Statement{
					Binders: "∀M N:prod(set(A), set(A)).",
					Hypotheses: []string{
						"«wdInvertible»(M)",
						"curve_pair_multiple(field_ring(L), M, N)",
					},
					Conclusion: "curve_pair_multiple(field_ring(L), N, M)",
				},
				Derive(func(b *Argument) {
					M := b.FixAs[_LatticePair]("M")
					b.FixAs[_LatticePair]("N")
					assumed := b.Conjuncts(
						b.Assume(),
						"M is invertible",
						"N is a nonzero multiple of M")
					scalar, scaled := b.UnpackAs[A](b.Unfolded(assumed[1], curvePairMultipleDef), "a")
					scaling := b.Conjuncts(
						scaled,
						"a lies in L",
						"a is not zero",
						"N is a · M")
					am := b.MemberOf[on.L](scalar, scaling[0])
					inverse := field.InvIn.Read(L).At(am)
					charts := b.Conjuncts(
						GroupPremises(
							assumed[0], invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, M)),
						"the first chart of M lies in L",
						"and so does its second")
					back := b.Have(
						"dividing N = a · M by a gives M back, a being nonzero",
						"lattice_pair_scale(L.inv(a), N) = M",
						By(
							Normalized,
							scaling[1],
							scaling[2],
							charts[0],
							charts[1],
							invertible_lattice_pair.ScaleCancel.Read(L).At(am, M)))
					b.Show(
						"so M is inv(a) · N, inv(a) a nonzero member of L",
						Unfold(curvePairMultipleDef),
						Witness(inverse),
						By(back, inverse, scaling[1], field.InvEqZeroOn.Read(L).At(am)))
				}))
			transitive := a.Have(
				"N = a · M and P = b · N give P = (b · a) · M",
				Statement{
					Binders: "∀M N P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"«wdInvertible»(M)",
						"curve_pair_multiple(field_ring(L), M, N)",
						"curve_pair_multiple(field_ring(L), N, P)",
					},
					Conclusion: "curve_pair_multiple(field_ring(L), M, P)",
				},
				Derive(func(c *Argument) {
					M := c.FixAs[_LatticePair]("M")
					c.FixAs[_LatticePair]("N")
					c.FixAs[_LatticePair]("P")
					assumed := c.Conjuncts(
						c.Assume(),
						"M is invertible",
						"N is a nonzero multiple of M",
						"and P one of N")
					first, firstScaled := c.UnpackAs[A](c.Unfolded(assumed[1], curvePairMultipleDef), "a")
					firstScaling := c.Conjuncts(
						firstScaled,
						"a lies in L",
						"a is not zero",
						"N is a · M")
					second, secondScaled := c.UnpackAs[A](c.Unfolded(assumed[2], curvePairMultipleDef), "b")
					secondScaling := c.Conjuncts(
						secondScaled,
						"b lies in L",
						"b is not zero",
						"P is b · N")
					am, bm := c.MemberOf[on.L](first, firstScaling[0]), c.MemberOf[on.L](second, secondScaling[0])
					product := comm_ring.MulIn.Read(field.RingOn.Read(L)).At(bm, am)
					charts := c.Conjuncts(
						GroupPremises(
							assumed[0], invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, M)),
						"the first chart of M lies in L",
						"and so does its second")
					composite := c.Have(
						"so P = b · (a · M), which is (b · a) · M",
						"P = lattice_pair_scale(b * a, M)",
						By(
							firstScaling[2],
							secondScaling[2],
							charts[0],
							charts[1],
							invertible_lattice_pair.ScaleScale.Read(L).At(am, bm, M)))
					c.Show(
						"so P is (b · a) · M, b · a a nonzero member of L",
						Unfold(curvePairMultipleDef),
						Witness(product),
						By(composite, product, firstScaling[1], secondScaling[1], field.MulEqZeroOn.Read(L).At(bm, am)))
				}))
			a.Show(
				"being a nonzero multiple is reflexive, symmetric and transitive on the invertible pairs",
				Unfold(equivalence.EquivalenceOn),
				By(reflexive, symmetric, transitive))
		}),
})}

// PairMultipleInvertible — a nonzero multiple of an invertible pair is
// invertible: N is a · M for a nonzero a in the field, M's charts lie in
// the field, and scaling such a pair by a nonzero member of the field
// keeps it invertible (invertible_lattice_pair.InvertibleLatticeScale).
var PairMultipleInvertible = pairMultipleInvertibleThm{family.Add(registry.ProofEntry{
	Name: "PairMultipleInvertible",
	Key:  "prop_a770372615e7d791",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀M N:prod(set(A), set(A)).",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(«wcOverlap», A₀, A₁, t, L.inv(t))",
			"«wdInvertible»(M)",
			"curve_pair_multiple(field_ring(L), M, N)",
		},
		Conclusion: "«wdInvertible»(N)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			M, N *Expr[_LatticePair],
			inField, biaffine, invertible, multiple Fact,
		) {
			scalar, scaled := a.UnpackAs[A](a.Unfolded(multiple, curvePairMultipleDef), "a")
			scaling := a.Conjuncts(
				scaled,
				"a lies in L",
				"a is not zero",
				"N is a · M")
			a.Show(
				"M's charts lying in L, scaling M by the nonzero member "+
					"a of L keeps it invertible, so N = a · M is invertible",
				By(
					Normalized,
					inField,
					biaffine,
					invertible,
					scaling[1],
					scaling[2],
					invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, M),
					invertible_lattice_pair.InvertibleLatticeScale.Read(L).At(
						A0, A1, A01, t, a.MemberOf[on.L](scalar, scaling[0]), M)))
		}),
})}

// InPicZero — a member of the group Pic⁰ is the class of an invertible pair
// of degree zero, and every such class is a member: the carrier of the group
// is the quotient of those pairs by being a nonzero multiple; they are closed
// under nonzero multiples, since scaling by a nonzero member of the field
// keeps invertibility (PairMultipleInvertible) and the degree
// (DegreeScale), so a member of their quotient is the class of one of
// them (equivalence.InQuotientOnClosed).
var InPicZero = inPicZeroThm{family.Add(registry.ProofEntry{
	Name: "InPicZero",
	Key:  "prop_e71b46bbdd3325c5",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀X:set(prod(set(A), set(A))).",
		Hypotheses: []string{"«wcDatum»"},
		Conclusion: "X ∈ curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁).carrier ⇔ " +
			"∃M:prod(set(A), set(A)). " +
			"    «wdInvertible»(M) ∧ «wdDegree»(M) = &0 ∧ X = curve_pair_class(field_ring(L), M)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			X *Expr[Set[_LatticePair]],
			curve Fact,
		) {
			closed := a.Have(
				"a nonzero multiple of an invertible pair of degree zero is one",
				Statement{
					Binders: "∀U V:prod(set(A), set(A)).",
					Hypotheses: []string{
						"«wdInvertible»(U)",
						"«wdDegree»(U) = &0",
						"curve_pair_multiple(field_ring(L), U, V)",
					},
					Conclusion: "«wdInvertible»(V) ∧ «wdDegree»(V) = &0",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[_LatticePair]("U")
					V := b.FixAs[_LatticePair]("V")
					assumed := b.Conjuncts(
						b.Assume(),
						"U is invertible",
						"U has degree zero",
						"V is a nonzero multiple of U")
					scalar, scaled := b.UnpackAs[A](b.Unfolded(assumed[2], curvePairMultipleDef), "a")
					scaling := b.Conjuncts(
						scaled,
						"a lies in L",
						"a is not zero",
						"V is a · U")
					b.Show(
						"V is invertible as a nonzero multiple of the invertible U, "+
							"and scaling keeps the degree, so V has degree zero as U has",
						By(
							curve,
							algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t),
							assumed[0],
							assumed[1],
							assumed[2],
							scaling[1],
							scaling[2],
							PairMultipleInvertible.Read(L).At(A0, A1, A01, t, U, V),
							DegreeScale.Read(L).At(k, A0, A1, A01, t, b.MemberOf[on.L](scalar, scaling[0]), U)))
				}))
			degreeZero := a.TermAs[Set[_LatticePair]](
				"{M:prod(set(A), set(A)) | «wdInvertible»(M) ∧ «wdDegree»(M) = &0}")
			multiple := a.TermAs[Fun2[_LatticePair, _LatticePair, Bool]]("curve_pair_multiple(field_ring(L))")
			a.Show(
				"Pic⁰ is the quotient of those pairs by being a nonzero "+
					"multiple, so its members are the classes of the pairs",
				Simp(
					Fwd(CurvePicZeroGroupDef),
					Fwd(group.GroupCarrierDef),
					Fwd(CurvePicZeroDef),
					Fwd(CurvePairClassDef)),
				BySets(closed, equivalence.InQuotientOnClosed.At(degreeZero, multiple, X)))
		}),
})}

// PicZeroImage — Pic⁰ is the set of classes of the invertible pairs of
// degree zero: a member of Pic⁰ is the class of such a pair, and the class
// of such a pair is a member (InPicZero).
var PicZeroImage = picZeroImageThm{family.Add(registry.ProofEntry{
	Name: "PicZeroImage",
	Key:  "prop_b256b1841636f796",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"«wcDatum»"},
		Conclusion: "curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁).carrier = " +
			"image(curve_pair_class(field_ring(L)), «degreeZeroPairs»)",
		Abbrev: Abbrev{
			{Name: "degreeZeroPairs", Text: "{M:prod(set(A), set(A)) | " +
				"    «wdInvertible»(M) ∧ «wdDegree»(M) = &0}"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve Fact,
	) {
		classMap := a.TermAs[Fun[_LatticePair, Set[_LatticePair]]]("curve_pair_class(field_ring(L))")
		zeroPairs := a.TermAs[Set[_LatticePair]]("«degreeZeroPairs»")
		a.Show(
			"the two sets have the same members",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				X := b.FixAs[Set[_LatticePair]]("X")
				b.Show(
					"on both sides a class has a degree-zero invertible representative",
					By(curve, InPicZero.Read(L).At(k, A0, A1, A01, t, X), set_basic.InImage.At(classMap, zeroPairs, X)))
			}))
	}),
})}

// PairClassHomomorphism — for two biaffine charts with their overlap in the
// field, passing to classes is a homomorphism from the group of invertible
// pairs onto the Picard group. A nonzero multiple of
// an invertible pair is invertible, so the quotient of the invertible
// pairs is the set of their classes; the class of a product or an inverse
// is the product or the inverse of the classes (PairClassMul,
// PairClassInverse), so the classes form an abelian group, the image of
// the abelian group of pairs.
var PairClassHomomorphism = pairClassHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "PairClassHomomorphism",
	Key:  "prop_3760ae9f7df8bd57",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"A₀₁ ⊆ L.carrier", "biaffine(«wcOverlap», A₀, A₁, t, L.inv(t))"},
		Conclusion: "group_homomorphism(«pairGroup», «pic», curve_pair_class(field_ring(L))) ∧ " +
			"image(curve_pair_class(field_ring(L)), «invertiblePairs») = «pic».carrier",
		Abbrev: Abbrev{
			{Name: "invertiblePairs", Text: "{M:prod(set(A), set(A)) | «wdInvertible»(M)}"},
			{Name: "pairGroup", Text: "invertible_pair_group(field_ring(L), A₀, A₁, A₀₁)"},
			{Name: "pic", Text: "curve_pic_group(field_ring(L), A₀, A₁, A₀₁)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		datum Fact,
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		classMap := a.TermAs[Fun[_LatticePair, Set[_LatticePair]]]("curve_pair_class(field_ring(L))")
		pairGroup := a.TermAs[group.GroupOps[_LatticePair]]("«pairGroup»")
		pairRecord := invertible_lattice_pair.InvertiblePairGroupDef.At(fieldRing, A0, A1, A01)
		pic := a.TermAs[group.GroupOps[Set[_LatticePair]]]("«pic»")
		pairsAbelian := a.Have(
			"the invertible pairs form an abelian group",
			"abelian_group_on(«pairGroup»)",
			By(datum, invertible_lattice_pair.InvertiblePairsGroup.Read(L).At(A0, A1, A01, t)))
		closed := a.Have(
			"a nonzero multiple of an invertible pair is invertible",
			Statement{
				Binders:    "∀M N:prod(set(A), set(A)).",
				Hypotheses: []string{"«wdInvertible»(M)", "curve_pair_multiple(field_ring(L), M, N)"},
				Conclusion: "«wdInvertible»(N)",
			},
			By(datum, PairMultipleInvertible.Read(L).AsFact().At(A0, A1, A01, t)))
		quotient := a.Have(
			"so the quotient of the invertible pairs is the set of their classes",
			"quotient_on(«invertiblePairs», curve_pair_multiple(field_ring(L))) = "+
				"image(equivalence_class(curve_pair_multiple(field_ring(L))), «invertiblePairs»)",
			BySets(
				closed,
				equivalence.QuotientOnClosed.At(
					a.TermAs[Set[_LatticePair]]("«invertiblePairs»"),
					a.TermAs[Fun2[_LatticePair, _LatticePair, Bool]]("curve_pair_multiple(field_ring(L))"))))
		onto := a.Have(
			"the Picard group is the set of classes of invertible pairs",
			"image(curve_pair_class(field_ring(L)), «invertiblePairs») = «pic».carrier",
			By(
				quotient,
				CurvePicGroupDef.At(fieldRing, A0, A1, A01),
				At(CurvePairClassDef.Inst[A](), fieldRing)))
		products := a.Have(
			"the class of a product of invertible pairs is the product of their classes",
			Statement{
				Binders:    "∀M N:prod(set(A), set(A)).",
				Hypotheses: []string{"M ∈ «invertiblePairs»", "N ∈ «invertiblePairs»"},
				Conclusion: "curve_pair_class(field_ring(L), «wdMul»(M, N)) = " +
					"curve_class_mul(field_ring(L), " +
					"    A₀, " +
					"    A₁, " +
					"    curve_pair_class(field_ring(L), M), " +
					"    curve_pair_class(field_ring(L), N))",
			},
			BySets(datum, PairClassMul.Read(L).AsFact().At(A0, A1, A01, t)))
		inverses := a.Have(
			"the class of the inverse pair is the inverse of the class",
			Statement{
				Binders:    "∀M:prod(set(A), set(A)).",
				Hypotheses: []string{"M ∈ «invertiblePairs»"},
				Conclusion: "curve_pair_class(field_ring(L), «wdInverse»(M)) = " +
					"curve_class_inverse(field_ring(L), A₀, A₁, curve_pair_class(field_ring(L), M))",
			},
			BySets(PairClassInverse.Read(L).AsFact().At(A0, A1, A01)))
		picAbelian := a.Have(
			"so the classes form an abelian group, the image of the group of pairs",
			"abelian_group_on(«pic»)",
			By(
				pairsAbelian,
				onto,
				products,
				inverses,
				pairRecord,
				group_homomorphism.ImageAbelianGroupOn.At(pairGroup, pic, classMap),
				CurvePicGroupDef.At(fieldRing, A0, A1, A01)))
		groupProducts := a.Have(
			"in the two group records, the class map carries products to products",
			Statement{
				Binders:    "∀M N:prod(set(A), set(A)).",
				Hypotheses: []string{"M ∈ «invertiblePairs»", "N ∈ «invertiblePairs»"},
				Conclusion: "curve_pair_class(field_ring(L), «wdMul»(M, N)) = " +
					"«pic».mul(curve_pair_class(field_ring(L), M), curve_pair_class(field_ring(L), N))",
			},
			By(products, CurvePicGroupDef.At(fieldRing, A0, A1, A01)))
		classes := a.Have(
			"the class of an invertible pair lies in the Picard group",
			Statement{
				Binders:    "∀M:prod(set(A), set(A)).",
				Hypotheses: []string{"M ∈ «invertiblePairs»"},
				Conclusion: "curve_pair_class(field_ring(L), M) ∈ «pic».carrier",
			},
			Derive(func(b *Argument) {
				M := b.FixAs[_LatticePair]("M")
				member := b.Assume()
				b.Show(
					"it is a value of the class map on the invertible pairs",
					By(
						onto,
						member,
						set_image.FunInImage.At(classMap, b.TermAs[Set[_LatticePair]]("«invertiblePairs»"), M)))
			}))
		a.Show(
			"two groups and a map into the second carrying products to products",
			By(
				onto,
				pairsAbelian,
				picAbelian,
				classes,
				groupProducts,
				pairRecord,
				abelian_group.GroupOn.At(pairGroup),
				abelian_group.GroupOn.At(pic),
				group_homomorphism.GroupHomomorphism.At(pairGroup, pic, classMap)))
	}),
})}

// PicGroups — the classes of invertible pairs of a curve form an abelian
// group, those of degree zero an abelian subgroup. The Picard group is
// the image of the abelian group of invertible pairs under the class map,
// a homomorphism onto it (PairClassHomomorphism), so it is abelian; Pic⁰
// is abelian (PicZeroAbelian), and it lies in the Picard group, being the
// set of classes of the pairs of degree zero (PicZeroImage).
var PicGroups = picGroupsThm{family.Add(registry.ProofEntry{
	Name: "PicGroups",
	Key:  "prop_7ad835081acf95ec",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"«wcDatum»"},
		Conclusion: "abelian_group_on(«pic») ∧ " +
			"abelian_group_on(«picZero») ∧ " +
			"subgroup(«pic», «picZero».carrier)",
		Abbrev: Abbrev{
			{Name: "invertiblePairs", Text: "{M:prod(set(A), set(A)) | «wdInvertible»(M)}"},
			{Name: "pairGroup", Text: "invertible_pair_group(field_ring(L), A₀, A₁, A₀₁)"},
			{Name: "pic", Text: "curve_pic_group(field_ring(L), A₀, A₁, A₀₁)"},
			{Name: "picZero", Text: "curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁)"},
			{Name: "degreeZeroPairs", Text: "{M:prod(set(A), set(A)) | " +
				"    «wdInvertible»(M) ∧ «wdDegree»(M) = &0}"},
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
		pairGroup := a.TermAs[group.GroupOps[_LatticePair]]("«pairGroup»")
		pic := a.TermAs[group.GroupOps[Set[_LatticePair]]]("«pic»")
		picZero := a.TermAs[group.GroupOps[Set[_LatticePair]]]("«picZero»")
		picZeroCarrier := a.TermAs[Set[Set[_LatticePair]]]("«picZero».carrier")
		datum := a.Have(
			"the charts are biaffine, their overlap in the field",
			"A₀₁ ⊆ L.carrier ∧ biaffine(«wcOverlap», A₀, A₁, t, L.inv(t))",
			By(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		classes := a.Conjuncts(
			GroupPremises(datum, PairClassHomomorphism.Read(L).At(A0, A1, A01, t)),
			"passing to classes is a homomorphism of groups",
			"onto the Picard group")
		pairsAbelian := a.Have(
			"the invertible pairs form an abelian group",
			"abelian_group_on(«pairGroup»)",
			By(datum, invertible_lattice_pair.InvertiblePairsGroup.Read(L).At(A0, A1, A01, t)))
		picAbelian := a.Have(
			"so is its image, the Picard group",
			"abelian_group_on(«pic»)",
			By(
				pairsAbelian,
				classes[1],
				group_homomorphism.MapMul.Read(classes[0]),
				group_homomorphism.MapOne.Read(classes[0]),
				group_homomorphism.MapInv.Read(classes[0]),
				invertible_lattice_pair.InvertiblePairGroupDef.At(fieldRing, A0, A1, A01),
				group_homomorphism.ImageAbelianGroupOn.At(pairGroup, pic, classMap)))
		picZeroAbelian := a.Have(
			"the classes of degree zero form an abelian group",
			"abelian_group_on(«picZero»)",
			By(curve, PicZeroAbelian.Read(L).At(k, A0, A1, A01, t)))
		fewerPairs := a.Have(
			"the pairs of degree zero are among the invertible pairs",
			"«degreeZeroPairs» ⊆ «invertiblePairs»",
			BySets())
		inclusion := a.Have(
			"so every class of degree zero is the class of an invertible pair",
			"«picZero».carrier ⊆ «pic».carrier",
			By(
				curve,
				classes[1],
				fewerPairs,
				PicZeroImage.Read(L).At(k, A0, A1, A01, t),
				set_image.ImageSubset.At(
					classMap,
					a.TermAs[Set[_LatticePair]]("«degreeZeroPairs»"),
					a.TermAs[Set[_LatticePair]]("«invertiblePairs»"))))
		restriction := a.Have(
			"the Picard group restricted to the classes of degree zero is Pic⁰",
			"restrict_group(«pic», «picZero».carrier) = «picZero»",
			By(
				group.RestrictGroupDef.At(pic, picZeroCarrier),
				CurvePicZeroGroupDef.At(fieldRing, k, A0, A1, A01),
				CurvePicGroupDef.At(fieldRing, A0, A1, A01)))
		restrictedGroup := a.Have(
			"which is a group",
			"group_on(restrict_group(«pic», «picZero».carrier))",
			By(restriction, picZeroAbelian, abelian_group.GroupOn.At(picZero)))
		a.Show(
			"a subset of the Picard group that is a group under its operations is a subgroup",
			By(
				picAbelian,
				picZeroAbelian,
				inclusion,
				restrictedGroup,
				abelian_group.GroupOn.At(pic),
				group.SubgroupGroupOn.At(pic, picZeroCarrier)))
	}),
})}

// TorsionInPicZero — on a curve a class of pairs killed by a positive n has
// degree zero. An invertible representative P of the class has its n-th
// power in the class of the structure pair, so Pⁿ is a nonzero multiple of
// (A₀, A₁) and has degree zero; that degree is n times the degree of P
// (PairPowerDegree), so P has degree zero.
var TorsionInPicZero = torsionInPicZeroThm{family.Add(registry.ProofEntry{
	Name: "TorsionInPicZero",
	Key:  "prop_1c96fdfd5228b99f",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀n:num. ∀X:set(prod(set(A), set(A))).",
		Hypotheses: []string{
			"«wcDatum»",
			"0 < n",
			"X ∈ group_torsion(«pic», n)",
		},
		Conclusion: "X ∈ curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁).carrier",
		Abbrev: Abbrev{
			{Name: "pic", Text: "curve_pic_group(field_ring(L), A₀, A₁, A₀₁)"},
			{Name: "invertiblePairs", Text: "{M:prod(set(A), set(A)) | «wdInvertible»(M)}"},
			{Name: "pairPower", Text: "monoid_pow(«wdMul», (A₀, A₁))"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			n *Expr[Nat],
			X *Expr[Set[_LatticePair]],
			curve, positive, torsion Fact,
		) {
			datum := algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)
			pic := a.TermAs[group.GroupOps[Set[_LatticePair]]]("«pic»")
			trivial := a.Have(
				"the n-th power of X is trivial in the group of classes",
				"X ∈ «pic».carrier ∧ monoid_pow(«pic».mul, «pic».one, X, n) = «pic».one",
				BySets(torsion, abelian_torsion.GroupTorsionDef.At(pic, n)))
			closed := a.Have(
				"a nonzero multiple of an invertible pair is invertible",
				Statement{
					Binders: "∀M N:prod(set(A), set(A)).",
					Hypotheses: []string{
						"M ∈ «invertiblePairs»",
						"curve_pair_multiple(field_ring(L), M, N)",
					},
					Conclusion: "N ∈ «invertiblePairs»",
				},
				By(curve, datum, PairMultipleInvertible.Read(L).AsFact().At(A0, A1, A01, t)))
			P, represented := a.ObtainAs[_LatticePair](
				"take an invertible representative P of X",
				"∃P:prod(set(A), set(A)). X = curve_pair_class(field_ring(L), P) ∧ «wdInvertible»(P)",
				BySets(
					closed,
					trivial,
					equivalence.InQuotientOnClosed.At(
						a.TermAs[Set[_LatticePair]]("«invertiblePairs»"),
						a.TermAs[Fun2[_LatticePair, _LatticePair, Bool]]("curve_pair_multiple(field_ring(L))"),
						X),
					CurvePairClassDef))
			structure, power := a.TermAs[_LatticePair]("(A₀, A₁)"), a.TermAs[_LatticePair]("«pairPower»(P, n)")
			powers := a.Conjuncts(
				GroupPremises(curve, represented, PairPowerDegree.Read(L).At(k, A0, A1, A01, t, P, n)),
				"the n-th power of P is invertible",
				"of n times the degree of P")
			invertible := a.Have(
				"the structure pair and the n-th power are invertible",
				"«wdInvertible»((A₀, A₁)) ∧ «wdInvertible»(«pairPower»(P, n))",
				By(datum, curve, powers[0]))
			same := a.Have(
				"the power represents the class of the structure pair",
				"curve_pair_class(field_ring(L), «pairPower»(P, n)) = curve_pair_class(field_ring(L), (A₀, A₁))",
				By(datum, curve, represented, trivial, PairClassPow.Read(L).At(A0, A1, A01, t, P, n)))
			scalar, scaled := a.ObtainAs[A](
				"the power is a nonzero multiple of the structure pair",
				"∃a:A. a ∈ L.carrier ∧ a ≠ L.zero ∧ «pairPower»(P, n) = lattice_pair_scale(L.mul, a, (A₀, A₁))",
				By(datum, curve, invertible, same, PairClassEqIff.Read(L).At(A0, A1, A01, t, structure, power)))
			zero := a.Have(
				"so it has degree zero, as the structure pair has",
				"«wdDegree»(«pairPower»(P, n)) = &0",
				By(
					curve,
					invertible,
					scaled,
					DegreeScale.Read(L).AsFact().At(k, A0, A1, A01, t, scalar, structure),
					DegreeStructure.Read(L).At(k, A0, A1, A01)))
			degree := a.Have(
				"n times the degree of P is zero, and n is positive",
				"«wdDegree»(P) = &0",
				ByArith(positive, powers[1], zero))
			a.Show(
				"P is an invertible pair of degree zero representing X",
				By(curve, represented, degree, InPicZero.Read(L).At(k, A0, A1, A01, t, X)))
		}),
})}

// CurvePointClassDef — `curve_point_class(L, A₀, A₁, E, P)`: the class of
// the twist E(P) = P⁻¹ · E; for regular points E and P, the class of
// O(P − E).
var CurvePointClassDef = curvePointClassDefThm{family.Define(registry.DefEntry{
	Name:  "CurvePointClassDef",
	Key:   "prop_6053640bb00ef58",
	Const: "curve_point_class",
	Type: "ring_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"prod(set(A), set(A)) → " +
		"prod(set(A), set(A)) → " +
		"set(prod(set(A), set(A)))",
	Implicit: []string{},
	Bundles:  []string{},
	Equations: []string{
		"∀R:ring_ops(A). ∀A₀:set(A). ∀A₁:set(A). ∀E:prod(set(A), set(A)). ∀P:prod(set(A), set(A)). " +
			"    curve_point_class(R, A₀, A₁, E, P) = curve_pair_class(R, lattice_pair_twist(R, A₀, A₁, E, P))",
	},
	Reading: "The ideal pair of the base point E is O(−E), and twisting it at P " +
		"allows a simple pole at P: E(P) is O(P − E). At P = E it is the class of the " +
		"structure pair, E⁻¹ · E = (A₀, A₁) for a regular E (InvertibleLatticeInverse).",
	Deps: []registry.EntryLike{CurvePairClassDef},
})}

// PairClassEqIff — two invertible pairs have one class exactly when one is
// a nonzero multiple of the other: being a nonzero multiple is an
// equivalence on the invertible pairs (PairMultipleEquivalenceOn), and a
// nonzero multiple of an invertible pair is invertible
// (PairMultipleInvertible), so on that set, closed under the relation,
// two pairs have one class exactly when they are related
// (equivalence.ClassEqIffClosed).
var PairClassEqIff = pairClassEqIffThm{family.Add(registry.ProofEntry{
	Name: "PairClassEqIff",
	Key:  "prop_b0222d689fc29ec5",
	Reading: "By InvertibleIsoIffScale the right side says N is isomorphic to M: " +
		"the class is the isomorphism class. A nonzero multiple of an invertible " +
		"pair is invertible (PairMultipleInvertible), so asking it of N loses nothing.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀M N:prod(set(A), set(A)).",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(«wcOverlap», A₀, A₁, t, L.inv(t))",
			"invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁, M)",
			"invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁, N)",
		},
		Conclusion: "curve_pair_class(field_ring(L), M) = curve_pair_class(field_ring(L), N) ⇔ " +
			"∃a:A. a ∈ L.carrier ∧ a ≠ L.zero ∧ N = lattice_pair_scale(a, M)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			M, N *Expr[_LatticePair],
			inField, biaffine, mInvertible, nInvertible Fact,
		) {
			multiples := a.Have(
				"being a nonzero multiple is an equivalence on the invertible pairs",
				"equivalence_on( "+
					"    {P:prod(set(A), set(A)) | invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁, P)}, "+
					"    curve_pair_multiple(field_ring(L)))",
				By(PairMultipleEquivalenceOn.Read(L).At(A0, A1, A01)))
			mIn := a.Have(
				"M is an invertible pair",
				"M ∈ {P:prod(set(A), set(A)) | invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁, P)}",
				BySets(mInvertible))
			nIn := a.Have(
				"and so is N",
				"N ∈ {P:prod(set(A), set(A)) | invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁, P)}",
				BySets(nInvertible))
			criterion := a.Have(
				"the invertible pairs being closed under nonzero multiples, "+
					"M and N have one class exactly when they are related",
				"equivalence_class(curve_pair_multiple(field_ring(L)), M) = "+
					"equivalence_class(curve_pair_multiple(field_ring(L)), N) ⇔ "+
					"curve_pair_multiple(field_ring(L), M, N)",
				By(
					equivalence.ClassEqIffClosed.Read(multiples).At(proof.MemberOf(M, mIn), proof.MemberOf(N, nIn)),
					inField,
					biaffine,
					PairMultipleInvertible.Read(L).AsFact().At(A0, A1, A01, t)))
			a.Show(
				"the classes of M and N are those classes, and being related is being a nonzero multiple",
				Simp(Fwd(CurvePairClassDef)),
				criterion.Rw(),
				Simp(Fwd(curvePairMultipleDef), Fwd(field.FieldRingDef)),
				TrivialNormalized())
		}),
})}

// PairClassMul — the product of the classes of two invertible pairs is the
// class of their product. Scaling comes out of a product of pairs and
// scaling twice is scaling by the product, so (a · M) · (b · N) is
// (a · b) · (M · N) with a · b nonzero; conversely c · (M · N) is
// M · (c · N), M being one times itself.
var PairClassMul = pairClassMulThm{family.Add(registry.ProofEntry{
	Name: "PairClassMul",
	Key:  "prop_58a6e92ff8a415dd",
	Reading: "The biaffine datum inside L is what ScaleMulAssoc asks for to take " +
		"a scalar out of a product of pairs; the product of two nonzero scalars " +
		"being nonzero is what keeps a product of multiples a nonzero multiple.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀M N:prod(set(A), set(A)).",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(«wcOverlap», A₀, A₁, t, L.inv(t))",
			"invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁, M)",
			"invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁, N)",
		},
		Conclusion: "curve_class_mul(field_ring(L), " +
			"    A₀, " +
			"    A₁, " +
			"    curve_pair_class(field_ring(L), M), " +
			"    curve_pair_class(field_ring(L), N)) = " +
			"curve_pair_class(field_ring(L), lattice_pair_mul(field_ring(L), A₀, A₁, M, N))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			M, N *Expr[_LatticePair],
			inField, biaffine, mInvertible, nInvertible Fact,
		) {
			charts := a.Have(
				"the charts of the invertible pairs M and N lie in L",
				"fst(M) ⊆ L.carrier ∧ snd(M) ⊆ L.carrier ∧ fst(N) ⊆ L.carrier ∧ snd(N) ⊆ L.carrier",
				By(
					mInvertible,
					nInvertible,
					invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, M),
					invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, N)))
			products := a.Have(
				"a product of nonzero multiples of M and of N is a nonzero multiple of M · N",
				Statement{
					Binders: "∀P Q:prod(set(A), set(A)).",
					Hypotheses: []string{
						"curve_pair_multiple(field_ring(L), M, P)",
						"curve_pair_multiple(field_ring(L), N, Q)",
					},
					Conclusion: "curve_pair_multiple(field_ring(L), «wdMul»(M, N), «wdMul»(P, Q))",
				},
				Derive(func(c *Argument) {
					c.FixAs[_LatticePair]("P")
					Q := c.FixAs[_LatticePair]("Q")
					assumed := c.Conjuncts(
						c.Assume(),
						"P is a nonzero multiple of M",
						"and Q one of N")
					first, firstScaled := c.UnpackAs[A](c.Unfolded(assumed[0], curvePairMultipleDef), "a")
					firstScaling := c.Conjuncts(
						firstScaled,
						"a lies in L",
						"a is not zero",
						"P is a · M")
					second, secondScaled := c.UnpackAs[A](c.Unfolded(assumed[1], curvePairMultipleDef), "b")
					secondScaling := c.Conjuncts(
						secondScaled,
						"b lies in L",
						"b is not zero",
						"Q is b · N")
					am, bm := c.MemberOf[on.L](first, firstScaling[0]), c.MemberOf[on.L](second, secondScaling[0])
					scaledN := c.TermAs[_LatticePair]("lattice_pair_scale(b, N)")
					product := c.TermAs[_LatticePair]("«wdMul»(M, N)")
					scaledCharts := c.Have(
						"Q is invertible as a nonzero multiple of the invertible N, so its charts lie in L",
						"fst(Q) ⊆ L.carrier ∧ snd(Q) ⊆ L.carrier",
						By(
							inField,
							biaffine,
							nInvertible,
							assumed[1],
							PairMultipleInvertible.Read(L).At(A0, A1, A01, t, N, Q),
							invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, Q)))
					scaled := c.Have(
						"so P · Q is (a · M) · (b · N), which is (a · b) · (M · N)",
						"«wdMul»(P, Q) = lattice_pair_scale(a * b, «wdMul»(M, N))",
						CalcEq(
							Leg(
								c.TermAs[_LatticePair]("lattice_pair_scale(a, «wdMul»(M, lattice_pair_scale(b, N)))"),
								"a comes out of the product (a · M) · (b · N)",
								By(
									firstScaling[2],
									secondScaling[2],
									inField,
									biaffine,
									charts,
									scaledCharts,
									invertible_lattice_pair.ScaleMulAssoc.Read(L).At(A0, A1, A01, t, am, M, scaledN))),
							Leg(
								c.TermAs[_LatticePair]("lattice_pair_scale(a, lattice_pair_scale(b, «wdMul»(M, N)))"),
								"and b out of M · (b · N)",
								By(
									inField,
									biaffine,
									charts,
									invertible_lattice_pair.ScaleMulAssoc.Read(L).At(A0, A1, A01, t, bm, M, N))),
							FinalLeg(
								"scaling by b and then by a is scaling by a · b, "+
									"the charts of the invertible pair M · N lying in L",
								By(
									inField,
									biaffine,
									mInvertible,
									nInvertible,
									invertible_lattice_pair.InvertibleLatticeProduct.Read(L).At(A0, A1, A01, t, M, N),
									invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, product),
									invertible_lattice_pair.ScaleScale.Read(L).At(bm, am, product)))))
					scalar := comm_ring.MulIn.Read(field.RingOn.Read(L)).At(am, bm)
					c.Show(
						"so P · Q is (a · b) · (M · N), a · b a nonzero member of L",
						Unfold(curvePairMultipleDef),
						Witness(scalar),
						By(scaled, scalar, firstScaling[1], secondScaling[1], field.MulEqZeroOn.Read(L).At(am, bm)))
				}))
			multiples := a.Have(
				"a nonzero multiple of M · N is a product of nonzero multiples of M and of N",
				Statement{
					Binders: "∀X:prod(set(A), set(A)).",
					Hypotheses: []string{
						"curve_pair_multiple(field_ring(L), «wdMul»(M, N), X)",
					},
					Conclusion: "∃P Q:prod(set(A), set(A)). " +
						"    curve_pair_multiple(field_ring(L), M, P) ∧ " +
						"    curve_pair_multiple(field_ring(L), N, Q) ∧ " +
						"    X = «wdMul»(P, Q)",
				},
				Derive(func(b *Argument) {
					b.FixAs[_LatticePair]("X")
					scalar, scaled := b.UnpackAs[A](b.Unfolded(b.Assume(), curvePairMultipleDef), "c")
					scaling := b.Conjuncts(
						scaled,
						"c lies in L",
						"c is not zero",
						"X is c · (M · N)")
					cm := b.MemberOf[on.L](scalar, scaling[0])
					b.Show(
						"X = c · (M · N) is M · (c · N), M being one times itself and c · N a nonzero multiple of N",
						Witness(M),
						Witness(b.TermAs[_LatticePair]("lattice_pair_scale(c, N)")),
						Simp(Fwd(curvePairMultipleDef)),
						By(
							Normalized,
							scaling[1],
							scaling[2],
							comm_ring.OneIn.Read(field.RingOn.Read(L)),
							field.OneNotZeroOn.Read(L),
							inField,
							biaffine,
							charts,
							invertible_lattice_pair.ScaleOne.Read(L).At(M),
							invertible_lattice_pair.ScaleMulAssoc.Read(L).At(A0, A1, A01, t, cm, M, N)))
				}))
			a.Show(
				"so the products of members of the two classes are the nonzero multiples of M · N",
				Simp(Fwd(CurveClassMulDef), Fwd(CurvePairClassDef), Fwd(equivalence.EquivalenceClassDef)),
				BySets(products, multiples))
		}),
})}

// PairClassPow — taking the class of a natural power of an invertible
// lattice pair gives the same power of its class.
var PairClassPow = pairClassPowThm{family.Add(registry.ProofEntry{
	Name: "PairClassPow",
	Key:  "prop_e1aae084ebd37987",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀M:prod(set(A), set(A)). ∀j:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(«wcOverlap», A₀, A₁, t, L.inv(t))",
			"«wdInvertible»(M)",
		},
		Conclusion: "curve_pair_class(field_ring(L), monoid_pow(«wdMul», (A₀, A₁), M, j)) = " +
			"monoid_pow(curve_class_mul(field_ring(L), A₀, A₁), " +
			"    curve_pair_class(field_ring(L), (A₀, A₁)), " +
			"    curve_pair_class(field_ring(L), M), " +
			"    j)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		M *Expr[_LatticePair],
		j *Expr[Nat],
		datum Fact,
	) {
		a.Induct(j)
		a.Base(
			"both zeroth powers are the class of the structure pair",
			Simp(
				Fwd(comm_monoid.MonoidPowDef.Inst[_LatticePair]()),
				Fwd(comm_monoid.MonoidPowDef.Inst[Set[_LatticePair]]())),
			Refl())
		a.Step(
			"multiplying by one more copy of M multiplies the class by that of M",
			func(b *Argument, ih Fact) {
				pairsAbelian := b.Have(
					"the invertible lattice pairs form an abelian group",
					"abelian_group_on( "+
						"    mk_group(«wdMul», (A₀, A₁), «wdInverse», {I:prod(set(A), set(A)) | «wdInvertible»(I)}))",
					By(
						datum,
						invertible_lattice_pair.InvertiblePairsGroup.Read(L).At(A0, A1, A01, t),
						invertible_lattice_pair.InvertiblePairGroupDef.At(
							b.TermAs[RingOps[A]]("field_ring(L)"), A0, A1, A01)))
				power := b.TermAs[_LatticePair]("monoid_pow(«wdMul», (A₀, A₁), M, j)")
				invertiblePower := b.Have(
					"the preceding power is still invertible",
					"«wdInvertible»(monoid_pow(«wdMul», (A₀, A₁), M, j))",
					BySets(
						datum,
						group.PowIn.Read(abelian_group.GroupOn.Read(pairsAbelian)).AsFact().At(M, b.TermAs[Nat]("j"))))
				b.Show(
					"the product of the two classes is the class of their product",
					Simp(
						Fwd(comm_monoid.MonoidPowDef.Inst[_LatticePair]()),
						Fwd(comm_monoid.MonoidPowDef.Inst[Set[_LatticePair]]())),
					By(datum, ih, invertiblePower, PairClassMul.Read(L).At(A0, A1, A01, t, M, power)))
			})
	}),
})}

// PairClassInverse — the inverse of the class of an invertible pair is the
// class of its inverse: chart by chart (a · M)⁻¹ = inv(a) · M⁻¹ for a
// nonzero a in the field (fractional_ideal.FractionalInverseScale), and
// a ↦ inv(a) runs over the nonzero members of the field as a does.
var PairClassInverse = pairClassInverseThm{family.Add(registry.ProofEntry{
	Name: "PairClassInverse",
	Key:  "prop_566d668078840d9b",
	Reading: "Invertibility is used only to put M's charts in the field, which " +
		"FractionalInverseScale asks for; inv is a bijection of the nonzero members " +
		"of the field, so the inverses of the multiples of M are the multiples of M⁻¹.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀M:prod(set(A), set(A)).",
		Hypotheses: []string{
			"invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁, M)",
		},
		Conclusion: "curve_class_inverse(field_ring(L), A₀, A₁, curve_pair_class(field_ring(L), M)) = " +
			"curve_pair_class(field_ring(L), lattice_pair_inverse(field_ring(L), A₀, A₁, M))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			A0, A1, A01 *Expr[Set[A]],
			M *Expr[_LatticePair],
			invertible Fact,
		) {
			scaling := a.Have(
				"scaling M by a nonzero a scales its inverse by inv(a)",
				Statement{
					Binders: "∀a:A.",
					Hypotheses: []string{
						"a ∈ L.carrier",
						"a ≠ L.zero",
					},
					Conclusion: "lattice_pair_inverse(field_ring(L), A₀, A₁, lattice_pair_scale(a, M)) = " +
						"lattice_pair_scale(L.inv(a), lattice_pair_inverse(field_ring(L), A₀, A₁, M))",
				},
				Derive(func(b *Argument) {
					scalar := b.FixAs[A]()
					nonzero := b.Conjuncts(
						b.Assume(),
						"a lies in L",
						"a is not zero")
					am := b.MemberOf[on.L](scalar, nonzero[0])
					b.Show(
						"chart by chart, the fractional inverse of a · X is inv(a) times that of X, M's charts lying in L",
						Simp(
							Fwd(invertible_lattice_pair.LatticePairInverseDef),
							Fwd(invertible_lattice_pair.LatticePairScaleDef),
							Fwd(pairs.Fst),
							Fwd(pairs.Snd)),
						By(
							nonzero[1],
							invertible,
							invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, M),
							fractional_ideal.FractionalInverseScale.Read(L).At(A0, b.TermAs[Set[A]]("fst(M)"), am),
							fractional_ideal.FractionalInverseScale.Read(L).At(A1, b.TermAs[Set[A]]("snd(M)"), am)))
				}))
			a.Show(
				"the inverses of the a · M are the inv(a) · M⁻¹, and inv(a) runs "+
					"over the nonzero members of L as a does: the nonzero multiples of M⁻¹",
				Simp(
					Fwd(CurveClassInverseDef),
					Fwd(CurvePairClassDef),
					Fwd(curvePairMultipleDef),
					Fwd(equivalence.EquivalenceClassDef)),
				BySets(scaling, field.InvIn.Read(L), field.InvEqZeroOn.Read(L), field.InvInvOn.Read(L)))
		}),
})}

// PicZeroGroupOn — Pic⁰ of a curve is a group under the product of
// classes, with the class of the structure pair as unit and the class of
// the inverse as inverse.
var PicZeroGroupOn = picZeroGroupOnThm{family.Add(registry.ProofEntry{
	Name: "PicZeroGroupOn",
	Key:  "prop_6f733e7a739c7b2a",
	Reading: "Degree carries products to sums and inverses to negatives, so " +
		"the invertible pairs of degree zero form a subgroup. Pic⁰ is its image " +
		"under the class map, which preserves the product, the unit and inverses.",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"«wcDatum»"},
		Conclusion: "group_on(curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁))",
		Abbrev: Abbrev{
			{Name: "degreeZeroPairs", Text: "{M:prod(set(A), set(A)) | " +
				"    «wdInvertible»(M) ∧ «wdDegree»(M) = &0}"},
			{Name: "pairGroup", Text: "mk_group(«wdMul», " +
				"    (A₀, A₁), " +
				"    «wdInverse», " +
				"    {M:prod(set(A), set(A)) | «wdInvertible»(M)})"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve Fact,
	) {
		datum := algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)
		pairGroupOn := a.Have(
			"the invertible lattice pairs form a group",
			"group_on(«pairGroup»)",
			By(
				curve,
				datum,
				invertible_lattice_pair.InvertiblePairsGroup.Read(L).At(A0, A1, A01, t),
				invertible_lattice_pair.InvertiblePairGroupDef.At(
					a.TermAs[RingOps[A]]("field_ring(L)"), A0, A1, A01),
				abelian_group.GroupOn.At(a.TermAs[group.GroupOps[_LatticePair]]("«pairGroup»"))))
		subgroup := a.Have(
			"the pairs of degree zero form a subgroup",
			"subgroup(«pairGroup», «degreeZeroPairs»)",
			Simp(Fwd(group.SubgroupDef)),
			SplitConjAll(
				Case(
					"each degree-zero pair in the subset is invertible",
					BySets()),
				Case(
					"the structure pair is invertible and has degree zero",
					BySets(curve, datum, DegreeStructure.Read(L).At(k, A0, A1, A01))),
				Case(
					"a product of invertible pairs of degree zero is invertible of degree zero",
					Derive(func(b *Argument) {
						M, N := b.FixAs[_LatticePair]("M"), b.FixAs[_LatticePair]("N")
						degreeZero := b.Assume()
						b.Show(
							"the degree of the product is the sum of the two zero degrees",
							ByArith(
								degreeZero,
								curve,
								datum,
								invertible_lattice_pair.InvertibleLatticeProduct.Read(L).At(A0, A1, A01, t, M, N),
								DegreeAdditive.Read(L).At(k, A0, A1, A01, t, M, N)))
					})),
				Case(
					"the inverse of an invertible pair of degree zero is invertible of degree zero",
					Derive(func(b *Argument) {
						M := b.FixAs[_LatticePair]("M")
						degreeZero := b.Assume()
						b.Show(
							"the degree of the inverse is the negative of zero",
							ByArith(
								degreeZero,
								curve,
								datum,
								invertible_lattice_pair.InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, M),
								DegreeInverse.Read(L).At(k, A0, A1, A01, t, M)))
					}))))
		zeroPairs := a.TermAs[Set[_LatticePair]]("«degreeZeroPairs»")
		degreeZeroGroup := a.Have(
			"the group operations restrict to those pairs",
			"group_on(restrict_group(«pairGroup», «degreeZeroPairs»))",
			By(subgroup, group.SubgroupGroupOn.Read(pairGroupOn).At(zeroPairs)))
		classMap := a.TermAs[Fun[_LatticePair, Set[_LatticePair]]]("curve_pair_class(field_ring(L))")
		product := a.Have(
			"taking classes preserves the product of invertible pairs",
			Statement{
				Binders:    "∀M N:prod(set(A), set(A)).",
				Hypotheses: []string{"«wdInvertible»(M)", "«wdInvertible»(N)"},
				Conclusion: "curve_pair_class(field_ring(L), «wdMul»(M, N)) = " +
					"curve_class_mul(field_ring(L), " +
					"    A₀, " +
					"    A₁, " +
					"    curve_pair_class(field_ring(L), M), " +
					"    curve_pair_class(field_ring(L), N))",
			},
			Derive(func(b *Argument) {
				M, N := b.FixAs[_LatticePair]("M"), b.FixAs[_LatticePair]("N")
				invertible := b.Assume()
				b.Show(
					"multiplication of the two classes is induced by multiplication of their representatives",
					By(invertible, curve, datum, PairClassMul.Read(L).At(A0, A1, A01, t, M, N)))
			}))
		pic := a.TermAs[group.GroupOps[Set[_LatticePair]]](
			"curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁)")
		transported := a.Unfolded(
			group_homomorphism.ImageGroupOn.Read(degreeZeroGroup).At(pic, classMap),
			CurvePicZeroGroupDef)
		a.Show(
			"the image is a group since taking classes also "+
				"preserves inverses and the structure class is its unit",
			Unfold(CurvePicZeroGroupDef),
			By(
				product,
				curve,
				PicZeroImage.Read(L).At(k, A0, A1, A01, t),
				PairClassInverse.Read(L).AsFact().At(A0, A1, A01),
				transported))
	}),
})}

// PicZeroAbelian — Pic⁰ of a curve is an abelian group. On invertible
// representatives, exchanging the factors preserves the product of pairs.
var PicZeroAbelian = picZeroAbelianThm{family.Add(registry.ProofEntry{
	Name: "PicZeroAbelian",
	Key:  "prop_332c8673b142d907",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{"«wcDatum»"},
		Conclusion: "abelian_group_on(curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁))",
		Abbrev: Abbrev{
			{Name: "classMul", Text: "curve_class_mul(field_ring(L), A₀, A₁)"},
			{Name: "picZero", Text: "curve_pic_zero(field_ring(L), k, A₀, A₁, A₀₁)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve Fact,
	) {
		commutes := a.Have(
			"the product of any two classes in Pic⁰ commutes",
			Statement{
				Binders:    "∀X Y:set(prod(set(A), set(A))).",
				Hypotheses: []string{"X ∈ «picZero»", "Y ∈ «picZero»"},
				Conclusion: "«classMul»(X, Y) = «classMul»(Y, X)",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[Set[_LatticePair]]("X")
				Y := b.FixAs[Set[_LatticePair]]("Y")
				members := b.Conjuncts(
					b.Assume(),
					"X lies in Pic⁰",
					"Y lies in Pic⁰")
				M, representsX := b.ObtainAs[_LatticePair](
					"choose an invertible pair M representing X",
					"∃M:prod(set(A), set(A)). «wdInvertible»(M) ∧ X = curve_pair_class(field_ring(L), M)",
					By(members[0], curve, InPicZero.Read(L).At(k, A0, A1, A01, t, X)))
				N, representsY := b.ObtainAs[_LatticePair](
					"choose an invertible pair N representing Y",
					"∃N:prod(set(A), set(A)). «wdInvertible»(N) ∧ Y = curve_pair_class(field_ring(L), N)",
					By(members[1], curve, InPicZero.Read(L).At(k, A0, A1, A01, t, Y)))
				pairsCommute := b.Have(
					"the charts of M and N lie in L, so their pair products agree",
					"«wdMul»(M, N) = «wdMul»(N, M)",
					By(
						representsX,
						representsY,
						invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, M),
						invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, N),
						invertible_lattice_pair.MulComm.Read(L).At(A0, A1, M, N)))
				b.Show(
					"the products of X and Y in either order are the classes of these equal pairs",
					By(
						pairsCommute,
						representsX,
						representsY,
						curve,
						algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t),
						PairClassMul.Read(L).At(A0, A1, A01, t, M, N),
						PairClassMul.Read(L).At(A0, A1, A01, t, N, M)))
			}))
		groupOn := a.Unfolded(
			GroupPremises(curve, PicZeroGroupOn.Read(L).At(k, A0, A1, A01, t)),
			CurvePicZeroGroupDef)
		a.Show(
			"the group Pic⁰ has commutative multiplication",
			Unfold(CurvePicZeroGroupDef),
			By(commutes, groupOn, abelian_group.AbelianGroupOn))
	}),
})}

// PointClassDegreeZero — for regular points E and P, O(P − E) is an
// invertible pair of degree zero, and its class lies in Pic⁰: E has degree
// −1, and twisting it at P adds one.
var PointClassDegreeZero = pointClassDegreeZeroThm{family.Add(registry.ProofEntry{
	Name: "PointClassDegreeZero",
	Key:  "prop_b1c215e89678a430",
	Reading: "Both points must be regular: twisting at a point whose ideals are not invertible " +
		"does not raise the degree by one, and a non-invertible E is no member of an invertible class.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀E P:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdPoint»(E)",
			"«wdPoint»(P)",
		},
		Conclusion: "«wdInvertible»(«wdTwist»(E, P)) ∧ " +
			"«wdDegree»(«wdTwist»(E, P)) = &0 ∧ " +
			"curve_point_class(field_ring(L), A₀, A₁, E, P) ∈ " +
			"curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁).carrier",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		E, P *Expr[_LatticePair],
		curve, regularE, regularP Fact,
	) {
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		class := a.TermAs[Set[_LatticePair]]("curve_point_class(field_ring(L), A₀, A₁, E, P)")
		invertible := a.Have(
			"a regular point is invertible, so E and P are",
			"«wdInvertible»(E) ∧ «wdInvertible»(P)",
			By(
				regularE,
				regularP,
				lattice_pair_twist.BiaffineRegularPointDef.At(ring, k, A0, A1, A01, E),
				lattice_pair_twist.BiaffineRegularPointDef.At(ring, k, A0, A1, A01, P)))
		twisted := a.Have(
			"so is the twist E(P)",
			"«wdInvertible»(«wdTwist»(E, P))",
			By(
				curve,
				invertible,
				algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t),
				lattice_pair_twist.TwistInvertible.Read(L).At(A0, A1, A01, t, E, P)))
		degreeZero := a.Have(
			"so E(P) has degree −1 + 1 = 0",
			"«wdDegree»(«wdTwist»(E, P)) = &0",
			ByArith(
				curve,
				invertible,
				regularE,
				regularP,
				RegularPointDegree.Read(L).At(k, A0, A1, A01, t, E),
				DegreeTwist.Read(L).At(k, A0, A1, A01, t, E, P)))
		a.Show(
			"the class of E and P is the class of E(P), an invertible pair of degree zero, so it lies in Pic⁰",
			By(
				twisted,
				degreeZero,
				curve,
				InPicZero.Read(L).At(k, A0, A1, A01, t, class),
				CurvePointClassDef.At(ring, A0, A1, E, P)))
	}),
})}

// QuotientClassInPicZero — for invertible pairs I and J of one degree, the
// class of the twist J(I) = I⁻¹ · J lies in Pic⁰: the twist is invertible, and
// its degree is deg J − deg I = 0 (DegreeInverse, DegreeAdditive).
var QuotientClassInPicZero = quotientClassInPicZeroThm{family.Add(registry.ProofEntry{
	Name: "QuotientClassInPicZero",
	Key:  "prop_386be6710fafb58c",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀I J:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdInvertible»(I)",
			"«wdInvertible»(J)",
			"«wdDegree»(I) = «wdDegree»(J)",
		},
		Conclusion: "curve_pair_class(field_ring(L), «wdTwist»(J, I)) ∈ " +
			"curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁).carrier",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve Fact,
		I, J *Expr[_LatticePair],
		given Fact,
	) {
		inverse := a.TermAs[_LatticePair]("«wdInverse»(I)")
		class := a.TermAs[Set[_LatticePair]]("curve_pair_class(field_ring(L), «wdTwist»(J, I))")
		charts := a.Have(
			"the overlap lies in L, and the charts are biaffine",
			"A₀₁ ⊆ L.carrier ∧ biaffine(«wcOverlap», A₀, A₁, t, L.inv(t))",
			By(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		invertible := a.Have(
			"I⁻¹ and the twist J(I) are invertible",
			"«wdInvertible»(«wdInverse»(I)) ∧ «wdInvertible»(«wdTwist»(J, I))",
			By(
				charts,
				given,
				invertible_lattice_pair.InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, I),
				lattice_pair_twist.TwistInvertible.Read(L).At(A0, A1, A01, t, J, I)))
		degreeZero := a.Have(
			"J(I) is I⁻¹ · J, of degree deg J − deg I, which is zero",
			"«wdDegree»(«wdTwist»(J, I)) = &0",
			Simp(Fwd(lattice_pair_twist.LatticePairTwistDef)),
			ByArith(
				curve,
				given,
				invertible,
				DegreeInverse.Read(L).At(k, A0, A1, A01, t, I),
				DegreeAdditive.Read(L).At(k, A0, A1, A01, t, inverse, J)))
		a.Show(
			"so its class lies in Pic⁰",
			By(invertible, degreeZero, curve, InPicZero.Read(L).At(k, A0, A1, A01, t, class)))
	}),
})}

// PointClassQuotientsCleared — for invertible pairs P, Q, D, E and W, the
// class O(P − Q) of the twist Q(P) = P⁻¹ · Q is the class of the twist W(D)
// times the n-th power of the class of W(E) in Pic⁰ exactly when Q · (D · Eⁿ)
// and P · (W · Wⁿ) have one class. In the abelian Picard group (PicGroups) the
// class of Q is that of P times that of Q(P), and the class of W that of D
// times that of W(D) and that of E times that of W(E), so the denominators clear
// (abelian_group.ClearDenominators); classes multiply as the pairs do
// (PairClassMul, PairClassPow), and Pic⁰ multiplies as the Picard group.
var PointClassQuotientsCleared = pointClassQuotientsClearedThm{family.Add(registry.ProofEntry{
	Name: "PointClassQuotientsCleared",
	Key:  "prop_64ff8a0a5c5dda6d",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P Q D E W:prod(set(A), set(A)). ∀n:num.",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdInvertible»(P)",
			"«wdInvertible»(Q)",
			"«wdInvertible»(D)",
			"«wdInvertible»(E)",
			"«wdInvertible»(W)",
		},
		Conclusion: "curve_point_class(field_ring(L), A₀, A₁, Q, P) = " +
			"«picZero».mul(curve_pair_class(field_ring(L), «wdTwist»(W, D)), " +
			"    monoid_pow(«picZero».mul, " +
			"        «picZero».one, " +
			"        curve_pair_class(field_ring(L), «wdTwist»(W, E)), " +
			"        n)) ⇔ " +
			"curve_pair_class(field_ring(L), «wdMul»(Q, «wdMul»(D, «power»(E)))) = " +
			"curve_pair_class(field_ring(L), «wdMul»(P, «wdMul»(W, «power»(W))))",
		Abbrev: Abbrev{
			{Name: "picZero", Text: "curve_pic_zero_group(field_ring(L), k, A₀, A₁, A₀₁)"},
			{Name: "power", Text: "λX:prod(set(A), set(A)). monoid_pow(«wdMul», (A₀, A₁), X, n)"},
			{Name: "pic", Text: "curve_pic_group(field_ring(L), A₀, A₁, A₀₁)"},
			{Name: "classMul", Text: "curve_class_mul(field_ring(L), A₀, A₁)"},
			{Name: "classPower", Text: "λZ:set(prod(set(A), set(A))). " +
				"    monoid_pow(«classMul», curve_pair_class(field_ring(L), (A₀, A₁)), Z, n)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		curve Fact,
		P, Q, D, E, W *Expr[_LatticePair],
		invertible Fact,
		n *Expr[Nat],
	) {
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		classMap := a.TermAs[Fun[_LatticePair, Set[_LatticePair]]]("curve_pair_class(field_ring(L))")
		invertiblePairs := a.TermAs[Set[_LatticePair]]("{M:prod(set(A), set(A)) | «wdInvertible»(M)}")
		charts := a.Have(
			"the overlap lies in L, and the charts are biaffine",
			"A₀₁ ⊆ L.carrier ∧ biaffine(«wcOverlap», A₀, A₁, t, L.inv(t))",
			By(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		abelian := a.Have(
			"the classes of the invertible pairs form an abelian group, the Picard group",
			"abelian_group_on(«pic»)",
			By(curve, PicGroups.Read(L).At(k, A0, A1, A01, t)))
		operations := a.Have(
			"the Picard group and Pic⁰ multiply classes, with the class of (A₀, A₁) as unit",
			"«pic».mul = «classMul» ∧ "+
				"«pic».one = curve_pair_class(field_ring(L), (A₀, A₁)) ∧ "+
				"«picZero».mul = «classMul» ∧ "+
				"«picZero».one = curve_pair_class(field_ring(L), (A₀, A₁))",
			By(CurvePicGroupDef.At(ring, A0, A1, A01), CurvePicZeroGroupDef.At(ring, k, A0, A1, A01)))
		classes := a.Have(
			"the class of an invertible pair lies in the Picard group",
			"∀X:prod(set(A), set(A)). «wdInvertible»(X) ⇒ curve_pair_class(field_ring(L), X) ∈ «pic».carrier",
			Derive(func(b *Argument) {
				X := b.FixAs[_LatticePair]("X")
				given := b.Assume()
				b.Show(
					"it is the image of an invertible pair under the class map, which is onto the Picard group",
					By(
						given,
						charts,
						PairClassHomomorphism.Read(L).At(A0, A1, A01, t),
						set_image.FunInImage.At(classMap, invertiblePairs, X)))
			}))
		pairGroup := a.Have(
			"the invertible pairs form an abelian group under the product of pairs",
			"abelian_group_on( "+
				"    mk_group(«wdMul», (A₀, A₁), «wdInverse», {I:prod(set(A), set(A)) | «wdInvertible»(I)}))",
			By(
				charts,
				invertible_lattice_pair.InvertiblePairsGroup.Read(L).At(A0, A1, A01, t),
				invertible_lattice_pair.InvertiblePairGroupDef.At(ring, A0, A1, A01)))
		divides := a.Have(
			"for invertible X and Y, the class of Y is that of X times that of the twist Y(X) = X⁻¹ · Y",
			Statement{
				Binders:    "∀X Y:prod(set(A), set(A)).",
				Hypotheses: []string{"«wdInvertible»(X)", "«wdInvertible»(Y)"},
				Conclusion: "«classMul»(curve_pair_class(field_ring(L), X), " +
					"    curve_pair_class(field_ring(L), «wdTwist»(Y, X))) = " +
					"curve_pair_class(field_ring(L), Y)",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[_LatticePair]("X")
				Y := b.FixAs[_LatticePair]("Y")
				given := b.Assume()
				quotient := b.TermAs[_LatticePair]("«wdTwist»(Y, X)")
				invertibleQuotient := b.Have(
					"Y(X) is invertible",
					"«wdInvertible»(«wdTwist»(Y, X))",
					By(charts, given, lattice_pair_twist.TwistInvertible.Read(L).At(A0, A1, A01, t, Y, X)))
				cancel := b.Have(
					"X · Y(X) = X · (X⁻¹ · Y) is Y in the group of invertible pairs",
					"«wdMul»(X, «wdTwist»(Y, X)) = Y",
					Simp(Fwd(lattice_pair_twist.LatticePairTwistDef)),
					BySets(
						given,
						group.MulInvCancelLeftOn.Read(abelian_group.GroupOn.Read(pairGroup)).AsFact().At(X, Y)))
				b.Show(
					"the class of a product is the product of the classes",
					By(cancel, charts, given, invertibleQuotient, PairClassMul.Read(L).At(A0, A1, A01, t, X, quotient)))
			}))
		quotients := a.Have(
			"the twists Q(P), W(D) and W(E) are invertible, and so are Eⁿ, Wⁿ, D · Eⁿ and W · Wⁿ",
			"«wdInvertible»(«wdTwist»(Q, P)) ∧ "+
				"«wdInvertible»(«wdTwist»(W, D)) ∧ "+
				"«wdInvertible»(«wdTwist»(W, E)) ∧ "+
				"«wdInvertible»(«power»(E)) ∧ "+
				"«wdInvertible»(«power»(W)) ∧ "+
				"«wdInvertible»(«wdMul»(D, «power»(E))) ∧ "+
				"«wdInvertible»(«wdMul»(W, «power»(W)))",
			By(
				charts,
				curve,
				invertible,
				At(lattice_pair_twist.TwistInvertible.Read(L), A0, A1, A01, t),
				At(invertible_lattice_pair.InvertibleLatticeProduct.Read(L), A0, A1, A01, t),
				PairPowerDegree.Read(L).At(k, A0, A1, A01, t, E, n),
				PairPowerDegree.Read(L).At(k, A0, A1, A01, t, W, n)))
		classP := a.TermAs[Set[_LatticePair]]("curve_pair_class(field_ring(L), P)")
		classQ := a.TermAs[Set[_LatticePair]]("curve_pair_class(field_ring(L), Q)")
		classD := a.TermAs[Set[_LatticePair]]("curve_pair_class(field_ring(L), D)")
		classE := a.TermAs[Set[_LatticePair]]("curve_pair_class(field_ring(L), E)")
		classW := a.TermAs[Set[_LatticePair]]("curve_pair_class(field_ring(L), W)")
		quotientPQ := a.TermAs[Set[_LatticePair]]("curve_pair_class(field_ring(L), «wdTwist»(Q, P))")
		quotientDW := a.TermAs[Set[_LatticePair]]("curve_pair_class(field_ring(L), «wdTwist»(W, D))")
		quotientEW := a.TermAs[Set[_LatticePair]]("curve_pair_class(field_ring(L), «wdTwist»(W, E))")
		cleared := a.Have(
			"in the Picard group the denominators clear",
			"curve_pair_class(field_ring(L), «wdTwist»(Q, P)) = "+
				"«classMul»(curve_pair_class(field_ring(L), «wdTwist»(W, D)), "+
				"    «classPower»(curve_pair_class(field_ring(L), «wdTwist»(W, E)))) ⇔ "+
				"«classMul»(curve_pair_class(field_ring(L), Q), "+
				"    «classMul»(curve_pair_class(field_ring(L), D), "+
				"        «classPower»(curve_pair_class(field_ring(L), E)))) = "+
				"«classMul»(curve_pair_class(field_ring(L), P), "+
				"    «classMul»(curve_pair_class(field_ring(L), W), "+
				"        «classPower»(curve_pair_class(field_ring(L), W))))",
			By(
				operations,
				invertible,
				quotients,
				classes,
				divides,
				At(
					Read(abelian_group.ClearDenominators, abelian),
					classP,
					classQ,
					classD,
					classE,
					classW,
					quotientPQ,
					quotientDW,
					quotientEW,
					n)))
		products := a.Have(
			"the classes of Q · (D · Eⁿ) and P · (W · Wⁿ) are the products of the classes",
			"«classMul»(curve_pair_class(field_ring(L), Q), "+
				"    «classMul»(curve_pair_class(field_ring(L), D), "+
				"        «classPower»(curve_pair_class(field_ring(L), E)))) = "+
				"curve_pair_class(field_ring(L), «wdMul»(Q, «wdMul»(D, «power»(E)))) ∧ "+
				"«classMul»(curve_pair_class(field_ring(L), P), "+
				"    «classMul»(curve_pair_class(field_ring(L), W), "+
				"        «classPower»(curve_pair_class(field_ring(L), W)))) = "+
				"curve_pair_class(field_ring(L), «wdMul»(P, «wdMul»(W, «power»(W))))",
			By(
				charts,
				invertible,
				quotients,
				PairClassPow.Read(L).At(A0, A1, A01, t, E, n),
				PairClassPow.Read(L).At(A0, A1, A01, t, W, n),
				PairClassMul.Read(L).At(A0, A1, A01, t, D, a.TermAs[_LatticePair]("«power»(E)")),
				PairClassMul.Read(L).At(A0, A1, A01, t, W, a.TermAs[_LatticePair]("«power»(W)")),
				PairClassMul.Read(L).At(A0, A1, A01, t, Q, a.TermAs[_LatticePair]("«wdMul»(D, «power»(E))")),
				PairClassMul.Read(L).At(A0, A1, A01, t, P, a.TermAs[_LatticePair]("«wdMul»(W, «power»(W))"))))
		a.Show(
			"O(P − Q) is the class of Q(P), and Pic⁰ multiplies as the Picard group",
			By(operations, cleared, products, CurvePointClassDef.At(ring, A0, A1, Q, P)))
	}),
})}
