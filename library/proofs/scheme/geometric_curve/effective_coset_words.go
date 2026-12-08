package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	ilp "github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	lt "github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// EffectiveCosetEquality — on the geometric curve of genus g, for an
// invertible pair P, a closed point Q, an invertible pair D and C the class of
// D⁻¹ · Q^g, the class of P − Q is C times the n-th power of a class of degree
// zero exactly when some g closed points, with product J, make Q · (D · Jⁿ)
// and P · (Q^g · (Q^g)ⁿ) one class. A class of degree zero is the class of
// J⁻¹ · Q^g for such a J (GeometricEffectiveRepresentative), and for such a
// J that class has degree zero (curve_degree.PointProductInvertible,
// curve_degree.QuotientClassInPicZero); at every invertible J the equation
// in classes clears to the equation of the two products
// (curve_degree.PointClassQuotientsCleared).
var EffectiveCosetEquality = effectiveCosetEqualityThm{family.Add(registry.ProofEntry{
	Name: "EffectiveCosetEquality",
	Key:  "prop_61d72ebb8c12f6da",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀P Q D:prod(set(A), set(A)). " +
			"∀C:set(prod(set(A), set(A))). " +
			"∀n:num.",
		Hypotheses: []string{
			"«geometricInvertible»(P)",
			"«geometricClosedPoint»(Q)",
			"«geometricInvertible»(D)",
			"C = «geometricClass»(«geometricTwist»(«basePower», D))",
		},
		Conclusion: "«classInCoset»(P) ⇔ " +
			"∃l:list(prod(set(A), set(A))). " +
			"    list_length(l) = «geometricGenus» ∧ " +
			"    (∀p:prod(set(A), set(A)). list_member(p, l) ⇒ «geometricClosedPoint»(p)) ∧ " +
			"    «geometricClass»(«geometricPairProduct»(Q, " +
			"            «geometricPairProduct»(D, " +
			"                monoid_pow(«geometricPairProduct», " +
			"                    «geometricStructurePair», " +
			"                    «geometricPointProduct»(l), " +
			"                    n)))) = " +
			"    «geometricClass»(«geometricPairProduct»(P, " +
			"            «geometricPairProduct»(«basePower», " +
			"                monoid_pow(«geometricPairProduct», «geometricStructurePair», «basePower», n))))",
	}, func(
		a *Argument,
		x Fact,
		P, Q, D *Expr[Prod[Set[A], Set[A]]],
		pInvertible, qClosed, dInvertible Fact,
		C *Expr[Set[Prod[Set[A], Set[A]]]],
		cClass Fact,
		n *Expr[Nat],
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		t := curveX.Coordinate
		type pair = Prod[Set[A], Set[A]]
		data := readGeometricCurve(a, x)
		F := data.field
		kG, S0, S1, U := data.constants, data.chart0, data.chart1, data.overlap
		g := a.TermAs[Nat]("«geometricGenus»")
		W := a.TermAs[pair]("«basePower»")
		regular := data.regularPoints(a).regular
		point := a.Have(
			"Q is invertible, of degree −1",
			"«geometricInvertible»(Q) ∧ «geometricDegree»(Q) = -&1",
			By(
				regular,
				qClosed,
				data.line,
				data.ring,
				curve_degree.RegularPointDegree.Read(F).At(kG, S0, S1, U, t, Q)))
		powerDegree := a.Simplified(
			curve_degree.PairPowerDegree.Read(F).AsFact().At(kG, S0, S1, U, t, Q, g),
			data.inGeometricRing...)
		power := a.Have(
			"Q^g is invertible, of g times the degree −1 of Q",
			"«geometricInvertible»(«basePower») ∧ «geometricDegree»(«basePower») = -&«geometricGenus»",
			ByArith(point, data.line, powerDegree))
		cleared := a.Have(
			"at an invertible J, P − Q is C times the n-th power of the class "+
				"of J⁻¹ · Q^g iff Q · (D · Jⁿ) and P · (Q^g · (Q^g)ⁿ) have one class",
			Statement{
				Binders:    "∀J:prod(set(A), set(A)).",
				Hypotheses: []string{"«geometricInvertible»(J)"},
				Conclusion: "curve_point_class(«geometricRing», «geometricChart0», «geometricChart1», Q, P) = " +
					"«geometricPicZero».mul(C, " +
					"    monoid_pow(«geometricPicZero».mul, " +
					"        «geometricPicZero».one, " +
					"        «geometricClass»(«geometricTwist»(«basePower», J)), " +
					"        n)) ⇔ " +
					"«geometricClass»(«geometricPairProduct»(Q, " +
					"        «geometricPairProduct»(D, " +
					"            monoid_pow(«geometricPairProduct», «geometricStructurePair», J, n)))) = " +
					"«geometricClass»(«geometricPairProduct»(P, " +
					"        «geometricPairProduct»(«basePower», " +
					"            monoid_pow(«geometricPairProduct», «geometricStructurePair», «basePower», n))))",
			},
			Derive(func(b *Argument) {
				J := b.FixAs[pair]("J")
				invertible := b.Assume()
				quotients := b.Simplified(
					curve_degree.PointClassQuotientsCleared.Read(F).At(kG, S0, S1, U, t, P, Q, D, J, W, n),
					data.inGeometricRing...)
				b.Show(
					"C is the class of the twist of Q^g by D, and the equation of classes clears",
					By(cClass, pInvertible, point, power, dInvertible, invertible, data.line, quotients))
			}))
		a.Iff()
		a.Forward(
			"a class Z of degree zero is the class of J⁻¹ · Q^g for the product J of g closed points",
			func(b *Argument, coset Fact) {
				Z, inCoset := b.UnpackAs[Set[pair]](coset, "Z")
				parts := b.Conjuncts(
					inCoset,
					"Z is a class of degree zero",
					"the class of P − Q is C times Zⁿ")
				degreeZero, cosetEquation := parts[0], parts[1]
				l, word := b.UnpackAs[list.List[pair]](
					GroupPremises(
						qClosed,
						degreeZero,
						GeometricEffectiveRepresentative.Read(x).At(Q, Z)),
					"l")
				b.Take(l)
				b.Show(
					"the product of those points clears the equation",
					By(word, cosetEquation, cleared.At(b.TermAs[pair]("«geometricPointProduct»(l)"))))
			})
		a.Backward(
			"the product J of g closed points gives the class J⁻¹ · Q^g, of degree zero",
			func(b *Argument, effective Fact) {
				l, word := b.UnpackAs[list.List[pair]](effective, "l")
				parts := b.Conjuncts(
					word,
					"l has g entries",
					"they are closed points",
					"and their product clears the equation")
				length, closedPoints, clears := parts[0], parts[1], parts[2]
				J := b.TermAs[pair]("«geometricPointProduct»(l)")
				identity := b.TermAs[Fun[pair, pair]]("λp:prod(set(A), set(A)). p")
				pointProduct := b.Simplified(
					curve_degree.PointProductInvertible.Read(F).AsFact().At(kG, S0, S1, U, t, identity, l),
					data.inGeometricRing...)
				product := b.Have(
					"the lemma reads the product of the images f(p) along l; at f the "+
						"identity, the points of l have an invertible product of degree −g",
					"«geometricInvertible»(«geometricPointProduct»(l)) ∧ "+
						"«geometricDegree»(«geometricPointProduct»(l)) = -&«geometricGenus»",
					By(length, closedPoints, regular, data.line, list.MapId, pointProduct))
				class := b.TermAs[Set[pair]](
					"«geometricClass»(«geometricTwist»(«basePower», «geometricPointProduct»(l)))")
				quotientClass := b.Simplified(
					curve_degree.QuotientClassInPicZero.Read(F).At(kG, S0, S1, U, t, J, W),
					data.inGeometricRing...)
				b.Take(class)
				b.Show(
					"it lies in Pic⁰, J and Q^g being of one degree, and it clears the equation",
					By(product, power, data.line, quotientClass, clears, cleared.At(J)))
			})
	}),
	Reading: "The class of P minus Q is curve_point_class at the pair of Q: the class " +
		"of the pair of P inverted times the pair of Q, the pair of a closed point being " +
		"its ideal. Clearing the inverses puts Q on the side of D and P on the side of Q^g.",
})}

// EffectiveCosetComparisonWords — for a class C of degree zero, one effective
// divisor d and two fixed words u, v of slots decide at every closed point P
// whether the class of P − Q lies in C times the n-th powers: exactly when
// some labeling of the slots by closed points, naming P, Q and d, gives the
// products along u and along v one class. C is the class of d⁻¹ · Q^g
// (GeometricEffectiveRepresentative), so by EffectiveCosetEquality P lies in
// the coset exactly when some g closed points w give the lists Q wⁿ d and
// P (Q^g)ⁿ Q^g products of one class. ComparisonWordWitnesses turns
// that ∃w into an ∃Γ: «labels» fixes slot 0 at P, slot 1 at Q and the last g
// slots at d, and leaves slots 2 to 1 + g free to carry the moving divisor w.
var EffectiveCosetComparisonWords = effectiveCosetComparisonWordsThm{family.Add(registry.ProofEntry{
	Name: "EffectiveCosetComparisonWords",
	Key:  "prop_2b73263334d4cc36",
	Build: family.Sections(Statement{Abbrev: Abbrev{
		{Name: "invertiblePairs", Text: "{P:prod(set(A), set(A)) | «geometricInvertible»(P)}"},
		{Name: "pow", Text: "λz:prod(set(A), set(A)). λm:num. " +
			"    monoid_pow(«geometricPairProduct», «geometricStructurePair», z, m)"},
		{Name: "rep", Text: "λw:list(prod(set(A), set(A))). λm:num. " +
			"    monoid_pow(list_append, nil⟨A:prod(set(A), set(A))⟩, w, m)"},
		{Name: "baseCopies", Text: "«rep»(cons(Q, nil⟨A:prod(set(A), set(A))⟩), «geometricGenus»)"},
		{Name: "left", Text: "λw:list(prod(set(A), set(A))). λd:list(prod(set(A), set(A))). " +
			"    cons(Q, list_append(«rep»(w, n), d))"},
		{Name: "right", Text: "λP:prod(set(A), set(A)). " +
			"    cons(P, list_append(«rep»(«baseCopies», n), «baseCopies»))"},
		{Name: "sameClass", Text: "λu:list(prod(set(A), set(A))). λv:list(prod(set(A), set(A))). " +
			"    «geometricClass»(«geometricPointProduct»(u)) = «geometricClass»(«geometricPointProduct»(v))"},
		{Name: "clearedEquation", Text: "λP:prod(set(A), set(A)). " +
			"λd:list(prod(set(A), set(A))). " +
			"λw:list(prod(set(A), set(A))). " +
			"    «geometricClass»(«geometricPairProduct»(Q, " +
			"            «geometricPairProduct»(«geometricPointProduct»(d), " +
			"                «pow»(«geometricPointProduct»(w), n)))) = " +
			"    «geometricClass»( " +
			"        «geometricPairProduct»(P, «geometricPairProduct»(«basePower», «pow»(«basePower», n))))"},
	}, Binders: "∀X:geometric_curve_on(A). " +
		"∀Q:prod(set(A), set(A)). " +
		"∀C:set(prod(set(A), set(A))). " +
		"∀n:num.",
		Hypotheses: []string{
			"«geometricClosedPoint»(Q)",
			"C ∈ «geometricPicZero».carrier",
		},
		Conclusion: "∃d:list(prod(set(A), set(A))). ∃u v:list(num). " +
			"    «word»(d) ∧ " +
			"    (∀z:num. list_member(z, u) ∨ list_member(z, v) ⇒ z ∈ «slots») ∧ " +
			"    list_length(u) = suc(«geometricGenus» + «geometricGenus» * n) ∧ " +
			"    list_length(v) = suc(«geometricGenus» + «geometricGenus» * n) ∧ " +
			"    (∀P:prod(set(A), set(A)). " +
			"        «geometricClosedPoint»(P) ⇒ " +
			"        («classInCoset»(P) ⇔ " +
			"            ∃Γ:(num → prod(set(A), set(A))). " +
			"                «labels»(P, d, Γ) ∧ " +
			"                «geometricClass»(«labelProduct»(Γ, u)) = «geometricClass»(«labelProduct»(Γ, v))))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		comparisonWords := comparisonWordProductsProof(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			x Fact,
			Q *Expr[Prod[Set[A], Set[A]]],
			C *Expr[Set[Prod[Set[A], Set[A]]]],
			n *Expr[Nat],
			qClosed, cDegreeZero Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			t := curveX.Coordinate
			closed, sub, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
			type pt = Prod[Set[A], Set[A]]
			type word = list.List[pt]
			type tags = list.List[Nat]
			R := a.TermAs[RingOps[A]]("«geometricRing»")
			kbar := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
			C0 := a.TermAs[Set[A]]("«geometricChart0»")
			C1 := a.TermAs[Set[A]]("«geometricChart1»")
			C01 := a.TermAs[Set[A]]("«geometricOverlap»")
			pts := a.TermAs[Set[pt]]("«geometricClosedPoints»")
			invertibles := a.TermAs[Set[pt]]("«invertiblePairs»")
			op := a.TermAs[Fun[pt, Fun[pt, pt]]]("«geometricPairProduct»")
			unit := a.TermAs[pt]("«geometricStructurePair»")
			g := a.TermAs[Nat]("«geometricGenus»")
			data := readGeometricCurve(a, x)
			f := data.field
			monoid := a.Have(
				"invertible pairs form a commutative monoid",
				"comm_monoid_on(«invertiblePairs», «geometricPairProduct», «geometricStructurePair»)",
				Simp(Rev(data.ring)),
				By(
					f,
					data.ring,
					data.overlapInField,
					data.biaffine,
					ilp.InvertiblePairsCommMonoid.Read(f).At(C0, C1, C01, t)))
			points := data.regularPoints(a)
			invertible := a.Have(
				"the two chart ideals of a closed point form an invertible pair",
				"∀P:prod(set(A), set(A)). «geometricClosedPoint»(P) ⇒ «geometricInvertible»(P)",
				Derive(func(b *Argument) {
					P := b.FixAs[pt]("P")
					point := b.Assume()
					regular := b.Have(
						"geometric smoothness makes the point regular",
						"biaffine_regular_point(«geometricRing», "+
							"    algebraic_elements(X.ambient, X.constants), "+
							"    «geometricChart0», "+
							"    «geometricChart1», "+
							"    «geometricOverlap», "+
							"    P)",
						By(point, points.regular.At(P)))
					b.Show(
						"regularity includes invertibility of the point pair",
						By(regular, lt.BiaffineRegularPointDef.At(R, kbar, C0, C1, C01, P)))
				}))
			subset := a.Have(
				"every closed point belongs to the monoid of invertible pairs",
				"«geometricClosedPoints» ⊆ «invertiblePairs»",
				BySets(invertible))
			qInPoints := a.Have(
				"the basepoint is in the point set",
				"Q ∈ «geometricClosedPoints»",
				BySets(qClosed))
			divisor, repr := a.ObtainAs[word](
				"take a fixed effective divisor representing the given class",
				"∃d:list(prod(set(A), set(A))). "+
					"    «word»(d) ∧ "+
					"    «geometricInvertible»(«geometricPointProduct»(d)) ∧ "+
					"    C = «geometricClass»(«geometricTwist»(«basePower», «geometricPointProduct»(d)))",
				BySets(
					closed,
					sub,
					smooth,
					qClosed,
					cDegreeZero,
					GeometricEffectiveRepresentative.Read(x).At(Q, C)),
				Named("d"))
			D := a.TermAs[pt]("«geometricPointProduct»(d)")
			u, v, labels := a.Unpack2As[tags, tags](
				GroupPremises(
					qInPoints,
					repr,
					ComparisonWordWitnesses.At(a.TermAs[smooth_curve.CurveModel[A]]("X"), n, Q, divisor)),
				"u",
				"v")
			rows := a.Conjuncts(
				labels,
				"all comparison labels are slots",
				"the left word has the prescribed length",
				"the right word has that length",
				"the labels encode every admissible moving divisor")
			inSlots, leftLength, rightLength, encoding := rows[0], rows[1], rows[2], rows[3]
			sameClass := a.TermAs[Fun[word, Fun[word, Bool]]]("«sameClass»")
			main := a.Have(
				"the coset test is the labeled comparison",
				Statement{
					Binders: "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"«geometricClosedPoint»(P)",
					},
					Conclusion: "«classInCoset»(P) ⇔ " +
						"∃Γ:(num → prod(set(A), set(A))). " +
						"    «labels»(P, d, Γ) ∧ " +
						"    «geometricClass»(«labelProduct»(Γ, u)) = «geometricClass»(«labelProduct»(Γ, v))",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[pt]("P")
					point := b.Assume()
					pInPoints := b.Have(
						"the free point belongs to the point set",
						"P ∈ «geometricClosedPoints»",
						BySets(point))
					criterion := b.Have(
						"clear the class of the unknown effective representative",
						"«classInCoset»(P) ⇔ ∃w:list(prod(set(A), set(A))). «word»(w) ∧ «clearedEquation»(P, d, w)",
						By(
							closed,
							sub,
							smooth,
							qClosed,
							point,
							invertible.At(P),
							repr,
							EffectiveCosetEquality.Read(x).At(P, Q, D, C, n)))
					folds := b.Have(
						"the two repeated comparison words have the required products",
						Statement{
							Binders: "∀w:list(prod(set(A), set(A))).",
							Hypotheses: []string{
								"«word»(w)",
							},
							Conclusion: "«clearedEquation»(P, d, w) ⇔ «sameClass»(«left»(w, d), «right»(P))",
						},
						Derive(func(c *Argument) {
							w := c.FixAs[word]("w")
							moving := c.Assume()
							products := c.Have(
								"compute both products in the commutative monoid",
								"«geometricPointProduct»(«left»(w, d)) = "+
									"«geometricPairProduct»(Q, "+
									"    «geometricPairProduct»(«geometricPointProduct»(d), «pow»(«geometricPointProduct»(w), n))) ∧ "+
									"«geometricPointProduct»(«right»(P)) = "+
									"«geometricPairProduct»(P, «geometricPairProduct»(«basePower», «pow»(«basePower», n)))",
								By(
									monoid,
									subset,
									pInPoints,
									qInPoints,
									moving,
									repr,
									At(
										ctx.AtTypeVars(comparisonWords, TypeBinder.BindA[pt]()),
										invertibles,
										pts,
										op,
										unit,
										P,
										Q,
										divisor,
										w,
										g,
										n)))
							c.Show(
								"substitute both equalities in the comparison of classes",
								By(products))
						}))
					existsWords := b.Have(
						"the coset condition selects comparison words with equal classes",
						"«classInCoset»(P) ⇔ "+
							"∃w:list(prod(set(A), set(A))). «word»(w) ∧ «sameClass»(«left»(w, d), «right»(P))",
						Derive(func(c *Argument) {
							c.Iff()
							c.Forward(
								"read a moving divisor from the effective criterion",
								func(d *Argument, in Fact) {
									w, cleared := d.ObtainAs[word](
										"select the divisor satisfying the cleared equation",
										"∃w:list(prod(set(A), set(A))). «word»(w) ∧ «clearedEquation»(P, d, w)",
										By(in, criterion),
										Named("w"))
									d.Take(w)
									d.Show(
										"the same divisor passes the word test",
										By(cleared, folds.At(w)))
								})
							c.Backward(
								"the tested word supplies an effective divisor",
								func(d *Argument, in Fact) {
									w, passes := d.UnpackAs[word](in, "w")
									witnessed := d.Have(
										"this word satisfies the cleared equation",
										"∃x:list(prod(set(A), set(A))). «word»(x) ∧ «clearedEquation»(P, d, x)",
										Witness(w),
										By(passes, folds.At(w)))
									d.Show(
										"return to the degree-zero coset",
										By(witnessed, criterion))
								})
						}))
					b.Show(
						"labeling both words tests the coset: the product along "+
							"a word of labels is the product of the labeled list",
						By(pInPoints, existsWords, encoding.At(P, sameClass)))
				}))
			a.Take(divisor)
			a.Take(u)
			a.Take(v)
			a.Show(
				"the fixed representative and label words work for all closed points",
				By(repr, inSlots, leftLength, rightLength, main))
		})
	}),
})}

// comparisonWordProductsProof — the two comparison words of
// EffectiveCosetComparisonWords, each list.CommMonoidFoldConsRepeatAppend at
// its instance; the g copies of q fold to q^g (list.CommMonoidFoldRepeat).
func comparisonWordProductsProof(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀S T:set(A). ∀op:(A → A → A). ∀e p q:A. ∀l b:list(A). ∀g n:num.",
		Hypotheses: []string{
			"comm_monoid_on(S, op, e)",
			"T ⊆ S",
			"p ∈ T",
			"q ∈ T",
			"∀y:A. list_member(y, l) ⇒ y ∈ T",
			"∀y:A. list_member(y, b) ⇒ y ∈ T",
			"list_length(l) = g",
			"list_length(b) = g",
		},
		Conclusion: "(∀y:A. " +
			"    list_member(y, cons(q, list_append(monoid_pow(list_append, nil, b, n), l))) ⇒ y ∈ T) ∧ " +
			"(∀y:A. " +
			"    list_member(y, " +
			"        cons(p, " +
			"            list_append( " +
			"                monoid_pow(list_append, nil, monoid_pow(list_append, nil, cons(q, nil), g), n), " +
			"                monoid_pow(list_append, nil, cons(q, nil), g)))) ⇒ " +
			"    y ∈ T) ∧ " +
			"list_length(cons(q, list_append(monoid_pow(list_append, nil, b, n), l))) = suc(g + g * n) ∧ " +
			"list_length(cons(p, " +
			"        list_append( " +
			"            monoid_pow(list_append, nil, monoid_pow(list_append, nil, cons(q, nil), g), n), " +
			"            monoid_pow(list_append, nil, cons(q, nil), g)))) = " +
			"suc(g + g * n) ∧ " +
			"list_monoid_product(op, e, cons(q, list_append(monoid_pow(list_append, nil, b, n), l))) = " +
			"op(q, op(list_monoid_product(op, e, l), monoid_pow(op, e, list_monoid_product(op, e, b), n))) ∧ " +
			"list_monoid_product(op, " +
			"    e, " +
			"    cons(p, " +
			"        list_append( " +
			"            monoid_pow(list_append, nil, monoid_pow(list_append, nil, cons(q, nil), g), n), " +
			"            monoid_pow(list_append, nil, cons(q, nil), g)))) = " +
			"op(p, op(monoid_pow(op, e, q, g), monoid_pow(op, e, monoid_pow(op, e, q, g), n)))",
	},
		func(
			a *Argument,
			S, T *Expr[Set[A]],
			op *Arrow2[A, A, A],
			e, p, q *Expr[A],
			l, b *Expr[list.List[A]],
			g, n *Expr[Nat],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"S is a commutative monoid under op, with unit e",
				"T lies in S",
				"p lies in T",
				"q lies in T",
				"the members of l lie in T",
				"the members of b lie in T",
				"l has length g",
				"b has length g")
			monoid, tInS, qInT := h[0], h[1], h[3]
			single := a.TermAs[list.List[A]]("cons(q, nil)")
			copies := a.TermAs[list.List[A]]("monoid_pow(list_append, nil, cons(q, nil), g)")
			qInS := a.Have(
				"q lies in S",
				"q ∈ S",
				BySets(tInS, qInT))
			one := a.Have(
				"the one-member list of q has its member in T, length 1, and product q",
				"(∀y:A. list_member(y, cons(q, nil)) ⇒ y ∈ T) ∧ "+
					"list_length(cons(q, nil)) = 1 ∧ "+
					"list_monoid_product(op, e, cons(q, nil)) = q",
				Simp(
					Fwd(list.ListMemberDef),
					Fwd(list.ListLengthDef),
					Fwd(list.ListMonoidProductDef),
					Fwd(list.ListFoldDef)),
				ByArith(qInT, qInS, At(comm_monoid.LeftIdentityOn.Read(monoid), q)))
			power := a.Have(
				"g copies of q have their members in T, length g, and product q^g",
				"(∀y:A. list_member(y, monoid_pow(list_append, nil, cons(q, nil), g)) ⇒ y ∈ T) ∧ "+
					"list_length(monoid_pow(list_append, nil, cons(q, nil), g)) = g ∧ "+
					"list_monoid_product(op, e, monoid_pow(list_append, nil, cons(q, nil), g)) = "+
					"monoid_pow(op, e, q, g)",
				ByArith(one, monoid, tInS, list.CommMonoidFoldRepeat.At(S, op, e, T, single, g)))
			a.Show(
				"q before bⁿ and l, and p before the n-fold repetition of the g copies and g more",
				By(
					given,
					one,
					power,
					list.CommMonoidFoldConsRepeatAppend.At(S, op, e, T, q, l, b, n),
					list.CommMonoidFoldConsRepeatAppend.At(S, op, e, T, p, copies, copies, n)))
		})
}
