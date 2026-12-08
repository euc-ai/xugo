// effective_representatives.go — every class of degree zero of the geometric
// curve is the class of J⁻¹ · Q^g for a product J of g closed points: a proper
// integral pair divides by a closed point, an integral pair of degree −n is a
// product of n closed points, and the representative of degree −g follows.

package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/closed_divisor"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricIntegralPointFactor divides a proper integral invertible pair by a
// closed point, increasing its degree by one.
var GeometricIntegralPointFactor = geometricIntegralPointFactorThm{family.Add(registry.ProofEntry{
	Name: "GeometricIntegralPointFactor", Key: "prop_3efdb16cc2c4aab",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀W:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«integral»(W)",
			"W ≠ «geometricStructurePair»",
		},
		Conclusion: "∃P N:prod(set(A), set(A)). " +
			"    «geometricClosedPoint»(P) ∧ " +
			"    «integral»(N) ∧ " +
			"    «geometricDegree»(N) = «geometricDegree»(W)+int_of_num(1) ∧ " +
			"    «geometricPairProduct»(N, P) = W",
		Abbrev: Abbrev{
			{Name: "integral", Text: "λJ:prod(set(A), set(A)). " +
				"    «geometricInvertible»(J) ∧ fst(J) ⊆ «geometricChart0» ∧ snd(J) ⊆ «geometricChart1»"},
		},
	}, func(
		a *Argument,
		x Fact,
		W *Expr[Prod[Set[A], Set[A]]],
		given Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		t := curveX.Coordinate
		h := a.Conjuncts(
			given,
			"the ideal pair is invertible",
			"the first ideal is integral",
			"the second ideal is integral",
			"the ideal pair is proper")
		invertibleW, firstIntegral, secondIntegral, proper := h[0], h[1], h[2], h[3]
		data := readGeometricCurve(a, x)
		F := data.field
		kG, S0, S1, U := data.constants, data.chart0, data.chart1, data.overlap
		dedekind := GroupPremises(GeometricDedekindCharts.Read(x))
		P, under := a.ObtainAs[Prod[Set[A], Set[A]]](
			"a proper integral pair lies under a closed point",
			"∃P:prod(set(A), set(A)). «geometricClosedPoint»(P) ∧ fst(W) ⊆ fst(P) ∧ snd(W) ⊆ snd(P)",
			By(
				invertibleW,
				firstIntegral,
				secondIntegral,
				proper,
				dedekind,
				a.Simplified(
					closed_divisor.ProperPairBelowPoint.Read(F).At(kG, S0, S1, U, t, W),
					data.inGeometricRing...)),
			Named("P"))
		quotient := a.TermAs[Prod[Set[A], Set[A]]](
			"«geometricPairProduct»(W, " +
				"    lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P))")
		inverse := a.TermAs[Prod[Set[A], Set[A]]](
			"lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P)")
		divided := a.Have(
			"W over P is integral, and times P it is W",
			"«integral»(«geometricPairProduct»(W, "+
				"        lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P))) ∧ "+
				"«geometricPairProduct»(«geometricPairProduct»(W, "+
				"        lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P)), "+
				"    P) = "+
				"W",
			By(
				invertibleW,
				firstIntegral,
				secondIntegral,
				under,
				dedekind,
				a.Simplified(
					closed_divisor.PairDivideByPoint.Read(F).At(kG, S0, S1, U, t, W, P),
					data.inGeometricRing...)))
		regular := data.regularPoints(a).regular
		inverseDegree := a.Have(
			"P is a regular point, so P⁻¹ is invertible of degree one",
			"«geometricInvertible»( "+
				"    lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P)) ∧ "+
				"«geometricDegree»( "+
				"    lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P)) = "+
				"&1",
			By(
				under,
				regular.At(P),
				data.line,
				data.ring,
				curve_degree.RegularPointDegree.Read(F).At(kG, S0, S1, U, t, P)))
		added := a.Have(
			"the degree adds over the product of W and P⁻¹",
			"«geometricDegree»(«geometricPairProduct»(W, "+
				"        lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P))) = "+
				"«geometricDegree»(W) + "+
				"«geometricDegree»(lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P))",
			By(
				invertibleW,
				inverseDegree,
				data.line,
				data.ring,
				curve_degree.DegreeAdditive.Read(F).At(kG, S0, S1, U, t, W, inverse)))
		higher := a.Have(
			"so W over P is one degree above W",
			"«geometricDegree»(«geometricPairProduct»(W, "+
				"        lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P))) = "+
				"«geometricDegree»(W) + int_of_num(1)",
			ByArith(added, inverseDegree))
		a.Take(P)
		a.Take(quotient)
		a.Show(
			"the point and the quotient by it",
			By(under, divided, higher))
	}),
})}

// geometricPointProductProof factors an integral invertible pair of degree −n
// on the geometric curve as a product of n closed points. The only integral
// pair of degree 0 is the structure pair: one sends its charts into the
// structure pair's, and two invertible pairs of one degree so related differ
// by that scalar (curve_degree.EqualDegreeScale). An integral pair of negative
// degree is a closed point times an integral pair one degree up
// (GeometricIntegralPointFactor). The factorization descends along the degree
// (list.GradedFoldFactorization).
func geometricPointProductProof(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n:num. ∀W:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«geometricInvertible»(W)",
			"fst(W) ⊆ «geometricChart0»",
			"snd(W) ⊆ «geometricChart1»",
			"«geometricDegree»(W) = -n",
		},
		Conclusion: "∃l:list(prod(set(A), set(A))). " +
			"    list_length(l) = n ∧ " +
			"    (∀p:prod(set(A), set(A)). list_member(p, l) ⇒ «geometricClosedPoint»(p)) ∧ " +
			"    «geometricPointProduct»(l) = W",
	},
		func(
			a *Argument,
			x Fact,
			n *Expr[Nat],
			W *Expr[Prod[Set[A], Set[A]]],
			given Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			t := curveX.Coordinate
			type pair = Prod[Set[A], Set[A]]
			data := readGeometricCurve(a, x)
			F := data.field
			kG, S0, S1, U := data.constants, data.chart0, data.chart1, data.overlap
			O := a.TermAs[pair]("«geometricStructurePair»")
			structure := a.Have(
				"the structure pair is invertible, of degree zero",
				"«geometricInvertible»(«geometricStructurePair») ∧ "+
					"«geometricDegree»(«geometricStructurePair») = &0",
				By(
					data.line,
					data.ring,
					algebraic_curve.CurveLatticeData.Read(F).At(kG, S0, S1, U, t),
					curve_degree.DegreeStructure.Read(F).At(kG, S0, S1, U)))
			monoid := a.Have(
				"the geometric field multiplies as M does, a commutative monoid with M's one",
				"comm_monoid_on(«geometricField», X.ambient.mul, X.ambient.one)",
				By(data.operations, comm_ring.MulMonoidOn.Read(field.RingOn.Read(F))))
			one := a.Have(
				"one is a nonzero element of the geometric field",
				"X.ambient.one ∈ «geometricField» ∧ X.ambient.one ≠ X.ambient.zero",
				By(data.operations, comm_monoid.IdentityIn.Read(monoid), field.OneNotZeroOn.Read(F)))
			bottom := a.Have(
				"an integral pair of degree zero is the structure pair",
				Statement{
					Binders: "∀Z:prod(set(A), set(A)).",
					Hypotheses: []string{
						"«geometricInvertible»(Z)",
						"fst(Z) ⊆ «geometricChart0»",
						"snd(Z) ⊆ «geometricChart1»",
						"«geometricDegree»(Z) = -&0",
					},
					Conclusion: "Z = «geometricStructurePair»",
				},
				Derive(func(b *Argument) {
					Z := b.FixAs[pair]("Z")
					integral := b.Assume()
					inField := b.Have(
						"its charts lie in the geometric field",
						"fst(Z) ⊆ «geometricField» ∧ snd(Z) ⊆ «geometricField»",
						By(
							integral,
							data.ring,
							data.operations,
							invertible_lattice_pair.InvertibleChartsInField.Read(F).At(S0, S1, U, Z)))
					inside := b.Have(
						"one sends its charts into the charts of the structure pair",
						"(∀x:A. x ∈ fst(Z) ⇒ X.ambient.one * x ∈ fst(«geometricStructurePair»)) ∧ "+
							"(∀x:A. x ∈ snd(Z) ⇒ X.ambient.one * x ∈ snd(«geometricStructurePair»))",
						BySets(
							integral,
							inField,
							comm_monoid.LeftIdentityOn.Read(monoid),
							pairs.Fst.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Set[A]]()).At(S0, S1),
							pairs.Snd.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Set[A]]()).At(S0, S1)))
					equal := b.Have(
						"Z has the degree of the structure pair",
						"«geometricDegree»(Z) = «geometricDegree»(«geometricStructurePair»)",
						ByArith(integral, structure))
					scaling := b.Simplified(
						curve_degree.EqualDegreeScale.Read(F).AsFact().At(
							kG, S0, S1, U, t, Z, O, b.TermAs[A]("X.ambient.one")),
						data.inGeometricRing...)
					scaled := b.Have(
						"so the structure pair is Z scaled by one",
						"«geometricStructurePair» = lattice_pair_scale(X.ambient.mul, X.ambient.one, Z)",
						By(data.line, integral, structure, equal, one, inside, scaling))
					b.Show(
						"and scaling by one leaves Z as it is",
						By(scaled, inField, data.operations, invertible_lattice_pair.ScaleOne.Read(F).At(Z)))
				}))
			descent := a.Have(
				"an integral pair of degree −(j + 1) is a closed point times an integral pair of degree −j",
				Statement{
					Binders: "∀j:num. ∀x:prod(set(A), set(A)).",
					Hypotheses: []string{
						"«geometricInvertible»(x)",
						"fst(x) ⊆ «geometricChart0»",
						"snd(x) ⊆ «geometricChart1»",
						"«geometricDegree»(x) = -&suc(j)",
					},
					Conclusion: "∃p y:prod(set(A), set(A)). " +
						"    «geometricClosedPoint»(p) ∧ " +
						"    («geometricInvertible»(y) ∧ " +
						"        fst(y) ⊆ «geometricChart0» ∧ " +
						"        snd(y) ⊆ «geometricChart1» ∧ " +
						"        «geometricDegree»(y) = -&j) ∧ " +
						"    x = «geometricPairProduct»(y, p)",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					w := b.FixAs[pair]("x")
					integral := b.Assume()
					proper := b.Have(
						"a pair of negative degree is not the structure pair",
						"x ≠ «geometricStructurePair»",
						ByArith(structure, integral, int_embed.OfNumSuc.At(j)))
					p, y, factor := b.Unpack2(
						GroupPremises(
							integral,
							proper,
							GeometricIntegralPointFactor.Read(x).At(w)),
						"p",
						"y")
					raised := b.Have(
						"the remaining factor is one degree up, of degree −j",
						"«geometricDegree»(y) = -&j",
						ByArith(integral, factor, int_embed.OfNumSuc.At(j)))
					b.Take(p)
					b.Take(y)
					b.Show(
						"the closed point and the remaining integral factor",
						By(factor, raised))
				}))
			grade := a.TermAs[Fun[Nat, Fun[pair, Bool]]](
				"λj:num. λZ:prod(set(A), set(A)). " +
					"    «geometricInvertible»(Z) ∧ " +
					"    fst(Z) ⊆ «geometricChart0» ∧ " +
					"    snd(Z) ⊆ «geometricChart1» ∧ " +
					"    «geometricDegree»(Z) = -&j")
			points := a.TermAs[Set[pair]]("{P:prod(set(A), set(A)) | «geometricClosedPoint»(P)}")
			product := a.TermAs[Op[pair]]("«geometricPairProduct»")
			a.Show(
				"descending along the degree, W is the product of n closed points",
				By(bottom, descent, given, At(list.GradedFoldFactorization, grade, points, product, O, n, W)))
		})
}

// GeometricEffectiveRepresentative — every class of degree zero on the
// geometric curve is the class of the inverse of a product of genus many
// closed points times the genus-th power of a fixed closed point Q: the class
// is that of an invertible pair N of degree zero (InPicZero), N is J⁻¹ · Q^g up
// to class for an integral J of degree −g
// (curve_degree.DegreeZeroIntegralRepresentative), and J is a product of g
// closed points (geometricPointProductProof).
var GeometricEffectiveRepresentative = geometricEffectiveRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "GeometricEffectiveRepresentative",
	Key:  "prop_fa85c1e3aff1dc7d",
	Build: family.Sections(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀Q:prod(set(A), set(A)). ∀C:set(prod(set(A), set(A))).",
		Hypotheses: []string{
			"«geometricClosedPoint»(Q)",
			"C ∈ «geometricPicZero».carrier",
		},
		Conclusion: "∃l:list(prod(set(A), set(A))). " +
			"    list_length(l) = «geometricGenus» ∧ " +
			"    (∀p:prod(set(A), set(A)). list_member(p, l) ⇒ «geometricClosedPoint»(p)) ∧ " +
			"    «geometricInvertible»(«geometricPointProduct»(l)) ∧ " +
			"    fst(«geometricPointProduct»(l)) ⊆ «geometricChart0» ∧ " +
			"    snd(«geometricPointProduct»(l)) ⊆ «geometricChart1» ∧ " +
			"    «geometricDegree»(«geometricPointProduct»(l)) = -«geometricGenus» ∧ " +
			"    C = «geometricClass»(«geometricTwist»(«basePower», «geometricPointProduct»(l)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			pointFactorization := geometricPointProductProof(ctx)
			return ctx.Theorem(headline,
				func(
					a *Argument,
					x Fact,
					Q *Expr[Prod[Set[A], Set[A]]],
					point Fact,
					C *Expr[Set[Prod[Set[A], Set[A]]]],
					inPicZero Fact,
				) {
					curveX := smooth_curve.ReadGeometricCurve(a, x)
					t := curveX.Coordinate
					closed, sub, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
					type pair = Prod[Set[A], Set[A]]
					data := readGeometricCurve(a, x)
					F := data.field
					kG, S0, S1, U := data.constants, data.chart0, data.chart1, data.overlap
					closedPoints := data.regularPoints(a)
					regular := a.Have(
						"the base point Q is regular",
						"biaffine_regular_point(«geometricRing», "+
							"    algebraic_elements(X.ambient, X.constants), "+
							"    «geometricChart0», "+
							"    «geometricChart1», "+
							"    «geometricOverlap», "+
							"    Q)",
						By(point, closedPoints.regular.At(Q)))
					N, initial := a.ObtainAs[pair](
						"C is the class of an invertible pair N of degree zero",
						"∃N:prod(set(A), set(A)). "+
							"    «geometricInvertible»(N) ∧ «geometricDegree»(N) = &0 ∧ C = «geometricClass»(N)",
						By(data.line, data.ring, inPicZero, curve_degree.InPicZero.Read(F).At(kG, S0, S1, U, t, C)),
						Named("N"))
					J, ideal := a.ObtainAs[pair](
						"N has the class of the twist of Q^g by J for an integral pair J of degree −g",
						"∃J:prod(set(A), set(A)). "+
							"    «geometricInvertible»(J) ∧ "+
							"    fst(J) ⊆ «geometricChart0» ∧ "+
							"    snd(J) ⊆ «geometricChart1» ∧ "+
							"    «geometricDegree»(J) = -«geometricGenus» ∧ "+
							"    «geometricClass»(N) = «geometricClass»(«geometricTwist»(«basePower», J))",
						By(
							data.line,
							data.ring,
							regular,
							initial,
							curve_degree.DegreeZeroIntegralRepresentative.Read(F).At(kG, S0, S1, U, t, Q, N)),
						Named("J"))
					genus := a.TermAs[Nat]("«geometricGenus»")
					l, points := a.ObtainAs[list.List[pair]](
						"J is the product of genus many closed points",
						"∃l:list(prod(set(A), set(A))). "+
							"    list_length(l) = «geometricGenus» ∧ "+
							"    (∀p:prod(set(A), set(A)). list_member(p, l) ⇒ «geometricClosedPoint»(p)) ∧ "+
							"    «geometricPointProduct»(l) = J",
						By(closed, sub, smooth, ideal, Read(pointFactorization, x).At(genus, J)),
						Named("l"))
					a.Take(l)
					a.Show(
						"the closed points of l, whose product J represents C as the twist of Q^g by J",
						By(points, ideal, initial))
				})
		}),
})}
