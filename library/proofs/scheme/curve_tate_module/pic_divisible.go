package curve_tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// picDivPoint is a point of the geometric curve, a pair of subsets of the
// field; picDivisor an integer coefficient at each point.
type (
	picDivPoint = Prod[Set[A], Set[A]]
	picDivisor  = Fun[picDivPoint, Int]
)

// PointClassCofiniteCoset — for a prime ℓ other than the characteristic and a
// closed point Q of the geometric curve, the classes [P − Q] of all but
// finitely many closed points P lie in one coset of the ℓ-th powers, that of
// [R − Q] for a closed point R. The ℓ-th powers have finitely many cosets, the
// ℓ-torsion being finite, and the closed points are infinitely many, so some
// fibre of P ↦ [P − Q] modulo ℓ-th powers is infinite; the fibres are
// constructible, finite or cofinite, so that fibre is cofinite.
var PointClassCofiniteCoset = pointClassCofiniteCosetThm{family.Add(registry.ProofEntry{
	Name: "PointClassCofiniteCoset",
	Key:  "prop_7040d7cd84c94e60",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "pointClass", Text: "curve_point_class(«geometricRing», " +
				"    «geometricChart0», " +
				"    «geometricChart1»)"},
			{Name: "inCoset", Text: "λR:prod(set(A), set(A)). " +
				"λP:prod(set(A), set(A)). " +
				"∃Z:set(prod(set(A), set(A))). " +
				"    Z ∈ «geometricPicZero».carrier ∧ " +
				"    «pointClass»(Q, P) = " +
				"    «geometricPicZero».mul(«pointClass»(Q, R), " +
				"        monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Z, l))"},
			{Name: "regular", Text: "biaffine_regular_point(«geometricRing», " +
				"    algebraic_elements(X.ambient, X.constants), " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    «geometricOverlap»)"},
			{Name: "degreeZeroClasses", Text: "curve_pic_zero(«geometricRing», " +
				"    algebraic_elements(X.ambient, X.constants), " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    «geometricOverlap»)"},
			{Name: "ellPower", Text: "λG:group_ops(set(prod(set(A), set(A)))). λC:set(prod(set(A), set(A))). " +
				"    monoid_pow(G.mul, G.one, C, l)"},
			{Name: "powerTranslate", Text: "λG:group_ops(set(prod(set(A), set(A)))). " +
				"λC:set(prod(set(A), set(A))). " +
				"λY:set(prod(set(A), set(A))). " +
				"∃Z:set(prod(set(A), set(A))). " +
				"    Z ∈ G.carrier ∧ Y = G.mul(C, «ellPower»(G, Z))"},
			{Name: "fibre", Text: "λT:set(prod(set(A), set(A))). " +
				"λC:(prod(set(A), set(A)) → set(set(prod(set(A), set(A))))). " +
				"λR:prod(set(A), set(A)). " +
				"    {P:prod(set(A), set(A)) | P ∈ T ∧ C(P) = C(R)}"},
			{Name: "exceptional", Text: "λT:set(prod(set(A), set(A))). " +
				"λC:(prod(set(A), set(A)) → set(set(prod(set(A), set(A))))). " +
				"λR:prod(set(A), set(A)). " +
				"    {P:prod(set(A), set(A)) | P ∈ T ∧ C(P) ≠ C(R)}"},
		},
		Binders: "∀X:geometric_curve_on(A). ∀l:num. ∀Q:prod(set(A), set(A)).",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
			"«geometricClosedPoint»(Q)",
		},
		Conclusion: "∃R:prod(set(A), set(A)). " +
			"    «geometricClosedPoint»(R) ∧ " +
			"    finite({P:prod(set(A), set(A)) | «geometricClosedPoint»(P) ∧ ¬«inCoset»(R, P)})",
	}, func(
		a *Argument,
		x Fact,
		l *Expr[Nat],
		Q *Expr[picDivPoint],
		prime, coprime, qClosed Fact,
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
		closed, sub, curve := curveX.Closed, curveX.Subfield, curveX.Smooth
		G, gDef := a.LetAs[group.GroupOps[picardClass]]("G", "«geometricPicZero»")
		H, hDef := a.LetAs[Set[picardClass]]("H", "image(«ellPower»(G), G.carrier)")
		T, tDef := a.LetAs[Set[picDivPoint]]("T", "{P:prod(set(A), set(A)) | «geometricClosedPoint»(P)}")
		geometric := a.Conjuncts(
			GroupPremises(sub, curve, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
			"the geometric function field is a subfield of M",
			"a field under the operations of M",
			"its charts present a curve over the line",
			"its overlap lies in it",
			"and its charts are biaffine")
		fieldG, overLine := geometric[1], geometric[2]
		ringG := field.RestrictFieldRing.At(
			a.TermAs[FieldOps[A]]("X.ambient"), a.TermAs[Set[A]]("«geometricField»"))
		abelian := a.Have(
			"the geometric classes of degree zero form an abelian group",
			"abelian_group_on(G)",
			By(Normalized, gDef, closed, sub, curve, geometric_curve.GeometricPicZeroGroup.Read(x)))
		groupLaw := a.Have(
			"in particular a group",
			"group_on(G)",
			By(abelian, abelian_group.GroupOn.At(G)))
		torsion := a.Have(
			"each geometric class has finite order",
			Statement{
				Binders:    "∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"C ∈ G.carrier"},
				Conclusion: "∃n:num. 0 < n ∧ monoid_pow(G.mul, G.one, C, n) = G.one",
			},
			By(Normalized, gDef, closed, sub, curve, geometric_curve.GeometricPicZeroUnion.Read(x)))
		rank := a.Have(
			"the ℓ-torsion is finite and the Tate module has rank twice the genus",
			"finite(group_torsion(G, l)) ∧ "+
				"(∃e:(num → num → set(prod(set(A), set(A)))). "+
				"    indexed_module_basis(adic_integer_ring(l), tate_module(G, l), 2 * «genus», e))",
			By(Normalized, gDef, closed, sub, curve, prime, coprime, GeometricPicZeroTateRank.Read(x).At(l)))
		pointLaw := geometric_curve.GeometricPointsRegular.Read(x)
		infinite := a.Have(
			"the geometric curve has infinitely many closed points",
			"infinite(T)",
			By(tDef, closed, sub, curve, pointLaw, finite_set.InfiniteDef.At(T)))
		regular := a.Have(
			"the closed points are exactly the regular points",
			"∀P:prod(set(A), set(A)). P ∈ T ⇔ «regular»(P)",
			Derive(func(b *Argument) {
				b.FixAs[picDivPoint]("P")
				agrees := b.Have(
					"regularity is equivalent to being a closed point",
					"«geometricClosedPoint»(P) ⇔ «regular»(P)",
					By(closed, sub, curve, pointLaw))
				b.Show(
					"and P lies in T exactly when it is a closed point",
					Simp(Fwd(tDef)),
					BySets(agrees))
			}))
		member := a.Have(
			"a point lies in T exactly when it is a closed point",
			"∀P:prod(set(A), set(A)). P ∈ T ⇔ «geometricClosedPoint»(P)",
			Derive(func(b *Argument) {
				b.FixAs[picDivPoint]("P")
				b.Show(
					"T is the set of closed points",
					Simp(Fwd(tDef)),
					BySets())
			}))
		carrier := a.Have(
			"the geometric group has the classes of degree zero as "+
				"its carrier and the class of the structure pair as unit",
			"G.carrier = «degreeZeroClasses» ∧ "+
				"G.one = «geometricClass»((«geometricChart0», «geometricChart1»))",
			By(Normalized, gDef, curve_degree.CurvePicZeroGroupDef))
		base := a.Have(
			"Q lies in T",
			"Q ∈ T",
			By(qClosed, member.At(Q)))
		C, cDef := a.LetAs[Fun[picDivPoint, Set[picardClass]]](
			"C", "λP:prod(set(A), set(A)). left_coset(G.mul, «pointClass»(Q, P), H)")
		geomField := a.TermAs[FieldOps[A]]("restrict_field(X.ambient, «geometricField»)")
		ak, chart0, chart1, overlap :=
			a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
			a.TermAs[Set[A]]("«geometricChart0»"),
			a.TermAs[Set[A]]("«geometricChart1»"),
			a.TermAs[Set[A]]("«geometricOverlap»")
		points := a.Have(
			"the class of the difference of two closed points has degree zero",
			"∀P:prod(set(A), set(A)). P ∈ T ⇒ «pointClass»(Q, P) ∈ G.carrier",
			Derive(func(b *Argument) {
				P := b.FixAs[picDivPoint]("P")
				onCurve := b.Assume()
				b.Show(
					"P and Q are regular points of the geometric curve",
					By(
						base,
						onCurve,
						regular.At(P),
						regular.At(Q),
						overLine,
						fieldG,
						ringG,
						carrier,
						curve_degree.PointClassDegreeZero.At(geomField, ak, chart0, chart1, overlap, t, Q, P)))
			}))
		power := a.TermAs[Fun[picardClass, picardClass]]("«ellPower»(G)")
		powerMap := a.Have(
			"the ℓ-th power is a homomorphism",
			"group_homomorphism(G, G, «ellPower»(G))",
			By(abelian, group_homomorphism.PowerHomomorphism.Read(abelian).At(l)))
		powers := a.Have(
			"the ℓ-th powers form a subgroup",
			"subgroup(G, H)",
			By(hDef, powerMap, group_homomorphism.ImageSubgroup.Read(powerMap)))
		subset := a.Have(
			"the ℓ-th powers lie in the geometric group",
			"H ⊆ G.carrier",
			By(powers, group.SubgroupDef.At(G, H)))
		finiteIndex := a.Have(
			"the ℓ-th powers have finitely many cosets",
			"finite(left_cosets(G.mul, G.carrier, H))",
			By(Normalized, hDef, abelian, prime, torsion, rank, abelian_torsion.TorsionPowerIndex.At(G, l)))
		cosets := a.TermAs[Set[Set[picardClass]]]("left_cosets(G.mul, G.carrier, H)")
		values := a.Have(
			"each closed point determines a coset of the ℓ-th powers",
			"∀P:prod(set(A), set(A)). P ∈ T ⇒ C(P) ∈ left_cosets(G.mul, G.carrier, H)",
			Derive(func(b *Argument) {
				P := b.FixAs[picDivPoint]("P")
				onCurve := b.Assume()
				b.Show(
					"C(P) is the coset of the class of P − Q",
					Simp(Fwd(cDef)),
					By(
						groupLaw,
						subset,
						onCurve,
						points.At(P),
						quotient_group.LeftCosetInLeftCosets.At(G, H, b.TermAs[picardClass]("«pointClass»(Q, P)"))))
			}))
		valueSet := a.TermAs[Set[Set[picardClass]]]("image(C, T)")
		valuesInside := a.Have(
			"the values lie among the cosets",
			"image(C, T) ⊆ left_cosets(G.mul, G.carrier, H)",
			By(values, set_image.ImageSubsetIff.At(C, T, cosets)))
		finiteValues := a.Have(
			"so P ↦ C(P) takes finitely many values",
			"finite(image(C, T))",
			By(finiteIndex, valuesInside, finite_set.FiniteSubset.At(valueSet, cosets)))
		R, reference := a.ObtainAs[picDivPoint](
			"on the infinitely many closed points, some fibre is infinite: that of a closed point R",
			"∃R:prod(set(A), set(A)). R ∈ T ∧ infinite(«fibre»(T, C, R))",
			By(infinite, finiteValues, finite_set.FiniteImageInfinite.At(C, T)))
		rClass := a.TermAs[picardClass]("«pointClass»(Q, R)")
		rIn := a.Have(
			"the class of R − Q has degree zero",
			"«pointClass»(Q, R) ∈ «geometricPicZero».carrier",
			By(Normalized, gDef, reference, points.At(R)))
		alternative := a.Have(
			"the fibre of R, constructible, is finite or cofinite among the closed points",
			"finite({P:prod(set(A), set(A)) | «geometricClosedPoint»(P) ∧ «inCoset»(R, P)}) ∨ "+
				"finite({P:prod(set(A), set(A)) | «geometricClosedPoint»(P) ∧ ¬«inCoset»(R, P)})",
			By(
				closed,
				sub,
				curve,
				qClosed,
				rIn,
				geometric_curve.PointClassFibresConstructible.Read(x).At(Q, rClass, l),
				finite_set.FiniteOrCofiniteInDef.At(
					a.TermAs[Set[picDivPoint]]("{P:prod(set(A), set(A)) | «geometricClosedPoint»(P)}"),
					a.TermAs[Fun[picDivPoint, Bool]]("«inCoset»(R)"))))
		fibres := a.Have(
			"a closed point lies in the fibre of R exactly when its class is that of R − Q times an ℓ-th power",
			"∀P:prod(set(A), set(A)). P ∈ T ⇒ (C(P) = C(R) ⇔ «inCoset»(R, P))",
			Derive(func(b *Argument) {
				P := b.FixAs[picDivPoint]("P")
				onCurve := b.Assume()
				pClass := b.TermAs[picardClass]("«pointClass»(Q, P)")
				x := b.Have(
					"the class of R − Q is in the group",
					"«pointClass»(Q, R) ∈ G.carrier",
					By(reference, points.At(R)))
				y := b.Have(
					"so is the class of P − Q",
					"«pointClass»(Q, P) ∈ G.carrier",
					By(onCurve, points.At(P)))
				atP := b.Have(
					"the two cosets agree exactly when the class of P − Q is that of R − Q times an ℓ-th power",
					"left_coset(G.mul, «pointClass»(Q, P), H) = left_coset(G.mul, «pointClass»(Q, R), H) ⇔ "+
						"«powerTranslate»(G, «pointClass»(Q, R), «pointClass»(Q, P))",
					By(
						hDef,
						groupLaw,
						powers,
						x,
						y,
						quotient_group.LeftCosetImageEq.At(
							G,
							power,
							b.TermAs[Set[picardClass]]("G.carrier"),
							rClass,
							pClass)))
				representatives := b.Have(
					"C(P) and C(R) are those cosets",
					"C(P) = left_coset(G.mul, «pointClass»(Q, P), H) ∧ C(R) = left_coset(G.mul, «pointClass»(Q, R), H)",
					By(cDef))
				b.Show(
					"which is the coset condition in the group of geometric classes",
					By(Normalized, representatives, atP, gDef))
			}))
		descriptions := a.Have(
			"the fibre of R and the points outside it are cut out by the coset condition",
			"«fibre»(T, C, R) = {P:prod(set(A), set(A)) | «geometricClosedPoint»(P) ∧ «inCoset»(R, P)} ∧ "+
				"«exceptional»(T, C, R) = {P:prod(set(A), set(A)) | «geometricClosedPoint»(P) ∧ ¬«inCoset»(R, P)}",
			By(
				member,
				fibres,
				set_basic.SeparationWithin.At(
					T,
					a.TermAs[Fun[picDivPoint, Bool]]("«geometricClosedPoint»"),
					a.TermAs[Fun[picDivPoint, Bool]]("λP:prod(set(A), set(A)). C(P) = C(R)"),
					a.TermAs[Fun[picDivPoint, Bool]]("«inCoset»(R)"))))
		exceptions := a.Have(
			"the fibre of R being infinite, finitely many closed points lie outside it",
			"finite(«exceptional»(T, C, R))",
			By(
				reference,
				alternative,
				descriptions,
				finite_set.InfiniteDef.At(a.TermAs[Set[picDivPoint]]("«fibre»(T, C, R)"))))
		a.Take(R)
		a.Show(
			"R is a closed point, and the points outside its fibre are those outside the coset of [R − Q]",
			By(Normalized, gDef, reference, member.At(R), exceptions, descriptions))
	}),
})}

// PicZeroDivisibleFromCoset — on the geometric curve, let the classes [P − Q]
// of the closed points P outside a set E of closed points lie in the coset of
// [R − Q] modulo ℓ-th powers, and let each exceptional point P of E carry a
// nonzero function with a pole of order ℓn + 1 at P and order zero at the rest
// of E. Then every class of degree zero is an ℓ-th power. In the divisors of
// degree zero, those whose class is an ℓ-th power form a submodule N; it holds
// P − R for P outside E, and at a point P of E it holds ℓ(P − R) and the
// divisor of the function there. These relations generate the divisors of
// degree zero (int_lattice.DegreeZeroSubmodule), so N is all of them, and
// every class of degree zero is the class of such a divisor.
var PicZeroDivisibleFromCoset = picZeroDivisibleFromCosetThm{family.Add(registry.ProofEntry{
	Name: "PicZeroDivisibleFromCoset",
	Key:  "prop_fc0ace0365896bca",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "pointClass", Text: "curve_point_class(«geometricRing», " +
				"    «geometricChart0», " +
				"    «geometricChart1»)"},
			{Name: "inCoset", Text: "λR:prod(set(A), set(A)). " +
				"λP:prod(set(A), set(A)). " +
				"∃Z:set(prod(set(A), set(A))). " +
				"    Z ∈ «geometricPicZero».carrier ∧ " +
				"    «pointClass»(Q, P) = " +
				"    «geometricPicZero».mul(«pointClass»(Q, R), " +
				"        monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Z, l))"},
			{Name: "order", Text: "regular_point_order(«geometricRing», «geometricChart0», «geometricChart1»)"},
			{Name: "degreeZeroClasses", Text: "curve_pic_zero(«geometricRing», " +
				"    algebraic_elements(X.ambient, X.constants), " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    «geometricOverlap»)"},
			{Name: "ellPower", Text: "λG:group_ops(set(prod(set(A), set(A)))). λC:set(prod(set(A), set(A))). " +
				"    monoid_pow(G.mul, G.one, C, l)"},
			{Name: "divPair", Text: "curve_divisor_pair(«geometricRing», " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    «geometricOverlap»)"},
			{Name: "divClass", Text: "λD:(prod(set(A), set(A)) → int). «geometricClass»(«divPair»(D))"},
			{Name: "principal", Text: "λu:A. λP:prod(set(A), set(A)). " +
				"    COND(«geometricClosedPoint»(P), «order»(P, u), int_of_num(0))"},
			{Name: "delta", Text: "λP:prod(set(A), set(A)). λS:prod(set(A), set(A)). " +
				"    COND(S = P, int_of_num(1), int_of_num(0))"},
			{Name: "pointDifference", Text: "λP:prod(set(A), set(A)). " +
				"λQ:prod(set(A), set(A)). " +
				"λS:prod(set(A), set(A)). " +
				"    «delta»(P, S) - «delta»(Q, S)"},
		},
		Binders: "∀X:geometric_curve_on(A). " +
			"∀l:num. " +
			"∀Q R:prod(set(A), set(A)). " +
			"∀E:set(prod(set(A), set(A))). " +
			"∀C:set(prod(set(A), set(A))).",
		Hypotheses: []string{
			"«geometricClosedPoint»(Q)",
			"«geometricClosedPoint»(R)",
			"∀P:prod(set(A), set(A)). P ∈ E ⇒ «geometricClosedPoint»(P)",
			"∀P:prod(set(A), set(A)). «geometricClosedPoint»(P) ∧ P ∉ E ⇒ «inCoset»(R, P)",
			"∀P:prod(set(A), set(A)). " +
				"    P ∈ E ⇒ " +
				"    (∃n:num. ∃v:A. " +
				"        v ∈ «geometricField» ∧ " +
				"        v ≠ X.ambient.zero ∧ " +
				"        «order»(P, v) = -int_of_num(l * n + 1) ∧ " +
				"        (∀S:prod(set(A), set(A)). S ∈ E ∧ S ≠ P ⇒ «order»(S, v) = int_of_num(0)))",
			"C ∈ «geometricPicZero».carrier",
		},
		Conclusion: "∃Y:set(prod(set(A), set(A))). " +
			"    Y ∈ «geometricPicZero».carrier ∧ " +
			"    monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Y, l) = C",
	}, func(
		a *Argument,
		x Fact,
		l *Expr[Nat],
		Q, R *Expr[picDivPoint],
		E *Expr[Set[picDivPoint]],
		C *Expr[picardClass],
		qClosed, rClosed, exceptionsClosed, outside, poles, inG Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		closed, sub, curve := curveX.Closed, curveX.Subfield, curveX.Smooth
		G, gDef := a.LetAs[group.GroupOps[picardClass]]("G", "«geometricPicZero»")
		H, hDef := a.LetAs[Set[picardClass]]("H", "image(«ellPower»(G), G.carrier)")
		T, tDef := a.LetAs[Set[picDivPoint]]("T", "{P:prod(set(A), set(A)) | «geometricClosedPoint»(P)}")
		abelian := a.Have(
			"the geometric classes of degree zero form an abelian group",
			"abelian_group_on(G)",
			By(Normalized, gDef, closed, sub, curve, geometric_curve.GeometricPicZeroGroup.Read(x)))
		groupLaw := a.Have(
			"in particular a group",
			"group_on(G)",
			By(abelian, abelian_group.GroupOn.At(G)))
		member := a.Have(
			"a point lies in T exactly when it is a closed point",
			"∀P:prod(set(A), set(A)). P ∈ T ⇔ «geometricClosedPoint»(P)",
			Derive(func(b *Argument) {
				b.FixAs[picDivPoint]("P")
				b.Show(
					"T is the set of closed points",
					Simp(Fwd(tDef)),
					BySets())
			}))
		carrier := a.Have(
			"the geometric group has the classes of degree zero as "+
				"its carrier and the class of the structure pair as unit",
			"G.carrier = «degreeZeroClasses» ∧ "+
				"G.one = «geometricClass»((«geometricChart0», «geometricChart1»))",
			By(Normalized, gDef, curve_degree.CurvePicZeroGroupDef))
		power := a.TermAs[Fun[picardClass, picardClass]]("«ellPower»(G)")
		powerMap := a.Have(
			"the ℓ-th power is a homomorphism",
			"group_homomorphism(G, G, «ellPower»(G))",
			By(abelian, group_homomorphism.PowerHomomorphism.Read(abelian).At(l)))
		powers := a.Have(
			"the ℓ-th powers form a subgroup",
			"subgroup(G, H)",
			By(hDef, powerMap, group_homomorphism.ImageSubgroup.Read(powerMap)))

		// The divisors on T, those of degree zero V₀, the class map ψ on them, and
		// N, the divisors of degree zero whose class is an ℓ-th power.
		ints := a.TermAs[module_record.RingOps[Int]]("int_ring")
		V, vDef := a.LetAs[module_record.ModuleOps[Int, picDivisor]]("V", "free_module_record(int_ring, T)")
		V0, v0Def := a.LetAs[Set[picDivisor]](
			"V₀", "{D:(prod(set(A), set(A)) → int) | D ∈ V.carrier ∧ curve_divisor_degree(D) = int_of_num(0)}")
		psi, psiDef := a.LetAs[Fun[picDivisor, picardClass]]("ψ", "«divClass»")
		N, nDef := a.LetAs[Set[picDivisor]]("N", "{D:(prod(set(A), set(A)) → int) | D ∈ V₀ ∧ ψ(D) ∈ H}")
		divisorsOnT := a.Have(
			"the divisors on T are the integer functions of finite support on T",
			"V.carrier = free_module_record(int_ring, T).carrier",
			By(Normalized, vDef))
		inV0 := a.Have(
			"a divisor of degree zero is a divisor whose degree is zero",
			"∀D:(prod(set(A), set(A)) → int). D ∈ V₀ ⇔ D ∈ V.carrier ∧ curve_divisor_degree(D) = int_of_num(0)",
			Simp(Fwd(v0Def)),
			BySets())
		classMap := a.Conjuncts(
			GroupPremises(geometric_curve.GeometricDivisorClassMap.Read(x)),
			"the divisors of degree zero form a submodule",
			"the class map is a homomorphism on them",
			"onto the classes of degree zero",
			"it sends the divisor of a nonzero function to the unit",
			"and the difference of two closed points to the class of their difference")
		degreeZero := a.Have(
			"read on T, the divisors of degree zero form a submodule V₀ of V",
			"submodule(int_ring, V, V₀)",
			By(tDef, vDef, divisorsOnT, v0Def, classMap[0]))
		classHom := a.Have(
			"ψ is a homomorphism on V₀",
			"group_homomorphism(module_additive_group(restrict_module(V, V₀)), G, ψ)",
			By(tDef, vDef, divisorsOnT, v0Def, psiDef, gDef, classMap[1]))
		onto := a.Have(
			"ψ maps V₀ onto the classes of degree zero",
			"image(ψ, V₀) = G.carrier",
			By(tDef, vDef, divisorsOnT, v0Def, psiDef, carrier, classMap[2]))
		principal := a.Have(
			"ψ sends the divisor of a nonzero function to the unit",
			"∀v:A. v ∈ «geometricField» ∧ v ≠ X.ambient.zero ⇒ «principal»(v) ∈ V₀ ∧ ψ(«principal»(v)) = G.one",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				given := b.Assume()
				b.Show(
					"the class map sends the divisor of v to the unit",
					By(
						given,
						tDef,
						vDef,
						divisorsOnT,
						inV0.At(b.TermAs[picDivisor]("«principal»(v)")),
						psiDef,
						carrier,
						classMap[3].At(v)))
			}))
		differences := a.Have(
			"ψ sends the difference of two closed points to the class of their difference",
			Statement{
				Binders:    "∀P S:prod(set(A), set(A)).",
				Hypotheses: []string{"«geometricClosedPoint»(P)", "«geometricClosedPoint»(S)"},
				Conclusion: "«pointDifference»(P, S) ∈ V₀ ∧ ψ(«pointDifference»(P, S)) = «pointClass»(S, P)",
			},
			Derive(func(b *Argument) {
				P, S := b.FixAs[picDivPoint]("P"), b.FixAs[picDivPoint]("S")
				given := b.Assume()
				b.Show(
					"the class map sends P − S to the class of P − S",
					By(
						given,
						tDef,
						vDef,
						divisorsOnT,
						inV0.At(b.TermAs[picDivisor]("«pointDifference»(P, S)")),
						psiDef,
						classMap[4].At(P, S)))
			}))
		inN := a.Have(
			"membership in N records degree zero and an ℓ-th power class",
			"∀D:(prod(set(A), set(A)) → int). D ∈ N ⇔ D ∈ V₀ ∧ ψ(D) ∈ H",
			Simp(Fwd(nDef)),
			BySets())
		moduleV := a.Have(
			"the divisor module is free over the integers",
			"module_on(int_ring, V)",
			By(Normalized, vDef, int_real_lift.CommRingOn, free_module.FreeModuleOn.At(ints, T)))
		degreeZeroModule := a.TermAs[module_record.ModuleOps[Int, picDivisor]]("restrict_module(V, V₀)")
		source := a.TermAs[group.GroupOps[picDivisor]]("module_additive_group(restrict_module(V, V₀))")
		moduleV0 := a.Have(
			"the divisors of degree zero form a module over the integers",
			"module_on(int_ring, restrict_module(V, V₀))",
			By(moduleV, degreeZero, submodule.SubmoduleModuleOn.At(ints, V, V0)))
		restrictedModule := a.Have(
			"that module and its additive group add and scale as V does, on V₀",
			"restrict_module(V, V₀).carrier = V₀ ∧ "+
				"restrict_module(V, V₀).smul = V.smul ∧ "+
				"module_additive_group(restrict_module(V, V₀)).carrier = V₀ ∧ "+
				"module_additive_group(restrict_module(V, V₀)).mul = V.add",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModuleAdditiveGroupDef)),
			Basic())
		preimage := a.Have(
			"the preimage of the ℓ-th powers is a subgroup of the divisors of degree zero",
			"subgroup(module_additive_group(restrict_module(V, V₀)), N)",
			By(
				nDef,
				restrictedModule,
				classHom,
				powers,
				group_homomorphism.PreimageSubgroup.At(source, G, psi, H)))
		submoduleN := a.Have(
			"so, the scalars being the integers, N is a submodule of V₀, and hence of V",
			"submodule(int_ring, V, N)",
			By(
				degreeZero,
				moduleV0,
				preimage,
				int_lattice.IntSubgroupSubmodule.At(degreeZeroModule, N),
				submodule.SubmoduleTrans.At(ints, V, V0, N)))
		pointwise := a.Have(
			"addition of divisors adds their coefficients",
			"∀D₁ D₂:(prod(set(A), set(A)) → int). V.add(D₁, D₂) = (λP:prod(set(A), set(A)). D₁(P) + D₂(P))",
			Simp(
				Fwd(vDef),
				Fwd(free_module.FreeModuleRecordDef),
				Fwd(function_module.FunAddDef),
				Fwd(int_real_lift.IntRingDef)),
			Basic())
		coordinate := a.Have(
			"a scalar multiple of a divisor scales its coefficients",
			"∀D:(prod(set(A), set(A)) → int). "+
				"    V.smul(int_of_num(l), D) = (λP:prod(set(A), set(A)). int_of_num(l) * D(P))",
			Simp(
				Fwd(vDef),
				Fwd(free_module.FreeModuleRecordDef),
				Fwd(function_module.FunSmulDef),
				Fwd(int_real_lift.IntRingDef)),
			Basic())

		// The relations: a closed point outside E differs from R by a divisor in
		// N; at an exceptional point P, so does ℓ(P − R), and the divisor of the
		// function there has the prescribed coefficients on E.
		ordinary := a.Have(
			"each closed point outside E differs from R by a divisor in N",
			"∀P:prod(set(A), set(A)). P ∈ T ∧ P ∉ E ⇒ «pointDifference»(P, R) ∈ N",
			Derive(func(b *Argument) {
				P := b.FixAs[picDivPoint]("P")
				given := b.Assume()
				closedPoints := b.Have(
					"P, Q and R are closed points",
					"«geometricClosedPoint»(P) ∧ «geometricClosedPoint»(Q) ∧ «geometricClosedPoint»(R)",
					By(given, qClosed, rClosed, member.At(P)))
				Y, lift := b.ObtainAs[picardClass](
					"the class of P − Q is that of R − Q times an ℓ-th power",
					"∃Y:set(prod(set(A), set(A))). "+
						"    Y ∈ G.carrier ∧ «pointClass»(Q, P) = G.mul(«pointClass»(Q, R), «ellPower»(G, Y))",
					By(given, closedPoints, gDef, outside.At(P)))
				D := b.TermAs[picDivisor]("«pointDifference»(P, R)")
				fromQ := b.TermAs[picDivisor]("«pointDifference»(R, Q)")
				chain := b.Have(
					"R cancels in the sum of the two differences",
					"V.add(«pointDifference»(R, Q), «pointDifference»(P, R)) = «pointDifference»(P, Q)",
					Simp(Fwd(pointwise)),
					Funext(),
					ByArith())
				factors := b.Have(
					"the class of P − R lies in the group and carries the class of R − Q to that of P − Q",
					"ψ(«pointDifference»(P, R)) ∈ G.carrier ∧ "+
						"«pointClass»(Q, R) ∈ G.carrier ∧ "+
						"«pointClass»(Q, P) = G.mul(«pointClass»(Q, R), ψ(«pointDifference»(P, R)))",
					By(
						closedPoints,
						chain,
						restrictedModule,
						classHom,
						differences.At(R, Q),
						differences.At(P, R),
						differences.At(P, Q),
						group_homomorphism.MapIn.At(source, G, psi, D),
						group_homomorphism.MapIn.At(source, G, psi, fromQ),
						group_homomorphism.MapMul.At(source, G, psi, fromQ, D)))
				root := b.TermAs[picardClass]("«ellPower»(G, Y)")
				class := b.TermAs[picardClass]("ψ(«pointDifference»(P, R))")
				inPowers := b.Have(
					"the ℓ-th power of Y lies in H",
					"«ellPower»(G, Y) ∈ H",
					BySets(hDef, lift, set_image.FunInImage.At(power, b.TermAs[Set[picardClass]]("G.carrier"), Y)))
				inside := b.Have(
					"and in the geometric group",
					"«ellPower»(G, Y) ∈ G.carrier",
					BySets(inPowers, powers, group.SubgroupSubset.At(G, H)))
				cancel := b.Have(
					"cancelling the class of R − Q, the class of P − R is the ℓ-th power of Y",
					"ψ(«pointDifference»(P, R)) = «ellPower»(G, Y)",
					By(
						factors,
						lift,
						inside,
						groupLaw,
						group.LeftCancelOn.At(G, b.TermAs[picardClass]("«pointClass»(Q, R)"), class, root)))
				b.Show(
					"so the difference P − R, of degree zero, has an ℓ-th power class",
					By(closedPoints, differences.At(P, R), inN.At(D), inPowers, cancel))
			}))
		scalar := a.Have(
			"ℓ is an integer scalar",
			"int_of_num(l) ∈ int_ring.carrier",
			Simp(Fwd(int_real_lift.IntRingDef)),
			BySets())
		atExceptional := a.Have(
			"at an exceptional point P, ℓ(P − R) lies in N, and so does a "+
				"divisor with coefficient −(ℓn + 1) at P and zero at the rest of E",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"P ∈ E"},
				Conclusion: "(λx:prod(set(A), set(A)). int_of_num(l) * «pointDifference»(P, R, x)) ∈ N ∧ " +
					"(∃n:num. ∃D:(prod(set(A), set(A)) → int). " +
					"    D ∈ N ∧ " +
					"    int_degree(D) = int_of_num(0) ∧ " +
					"    D(P) = -int_of_num(l * n + 1) ∧ " +
					"    (∀S:prod(set(A), set(A)). S ∈ E ∧ S ≠ P ⇒ D(S) = int_of_num(0)))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[picDivPoint]("P")
				exception := b.Assume()
				closedPoints := b.Have(
					"P and R are closed points",
					"«geometricClosedPoint»(P) ∧ «geometricClosedPoint»(R)",
					By(exception, rClosed, exceptionsClosed.At(P)))
				D := b.TermAs[picDivisor]("«pointDifference»(P, R)")
				multiple := b.TermAs[picDivisor]("V.smul(int_of_num(l), «pointDifference»(P, R))")
				class := b.TermAs[picardClass]("ψ(«pointDifference»(P, R))")
				difference := b.Have(
					"P − R is a divisor of degree zero whose class lies in the group",
					"«pointDifference»(P, R) ∈ V₀ ∧ ψ(«pointDifference»(P, R)) ∈ G.carrier",
					By(
						closedPoints,
						restrictedModule,
						classHom,
						differences.At(P, R),
						group_homomorphism.MapIn.At(source, G, psi, D)))
				multipleIn := b.Have(
					"so is ℓ times it",
					"V.smul(int_of_num(l), «pointDifference»(P, R)) ∈ V₀",
					By(
						difference,
						degreeZero,
						scalar,
						submodule.SubmoduleSmul.At(ints, V, V0, b.TermAs[Int]("int_of_num(l)"), D)))
				toPower := b.Have(
					"whose class is the ℓ-th power of the class of P − R",
					"ψ(V.smul(int_of_num(l), «pointDifference»(P, R))) = «ellPower»(G, ψ(«pointDifference»(P, R)))",
					By(
						difference,
						moduleV0,
						classHom,
						restrictedModule,
						int_lattice.IntSmulToPower.At(degreeZeroModule, G, psi, D, l)))
				inPowers := b.Have(
					"an ℓ-th power lies in H",
					"«ellPower»(G, ψ(«pointDifference»(P, R))) ∈ H",
					BySets(
						hDef,
						difference,
						set_image.FunInImage.At(power, b.TermAs[Set[picardClass]]("G.carrier"), class)))
				inPower := b.Have(
					"so ℓ times P − R lies in N",
					"V.smul(int_of_num(l), «pointDifference»(P, R)) ∈ N",
					By(multipleIn, toPower, inPowers, inN.At(multiple)))
				n, v, orders := b.Obtain2As[Nat, A](
					"a function v has a pole of order ℓn + 1 at P and order zero at the rest of E",
					"∃n:num. ∃v:A. "+
						"    v ∈ «geometricField» ∧ "+
						"    v ≠ X.ambient.zero ∧ "+
						"    «order»(P, v) = -int_of_num(l * n + 1) ∧ "+
						"    (∀S:prod(set(A), set(A)). S ∈ E ∧ S ≠ P ⇒ «order»(S, v) = int_of_num(0))",
					By(exception, poles.At(P)),
					Named("n", "v"))
				special := b.Have(
					"the divisor of v lies in N, with coefficient −(ℓn + 1) at P and zero at the rest of E",
					"∃n:num. ∃D:(prod(set(A), set(A)) → int). "+
						"    D ∈ N ∧ "+
						"    int_degree(D) = int_of_num(0) ∧ "+
						"    D(P) = -int_of_num(l * n + 1) ∧ "+
						"    (∀S:prod(set(A), set(A)). S ∈ E ∧ S ≠ P ⇒ D(S) = int_of_num(0))",
					Derive(func(c *Argument) {
						principalD := c.TermAs[picDivisor]("«principal»(v)")
						c.Take(n)
						c.Take(principalD)
						inNPrincipal := c.Have(
							"the divisor of v has degree zero and the unit class, an ℓ-th power",
							"«principal»(v) ∈ N ∧ curve_divisor_degree(«principal»(v)) = int_of_num(0)",
							By(
								orders,
								principal.At(v),
								inV0.At(principalD),
								inN.At(principalD),
								group.SubgroupOne.At(G, H),
								powers))
						local := c.Have(
							"at an exceptional point, a closed point, the divisor of v is the order of v",
							"∀S:prod(set(A), set(A)). S ∈ E ⇒ «principal»(v, S) = «order»(S, v)",
							Derive(func(d *Argument) {
								S := d.FixAs[picDivPoint]("S")
								exceptionS := d.Assume()
								d.Show(
									"S is a closed point",
									By(exceptionS, exceptionsClosed.At(S)))
							}))
						atPole := c.Have(
							"its coefficient at P is −(ℓn + 1)",
							"«principal»(v, P) = -int_of_num(l * n + 1)",
							By(exception, orders, local.At(P)))
						other := c.Have(
							"and zero at the rest of E",
							"∀S:prod(set(A), set(A)). S ∈ E ∧ S ≠ P ⇒ «principal»(v, S) = int_of_num(0)",
							Derive(func(d *Argument) {
								S := d.FixAs[picDivPoint]("S")
								h := d.Assume()
								d.Show(
									"the order of v vanishes there",
									By(h, orders, local.At(S)))
							}))
						c.Show(
							"the divisor of v has degree zero and these coefficients on E",
							By(inNPrincipal, atPole, other, curve_degree.CurveDivisorDegreeIntDegree.At(principalD)))
					}))
				b.Show(
					"ℓ(P − R), read coefficientwise, and the divisor of v lie in N",
					By(inPower, coordinate.At(D), special))
			}))

		// These relations generate the divisors of degree zero, so every class of
		// degree zero, the class of such a divisor, is an ℓ-th power.
		freeSub := a.Have(
			"N is an integral submodule of the free module on T",
			"submodule(int_ring, free_module_record(int_ring, T), N)",
			By(Normalized, vDef, submoduleN))
		all := a.Have(
			"the differences from R outside E and the relations at the "+
				"exceptional points generate the divisors of degree zero",
			"∀D:(prod(set(A), set(A)) → int). D ∈ V.carrier ∧ int_degree(D) = int_of_num(0) ⇒ D ∈ N",
			Derive(func(b *Argument) {
				D := b.FixAs[picDivisor]("D")
				given := b.Assume()
				raw := b.Have(
					"D is an integer function of finite support on T with coefficient sum zero",
					"D ∈ free_module_record(int_ring, T).carrier ∧ int_degree(D) = int_of_num(0)",
					By(Normalized, given, vDef))
				b.Show(
					"a submodule holding these relations, read coefficientwise, holds every divisor of degree zero",
					By(
						freeSub,
						ordinary,
						atExceptional,
						raw,
						b.Simplified(
							int_lattice.DegreeZeroSubmodule.At(T, E, R, N, l, D),
							Fwd(function_module.FunAddDef),
							Fwd(function_module.FunNegDef),
							Fwd(function_module.FunSmulDef),
							Fwd(free_module.DeltaAtDef),
							Rev(int_real_lift.SubAddNeg))))
			}))
		D, chosen := a.ObtainAs[picDivisor](
			"C is the class of a divisor of degree zero",
			"∃D:(prod(set(A), set(A)) → int). D ∈ V₀ ∧ ψ(D) = C",
			By(gDef, inG, onto, set_basic.InImage.At(psi, V0, C)))
		belongs := a.Have(
			"that divisor lies in N, so C lies in H",
			"C ∈ H",
			By(
				Normalized,
				chosen,
				inV0.At(D),
				all.At(D),
				inN.At(D),
				curve_degree.CurveDivisorDegreeIntDegree.At(D)))
		a.Show(
			"a member of H is an ℓ-th power",
			By(gDef, hDef, belongs, set_basic.InImage.At(power, a.TermAs[Set[picardClass]]("G.carrier"), C)))
	}),
})}

// GeometricPicZeroDivisible — for a prime ℓ other than the characteristic,
// the classes of degree zero of the geometric curve are divisible by ℓ, and
// their ℓ^r-torsion is a product of 2g cyclic groups of order ℓ^r. Fix a
// closed point Q: the classes [P − Q] of all but finitely many closed points
// lie in the coset of [R − Q] modulo ℓ-th powers, for a closed point R. At
// each of the finitely many exceptional points P a function has a pole of
// order ℓa + 1 at P and order zero at the other exceptional points, and with
// these the classes of degree zero are ℓ-th powers. The torsion layers follow
// from divisibility and the rank of the Tate module.
var GeometricPicZeroDivisible = geometricPicZeroDivisibleThm{family.Add(registry.ProofEntry{
	Name: "GeometricPicZeroDivisible",
	Key:  "prop_30cf4db474b7ab13",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "pointClass", Text: "curve_point_class(«geometricRing», " +
				"    «geometricChart0», " +
				"    «geometricChart1»)"},
			{Name: "inCoset", Text: "λR:prod(set(A), set(A)). " +
				"λP:prod(set(A), set(A)). " +
				"∃Z:set(prod(set(A), set(A))). " +
				"    Z ∈ «geometricPicZero».carrier ∧ " +
				"    «pointClass»(Q, P) = " +
				"    «geometricPicZero».mul(«pointClass»(Q, R), " +
				"        monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Z, l))"},
			{Name: "regular", Text: "biaffine_regular_point(«geometricRing», " +
				"    algebraic_elements(X.ambient, X.constants), " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    «geometricOverlap»)"},
			{Name: "order", Text: "regular_point_order(«geometricRing», «geometricChart0», «geometricChart1»)"},
		},
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
		},
		Conclusion: "(∀C:set(prod(set(A), set(A))). " +
			"    C ∈ «geometricPicZero».carrier ⇒ " +
			"    (∃Y:set(prod(set(A), set(A))). " +
			"        Y ∈ «geometricPicZero».carrier ∧ " +
			"        monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Y, l) = C)) ∧ " +
			"(∀r:num. " +
			"    group_isomorphic(«geometricPicZeroTorsion»(l ^ r), cyclic_power_group(l ^ r, 2 * «genus»)))",
	}, func(
		a *Argument,
		x Fact,
		l *Expr[Nat],
		prime, coprime Fact,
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
		closed, sub, curve := curveX.Closed, curveX.Subfield, curveX.Smooth
		G, gDef := a.LetAs[group.GroupOps[picardClass]]("G", "«geometricPicZero»")
		T, tDef := a.LetAs[Set[picDivPoint]]("T", "{P:prod(set(A), set(A)) | «geometricClosedPoint»(P)}")
		geometric := a.Conjuncts(
			GroupPremises(sub, curve, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
			"the geometric function field is a subfield of M",
			"a field under the operations of M",
			"its charts present a curve over the line",
			"its overlap lies in it",
			"and its charts are biaffine")
		fieldG, overLine := geometric[1], geometric[2]
		ringG := field.RestrictFieldRing.At(
			a.TermAs[FieldOps[A]]("X.ambient"), a.TermAs[Set[A]]("«geometricField»"))
		abelian := a.Have(
			"the geometric classes of degree zero form an abelian group",
			"abelian_group_on(G)",
			By(Normalized, gDef, closed, sub, curve, geometric_curve.GeometricPicZeroGroup.Read(x)))
		rank := a.Have(
			"the ℓ-torsion is finite and the Tate module has rank twice the genus",
			"finite(group_torsion(G, l)) ∧ "+
				"(∃e:(num → num → set(prod(set(A), set(A)))). "+
				"    indexed_module_basis(adic_integer_ring(l), tate_module(G, l), 2 * «genus», e))",
			By(Normalized, gDef, closed, sub, curve, prime, coprime, GeometricPicZeroTateRank.Read(x).At(l)))
		pointLaw := geometric_curve.GeometricPointsRegular.Read(x)
		infinite := a.Have(
			"the geometric curve has infinitely many closed points",
			"infinite(T)",
			By(tDef, closed, sub, curve, pointLaw, finite_set.InfiniteDef.At(T)))
		nonempty := a.Have(
			"so it has one",
			"T ≠ ∅",
			By(Normalized, infinite, finite_set.InfiniteDef.At(T), finite_set.FiniteRules))
		Q, base := a.ObtainAs[picDivPoint](
			"a closed point Q",
			"∃Q:prod(set(A), set(A)). Q ∈ T",
			By(nonempty, set_basic.MemberNotEmpty.At(T)))
		qClosed := a.Have(
			"Q is a closed point",
			"«geometricClosedPoint»(Q)",
			BySets(base, tDef))
		R, cofinite := a.ObtainAs[picDivPoint](
			"the classes [P − Q] of all but finitely many closed "+
				"points lie in the coset of [R − Q] for a closed point R",
			"∃R:prod(set(A), set(A)). "+
				"    «geometricClosedPoint»(R) ∧ "+
				"    finite({P:prod(set(A), set(A)) | «geometricClosedPoint»(P) ∧ ¬«inCoset»(R, P)})",
			By(closed, sub, curve, prime, coprime, qClosed, PointClassCofiniteCoset.Read(x).At(l, Q)))

		// The exceptional points E, and at each of them a function with a pole of
		// order one more than a multiple of ℓ there and order zero at the others.
		E, eDef := a.LetAs[Set[picDivPoint]](
			"E", "{P:prod(set(A), set(A)) | «geometricClosedPoint»(P) ∧ ¬«inCoset»(R, P)}")
		coset := a.Conjuncts(
			cofinite,
			"R is a closed point",
			"and the exceptional points E, whose [P − Q] lies outside the coset of [R − Q], are finitely many")
		exceptional := coset[1]
		exceptionsClosed := a.Have(
			"they are closed points",
			"∀P:prod(set(A), set(A)). P ∈ E ⇒ «geometricClosedPoint»(P)",
			Simp(Fwd(eDef)),
			BySets())
		outside := a.Have(
			"and the classes [P − Q] of the closed points outside E lie in the coset of [R − Q]",
			"∀P:prod(set(A), set(A)). «geometricClosedPoint»(P) ∧ P ∉ E ⇒ «inCoset»(R, P)",
			Simp(Fwd(eDef)),
			BySets())
		constantField := a.Have(
			"the constants of the curve form a finite subfield",
			"subfield(X.ambient, X.constants) ∧ finite(X.constants)",
			By(
				M,
				closed,
				sub,
				curve,
				curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t),
				curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				smooth_curve.SmoothFiniteFieldCurveDef.At(
					a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t)))
		constants := a.Have(
			"the algebraic constants form an infinite set",
			"infinite(algebraic_elements(X.ambient, X.constants))",
			By(closed, constantField, finite_field.AlgebraicElementsInfinite.Read(M).At(k)))
		exceptionsRegular := a.Have(
			"the exceptional points are regular points of the geometric function field",
			Statement{
				Binders:    "∀S:prod(set(A), set(A)).",
				Hypotheses: []string{"S ∈ E"},
				Conclusion: "biaffine_regular_point(field_ring(restrict_field(X.ambient, «geometricField»)), " +
					"    algebraic_elements(X.ambient, X.constants), " +
					"    «geometricChart0», " +
					"    «geometricChart1», " +
					"    «geometricOverlap», " +
					"    S)",
			},
			Derive(func(b *Argument) {
				S := b.FixAs[picDivPoint]("S")
				exception := b.Assume()
				agrees := b.Have(
					"an exceptional point is a closed point, and a closed point is regular",
					"«regular»(S)",
					By(closed, sub, curve, exception, exceptionsClosed.At(S), pointLaw))
				b.Show(
					"regular in the ring of the geometric function field",
					By(ringG, agrees))
			}))
		restricted := a.Have(
			"the geometric field keeps the ambient zero on its own carrier",
			"restrict_field(X.ambient, «geometricField»).carrier = «geometricField» ∧ "+
				"restrict_field(X.ambient, «geometricField»).zero = X.ambient.zero",
			Simp(Fwd(field.RestrictFieldDef)),
			Basic())
		lPositive := a.Have(
			"a prime is positive",
			"0 < l",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		ak, chart0, chart1, overlap :=
			a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
			a.TermAs[Set[A]]("«geometricChart0»"),
			a.TermAs[Set[A]]("«geometricChart1»"),
			a.TermAs[Set[A]]("«geometricOverlap»")
		poles := a.Have(
			"at each exceptional point P a function has a pole of order ℓn + 1 and order zero at the rest of E",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"P ∈ E"},
				Conclusion: "∃n:num. ∃v:A. " +
					"    v ∈ «geometricField» ∧ " +
					"    v ≠ X.ambient.zero ∧ " +
					"    «order»(P, v) = -int_of_num(l * n + 1) ∧ " +
					"    (∀S:prod(set(A), set(A)). S ∈ E ∧ S ≠ P ⇒ «order»(S, v) = int_of_num(0))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[picDivPoint]("P")
				exception := b.Assume()
				b.Show(
					"over the infinite field of algebraic constants, the finitely many regular points allow it",
					By(
						overLine,
						ringG,
						restricted,
						constants,
						exceptional,
						exceptionsRegular,
						exception,
						lPositive,
						regular_point.PoleAtPointUnitElsewhere.Read(fieldG).At(ak, chart0, chart1, overlap, t, E, P, l)))
			}))
		roots := a.Have(
			"so every class of degree zero is an ℓ-th power",
			Statement{
				Binders:    "∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"C ∈ G.carrier"},
				Conclusion: "∃Y:set(prod(set(A), set(A))). Y ∈ G.carrier ∧ monoid_pow(G.mul, G.one, Y, l) = C",
			},
			Derive(func(b *Argument) {
				C := b.FixAs[picardClass]("C")
				inG := b.Assume()
				b.Show(
					"C is an ℓ-th power, each exceptional point carrying such a pole",
					By(
						Normalized,
						gDef,
						closed,
						sub,
						curve,
						qClosed,
						coset[0],
						exceptionsClosed,
						outside,
						poles,
						inG,
						PicZeroDivisibleFromCoset.Read(x).At(l, Q, R, E, C)))
			}))
		layers := a.Have(
			"its ℓ-power torsion layers are the cyclic power groups of rank twice the genus",
			"∀r:num. "+
				"    group_isomorphic(restrict_group(G, group_torsion(G, l ^ r)), "+
				"        cyclic_power_group(l ^ r, 2 * «genus»))",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				b.Show(
					"a divisible abelian group whose Tate module has rank 2g has these torsion layers",
					By(
						abelian,
						prime,
						rank,
						roots,
						tate_module.DivisibleTorsionLayers.At(G, l, b.TermAs[Nat]("2 * «genus»"), r)))
			}))
		a.Show(
			"the geometric group has ℓ-th roots and these torsion layers",
			By(gDef, roots, layers))
	}),
	Reading: "The divisibility is proved on the curve, from the constructibility of " +
		"the fibres of P ↦ [P − Q] modulo ℓ-th powers, and not from a Jacobian. It is " +
		"what makes the cohomology with finite coefficients free: the rank of the Tate " +
		"module alone would not exclude a finite summand. At r = 0 both groups are trivial.",
})}

// PicModuloPrimePowers — for a prime ℓ other than the characteristic, a class of
// the geometric curve is an ℓ^r-th power exactly when ℓ^r divides its degree, the
// classes modulo their ℓ^r-th powers form the cyclic group of order ℓ^r, and the
// Frobenius fixes each of these cosets. The degree is a homomorphism of the
// classes onto the integers, kept by the Frobenius, whose kernel is the classes
// of degree zero (geometric_curve.GeometricClassDegree); these are ℓ-divisible
// (GeometricPicZeroDivisible), so ℓ^r-divisible (abelian_torsion.PowerRootIterate),
// and the classes modulo ℓ^r-th powers are ℤ/ℓ^r through the degree
// (abelian_torsion.QuotientByPowersCyclic). The Frobenius, an automorphism of
// the classes keeping the degree, moves a class X by X⁻¹·σ(X), of degree zero
// and so an ℓ^r-th power, and so carries each coset onto itself
// (quotient_group.LeftCosetsFixedByMap).
var PicModuloPrimePowers = picModuloPrimePowersThm{family.Add(registry.ProofEntry{
	Name: "PicModuloPrimePowers",
	Key:  "prop_d0586726fd75b7df",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l r:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
		},
		Conclusion: "(∀C:set(prod(set(A), set(A))). " +
			"    C ∈ «geometricPic».carrier ⇒ (C ∈ «picPowers» ⇔ &(l ^ r) ∣ «classDegree»(C))) ∧ " +
			"group_isomorphic(quotient_group(«geometricPic», «picPowers»), cyclic_power_group(l ^ r, 1)) ∧ " +
			"(∀κ:set(set(prod(set(A), set(A)))). " +
			"    κ ∈ quotient_group(«geometricPic», «picPowers»).carrier ⇒ image(«frobeniusOnClasses», κ) = κ)",
		Abbrev: Abbrev{
			// The ℓ^r-th powers in the group of classes.
			{Name: "picPowers", Text: "{monoid_pow(«geometricPic».mul, «geometricPic».one, Y, l ^ r) | " +
				"    Y:set(prod(set(A), set(A))) | " +
				"    Y ∈ «geometricPic».carrier}"},
			{Name: "classDegree", Text: "curve_class_degree(«geometricRing», " +
				"    algebraic_elements(X.ambient, X.constants), " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    «geometricOverlap»)"},
		},
	}, func(
		a *Argument,
		x Fact,
		l, r *Expr[Nat],
		prime, coprime Fact,
	) {
		pic := a.TermAs[group.GroupOps[picardClass]]("«geometricPic»")
		picZero := a.TermAs[group.GroupOps[picardClass]]("«geometricPicZero»")
		picCarrier := a.TermAs[Set[picardClass]]("«geometricPic».carrier")
		degree := a.TermAs[Fun[picardClass, Int]]("«classDegree»")
		frobenius := a.TermAs[Fun[picardClass, picardClass]]("«frobeniusOnClasses»")
		powers := a.TermAs[Set[picardClass]]("«picPowers»")
		positive := a.Have(
			"ℓ^r is positive, ℓ being prime",
			"0 < l ^ r",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l), nat_arith.PowEqZero.At(l, r)))
		groups := a.Conjuncts(
			geometric_curve.GeometricPicZeroGroup.Read(x),
			"the classes form an abelian group",
			"those of degree zero form an abelian group",
			"a subgroup",
			"the Frobenius is an automorphism of the classes",
			"and of those of degree zero",
			"it keeps invertible pairs and their degree, and carries a class to the class of the image")
		degrees := a.Conjuncts(
			geometric_curve.GeometricClassDegree.Read(x),
			"the class of a pair has the pair's degree",
			"the degree of classes is a homomorphism to the integers",
			"onto them",
			"whose kernel is the classes of degree zero",
			"and which the Frobenius keeps")
		divisible := a.Conjuncts(
			GroupPremises(prime, coprime, GeometricPicZeroDivisible.Read(x).At(l)),
			"every class of degree zero is the ℓ-th power of one",
			"the ℓ^r-torsion of the classes of degree zero is (ℤ/ℓ^r)^2g")
		sameOperations := a.Have(
			"the classes of degree zero have the product and the unit of all classes",
			"«geometricPicZero».mul = «geometricPic».mul ∧ «geometricPicZero».one = «geometricPic».one",
			Simp(Fwd(curve_degree.CurvePicZeroGroupDef), Fwd(curve_degree.CurvePicGroupDef)),
			Basic())
		roots := a.Have(
			"so every class of degree zero is the ℓ^r-th power of one",
			Statement{
				Binders:    "∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"C ∈ «geometricPicZero».carrier"},
				Conclusion: "∃Y:set(prod(set(A), set(A))). " +
					"    Y ∈ «geometricPicZero».carrier ∧ " +
					"    monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Y, l ^ r) = C",
			},
			By(
				groups[1],
				divisible[0],
				abelian_group.GroupOn.At(picZero),
				At(abelian_torsion.PowerRootIterate, picZero, l, r)))
		kernelRoots := a.Have(
			"a class of degree zero is the ℓ^r-th power of a class",
			Statement{
				Binders:    "∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"C ∈ «geometricPic».carrier", "«classDegree»(C) = &0"},
				Conclusion: "∃Y:set(prod(set(A), set(A))). " +
					"    Y ∈ «geometricPic».carrier ∧ monoid_pow(«geometricPic».mul, «geometricPic».one, Y, l ^ r) = C",
			},
			Derive(func(b *Argument) {
				C := b.FixAs[picardClass]("C")
				given := b.Conjuncts(
					b.Assume(),
					"C is a class",
					"of degree zero")
				inZero := b.Have(
					"C lies in the kernel of the degree, the classes of degree zero",
					"C ∈ «geometricPicZero».carrier",
					By(
						given[0],
						given[1],
						degrees[3],
						group_homomorphism.InKernel.At(b.TermAs[Int]("&0"), picCarrier, degree, C)))
				Y, ofY := b.ObtainAs[picardClass](
					"C is Y^(ℓ^r) for a class Y of degree zero",
					"∃Y:set(prod(set(A), set(A))). "+
						"    Y ∈ «geometricPicZero».carrier ∧ "+
						"    monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Y, l ^ r) = C",
					By(inZero, roots.At(C)))
				b.Take(Y)
				b.Show(
					"Y is a class, and the classes of degree zero multiply as all classes do",
					By(
						ofY,
						sameOperations,
						groups[2],
						group.SubgroupSubset.At(pic, b.TermAs[Set[picardClass]]("«geometricPicZero».carrier")),
						set_basic.SubsetDef))
			}))
		quotient := a.Conjuncts(
			GroupPremises(
				groups[0],
				degrees[1],
				degrees[2],
				positive,
				kernelRoots,
				At(abelian_torsion.QuotientByPowersCyclic, pic, degree, a.TermAs[Nat]("l ^ r"))),
			"the ℓ^r-th powers form a subgroup",
			"a class is an ℓ^r-th power exactly when ℓ^r divides its degree",
			"the classes modulo ℓ^r-th powers are ℤ/ℓ^r")
		picGroup := a.Have(
			"the classes form a group",
			"group_on(«geometricPic»)",
			By(groups[0], abelian_group.GroupOn.At(pic)))
		frobeniusHom := a.Have(
			"the Frobenius is a homomorphism of the classes",
			"group_homomorphism(«geometricPic», «geometricPic», «frobeniusOnClasses»)",
			By(groups[3], group_homomorphism.IsomorphismHomomorphism.At(pic, pic, frobenius)))
		onto := a.Have(
			"and maps the classes onto themselves",
			"image(«frobeniusOnClasses», «geometricPic».carrier) = «geometricPic».carrier",
			By(groups[3], group_homomorphism.IsomorphismSurjective.At(pic, pic, frobenius)))
		moves := a.Have(
			"the Frobenius moves a class C by C⁻¹·σ(C), of degree zero and so an ℓ^r-th power",
			Statement{
				Binders:    "∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"C ∈ «geometricPic».carrier"},
				Conclusion: "«geometricPic».mul(«geometricPic».inv(C), «frobeniusOnClasses»(C)) ∈ «picPowers»",
			},
			Derive(func(b *Argument) {
				C := b.FixAs[picardClass]("C")
				xIn := b.Assume()
				moved := b.TermAs[picardClass]("«frobeniusOnClasses»(C)")
				inverse := b.TermAs[picardClass]("«geometricPic».inv(C)")
				movedIn := b.Have(
					"σ(C) is a class",
					"«frobeniusOnClasses»(C) ∈ «geometricPic».carrier",
					By(xIn, frobeniusHom, group_homomorphism.MapIn.At(pic, pic, frobenius, C)))
				difference := b.TermAs[picardClass](
					"«geometricPic».mul(«geometricPic».inv(C), «frobeniusOnClasses»(C))")
				differenceIn := b.Have(
					"C⁻¹·σ(C) is a class",
					"«geometricPic».mul(«geometricPic».inv(C), «frobeniusOnClasses»(C)) ∈ «geometricPic».carrier",
					By(xIn, movedIn, group.MulIn.Read(picGroup), group.InvIn.Read(picGroup)))
				zero := b.Have(
					"C⁻¹·σ(C) has degree d(σ(C)) − d(C) = 0",
					"«classDegree»(«geometricPic».mul(«geometricPic».inv(C), «frobeniusOnClasses»(C))) = &0",
					ByArith(
						xIn,
						movedIn,
						degrees[4].At(C),
						group.InvIn.Read(picGroup).AsFact().At(C),
						group_homomorphism.MapMul.Read(degrees[1]).AsFact().At(inverse, moved),
						group_homomorphism.MapInv.Read(degrees[1]).AsFact().At(C),
						module_record.AdditiveGroupDef))
				b.Show(
					"a class of degree zero is an ℓ^r-th power",
					By(differenceIn, zero, kernelRoots.At(difference)))
			}))
		cosets := a.Have(
			"so the Frobenius carries each coset of the ℓ^r-th powers onto itself",
			Statement{
				Binders:    "∀κ:set(set(prod(set(A), set(A)))).",
				Hypotheses: []string{"κ ∈ quotient_group(«geometricPic», «picPowers»).carrier"},
				Conclusion: "image(«frobeniusOnClasses», κ) = κ",
			},
			Derive(func(b *Argument) {
				kappa := b.FixAs[Set[picardClass]]("κ")
				inQuotient := b.Assume()
				u, ofU := b.ObtainAs[picardClass](
					"κ is the coset of a class u",
					"∃u:set(prod(set(A), set(A))). "+
						"    κ = left_coset(«geometricPic».mul, u, «picPowers») ∧ u ∈ «geometricPic».carrier",
					By(
						inQuotient,
						quotient[0],
						group.SubgroupSubset.At(pic, powers),
						quotient_group.QuotientGroupDef.At(pic, powers),
						quotient_group.InLeftCosets.Read(picGroup).AsFact().At(powers, kappa)))
				cosetOfU := b.Conjuncts(
					ofU,
					"κ is u times the ℓ^r-th powers",
					"u is a class")
				b.Show(
					"σ moves each class within its coset and maps the classes onto themselves",
					By(
						cosetOfU[0],
						quotient[0],
						onto,
						moves,
						cosetOfU[1],
						At(Read(quotient_group.LeftCosetsFixedByMap, picGroup), powers, frobenius, u)))
			}))
		a.Show(
			"the ℓ^r-th powers through the degree, the quotient ℤ/ℓ^r, and its cosets fixed by the Frobenius",
			By(quotient[1], quotient[2], cosets))
	}),
})}
