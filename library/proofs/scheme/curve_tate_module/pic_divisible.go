package curve_tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// picDivPoint is a point of the geometric curve, a pair of subsets of the
// field.
type picDivPoint = Prod[Set[A], Set[A]]

// GeometricPicZeroDivisible — for a prime ℓ other than the characteristic, the classes of degree zero of the
// geometric curve are divisible by ℓ, and their ℓ^r-torsion is a product of 2g cyclic groups of order ℓ^r. The
// divisibility is the cofinite-fibre theorem (tate_module.CofiniteFibreDivisible) at the classes of degree zero,
// the closed points and the class of a divisor: the class map of the divisors of degree zero is onto
// (geometric_curve.GeometricDivisorClassMap), the ℓ-torsion is finite (GeometricPicZeroTateRank), the classes of
// points fall into cosets of ℓ-th powers finitely or cofinitely (geometric_curve.PointClassFibresConstructible),
// and at each point of a finite set a function has a pole of order one more than a multiple of ℓ and no zero or
// pole at the others (regular_point.PoleAtPointUnitElsewhere). The torsion layers follow from the divisibility
// and the rank of the Tate module (tate_module.DivisibleTorsionLayers).
var GeometricPicZeroDivisible = geometricPicZeroDivisibleThm{family.Add(registry.ProofEntry{
	Name: "GeometricPicZeroDivisible",
	Key:  "prop_30cf4db474b7ab13",
	Build: family.Theorem(Statement{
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
		Abbrev: Abbrev{
			// The divisors of the closed points, those of degree zero, their classes, and the class of
			// the difference of two points.
			{Name: "divisors", Text: "free_module_record(int_ring, «geometricClosedPoints»)"},
			{Name: "degreeZero", Text: "{D:(prod(set(A), set(A)) → int) | " +
				"    D ∈ «divisors».carrier ∧ int_degree(D) = &0}"},
			{Name: "divisorClass", Text: "λD:(prod(set(A), set(A)) → int). " +
				"    «geometricClass»(«geometricDivisorPair»(D))"},
			{Name: "pointClass", Text: "λQ:prod(set(A), set(A)). λP:prod(set(A), set(A)). " +
				"    curve_point_class(«geometricRing», «geometricChart0», «geometricChart1», Q, P)"},
			// The divisor p − b of the free module, and the conditions that its class lies in the
			// coset of r − b modulo ℓ-th powers, read through the divisors and through the points.
			{Name: "difference", Text: "λb:prod(set(A), set(A)). λp:prod(set(A), set(A)). " +
				"    «divisors».add(delta_at(int_ring.zero, int_ring.one, p), " +
				"        «divisors».neg(delta_at(int_ring.zero, int_ring.one, b)))"},
			{Name: "cosetCondition", Text: "λb:prod(set(A), set(A)). " +
				"λr:prod(set(A), set(A)). " +
				"λp:prod(set(A), set(A)). " +
				"∃y:set(prod(set(A), set(A))). " +
				"    y ∈ «geometricPicZero».carrier ∧ " +
				"    «geometricPicZero».mul(«divisorClass»(«difference»(b, p)), " +
				"        «geometricPicZero».inv(«divisorClass»(«difference»(b, r)))) = " +
				"    monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, y, l)"},
			{Name: "pointCondition", Text: "λb:prod(set(A), set(A)). " +
				"λr:prod(set(A), set(A)). " +
				"λx:prod(set(A), set(A)). " +
				"∃Z:set(prod(set(A), set(A))). " +
				"    Z ∈ «geometricPicZero».carrier ∧ " +
				"    «pointClass»(b, x) = " +
				"    «geometricPicZero».mul(«pointClass»(b, r), " +
				"        monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Z, l))"},
		},
	}, func(a *Argument, x Fact, l *Expr[Nat], prime, coprime Fact) {
		rank := a.Conjuncts(
			GroupPremises(prime, coprime, GeometricPicZeroTateRank.Read(x).At(l)),
			"the ℓ-torsion is finite",
			"and the Tate module has rank twice the genus")
		ambient := smooth_curve.GeometricCurveAmbientField.Read(x)
		b0, base := a.ObtainAs[picDivPoint](
			"there is a closed point b, there being infinitely many",
			"∃b:prod(set(A), set(A)). b ∈ «geometricClosedPoints»",
			By(
				geometric_curve.GeometricPointsRegular.Read(x),
				finite_set.FiniteRules.Inst[picDivPoint](),
				At(set_basic.MemberNotEmpty, a.Term("«geometricClosedPoints»"))),
			Named("b"))
		degree := a.Have(
			"the degree of a divisor is the sum of its coefficients",
			"∀D:(prod(set(A), set(A)) → int). int_degree(D) = curve_divisor_degree(D)",
			By(int_sum.IntDegreeDef, curve_degree.CurveDivisorDegreeDef))
		classes := a.Conjuncts(
			a.Simplified(geometric_curve.GeometricDivisorClassMap.Read(x), Rev(degree)),
			"the divisors of degree zero form a submodule",
			"their class is a homomorphism to the classes of degree zero",
			"onto them",
			"killing the divisors of functions",
			"and taking the difference of two points to the class of the pair of points")
		abelian := a.Have(
			"the classes of degree zero form an abelian group",
			"abelian_group_on(«geometricPicZero»)",
			By(geometric_curve.GeometricPicZeroGroup.Read(x)))
		difference := a.Have(
			"the divisor p − b of the free module is the difference of the two points",
			"∀p:prod(set(A), set(A)). "+
				"    «difference»(b, p) = "+
				"    (λS:prod(set(A), set(A)). "+
				"        COND(S = p, int_of_num(1), int_of_num(0)) - COND(S = b, int_of_num(1), int_of_num(0)))",
			Derive(func(c *Argument) {
				c.FixAs[picDivPoint]("p")
				c.Show(
					"coefficient by coefficient",
					Simp(
						Fwd(free_module.FreeModuleRecordDef),
						Fwd(function_module.FunAddDef),
						Fwd(function_module.FunNegDef),
						Fwd(free_module.DeltaAtDef),
						Fwd(int_ring.IntRingDef),
						Fwd(int_ring.SubAddNeg)),
					Refl())
			}))
		pointClasses := a.Have(
			"its class is the class of the pair of points b, p, a class of degree zero",
			Statement{
				Binders:    "∀p:prod(set(A), set(A)).",
				Hypotheses: []string{"p ∈ «geometricClosedPoints»"},
				Conclusion: "«divisorClass»(«difference»(b, p)) = «pointClass»(b, p) ∧ " +
					"«pointClass»(b, p) ∈ «geometricPicZero».carrier",
			},
			Derive(func(c *Argument) {
				p := c.FixAs[picDivPoint]("p")
				point := c.Assume()
				c.Show(
					"the class map takes it to the class of the pair",
					By(
						base,
						point,
						difference.At(p),
						classes[4].At(p, b0),
						classes[2],
						At(set_image.FunInImage, c.Term("«divisorClass»"), c.Term("«degreeZero»"),
							c.Term(
								"λS:prod(set(A), set(A)). "+
									"    COND(S = p, int_of_num(1), int_of_num(0)) - COND(S = b, int_of_num(1), int_of_num(0))"))))
			}))
		cosets := a.Have(
			"x c⁻¹ = w exactly when x = c w, the group being abelian",
			Statement{
				Binders: "∀x c w:set(prod(set(A), set(A))).",
				Hypotheses: []string{
					"x ∈ «geometricPicZero».carrier",
					"c ∈ «geometricPicZero».carrier",
					"w ∈ «geometricPicZero».carrier",
				},
				Conclusion: "«geometricPicZero».mul(x, «geometricPicZero».inv(c)) = w ⇔ " +
					"x = «geometricPicZero».mul(c, w)",
			},
			Derive(func(c *Argument) {
				x0, c0, w0 :=
					c.FixAs[picardClass]("x"), c.FixAs[picardClass]("c"), c.FixAs[picardClass]("w")
				given := c.Assume()
				groupOn := abelian_group.GroupOn.Read(abelian)
				c.Show(
					"cancel c and commute",
					By(
						given,
						At(group.MulInvCancelRightOn.Read(groupOn), c0, w0),
						At(group.InvMulCancelRightOn.Read(groupOn), c0, x0),
						At(abelian_group.CommOn.Read(abelian), c0, w0)))
			}))
		fibres := a.Have(
			"the points whose difference with b lies in the coset of r − b are finitely or cofinitely many",
			Statement{
				Binders:    "∀r:prod(set(A), set(A)).",
				Hypotheses: []string{"r ∈ «geometricClosedPoints»"},
				Conclusion: "finite( " +
					"    {p:prod(set(A), set(A)) | p ∈ «geometricClosedPoints» ∧ «cosetCondition»(b, r, p)}) ∨ " +
					"finite(«geometricClosedPoints» ∖ " +
					"    {p:prod(set(A), set(A)) | p ∈ «geometricClosedPoints» ∧ «cosetCondition»(b, r, p)})",
			},
			Derive(func(c *Argument) {
				r := c.FixAs[picDivPoint]("r")
				point := c.Assume()
				same := c.Have(
					"the two coset conditions agree at every closed point",
					Statement{
						Binders:    "∀p:prod(set(A), set(A)).",
						Hypotheses: []string{"p ∈ «geometricClosedPoints»"},
						Conclusion: "«cosetCondition»(b, r, p) ⇔ «pointCondition»(b, r, p)",
					},
					Derive(func(d *Argument) {
						p := d.FixAs[picDivPoint]("p")
						other := d.Assume()
						d.Iff()
						d.Forward(
							"the root of the quotient is the root of the coset",
							func(e *Argument, h Fact) {
								y, root := e.UnpackAs[picardClass](h, "y")
								e.Take(y)
								e.Show(
									"by the cancellation in the abelian group",
									By(
										other,
										point,
										root,
										pointClasses.At(p),
										pointClasses.At(r),
										cosets.At(e.Term("«pointClass»(b, p)"), e.Term("«pointClass»(b, r)"),
											e.Term("monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, y, l)")),
										At(group.PowIn.Read(abelian_group.GroupOn.Read(abelian)), y, l)))
							})
						d.Backward(
							"and conversely",
							func(e *Argument, h Fact) {
								z, root := e.UnpackAs[picardClass](h, "Z")
								e.Take(z)
								e.Show(
									"by the same cancellation",
									By(
										other,
										point,
										root,
										pointClasses.At(p),
										pointClasses.At(r),
										cosets.At(e.Term("«pointClass»(b, p)"), e.Term("«pointClass»(b, r)"),
											e.Term("monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Z, l)")),
										At(group.PowIn.Read(abelian_group.GroupOn.Read(abelian)), z, l)))
							})
					}))
				c.Show(
					"the classes of points fall into cosets finitely or cofinitely",
					By(
						base,
						point,
						pointClasses.At(r),
						same,
						At(geometric_curve.PointClassFibresConstructible.Read(x), b0, c.Term("«pointClass»(b, r)"), l),
						At(finite_set.FiniteOrCofiniteCongruence, c.Term("«geometricClosedPoints»"),
							c.Term("«cosetCondition»(b, r)"), c.Term("«pointCondition»(b, r)")),
						At(
							finite_set.FiniteOrCofiniteComplement,
							c.Term("«geometricClosedPoints»"),
							c.Term("«cosetCondition»(b, r)"))))
			}))
		curve := a.Have(
			"the geometric function field is a field and a curve over the line with infinitely many constants",
			"field_on(«geometricFunctionField») ∧ "+
				"curve_over_line(«geometricFunctionField», "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    X.coordinate, "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    «geometricOverlap») ∧ "+
				"infinite(algebraic_elements(X.ambient, X.constants))",
			By(
				smooth_curve.GeometricCurveAmbientClosed.Read(x),
				smooth_curve.GeometricCurveFunctionsSubfield.Read(x),
				smooth_curve.GeometricCurveSmooth.Read(x),
				smooth_curve.SmoothFiniteFieldCurveDef,
				At(curve_constant_extension.CurveChartsInField.Read(ambient),
					a.Term("X.functions"), a.Term("X.constants"), a.Term("X.chart0"), a.Term("X.chart1"),
					a.Term("X.overlap"), a.Term("X.coordinate")),
				At(geometric_curve.GeometricCurveOverLine.Read(ambient),
					a.Term("X.functions"), a.Term("X.constants"), a.Term("X.chart0"), a.Term("X.chart1"),
					a.Term("X.overlap"), a.Term("X.coordinate")),
				At(finite_field.AlgebraicElementsInfinite.Read(ambient), a.Term("X.constants"))))
		regular := a.Have(
			"the closed points are its regular points",
			Statement{
				Binders:    "∀S:prod(set(A), set(A)).",
				Hypotheses: []string{"S ∈ «geometricClosedPoints»"},
				Conclusion: "biaffine_regular_point(field_ring(«geometricFunctionField»), " +
					"    algebraic_elements(X.ambient, X.constants), " +
					"    «geometricChart0», " +
					"    «geometricChart1», " +
					"    «geometricOverlap», " +
					"    S)",
			},
			Simp(Rev(field.RestrictFieldRing)),
			By(geometric_curve.GeometricPointsRegular.Read(x)))
		kernel := a.Have(
			"at each point p of a finite set of closed points a "+
				"principal divisor is −(ℓk + 1) at p and zero at the others",
			Statement{
				Binders: "∀E:set(prod(set(A), set(A))).",
				Hypotheses: []string{
					"finite(E)",
					"E ⊆ «geometricClosedPoints»",
				},
				Conclusion: "∀p:prod(set(A), set(A)). " +
					"    p ∈ E ⇒ " +
					"    ∃k:num. ∃W:(prod(set(A), set(A)) → int). " +
					"        W ∈ «degreeZero» ∧ " +
					"        «divisorClass»(W) = «geometricPicZero».one ∧ " +
					"        W(p) = -&(l * k + 1) ∧ " +
					"        (∀q:prod(set(A), set(A)). q ∈ E ∧ q ≠ p ⇒ W(q) = &0)",
			},
			Derive(func(c *Argument) {
				E := c.FixAs[Set[picDivPoint]]("E")
				given := c.Assume()
				p := c.FixAs[picDivPoint]("p")
				member := c.Assume()
				positive := c.Have(
					"ℓ is positive",
					"0 < l",
					ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
				onE := c.Have(
					"the points of E are regular",
					Statement{
						Binders:    "∀S:prod(set(A), set(A)).",
						Hypotheses: []string{"S ∈ E"},
						Conclusion: "biaffine_regular_point(field_ring(«geometricFunctionField»), " +
							"    algebraic_elements(X.ambient, X.constants), " +
							"    «geometricChart0», " +
							"    «geometricChart1», " +
							"    «geometricOverlap», " +
							"    S)",
					},
					BySets(given, regular))
				k, v, pole := c.Obtain2As[Nat, A](
					"a function v with a pole of order ℓk + 1 at p and none at the other points of E",
					"∃k:num. ∃v:A. "+
						"    v ∈ «geometricFunctionField».carrier ∧ "+
						"    v ≠ «geometricFunctionField».zero ∧ "+
						"    regular_point_order(field_ring(«geometricFunctionField»), "+
						"        «geometricChart0», "+
						"        «geometricChart1», "+
						"        p, "+
						"        v) = "+
						"    -&(l * k + 1) ∧ "+
						"    (∀S:prod(set(A), set(A)). "+
						"        S ∈ E ∧ S ≠ p ⇒ "+
						"        regular_point_order(field_ring(«geometricFunctionField»), "+
						"            «geometricChart0», "+
						"            «geometricChart1», "+
						"            S, "+
						"            v) = "+
						"        &0)",
					By(
						curve,
						given,
						onE,
						member,
						positive,
						At(regular_point.PoleAtPointUnitElsewhere, c.Term("«geometricFunctionField»"),
							c.Term("algebraic_elements(X.ambient, X.constants)"), c.Term("«geometricChart0»"),
							c.Term("«geometricChart1»"), c.Term("«geometricOverlap»"), c.Term("X.coordinate"), E, p, l)),
					Named("k", "v"))
				c.Take(k)
				c.Take(c.Term("λP:prod(set(A), set(A)). «principalDivisor»(v, P)"))
				c.Show(
					"its divisor is principal, of degree zero and class one",
					By(
						pole,
						member,
						given,
						classes[3].At(v),
						field.RestrictFieldDef,
						At(field.RestrictFieldRing, c.Term("X.ambient"), c.Term("«geometricField»")),
						set_basic.SubsetDef))
			}))
		onto := a.Have(
			"every class of degree zero is the class of a divisor of degree zero",
			"«geometricPicZero».carrier ⊆ image(«divisorClass», «degreeZero»)",
			By(classes[2], set_order.SubsetRefl))
		roots := a.Have(
			"so every class of degree zero is an ℓ-th power",
			Statement{
				Binders:    "∀C:set(prod(set(A), set(A))).",
				Hypotheses: []string{"C ∈ «geometricPicZero».carrier"},
				Conclusion: "∃Y:set(prod(set(A), set(A))). " +
					"    Y ∈ «geometricPicZero».carrier ∧ " +
					"    monoid_pow(«geometricPicZero».mul, «geometricPicZero».one, Y, l) = C",
			},
			Derive(func(b *Argument) {
				C := b.FixAs[picardClass]("C")
				in := b.Assume()
				b.Show(
					"the classes of degree zero are ℓ-divisible",
					By(
						prime,
						abelian,
						rank[0],
						base,
						classes[1],
						onto,
						fibres,
						kernel,
						in,
						geometric_curve.GeometricPicZeroUnion.Read(x),
						geometric_curve.GeometricPointsRegular.Read(x),
						At(
							tate_module.CofiniteFibreDivisible,
							a.Term("«geometricPicZero»"),
							a.Term("«geometricClosedPoints»"),
							b0,
							a.Term("«divisorClass»"),
							l,
							C)))
			}))
		pic := a.TermAs[group.GroupOps[picardClass]]("«geometricPicZero»")
		layers := a.Have(
			"its ℓ-power torsion layers are the cyclic power groups of rank twice the genus",
			"∀r:num. "+
				"    group_isomorphic(«geometricPicZeroTorsion»(l ^ r), cyclic_power_group(l ^ r, 2 * «genus»))",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				b.Show(
					"a divisible abelian group whose Tate module has rank 2g has these torsion layers",
					By(
						abelian,
						prime,
						rank[0],
						rank[1],
						roots,
						tate_module.DivisibleTorsionLayers.At(pic, l, b.TermAs[Nat]("2 * «genus»"), r)))
			}))
		a.Show(
			"the classes of degree zero have ℓ-th roots and these torsion layers",
			By(roots, layers))
	}),
	Reading: "The divisibility is proved on the curve, from the constructibility of " +
		"the fibres of P ↦ [P − Q] modulo ℓ-th powers, and not from a Jacobian. It is " +
		"what makes the cohomology with finite coefficients free: the rank of the Tate " +
		"module alone would not exclude a finite summand. At r = 0 both groups are trivial.",
})}
