// rear_value.go — the value of a context at a radius as the radius grows: for
// legs with finitely many labels it is convex in the radius and bounded, the
// rear reference growing linearly, and the value at the radius does not
// increase and stays bounded below, so it tends to the cone value, which lies
// below each of its values.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeBackedValueConvexBounded — for a context whose legs have finitely many labels the value at
// the radius r is convex in r > 0 and stays between two constants. By ConeBackedPlacement it is p
// at one tensor F placed at the sites of the legs and at r times fixed points, less the rear
// reference, which is r times the reference at the radius one (plane_sector.RearWidthScale); p at a placed
// tensor is jointly convex in the placement (tensor_functional.TensorFunctionalConvexity), so the value at the radius
// is convex. The context at r lies halfway between the legs at twice their sites with the rear taps
// at the origin and the legs at the origin with the rear taps at 2r; the legs at the origin with
// the rear taps at r/2 lie halfway between the context at r and the legs at minus their sites with
// the rear taps at the origin. Convexity along these two segments ties the value to the value with
// the legs at the origin, which ConeOriginValueBounded bounds above and below.
var ConeBackedValueConvexBounded = coneBackedValueConvexBoundedThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedValueConvexBounded",
	Key:  "prop_2748e17520202c44",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
		},
		Conclusion: "real_convex_on({r:real | &0 < r}, λr:real. cone_backed_value(K, p, C, r)) ∧ " +
			"(∃c d:real. ∀r:real. " +
			"    &0 < r ⇒ c ≤ cone_backed_value(K, p, C, r) ∧ cone_backed_value(K, p, C, r) ≤ d)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		functional Fact,
		context cone_context.ConeContextFact[on.K],
		finiteLegs Fact,
	) {
		I, F, _, placement := a.Unpack3As[Set[Nat], SiteTensor[A, Nat], Fun[Nat, Fun[Nat, Real]]](
			GroupPremises(functional, context, finiteLegs, ConeBackedPlacement.At(K, ν, p, C)),
			"I",
			"F",
			"e")
		placed := a.Conjuncts(
			placement,
			"F is a tensor on I",
			"F is nonzero",
			"the fixed points lie in the plane",
			"p at the tensor with rear taps of C placed by z is p at F placed by z and r")
		_, _, originBounds := a.Unpack2As[Real, Real](
			GroupPremises(functional, context, finiteLegs, ConeOriginValueBounded.At(K, ν, p, C)),
			"c",
			"d")
		site := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site")
		origin := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("λj:num. λk:num. &0")
		placedInPlane := a.Have(
			"placing the legs in the plane places every index of F in the plane",
			Statement{
				Binders:    "∀z:(num → num → real). ∀r:real. ∀i:num.",
				Hypotheses: []string{"∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane"},
				Conclusion: "(λk:num. COND(i < C.legs, z(i, k), r * e(i, k))) ∈ vec_plane",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("z")
				r := b.FixAs[Real]("r")
				i := b.FixAs[Nat]("i")
				legs := b.Assume()
				b.Cases(b.Term("i < C.legs"))
				b.When(
					"a leg sits where z puts it",
					func(c *Argument, leg Fact) {
						c.Show(
							"in the plane",
							By(legs.At(i), leg))
					})
				b.Otherwise(
					"any other index sits at r times its fixed point",
					func(c *Argument, rear Fact) {
						c.Show(
							"r times a point of the plane, in the plane",
							By(rear, euclidean.PlaneScale.At(r, c.TermAs[Fun[Nat, Real]]("e(i)")), placed[2].At(i)))
					})
			}))
		convexPlaced := a.Have(
			"p at F placed is convex as the legs and the radius move together",
			Statement{
				Binders: "∀z w u:(num → num → real). ∀r s t:real.",
				Hypotheses: []string{
					"∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane ∧ w(j) ∈ vec_plane",
					"∀j k:num. j < C.legs ⇒ u(j, k) = (&1 - t) * z(j, k) + t * w(j, k)",
					"&0 ≤ t",
					"t ≤ &1",
				},
				Conclusion: "p(site_group(field_ring(K), " +
					"        F, " +
					"        λi:num. λk:num. COND(i < C.legs, u(i, k), ((&1 - t) * r + t * s) * e(i, k)))) ≤ " +
					"(&1 - t) * " +
					"p(site_group(field_ring(K), F, λi:num. λk:num. COND(i < C.legs, z(i, k), r * e(i, k)))) + " +
					"t * p(site_group(field_ring(K), F, λi:num. λk:num. COND(i < C.legs, w(i, k), s * e(i, k))))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("z")
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("w")
				b.FixAs[Fun[Nat, Fun[Nat, Real]]]("u")
				b.FixAs[Real]("r")
				b.FixAs[Real]("s")
				t := b.FixAs[Real]("t")
				given := b.Conjuncts(
					b.Assume(),
					"z and w place the legs in the plane",
					"u places each leg the fraction t of the way from z to w",
					"t is nonnegative",
					"t is at most one")
				mixed := b.Have(
					"placing the legs by u and the rear taps at the mixed radius is the mix of the two placements",
					"(λi:num. λk:num. COND(i < C.legs, u(i, k), ((&1 - t) * r + t * s) * e(i, k))) = "+
						"(λi:num. λk:num. "+
						"    (&1 - t) * COND(i < C.legs, z(i, k), r * e(i, k)) + "+
						"    t * COND(i < C.legs, w(i, k), s * e(i, k)))",
					Funext(),
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						k := c.FixAs[Nat]("k")
						c.Cases(c.Term("i < C.legs"))
						c.When(
							"a leg sits at u, the mix of its places",
							func(d *Argument, leg Fact) {
								d.Show(
									"by the choice of u",
									ByArith(given[1].At(i, k), leg))
							})
						c.Otherwise(
							"a rear tap sits at the mixed radius times its point",
							func(d *Argument, rear Fact) {
								d.Show(
									"which is the mix of the two radii times it",
									ByArith(rear))
							})
					}))
				inPlane := b.Have(
					"both placements put the indices of F in the plane",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ I"},
						Conclusion: "(λk:num. COND(i < C.legs, z(i, k), r * e(i, k))) ∈ vec_plane ∧ " +
							"(λk:num. COND(i < C.legs, w(i, k), s * e(i, k))) ∈ vec_plane",
					},
					By(placedInPlane, given[0]))
				b.Show(
					"p at a placed tensor is convex in the placement",
					By(
						inPlane,
						mixed,
						given[3],
						given[2],
						placed[1],
						placed[0],
						functional,
						tensor_functional.TensorFunctionalConvexity.At(
							K,
							ν,
							p,
							I,
							F,
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("λi:num. λk:num. COND(i < C.legs, z(i, k), r * e(i, k))"),
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("λi:num. λk:num. COND(i < C.legs, w(i, k), s * e(i, k))"),
							t)))
			}))
		legsInPlane := cone_context.ConeLegsInPlane.Read(context)
		atOwnSites := a.Have(
			"a context placed at its own sites is itself",
			"cone_place(C, C.site) = C",
			By(cone_context.ConePlaceDef, cone_context.ConeContextData.Ext))
		rearLinear := a.Have(
			"the rear reference at r is r times the rear reference at the radius one",
			"∀r:real. &0 < r ⇒ cone_rear_reference(C, r) = r * cone_rear_reference(C, &1)",
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				positive := b.Assume()
				termwise := b.Have(
					"term by term, the width grows linearly",
					"∀i:num. "+
						"    log(&card(C.alphabet(i))) * "+
						"    plane_width({λk:num. &0} ∪ sector_rear_points(C.sector(i), r)) = "+
						"    r * "+
						"    (log(&card(C.alphabet(i))) * plane_width({λk:num. &0} ∪ sector_rear_points(C.sector(i), &1)))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Show(
							"by RearWidthScale",
							ByArith(positive, plane_sector.RearWidthScale.At(c.TermAs[Prod[Real, Real]]("C.sector(i)"), r)))
					}))
				b.Show(
					"so the sums",
					Simp(Fwd(ConeRearReferenceDef)),
					By(termwise, real_sum.ScalarLeft, real_sum.CongruenceEverywhere))
			}))
		value := a.Have(
			"the value at r is p at F placed at the sites of the "+
				"legs and at r, less r times the rear reference at one",
			Statement{
				Binders:    "∀r:real.",
				Hypotheses: []string{"&0 < r"},
				Conclusion: "cone_backed_value(K, p, C, r) = " +
					"p(site_group(field_ring(K), F, λi:num. λk:num. COND(i < C.legs, C.site(i, k), r * e(i, k)))) - " +
					"r * cone_rear_reference(C, &1)",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				positive := b.Assume()
				b.Show(
					"by the placement and the linear rear reference",
					ByArith(
						placed[3].At(site, r),
						rearLinear.At(r),
						positive,
						legsInPlane,
						atOwnSites,
						ConeBackedValueDef))
			}))
		placedReference := a.Have(
			"moving the legs keeps the variables, their alphabets and their sectors, so the rear reference",
			"∀r:real. cone_rear_reference(cone_place(C, λj:num. λk:num. &0), r) = cone_rear_reference(C, r)",
			Simp(Fwd(ConeRearReferenceDef), Fwd(cone_context.ConePlaceDef)),
			Basic())
		originValue := a.Have(
			"with the legs at the origin the value at r is p at F placed "+
				"at the origin and at r, less r times the rear reference at one",
			Statement{
				Binders:    "∀r:real.",
				Hypotheses: []string{"&0 < r"},
				Conclusion: "cone_backed_value(K, p, cone_place(C, λj:num. λk:num. &0), r) = " +
					"p(site_group(field_ring(K), F, λi:num. λk:num. COND(i < C.legs, &0, r * e(i, k)))) - " +
					"r * cone_rear_reference(C, &1)",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				positive := b.Assume()
				b.Show(
					"by the placement, the placed context keeping its rear reference",
					ByArith(
						placed[3].At(origin, r),
						placedReference.At(r),
						rearLinear.At(r),
						positive,
						euclidean.OriginInPlane,
						ConeBackedValueDef))
			}))
		a.Show(
			"the value at the radius is convex and bounded",
			SplitConj(
				Case(
					"the value is convex: p at F placed is convex in the radius and the rear reference is linear",
					Unfold(real_convex.RealConvexOnDef),
					Derive(func(b *Argument) {
						x := b.FixAs[Real]("x")
						y := b.FixAs[Real]("y")
						t := b.FixAs[Real]("t")
						given := b.Conjuncts(
							b.Assume(),
							"x is positive",
							"y is positive",
							"t is nonnegative",
							"t is at most one")
						between := b.Have(
							"so is the point between them",
							"&0 < t * x + (&1 - t) * y",
							ByArith(
								given[0],
								given[1],
								given[2],
								given[3],
								real_order_ring.LessEqMulLeft.At(y, t, b.TermAs[Real]("&1"))))
						still := b.Have(
							"the legs stay at their sites along the way",
							"∀j k:num. j < C.legs ⇒ C.site(j, k) = (&1 - t) * C.site(j, k) + t * C.site(j, k)",
							ByArith())
						b.Show(
							"p at F placed is convex in the radius and the rear reference is linear in it",
							ByArith(
								convexPlaced.At(site, site, site, y, x, t),
								still,
								legsInPlane,
								value.At(x),
								value.At(y),
								value.At(b.TermAs[Real]("t * x + (&1 - t) * y")),
								given[3],
								given[2],
								given[0],
								given[1],
								between))
					})),
				Case(
					"the value is bounded: halfway placements tie it to the value with the legs at the origin",
					Derive(func(b *Argument) {
						outward := b.Have(
							"twice the sites and the origin lie in the plane",
							"∀j:num. j < C.legs ⇒ (λk:num. &2 * C.site(j, k)) ∈ vec_plane ∧ (λk:num. &0) ∈ vec_plane",
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								leg := c.Assume()
								c.Show(
									"twice the site, and the origin",
									By(
										euclidean.PlaneScale.At(c.TermAs[Real]("&2"), c.TermAs[Fun[Nat, Real]]("C.site(j)")),
										legsInPlane.At(j),
										leg,
										euclidean.OriginInPlane))
							}))
						opposite := b.Have(
							"the sites and minus the sites lie in the plane",
							"∀j:num. j < C.legs ⇒ C.site(j) ∈ vec_plane ∧ (λk:num. -C.site(j, k)) ∈ vec_plane",
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								leg := c.Assume()
								vanishes := c.Have(
									"minus the site vanishes where the site does, from the index two on",
									"∀k:num. 2 ≤ k ⇒ -C.site(j, k) = &0",
									ByArith(
										leg,
										legsInPlane.At(j),
										At(
											vec_space.VecDef, c.TermAs[Real]("&0"), c.TermAs[Nat]("2"), c.TermAs[Fun[Nat, Real]]("C.site(j)"))))
								c.Show(
									"so minus the site is a vector of dimension 2, as the site is",
									By(leg, legsInPlane.At(j), vanishes, vec_space.VecDef))
							}))
						// Below: twice c, less p at F with the legs at minus their sites and the
						// rear taps at the origin. Above: half p at F with the legs at twice their
						// sites and the rear taps at the origin, and half d.
						b.Take(b.TermAs[Real](
							"&2 * c - " +
								"p(site_group(field_ring(K), F, λi:num. λk:num. COND(i < C.legs, -C.site(i, k), &0 * e(i, k))))"))
						b.Take(b.TermAs[Real](
							"p(site_group(field_ring(K), " +
								"        F, " +
								"        λi:num. λk:num. COND(i < C.legs, &2 * C.site(i, k), &0 * e(i, k)))) / " +
								"&2 + " +
								"d / &2"))
						r := b.FixAs[Real]("r")
						positive := b.Assume()
						half := b.TermAs[Real]("&1 / &2")
						zero := b.TermAs[Real]("&0")
						b.Show(
							"each side by convexity along one segment",
							SplitConj(
								Case(
									"from below: the legs at the origin at r/2 lie halfway "+
										"between C at r and the legs at minus their sites",
									Derive(func(c *Argument) {
										legsMeet := c.Have(
											"halfway between the sites and minus the sites is the origin",
											"∀j k:num. j < C.legs ⇒ &0 = (&1 - &1 / &2) * C.site(j, k) + &1 / &2 * -C.site(j, k)",
											ByArith())
										radiiMeet := c.Have(
											"halfway between r and 0 is r/2",
											"(&1 - &1 / &2) * r + &1 / &2 * &0 = r / &2",
											ByArith())
										middle := c.TermAs[Real]("r / &2")
										c.Show(
											"the value with the legs at the origin bounds C at r from below",
											ByArith(
												convexPlaced.At(
													site,
													c.TermAs[Fun[Nat, Fun[Nat, Real]]]("λj:num. λk:num. -C.site(j, k)"),
													origin,
													r,
													zero,
													half),
												legsMeet,
												opposite,
												value.At(r),
												originValue.At(middle),
												originBounds.At(middle),
												radiiMeet,
												positive))
									})),
								Case(
									"from above: C at r lies halfway between the legs at "+
										"twice their sites and the legs at the origin at 2r",
									Derive(func(c *Argument) {
										legsMeet := c.Have(
											"halfway between twice the sites and the origin are the sites",
											"∀j k:num. j < C.legs ⇒ C.site(j, k) = (&1 - &1 / &2) * (&2 * C.site(j, k)) + &1 / &2 * &0",
											ByArith())
										radiiMeet := c.Have(
											"halfway between 0 and 2r is r",
											"(&1 - &1 / &2) * &0 + &1 / &2 * (&2 * r) = r",
											ByArith())
										double := c.TermAs[Real]("&2 * r")
										c.Show(
											"the value with the legs at the origin at 2r bounds C at r from above",
											ByArith(
												convexPlaced.At(
													c.TermAs[Fun[Nat, Fun[Nat, Real]]]("λj:num. λk:num. &2 * C.site(j, k)"),
													origin,
													site,
													zero,
													double,
													half),
												legsMeet,
												outward,
												value.At(r),
												originValue.At(double),
												originBounds.At(double),
												radiiMeet,
												positive))
									}))))
					}))))
	}),
})}

// ConeRearValueDecreasing — the value of a context at the radius r does not increase as r grows,
// and is bounded below over all positive radii. From a level N on the truncations are contexts
// whose legs have finitely many labels; the value of each is convex in the radius and bounded
// (ConeBackedValueConvexBounded), so it does not increase (ConvexBoundedAboveDecreasing). At each
// radius the value of the context is the limit of the values of the truncations from N on
// (ConeTruncationLevels), so it does not increase either, and it is at least the value of the
// level N, which is bounded below.
var ConeRearValueDecreasing = coneRearValueDecreasingThm{family.Add(registry.ProofEntry{
	Name: "ConeRearValueDecreasing",
	Key:  "prop_99e8f0ae70e793a2",
	Reading: "The value of a context at the radius r, the supremum over its " +
		"truncations of the value with the rear reference subtracted, does not " +
		"increase as the radius grows, and is bounded below over all positive radii.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "(∀r s:real. " +
			"    &0 < r ∧ r ≤ s ⇒ cone_rear_value(K, p, C, s) ≤ cone_rear_value(K, p, C, r)) ∧ " +
			"(∃b:real. ∀r:real. &0 < r ⇒ b ≤ cone_rear_value(K, p, C, r))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		functional, context Fact,
	) {
		N, levels := a.ObtainAs[Nat](
			"a level N from which the truncations are contexts whose values rise to the value of C",
			"∃N:num. "+
				"    (∀n:num. N ≤ n ⇒ cone_context_on(K, ν, cone_truncate(K, n, C))) ∧ "+
				"    (∀n m:num. ∀r:real. "+
				"        N ≤ n ∧ n ≤ m ⇒ "+
				"        cone_backed_value(K, p, cone_truncate(K, n, C), r) ≤ "+
				"        cone_backed_value(K, p, cone_truncate(K, m, C), r)) ∧ "+
				"    (∀n:num. ∀r:real. "+
				"        N ≤ n ⇒ "+
				"        cone_backed_value(K, p, cone_truncate(K, n, C), r) ≤ cone_rear_value(K, p, C, r)) ∧ "+
				"    (∀r:real. "+
				"        (λn:num. cone_backed_value(K, p, cone_truncate(K, n, C), r)) ⟶ "+
				"        cone_rear_value(K, p, C, r))",
			By(functional, context, ConeTruncationLevels.At(K, ν, p, C)))
		level := a.Conjuncts(
			levels,
			"from N on the truncations are contexts",
			"from N on their values rise with the level",
			"from N on each value is at most the value of C",
			"at each radius the values converge to the value of C")
		finiteLegs := a.Have(
			"a truncation has finitely many labels on every leg",
			"∀n:num. cone_finite_legs(cone_truncate(K, n, C))",
			Unfold(cone_context.ConeFiniteLegsDef),
			By(cone_context.ConeTruncateDef, cone_context.ConeBodyDef, tensor_family.SiteTruncateLabelsFinite))
		convexBounded := a.Have(
			"from N on the value of a truncation at the radius is convex in the radius and bounded",
			Statement{
				Binders:    "∀n:num.",
				Hypotheses: []string{"N ≤ n"},
				Conclusion: "real_convex_on({r:real | &0 < r}, " +
					"    λr:real. cone_backed_value(K, p, cone_truncate(K, n, C), r)) ∧ " +
					"(∃c d:real. ∀r:real. " +
					"    &0 < r ⇒ " +
					"    c ≤ cone_backed_value(K, p, cone_truncate(K, n, C), r) ∧ " +
					"    cone_backed_value(K, p, cone_truncate(K, n, C), r) ≤ d)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				later := b.Assume()
				b.Show(
					"a truncation is a context whose legs have finitely many labels",
					By(
						finiteLegs.At(n),
						level[0].At(n),
						later,
						functional,
						ConeBackedValueConvexBounded.At(K, ν, p, b.TermAs[ConeContext[A]]("cone_truncate(K, n, C)"))))
			}))
		decreasing := a.Have(
			"so from N on the value of a truncation does not increase with the radius",
			Statement{
				Binders: "∀n:num. ∀r s:real.",
				Hypotheses: []string{
					"N ≤ n",
					"&0 < r",
					"r ≤ s",
				},
				Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, C), s) ≤ " +
					"cone_backed_value(K, p, cone_truncate(K, n, C), r)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				r := b.FixAs[Real]("r")
				s := b.FixAs[Real]("s")
				given := b.Conjuncts(
					b.Assume(),
					"n is at least N",
					"r is positive",
					"r is at most s")
				b.Show(
					"a convex function bounded above on the half-line does not increase",
					By(
						convexBounded.At(n),
						given[0],
						given[1],
						given[2],
						real_convex.ConvexBoundedAboveDecreasing.At(
							b.TermAs[Fun[Real, Real]]("λr:real. cone_backed_value(K, p, cone_truncate(K, n, C), r)"),
							r,
							s)))
			}))
		a.Show(
			"the value at the radius does not increase and stays above the bound of the level N",
			SplitConj(
				Case(
					"the value at s is the limit of values at most those at r, whose limit is the value at r",
					Derive(func(b *Argument) {
						r := b.FixAs[Real]("r")
						s := b.FixAs[Real]("s")
						given := b.Assume()
						compared := b.Have(
							"from N on the value of a truncation at s is at most its value at r",
							Statement{
								Binders:    "∀n:num.",
								Hypotheses: []string{"N ≤ n"},
								Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, C), s) ≤ " +
									"cone_backed_value(K, p, cone_truncate(K, n, C), r)",
							},
							By(decreasing, given))
						b.Show(
							"so the limits compare",
							By(
								level[3].At(s),
								level[3].At(r),
								compared,
								real_sequences.LimitLessEq.At(
									b.TermAs[Fun[Nat, Real]]("λn:num. cone_backed_value(K, p, cone_truncate(K, n, C), s)"),
									b.TermAs[Fun[Nat, Real]]("λn:num. cone_backed_value(K, p, cone_truncate(K, n, C), r)"),
									b.TermAs[Real]("cone_rear_value(K, p, C, s)"),
									b.TermAs[Real]("cone_rear_value(K, p, C, r)"),
									N)))
					})),
				Case(
					"the lower bound of the level N bounds the value at every radius",
					Derive(func(b *Argument) {
						c, lowered := b.UnpackAs[Real](
							b.Have(
								"the value of the level N is bounded below",
								"∃c:real. ∀r:real. &0 < r ⇒ c ≤ cone_backed_value(K, p, cone_truncate(K, N, C), r)",
								By(convexBounded.At(N), nat_order.LessEqRefl)),
							"c")
						b.Take(c)
						r := b.FixAs[Real]("r")
						positive := b.Assume()
						b.Show(
							"the value at r is at least the value of the level N there",
							ByArith(level[2].At(N, r), lowered.At(r), positive, nat_order.LessEqRefl))
					}))))
	}),
})}

// ConeValueLimit — the value of a context at the radius r tends, as r grows, to the cone value,
// which lies below each of those values: the value does not increase in r and is bounded below
// over r > 0 (ConeRearValueDecreasing), so it has a limit at +∞, the chosen limit is one, and a
// function that does not increase stays above its limit.
var ConeValueLimit = coneValueLimitThm{family.Add(registry.ProofEntry{
	Name: "ConeValueLimit",
	Key:  "prop_8680b1fa7cc804",
	Reading: "The cone value of a context is the finite limit " +
		"of its values at the radius r, and lies below each of them.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "(λr:real. cone_rear_value(K, p, C, r)) ⟶ cone_value(K, p, C) (at +∞) ∧ " +
			"(∀r:real. &0 < r ⇒ cone_value(K, p, C) ≤ cone_rear_value(K, p, C, r))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		functional, context Fact,
	) {
		rear := a.TermAs[Fun[Real, Real]]("λr:real. cone_rear_value(K, p, C, r)")
		zero := a.TermAs[Real]("&0")
		value := a.Conjuncts(
			GroupPremises(functional, context, ConeRearValueDecreasing.At(K, ν, p, C)),
			"the value at the radius r does not increase as r grows",
			"and is bounded below over r > 0")
		b, floor := a.UnpackAs[Real](value[1], "b")
		converges := a.Have(
			"so it has a limit at +∞",
			"∃l:real. (λr:real. cone_rear_value(K, p, C, r)) ⟶ l (at +∞)",
			By(value[0], floor, At(real_function_limits.DecreasingLimitAtPosInfinity, rear, zero, b)))
		limit := a.Have(
			"the cone value, the limit the definition chooses, is one",
			"(λr:real. cone_rear_value(K, p, C, r)) ⟶ cone_value(K, p, C) (at +∞)",
			By(converges, ConeValueDef))
		a.Show(
			"and it lies below each value, the value not increasing",
			By(
				value[0],
				limit,
				At(
					real_function_limits.DecreasingAboveLimitAtPosInfinity,
					rear,
					zero,
					a.TermAs[Real]("cone_value(K, p, C)"))))
	}),
})}
