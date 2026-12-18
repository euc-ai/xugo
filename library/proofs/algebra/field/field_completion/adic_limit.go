// adic_limit.go — limits in a field with an integer valuation: a sequence
// converges to y exactly when a(i) − y is null; the limit is unique, limits
// add, subtract and multiply, and a convergent sequence is Cauchy.

package field_completion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicConvergesNull — a sequence of F converges to y exactly when y lies in F
// and a(i) − y is null: y − a(i) and a(i) − y are negatives of each other,
// and a ball holds the negatives of its points.
var AdicConvergesNull = adicConvergesNullThm{family.Add(registry.ProofEntry{
	Name: "AdicConvergesNull",
	Key:  "prop_85e485c8194e56d3",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex). ∀y:complex.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ F.carrier",
		},
		Conclusion: "adic_converges(F, w, a, y) ⇔ " +
			"y ∈ F.carrier ∧ (λi:num. F.sub(a(i), y)) ∈ adic_null(F, w)",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a *Arrow[Nat, Complex],
			y *Expr[Complex],
			h Fact,
		) {
			parts := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in F")
			flip := arg.Have(
				"a ball holding u − v holds v − u",
				Statement{
					Binders:    "∀u v:complex. ∀n:num.",
					Hypotheses: []string{"u ∈ F.carrier", "v ∈ F.carrier", "F.sub(u, v) ∈ adic_ball(F, w, n)"},
					Conclusion: "F.sub(v, u) ∈ adic_ball(F, w, n)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Complex]("u")
					b.FixAs[Complex]("v")
					n := b.FixAs[Nat]("n")
					in := b.Conjuncts(
						b.Assume(),
						"u lies in F",
						"v lies in F",
						"u − v lies in the ball")
					negative := b.Have(
						"v − u is −(u − v)",
						"F.sub(v, u) = F.neg(F.sub(u, v))",
						ByArith(F, in[0], in[1]))
					b.Do(negative.Rw())
					d := b.TermAs[Complex]("F.sub(u, v)")
					b.Show(
						"the ball holds negatives",
						By(parts[0], in[2], AdicBallClosed.Read(F).At(w, n, d, d)))
				}))
			ring := field.RingOn.Read(F)
			arg.Iff()
			arg.Forward(
				"y − a(i) eventually in each ball puts a(i) − y there",
				func(b *Argument, converges Fact) {
					limit := b.Conjuncts(
						b.Unfolded(converges, AdicConvergesDef),
						"y lies in F",
						"y − a(i) eventually lies in each ball")
					terms := b.Have(
						"every a(i) − y lies in F",
						"∀i:num. F.sub(a(i), y) ∈ F.carrier",
						By(limit[0], parts[1], comm_ring.SubIn.Read(ring)))
					near := b.Have(
						"a(i) − y lies eventually in each ball",
						"∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ F.sub(a(i), y) ∈ adic_ball(F, w, n)",
						Derive(func(c *Argument) {
							n := c.FixAs[Nat]("n")
							m, close := c.UnpackAs[Nat](limit[1].At(n), "m")
							c.Take(m)
							i := c.FixAs[Nat]("i")
							late := c.Assume()
							c.Show(
								"y − a(i) lies in the ball",
								By(late, close.At(i), limit[0], parts[1].At(i), flip.At(y, a.Apply(i), n)))
						}))
					b.Show(
						"y lies in F, and a − y is null",
						Simp(Fwd(AdicNullDef)),
						By(limit[0], terms, near))
				})
			arg.Backward(
				"a(i) − y eventually in each ball puts y − a(i) there",
				func(b *Argument, null Fact) {
					given := b.Conjuncts(
						null,
						"y lies in F",
						"a − y is null")
					toY := NullParts(b, given[1])
					near := b.Have(
						"y − a(i) lies eventually in each ball",
						"∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ F.sub(y, a(i)) ∈ adic_ball(F, w, n)",
						Derive(func(c *Argument) {
							n := c.FixAs[Nat]("n")
							m, close := c.UnpackAs[Nat](toY[1].At(n), "m")
							c.Take(m)
							i := c.FixAs[Nat]("i")
							late := c.Assume()
							c.Show(
								"a(i) − y lies in the ball",
								By(late, close.At(i), given[0], parts[1].At(i), flip.At(a.Apply(i), y, n)))
						}))
					b.Show(
						"y lies in F, and y − a(i) lies eventually in each ball",
						Simp(Fwd(AdicConvergesDef)),
						By(given[0], near))
				})
		}),
})}

// AdicLimitUnique — a sequence of F has at most one limit: were y ≠ z both
// limits, z − y would lie in every ball about zero.
var AdicLimitUnique = adicLimitUniqueThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitUnique",
	Key:  "prop_c60e6b9ef2846733",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex). ∀y z:complex.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ F.carrier",
			"adic_converges(F, w, a, y)",
			"adic_converges(F, w, a, z)",
		},
		Conclusion: "y = z",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a *Arrow[Nat, Complex],
			y, z *Expr[Complex],
			h Fact,
		) {
			given := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in F",
				"a converges to y",
				"a converges to z")
			atY := arg.Conjuncts(
				arg.Have(
					"y lies in F, and a − y is null",
					"y ∈ F.carrier ∧ (λi:num. F.sub(a(i), y)) ∈ adic_null(F, w)",
					By(given[0], given[1], given[2], AdicConvergesNull.Read(F).At(w, a, y))),
				"y lies in F",
				"a − y is null")
			atZ := arg.Conjuncts(
				arg.Have(
					"z lies in F, and a − z is null",
					"z ∈ F.carrier ∧ (λi:num. F.sub(a(i), z)) ∈ adic_null(F, w)",
					By(given[0], given[1], given[3], AdicConvergesNull.Read(F).At(w, a, z))),
				"z lies in F",
				"a − z is null")
			parts := []Fact{given[0], given[1], atY[0], atZ[0]}
			toY := NullParts(arg, atY[1])
			toZ := NullParts(arg, atZ[1])
			distinct := arg.SupposeNot()
			gap := arg.Have(
				"z − y is not zero",
				"F.sub(z, y) ≠ F.zero",
				ByArith(F, distinct, parts[2], parts[3]))
			bound := arg.Have(
				"its order is below |w(z − y)| + 1",
				"w(F.sub(z, y)) < &(num_of_int(abs(w(F.sub(z, y)))) + 1)",
				ByArith(int_embed.NumOfIntSection.At(arg.TermAs[Int]("abs(w(F.sub(z, y)))"))))
			radius := arg.TermAs[Nat]("num_of_int(abs(w(F.sub(z, y)))) + 1")
			_, nearY := arg.UnpackAs[Nat](toY[1].At(radius), "m₁")
			_, nearZ := arg.UnpackAs[Nat](toZ[1].At(radius), "m₂")
			late := arg.TermAs[Nat]("m₁ + m₂")
			past := arg.Have(
				"m₁ + m₂ is past both moduli",
				"m₁ ≤ m₁ + m₂ ∧ m₂ ≤ m₁ + m₂",
				ByArith())
			difference := arg.Have(
				"(a(i) − y) − (a(i) − z) lies in the ball of that radius",
				"F.sub(F.sub(a(m₁ + m₂), y), F.sub(a(m₁ + m₂), z)) ∈ "+
					"adic_ball(F, w, num_of_int(abs(w(F.sub(z, y)))) + 1)",
				By(
					F,
					parts[0],
					past,
					nearY.At(late),
					nearZ.At(late),
					AdicBallClosed.Read(F).At(
						w,
						radius,
						arg.TermAs[Complex]("F.sub(a(m₁ + m₂), y)"),
						arg.TermAs[Complex]("F.sub(a(m₁ + m₂), z)"))))
			same := arg.Have(
				"and that difference is z − y",
				"F.sub(F.sub(a(m₁ + m₂), y), F.sub(a(m₁ + m₂), z)) = F.sub(z, y)",
				ByArith(F, parts[1].At(late), parts[2], parts[3]))
			ball := arg.Conjuncts(
				arg.Unfolded(
					arg.Have(
						"so z − y lies in that ball",
						"F.sub(z, y) ∈ adic_ball(F, w, num_of_int(abs(w(F.sub(z, y)))) + 1)",
						By(difference, same)),
					AdicBallDef),
				"z − y lies in F",
				"z − y is zero or of order at least |w(z − y)| + 1")
			large := arg.Have(
				"z − y is not zero, so its order is at least |w(z − y)| + 1",
				"&(num_of_int(abs(w(F.sub(z, y)))) + 1) ≤ w(F.sub(z, y))",
				By(gap, ball[1]))
			arg.Show(
				"an order above itself",
				ByArith(bound, large))
		}),
})}

// AdicLimitSum — the limit of a sum is the sum of the limits: (a(i) + b(i))
// − (y + z) is (a(i) − y) + (b(i) − z), and a ball holds the sum of two of
// its points.
var AdicLimitSum = adicLimitSumThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitSum",
	Key:  "prop_93e6ce1a156c4b7b",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a b:(num → complex). ∀y z:complex.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ F.carrier",
			"∀i:num. b(i) ∈ F.carrier",
			"adic_converges(F, w, a, y)",
			"adic_converges(F, w, b, z)",
		},
		Conclusion: "adic_converges(F, w, λi:num. F.add(a(i), b(i)), F.add(y, z))",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a, b *Arrow[Nat, Complex],
			y, z *Expr[Complex],
			h Fact,
		) {
			given := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in F",
				"b lies in F",
				"a converges to y",
				"b converges to z")
			atY := arg.Conjuncts(
				arg.Have(
					"y lies in F, and a − y is null",
					"y ∈ F.carrier ∧ (λi:num. F.sub(a(i), y)) ∈ adic_null(F, w)",
					By(given[0], given[1], given[3], AdicConvergesNull.Read(F).At(w, a, y))),
				"y lies in F",
				"a − y is null")
			atZ := arg.Conjuncts(
				arg.Have(
					"z lies in F, and b − z is null",
					"z ∈ F.carrier ∧ (λi:num. F.sub(b(i), z)) ∈ adic_null(F, w)",
					By(given[0], given[2], given[4], AdicConvergesNull.Read(F).At(w, b, z))),
				"z lies in F",
				"b − z is null")
			parts := []Fact{given[0], given[1], given[2], atY[0], atZ[0], atY[1], atZ[1]}
			toY := NullParts(arg, parts[5])
			toZ := NullParts(arg, parts[6])
			ring := field.RingOn.Read(F)
			terms := arg.Have(
				"the differences lie in F",
				"∀i:num. F.sub(F.add(a(i), b(i)), F.add(y, z)) ∈ F.carrier",
				By(comm_ring.SubIn.Read(ring), comm_ring.AddIn.Read(ring), parts[1], parts[2], parts[3], parts[4]))
			near := arg.Have(
				"past both moduli, the differences lie in the ball",
				"∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ F.sub(F.add(a(i), b(i)), F.add(y, z)) ∈ adic_ball(F, w, n)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					_, nearY := c.UnpackAs[Nat](toY[1].At(n), "m₁")
					_, nearZ := c.UnpackAs[Nat](toZ[1].At(n), "m₂")
					c.Take(c.TermAs[Nat]("m₁ + m₂"))
					i := c.FixAs[Nat]("i")
					late := c.Assume()
					past := c.Have(
						"i is past m₁ and m₂",
						"m₁ ≤ i ∧ m₂ ≤ i",
						ByArith(late))
					regroup := c.Have(
						"(a(i) + b(i)) − (y + z) is (a(i) − y) + (b(i) − z)",
						"F.sub(F.add(a(i), b(i)), F.add(y, z)) = F.add(F.sub(a(i), y), F.sub(b(i), z))",
						ByArith(F, parts[1].At(i), parts[2].At(i), parts[3], parts[4]))
					c.Show(
						"the ball holds the sum of two of its points",
						By(
							F,
							regroup,
							past,
							parts[0],
							nearY.At(i),
							nearZ.At(i),
							AdicBallClosed.Read(F).At(
								w,
								n,
								c.TermAs[Complex]("F.sub(a(i), y)"),
								c.TermAs[Complex]("F.sub(b(i), z)"))))
				}))
			null := arg.Have(
				"(a(i) + b(i)) − (y + z) is null",
				"(λi:num. F.sub(F.add(a(i), b(i)), F.add(y, z))) ∈ adic_null(F, w)",
				Simp(Fwd(AdicNullDef)),
				By(terms, near))
			sum := arg.TermAs[Fun[Nat, Complex]]("λi:num. F.add(a(i), b(i))")
			arg.Show(
				"so a + b converges to y + z",
				By(
					parts[0],
					parts[1],
					parts[2],
					parts[3],
					parts[4],
					null,
					comm_ring.AddIn.Read(ring),
					Read(AdicConvergesNull, F).At(w, sum, arg.TermAs[Complex]("F.add(y, z)"))))
		}),
})}

// AdicLimitDifference — the limit of a difference is the difference of the
// limits: (a(i) − b(i)) − (y − z) is (a(i) − y) − (b(i) − z), and a ball
// holds the difference of two of its points.
var AdicLimitDifference = adicLimitDifferenceThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitDifference",
	Key:  "prop_24c516ae1b9ff86b",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a b:(num → complex). ∀y z:complex.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ F.carrier",
			"∀i:num. b(i) ∈ F.carrier",
			"adic_converges(F, w, a, y)",
			"adic_converges(F, w, b, z)",
		},
		Conclusion: "adic_converges(F, w, λi:num. F.sub(a(i), b(i)), F.sub(y, z))",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a, b *Arrow[Nat, Complex],
			y, z *Expr[Complex],
			h Fact,
		) {
			given := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in F",
				"b lies in F",
				"a converges to y",
				"b converges to z")
			atY := arg.Conjuncts(
				arg.Have(
					"y lies in F, and a − y is null",
					"y ∈ F.carrier ∧ (λi:num. F.sub(a(i), y)) ∈ adic_null(F, w)",
					By(given[0], given[1], given[3], AdicConvergesNull.Read(F).At(w, a, y))),
				"y lies in F",
				"a − y is null")
			atZ := arg.Conjuncts(
				arg.Have(
					"z lies in F, and b − z is null",
					"z ∈ F.carrier ∧ (λi:num. F.sub(b(i), z)) ∈ adic_null(F, w)",
					By(given[0], given[2], given[4], AdicConvergesNull.Read(F).At(w, b, z))),
				"z lies in F",
				"b − z is null")
			parts := []Fact{given[0], given[1], given[2], atY[0], atZ[0], atY[1], atZ[1]}
			toY := NullParts(arg, parts[5])
			toZ := NullParts(arg, parts[6])
			ring := field.RingOn.Read(F)
			terms := arg.Have(
				"the differences lie in F",
				"∀i:num. F.sub(F.sub(a(i), b(i)), F.sub(y, z)) ∈ F.carrier",
				By(comm_ring.SubIn.Read(ring), parts[1], parts[2], parts[3], parts[4]))
			near := arg.Have(
				"past both moduli, the differences lie in the ball",
				"∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ F.sub(F.sub(a(i), b(i)), F.sub(y, z)) ∈ adic_ball(F, w, n)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					_, nearY := c.UnpackAs[Nat](toY[1].At(n), "m₁")
					_, nearZ := c.UnpackAs[Nat](toZ[1].At(n), "m₂")
					c.Take(c.TermAs[Nat]("m₁ + m₂"))
					i := c.FixAs[Nat]("i")
					late := c.Assume()
					past := c.Have(
						"i is past m₁ and m₂",
						"m₁ ≤ i ∧ m₂ ≤ i",
						ByArith(late))
					regroup := c.Have(
						"(a(i) − b(i)) − (y − z) is (a(i) − y) − (b(i) − z)",
						"F.sub(F.sub(a(i), b(i)), F.sub(y, z)) = F.sub(F.sub(a(i), y), F.sub(b(i), z))",
						ByArith(F, parts[1].At(i), parts[2].At(i), parts[3], parts[4]))
					c.Show(
						"the ball holds the difference of two of its points",
						By(
							F,
							regroup,
							past,
							parts[0],
							nearY.At(i),
							nearZ.At(i),
							AdicBallClosed.Read(F).At(
								w,
								n,
								c.TermAs[Complex]("F.sub(a(i), y)"),
								c.TermAs[Complex]("F.sub(b(i), z)"))))
				}))
			null := arg.Have(
				"(a(i) − b(i)) − (y − z) is null",
				"(λi:num. F.sub(F.sub(a(i), b(i)), F.sub(y, z))) ∈ adic_null(F, w)",
				Simp(Fwd(AdicNullDef)),
				By(terms, near))
			difference := arg.TermAs[Fun[Nat, Complex]]("λi:num. F.sub(a(i), b(i))")
			arg.Show(
				"so a − b converges to y − z",
				By(
					parts[0],
					parts[1],
					parts[2],
					parts[3],
					parts[4],
					null,
					comm_ring.SubIn.Read(ring),
					Read(AdicConvergesNull, F).At(w, difference, arg.TermAs[Complex]("F.sub(y, z)"))))
		}),
})}

// AdicLimitProduct — the limit of a product is the product of the limits:
// a(i)b(i) − yz is (a(i) − y)(b(i) − z) + y(b(i) − z) + z(a(i) − y), a sum
// of null sequences, each a Cauchy sequence times a null one.
var AdicLimitProduct = adicLimitProductThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitProduct",
	Key:  "prop_e0a351d3182c0b88",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a b:(num → complex). ∀y z:complex.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ F.carrier",
			"∀i:num. b(i) ∈ F.carrier",
			"adic_converges(F, w, a, y)",
			"adic_converges(F, w, b, z)",
		},
		Conclusion: "adic_converges(F, w, λi:num. F.mul(a(i), b(i)), F.mul(y, z))",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a, b *Arrow[Nat, Complex],
			y, z *Expr[Complex],
			h Fact,
		) {
			given := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in F",
				"b lies in F",
				"a converges to y",
				"b converges to z")
			atY := arg.Conjuncts(
				arg.Have(
					"y lies in F, and a − y is null",
					"y ∈ F.carrier ∧ (λi:num. F.sub(a(i), y)) ∈ adic_null(F, w)",
					By(given[0], given[1], given[3], AdicConvergesNull.Read(F).At(w, a, y))),
				"y lies in F",
				"a − y is null")
			atZ := arg.Conjuncts(
				arg.Have(
					"z lies in F, and b − z is null",
					"z ∈ F.carrier ∧ (λi:num. F.sub(b(i), z)) ∈ adic_null(F, w)",
					By(given[0], given[2], given[4], AdicConvergesNull.Read(F).At(w, b, z))),
				"z lies in F",
				"b − z is null")
			parts := []Fact{given[0], given[1], given[2], atY[0], atZ[0], atY[1], atZ[1]}
			u := arg.TermAs[Fun[Nat, Complex]]("λi:num. F.sub(a(i), y)")
			v := arg.TermAs[Fun[Nat, Complex]]("λi:num. F.sub(b(i), z)")
			both := arg.Have(
				"(a(i) − y)(b(i) − z) is null",
				"(λi:num. F.mul(F.sub(a(i), y), F.sub(b(i), z))) ∈ adic_null(F, w)",
				By(
					F,
					parts[0],
					parts[5],
					parts[6],
					AdicNullCauchy.Read(F).At(w, u),
					AdicNullScale.Read(F).At(w, u, v)))
			left := arg.Have(
				"y(b(i) − z) is null",
				"(λi:num. F.mul(y, F.sub(b(i), z))) ∈ adic_null(F, w)",
				By(
					F,
					parts[0],
					parts[6],
					AdicCauchyConstant.Read(F).At(w, arg.MemberOf[on.F](y, parts[3])),
					AdicNullScale.Read(F).At(w, arg.TermAs[Fun[Nat, Complex]]("λi:num. y"), v)))
			right := arg.Have(
				"z(a(i) − y) is null",
				"(λi:num. F.mul(z, F.sub(a(i), y))) ∈ adic_null(F, w)",
				By(
					F,
					parts[0],
					parts[5],
					AdicCauchyConstant.Read(F).At(w, arg.MemberOf[on.F](z, parts[4])),
					AdicNullScale.Read(F).At(w, arg.TermAs[Fun[Nat, Complex]]("λi:num. z"), u)))
			partial := arg.Have(
				"so is the sum of the first two",
				"(λi:num. F.add(F.mul(F.sub(a(i), y), F.sub(b(i), z)), F.mul(y, F.sub(b(i), z)))) ∈ "+
					"adic_null(F, w)",
				By(
					F,
					parts[0],
					both,
					left,
					AdicNullSum.Read(F).At(
						w,
						arg.TermAs[Fun[Nat, Complex]]("λi:num. F.mul(F.sub(a(i), y), F.sub(b(i), z))"),
						arg.TermAs[Fun[Nat, Complex]]("λi:num. F.mul(y, F.sub(b(i), z))"))))
			sum := arg.Have(
				"and of all three",
				"(λi:num. "+
					"    F.add(F.add(F.mul(F.sub(a(i), y), F.sub(b(i), z)), F.mul(y, F.sub(b(i), z))), "+
					"        F.mul(z, F.sub(a(i), y)))) ∈ "+
					"adic_null(F, w)",
				By(
					F,
					parts[0],
					partial,
					right,
					AdicNullSum.Read(F).At(
						w,
						arg.TermAs[Fun[Nat, Complex]](
							"λi:num. F.add(F.mul(F.sub(a(i), y), F.sub(b(i), z)), F.mul(y, F.sub(b(i), z)))"),
						arg.TermAs[Fun[Nat, Complex]]("λi:num. F.mul(z, F.sub(a(i), y))"))))
			expand := arg.Have(
				"a(i)b(i) − yz is that sum",
				"∀i:num. "+
					"    F.sub(F.mul(a(i), b(i)), F.mul(y, z)) = "+
					"    F.add(F.add(F.mul(F.sub(a(i), y), F.sub(b(i), z)), F.mul(y, F.sub(b(i), z))), "+
					"        F.mul(z, F.sub(a(i), y)))",
				arg.ForEach(func(i *Expr[Nat]) Action {
					return ByArith(F, parts[1].At(i), parts[2].At(i), parts[3], parts[4])
				}))
			null := arg.Have(
				"a(i)b(i) − yz is that null sequence",
				"(λi:num. F.sub(F.mul(a(i), b(i)), F.mul(y, z))) ∈ adic_null(F, w)",
				Simp(Fwd(expand)),
				By(sum))
			ring := field.RingOn.Read(F)
			product := arg.TermAs[Fun[Nat, Complex]]("λi:num. F.mul(a(i), b(i))")
			arg.Show(
				"so ab converges to yz",
				By(
					parts[0],
					parts[1],
					parts[2],
					parts[3],
					parts[4],
					null,
					comm_ring.MulIn.Read(ring),
					Read(AdicConvergesNull, F).At(w, product, arg.TermAs[Complex]("F.mul(y, z)"))))
		}),
})}

// AdicLimitConstant — a constant sequence of F converges to its value: its
// differences from it are all zero, and zero lies in every ball.
var AdicLimitConstant = adicLimitConstantThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitConstant",
	Key:  "prop_e7d8517ea08c770c",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_on(complex). ∀w:(complex → int). ∀c:complex.",
		Hypotheses: []string{"c ∈ F.carrier"},
		Conclusion: "adic_converges(F, w, λi:num. c, c)",
	},
		func(arg *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], c *Expr[Complex], cIn Fact) {
			zero := arg.Have(
				"c − c is zero",
				"F.sub(c, c) = F.zero",
				ByArith(F, cIn))
			arg.Show(
				"c lies in F, and every c − c is zero, which lies in each ball",
				Simp(Fwd(AdicConvergesDef), Fwd(AdicBallDef)),
				By(Normalized, cIn, zero, comm_ring.ZeroIn.Read(field.RingOn.Read(F))))
		}),
})}

// AdicLimitOrder — a limit of a sequence eventually nonzero and of order k is
// nonzero and of order k: a zero limit would make the sequence itself null,
// and a nonzero one gives the sequence its own order from some index on.
var AdicLimitOrder = adicLimitOrderThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitOrder",
	Key:  "prop_ec0f9199a51b6b73",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex). ∀y:complex. ∀k:int.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ F.carrier",
			"adic_converges(F, w, a, y)",
			"adic_eventual_order(F, w, a, k)",
		},
		Conclusion: "y ≠ F.zero ∧ w(y) = k",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a *Arrow[Nat, Complex],
			y *Expr[Complex],
			k *Expr[Int],
			h Fact,
		) {
			given := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in F",
				"a converges to y",
				"a is eventually nonzero, of order k")
			atY := arg.Conjuncts(
				arg.Have(
					"y lies in F, and a − y is null",
					"y ∈ F.carrier ∧ (λi:num. F.sub(a(i), y)) ∈ adic_null(F, w)",
					By(given[0], given[1], given[2], AdicConvergesNull.Read(F).At(w, a, y))),
				"y lies in F",
				"a − y is null")
			parts := []Fact{given[0], given[1], atY[0], atY[1], given[3]}
			_, order := arg.UnpackAs[Nat](arg.Unfolded(parts[4], AdicEventualOrderDef), "m₁")
			arg.Cases(arg.TermAs[Bool]("y = F.zero"))
			arg.When(
				"y is zero: then a − y is a itself, not null",
				func(b *Argument, zero Fact) {
					eventual := b.Have(
						"a − y is eventually nonzero, of order k",
						"∃m:num. ∀i:num. m ≤ i ⇒ F.sub(a(i), y) ≠ F.zero ∧ w(F.sub(a(i), y)) = k",
						Derive(func(c *Argument) {
							c.Take(c.TermAs[Nat]("m₁"))
							i := c.FixAs[Nat]("i")
							late := c.Assume()
							same := c.Have(
								"a(i) − 0 is a(i)",
								"F.sub(a(i), y) = a(i)",
								ByArith(F, zero, parts[1].At(i)))
							c.Show(
								"a(i) is nonzero, of order k",
								By(Normalized, same, late, order.At(i)))
						}))
					b.Show(
						"which contradicts its convergence to y",
						By(
							parts[3],
							eventual,
							AdicEventualOrderDef,
							AdicEventualNotNull.Read(F).At(w, b.TermAs[Fun[Nat, Complex]]("λi:num. F.sub(a(i), y)"), k)))
				})
			arg.Otherwise(
				"y is not zero: then a has the order of y from some index on",
				func(b *Argument, nonzero Fact) {
					constant := b.Have(
						"the constant sequence y is nonzero, of order w(y)",
						"adic_eventual_order(F, w, λi:num. y, w(y))",
						Simp(Fwd(AdicEventualOrderDef)),
						Derive(func(c *Argument) {
							c.Take(c.TermAs[Nat]("0"))
							c.Show(
								"at every index",
								By(nonzero))
						}))
					_, near := b.ObtainAs[Nat](
						"so a is nonzero, of order w(y), from some index m₂ on",
						"∃m₂:num. ∀i:num. m₂ ≤ i ⇒ a(i) ≠ F.zero ∧ w(a(i)) = w(y)",
						By(
							F,
							parts[0],
							parts[1],
							parts[2],
							parts[3],
							constant,
							AdicEventualOrderDef,
							AdicNullDifferenceOrder.Read(F).At(
								w,
								b.TermAs[Fun[Nat, Complex]]("λi:num. y"),
								a,
								b.TermAs[Int]("w(y)"))))
					late := b.TermAs[Nat]("m₁ + m₂")
					past := b.Have(
						"m₁ + m₂ is past both",
						"m₁ ≤ m₁ + m₂ ∧ m₂ ≤ m₁ + m₂",
						ByArith())
					b.Show(
						"a(m₁ + m₂) has order k and order w(y)",
						By(nonzero, past, order.At(late), near.At(late)))
				})
		}),
})}

// AdicConvergentCauchy — a convergent sequence of F is Cauchy: past the
// index from which y − a(i) lies in the ball of radius n, a(i) − a(j) is
// (y − a(j)) − (y − a(i)), and a ball holds the difference of two of its
// points.
var AdicConvergentCauchy = adicConvergentCauchyThm{family.Add(registry.ProofEntry{
	Name: "AdicConvergentCauchy",
	Key:  "prop_9efbb0cb2e69a56e",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex). ∀y:complex.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ F.carrier",
			"adic_converges(F, w, a, y)",
		},
		Conclusion: "a ∈ adic_cauchy(F, w)",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a *Arrow[Nat, Complex],
			y *Expr[Complex],
			h Fact,
		) {
			given := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in F",
				"a converges to y")
			limit := arg.Conjuncts(
				arg.Unfolded(given[2], AdicConvergesDef),
				"y lies in F",
				"y − a(i) eventually lies in each ball")
			near := arg.Have(
				"past the modulus of convergence at n, the differences lie in the ball",
				"∀n:num. ∃m:num. ∀i j:num. m ≤ i ∧ m ≤ j ⇒ F.sub(a(i), a(j)) ∈ adic_ball(F, w, n)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					m, close := c.UnpackAs[Nat](limit[1].At(n), "m")
					c.Take(m)
					i := c.FixAs[Nat]("i")
					j := c.FixAs[Nat]("j")
					late := c.Assume()
					regroup := c.Have(
						"a(i) − a(j) is (y − a(j)) − (y − a(i))",
						"F.sub(a(i), a(j)) = F.sub(F.sub(y, a(j)), F.sub(y, a(i)))",
						ByArith(F, limit[0], given[1].At(i), given[1].At(j)))
					c.Show(
						"the ball holds the difference of two of its points",
						By(
							F,
							regroup,
							late,
							given[0],
							close.At(i),
							close.At(j),
							AdicBallClosed.Read(F).At(
								w,
								n,
								c.TermAs[Complex]("F.sub(y, a(j))"),
								c.TermAs[Complex]("F.sub(y, a(i))"))))
				}))
			arg.Show(
				"a sequence in F with the Cauchy property",
				Simp(Fwd(AdicCauchyDef)),
				By(given[1], near))
		}),
})}
