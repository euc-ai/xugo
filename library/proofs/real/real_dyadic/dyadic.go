package real_dyadic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// DyadicMul — a product of two dyadic numbers is dyadic, the precisions and the size bounds
// adding: 2^(m + n)·xy is the product of the integers 2^m·x and 2^n·y, and |xy| = |x|·|y|.
var DyadicMul = dyadicMulThm{family.Add(registry.ProofEntry{
	Name: "DyadicMul",
	Key:  "prop_2bc5a32556b3c910",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. ∀x y:real.",
		Hypotheses: []string{
			"real_dyadic(m, x)",
			"real_dyadic(n, y)",
		},
		Conclusion: "real_dyadic(m + n, x * y)",
	},
		func(a *Argument, m, n *Expr[Nat], x, y *Expr[Real], xDyadic, yDyadic Fact) {
			xs := a.Conjuncts(
				a.Unfolded(xDyadic, RealDyadicDef),
				"2^m · x is an integer",
				"x is at most 2^m in size")
			ys := a.Conjuncts(
				a.Unfolded(yDyadic, RealDyadicDef),
				"2^n · y is an integer",
				"y is at most 2^n in size")
			power := At(real_pow.PowAdd, a.TermAs[Real]("&2"), m, n)
			scaled := a.Have(
				"the scaled product is the product of the two scaled values",
				"&2 ^ (m + n) * (x * y) = (&2 ^ m * x) * (&2 ^ n * y)",
				ByArith(power))
			integral := a.Have(
				"so it is a product of two integers",
				"integer(&2 ^ (m + n) * (x * y))",
				By(
					scaled,
					xs[0],
					ys[0],
					At(real_int.IntegerClosedUnderMul, a.TermAs[Real]("&2 ^ m * x"), a.TermAs[Real]("&2 ^ n * y"))))
			bounded := a.Have(
				"|x·y| = |x|·|y| is at most 2^m · 2^n",
				"|x * y| ≤ &2 ^ (m + n)",
				ByArith(
					xs[1],
					ys[1],
					power,
					At(real_sgn_abs.AbsMul, x, y),
					At(
						real_order_ring.LessEqMul2,
						a.TermAs[Real]("|x|"),
						a.TermAs[Real]("&2 ^ m"),
						a.TermAs[Real]("|y|"),
						a.TermAs[Real]("&2 ^ n")),
					At(real_sgn_abs.AbsNonneg, x),
					At(real_sgn_abs.AbsNonneg, y)))
			a.Show(
				"x·y is dyadic at m + n",
				Unfold(RealDyadicDef),
				By(integral, bounded))
		}),
})}

// DyadicProduct — a finite product of numbers dyadic at precision h is dyadic at h times the
// number of factors: by induction on the set, each fresh factor adds h to the precision
// (DyadicMul).
var DyadicProduct = dyadicProductThm{family.Add(registry.ProofEntry{
	Name: "DyadicProduct",
	Key:  "prop_f1cf2140780c07c3",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). ∀f:(A → real). ∀h:num.",
		Hypotheses: []string{
			"finite(I)",
			"∀i:A. i ∈ I ⇒ real_dyadic(h, f(i))",
		},
		Conclusion: "real_dyadic(h * card(I), Π_{i∈I} f(i))",
	},
		func(a *Argument, I *Expr[Set[A]], f *Arrow[A, Real], h *Expr[Nat], finite, factors Fact) {
			one := a.TermAs[Nat]("1")
			a.Show(
				"induct over the finite set, one dyadic factor at a time",
				ByInduction(finite_set.FiniteInductFreshOn, finite, factors,
					Case(
						"the empty product is 1, an integer of size 1 at precision 0",
						Simp(
							Fwd(cardinality.CardClauses),
							Fwd(real_product.ProductClauses),
							Fwd(RealDyadicDef),
							Fwd(nat_arith.MulZero),
							Fwd(real_pow.PowExpZeroClause)),
						ByArith(At(real_int.IntegerOfNum, one), At(real_sgn_abs.AbsOfNum, one))),
					Case(
						"a fresh factor of precision h raises the precision of the product by h",
						Derive(func(b *Argument) {
							fresh := b.FixAs[A]("x")
							rest := b.FixAs[Set[A]]("t")
							parts := b.Conjuncts(
								b.Assume(),
								"the product over t is dyadic at h · card(t)",
								"x is not in t",
								"t is finite",
								"the fresh factor is dyadic at h",
								"the factors over t are dyadic at h")
							count := b.Have(
								"the enlarged set has one more element",
								"h * card(insert(x, t)) = h + h * card(t)",
								ByArith(parts[2], parts[1], At(cardinality.InsertCountsOneMore, rest, fresh)))
							b.Show(
								"the product over insert(x, t) is f(x) times the product over t",
								By(
									parts[2],
									parts[1],
									count,
									parts[3],
									parts[0],
									real_product.ProductClauses,
									At(
										DyadicMul,
										h,
										b.TermAs[Nat]("h * card(t)"),
										f.Apply(fresh),
										b.TermAs[Real]("Π_{i∈t} f(i)"))))
						}))))
		}),
})}

// DyadicSum — a sum of at most 2^m numbers dyadic at precision h is an integer at precision h,
// and at most 2^(h + m) in size: scaled by 2^h it is the image of the integer sum of the scaled
// terms, and by the triangle inequality its size is at most card(S)·2^h.
var DyadicSum = dyadicSumThm{family.Add(registry.ProofEntry{
	Name: "DyadicSum",
	Key:  "prop_9a4263f7a7ba965a",
	Reading: "The conclusion is not real_dyadic(h, ·): the size bound of real_dyadic grows with " +
		"the precision, and the sum may exceed 2^h, so only its integrality at h is kept and its size " +
		"is bounded at h + m. DyadicWiden turns the pair back into real_dyadic at a larger precision.",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀f:(A → real). ∀h m:num.",
		Hypotheses: []string{
			"finite(S)",
			"card(S) ≤ 2 ^ m",
			"∀a:A. a ∈ S ⇒ real_dyadic(h, f(a))",
		},
		Conclusion: "integer(&2 ^ h * Σ_{a∈S} f(a)) ∧ |Σ_{a∈S} f(a)| ≤ &2 ^ (h + m)",
	},
		func(a *Argument, S *Expr[Set[A]], f *Arrow[A, Real], h, m *Expr[Nat], finite, few, terms Fact) {
			scaled := a.Have(
				"each term scaled by 2^h is an integer, and each term is at most 2^h in size",
				"∀a:A. a ∈ S ⇒ integer(&2 ^ h * f(a)) ∧ |f(a)| ≤ &2 ^ h",
				By(terms, RealDyadicDef))
			parts := a.Have(
				"so each scaled term is the image of its integer part",
				"∀a:A. a ∈ S ⇒ real_of_int(int_of_real(&2 ^ h * f(a))) = &2 ^ h * f(a)",
				By(scaled, real_int.IntOfRealMembership))
			images := a.Have(
				"and the sum of the scaled terms is the sum of those images",
				"Σ_{a∈S} real_of_int(int_of_real(&2 ^ h * f(a))) = Σ_{a∈S} &2 ^ h * f(a)",
				By(parts, real_sum.Congruence))
			size := a.Have(
				"by the triangle inequality the sum is at most card(S) · 2^h in size",
				"|Σ_{a∈S} f(a)| ≤ &card(S) * &2 ^ h",
				By(finite, scaled, real_sum.TriangleBound))
			a.Show(
				"the scaled sum is an integer, and the count bounds the size",
				SplitConj(
					Case(
						"2^h times the sum is the image of the integer sum of the integer parts",
						By(
							finite,
							images,
							real_sum.ScalarLeft.At(a.TermAs[Real]("&2 ^ h"), f, S),
							real_int.IntSumBridge.At(S, a.TermAs[Fun[A, Int]]("λa:A. int_of_real(&2 ^ h * f(a))")),
							real_int.RepresentativeIsInteger.At(
								a.TermAs[Int]("Σ_{a∈S} int_of_real(&2 ^ h * f(a))")))),
					Case(
						"card(S) ≤ 2^m, so card(S) · 2^h ≤ 2^(h + m)",
						ByArith(
							few,
							size,
							real_pow.OfNumPow.At(a.TermAs[Nat]("2"), m),
							real_pow.PowAdd.At(a.TermAs[Real]("&2"), h, m),
							real_pow.PowNonneg.At(a.TermAs[Real]("&2"), h)))))
		}),
})}

// DyadicWiden — a number that 2^m makes an integer and that is at most 2^n in size, with
// m ≤ n, is dyadic at precision n: 2^n·x is 2^(n − m) times the integer 2^m·x.
var DyadicWiden = dyadicWidenThm{family.Add(registry.ProofEntry{
	Name: "DyadicWiden",
	Key:  "prop_f924279588b98a0d",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. ∀x:real.",
		Hypotheses: []string{
			"integer(&2 ^ m * x)",
			"m ≤ n",
			"|x| ≤ &2 ^ n",
		},
		Conclusion: "real_dyadic(n, x)",
	},
		func(a *Argument, m, n *Expr[Nat], x *Expr[Real], integral, below, bounded Fact) {
			d, gap := a.ObtainAs[Nat](
				"n exceeds m by some d",
				"∃d:num. n = m + d",
				By(below, At(nat_order.LessEqExists, n, m)))
			scaled := a.Have(
				"2^n · x is 2^d times 2^m · x",
				"&2 ^ n * x = &(2 ^ d) * (&2 ^ m * x)",
				ByArith(
					gap,
					At(real_pow.PowAdd, a.TermAs[Real]("&2"), m, d),
					At(real_pow.OfNumPow, a.TermAs[Nat]("2"), d)))
			a.Show(
				"so 2^n · x is a product of two integers, and its size is bounded already",
				Unfold(RealDyadicDef),
				By(
					bounded,
					scaled,
					integral,
					At(real_int.IntegerOfNum, a.TermAs[Nat]("2 ^ d")),
					At(real_int.IntegerClosedUnderMul, a.TermAs[Real]("&(2 ^ d)"), a.TermAs[Real]("&2 ^ m * x"))))
		}),
})}

// NearWeightedSum — closeness modulo a power of two survives a weighted sum:
// when each p(y) is within 2^-H of q(y) modulo 2^H, and the weights are dyadic
// with denominator 2^E and size at most 2^F over at most 2^G indices, the weighted
// sums are within 2^-h of each other modulo 2^h, once H covers h + E and h + F + G.
// The chosen multiples of 2^H, weighted and rescaled, sum to an integer multiple of
// 2^h, and the errors add up to at most 2^G · 2^F · 2^-H.
var NearWeightedSum = nearWeightedSumThm{family.Add(registry.ProofEntry{
	Name: "NearWeightedSum",
	Key:  "prop_7e24a22634e15d1b",
	Build: family.Theorem(Statement{
		Binders: "∀h H E F G:num. ∀Y:set(A). ∀c p q:(A → real).",
		Hypotheses: []string{
			"finite(Y)",
			"card(Y) ≤ 2 ^ G",
			"h + E ≤ H",
			"h + F + G ≤ H",
			"∀y:A. y ∈ Y ⇒ integer(&2 ^ E * c(y)) ∧ |c(y)| ≤ &2 ^ F ∧ real_near(H, &1 / &2 ^ H, p(y), q(y))",
		},
		Conclusion: "real_near(h, &1 / &2 ^ h, Σ_{y∈Y} c(y) * p(y), Σ_{y∈Y} c(y) * q(y))",
	},
		func(
			arg *Argument,
			h, H, E, F, G *Expr[Nat],
			Y *Expr[Set[A]],
			c, p, q *Arrow[A, Real],
			finite, few, roomE, roomFG, weights Fact,
		) {
			_, multiples := arg.ObtainAs[Fun[A, Real]](
				"choose for each index the multiple of 2^H that brings p(y) near q(y)",
				"∃Z:(A → real). ∀y:A. y ∈ Y ⇒ integer(Z(y)) ∧ |p(y) - q(y) - &2 ^ H * Z(y)| ≤ &1 / &2 ^ H",
				By(weights, RealNearDef))
			two := arg.TermAs[Real]("&2")
			rest := arg.TermAs[Nat]("H - (h + E)")
			terms := arg.Have(
				"each rescaled weighted multiple is an integer",
				"∀y:A. y ∈ Y ⇒ integer(&2 ^ E * c(y) * Z(y) * &2 ^ (H - (h + E)))",
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					inY := b.Assume()
					scale := b.Have(
						"a power of two is an integer",
						"integer(&2 ^ (H - (h + E)))",
						By(
							real_pow.OfNumPow.At(b.TermAs[Nat]("2"), rest),
							real_int.IntegerOfNum.At(b.TermAs[Nat]("2 ^ (H - (h + E))"))))
					b.Show(
						"integers multiply to integers",
						By(
							weights.At(y),
							multiples.At(y),
							inY,
							scale,
							real_int.IntegerClosedUnderMul.At(b.TermAs[Real]("&2 ^ E * c(y)"), b.TermAs[Real]("Z(y)")),
							real_int.IntegerClosedUnderMul.At(
								b.TermAs[Real]("&2 ^ E * c(y) * Z(y)"),
								b.TermAs[Real]("&2 ^ (H - (h + E))"))))
				}))
			multiple := arg.Have(
				"their sum W is an integer",
				"integer(Σ_{y∈Y} &2 ^ E * c(y) * Z(y) * &2 ^ (H - (h + E)))",
				By(
					terms,
					finite,
					real_int.IntegerClosedUnderSum.At(
						Y,
						arg.TermAs[Fun[A, Real]]("λy:A. &2 ^ E * c(y) * Z(y) * &2 ^ (H - (h + E))"))))
			exponent := arg.Have(
				"the exponents add up to H",
				"h + E + (H - (h + E)) = H",
				ByArith(roomE))
			power := arg.Have(
				"2^h · 2^E · 2^(H - (h + E)) is 2^H",
				"&2 ^ h * &2 ^ E * &2 ^ (H - (h + E)) = &2 ^ H",
				ByArith(
					exponent,
					real_pow.PowAdd.At(two, h, E),
					real_pow.PowAdd.At(two, arg.TermAs[Nat]("h + E"), rest)))
			pointwise := arg.Have(
				"term by term, the weighted difference less the rescaled multiple is the weighted error",
				"∀y:A. "+
					"    c(y) * p(y) - c(y) * q(y) - &2 ^ h * (&2 ^ E * c(y) * Z(y) * &2 ^ (H - (h + E))) = "+
					"    c(y) * (p(y) - q(y) - &2 ^ H * Z(y))",
				Derive(func(b *Argument) {
					b.FixAs[A]("y")
					b.Show(
						"scale the power identity by c(y) · Z(y)",
						ByArith(Scaled(b.TermAs[Real]("c(y) * Z(y)"), power)))
				}))
			regrouped := arg.Have(
				"so the sums agree",
				"Σ_{y∈Y} (c(y) * p(y) - c(y) * q(y) - &2 ^ h * (&2 ^ E * c(y) * Z(y) * &2 ^ (H - (h + E)))) = "+
					"Σ_{y∈Y} c(y) * (p(y) - q(y) - &2 ^ H * Z(y))",
				By(pointwise, real_sum.Congruence))
			difference := arg.Have(
				"the difference of the weighted sums less 2^h W is the weighted sum of the errors",
				"Σ_{y∈Y} c(y) * p(y) - "+
					"Σ_{y∈Y} c(y) * q(y) - "+
					"&2 ^ h * (Σ_{y∈Y} &2 ^ E * c(y) * Z(y) * &2 ^ (H - (h + E))) = "+
					"Σ_{y∈Y} c(y) * (p(y) - q(y) - &2 ^ H * Z(y))",
				ByArith(
					regrouped,
					finite,
					real_sum.Sub.At(
						Y,
						arg.TermAs[Fun[A, Real]]("λy:A. c(y) * p(y) - c(y) * q(y)"),
						arg.TermAs[Fun[A, Real]]("λy:A. &2 ^ h * (&2 ^ E * c(y) * Z(y) * &2 ^ (H - (h + E)))")),
					real_sum.Sub.At(
						Y,
						arg.TermAs[Fun[A, Real]]("λy:A. c(y) * p(y)"),
						arg.TermAs[Fun[A, Real]]("λy:A. c(y) * q(y)")),
					real_sum.ScalarLeft.At(
						arg.TermAs[Real]("&2 ^ h"),
						arg.TermAs[Fun[A, Real]]("λy:A. &2 ^ E * c(y) * Z(y) * &2 ^ (H - (h + E))"),
						Y)))
			errors := arg.Have(
				"each weighted error is at most 2^F · 2^-H",
				"∀y:A. y ∈ Y ⇒ |c(y) * (p(y) - q(y) - &2 ^ H * Z(y))| ≤ &2 ^ F * (&1 / &2 ^ H)",
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					inY := b.Assume()
					b.Show(
						"multiply the two bounds",
						ByArith(
							weights.At(y),
							multiples.At(y),
							inY,
							real_sgn_abs.AbsMul.At(c.Apply(y), b.TermAs[Real]("p(y) - q(y) - &2 ^ H * Z(y)")),
							real_order_ring.LessEqMul2.At(
								b.TermAs[Real]("|c(y)|"),
								b.TermAs[Real]("&2 ^ F"),
								b.TermAs[Real]("|p(y) - q(y) - &2 ^ H * Z(y)|"),
								b.TermAs[Real]("&1 / &2 ^ H"))))
				}))
			bound := arg.TermAs[Real]("&2 ^ F * (&1 / &2 ^ H)")
			total := arg.Have(
				"so the weighted sum of the errors is at most card(Y) · 2^F · 2^-H",
				"|Σ_{y∈Y} c(y) * (p(y) - q(y) - &2 ^ H * Z(y))| ≤ &card(Y) * (&2 ^ F * (&1 / &2 ^ H))",
				By(
					errors,
					finite,
					real_sum.Dominated.At(
						Y,
						arg.TermAs[Fun[A, Real]]("λy:A. c(y) * (p(y) - q(y) - &2 ^ H * Z(y))"),
						arg.TermAs[Fun[A, Real]]("λy:A. &2 ^ F * (&1 / &2 ^ H)")),
					real_sum.Const.At(Y, bound)))
			count := arg.Have(
				"there are at most 2^G indices",
				"&card(Y) ≤ &2 ^ G",
				ByArith(few, real_pow.OfNumPow.At(arg.TermAs[Nat]("2"), G)))
			budget := arg.Have(
				"2^h · 2^F · 2^G is at most 2^H",
				"&2 ^ h * &2 ^ F * &2 ^ G ≤ &2 ^ H",
				ByArith(
					real_pow.PowAdd.At(two, h, F),
					real_pow.PowAdd.At(two, arg.TermAs[Nat]("h + F"), G),
					real_pow.PowMonoExp.At(two, arg.TermAs[Nat]("h + F + G"), H),
					roomFG))
			small := arg.Have(
				"so card(Y) · 2^F · 2^-H is at most 2^-h",
				"&card(Y) * (&2 ^ F * (&1 / &2 ^ H)) ≤ &1 / &2 ^ h",
				ByArith(
					count,
					budget,
					real_pow.PowPos.At(two, H),
					real_pow.PowPos.At(two, h),
					real_pow.PowPos.At(two, F),
					real_order_ring.LessEqMulRight.At(arg.TermAs[Real]("&card(Y)"), arg.TermAs[Real]("&2 ^ G"), bound)))
			arg.Do(Simp(Fwd(RealNearDef)))
			arg.Take(arg.TermAs[Real]("Σ_{y∈Y} &2 ^ E * c(y) * Z(y) * &2 ^ (H - (h + E))"))
			arg.Show(
				"W is an integer, and the error is the weighted sum of the errors",
				SplitConj(
					Case(
						"W is an integer",
						By(multiple)),
					Case(
						"the error is small",
						ByArith(difference, total, small))))
		}),
})}

// NearCompose — closeness modulo powers of two composes: x near y modulo 2^H₁ and y near z
// modulo 2^H₂ make x near z modulo the smaller 2^h, the errors adding. The two chosen multiples,
// rescaled to 2^h, sum to the multiple for x and z, and the triangle inequality adds the errors.
var NearCompose = nearComposeThm{family.Add(registry.ProofEntry{
	Name: "NearCompose",
	Key:  "prop_4e3ec8e821ea0111",
	Build: family.Theorem(Statement{
		Binders: "∀h H₁ H₂:num. ∀e₁ e₂ e x y z:real.",
		Hypotheses: []string{
			"h ≤ H₁",
			"h ≤ H₂",
			"e₁ + e₂ ≤ e",
			"real_near(H₁, e₁, x, y)",
			"real_near(H₂, e₂, y, z)",
		},
		Conclusion: "real_near(h, e, x, z)",
	},
		func(
			a *Argument,
			h, H1, H2 *Expr[Nat],
			e1, e2, e, x, y, z *Expr[Real],
			below1, below2, budget, nearXY, nearYZ Fact,
		) {
			p, closeXY := a.UnpackAs[Real](a.Unfolded(nearXY, RealNearDef), "p")
			q, closeYZ := a.UnpackAs[Real](a.Unfolded(nearYZ, RealNearDef), "q")
			xy := a.Conjuncts(
				closeXY,
				"p is an integer",
				"x is within e₁ of y + 2^H₁·p")
			yz := a.Conjuncts(
				closeYZ,
				"q is an integer",
				"y is within e₂ of z + 2^H₂·q")
			two := a.TermAs[Real]("&2")
			gap1 := a.TermAs[Nat]("H₁ - h")
			gap2 := a.TermAs[Nat]("H₂ - h")
			scaled1 := a.TermAs[Real]("&2 ^ (H₁ - h)")
			scaled2 := a.TermAs[Real]("&2 ^ (H₂ - h)")
			multiple := a.Have(
				"2^(H₁ - h)·p + 2^(H₂ - h)·q is an integer",
				"integer(&2 ^ (H₁ - h) * p + &2 ^ (H₂ - h) * q)",
				By(
					xy[0],
					yz[0],
					real_pow.OfNumPow.At(a.TermAs[Nat]("2"), gap1),
					real_pow.OfNumPow.At(a.TermAs[Nat]("2"), gap2),
					real_int.IntegerOfNum.At(a.TermAs[Nat]("2 ^ (H₁ - h)")),
					real_int.IntegerOfNum.At(a.TermAs[Nat]("2 ^ (H₂ - h)")),
					real_int.IntegerClosedUnderMul.At(scaled1, p),
					real_int.IntegerClosedUnderMul.At(scaled2, q),
					real_int.IntegerClosedUnderAdd.At(
						a.TermAs[Real]("&2 ^ (H₁ - h) * p"),
						a.TermAs[Real]("&2 ^ (H₂ - h) * q"))))
			errors := a.Have(
				"the error for x and z is the sum of the two errors",
				"x - z - &2 ^ h * (&2 ^ (H₁ - h) * p + &2 ^ (H₂ - h) * q) = "+
					"x - y - &2 ^ H₁ * p + (y - z - &2 ^ H₂ * q)",
				ByArith(below1, below2, real_pow.PowAdd.At(two, h, gap1), real_pow.PowAdd.At(two, h, gap2)))
			a.Do(Simp(Fwd(RealNearDef)))
			a.Take(a.TermAs[Real]("&2 ^ (H₁ - h) * p + &2 ^ (H₂ - h) * q"))
			a.Show(
				"the rescaled multiples leave the two errors, which add up to at most e",
				SplitConj(
					Case(
						"the multiple is an integer",
						By(multiple)),
					Case(
						"and by the triangle inequality the error is at most e₁ + e₂",
						ByArith(
							errors,
							budget,
							xy[1],
							yz[1],
							real_sgn_abs.AbsTriangle.At(
								a.TermAs[Real]("x - y - &2 ^ H₁ * p"),
								a.TermAs[Real]("y - z - &2 ^ H₂ * q"))))))
		}),
})}

// DyadicWindowSplit — an integer near, modulo 2^B and within 2^-A, a sum of dyadic multiples of
// bounded integers is the part of that sum whose exponents lie in the window [−a, b), plus 2^b
// times one bounded integer, plus 2^-a times another. The terms above the window, together with
// the multiple of 2^B that closeness provides, are 2^b·Q for an integer Q; what is left of T, the
// terms below the window and the error, is 2^-a·R, and R is an integer because T is one and every
// exponent of the central part is at least −a. Each sum is bounded term by term.
var DyadicWindowSplit = dyadicWindowSplitThm{family.Add(registry.ProofEntry{
	Name: "DyadicWindowSplit",
	Key:  "prop_d144872876f3c9cf",
	Reading: "The window is −a ≤ e(i) < b over integer exponents. b ≤ B makes the multiple of 2^B " +
		"that real_near provides a multiple of 2^b, so it joins Q, and a ≤ A keeps the error, scaled " +
		"by 2^a, at most 1 in size, so it joins R. The size bound on T is what bounds Q: closeness " +
		"alone leaves that multiple free. With m = 0 every sum is empty and T is 2^b·Q + 2^-a·R.",
	Build: family.Theorem(Statement{
		Binders: "∀T:real. ∀m P G a b A B:num. ∀e:(num → int). ∀t:(num → real).",
		Hypotheses: []string{
			"integer(T)",
			"∀i:num. i < m ⇒ integer(t(i)) ∧ |t(i)| ≤ &2 ^ P",
			"m ≤ 2 ^ G",
			"|T| ≤ &2 ^ (b + P + G)",
			"b ≤ B",
			"a ≤ A",
			"real_near(B, &1 / &2 ^ A, T, Σ_{i<m} «term»(i))",
		},
		Conclusion: "∃Q R:real. " +
			"    integer(Q) ∧ " +
			"    integer(R) ∧ " +
			"    |Q| ≤ &2 ^ (P + G + 2) ∧ " +
			"    |R| ≤ &2 ^ (P + G + 2) ∧ " +
			"    T = Σ_{i<m} «central»(i) + &2 ^ b * Q + R / &2 ^ a",
		Abbrev: Abbrev{
			{Name: "term", Text: "λi:num. real_zpow(&2, e(i)) * t(i)"},
			{Name: "central", Text: "λi:num. " +
				"    COND(-int_of_num(a) ≤ e(i) ∧ e(i) < int_of_num(b), «term»(i), &0)"},
			// Read by the proof alone.
			{Name: "high", Text: "λi:num. COND(int_of_num(b) ≤ e(i), «term»(i), &0)"},
			{Name: "low", Text: "λi:num. COND(e(i) < -int_of_num(a), «term»(i), &0)"},
		},
	},
		func(
			arg *Argument,
			T *Expr[Real],
			m, P, G, a, b, A, B *Expr[Nat],
			e *Arrow[Nat, Int],
			t *Arrow[Nat, Real],
			integral, terms, few, sizeT, roomB, roomA, near Fact,
		) {
			z, closeness := arg.UnpackAs[Real](arg.Unfolded(near, RealNearDef), "z")
			multiple := arg.Conjuncts(
				closeness,
				"z is an integer",
				"T is within 2^-A of the sum plus 2^B·z")
			two := arg.TermAs[Real]("&2")
			intA := arg.TermAs[Int]("int_of_num(a)")
			intB := arg.TermAs[Int]("int_of_num(b)")
			indices := arg.TermAs[Set[Nat]]("{i:num | i < m}")
			central := arg.TermAs[Fun[Nat, Real]]("«central»")
			high := arg.TermAs[Fun[Nat, Real]]("«high»")
			low := arg.TermAs[Fun[Nat, Real]]("«low»")
			finite := num_segment.FiniteBelowStrict.At(m)
			count := num_segment.CardBelowStrict.At(m)

			// The three windows of the exponents.
			windows := arg.Have(
				"each exponent lies in exactly one window: below −a, in [−a, b), or at least b",
				"∀i:num. «term»(i) = «central»(i) + «high»(i) + «low»(i)",
				ByArith())
			split := arg.Have(
				"so the sum is its central, high and low parts",
				"Σ_{i<m} «term»(i) = Σ_{i<m} «central»(i) + Σ_{i<m} «high»(i) + Σ_{i<m} «low»(i)",
				By(
					windows,
					real_sum.Add.At(central, high, indices),
					real_sum.Add.At(arg.TermAs[Fun[Nat, Real]]("λi:num. «central»(i) + «high»(i)"), low, indices),
					real_sum.CongruenceEverywhere,
					finite))

			// The central part: an integer once scaled by 2^a, and at most m·2^b·2^P in size.
			centralScaled := arg.Have(
				"scaled by 2^a, each central term is an integer",
				"∀i:num. i < m ⇒ integer(&2 ^ a * «central»(i))",
				Derive(func(sub *Argument) {
					i := sub.FixAs[Nat]("i")
					below := sub.Assume()
					sub.Cases(sub.TermAs[Bool]("-int_of_num(a) ≤ e(i) ∧ e(i) < int_of_num(b)"))
					sub.When(
						"inside the window a + e(i) ≥ 0, so 2^a·2^e(i) = 2^(a + e(i)) is an integer",
						func(w *Argument, inside Fact) {
							w.Show(
								"and so is its product with the integer t(i)",
								ByArith(
									inside,
									below,
									terms.At(i),
									real_zpow.ZpowAdd.At(two, intA, e.Apply(i)),
									real_zpow.ZpowOfNum.At(two, a),
									real_zpow.IntegerClosedUnderZpow.At(two, w.TermAs[Int]("int_of_num(a) + e(i)")),
									real_int.IntegerOfNum.At(w.TermAs[Nat]("2")),
									real_int.IntegerClosedUnderMul.At(
										w.TermAs[Real]("&2 ^ a * real_zpow(&2, e(i))"),
										t.Apply(i))))
						})
					sub.Otherwise(
						"outside the window the term is 0",
						func(w *Argument, outside Fact) {
							w.Show(
								"and 0 is an integer",
								ByArith(outside, real_int.IntegerOfNum.At(w.TermAs[Nat]("0"))))
						})
				}))
			centralSize := arg.Have(
				"each central term is at most 2^b·2^P in size",
				"∀i:num. i < m ⇒ |«central»(i)| ≤ &2 ^ b * &2 ^ P",
				Derive(func(sub *Argument) {
					i := sub.FixAs[Nat]("i")
					below := sub.Assume()
					sub.Cases(sub.TermAs[Bool]("-int_of_num(a) ≤ e(i) ∧ e(i) < int_of_num(b)"))
					sub.When(
						"inside the window e(i) < b, so 0 < 2^e(i) ≤ 2^b",
						func(w *Argument, inside Fact) {
							w.Show(
								"and |t(i)| ≤ 2^P bounds the product",
								ByArith(
									inside,
									below,
									terms.At(i),
									real_zpow.ZpowOfNum.At(two, b),
									real_zpow.ZpowMonoExp.At(two, e.Apply(i), intB),
									real_zpow.ZpowPos.At(two, e.Apply(i)),
									real_order_ring.LessEqMul2.At(
										w.TermAs[Real]("real_zpow(&2, e(i))"),
										w.TermAs[Real]("&2 ^ b"),
										w.TermAs[Real]("|t(i)|"),
										w.TermAs[Real]("&2 ^ P")),
									real_sgn_abs.AbsNonneg.At(t.Apply(i))))
						})
					sub.Otherwise(
						"outside the window the term is 0",
						func(w *Argument, outside Fact) {
							w.Show(
								"and 0 is within the bound",
								ByArith(outside))
						})
				}))
			centralInteger := arg.Have(
				"so 2^a times the central part is an integer",
				"integer(&2 ^ a * Σ_{i<m} «central»(i))",
				By(
					centralScaled,
					real_sum.ScalarLeft.At(arg.TermAs[Real]("&2 ^ a"), central, indices),
					real_int.IntegerClosedUnderSum.At(
						indices,
						arg.TermAs[Fun[Nat, Real]]("λi:num. &2 ^ a * «central»(i)")),
					finite))
			centralBound := arg.Have(
				"and the central part is at most m·2^b·2^P in size",
				"|Σ_{i<m} «central»(i)| ≤ &m * (&2 ^ b * &2 ^ P)",
				By(
					centralSize,
					real_sum.TriangleBound.At(indices, central, arg.TermAs[Real]("&2 ^ b * &2 ^ P")),
					finite,
					count))

			// The high part: an integer once divided by 2^b.
			highScaled := arg.Have(
				"over 2^b, each high term is an integer",
				"∀i:num. i < m ⇒ integer(«high»(i) / &2 ^ b)",
				Derive(func(sub *Argument) {
					i := sub.FixAs[Nat]("i")
					below := sub.Assume()
					sub.Cases(sub.TermAs[Bool]("int_of_num(b) ≤ e(i)"))
					sub.When(
						"above the window e(i) − b ≥ 0, so 2^e(i)/2^b = 2^(e(i) − b) is an integer",
						func(w *Argument, above Fact) {
							w.Show(
								"and so is its product with the integer t(i)",
								ByArith(
									above,
									below,
									terms.At(i),
									real_zpow.ZpowSub.At(two, e.Apply(i), intB),
									real_zpow.ZpowOfNum.At(two, b),
									real_zpow.IntegerClosedUnderZpow.At(two, w.TermAs[Int]("e(i) - int_of_num(b)")),
									real_int.IntegerOfNum.At(w.TermAs[Nat]("2")),
									real_int.IntegerClosedUnderMul.At(
										w.TermAs[Real]("real_zpow(&2, e(i)) / &2 ^ b"),
										t.Apply(i))))
						})
					sub.Otherwise(
						"below it the term is 0",
						func(w *Argument, outside Fact) {
							w.Show(
								"and 0 is an integer",
								ByArith(outside, real_int.IntegerOfNum.At(w.TermAs[Nat]("0"))))
						})
				}))
			regroup := arg.Have(
				"dividing the high part by 2^b divides each of its terms",
				"(Σ_{i<m} «high»(i)) / &2 ^ b = Σ_{i<m} «high»(i) / &2 ^ b",
				Simp(Fwd(real_field.RealDivDef)),
				Cite(real_sum.ScalarRight))
			highInteger := arg.Have(
				"so the high part over 2^b is an integer",
				"integer((Σ_{i<m} «high»(i)) / &2 ^ b)",
				By(
					regroup,
					highScaled,
					real_int.IntegerClosedUnderSum.At(
						indices,
						arg.TermAs[Fun[Nat, Real]]("λi:num. «high»(i) / &2 ^ b")),
					finite))

			// The low part: at most m·2^P in size once scaled by 2^a.
			lowScaled := arg.Have(
				"scaled by 2^a, each low term is at most 2^P in size",
				"∀i:num. i < m ⇒ |&2 ^ a * «low»(i)| ≤ &2 ^ P",
				Derive(func(sub *Argument) {
					i := sub.FixAs[Nat]("i")
					below := sub.Assume()
					sub.Cases(sub.TermAs[Bool]("e(i) < -int_of_num(a)"))
					sub.When(
						"below the window a + e(i) < 0, so 2^a·2^e(i) = 2^(a + e(i)) is at most 2^0 = 1",
						func(w *Argument, inside Fact) {
							small := w.Have(
								"2^a·2^e(i) is at most 1",
								"&2 ^ a * real_zpow(&2, e(i)) ≤ &1",
								ByArith(
									inside,
									real_zpow.ZpowAdd.At(two, intA, e.Apply(i)),
									real_zpow.ZpowOfNum.At(two, a),
									real_zpow.ZpowMonoExp.At(
										two,
										w.TermAs[Int]("int_of_num(a) + e(i)"),
										w.TermAs[Int]("int_of_num(0)")),
									real_zpow.ZpowZero.At(two)))
							w.Show(
								"and |t(i)| ≤ 2^P bounds the product",
								ByArith(
									small,
									inside,
									below,
									terms.At(i),
									real_zpow.ZpowPos.At(two, e.Apply(i)),
									real_order_ring.LessEqMul2.At(
										w.TermAs[Real]("&2 ^ a * real_zpow(&2, e(i))"),
										w.TermAs[Real]("&1"),
										w.TermAs[Real]("|t(i)|"),
										w.TermAs[Real]("&2 ^ P")),
									real_sgn_abs.AbsNonneg.At(t.Apply(i))))
						})
					sub.Otherwise(
						"outside the window the term is 0",
						func(w *Argument, outside Fact) {
							w.Show(
								"and 0 is within the bound",
								ByArith(outside))
						})
				}))
			lowBound := arg.Have(
				"so 2^a times the low part is at most m·2^P in size",
				"|&2 ^ a * Σ_{i<m} «low»(i)| ≤ &m * &2 ^ P",
				By(
					lowScaled,
					real_sum.ScalarLeft.At(arg.TermAs[Real]("&2 ^ a"), low, indices),
					real_sum.TriangleBound.At(
						indices,
						arg.TermAs[Fun[Nat, Real]]("λi:num. &2 ^ a * «low»(i)"),
						arg.TermAs[Real]("&2 ^ P")),
					finite,
					count))

			// Q: the high part and the multiple of 2^B, divided by 2^b.
			powers := arg.Have(
				"every power of 2 is an integer",
				"∀k:num. integer(&2 ^ k)",
				Derive(func(sub *Argument) {
					k := sub.FixAs[Nat]("k")
					sub.Show(
						"2^k is the image of the natural 2^k",
						By(
							Normalized,
							real_pow.OfNumPow.At(sub.TermAs[Nat]("2"), k),
							real_int.IntegerOfNum.At(sub.TermAs[Nat]("2 ^ k"))))
				}))
			shift := arg.Have(
				"since b ≤ B, 2^B is 2^b times 2^(B − b)",
				"&2 ^ b * &2 ^ (B - b) = &2 ^ B",
				ByArith(roomB, real_pow.PowAdd.At(two, b, arg.TermAs[Nat]("B - b"))))
			Q, qDef := arg.LetAs[Real]("Q", "(Σ_{i<m} «high»(i)) / &2 ^ b + &2 ^ (B - b) * z")
			qInteger := arg.Have(
				"Q is an integer",
				"integer(Q)",
				By(
					qDef,
					highInteger,
					multiple[0],
					powers,
					real_int.IntegerClosedUnderAdd.At(
						arg.TermAs[Real]("(Σ_{i<m} «high»(i)) / &2 ^ b"),
						arg.TermAs[Real]("&2 ^ (B - b) * z")),
					real_int.IntegerClosedUnderMul.At(arg.TermAs[Real]("&2 ^ (B - b)"), z)))
			highQ := arg.Have(
				"so 2^b·Q is the high part plus the multiple 2^B·z",
				"&2 ^ b * Q = Σ_{i<m} «high»(i) + &2 ^ B * z",
				ByArith(qDef, shift))

			// R: 2^a times what is left of T.
			R, rDef := arg.LetAs[Real]("R", "&2 ^ a * (T - Σ_{i<m} «central»(i) - &2 ^ b * Q)")
			combination := arg.Have(
				"R is 2^a·T less 2^a times the central part and 2^(a + b)·Q",
				"R = &2 ^ a * T + -(&2 ^ a * Σ_{i<m} «central»(i) + &2 ^ (a + b) * Q)",
				ByArith(rDef, real_pow.PowAdd.At(two, a, b)))
			rInteger := arg.Have(
				"so R is an integer",
				"integer(R)",
				By(
					combination,
					powers,
					integral,
					qInteger,
					centralInteger,
					real_int.IntegerClosedUnderMul.At(arg.TermAs[Real]("&2 ^ a"), T),
					real_int.IntegerClosedUnderMul.At(arg.TermAs[Real]("&2 ^ (a + b)"), Q),
					real_int.IntegerClosedUnderNeg.At(
						arg.TermAs[Real]("&2 ^ a * Σ_{i<m} «central»(i) + &2 ^ (a + b) * Q")),
					real_int.IntegerClosedUnderAdd.At(
						arg.TermAs[Real]("&2 ^ a * Σ_{i<m} «central»(i)"),
						arg.TermAs[Real]("&2 ^ (a + b) * Q")),
					real_int.IntegerClosedUnderAdd.At(
						arg.TermAs[Real]("&2 ^ a * T"),
						arg.TermAs[Real]("-(&2 ^ a * Σ_{i<m} «central»(i) + &2 ^ (a + b) * Q)"))))
			leftover := arg.Have(
				"R is 2^a times the low part plus 2^a times the error",
				"R = &2 ^ a * Σ_{i<m} «low»(i) + &2 ^ a * (T - Σ_{i<m} «term»(i) - &2 ^ B * z)",
				ByArith(rDef, Scaled(arg.TermAs[Real]("&2 ^ a"), highQ), Scaled(arg.TermAs[Real]("&2 ^ a"), split)))

			// The sizes.
			scaledError := arg.Have(
				"since a ≤ A, the error scaled by 2^a is at most 1 in size",
				"|&2 ^ a * (T - Σ_{i<m} «term»(i) - &2 ^ B * z)| ≤ &1",
				ByArith(
					multiple[1],
					roomA,
					real_pow.PowMonoExp.At(two, a, A),
					real_pow.PowPos.At(two, a),
					real_pow.PowPos.At(two, A)))
			fewReal := arg.Have(
				"m ≤ 2^G read in the reals",
				"&m ≤ &2 ^ G",
				ByArith(few, real_pow.OfNumPow.At(arg.TermAs[Nat]("2"), G)))
			rSize := arg.Have(
				"so R is at most 2^G·2^P + 1 in size",
				"|R| ≤ &2 ^ G * &2 ^ P + &1",
				ByArith(
					leftover,
					lowBound,
					scaledError,
					fewReal,
					real_sgn_abs.AbsTriangle.At(
						arg.TermAs[Real]("&2 ^ a * Σ_{i<m} «low»(i)"),
						arg.TermAs[Real]("&2 ^ a * (T - Σ_{i<m} «term»(i) - &2 ^ B * z)")),
					real_pow.PowPos.At(two, P)))
			centralFits := arg.Have(
				"the central part is at most 2^(b + P + G) in size, as T is",
				"|Σ_{i<m} «central»(i)| ≤ &2 ^ (b + P + G)",
				ByArith(
					centralBound,
					fewReal,
					real_pow.PowAdd.At(two, arg.TermAs[Nat]("b + P"), G),
					real_pow.PowAdd.At(two, b, P),
					real_order_ring.LessEqMulRight.At(
						arg.TermAs[Real]("&m"),
						arg.TermAs[Real]("&2 ^ G"),
						arg.TermAs[Real]("&2 ^ b * &2 ^ P")),
					real_pow.PowPos.At(two, b),
					real_pow.PowPos.At(two, P)))
			together := arg.Have(
				"so together they are at most 2·2^b·2^G·2^P",
				"|T| + |Σ_{i<m} «central»(i)| ≤ &2 * &2 ^ b * (&2 ^ G * &2 ^ P)",
				ByArith(
					sizeT,
					centralFits,
					real_pow.PowAdd.At(two, arg.TermAs[Nat]("b + P"), G),
					real_pow.PowAdd.At(two, b, P)))
			qScaled := arg.Have(
				"2^b·Q is T less the central part and 2^-a·R, so its size is at most theirs",
				"&2 ^ b * |Q| ≤ |T| + |Σ_{i<m} «central»(i)| + |R|",
				ByArith(rDef, real_pow.OneLessEqPow.At(two, a), real_pow.PowPos.At(two, b)))
			unit := arg.Have(
				"2^G·2^P is at least 1",
				"&1 ≤ &2 ^ G * &2 ^ P",
				ByArith(real_pow.OneLessEqPow.At(two, G), real_pow.OneLessEqPow.At(two, P)))
			budget := arg.Have(
				"2^(P + G + 2) is 4·2^G·2^P",
				"&2 ^ (P + G + 2) = &4 * (&2 ^ G * &2 ^ P)",
				ByArith(
					real_pow.PowAdd.At(two, arg.TermAs[Nat]("P + G"), arg.TermAs[Nat]("2")),
					real_pow.PowAdd.At(two, P, G)))
			qBound := arg.Have(
				"dividing by 2^b ≥ 1, Q is at most 4·2^G·2^P in size",
				"|Q| ≤ &2 ^ (P + G + 2)",
				ByArith(qScaled, together, rSize, unit, real_pow.OneLessEqPow.At(two, b), budget))
			rBound := arg.Have(
				"and R is too",
				"|R| ≤ &2 ^ (P + G + 2)",
				ByArith(rSize, unit, budget))
			arg.Take(Q)
			arg.Take(R)
			arg.Show(
				"Q and R are integers of the required size, and R was "+
					"chosen so that T is the central part plus 2^b·Q plus 2^-a·R",
				ByArith(qInteger, rInteger, qBound, rBound, rDef))
		}),
})}
