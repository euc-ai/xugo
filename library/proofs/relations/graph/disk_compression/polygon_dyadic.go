package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskDyadicMul — a product of two dyadic numbers is dyadic, the precisions and the size bounds
// adding: 2^(m + n)·xy is the product of the integers 2^m·x and 2^n·y, and |xy| = |x|·|y|.
var DiskDyadicMul = diskDyadicMulThm{family.Add(registry.ProofEntry{
	Name: "DiskDyadicMul",
	Key:  "prop_6d8231f2bd01db11",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. ∀x y:real.",
		Hypotheses: []string{
			"disk_dyadic(m, x)",
			"disk_dyadic(n, y)",
		},
		Conclusion: "disk_dyadic(m + n, x * y)",
	},
		func(a *Argument, m, n *Expr[Nat], x, y *Expr[Real], xDyadic, yDyadic Fact) {
			xs := a.Conjuncts(
				a.Unfolded(xDyadic, DiskDyadicDef),
				"2^m · x is an integer",
				"x is at most 2^m in size")
			ys := a.Conjuncts(
				a.Unfolded(yDyadic, DiskDyadicDef),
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
				Unfold(DiskDyadicDef),
				By(integral, bounded))
		}),
})}

// DiskDyadicProduct — a finite product of numbers dyadic at precision h is dyadic at h times the
// number of factors: by induction on the set, each fresh factor adds h to the precision
// (DiskDyadicMul).
var DiskDyadicProduct = diskDyadicProductThm{family.Add(registry.ProofEntry{
	Name: "DiskDyadicProduct",
	Key:  "prop_59e607a3a2694a6f",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). ∀f:(A → real). ∀h:num.",
		Hypotheses: []string{
			"finite(I)",
			"∀i:A. i ∈ I ⇒ disk_dyadic(h, f(i))",
		},
		Conclusion: "disk_dyadic(h * card(I), Π_{i∈I} f(i))",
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
							Fwd(DiskDyadicDef),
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
										DiskDyadicMul,
										h,
										b.TermAs[Nat]("h * card(t)"),
										f.Apply(fresh),
										b.TermAs[Real]("Π_{i∈t} f(i)"))))
						}))))
		}),
})}

// DiskDyadicSum — a sum of at most 2^m numbers dyadic at precision h is an integer at precision h,
// and at most 2^(h + m) in size: scaled by 2^h it is the image of the integer sum of the scaled
// terms, and by the triangle inequality its size is at most card(S)·2^h.
var DiskDyadicSum = diskDyadicSumThm{family.Add(registry.ProofEntry{
	Name: "DiskDyadicSum",
	Key:  "prop_8d0c8ad9b1320a98",
	Reading: "The conclusion is not disk_dyadic(h, ·): the size bound of disk_dyadic grows with the " +
		"precision, and the sum may exceed 2^h, so only its integrality at h is kept and its size is " +
		"bounded at h + m. DiskDyadicWiden turns the pair back into disk_dyadic at a larger precision.",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀f:(A → real). ∀h m:num.",
		Hypotheses: []string{
			"finite(S)",
			"card(S) ≤ 2 ^ m",
			"∀a:A. a ∈ S ⇒ disk_dyadic(h, f(a))",
		},
		Conclusion: "integer(&2 ^ h * Σ_{a∈S} f(a)) ∧ |Σ_{a∈S} f(a)| ≤ &2 ^ (h + m)",
	},
		func(a *Argument, S *Expr[Set[A]], f *Arrow[A, Real], h, m *Expr[Nat], finite, few, terms Fact) {
			scaled := a.Have(
				"each term scaled by 2^h is an integer, and each term is at most 2^h in size",
				"∀a:A. a ∈ S ⇒ integer(&2 ^ h * f(a)) ∧ |f(a)| ≤ &2 ^ h",
				By(terms, DiskDyadicDef))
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

// DiskDyadicWiden — a number that 2^m makes an integer and that is at most 2^n in size, with
// m ≤ n, is dyadic at precision n: 2^n·x is 2^(n − m) times the integer 2^m·x.
var DiskDyadicWiden = diskDyadicWidenThm{family.Add(registry.ProofEntry{
	Name: "DiskDyadicWiden",
	Key:  "prop_1e4dd194fb81eb4d",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. ∀x:real.",
		Hypotheses: []string{
			"integer(&2 ^ m * x)",
			"m ≤ n",
			"|x| ≤ &2 ^ n",
		},
		Conclusion: "disk_dyadic(n, x)",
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
				Unfold(DiskDyadicDef),
				By(
					bounded,
					scaled,
					integral,
					At(real_int.IntegerOfNum, a.TermAs[Nat]("2 ^ d")),
					At(real_int.IntegerClosedUnderMul, a.TermAs[Real]("&(2 ^ d)"), a.TermAs[Real]("&2 ^ m * x"))))
		}),
})}

// PolygonValueDyadic — the value of a polygon web of cost C is an integer at precision N·C·w and
// at most 2^((C + 32)·N·w) in size, at every boundary word. The value sums, over the symmetric
// labelings of the grid, a product of N table values, each dyadic at C·w; the labelings number at
// most two to the total width of the grid, which sums the loads, each at most 32w.
var PolygonValueDyadic = polygonValueDyadicThm{family.Add(registry.ProofEntry{
	Name: "PolygonValueDyadic",
	Key:  "prop_956320c757ef0987",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀C:num. " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"polygon_web(N, s, w, u, g, C)",
		},
		Conclusion: "integer(&2 ^ (N * C * w) * polygon_value(N, s, w, u, g, x)) ∧ " +
			"|polygon_value(N, s, w, u, g, x)| ≤ &2 ^ ((C + 32) * N * w)",
		Abbrev: Abbrev{
			{Name: "grid", Text: "set_cross({i:num | i < N}, {i:num | i < N})"},
			{Name: "total width", Text: "nat_sum(set_cross({i:num | i < N}, {i:num | i < N}), u)"},
			{Name: "assignments", Text: "indexed_functions(«grid», " +
				"    λp:prod(num, num). 0, " +
				"    λp:prod(num, num). {v:num | v < 2 ^ u(p)})"},
			{Name: "labelings", Text: "{a:prod(num, num) → num | " +
				"    a ∈ «assignments» ∧ (∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i)))}"},
			{Name: "weight", Text: "λa:(prod(num, num) → num). " +
				"    Π_{i<N} g(i, COND(i < s, x(i), 0), λj:num. a((i, j)))"},
		},
	},
		func(
			a *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			C *Expr[Nat],
			x *Arrow[Nat, Nat],
			web Fact,
		) {
			sites := a.TermAs[Set[Nat]]("{i:num | i < N}")
			parts := a.Conjuncts(
				a.Unfolded(web, PolygonWebDef),
				"there is a terminal",
				"the terminals are sites",
				"each site has load at most 32w, no loop, symmetric wires and tables dyadic at C·w")
			rows := parts[2]
			loads := a.Have(
				"each load is at most 32w, read in the reals",
				"∀i:num. i ∈ {i:num | i < N} ⇒ &polygon_load(N, u, i) ≤ &(32 * w)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inSites := b.Assume()
					b.Show(
						"the embedding of the numbers keeps the order",
						By(
							rows.At(i),
							inSites,
							At(real_construction.OfNumLessEq, b.TermAs[Nat]("polygon_load(N, u, i)"), b.TermAs[Nat]("32 * w"))))
				}))
			loadSum := a.Have(
				"so the N loads sum to at most N · 32w",
				"&(Σ_{i<N} polygon_load(N, u, i)) ≤ &card({i:num | i < N}) * &(32 * w)",
				By(
					loads,
					real_sum.NatSumBound.At(
						sites, a.TermAs[Fun[Nat, Nat]]("polygon_load(N, u)"), a.TermAs[Real]("&(32 * w)")),
					num_segment.FiniteBelowStrict.At(N)))
			byRows := a.Have(
				"summed row by row, the total width of the grid is the sum of the loads",
				"«total width» = Σ_{i<N} polygon_load(N, u, i)",
				Simp(Fwd(PolygonLoadDef), Fwd(nat_sum.NatSumDef)),
				By(
					monoidal.Fubini.Read(nat_sum.MonoidalNatAdd).At(
						sites,
						a.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. {j:num | j < N}"),
						a.TermAs[Op[Nat]]("λi:num. λj:num. u((i, j))")),
					num_segment.FiniteBelowStrict.At(N),
					At(set_product.SetCrossDef, sites, sites),
					At(pairs.PairedLambdaEta, u)))
			total := a.Have(
				"hence the total width is at most 32 · N · w",
				"«total width» ≤ 32 * N * w",
				ByArith(loadSum, byRows, num_segment.CardBelowStrict.At(N)))
			labelings := a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«labelings»")
			square := a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«assignments»")
			sized := a.Have(
				"the labelings of the grid number two to its total width",
				"has_size(«assignments», 2 ^ «total width»)",
				By(
					int_bounds.BoundedAssignmentsSize.At(a.TermAs[Set[Prod[Nat, Nat]]]("«grid»"), u),
					At(finite_set.FiniteProduct, sites, sites),
					num_segment.FiniteBelowStrict.At(N)))
			among := a.Have(
				"the symmetric labelings are labelings",
				"«labelings» ⊆ «assignments»",
				BySets())
			count := a.Have(
				"so the symmetric labelings are finitely many, at most 2^(32·N·w)",
				"finite(«labelings») ∧ card(«labelings») ≤ 2 ^ (32 * N * w)",
				ByArith(
					total,
					sized,
					among,
					At(cardinality.HasSizeDef, square, a.TermAs[Nat]("2 ^ «total width»")),
					At(finite_set.FiniteSubset, labelings, square),
					At(cardinality.CardSubset, labelings, square),
					nat_order.PowTwoMonotone.At(a.TermAs[Nat]("«total width»"), a.TermAs[Nat]("32 * N * w"))))
			terms := a.Have(
				"each term is a product of N table values, each dyadic at C·w",
				"∀a:(prod(num, num) → num). disk_dyadic(C * w * N, «weight»(a))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("a")
					factors := b.Have(
						"each factor is a table value",
						"∀i:num. i ∈ {i:num | i < N} ⇒ disk_dyadic(C * w, g(i, COND(i < s, x(i), 0), λj:num. a((i, j))))",
						By(rows))
					b.Show(
						"a product of N factors dyadic at C·w is dyadic at C·w·N",
						By(
							factors,
							At(
								DiskDyadicProduct,
								sites,
								b.TermAs[Fun[Nat, Real]]("λi:num. g(i, COND(i < s, x(i), 0), λj:num. a((i, j)))"),
								b.TermAs[Nat]("C * w")),
							num_segment.FiniteBelowStrict.At(N),
							num_segment.CardBelowStrict.At(N)))
				}))
			exponents := a.Have(
				"the exponents regroup",
				"N * C * w = C * w * N ∧ (C + 32) * N * w = C * w * N + 32 * N * w",
				ByArith())
			a.Show(
				"the polygon value sums the terms over the symmetric labelings",
				By(
					terms,
					count,
					exponents,
					At(PolygonValueDef, N, s, w, u, g, x),
					At(
						DiskDyadicSum,
						labelings,
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Real]]("«weight»"),
						a.TermAs[Nat]("C * w * N"),
						a.TermAs[Nat]("32 * N * w"))))
		}),
})}

// DiskNearWeightedSum — closeness modulo a power of two survives a weighted sum:
// when each p(y) is within 2^-H of q(y) modulo 2^H, and the weights are dyadic
// with denominator 2^E and size at most 2^F over at most 2^G indices, the weighted
// sums are within 2^-h of each other modulo 2^h, once H covers h + E and h + F + G.
// The chosen multiples of 2^H, weighted and rescaled, sum to an integer multiple of
// 2^h, and the errors add up to at most 2^G · 2^F · 2^-H.
var DiskNearWeightedSum = diskNearWeightedSumThm{family.Add(registry.ProofEntry{
	Name: "DiskNearWeightedSum",
	Key:  "prop_c8e7270f4fafe082",
	Build: family.Sections(Statement{
		Binders: "∀h H E F G:num. ∀Y:set(A). ∀c p q:(A → real).",
		Hypotheses: []string{
			"finite(Y)",
			"card(Y) ≤ 2 ^ G",
			"h + E ≤ H",
			"h + F + G ≤ H",
			"∀y:A. y ∈ Y ⇒ integer(&2 ^ E * c(y)) ∧ |c(y)| ≤ &2 ^ F ∧ disk_near(H, &1 / &2 ^ H, p(y), q(y))",
		},
		Conclusion: "disk_near(h, &1 / &2 ^ h, Σ_{y∈Y} c(y) * p(y), Σ_{y∈Y} c(y) * q(y))",
	}, diskNearWeightedSumSections),
})}

func diskNearWeightedSumSections(ctx *Script, headline string) *GoalStackNode {
	// A finite sum of integers is an integer: it is the image of the sum of
	// their integer parts.
	integerSum := ctx.Lemma(Statement{
		Binders: "∀Y:set(A). ∀f:(A → real).",
		Hypotheses: []string{
			"finite(Y)",
			"∀y:A. y ∈ Y ⇒ integer(f(y))",
		},
		Conclusion: "integer(Σ_{y∈Y} f(y))",
	},
		func(a *Argument, Y *Expr[Set[A]], f *Arrow[A, Real], finite, integers Fact) {
			parts := a.Have(
				"each term is the image of its integer part",
				"∀y:A. y ∈ Y ⇒ real_of_int(int_of_real(f(y))) = f(y)",
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					inY := b.Assume()
					b.Show(
						"an integer is the image of its integer part",
						By(integers.At(y), inY, real_int.IntOfRealMembership.At(f.Apply(y))))
				}))
			images := a.Have(
				"so the sum is the sum of the images of the integer parts",
				"Σ_{y∈Y} real_of_int(int_of_real(f(y))) = Σ_{y∈Y} f(y)",
				By(parts, real_sum.Congruence))
			integerParts := a.TermAs[Fun[A, Int]]("λy:A. int_of_real(f(y))")
			a.Show(
				"the image of an integer sum is an integer",
				By(
					Normalized,
					images,
					finite,
					real_int.IntSumBridge.At(Y, integerParts),
					real_int.RepresentativeIsInteger.At(a.TermAs[Int]("int_sum(Y, λy:A. int_of_real(f(y)))"))))
		})

	return ctx.Theorem(headline, func(
		arg *Argument,
		h, H, E, F, G *Expr[Nat],
		Y *Expr[Set[A]],
		c, p, q *Arrow[A, Real],
		finite, few, roomE, roomFG, weights Fact,
	) {
		_, multiples := arg.ObtainAs[Fun[A, Real]](
			"choose for each index the multiple of 2^H that brings p(y) near q(y)",
			"∃Z:(A → real). ∀y:A. y ∈ Y ⇒ integer(Z(y)) ∧ |p(y) - q(y) - &2 ^ H * Z(y)| ≤ &1 / &2 ^ H",
			By(weights, DiskNearDef))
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
				At(integerSum, Y, arg.TermAs[Fun[A, Real]]("λy:A. &2 ^ E * c(y) * Z(y) * &2 ^ (H - (h + E))"))))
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
		arg.Do(Simp(Fwd(DiskNearDef)))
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
	})
}
