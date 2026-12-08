package hilbert_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductHilbert — the direct sum of two complex Hilbert spaces is Hilbert.
// Its distance is bounded below by the max distance and above by twice that distance.
var ProductHilbert = productHilbertThm{family.Add(registry.ProofEntry{
	Name: "ProductHilbert",
	Key:  "prop_df45625c4da34bbe",
	Build: family.Sections(Statement{
		Binders: "∀M:module_ops(complex, A). " +
			"∀N:module_ops(complex, B). " +
			"∀p:(A → A → complex). " +
			"∀q:(B → B → complex).",
		Hypotheses: []string{"complex_hilbert_space(M, p)", "complex_hilbert_space(N, q)"},
		Conclusion: "complex_hilbert_space(product_module(M, N), direct_sum_inner(p, q))",
		Abbrev: Abbrev{
			{Name: "dM", Text: "norm_distance(M, hilbert_norm(p))"},
			{Name: "dN", Text: "norm_distance(N, hilbert_norm(q))"},
			{Name: "dmax", Text: "product_metric(norm_distance(M, hilbert_norm(p)), " +
				"    norm_distance(N, hilbert_norm(q)))"},
			{Name: "dh", Text: "norm_distance(product_module(M, N), hilbert_norm(direct_sum_inner(p, q)))"},
		},
	}, buildProductHilbert),
})}

func buildProductHilbert(ctx *Script, headline string) *GoalStackNode {
	productInner := productInnerSection(ctx)
	distanceBounds := productDistanceSection(ctx, productInner, productDistanceBoundsSection(ctx))
	transferComplete := productCompletenessSection(ctx)
	return ctx.Theorem(headline, func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		N *Expr[ModuleOps[Complex, B]],
		p *Arrow2[A, A, Complex],
		q *Arrow2[B, B, Complex],
		hilberts Fact,
	) {
		spaces := a.Conjuncts(
			hilberts,
			"the first factor is Hilbert",
			"the second factor is Hilbert")
		left := a.Conjuncts(
			a.Unfolded(spaces[0], HilbertSpace),
			"first inner product",
			"first complete norm distance")
		right := a.Conjuncts(
			a.Unfolded(spaces[1], HilbertSpace),
			"second inner product",
			"second complete norm distance")
		product := a.Have(
			"the direct sum form is an inner product",
			"complex_inner_space(product_module(M, N), direct_sum_inner(p, q))",
			By(left[0], right[0], At(productInner, M, N, p, q)))
		maxComplete := a.Have(
			"the max distance is complete on the product carrier",
			"metric_complete(set_cross(M.carrier, N.carrier), «dmax»)",
			By(
				left[1],
				right[1],
				complete_metric.ProductComplete.At(
					a.TermAs[Set[A]]("M.carrier"), a.TermAs[Fun2[A, A, Real]]("«dM»"),
					a.TermAs[Set[B]]("N.carrier"), a.TermAs[Fun2[B, B, Real]]("«dN»"))))
		comparable := a.Have(
			"the direct sum distance lies between one and two times the max distance",
			Statement{
				Binders: "∀x y:prod(A, B).",
				Hypotheses: []string{
					"x ∈ set_cross(M.carrier, N.carrier)",
					"y ∈ set_cross(M.carrier, N.carrier)",
				},
				Conclusion: "«dmax»(x, y) ≤ «dh»(x, y) ∧ «dh»(x, y) ≤ &2 * «dmax»(x, y)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Prod[A, B]]("x")
				y := b.FixAs[Prod[A, B]]("y")
				in := b.Assume()
				b.Show(
					"apply the comparison to the two vectors",
					By(left[0], right[0], in, At(distanceBounds, M, N, p, q, x, y)))
			}))
		complete := a.Have(
			"the direct sum distance is complete",
			"metric_complete(set_cross(M.carrier, N.carrier), «dh»)",
			By(
				maxComplete,
				comparable,
				At(
					ctx.AtTypeVars(transferComplete, TypeBinder.BindA[Prod[A, B]]()),
					a.TermAs[Set[Prod[A, B]]]("set_cross(M.carrier, N.carrier)"),
					a.TermAs[Fun2[Prod[A, B], Prod[A, B], Real]]("«dmax»"),
					a.TermAs[Fun2[Prod[A, B], Prod[A, B], Real]]("«dh»"))))
		a.Show(
			"the product carries a complete inner product",
			Unfold(HilbertSpace),
			By(product, complete))
	})
}

func productInnerSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:module_ops(complex, A). " +
			"∀N:module_ops(complex, B). " +
			"∀p:(A → A → complex). " +
			"∀q:(B → B → complex).",
		Hypotheses: []string{"complex_inner_space(M, p)", "complex_inner_space(N, q)"},
		Conclusion: "complex_inner_space(product_module(M, N), direct_sum_inner(p, q))",
	}, func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		N *Expr[ModuleOps[Complex, B]],
		p *Arrow2[A, A, Complex],
		q *Arrow2[B, B, Complex],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"the first inner product",
			"the second inner product")
		left := readInnerProduct(a, in[0])
		right := readInnerProduct(a, in[1])
		semiM := a.Have(
			"the first inner product is semidefinite",
			"complex_semi_inner(M, p)",
			By(in[0], InnerSpaceSemiInner.At(M, p)))
		semiN := a.Have(
			"the second inner product is semidefinite",
			"complex_semi_inner(N, q)",
			By(in[1], InnerSpaceSemiInner.At(N, q)))
		scalars := a.TermAs[module_record.RingOps[Complex]]("complex_ring")

		a.Do(Unfold(InnerProductSpace), SplitConjAll(
			Case(
				"the product is a complex module",
				By(left.moduleOn, right.moduleOn, module_homomorphism.ProductModuleOn.At(scalars, M, N))),
			Case(
				"the direct sum form is conjugate symmetric",
				Derive(func(b *Argument) {
					b.FixAs[Prod[A, B]]("x")
					b.FixAs[Prod[A, B]]("y")
					coordinates := b.Simplified(b.Assume(), Fwd(set_product.InCrossProjections))
					xf, yf := b.TermAs[A]("fst(x)"), b.TermAs[A]("fst(y)")
					xs, ys := b.TermAs[B]("snd(x)"), b.TermAs[B]("snd(y)")
					b.Show(
						"add the conjugate symmetry identities",
						Simp(Fwd(ProductInnerDef)),
						By(
							coordinates,
							left.symmetric.At(xf, yf),
							right.symmetric.At(xs, ys),
							complex_field.ConjAdd.At(
								b.TermAs[Complex]("p(fst(y), fst(x))"), b.TermAs[Complex]("q(snd(y), snd(x))"))))
				})),
			Case(
				"the direct sum form is additive in its first argument",
				Derive(func(b *Argument) {
					b.FixAs[Prod[A, B]]("x")
					b.FixAs[Prod[A, B]]("y")
					b.FixAs[Prod[A, B]]("z")
					coordinates := b.Simplified(b.Assume(), Fwd(set_product.InCrossProjections))
					b.Show(
						"add the two coordinate additivity identities",
						Simp(Fwd(ProductInnerDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						ByArith(
							coordinates,
							left.add.At(b.TermAs[A]("fst(x)"), b.TermAs[A]("fst(y)"), b.TermAs[A]("fst(z)")),
							right.add.At(b.TermAs[B]("snd(x)"), b.TermAs[B]("snd(y)"), b.TermAs[B]("snd(z)"))))
				})),
			Case(
				"the direct sum form is homogeneous in its first argument",
				Derive(func(b *Argument) {
					c := b.FixAs[Complex]("c")
					b.FixAs[Prod[A, B]]("x")
					b.FixAs[Prod[A, B]]("y")
					coordinates := b.Simplified(b.Assume(), Fwd(set_product.InCrossProjections))
					b.Show(
						"factor the common scalar from the coordinate forms",
						Simp(Fwd(ProductInnerDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						ByArith(
							coordinates,
							left.scale.At(c, b.TermAs[A]("fst(x)"), b.TermAs[A]("fst(y)")),
							right.scale.At(c, b.TermAs[B]("snd(x)"), b.TermAs[B]("snd(y)"))))
				})),
			Case(
				"the direct sum form is positive definite",
				Derive(func(b *Argument) {
					x := b.FixAs[Prod[A, B]]("x")
					coordinates := b.Simplified(b.Assume(), Fwd(set_product.InCrossProjections))
					productDiagonal(b, M, N, p, q, x, coordinates, semiM, semiN, left.definite, right.definite)
				})),
		))
	})
}

func productDiagonal(
	a *Argument,
	M *Expr[ModuleOps[Complex, A]], N *Expr[ModuleOps[Complex, B]],
	p *Arrow2[A, A, Complex], q *Arrow2[B, B, Complex],
	x *Expr[Prod[A, B]],
	xIn, semiM, semiN, left, right Fact,
) {
	xf, xs := a.TermAs[A]("fst(x)"), a.TermAs[B]("snd(x)")
	diagM := a.Have(
		"the first diagonal is nonnegative and detects zero",
		"&0 ≤ re(p(fst(x), fst(x))) ∧ (p(fst(x), fst(x)) = &0 ⇔ fst(x) = M.zero)",
		By(xIn, At(left, xf)))
	diagN := a.Have(
		"the second diagonal is nonnegative and detects zero",
		"&0 ≤ re(q(snd(x), snd(x))) ∧ (q(snd(x), snd(x)) = &0 ⇔ snd(x) = N.zero)",
		By(xIn, At(right, xs)))
	realM := a.Have(
		"the first diagonal equals its real part in ℂ",
		"p(fst(x), fst(x)) = complex_of_real(re(p(fst(x), fst(x))))",
		By(xIn, semiM, SemiInnerDiagonal.At(M, p, xf)))
	realN := a.Have(
		"the second diagonal equals its real part in ℂ",
		"q(snd(x), snd(x)) = complex_of_real(re(q(snd(x), snd(x))))",
		By(xIn, semiN, SemiInnerDiagonal.At(N, q, xs)))
	sum := a.TermAs[Real]("re(p(fst(x), fst(x))) + re(q(snd(x), snd(x)))")
	uTerm, vTerm := a.TermAs[Real]("re(p(fst(x), fst(x)))"), a.TermAs[Real]("re(q(snd(x), snd(x)))")
	sumReal := a.Have(
		"the product diagonal is the real sum of the two diagonal parts",
		"direct_sum_inner(p, q, x, x) = complex_of_real(re(p(fst(x), fst(x))) + re(q(snd(x), snd(x))))",
		By(realM, realN, ProductInnerDef.At(p, q, x, x), complex_field.OfRealAdd.At(uTerm, vTerm)))
	sumZero := a.Have(
		"the sum vanishes precisely when both nonnegative parts vanish",
		"re(p(fst(x), fst(x))) + re(q(snd(x), snd(x))) = &0 ⇔ "+
			"re(p(fst(x), fst(x))) = &0 ∧ re(q(snd(x), snd(x))) = &0",
		SplitIff(
			Forward(
				"both nonnegative summands must vanish",
				Derive(func(b *Argument) {
					zero := b.Hyp("re(p(fst(x), fst(x))) + re(q(snd(x), snd(x))) = &0")
					b.Show(
						"each summand is bounded by the sum",
						ByArith(zero, diagM, diagN))
				})),
			Backward(
				"two zero summands add to zero",
				Derive(func(b *Argument) {
					zero := b.Hyp("re(p(fst(x), fst(x))) = &0 ∧ re(q(snd(x), snd(x))) = &0")
					b.Show(
						"evaluate their sum",
						ByArith(zero))
				})),
		))
	zero := a.TermAs[Real]("&0")
	vanishes := a.Have(
		"the direct sum diagonal vanishes exactly when both coordinate diagonals vanish",
		"direct_sum_inner(p, q, x, x) = &0 ⇔ p(fst(x), fst(x)) = &0 ∧ q(snd(x), snd(x)) = &0",
		By(
			realM,
			realN,
			sumReal,
			sumZero,
			complex_field.OfRealInjective.At(uTerm, zero),
			complex_field.OfRealInjective.At(vTerm, zero),
			complex_field.OfRealInjective.At(sum, zero)))
	zeroPair := a.Have(
		"a pair is zero exactly when both its coordinates are",
		"x = (M.zero, N.zero) ⇔ fst(x) = M.zero ∧ snd(x) = N.zero",
		By(pairs.PairEta.At(x), pairs.PairEq.At(xf, xs, a.TermAs[A]("M.zero"), a.TermAs[B]("N.zero"))))
	a.Do(SplitConj(
		Case(
			"the sum of the two diagonal parts is nonnegative",
			ByArith(sumReal, diagM, diagN, complex_field.PartsOfReal.At(sum))),
		Case(
			"the diagonal vanishes exactly at the zero vector",
			By(diagM, diagN, vanishes, zeroPair)),
	))
}

func productDistanceBoundsSection(ctx *Script) *GoalStackNode {
	squareOrder := ctx.Lemma(Statement{
		Binders:    "∀u v:real.",
		Hypotheses: []string{"&0 ≤ u", "&0 ≤ v", "u ^ 2 ≤ v ^ 2"},
		Conclusion: "u ≤ v",
	}, func(a *Argument, u, v *Expr[Real], given Fact) {
		a.Show(
			"the absolute values coincide with the given nonnegative reals",
			By(
				given,
				real_sgn_abs.AbsFixedIffNonneg.At(u),
				real_sgn_abs.AbsFixedIffNonneg.At(v),
				real_pow.AbsLessEqIffPowTwoLessEq.At(u, v)))
	})

	return ctx.Lemma(Statement{
		Binders:    "∀u v h:real.",
		Hypotheses: []string{"&0 ≤ u", "&0 ≤ v", "&0 ≤ h", "h ^ 2 = u ^ 2 + v ^ 2"},
		Conclusion: "max(u, v) ≤ h ∧ h ≤ &2 * max(u, v)",
	}, func(a *Argument, u, v, h *Expr[Real], given Fact) {
		parts := a.Conjuncts(
			given,
			"first coordinate nonnegative",
			"second coordinate nonnegative",
			"product distance nonnegative",
			"the two coordinate squares sum to the product square")
		uSquare := a.Have(
			"the first square is at most the sum of squares",
			"u ^ 2 ≤ h ^ 2",
			ByArith(parts[3], real_pow.PowTwoNonneg.At(v)))
		vSquare := a.Have(
			"the second square is at most the sum of squares",
			"v ^ 2 ≤ h ^ 2",
			ByArith(parts[3], real_pow.PowTwoNonneg.At(u)))
		uBound := a.Have(
			"the first coordinate is bounded by the product distance",
			"u ≤ h",
			By(parts[0], parts[2], uSquare, At(squareOrder, u, h)))
		vBound := a.Have(
			"the second coordinate is bounded by the product distance",
			"v ≤ h",
			By(parts[1], parts[2], vSquare, At(squareOrder, v, h)))
		cross := a.Have(
			"the cross term in the square of the sum is nonnegative",
			"&0 ≤ u * v",
			By(parts[0], parts[1], real_construction.LessEqMul.At(u, v)))
		multiplications := a.Have(
			"adding the cross terms only increases the square",
			"h * h ≤ (u + v) * (u + v)",
			ByArith(parts[3], cross, real_pow.PowTwo.At(u), real_pow.PowTwo.At(v), real_pow.PowTwo.At(h)))
		sum := a.TermAs[Real]("u + v")
		sumSquare := a.Have(
			"the squared product distance is at most the squared sum",
			"h ^ 2 ≤ (u + v) ^ 2",
			By(Normalized, multiplications, real_pow.PowTwo.At(h), real_pow.PowTwo.At(sum)))
		sumNonneg := a.Have(
			"the sum is nonnegative",
			"&0 ≤ u + v",
			ByArith(parts[0], parts[1]))
		sumBound := a.Have(
			"the product distance is at most the sum",
			"h ≤ u + v",
			By(parts[2], sumNonneg, sumSquare, At(squareOrder, h, sum)))
		a.Do(SplitConj(
			Case(
				"both coordinates are bounded by the product distance",
				By(uBound, vBound, real_sup_inf.MaxLessEq.At(u, v, h))),
			Case(
				"h is at most twice the max",
				ByArith(sumBound, real_sup_inf.MaxUpperBound.At(u, v))),
		))
	})
}

func productDistanceSection(
	ctx *Script,
	productInner, distanceOrder *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:module_ops(complex, A). " +
			"∀N:module_ops(complex, B). " +
			"∀p:(A → A → complex). " +
			"∀q:(B → B → complex). " +
			"∀x y:prod(A, B).",
		Hypotheses: []string{
			"complex_inner_space(M, p)", "complex_inner_space(N, q)",
			"x ∈ set_cross(M.carrier, N.carrier)", "y ∈ set_cross(M.carrier, N.carrier)",
		},
		Conclusion: "«dmax»(x, y) ≤ «dh»(x, y) ∧ «dh»(x, y) ≤ &2 * «dmax»(x, y)",
		Abbrev: Abbrev{
			{Name: "dx", Text: "M.add(fst(x), M.neg(fst(y)))"},
			{Name: "dy", Text: "N.add(snd(x), N.neg(snd(y)))"},
			{Name: "dxy", Text: "(M.add(fst(x), M.neg(fst(y))), N.add(snd(x), N.neg(snd(y))))"},
		},
	}, func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		N *Expr[ModuleOps[Complex, B]],
		p *Arrow2[A, A, Complex],
		q *Arrow2[B, B, Complex],
		x, y *Expr[Prod[A, B]],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"the first inner product",
			"the second inner product",
			"x in the product carrier",
			"y in the product carrier")
		productModule := a.TermAs[ModuleOps[Complex, Prod[A, B]]]("product_module(M, N)")
		sumInner := a.TermAs[Fun2[Prod[A, B], Prod[A, B], Complex]]("direct_sum_inner(p, q)")
		product := a.Have(
			"the direct sum form is an inner product",
			"complex_inner_space(product_module(M, N), direct_sum_inner(p, q))",
			By(parts[0], parts[1], At(productInner, M, N, p, q)))
		semiM := a.Have(
			"the first inner product has the semidefinite laws",
			"complex_semi_inner(M, p)",
			By(parts[0], InnerSpaceSemiInner.At(M, p)))
		semiN := a.Have(
			"the second inner product has the semidefinite laws",
			"complex_semi_inner(N, q)",
			By(parts[1], InnerSpaceSemiInner.At(N, q)))
		semiP := a.Have(
			"the product inner product has the semidefinite laws",
			"complex_semi_inner(product_module(M, N), direct_sum_inner(p, q))",
			By(product, InnerSpaceSemiInner.At(productModule, sumInner)))
		cM, cN := a.TermAs[Set[A]]("M.carrier"), a.TermAs[Set[B]]("N.carrier")
		xIn := a.Simplified(parts[2], Fwd(set_product.InCrossProjections))
		yIn := a.Simplified(parts[3], Fwd(set_product.InCrossProjections))
		xf, yf := a.TermAs[A]("fst(x)"), a.TermAs[A]("fst(y)")
		xs, ys := a.TermAs[B]("snd(x)"), a.TermAs[B]("snd(y)")
		dx, dy, dxy := a.TermAs[A]("«dx»"), a.TermAs[B]("«dy»"), a.TermAs[Prod[A, B]]("«dxy»")
		additiveM := module.AddGroupOn.Read(readSemiInner(a, semiM).moduleOn)
		inverseM := a.Have(
			"the first carrier contains the inverse of its coordinate",
			"M.neg(fst(y)) ∈ M.carrier",
			By(yIn, group.InvIn.Read(additiveM).AsFact().At(yf)))
		dxIn := a.Have(
			"the first carrier contains the coordinate difference",
			"«dx» ∈ M.carrier",
			By(xIn, inverseM, group.MulIn.Read(additiveM).AsFact().At(xf, a.TermAs[A]("M.neg(fst(y))"))))
		additiveN := module.AddGroupOn.Read(readSemiInner(a, semiN).moduleOn)
		inverseN := a.Have(
			"the second carrier contains the inverse of its coordinate",
			"N.neg(snd(y)) ∈ N.carrier",
			By(yIn, group.InvIn.Read(additiveN).AsFact().At(ys)))
		dyIn := a.Have(
			"the second carrier contains the coordinate difference",
			"«dy» ∈ N.carrier",
			By(xIn, inverseN, group.MulIn.Read(additiveN).AsFact().At(xs, a.TermAs[B]("N.neg(snd(y))"))))
		difference := a.Have(
			"the product difference is the pair of coordinate differences",
			"product_module(M, N).add(x, product_module(M, N).neg(y)) = «dxy»",
			Simp(Fwd(module_record.ProductModuleDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			Basic())
		dxyIn := a.Have(
			"the pair of differences belongs to the product carrier",
			"«dxy» ∈ set_cross(M.carrier, N.carrier)",
			By(
				dxIn,
				dyIn,
				set_product.InCrossProjections.At(cM, cN, dxy),
				pairs.Fst.At(dx, dy),
				pairs.Snd.At(dx, dy)))

		squares := a.Have(
			"the squared norm of the difference sums the squared coordinate norms",
			"hilbert_norm(direct_sum_inner(p, q), «dxy») ^ 2 = "+
				"hilbert_norm(p, «dx») ^ 2 + hilbert_norm(q, «dy») ^ 2",
			By(
				dxIn,
				dyIn,
				dxyIn,
				semiM,
				semiN,
				semiP,
				SemiInnerNormSquare.At(M, p, dx),
				SemiInnerNormSquare.At(N, q, dy),
				SemiInnerNormSquare.At(productModule, sumInner, dxy),
				ProductInnerDef.At(p, q, dxy, dxy),
				pairs.Fst.At(dx, dy),
				pairs.Snd.At(dx, dy),
				complex_field.PartsAdd.At(a.TermAs[Complex]("p(«dx», «dx»)"), a.TermAs[Complex]("q(«dy», «dy»)"))))
		vM := a.TermAs[Fun[A, Real]]("hilbert_norm(p)")
		vN := a.TermAs[Fun[B, Real]]("hilbert_norm(q)")
		vP := a.TermAs[Fun[Prod[A, B], Real]]("hilbert_norm(direct_sum_inner(p, q))")
		firstDistanceDef := NormDistanceDef.At(M, vM, xf, yf)
		secondDistanceDef := NormDistanceDef.At(N, vN, xs, ys)
		sumDistanceNorm := a.Have(
			"the direct sum distance is the norm of the pair of differences",
			"«dh»(x, y) = hilbert_norm(direct_sum_inner(p, q), «dxy»)",
			By(difference, NormDistanceDef.At(productModule, vP, x, y)))
		distanceSquares := a.Have(
			"the direct sum distance squared sums the squares of the coordinate distances",
			"«dh»(x, y) ^ 2 = «dM»(fst(x), fst(y)) ^ 2 + «dN»(snd(x), snd(y)) ^ 2",
			By(squares, firstDistanceDef, secondDistanceDef, sumDistanceNorm))
		firstNonneg := a.Have(
			"the first coordinate distance is a norm, hence nonnegative",
			"&0 ≤ «dM»(fst(x), fst(y))",
			By(semiM, dxIn, firstDistanceDef, SemiInnerNormNonneg.At(M, p, dx)))
		secondNonneg := a.Have(
			"the second coordinate distance is a norm, hence nonnegative",
			"&0 ≤ «dN»(snd(x), snd(y))",
			By(semiN, dyIn, secondDistanceDef, SemiInnerNormNonneg.At(N, q, dy)))
		sumNonneg := a.Have(
			"the direct sum distance is a norm, hence nonnegative",
			"&0 ≤ «dh»(x, y)",
			By(semiP, dxyIn, sumDistanceNorm, SemiInnerNormNonneg.At(productModule, sumInner, dxy)))
		distances := a.Have(
			"the norm distance is between the max distance and twice the max distance",
			"max(«dM»(fst(x), fst(y)), «dN»(snd(x), snd(y))) ≤ «dh»(x, y) ∧ "+
				"«dh»(x, y) ≤ &2 * max(«dM»(fst(x), fst(y)), «dN»(snd(x), snd(y)))",
			By(
				firstNonneg,
				secondNonneg,
				sumNonneg,
				distanceSquares,
				At(
					distanceOrder,
					a.TermAs[Real]("«dM»(fst(x), fst(y))"),
					a.TermAs[Real]("«dN»(snd(x), snd(y))"),
					a.TermAs[Real]("«dh»(x, y)"))))
		a.Show(
			"the max is the product metric",
			By(
				distances,
				metric_space.ProductMetricDef.At(
					a.TermAs[Fun2[A, A, Real]]("«dM»"), a.TermAs[Fun2[B, B, Real]]("«dN»"), x, y)))
	})
}

func productCompletenessSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀S:set(A). ∀d e:(A → A → real).",
		Hypotheses: []string{
			"metric_complete(S, d)",
			"∀u v:A. u ∈ S ∧ v ∈ S ⇒ d(u, v) ≤ e(u, v) ∧ e(u, v) ≤ &2 * d(u, v)",
		},
		Conclusion: "metric_complete(S, e)",
	}, func(a *Argument, S *Expr[Set[A]], d, e *Arrow2[A, A, Real], given Fact) {
		parts := a.Conjuncts(
			given,
			"the smaller distance is complete",
			"each distance bounds the other")
		complete, comparable := a.Unfolded(parts[0], complete_metric.MetricCompleteDef), parts[1]
		a.Show(
			"a Cauchy sequence for the larger distance has a limit in the carrier",
			Unfold(complete_metric.MetricCompleteDef),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, A]]("x")
				cauchy := b.Assume()
				laws := b.Conjuncts(
					b.Unfolded(cauchy, complete_metric.MetricCauchyDef),
					"every term lies in the carrier",
					"the larger distance between tail terms tends to zero")
				termsIn, tail := laws[0], laws[1]
				cauchyD := b.Have(
					"the same sequence is Cauchy for the smaller distance",
					"metric_cauchy(S, d, x)",
					Unfold(complete_metric.MetricCauchyDef),
					SplitConj(
						Case(
							"each term is still in the carrier",
							By(termsIn)),
						Case(
							"the same tail works at each tolerance",
							Derive(func(c *Argument) {
								eps := c.FixAs[Real]("ε")
								positive := c.Assume()
								eventual := c.Have(
									"the larger tail distances are below ε",
									"∃k:num. ∀m n:num. k ≤ m ∧ k ≤ n ⇒ e(x(m), x(n)) < ε",
									By(positive, At(tail, eps)))
								k, eventually := c.UnpackAs[Nat](eventual, "k")
								c.Take(k)
								m, n := c.FixAs[Nat]("m"), c.FixAs[Nat]("n")
								beyond := c.Assume()
								xm, xn := c.TermAs[A]("x(m)"), c.TermAs[A]("x(n)")
								lower := c.Have(
									"the d-distance is at most the e-distance",
									"d(x(m), x(n)) ≤ e(x(m), x(n))",
									By(At(termsIn, m), At(termsIn, n), At(comparable, xm, xn)))
								c.Show(
									"the d-distance is below ε on the tail",
									ByArith(lower, beyond, At(eventually, m, n)))
							})),
					))
				exists := b.Have(
					"completeness gives a limit for d",
					"∃l:A. metric_converges_to(S, d, x, l)",
					By(cauchyD, At(complete, x)))
				l, limitD := b.UnpackAs[A](exists, "l")
				limit := b.Conjuncts(
					b.Unfolded(limitD, complete_metric.MetricConvergesToDef),
					"the limit lies in the carrier",
					"each term lies in the carrier",
					"the d-distance to the limit tends to zero")
				b.Take(l)
				b.Do(Unfold(complete_metric.MetricConvergesToDef), SplitConjAll(
					Case(
						"the limit lies in the carrier",
						By(limit[0])),
					Case(
						"the sequence lies in the carrier",
						By(termsIn)),
					Case(
						"half the tolerance for d suffices for e",
						Derive(func(c *Argument) {
							c.FixAs[Real]("ε")
							positive := c.Assume()
							half := c.TermAs[Real]("ε / &2")
							halfPositive := c.Have(
								"half the tolerance is positive",
								"&0 < ε / &2",
								ByArith(positive))
							eventual := c.Have(
								"d is below half the tolerance on a tail",
								"∃k:num. ∀n:num. k ≤ n ⇒ d(x(n), l) < ε / &2",
								By(halfPositive, At(limit[2], half)))
							k, eventually := c.UnpackAs[Nat](eventual, "k")
							c.Take(k)
							n := c.FixAs[Nat]("n")
							beyond := c.Assume()
							xn := c.TermAs[A]("x(n)")
							upper := c.Have(
								"the e-distance to the limit is at most twice the d-distance",
								"e(x(n), l) ≤ &2 * d(x(n), l)",
								By(At(termsIn, n), limit[0], At(comparable, xn, l)))
							c.Show(
								"e is below ε on the same tail",
								ByArith(upper, beyond, At(eventually, n)))
						})),
				))
			}))
	})
}
