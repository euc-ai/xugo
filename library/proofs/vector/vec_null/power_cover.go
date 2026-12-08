// A power bound of order q on a bounded subset of ℝⁿ makes its image null in
// ℝᵐ when n < mq: a fine grid of source cells maps into small target cubes.

package vec_null

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_series"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// BoundedPowerImageNull — a power bound of order q on a bounded set in ℝⁿ makes its image null in ℝᵐ when n < m·q.
var BoundedPowerImageNull = boundedPowerImageNullThm{family.Add(registry.ProofEntry{
	Name: "BoundedPowerImageNull",
	Key:  "prop_d40e11dc4d6179a7",
	Build: family.Theorem(Statement{
		Binders: "∀n m q:num. ∀S:set(num → real). ∀f:((num → real) → num → real). ∀B C:real.",
		Hypotheses: []string{
			"n < m * q",
			"&0 < B",
			"&0 ≤ C",
			"∀x:(num → real). x ∈ S ⇒ vec⟨n⟩(x) ∧ vec⟨m⟩(f(x)) ∧ ‖x‖_n ≤ B",
			"∀x y:(num → real). x ∈ S ∧ y ∈ S ⇒ ‖f(x) - f(y)‖_m ≤ C * ‖x - y‖_n ^ q",
		},
		Conclusion: "vec_null_set⟨m⟩(image(f, S))",
	}, func(
		a *Argument,
		n, m, q *Expr[Nat],
		S *Expr[Set[Fun[Nat, Real]]],
		f *Arrow2[Fun[Nat, Real], Nat, Real],
		B, C *Expr[Real],
		dimension, positiveB, nonnegativeC, bounded, estimate Fact,
	) {
		positiveM := a.Have(
			"the target dimension is positive",
			"0 < m",
			ByArith(dimension))
		carried := a.Have(
			"the image lies in the target vector carrier",
			"image(f, S) ⊆ {y:num → real | vec⟨m⟩(y)}",
			BySets(bounded))
		finiteCovers := a.Have(
			"for each ε > 0 the images of a fine grid's cells lie in "+
				"finitely many cubes of one radius, of total volume below ε",
			Statement{
				Binders:    "∀ε:real.",
				Hypotheses: []string{"&0 < ε"},
				Conclusion: "∃N:num. ∃c:(num → num → real). ∃r:real. " +
					"    &0 ≤ r ∧ " +
					"    (∀j:num. j < N ⇒ vec⟨m⟩(c(j))) ∧ " +
					"    (∀z:(num → real). z ∈ image(f, S) ⇒ ∃j:num. j < N ∧ ∀i:num. i < m ⇒ |z(i) - c(j, i)| < r) ∧ " +
					"    &N * (&2 * r) ^ m < ε",
			},
			Derive(func(b *Argument) {
				boundedPowerCover(b, n, m, q, B, C, dimension, positiveB, nonnegativeC, bounded, estimate)
			}))
		a.Show(
			"so the image is null",
			By(
				positiveM,
				carried,
				finiteCovers,
				NullSetFiniteCubes.At(m, a.TermAs[Set[Fun[Nat, Real]]]("image(f, S)"))))
	}),
})}

// paddedCubeSeriesSum — N cubes of radius R in dimension m, padded by cubes of radius zero, have
// volumes whose series sums to N·(2R)^m: the first N terms are the common volume and the rest
// vanish, so every partial sum from N on is the prefix sum.
var paddedCubeSeriesSum = paddedCubeSeriesSumThm{family.Add(registry.ProofEntry{
	Name: "paddedCubeSeriesSum",
	Key:  "prop_d48f4182ab0f5804",
	Build: family.Theorem(Statement{
		Binders:    "∀m N:num. ∀R:real.",
		Hypotheses: []string{"0 < m"},
		Conclusion: "real_sums(λj:num. (&2 * COND(j < N, R, &0)) ^ m, &N * (&2 * R) ^ m)",
	}, func(a *Argument, m, N *Expr[Nat], R *Expr[Real], positiveM Fact) {
		u, padded := a.LetAs[Fun[Nat, Real]]("u", "λj:num. (&2 * COND(j < N, R, &0)) ^ m")
		K, prefix := a.LetAs[Set[Nat]]("K", "{j:num | j < N}")
		nonzeroM := a.Have(
			"the exponent is nonzero",
			"m ≠ 0",
			By(positiveM, nat_order.PosIffNonzero))
		inside := a.Have(
			"the first N terms all have the given cube volume",
			"∀j:num. j ∈ K ⇒ u(j) = (&2 * R) ^ m",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				member := b.Assume()
				below := b.Have(
					"the index is below N",
					"j < N",
					BySets(member, prefix))
				b.Do(Simp(Fwd(padded), Fwd(below)), Basic())
			}))
		outside := a.Have(
			"all padded terms have zero volume",
			"∀j:num. j ∉ K ⇒ u(j) = &0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				notMember := b.Assume()
				past := b.Have(
					"the index is outside the first N terms",
					"¬(j < N)",
					BySets(notMember, prefix))
				b.Do(Simp(
					Fwd(padded),
					Fwd(past),
					Fwd(real_ring.MulRightZero),
					Fwd(real_pow.ZeroPow),
					Fwd(nonzeroM)), Basic())
			}))
		size := a.Have(
			"the prefix has N entries",
			"finite(K) ∧ card(K) = N",
			Simp(Fwd(prefix)),
			By(
				cardinality.HasSizeDef.At(a.TermAs[Set[Nat]]("{j:num | j < N}"), N),
				num_segment.HasSizeBelowStrict.At(N)))
		constant := a.TermAs[Real]("(&2 * R) ^ m")
		firstN := a.Have(
			"the prefix sum is N times the common volume",
			"Σ_{j∈K} u(j) = &N * (&2 * R) ^ m",
			By(
				inside,
				size,
				real_sum.Congruence.At(K, u, a.TermAs[Fun[Nat, Real]]("λj:num. (&2 * R)^m")),
				real_sum.Const.At(K, constant)))
		stable := a.Have(
			"partial sums agree with the prefix sum from index N onward",
			"∀l:num. N ≤ l ⇒ &N * (&2 * R) ^ m = Σ_{j∈0 .. l} u(j)",
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				pastPrefix := b.Assume()
				inc := b.Have(
					"the partial sum includes the first N terms",
					"K ⊆ 0 .. l",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						member := c.Assume()
						before := c.Have(
							"the index is below N",
							"j < N",
							BySets(member, prefix))
						c.Do(ByArith(before, pastPrefix, num_segment.MembershipFromZero.At(j, l)))
					}))
				zero := b.TermAs[Nat]("0")
				interval := b.TermAs[Set[Nat]]("0 .. l")
				b.Do(BySets(
					outside,
					inc,
					firstN,
					num_segment.Finite.At(zero, l),
					real_sum.Superset.At(K, interval, u)))
			}))
		total := a.TermAs[Real]("&N * (&2 * R) ^ m")
		a.Do(Simp(Fwd(real_series.RealSumsDef), Rev(padded)), By(
			stable,
			real_sequences.LimitConst.At(total),
			real_sequences.LimitEventuallyEqual.At(a.TermAs[Fun[Nat, Real]]("λl:num. &N * (&2 * R) ^ m"),
				a.TermAs[Fun[Nat, Real]]("λl:num. Σ_{j∈0 .. l} u(j)"), total, N)))
	}),
})}

// boundedPowerCover covers f(S), at a given ε, by finitely many cubes of one radius about the
// images of a fine grid's cells.
func boundedPowerCover(a *Argument, n, m, q *Expr[Nat], B, C *Expr[Real],
	dimension, positiveB, nonnegativeC, bounded, estimate Fact,
) {
	ε := a.FixAs[Real]("ε")
	positive := a.Assume()
	H, diameter := a.LetAs[Real]("H", "&4 * B * &n")
	D, radiusFactor := a.LetAs[Real]("D", "&1 + C * H ^ q")
	M, volumeFactor := a.LetAs[Real]("M", "&2 ^ n * (&2 * D) ^ m")
	nonnegativeH := a.Have(
		"the coefficient in the distance bound is nonnegative",
		"&0 ≤ H",
		ByArith(diameter, positiveB))
	positiveD := a.Have(
		"the radius numerator is positive",
		"&0 < D",
		ByArith(radiusFactor, nonnegativeC, nonnegativeH, real_pow.PowNonneg.At(H, q)))
	positiveM := a.Have(
		"the volume coefficient is positive",
		"&0 < M",
		ByArith(
			volumeFactor,
			positiveD,
			real_pow.PowPos.At(a.TermAs[Real]("&2"), n),
			real_pow.PowPos.At(a.TermAs[Real]("&2 * D"), m)))
	p, fine := a.Unpack(GroupPremises(positive, real_archimedean.Archimedean.At(ε, M)), "p")
	positiveCast := a.Have(
		"the grid parameter is positive as a real",
		"&0 < &p",
		ByArith(positiveM, fine, positive))
	positiveP := a.Have(
		"the grid parameter is a positive natural",
		"0 < p",
		ByArith(positiveCast))
	N, gridSize := a.LetAs[Nat]("N", "(p + 1) ^ n")
	R, radius := a.LetAs[Real]("R", "D / &p ^ q")
	pPower := a.TermAs[Real]("&p ^ q")
	positivePPower := a.Have(
		"p^q is positive",
		"&0 < &p ^ q",
		By(positiveCast, real_pow.PowPos.At(a.TermAs[Real]("&p"), q)))
	positiveR := a.Have(
		"the covering radius is positive",
		"&0 < R",
		ByArith(radius, positiveD, positivePPower))
	radiusScale := a.Have(
		"the radius times p^q is its numerator D",
		"R * &p ^ q = D",
		By(radius, positivePPower, real_order_field.EqDivMulLeft.At(R, D, pPower)))
	_, total := a.LetAs[Real]("W", "&N * (&2 * R) ^ m")
	gridBound := a.Have(
		"the number of cells is at most (2p)^n",
		"&N ≤ &2 ^ n * &p ^ n",
		Derive(func(b *Argument) {
			castSize := b.Have(
				"express the real cell count as a power",
				"&N = &(p + 1) ^ n",
				By(Normalized, gridSize, real_pow.OfNumPow.At(b.TermAs[Nat]("p + 1"), n)))
			double := b.Have(
				"p plus one is at most twice p",
				"&(p + 1) ≤ &2 * &p",
				ByArith(positiveP, At(real_construction.OfNumAdd, p, b.TermAs[Nat]("1"))))
			b.Do(ByArith(
				castSize,
				double,
				real_pow.PowMonoBase.At(b.TermAs[Real]("&(p + 1)"),
					b.TermAs[Real]("&2 * &p"), n),
				real_pow.MulPowDistrib.At(b.TermAs[Real]("&2"), b.TermAs[Real]("&p"), n)))
		}))
	exponentBound := a.Have(
		"p^(n+1) is at most (p^q)^m, since n < mq",
		"&p ^ n * &p ≤ (&p ^ q) ^ m",
		ByArith(
			positiveP,
			dimension,
			real_pow.PowAddOne.At(a.TermAs[Real]("&p"), n),
			real_pow.PowPow.At(a.TermAs[Real]("&p"), q, m),
			real_pow.PowMonoExp.At(a.TermAs[Real]("&p"), a.TermAs[Nat]("n + 1"), a.TermAs[Nat]("q * m"))))
	scaledCube := a.Have(
		"multiplying a cube volume by (p^q)^m clears its denominator",
		"(&2 * R) ^ m * (&p ^ q) ^ m = (&2 * D) ^ m",
		Derive(func(b *Argument) {
			scaledDiameter := b.Have(
				"multiplying the cube diameter by p^q gives 2D",
				"(&2 * R) * &p ^ q = &2 * D",
				ByArith(radiusScale))
			b.Do(Simp(Rev(real_pow.MulPowDistrib), Fwd(scaledDiameter)), Basic())
		}))
	scaledTotal := a.Have(
		"the scaled total is bounded by M times p^n",
		"W * (&p ^ q) ^ m ≤ M * &p ^ n",
		Derive(func(b *Argument) {
			exact := b.Have(
				"remove the denominator from every grid cube volume",
				"W * (&p ^ q) ^ m = &N * (&2 * D) ^ m",
				ByArith(total, Scaled(b.TermAs[Real]("&N"), scaledCube)))
			b.Do(ByArith(
				exact,
				volumeFactor,
				gridBound,
				positiveD,
				real_pow.PowPos.At(b.TermAs[Real]("&2 * D"), m)))
		}))
	scaledBudget := a.Have(
		"the Archimedean choice of p bounds the scaled volume by the scaled budget",
		"M * &p ^ n < ε * (&p ^ q) ^ m",
		ByArith(fine, positive, positiveCast, exponentBound, real_pow.PowPos.At(a.TermAs[Real]("&p"), n)))
	small := a.Have(
		"the total volume is below ε",
		"W < ε",
		ByArith(scaledTotal, scaledBudget, positivePPower, real_pow.PowPos.At(pPower, m)))
	headroom := a.Have(
		"the output radius strictly exceeds the power bound for a "+
			"cell: the 1 in D is the strict margin the open cubes need",
		"C * (H / &p) ^ q < R",
		Derive(func(b *Argument) {
			base := b.Have(
				"multiplication by p removes the denominator in the source estimate",
				"(H / &p) * &p = H",
				By(
					positiveCast,
					real_order_field.EqDivMulLeft.At(b.TermAs[Real]("H / &p"), H, b.TermAs[Real]("&p"))))
			powered := b.Have(
				"multiplication by p^q removes the powered denominator",
				"(H / &p) ^ q * &p ^ q = H ^ q",
				Simp(Rev(real_pow.MulPowDistrib), Fwd(base)),
				Basic())
			b.Do(ByArith(radiusScale, radiusFactor, positivePPower, Scaled(C, powered)))
		}))
	width := a.Have(
		"n coordinate gaps of at most twice the mesh 2B/p give the source norm bound H/p",
		"&n * (&2 * (&2 * B / &p)) = H / &p",
		Simp(Fwd(real_field.RealDivDef)),
		ByArith(diameter))
	_, grid := a.Unpack(
		GroupPremises(positiveP, positiveB, At(euclidean_topology.BoxGridCover, n, p, B)), "g")
	gridParts := a.Conjuncts(
		grid,
		"the grid centres lie in the source vector carrier",
		"the grid covers the coordinate box")
	_, cell := a.LetAs[Fun2[Nat, Fun[Nat, Real], Bool]]("P",
		"λk:num. λx:(num → real). x ∈ S ∧ (∀i:num. i < n ⇒ |x(i) - g(k,i)| ≤ &2 * B / &p)")
	centres := a.Have(
		"select a target cube centre in each nonempty cell image",
		"∀k:num. ∃c:(num → real). "+
			"    vec⟨m⟩(c) ∧ (∀x:(num → real). P(k, x) ⇒ ∀i:num. i < m ⇒ |f(x,i) - c(i)| < R)",
		Derive(func(b *Argument) {
			b.FixAs[Nat]("k")
			b.Cases(b.TermAs[Bool]("∃y:(num → real). P(k, y)"))
			b.When(
				"centre a nonempty cell image at the image of one point in that cell",
				func(d *Argument, nonempty Fact) {
					y, yIn := d.Unpack(nonempty, "y")
					yParts := d.Conjuncts(
						d.Simplified(yIn, Fwd(cell)),
						"y lies in S",
						"y lies in the chosen cell")
					d.Take(d.TermAs[Fun[Nat, Real]]("f(y)"))
					d.Do(SplitConj(
						Case(
							"the centre lies in the target carrier",
							By(yParts[0], bounded.At(y))),
						Case(
							"the image of the cell lies inside the target cube",
							Derive(func(e *Argument) {
								powerCellImageBound(
									e, n, m, q, y, yParts[0], yParts[1], cell, width, headroom, nonnegativeC, estimate)
							})),
					))
				})
			b.Otherwise(
				"use the origin as the centre of an empty cell",
				func(d *Argument, empty Fact) {
					d.Take(d.TermAs[Fun[Nat, Real]]("λi:num. &0"))
					d.Do(SplitConj(
						Case(
							"the origin is a target vector",
							Unfold(vec_space.VecDef)),
						Case(
							"an empty cell has no points to cover",
							By(Normalized, empty)),
					))
				})
		}))
	c, cellImages := a.Obtain(
		"choose the centres simultaneously",
		"∃c:(num → num → real). ∀k:num. "+
			"    vec⟨m⟩(c(k)) ∧ (∀x:(num → real). P(k, x) ⇒ ∀i:num. i < m ⇒ |f(x,i) - c(k,i)| < R)",
		By(centres))
	a.Take(N)
	a.Take(c)
	a.Take(R)
	a.Do(SplitConjAll(
		Case(
			"the radius is positive",
			ByArith(positiveR)),
		Case(
			"the centres are target vectors",
			a.ForEach(func(j *Expr[Nat]) Action { return By(cellImages.At(j)) })),
		Case(
			"every image point lies in the cube about the image of its grid cell",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("z")
				member := b.Assume()
				x, preimage := b.Obtain(
					"choose a preimage in S",
					"∃x:(num → real). x ∈ S ∧ z = f(x)",
					BySets(member))
				parts := b.Conjuncts(
					preimage,
					"x belongs to S",
					"z is the image of x")
				coordinateBox := b.Have(
					"x lies inside the coordinate box",
					"∀i:num. i < n ⇒ |x(i)| ≤ B",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						below := d.Assume()
						d.Do(ByArith(parts[0], below, bounded.At(x), At(euclidean.ComponentLeNorm, n, i, x)))
					}))
				k, located := b.Obtain(
					"locate x in the source grid",
					"∃k:num. k < (p + 1) ^ n ∧ (∀i:num. i < n ⇒ |x(i) - g(k,i)| ≤ &2 * B / &p)",
					By(parts[0], coordinateBox, bounded.At(x), gridParts[1].At(x)))
				inside := b.Conjuncts(
					located,
					"the index belongs to the grid",
					"the coordinates lie in the chosen cell")
				inGrid := b.Have(
					"the selected index is one of the N cells",
					"k < N",
					By(Normalized, inside[0], gridSize))
				cellPoint := b.Have(
					"x belongs to the selected cell",
					"P(k, x)",
					Simp(Fwd(cell)),
					By(parts[0], inside[1]))
				b.Take(k)
				b.Do(Simp(Fwd(parts[1])), By(inGrid, cellPoint, cellImages.At(k)))
			})),
		Case(
			"the chosen mesh makes the total volume below ε",
			By(Normalized, total, small)),
	))
}

// powerCellImageBound closes |f(x)(i) − f(y)(i)| < R for x in y's grid cell and i < m.
func powerCellImageBound(a *Argument, n, m, q *Expr[Nat], y Term,
	yInS, yNear, cell, width, headroom, nonnegativeC, estimate Fact,
) {
	x := a.FixAs[Fun[Nat, Real]]("x")
	xIn := a.Assume()
	xParts := a.Conjuncts(
		a.Simplified(xIn, Fwd(cell)),
		"x belongs to S",
		"x lies in the chosen cell")
	gaps := a.Have(
		"points in the same cell differ by at most twice the mesh in each coordinate",
		"∀i:num. i < n ⇒ |(x - y)(i)| ≤ &2 * (&2 * B / &p)",
		Derive(func(b *Argument) {
			i := b.FixAs[Nat]("i")
			below := b.Assume()
			b.Do(Simp(Fwd(vec_space.VecSubDef.Inst[Real]())), ByArith(xParts[1].At(i), yNear.At(i), below))
		}))
	difference := a.TermAs[Fun[Nat, Real]]("x - y")
	normBound := a.Have(
		"the source norm difference is at most H/p",
		"‖x - y‖_n ≤ H / &p",
		ByArith(
			gaps,
			width,
			At(euclidean.CoordinateNormBound, n, difference, a.TermAs[Real]("&2 * (&2 * B / &p)"))))
	powerBound := a.Have(
		"raise the nonnegative source norm bound to q",
		"‖x - y‖_n ^ q ≤ (H / &p) ^ q",
		By(
			normBound,
			At(euclidean.NormNonneg, n, difference),
			real_pow.PowMonoBase.At(a.TermAs[Real]("‖x - y‖_n"), a.TermAs[Real]("H / &p"), q)))
	imageBound := a.Have(
		"the target norm difference is strictly smaller than the covering radius",
		"‖f(x) - f(y)‖_m < R",
		ByArith(xParts[0], yInS, powerBound, headroom, nonnegativeC, estimate.At(x, y)))
	i := a.FixAs[Nat]("i")
	below := a.Assume()
	fx := a.TermAs[Fun[Nat, Real]]("f(x)")
	fy := a.TermAs[Fun[Nat, Real]]("f(y)")
	a.Do(ByArith(
		imageBound,
		below,
		At(euclidean.ComponentLeNorm, m, i, a.TermAs[Fun[Nat, Real]]("f(x) - f(y)")),
		vec_space.VecSubDef.At(a.TermAs[Op[Real]]("real_sub"), fx, fy, i)))
}
