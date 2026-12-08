// Taylor growth estimates from ordered coordinate partials.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_taylor"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OrderedPartialTaylorBound — if the coordinates of f are smooth on an open
// U and their ordered partials of order q along letters below n are bounded
// by B on a convex K ⊆ U, the increment of f from a point x of K, at which
// the ordered partials of positive order below q vanish, to a point y of K is
// at most C‖y − x‖^q. In each coordinate the real segment estimate runs down
// the ordered partials along the segment from x to y, and the coordinate
// bounds give the norm.
var OrderedPartialTaylorBound = orderedPartialTaylorBoundThm{family.Add(registry.ProofEntry{
	Name: "OrderedPartialTaylorBound",
	Key:  "prop_85ecd57e966de8c1",
	Build: family.Theorem(Statement{
		Binders: "∀n m q:num. ∀U K:set(num → real). ∀f:((num → real) → num → real). ∀B:real.",
		Hypotheses: []string{
			"0 < q",
			"&0 ≤ B",
			"U ∈ euclidean_topology(n)",
			"K ⊆ U",
			"convex(K)",
			"∀i:num. i < m ⇒ vec_smooth_on⟨n⟩(U, λz:(num → real). f(z, i))",
			"∀i:num. " +
				"    i < m ⇒ " +
				"    ∀w:(num → num). " +
				"        (∀j:num. j < q ⇒ w(j) < n) ⇒ " +
				"        ∀y:(num → real). " +
				"            y ∈ K ⇒ |ordered_partial_derivative(λz:(num → real). f(z, i), q, w, y)| ≤ B",
		},
		Conclusion: "∃C:real. " +
			"    &0 < C ∧ " +
			"    (∀x y:(num → real). " +
			"        x ∈ K ∧ y ∈ K ⇒ " +
			"        ((∀i:num. " +
			"                i < m ⇒ " +
			"                ∀k:num. ∀w:(num → num). " +
			"                    0 < k ∧ k < q ∧ (∀j:num. j < k ⇒ w(j) < n) ⇒ " +
			"                    ordered_partial_derivative(λz:(num → real). f(z, i), k, w, x) = &0) ⇒ " +
			"            ‖f(y) - f(x)‖_m ≤ C * ‖y - x‖_n ^ q))",
	}, func(
		a *Argument,
		n, m, q *Expr[Nat],
		U, K *Expr[Set[Fun[Nat, Real]]],
		f *Arrow2[Fun[Nat, Real], Nat, Real],
		B *Expr[Real],
		given Fact,
	) {
		type point = Fun[Nat, Real]
		type word = Fun[Nat, Nat]
		type scalar = Fun[point, Real]
		type segmentTower = Fun3[Nat, word, Real, Real]
		parts := a.Conjuncts(
			given,
			"q is positive",
			"B is nonnegative",
			"U is open",
			"K is contained in U",
			"K is convex",
			"the coordinates of f are smooth on U",
			"their ordered partials of order q are bounded by B on K")
		nReal := a.TermAs[Real]("&n")
		C, cDef := a.LetAs[Real]("C", "(&1 + &m) * (B + &1) * (&1 + &n ^ q)")
		nPower := a.Have(
			"the power of the input dimension is nonnegative",
			"&0 ≤ &n ^ q",
			ByArith(real_pow.PowNonneg.At(nReal, q)))
		positive := a.Have(
			"the Taylor bound uses a positive constant",
			"&0 < C",
			ByArith(cDef, parts[1], nPower))
		a.Take(C)
		a.Show(
			"the constant is positive and bounds every qualifying pair of points",
			SplitConj(
				Case(
					"the chosen constant is positive",
					By(positive)),
				Case(
					"estimate the vector difference along the segment",
					Derive(func(b *Argument) {
						x, y := b.FixAs[point]("x"), b.FixAs[point]("y")
						pair := b.Assume()
						vanishes := b.Assume()
						vectors := b.Have(
							"both endpoints are n-vectors",
							"vec⟨n⟩(x) ∧ vec⟨n⟩(y)",
							BySets(pair, parts[2], parts[3], euclidean_topology.OpenSubsetSpace.At(n, U)))
						w, direction := b.LetAs[point]("w", "y - x")
						wVector := b.Have(
							"the direction is an n-vector",
							"vec⟨n⟩(w)",
							By(Normalized, direction, vectors, At(vec_space.VecSub.Read(real_ring.CommRing), n, y, x)))
						norm := b.TermAs[Real]("‖w‖_n")
						normNonneg := b.Have(
							"the direction norm is nonnegative",
							"&0 ≤ ‖w‖_n",
							By(At(euclidean.NormNonneg, n, w)))
						L, lDef := b.LetAs[Real]("L", "&n * ‖w‖_n")
						lNonneg := b.Have(
							"the slope factor is nonnegative",
							"&0 ≤ L",
							ByArith(lDef, normNonneg))
						path := b.Have(
							"the segment from x to y stays in the convex K",
							"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ x + t • w ∈ K",
							Derive(func(c *Argument) {
								c.FixAs[Real]("t")
								onUnit := c.Assume()
								weights := c.Have(
									"the point at t is the average of x and y with weights 1 − t and t",
									"x + t • w = (&1 - t) • x + t • y",
									Funext(),
									direction.Rw(),
									Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.VecSubDef)),
									ByArith())
								c.Do(weights.Rw())
								c.Show(
									"K is convex and t lies between zero and one",
									By(pair, onUnit, parts[4], convex.Segment.At(K)))
							}))
						start := b.Have(
							"the path starts at x",
							"x + &0 • w = x",
							Funext(),
							Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
							ByArith())
						end := b.Have(
							"the path ends at y",
							"x + &1 • w = y",
							Funext(),
							direction.Rw(),
							Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.VecSubDef)),
							ByArith())
						coordinate := b.Have(
							"each output coordinate obeys the real tower estimate",
							"∀i:num. i < m ⇒ |f(y, i) - f(x, i)| ≤ B * L ^ q",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								below := d.Assume()
								g := d.TermAs[scalar]("λz:(num → real). f(z, i)")
								H, hd := d.LetAs[segmentTower](
									"H",
									"λk:num. λv:(num → num). λt:real. "+
										"    ordered_partial_derivative(λz:(num → real). f(z, i), k, v, x + t • w)")
								S, sd := d.LetAs[segmentTower](
									"S",
									"λk:num. λv:(num → num). λt:real. "+
										"    Σ_{j<n} partial_derivative(ordered_partial_derivative(λz:(num → real). f(z, i), k, v), j, x + t • w) * "+
										"    w(j)")
								onSegment := d.Have(
									"the top-order bound restricts to the unit interval",
									"∀v:(num → num). ∀t:real. (∀j:num. j < q ⇒ v(j) < n) ∧ &0 ≤ t ∧ t ≤ &1 ⇒ |H(q, v, t)| ≤ B",
									Derive(func(e *Argument) {
										v, t := e.FixAs[word]("v"), e.FixAs[Real]("t")
										onRange := e.Assume()
										hit := e.Have(
											"the point at parameter t belongs to K",
											"x + t • w ∈ K",
											By(onRange, path.At(t)))
										e.Show(
											"apply the top-order bound at the point on the segment",
											By(onRange, hit, hd, below, parts[6].At(i, v, e.TermAs[point]("x + t • w"))))
									}))
								atZero := d.Have(
									"every positive lower order vanishes at the start of the path",
									"∀k:num. ∀v:(num → num). 0 < k ∧ k < q ∧ (∀j:num. j < k ⇒ v(j) < n) ⇒ H(k, v, &0) = &0",
									Derive(func(e *Argument) {
										k, v := e.FixAs[Nat]("k"), e.FixAs[word]("v")
										onRange := e.Assume()
										e.Show(
											"the initial point is x, where the lower-order partial vanishes",
											By(onRange, below, hd, start, vanishes.At(i, k, v)))
									}))
								zeroWord := d.TermAs[word]("λj:num. 0")
								admissible := d.TermAs[Fun2[Nat, word, Bool]]("λk:num. λv:(num → num). ∀j:num. j < k ⇒ v(j) < n")
								recurrence := d.Have(
									"a bound on the next order gives the required line slope bound",
									Statement{
										Binders: "∀k:num. ∀v:(num → num). ∀t b:real.",
										Hypotheses: []string{
											"k < q",
											"∀j:num. j < k ⇒ v(j) < n",
											"&0 ≤ t",
											"t ≤ &1",
											"∀u:(num → num). (∀j:num. j < suc(k) ⇒ u(j) < n) ⇒ |H(suc(k), u, t)| ≤ b",
										},
										Conclusion: "real_derivative_at(H(k, v), t, S(k, v, t)) ∧ |S(k, v, t)| ≤ L * b",
									},
									Derive(func(e *Argument) {
										k, v, t := e.FixAs[Nat]("k"), e.FixAs[word]("v"), e.FixAs[Real]("t")
										b := e.FixAs[Real]("b")
										guards := e.Conjuncts(
											e.Assume(),
											"k is below q",
											"the prefix is active",
											"t is at least zero",
											"t is at most one",
											"the next order is bounded by b")
										inK := e.Have(
											"the segment point is in K",
											"x + t • w ∈ K",
											By(guards[2], guards[3], path.At(t)))
										inU := e.Have(
											"the segment point is in U",
											"x + t • w ∈ U",
											BySets(parts[3], inK))
										nextBound := e.Have(
											"the bound of order k + 1 read at the segment point",
											Statement{
												Binders:    "∀u:(num → num).",
												Hypotheses: []string{"∀j:num. j < suc(k) ⇒ u(j) < n"},
												Conclusion: "|ordered_partial_derivative(λz:(num → real). f(z, i), suc(k), u, x + t • w)| ≤ b",
											},
											By(hd, guards[4]))
										e.Show(
											"differentiate along the line and use the slope estimate",
											By(
												parts[2],
												below,
												parts[5].At(i),
												vectors,
												wVector,
												guards[1],
												inU,
												nextBound,
												hd,
												sd,
												lDef,
												At(OrderedPartialSegmentSlopes, n, U, g, x, w, k, v, t, b)))
									}))
								emptyPrefix := d.Have(
									"the zero word is admissible at order zero, no letter preceding it",
									"∀j:num. j < 0 ⇒ 0 < n",
									ByArith())
								scalarBound := d.Have(
									"the real tower estimate bounds the order-zero endpoint difference",
									"|H(0, λj:num. 0, &1) - H(0, λj:num. 0, &0)| ≤ B * L ^ q",
									By(
										parts[0],
										parts[1],
										lNonneg,
										onSegment,
										atZero,
										recurrence,
										emptyPrefix,
										At(real_taylor.RealSegmentTowerBound, q, B, L, admissible, H, S, zeroWord)))
								initial := d.Have(
									"the initial order-zero value is f(x,i)",
									"H(0, λj:num. 0, &0) = f(x, i)",
									hd.Rw(),
									Simp(Fwd(OrderedPartialDerivativeDef)),
									By(Normalized, start))
								terminal := d.Have(
									"the terminal order-zero value is f(y,i)",
									"H(0, λj:num. 0, &1) = f(y, i)",
									hd.Rw(),
									Simp(Fwd(OrderedPartialDerivativeDef)),
									By(Normalized, end))
								d.Show(
									"substitute the endpoint values",
									By(Normalized, initial, terminal, scalarBound))
							}))
						component := b.Have(
							"the coordinate bound applies to the vector difference",
							"∀i:num. i < m ⇒ |(f(y) - f(x))(i)| ≤ B * L ^ q",
							Simp(Fwd(vec_space.VecSubDef)),
							By(coordinate))
						difference := b.TermAs[point]("f(y) - f(x)")
						magnitude := b.Have(
							"the norm is at most m times the uniform coordinate bound",
							"‖f(y) - f(x)‖_m ≤ &m * (B * L ^ q)",
							By(component, At(euclidean.CoordinateNormBound, m, difference, b.TermAs[Real]("B * L ^ q"))))
						power := b.Have(
							"the power of L splits into the dimension and direction factors",
							"L ^ q = &n ^ q * ‖w‖_n ^ q",
							By(lDef, real_pow.MulPowDistrib.At(nReal, norm, q)))
						coefficient := b.Have(
							"the Taylor constant dominates the coefficient",
							"&m * B * &n ^ q ≤ C",
							ByArith(cDef, parts[1], nPower))
						nonnegative := b.Have(
							"the direction norm to the power q is nonnegative",
							"&0 ≤ ‖w‖_n ^ q",
							By(normNonneg, real_pow.PowNonneg.At(norm, q)))
						regroup := b.Have(
							"separate the direction factor from the coefficient",
							"&m * (B * L ^ q) = &m * B * &n ^ q * ‖w‖_n ^ q",
							power.Rw(),
							ByArith())
						scaled := b.Have(
							"multiplying the coefficient bound by the direction power preserves it",
							"&m * B * &n ^ q * ‖w‖_n ^ q ≤ C * ‖w‖_n ^ q",
							By(
								coefficient,
								nonnegative,
								real_order_ring.LessEqMulRight.At(
									b.TermAs[Real]("&m * B * &n ^ q"), C, b.TermAs[Real]("‖w‖_n ^ q"))))
						b.Show(
							"combine the coordinate estimate with the larger coefficient",
							ByArith(magnitude, regroup, scaled))
					}))))
	}),
})}
