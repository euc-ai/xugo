package lattice_poisson

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_power_series"
	"github.com/euc-ai/xugo/library/proofs/complex/unordered_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/linear_change"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_series"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// PeriodizationContinuous — the periodized modulated Gaussian, read on the
// coordinates of the lattice of M, is continuous in those coordinates. Its
// terms are continuous, the coordinates of y + Mz being linear in z
// (DotContinuous, WaveContinuous); on a box of radius R the widths lie in
// [α, ρ] and the shifts Mz within ρ(|R| + 1), where the Gaussian sums have
// uniformly small tails (LatticeTails); so the sum is continuous
// (SumContinuous).
var PeriodizationContinuous = periodizationContinuousThm{family.Add(registry.ProofEntry{
	Name: "PeriodizationContinuous",
	Key:  "prop_444847287c4232d0",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M N:(num → num → real). ∀t b:(num → real). ∀J:set(num).",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, M(i), N(j)) = COND(i = j, &1, &0)",
			"∀j:num. j < n ⇒ &0 < t(j)",
		},
		Conclusion: "«continuous»(λz:(num → real). poisson_period(n, M, t, J, b, poisson_linear(n, M, z)))",
		Abbrev: Abbrev{
			{Name: "continuous", Text: "λf:((num → real) → complex). ∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)"},
			{Name: "realContinuous", Text: "λθ:((num → real) → real). ∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |θ(x) - θ(y)| < ε)"},
			{Name: "term", Text: "λy:(num → real). λz:(num → real). " +
				"    poisson_gaussian(n, t, J, λj:num. y(j) + poisson_linear(n, M, z, j)) * " +
				"    poisson_phase(n, b, λj:num. y(j) + poisson_linear(n, M, z, j))"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M, N *Expr[Fun2[Nat, Nat, Real]],
		t, b *Expr[Fun[Nat, Real]],
		J *Expr[Set[Nat]],
		nonsingular, dual, positive Fact,
	) {
		coordinates := arg.Have(
			"the coordinates of y + Mz are continuous in z",
			"∀y:(num → real). ∀j:num. «realContinuous»(λz:(num → real). y(j) + poisson_linear(n, M, z, j))",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("y")
				c.FixAs[Nat]("j")
				x := c.FixAs[Fun[Nat, Real]]("x")
				eps := c.FixAs[Real]("ε")
				small := c.Assume()
				c.Cases(c.TermAs[Bool]("j < n"))
				c.When(
					"below n it is y(j) plus a row of M against z",
					func(d *Argument, below Fact) {
						rows := d.Conjuncts(
							DotContinuous.At(n, d.TermAs[Fun[Nat, Real]]("M(j)")),
							"⟨M(j), z⟩ is continuous in z",
							"and so is ⟨z, M(j)⟩")
						r, radius := d.UnpackAs[Real](GroupPremises(small, rows[0].At(x, eps)), "r")
						near := d.Conjuncts(
							radius,
							"r is positive",
							"within r the row moves by less than ε")
						d.Take(r)
						d.Show(
							"the shift y(j) does not move",
							Simp(Fwd(PoissonLinearDef)),
							ByArith(near[0], near[1], below))
					})
				c.Otherwise(
					"past n it is the constant y(j)",
					func(d *Argument, past Fact) {
						d.Take(d.TermAs[Real]("&1"))
						d.Show(
							"a constant does not move",
							Simp(Fwd(PoissonLinearDef)),
							ByArith(past, small))
					})
			}))
		swap := arg.Have(
			"the phase against b is the phase of the wave against −(−b)",
			"∀w:(num → real). poisson_phase(n, b, w) = poisson_phase(n, w, λj:num. -(-b(j)))",
			Derive(func(c *Argument) {
				w := c.FixAs[Fun[Nat, Real]]("w")
				doubled := c.TermAs[Fun[Nat, Real]]("λj:num. -(-b(j))")
				c.Show(
					"the forms agree termwise",
					ByArith(
						PoissonPhaseDef.At(n, b, w),
						PoissonPhaseDef.At(n, w, doubled),
						PoissonDotDef.At(n, b, w),
						PoissonDotDef.At(n, w, doubled),
						real_sum.CongruenceEverywhere.At(
							c.TermAs[Set[Nat]]("{j:num | j < n}"),
							c.TermAs[Fun[Nat, Real]]("λj:num. b(j) * w(j)"),
							c.TermAs[Fun[Nat, Real]]("λj:num. w(j) * -(-b(j))"))))
			}))
		terms := arg.Have(
			"each term is continuous in z",
			"∀y:(num → real). «continuous»(«term»(y))",
			Derive(func(c *Argument) {
				y := c.FixAs[Fun[Nat, Real]]("y")
				c.Show(
					"the modulated Gaussian at y + Mz",
					Simp(Fwd(swap)),
					By(
						coordinates.At(y),
						At(WaveContinuous,
							n,
							t,
							c.TermAs[Fun[Nat, Real]]("λj:num. -b(j)"),
							J,
							n,
							c.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]](
								"λz:(num → real). λj:num. y(j) + poisson_linear(n, M, z, j)"))))
			}))

		// Bounds for the widths and the shifts on a box.
		below := arg.TermAs[Set[Nat]]("{j:num | j < n}")
		rowSize := arg.Have(
			"the sums of the |M(j, i)| along the rows are nonnegative",
			"∀j:num. &0 ≤ Σ_{i<n} |M(j, i)|",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"a sum of moduli",
					By(
						real_sgn_abs.AbsNonneg,
						real_sum.Nonneg.At(below, c.TermAs[Fun[Nat, Real]]("λi:num. |M(j, i)|"))))
			}))
		α, _, bounds := arg.Obtain2As[Real, Real](
			"the widths t(j) and the row sums of |M| lie in one interval [α, ρ]",
			"∃α ρ:real. &0 < α ∧ &1 ≤ ρ ∧ (∀j:num. j < n ⇒ α ≤ t(j) ∧ t(j) ≤ ρ ∧ Σ_{i<n} |M(j, i)| ≤ ρ)",
			By(
				positive,
				rowSize,
				PoissonWidthBounds.At(n, t, arg.TermAs[Fun[Nat, Real]]("λj:num. Σ_{i<n} |M(j, i)|"))))
		bound := arg.Conjuncts(
			bounds,
			"α is positive",
			"ρ is at least 1",
			"the widths t(j) lie in [α, ρ], and so do the row sums of |M|")
		αPositive, ρLarge, widths := bound[0], bound[1], bound[2]
		shifts := arg.Have(
			"on the box of radius R the coordinates of Mx are at most R times the row sums of |M|",
			Statement{
				Binders: "∀R:real. ∀x:(num → real). ∀j:num.",
				Hypotheses: []string{
					"∀i:num. i < n ⇒ |x(i)| ≤ R",
					"j < n",
				},
				Conclusion: "|poisson_linear(n, M, x, j)| ≤ (Σ_{i<n} |M(j, i)|) * |R|",
			},
			Derive(func(c *Argument) {
				c.FixAs[Real]("R")
				c.FixAs[Fun[Nat, Real]]("x")
				c.FixAs[Nat]("j")
				given := c.Conjuncts(
					c.Assume(),
					"x lies in the box",
					"j lies below n")
				inBox, jBelow := given[0], given[1]
				products := c.TermAs[Fun[Nat, Real]]("λi:num. M(j, i) * x(i)")
				coordinate := c.Have(
					"the jth coordinate of Mx is the row of M against x",
					"poisson_linear(n, M, x, j) = Σ_{i<n} M(j, i) * x(i)",
					Simp(Fwd(PoissonLinearDef), Fwd(PoissonDotDef)),
					By(jBelow))
				termwise := c.Have(
					"|M(j, i)x(i)| ≤ |M(j, i)|·|R| on the box",
					"∀i:num. i ∈ {j:num | j < n} ⇒ |M(j, i) * x(i)| ≤ |M(j, i)| * |R|",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						iBelow := d.Assume()
						d.Show(
							"|x(i)| ≤ R ≤ |R|",
							ByArith(
								GroupPremises(iBelow, inBox.At(i)),
								real_sgn_abs.AbsMul.At(d.TermAs[Real]("M(j, i)"), d.TermAs[Real]("x(i)")),
								real_sgn_abs.AbsNonneg.At(d.TermAs[Real]("M(j, i)"))))
					}))
				c.Show(
					"the triangle inequality",
					ByArith(
						coordinate,
						num_segment.FiniteBelowStrict.At(n),
						real_sum.Triangle.At(below, products),
						real_sum.ScalarRight.At(
							c.TermAs[Real]("|R|"), c.TermAs[Fun[Nat, Real]]("λi:num. |M(j, i)|"), below),
						c.Have(
							"so the sum of the |M(j, i)x(i)| is at most the row sum times |R|",
							"Σ_{i<n} |M(j, i) * x(i)| ≤ Σ_{i<n} |M(j, i)| * |R|",
							By(
								num_segment.FiniteBelowStrict.At(n),
								termwise,
								real_sum.Monotone.At(
									below,
									c.TermAs[Fun[Nat, Real]]("λi:num. |M(j, i) * x(i)|"),
									c.TermAs[Fun[Nat, Real]]("λi:num. |M(j, i)| * |R|"))))))

			}))
		tails := arg.Have(
			"on every box the tails of the terms are uniformly small",
			Statement{
				Binders:    "∀R ε:real.",
				Hypotheses: []string{"&0 < ε"},
				Conclusion: "∃F:set(num → real). " +
					"    finite(F) ∧ " +
					"    (∀T:set(num → real). ∀x:(num → real). " +
					"        finite(T) ∧ T ⊆ poisson_lattice(n, M) ∖ F ∧ (∀i:num. i < n ⇒ |x(i)| ≤ R) ⇒ " +
					"        Σ_{y∈T} |«term»(y, x)| < ε)",
			},
			Derive(func(c *Argument) {
				R := c.FixAs[Real]("R")
				eps := c.FixAs[Real]("ε")
				small := c.Assume()
				B, BDef := c.LetAs[Real]("B", "ρ * (|R| + &1)")
				large := c.Have(
					"B is positive",
					"&0 < B",
					ByArith(BDef, ρLarge))
				F, tail := c.UnpackAs[Set[Fun[Nat, Real]]](
					GroupPremises(nonsingular, dual, αPositive, large, small, LatticeTails.At(n, M, N, J, α, B, eps)),
					"F")
				parts := c.Conjuncts(
					tail,
					"F is finite",
					"Gaussian sums over the lattice of M outside F are below ε",
					"dual sums over the lattice of N outside F are below ε")
				within := c.Have(
					"outside F the sums of the terms are below ε",
					Statement{
						Binders: "∀T:set(num → real). ∀x:(num → real).",
						Hypotheses: []string{
							"finite(T)",
							"T ⊆ poisson_lattice(n, M) ∖ F",
							"∀i:num. i < n ⇒ |x(i)| ≤ R",
						},
						Conclusion: "Σ_{y∈T} |«term»(y, x)| < ε",
					},
					Derive(func(d *Argument) {
						T := d.FixAs[Set[Fun[Nat, Real]]]("T")
						x := d.FixAs[Fun[Nat, Real]]("x")
						given := d.Conjuncts(
							d.Assume(),
							"T is finite",
							"T lies outside F",
							"x lies in the box")
						ranges := d.Have(
							"the widths lie in [α, B] and the shifts within B",
							"∀j:num. j < n ⇒ α ≤ t(j) ∧ t(j) ≤ B ∧ |poisson_linear(n, M, x, j)| ≤ B",
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								jBelow := e.Assume()
								e.Show(
									"by the two bounds",
									ByArith(
										BDef,
										ρLarge,
										e.Have(
											"the width t(j) and the row sum of |M| lie below ρ",
											"α ≤ t(j) ∧ t(j) ≤ ρ ∧ Σ_{i<n} |M(j, i)| ≤ ρ",
											By(jBelow, widths.At(j))),
										e.Have(
											"the shift is at most the row sum times |R|",
											"|poisson_linear(n, M, x, j)| ≤ (Σ_{i<n} |M(j, i)|) * |R|",
											By(given[2], jBelow, shifts.At(R, x, j)))))
							}))
						pointwise := d.Have(
							"each term has the modulus of its Gaussian",
							Statement{
								Binders:    "∀y:(num → real).",
								Hypotheses: []string{"y ∈ T"},
								Conclusion: "|«term»(y, x)| = " +
									"|poisson_gaussian(n, t, J, λj:num. y(j) + poisson_linear(n, M, x, j))|",
							},
							Derive(func(e *Argument) {
								e.FixAs[Fun[Nat, Real]]("y")
								e.Assume()
								e.Show(
									"the phase has modulus 1",
									ByArith(
										PoissonPhaseUnit.At(n, b, e.TermAs[Fun[Nat, Real]]("λj:num. y(j) + poisson_linear(n, M, x, j)"))))
							}))
						d.Show(
							"so the sum is the Gaussian sum",
							ByArith(
								GroupPremises(
									given[0], given[1], ranges, parts[1].At(T, t, d.TermAs[Fun[Nat, Real]]("poisson_linear(n, M, x)"))),
								GroupPremises(
									pointwise,
									real_sum.Congruence.At(
										T,
										d.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). |«term»(y, x)|"),
										d.TermAs[Fun[Fun[Nat, Real], Real]](
											"λy:(num → real). |poisson_gaussian(n, t, J, λj:num. y(j) + poisson_linear(n, M, x, j))|")))))
					}))
				c.Take(F)
				c.Show(
					"F",
					By(parts[0], within))
			}))
		arg.Show(
			"a sum of continuous terms with uniformly small tails",
			Simp(Fwd(PoissonPeriodDef)),
			By(
				terms,
				tails,
				SumContinuous.At(
					n,
					arg.TermAs[Set[Fun[Nat, Real]]]("poisson_lattice(n, M)"),
					arg.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Real], Complex]]("«term»"))))
	}),
})}

// LatticeTranslate — a translation by one of its points carries the lattice
// of M onto itself: y ↦ y + w is one-to-one, and with w = Mk the points
// y = Mm go to M(m + k) and come from M(m − k) (LinearAdd), m ± k being
// indices with m and k.
var LatticeTranslate = latticeTranslateThm{family.Add(registry.ProofEntry{
	Name: "LatticeTranslate",
	Key:  "prop_ca216405252a346",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀M:(num → num → real). ∀w:(num → real).",
		Hypotheses: []string{"w ∈ poisson_lattice(n, M)"},
		Conclusion: "injective_on(poisson_lattice(n, M), λy:(num → real). λj:num. y(j) + w(j)) ∧ " +
			"image(λy:(num → real). λj:num. y(j) + w(j), poisson_lattice(n, M)) = poisson_lattice(n, M)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M *Expr[Fun2[Nat, Nat, Real]],
		w *Expr[Fun[Nat, Real]],
		wIn Fact,
	) {
		_, wIs := a.UnpackAs[Fun[Nat, Int]](a.Simplified(
			wIn,
			Fwd(PoissonLatticeDef),
			Fwd(set_basic.InImage)), "k")
		wParts := a.Conjuncts(
			wIs,
			"w is Mk",
			"k is an index")
		kZero := a.Have(
			"k vanishes from n on",
			"∀j:num. n ≤ j ⇒ k(j) = &0",
			BySets(wParts[1], PoissonIndicesZeroTail.At(n)))
		kReal := a.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))")
		closed := a.Have(
			"with y the lattice holds y + w and y − w",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"y ∈ poisson_lattice(n, M)",
				},
				Conclusion: "(λj:num. y(j) + w(j)) ∈ poisson_lattice(n, M) ∧ " +
					"(λj:num. y(j) - w(j)) ∈ poisson_lattice(n, M)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("y")
				yIn := b.Assume()
				_, yIs := b.UnpackAs[Fun[Nat, Int]](b.Simplified(
					yIn,
					Fwd(PoissonLatticeDef),
					Fwd(set_basic.InImage)), "m")
				yParts := b.Conjuncts(
					yIs,
					"y is Mm",
					"m is an index")
				mZero := b.Have(
					"m vanishes from n on",
					"∀j:num. n ≤ j ⇒ m(j) = &0",
					BySets(yParts[1], PoissonIndicesZeroTail.At(n)))
				mReal := b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(m(j))")
				sumReading := b.Have(
					"m + k read as a real vector is m + k",
					"(λj:num. real_of_int(m(j) + k(j))) = λj:num. real_of_int(m(j)) + real_of_int(k(j))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Show(
							"the cast of a sum",
							By(real_int.AddBridge.At(c.TermAs[Int]("m(j)"), c.TermAs[Int]("k(j)"))))
					}))
				plus := b.Have(
					"y + w is M(m + k)",
					"(λj:num. y(j) + w(j)) = poisson_linear(n, M, λj:num. real_of_int(m(j) + k(j)))",
					yParts[0].Rw(),
					wParts[0].Rw(),
					sumReading.Rw(),
					By(LinearAdd.At(n, M, mReal, kReal)))
				difference := b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(m(j) - k(j))")
				restored := b.Have(
					"m − k plus k is m",
					"(λj:num. real_of_int(m(j) - k(j)) + real_of_int(k(j))) = λj:num. real_of_int(m(j))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Show(
							"the cast of a difference",
							ByArith(real_int.SubBridge.At(c.TermAs[Int]("m(j)"), c.TermAs[Int]("k(j)"))))
					}))
				split := b.Have(
					"Mm = M(m − k) + Mk",
					"poisson_linear(n, M, λj:num. real_of_int(m(j))) = "+
						"λj:num. "+
						"    poisson_linear(n, M, λi:num. real_of_int(m(i) - k(i)), j) + "+
						"    poisson_linear(n, M, λi:num. real_of_int(k(i)), j)",
					restored.RwRev(),
					By(LinearAdd.At(n, M, difference, kReal)))
				minus := b.Have(
					"y − w is M(m − k)",
					"(λj:num. y(j) - w(j)) = poisson_linear(n, M, λj:num. real_of_int(m(j) - k(j)))",
					yParts[0].Rw(),
					wParts[0].Rw(),
					split.Rw(),
					Funext(),
					b.ForEach(func(j *Expr[Nat]) Action { return ByArith() }))
				vanish := b.Have(
					"m ± k vanish from n on",
					"∀j:num. n ≤ j ⇒ m(j) + k(j) = &0 ∧ m(j) - k(j) = &0",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						past := c.Assume()
						c.Show(
							"m(j) and k(j) vanish",
							ByArith(past, mZero.At(j), kZero.At(j)))
					}))
				plusIn := b.Have(
					"so y + w lies in the lattice",
					"(λj:num. y(j) + w(j)) ∈ poisson_lattice(n, M)",
					Simp(Fwd(PoissonLatticeDef), Fwd(set_basic.InImage)),
					Derive(func(c *Argument) {
						c.Take(c.Term("λj:num. m(j) + k(j)"))
						c.Show(
							"at the index m + k",
							BySets(plus, vanish, PoissonIndicesZeroTail.At(n)))
					}))
				minusIn := b.Have(
					"and y − w",
					"(λj:num. y(j) - w(j)) ∈ poisson_lattice(n, M)",
					Simp(Fwd(PoissonLatticeDef), Fwd(set_basic.InImage)),
					Derive(func(c *Argument) {
						c.Take(c.Term("λj:num. m(j) - k(j)"))
						c.Show(
							"at the index m − k",
							BySets(minus, vanish, PoissonIndicesZeroTail.At(n)))
					}))
				b.Show(
					"y + w and y − w lie in the lattice",
					By(plusIn, minusIn))
			}))
		oneToOne := a.Have(
			"y ↦ y + w is one-to-one",
			"injective_on(poisson_lattice(n, M), λy:(num → real). λj:num. y(j) + w(j))",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("u")
				b.FixAs[Fun[Nat, Real]]("v")
				given := b.Conjuncts(
					b.Assume(),
					"u lies in the lattice",
					"so does v",
					"u + w = v + w")
				b.Do(Funext())
				b.FixAs[Nat]("j")
				b.Show(
					"cancel w(j)",
					ByArith(b.Have(
						"the two translates agree at j",
						"u(j) + w(j) = v(j) + w(j)",
						By(Normalized, given[2]))))
			}))
		onto := a.Have(
			"and onto the lattice",
			"image(λy:(num → real). λj:num. y(j) + w(j), poisson_lattice(n, M)) = poisson_lattice(n, M)",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				b.Iff()
				b.Forward(
					"a translate of a lattice point is a lattice point",
					func(c *Argument, image Fact) {
						y, translate := c.UnpackAs[Fun[Nat, Real]](c.Simplified(image, Fwd(set_basic.InImage)), "y")
						c.Show(
							"x = y + w",
							By(Normalized, translate, closed.At(y)))
					})
				b.Backward(
					"a lattice point x is the translate of x − w",
					func(c *Argument, xIn Fact) {
						back := c.Have(
							"x = (x − w) + w",
							"x = (λj:num. (x(j) - w(j)) + w(j))",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								d.Show(
									"(x(j) − w(j)) + w(j) = x(j)",
									ByArith())
							}))
						c.Do(Simp(Fwd(set_basic.InImage)))
						c.Take(c.Term("λj:num. x(j) - w(j)"))
						c.Show(
							"x − w lies in the lattice",
							By(back, GroupPremises(xIn, closed.At(x))))
					})
			}))
		a.Show(
			"one-to-one and onto",
			By(oneToOne, onto))
	}),
})}

// PeriodizationPeriodic — the periodization read on the coordinates of the
// lattice of M is ℤⁿ-periodic: M(z + k) = Mz + Mk (LinearAdd), Mk is a
// lattice point (k cut to its first n coordinates is an index with the same
// image), the translation by Mk permutes the lattice (LatticeTranslate), so
// the two sums sum to the same values (SumReindex) and the chosen sums agree.
var PeriodizationPeriodic = periodizationPeriodicThm{family.Add(registry.ProofEntry{
	Name: "PeriodizationPeriodic",
	Key:  "prop_c829b1b2c5a24f6b",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀M:(num → num → real). " +
			"∀t b:(num → real). " +
			"∀J:set(num). " +
			"∀z:(num → real). " +
			"∀k:(num → int).",
		Conclusion: "poisson_period(n, " +
			"    M, " +
			"    t, " +
			"    J, " +
			"    b, " +
			"    poisson_linear(n, M, λj:num. z(j) + real_of_int(k(j)))) = " +
			"poisson_period(n, M, t, J, b, poisson_linear(n, M, z))",
		Abbrev: Abbrev{
			{Name: "term", Text: "λx:(num → real). λy:(num → real). " +
				"    poisson_gaussian(n, t, J, λj:num. y(j) + x(j)) * poisson_phase(n, b, λj:num. y(j) + x(j))"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		M *Expr[Fun2[Nat, Nat, Real]],
		t, b *Expr[Fun[Nat, Real]],
		J *Expr[Set[Nat]],
		z *Expr[Fun[Nat, Real]],
		k *Expr[Fun[Nat, Int]],
	) {
		kReal := a.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))")
		w := a.TermAs[Fun[Nat, Real]]("poisson_linear(n, M, λj:num. real_of_int(k(j)))")
		below := a.TermAs[Set[Nat]]("{i:num | i < n}")
		wIn := a.Have(
			"Mk is a point of the lattice of M",
			"poisson_linear(n, M, λj:num. real_of_int(k(j))) ∈ poisson_lattice(n, M)",
			Simp(Fwd(PoissonLatticeDef), Fwd(set_basic.InImage)),
			Derive(func(c *Argument) {
				c.Take(c.Term("λj:num. COND(j < n, k(j), &0)"))
				same := c.Have(
					"M reads only the coordinates of k below n",
					"poisson_linear(n, M, λj:num. real_of_int(k(j))) = "+
						"poisson_linear(n, M, λj:num. real_of_int(COND(j < n, k(j), &0)))",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						termwise := d.Have(
							"below n the cut leaves k(i) alone",
							Statement{
								Binders: "∀i:num.",
								Hypotheses: []string{
									"i ∈ {i:num | i < n}",
								},
								Conclusion: "M(j, i) * real_of_int(k(i)) = M(j, i) * real_of_int(COND(i < n, k(i), &0))",
							},
							Derive(func(e *Argument) {
								e.FixAs[Nat]("i")
								inRange := e.Assume()
								e.Show(
									"i < n",
									By(inRange))
							}))
						d.Show(
							"the rows of M against the two vectors",
							Simp(Fwd(PoissonLinearDef), Fwd(PoissonDotDef)),
							By(
								termwise,
								real_sum.Congruence.At(
									below,
									d.TermAs[Fun[Nat, Real]]("λi:num. M(j, i) * real_of_int(k(i))"),
									d.TermAs[Fun[Nat, Real]]("λi:num. M(j, i) * real_of_int(COND(i < n, k(i), &0))"))))
					}))
				cutZero := c.Have(
					"the cut vanishes from n on",
					"∀j:num. n ≤ j ⇒ COND(j < n, k(j), &0) = &0",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						past := d.Assume()
						d.Show(
							"j < n fails",
							ByArith(past))
					}))
				c.Show(
					"k cut below n indexes Mk",
					BySets(same, cutZero, PoissonIndicesZeroTail.At(n)))
			}))
		translate := a.Conjuncts(
			GroupPremises(wIn, LatticeTranslate.At(n, M, w)),
			"translating by Mk is one-to-one on the lattice",
			"and carries it onto itself")
		regroup := a.Have(
			"the terms at Mz read at y + Mk are the terms at Mz + Mk read at y",
			"(λy:(num → real). "+
				"    «term»(poisson_linear(n, M, z), "+
				"        λj:num. y(j) + poisson_linear(n, M, λi:num. real_of_int(k(i)), j))) = "+
				"«term»(λj:num. poisson_linear(n, M, z, j) + poisson_linear(n, M, λi:num. real_of_int(k(i)), j))",
			Funext(),
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("y")
				c.Show(
					"(y + Mk) + Mz = y + (Mz + Mk)",
					c.Have(
						"the two sums agree coordinatewise",
						"(λj:num. "+
							"    (y(j) + poisson_linear(n, M, λi:num. real_of_int(k(i)), j)) + poisson_linear(n, M, z, j)) = "+
							"λj:num. y(j) + (poisson_linear(n, M, z, j) + poisson_linear(n, M, λi:num. real_of_int(k(i)), j))",
						Funext(),
						c.ForEach(func(j *Expr[Nat]) Action { return ByArith() })).Rw(),
					Basic())
			}))
		lattice := a.TermAs[Set[Fun[Nat, Real]]]("poisson_lattice(n, M)")
		translation := a.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]](
			"λy:(num → real). λj:num. y(j) + poisson_linear(n, M, λi:num. real_of_int(k(i)), j)")
		sums := a.Have(
			"the two families sum to the same values",
			"∀s:complex. "+
				"    unordered_complex_sums(poisson_lattice(n, M), «term»(poisson_linear(n, M, z)), s) ⇔ "+
				"    unordered_complex_sums(poisson_lattice(n, M), "+
				"        «term»(λj:num. "+
				"                poisson_linear(n, M, z, j) + "+
				"                poisson_linear(n, M, λi:num. real_of_int(k(i)), j)), "+
				"        s)",
			Derive(func(c *Argument) {
				s := c.FixAs[Complex]("s")
				c.Show(
					"reindex by the translation",
					regroup.RwRev(),
					By(
						translate[0],
						translate[1],
						unordered_sum.SumReindex.At(
							lattice,
							lattice,
							translation,
							c.TermAs[Fun[Fun[Nat, Real], Complex]]("«term»(poisson_linear(n, M, z))"),
							s),
						functions.ComposeApply))
			}))
		a.Show(
			"the chosen sums agree",
			Simp(Fwd(PoissonPeriodDef), Fwd(unordered_sum.SumDef)),
			Simp(Fwd(sums)),
			By(LinearAdd.At(n, M, z, kReal)))
	}),
})}

// IndicesCountable — the index vectors of dimension n are countable: they are
// the integer vectors vanishing from n on (LatticeCountable).
var IndicesCountable = indicesCountableThm{family.Add(registry.ProofEntry{
	Name: "IndicesCountable",
	Key:  "prop_b2cb89f8933d8b2a",
	Build: family.Theorem("∀n:num. countable(poisson_indices(n))",
		func(a *Argument, n *Expr[Nat]) {
			a.Show(
				"the index vectors of dimension n are the integer vectors vanishing from n on",
				Simp(Fwd(PoissonIndicesDef)),
				By(linear_change.LatticeCountable.At(n)))
		}),
})}

// FourierSeries — a Fourier series over the index vectors, its coefficients'
// finite absolute sums bounded, sums at every point to a continuous,
// ℤⁿ-periodic function whose Fourier coefficients are the given ones. The
// terms are continuous phases (ContinuousComposite, ContinuousOperations)
// whose moduli are those of the coefficients, so the tails are uniformly
// small (real_series.PartialSumTail) and the sum is continuous (SumContinuous); each
// phase is periodic (complex_exp.IntegerPhase); and the integral of the series against
// the character of k is the sum of the integrals of its terms
// (UnorderedSumIntegral, dominated on the cube by the bound), which vanish
// but at k (PhaseCoefficient).
var FourierSeries = fourierSeriesThm{family.Add(registry.ProofEntry{
	Name: "FourierSeries",
	Key:  "prop_179305c289ad0987",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀c:((num → int) → complex). ∀C:real.",
		Hypotheses: []string{
			"∀F:set(num → int). finite(F) ∧ F ⊆ poisson_indices(n) ⇒ Σ_{m∈F} |c(m)| ≤ C",
		},
		Conclusion: "(∀x:(num → real). " +
			"    unordered_complex_sums(poisson_indices(n), " +
			"        λm:(num → int). «fourierTerm»(m, x), " +
			"        «series»(x))) ∧ " +
			"«continuous»(«series») ∧ " +
			"(∀x:(num → real). ∀k:(num → int). «series»(λj:num. x(j) + real_of_int(k(j))) = «series»(x)) ∧ " +
			"(∀k:(num → int). k ∈ poisson_indices(n) ⇒ poisson_coef(n, «series», k) = c(k))",
		Abbrev: Abbrev{
			{Name: "continuous", Text: "λf:((num → real) → complex). ∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)"},
			{Name: "fourierTerm", Text: "λm:(num → int). λx:(num → real). " +
				"    c(m) * poisson_phase(n, x, λj:num. real_of_int(m(j)))"},
			{Name: "series", Text: "λx:(num → real). " +
				"    unordered_complex_sum(poisson_indices(n), λm:(num → int). «fourierTerm»(m, x))"},
			{Name: "character", Text: "λk:(num → int). λx:(num → real). " +
				"    exp(-complex_i * complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(k(j)))))"},
			{Name: "piece", Text: "λk:(num → int). λm:(num → int). λx:(num → real). " +
				"    COND(∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, «fourierTerm»(m, x) * «character»(k, x), &0)"},
		},
	}, func(a *Argument, n *Expr[Nat], c *Arrow[Fun[Nat, Int], Complex], C *Expr[Real], bounded Fact) {
		indices := a.TermAs[Set[Fun[Nat, Int]]]("poisson_indices(n)")
		modulus := a.Have(
			"each term has the modulus of its coefficient",
			"∀m:(num → int). ∀x:(num → real). |«fourierTerm»(m, x)| = |c(m)|",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Int]]("m")
				x := b.FixAs[Fun[Nat, Real]]("x")
				b.Show(
					"|c(m)e^{iθ}| = |c(m)|",
					ByArith(
						complex_abs.AbsMul.At(
							b.TermAs[Complex]("c(m)"), b.TermAs[Complex]("poisson_phase(n, x, λj:num. real_of_int(m(j)))")),
						PoissonPhaseUnit.At(n, x, b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(m(j))"))))
			}))
		absolute := a.TermAs[Fun[Fun[Nat, Int], Real]]("λm:(num → int). |c(m)|")
		tails := a.Have(
			"on every box the tails of the terms are uniformly small",
			Statement{
				Binders:    "∀R ε:real.",
				Hypotheses: []string{"&0 < ε"},
				Conclusion: "∃F:set(num → int). " +
					"    finite(F) ∧ " +
					"    (∀T:set(num → int). ∀x:(num → real). " +
					"        finite(T) ∧ T ⊆ poisson_indices(n) ∖ F ∧ (∀i:num. i < n ⇒ |x(i)| ≤ R) ⇒ " +
					"        Σ_{m∈T} |«fourierTerm»(m, x)| < ε)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Real]("R")
				eps := b.FixAs[Real]("ε")
				small := b.Assume()
				F, tail := b.UnpackAs[Set[Fun[Nat, Int]]](
					GroupPremises(bounded, small, real_series.PartialSumTail.At(indices, absolute, C, eps)), "F")
				parts := b.Conjuncts(
					tail,
					"F is finite",
					"F lies among the indices",
					"outside F the finite sums of the |c(m)| are below ε")
				within := b.Have(
					"outside F the sums of the moduli of the terms are below ε",
					Statement{
						Binders: "∀T:set(num → int). ∀x:(num → real).",
						Hypotheses: []string{
							"finite(T)",
							"T ⊆ poisson_indices(n) ∖ F",
							"∀i:num. i < n ⇒ |x(i)| ≤ R",
						},
						Conclusion: "Σ_{m∈T} |«fourierTerm»(m, x)| < ε",
					},
					Derive(func(d *Argument) {
						T := d.FixAs[Set[Fun[Nat, Int]]]("T")
						d.FixAs[Fun[Nat, Real]]("x")
						given := d.Conjuncts(
							d.Assume(),
							"T is finite",
							"T lies outside F",
							"x lies in the box")
						d.Show(
							"the moduli of the terms are those of the coefficients",
							ByArith(
								GroupPremises(given[0], given[1], parts[2].At(T)),
								d.Have(
									"term by term",
									"Σ_{m∈T} |«fourierTerm»(m, x)| = Σ_{m∈T} |c(m)|",
									By(
										modulus,
										real_sum.CongruenceEverywhere.At(
											T,
											d.TermAs[Fun[Fun[Nat, Int], Real]]("λm:(num → int). |«fourierTerm»(m, x)|"),
											absolute)))))
					}))
				b.Take(F)
				b.Show(
					"F leaves only small tails",
					By(parts[0], within))
			}))
		constant := a.Have(
			"a constant is continuous",
			"∀w:complex. «continuous»(λx:(num → real). w)",
			Derive(func(b *Argument) {
				b.FixAs[Complex]("w")
				b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Real]("ε")
				small := b.Assume()
				b.Take(b.TermAs[Real]("&1"))
				b.Show(
					"|w − w| = 0",
					ByArith(small))
			}))
		direction := a.TermAs[Complex]("complex_i * complex_of_real(&2 * π)")
		turning := a.Conjuncts(
			ExpLineContinuous.At(direction),
			"the real part of s ↦ e^{2πis} is continuous",
			"so is its imaginary part")
		phases := a.Have(
			"each phase is continuous",
			"∀m:(num → int). «continuous»(λx:(num → real). poisson_phase(n, x, λj:num. real_of_int(m(j))))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Int]]("m")
				frequency := b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(m(j))")
				line := b.Have(
					"the phase is e^{2πis} at s = ⟨x, m⟩",
					"(λx:(num → real). poisson_phase(n, x, λj:num. real_of_int(m(j)))) = "+
						"(λx:(num → real). "+
						"    exp(complex_of_real(poisson_dot(n, x, λj:num. real_of_int(m(j)))) * "+
						"        (complex_i * complex_of_real(&2 * π))))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("x")
						c.Show(
							"the real factor ⟨x, m⟩ splits off",
							Simp(Fwd(PoissonPhaseDef)),
							ByArith(Scaled(
								c.TermAs[Complex]("complex_i"),
								complex_field.OfRealMul.At(
									c.TermAs[Real]("&2 * π"), c.TermAs[Real]("poisson_dot(n, x, λj:num. real_of_int(m(j)))")))))
					}))
				dots := b.Conjuncts(
					DotContinuous.At(n, frequency),
					"⟨m, x⟩ is continuous in x",
					"and so is ⟨x, m⟩")
				b.Show(
					"a continuous function of the continuous ⟨x, m⟩",
					line.Rw(),
					By(
						dots[1],
						turning[0],
						turning[1],
						At(ContinuousComposite,
							n,
							b.TermAs[Fun[Fun[Nat, Real], Real]](
								"λx:(num → real). poisson_dot(n, x, λj:num. real_of_int(m(j)))"),
							b.TermAs[Fun[Real, Complex]](
								"λs:real. exp(complex_of_real(s) * (complex_i * complex_of_real(&2 * π)))"))))
			}))
		terms := a.Have(
			"each term is continuous",
			"∀m:(num → int). m ∈ poisson_indices(n) ⇒ «continuous»(«fourierTerm»(m))",
			Derive(func(b *Argument) {
				m := b.FixAs[Fun[Nat, Int]]("m")
				b.Assume()
				b.Show(
					"a constant times a phase",
					By(
						constant.At(b.TermAs[Complex]("c(m)")),
						phases.At(m),
						ContinuousOperations.At(
							n,
							b.TermAs[Fun[Fun[Nat, Real], Complex]]("λx:(num → real). c(m)"),
							b.TermAs[Fun[Fun[Nat, Real], Complex]](
								"λx:(num → real). poisson_phase(n, x, λj:num. real_of_int(m(j)))"))))
			}))
		summed := a.Conjuncts(
			GroupPremises(
				terms,
				tails,
				SumContinuous.At(
					n, indices, a.TermAs[Fun2[Fun[Nat, Int], Fun[Nat, Real], Complex]]("«fourierTerm»"))),
			"the series sums at every point",
			"to a continuous function")
		periodic := a.Have(
			"the series is ℤⁿ-periodic",
			"∀x:(num → real). ∀k:(num → int). «series»(λj:num. x(j) + real_of_int(k(j))) = «series»(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Fun[Nat, Int]]("k")
				rows := b.TermAs[Set[Nat]]("{j:num | j < n}")
				termwise := b.Have(
					"each phase is periodic",
					"(λm:(num → int). «fourierTerm»(m, λj:num. x(j) + real_of_int(k(j)))) = "+
						"(λm:(num → int). «fourierTerm»(m, x))",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, Int]]("m")
						frequency := d.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(m(j))")
						shifted := d.TermAs[Fun[Nat, Real]]("λj:num. x(j) + real_of_int(k(j))")
						lattice := d.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))")
						forms := d.Have(
							"⟨x + k, m⟩ = ⟨x, m⟩ + ⟨k, m⟩",
							"poisson_dot(n, λj:num. x(j) + real_of_int(k(j)), λj:num. real_of_int(m(j))) = "+
								"poisson_dot(n, x, λj:num. real_of_int(m(j))) + "+
								"poisson_dot(n, λj:num. real_of_int(k(j)), λj:num. real_of_int(m(j)))",
							ByArith(
								PoissonDotDef.At(n, shifted, frequency),
								PoissonDotDef.At(n, x, frequency),
								PoissonDotDef.At(n, lattice, frequency),
								real_sum.Add.At(
									d.TermAs[Fun[Nat, Real]]("λj:num. x(j) * real_of_int(m(j))"),
									d.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * real_of_int(m(j))"),
									rows),
								num_segment.FiniteBelowStrict.At(n)))
						whole := d.Have(
							"⟨k, m⟩ is a sum of products of integers",
							"integer(poisson_dot(n, λj:num. real_of_int(k(j)), λj:num. real_of_int(m(j))))",
							By(
								IntegerSumBelow.At(n, d.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * real_of_int(m(j))")),
								PoissonDotDef.At(n, lattice, frequency),
								real_int.IntegerClosedUnderMul,
								real_int.RepresentativeIsInteger))
						base := d.TermAs[Real]("&2 * π * poisson_dot(n, x, λj:num. real_of_int(m(j)))")
						extra := d.TermAs[Real](
							"&2 * π * poisson_dot(n, λj:num. real_of_int(k(j)), λj:num. real_of_int(m(j)))")
						exponent := d.Have(
							"so the exponent is a sum of two",
							"complex_i * "+
								"complex_of_real(&2 * "+
								"    π * "+
								"    (poisson_dot(n, x, λj:num. real_of_int(m(j))) + "+
								"        poisson_dot(n, λj:num. real_of_int(k(j)), λj:num. real_of_int(m(j))))) = "+
								"complex_i * complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(m(j)))) + "+
								"complex_i * "+
								"complex_of_real(&2 * π * poisson_dot(n, λj:num. real_of_int(k(j)), λj:num. real_of_int(m(j))))",
							ByArith(Scaled(d.TermAs[Complex]("complex_i"), complex_field.OfRealAdd.At(base, extra))))
						d.Show(
							"e^{a+b} = e^a e^b, and e^b = 1",
							Simp(Fwd(PoissonPhaseDef)),
							forms.Rw(),
							exponent.Rw(),
							Simp(Fwd(complex_power_series.ExpAdd)),
							ByArith(GroupPremises(
								whole,
								complex_exp.IntegerPhase.At(
									d.TermAs[Real]("poisson_dot(n, λj:num. real_of_int(k(j)), λj:num. real_of_int(m(j)))")))))
					}))
				b.Show(
					"term by term",
					By(termwise))
			}))
		coefficients := a.Have(
			"the coefficients of the series are the c(k)",
			"∀k:(num → int). k ∈ poisson_indices(n) ⇒ poisson_coef(n, «series», k) = c(k)",
			Derive(func(b *Argument) {
				k := b.FixAs[Fun[Nat, Int]]("k")
				kIndex := b.Assume()
				space := b.TermAs[Set[Fun[Nat, Real]]]("{x:num → real | vec⟨n⟩(&0, x)}")
				borel := b.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))")
				measure := b.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]](
					"product_lebesgue(n)")
				lebesgue := product_coordinates.ProductLebesgueMeasureOn.At(n)
				kReal := b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))")
				characterUnit := b.Have(
					"a character has modulus 1",
					"∀l:(num → int). ∀x:(num → real). |«character»(l, x)| = &1",
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, Int]]("l")
						d.FixAs[Fun[Nat, Real]]("x")
						angle := d.TermAs[Real]("&2 * π * poisson_dot(n, x, λj:num. real_of_int(l(j)))")
						d.Show(
							"e^{−iθ} = e^{i(−θ)}",
							ByArith(
								complex_exp.AbsExpIOfReal.At(
									d.TermAs[Real]("-(&2 * π * poisson_dot(n, x, λj:num. real_of_int(l(j))))")),
								d.Have(
									"−iθ = i(−θ)",
									"exp(-complex_i * complex_of_real(&2 * π * poisson_dot(n, x, λj:num. real_of_int(l(j))))) = "+
										"exp(complex_i * complex_of_real(-(&2 * π * poisson_dot(n, x, λj:num. real_of_int(l(j))))))",
									ByArith(Scaled(d.TermAs[Complex]("complex_i"), complex_field.OfRealNeg.At(angle))))))
					}))
				pieces := b.Have(
					"each piece is integrable",
					Statement{
						Binders: "∀m:(num → int).",
						Hypotheses: []string{
							"m ∈ poisson_indices(n)",
						},
						Conclusion: "complex_integrable({x:num → real | vec⟨n⟩(&0, x)}, " +
							"    borel_sets(euclidean_topology(n)), " +
							"    product_lebesgue(n), " +
							"    «piece»(k, m))",
					},
					Derive(func(d *Argument) {
						m := d.FixAs[Fun[Nat, Int]]("m")
						mIndex := d.Assume()
						d.Show(
							"a continuous function cut to the cube against a character",
							By(
								GroupPremises(mIndex, terms.At(m)),
								CoefficientIntegrable.At(n, d.TermAs[Fun[Fun[Nat, Real], Complex]]("«fourierTerm»(m)"), kReal)))
					}))
				envelope := b.TermAs[Fun[Fun[Nat, Real], Real]](
					"λx:(num → real). " +
						"    |COND(∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, " +
						"            complex_of_real(C) * «character»(λj:num. int_of_num(0), x), " +
						"            &0)|")
				envelopeIntegrable := b.Have(
					"the bound C cut to the cube is integrable",
					"real_integrable({x:num → real | vec⟨n⟩(&0, x)}, "+
						"    borel_sets(euclidean_topology(n)), "+
						"    product_lebesgue(n), "+
						"    λx:(num → real). "+
						"        |COND(∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, "+
						"                complex_of_real(C) * «character»(λj:num. int_of_num(0), x), "+
						"                &0)|)",
					By(
						constant.At(b.TermAs[Complex]("complex_of_real(C)")),
						CoefficientIntegrable.At(
							n,
							b.TermAs[Fun[Fun[Nat, Real], Complex]]("λx:(num → real). complex_of_real(C)"),
							b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(int_of_num(0))")),
						complex_measure_integral.ComplexIntegrableDef.At(
							space,
							borel,
							measure,
							b.TermAs[Fun[Fun[Nat, Real], Complex]](
								"λx:(num → real). "+
									"    COND(∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, "+
									"        complex_of_real(C) * «character»(λj:num. int_of_num(0), x), "+
									"        &0)"))))
				dominated := b.Have(
					"on the cube the pieces add up to at most C, and off it to 0",
					Statement{
						Binders: "∀F:set(num → int). ∀x:(num → real).",
						Hypotheses: []string{
							"finite(F)",
							"F ⊆ poisson_indices(n)",
							"x ∈ {x:num → real | vec⟨n⟩(&0, x)}",
						},
						Conclusion: "Σ_{m∈F} |«piece»(k, m, x)| ≤ " +
							"|COND(∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, " +
							"        complex_of_real(C) * «character»(λj:num. int_of_num(0), x), " +
							"        &0)|",
					},
					Derive(func(d *Argument) {
						F := d.FixAs[Set[Fun[Nat, Int]]]("F")
						x := d.FixAs[Fun[Nat, Real]]("x")
						given := d.Conjuncts(
							d.Assume(),
							"F is finite",
							"F lies among the indices",
							"x lies in ℝⁿ")
						zeroIndex := d.TermAs[Fun[Nat, Int]]("λj:num. int_of_num(0)")
						d.Cases(d.TermAs[Bool]("∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1"))
						d.When(
							"on the cube each piece has the modulus of its coefficient",
							func(e *Argument, inCube Fact) {
								termEq := e.Have(
									"each piece has the modulus of its coefficient",
									"∀m:(num → int). |«piece»(k, m, x)| = |c(m)|",
									Derive(func(f *Argument) {
										m := f.FixAs[Fun[Nat, Int]]("m")
										f.Show(
											"|c(m)e^{iθ}e^{−iψ}| = |c(m)|",
											ByArith(
												inCube,
												complex_abs.AbsMul.At(
													f.TermAs[Complex]("«fourierTerm»(m, x)"), f.TermAs[Complex]("«character»(k, x)")),
												modulus.At(m, x),
												characterUnit.At(k, x)))
									}))
								e.Show(
									"Σ |c(m)| ≤ C ≤ |C|",
									ByArith(
										inCube,
										GroupPremises(given[0], given[1], bounded.At(F)),
										e.Have(
											"term by term",
											"Σ_{m∈F} |«piece»(k, m, x)| = Σ_{m∈F} |c(m)|",
											By(
												termEq,
												real_sum.CongruenceEverywhere.At(
													F,
													e.TermAs[Fun[Fun[Nat, Int], Real]]("λm:(num → int). |«piece»(k, m, x)|"),
													absolute))),
										complex_abs.AbsMul.At(
											e.TermAs[Complex]("complex_of_real(C)"),
											e.TermAs[Complex]("«character»(λj:num. int_of_num(0), x)")),
										characterUnit.At(zeroIndex, x)))
							})
						d.Otherwise(
							"off the cube every piece is 0",
							func(e *Argument, outside Fact) {
								e.Show(
									"a sum of zeros",
									ByArith(
										outside,
										e.Have(
											"term by term",
											"Σ_{m∈F} |«piece»(k, m, x)| = &0",
											By(
												e.Have(
													"each piece vanishes",
													"∀m:(num → int). m ∈ F ⇒ |«piece»(k, m, x)| = &0",
													Derive(func(f *Argument) {
														f.FixAs[Fun[Nat, Int]]("m")
														f.Assume()
														f.Show(
															"off the cube",
															CondRewrite(),
															ByArith(outside))
													})),
												real_sum.EqZero.At(
													F, e.TermAs[Fun[Fun[Nat, Int], Real]]("λm:(num → int). |«piece»(k, m, x)|"))))))
							})
					}))
				integral := b.Conjuncts(
					GroupPremises(
						lebesgue,
						IndicesCountable.At(n),
						pieces,
						envelopeIntegrable,
						dominated,
						complex_measure_integral.UnorderedSumIntegral.At(
							space,
							borel,
							measure,
							indices,
							b.TermAs[Fun2[Fun[Nat, Int], Fun[Nat, Real], Complex]]("«piece»(k)"),
							envelope)),
					"the sum of the pieces is integrable",
					"and the integrals of the pieces sum to its integral")
				pieceValue := b.Have(
					"the integral of the piece at m is c(m) when m = k and 0 otherwise",
					Statement{
						Binders: "∀m:(num → int).",
						Hypotheses: []string{
							"m ∈ poisson_indices(n)",
						},
						Conclusion: "complex_measure_integral({x:num → real | vec⟨n⟩(&0, x)}, " +
							"    borel_sets(euclidean_topology(n)), " +
							"    product_lebesgue(n), " +
							"    «piece»(k, m)) = " +
							"c(m) * COND(m = k, complex_of_real(&1), &0)",
					},
					Derive(func(d *Argument) {
						m := d.FixAs[Fun[Nat, Int]]("m")
						mIndex := d.Assume()
						phase := d.TermAs[Fun[Fun[Nat, Real], Complex]](
							"λx:(num → real). poisson_phase(n, x, λj:num. real_of_int(m(j)))")
						cut := d.TermAs[Fun[Fun[Nat, Real], Complex]](
							"λx:(num → real). " +
								"    COND(∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, " +
								"        poisson_phase(n, x, λj:num. real_of_int(m(j))) * «character»(k, x), " +
								"        &0)")
						scaled := d.Have(
							"the piece is c(m) times the cut phase against the character",
							"«piece»(k, m) = "+
								"(λx:(num → real). "+
								"    c(m) * "+
								"    COND(∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, "+
								"        poisson_phase(n, x, λj:num. real_of_int(m(j))) * «character»(k, x), "+
								"        &0))",
							Funext(),
							d.ForEach(func(x *Expr[Fun[Nat, Real]]) Action { return Chain(CondRewrite(), ByArith()) }))
						d.Show(
							"c(m) times the coefficient of the phase at k",
							scaled.Rw(),
							By(
								lebesgue,
								GroupPremises(phases.At(m), CoefficientIntegrable.At(n, phase, kReal)),
								complex_measure_integral.ComplexIntegralScale.At(
									space, borel, measure, cut, d.TermAs[Complex]("c(m)")),
								PoissonCoefDef.At(n, phase, k),
								GroupPremises(mIndex, kIndex, PhaseCoefficient.At(n, m, k))))
					}))
				selected := b.TermAs[Fun[Fun[Nat, Int], Complex]](
					"λm:(num → int). c(m) * COND(m = k, complex_of_real(&1), &0)")
				integrals := b.TermAs[Fun[Fun[Nat, Int], Complex]](
					"λm:(num → int). " +
						"    complex_measure_integral({x:num → real | vec⟨n⟩(&0, x)}, " +
						"        borel_sets(euclidean_topology(n)), " +
						"        product_lebesgue(n), " +
						"        «piece»(k, m))")
				single := b.Have(
					"the integrals of the pieces sum to c(k)",
					"unordered_complex_sums(poisson_indices(n), "+
						"    λm:(num → int). "+
						"        complex_measure_integral({x:num → real | vec⟨n⟩(&0, x)}, "+
						"            borel_sets(euclidean_topology(n)), "+
						"            product_lebesgue(n), "+
						"            «piece»(k, m)), "+
						"    c(k))",
					By(
						pieceValue,
						b.Have(
							"only the term at k survives",
							"unordered_complex_sums(poisson_indices(n), "+
								"    λm:(num → int). c(m) * COND(m = k, complex_of_real(&1), &0), "+
								"    c(k))",
							ByArith(
								GroupPremises(
									kIndex,
									b.Have(
										"the other terms vanish",
										"∀m:(num → int). m ∈ poisson_indices(n) ∧ m ≠ k ⇒ c(m) * COND(m = k, complex_of_real(&1), &0) = &0",
										Derive(func(d *Argument) {
											d.FixAs[Fun[Nat, Int]]("m")
											other := d.Assume()
											d.Show(
												"m ≠ k",
												ByArith(other))
										})),
									unordered_sum.SumsSingle.At(indices, selected, k)))),
						unordered_sum.SumsEqOn.At(indices, selected, integrals, b.TermAs[Complex]("c(k)"))))
				total := b.TermAs[Complex](
					"complex_measure_integral({x:num → real | vec⟨n⟩(&0, x)}, " +
						"    borel_sets(euclidean_topology(n)), " +
						"    product_lebesgue(n), " +
						"    λx:(num → real). unordered_complex_sum(poisson_indices(n), λm:(num → int). «piece»(k, m, x)))")
				value := b.Have(
					"so the integral of the sum of the pieces is c(k)",
					"complex_measure_integral({x:num → real | vec⟨n⟩(&0, x)}, "+
						"    borel_sets(euclidean_topology(n)), "+
						"    product_lebesgue(n), "+
						"    λx:(num → real). "+
						"        unordered_complex_sum(poisson_indices(n), λm:(num → int). «piece»(k, m, x))) = "+
						"c(k)",
					By(
						integral[1],
						single,
						unordered_sum.SumUnique.At(indices, integrals, total, b.TermAs[Complex]("c(k)"))))
				pointwise := b.Have(
					"the series against the character is the sum of the pieces",
					"(λx:(num → real). "+
						"    COND(∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, «series»(x) * «character»(k, x), &0)) = "+
						"(λx:(num → real). unordered_complex_sum(poisson_indices(n), λm:(num → int). «piece»(k, m, x)))",
					Funext(),
					Derive(func(d *Argument) {
						x := d.FixAs[Fun[Nat, Real]]("x")
						wave := d.TermAs[Fun[Fun[Nat, Int], Complex]]("λm:(num → int). «fourierTerm»(m, x)")
						sum := d.TermAs[Complex]("«series»(x)")
						piece := d.TermAs[Fun[Fun[Nat, Int], Complex]]("λm:(num → int). «piece»(k, m, x)")
						d.Cases(d.TermAs[Bool]("∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1"))
						d.When(
							"on the cube the pieces are the terms times the character",
							func(e *Argument, inCube Fact) {
								scale := e.TermAs[Complex]("«character»(k, x)")
								linear := e.Conjuncts(
									GroupPremises(summed[0].At(x), unordered_sum.SumLinear.At(indices, wave, wave, scale, sum, sum)),
									"the terms add",
									"the character times the terms sums to the character times the series",
									"and the conjugates")
								scaledTerms := e.TermAs[Fun[Fun[Nat, Int], Complex]](
									"λm:(num → int). «character»(k, x) * «fourierTerm»(m, x)")
								moved := e.Have(
									"the pieces sum to the character times the series",
									"unordered_complex_sums(poisson_indices(n), "+
										"    λm:(num → int). «piece»(k, m, x), "+
										"    «character»(k, x) * «series»(x))",
									By(
										linear[1],
										e.Have(
											"each piece is the character times its term",
											Statement{
												Binders: "∀m:(num → int).",
												Hypotheses: []string{
													"m ∈ poisson_indices(n)",
												},
												Conclusion: "«character»(k, x) * «fourierTerm»(m, x) = «piece»(k, m, x)",
											},
											Derive(func(f *Argument) {
												f.FixAs[Fun[Nat, Int]]("m")
												f.Assume()
												f.Show(
													"on the cube",
													ByArith(inCube))
											})),
										unordered_sum.SumsEqOn.At(
											indices, scaledTerms, piece, e.TermAs[Complex]("«character»(k, x) * «series»(x)"))))
								e.Show(
									"the chosen sum is that value",
									ByArith(
										inCube,
										GroupPremises(
											moved,
											unordered_sum.SumIsLimit.At(indices, piece, e.TermAs[Complex]("«character»(k, x) * «series»(x)")))))
							})
						d.Otherwise(
							"off the cube both sides are 0",
							func(e *Argument, outside Fact) {
								zero := e.TermAs[Complex]("&0")
								linear := e.Conjuncts(
									GroupPremises(summed[0].At(x), unordered_sum.SumLinear.At(indices, wave, wave, zero, sum, sum)),
									"the terms add",
									"0 times the terms sums to 0",
									"and the conjugates")
								zeroTerms := e.TermAs[Fun[Fun[Nat, Int], Complex]]("λm:(num → int). &0 * «fourierTerm»(m, x)")
								moved := e.Have(
									"the pieces sum to 0",
									"unordered_complex_sums(poisson_indices(n), λm:(num → int). «piece»(k, m, x), &0 * «series»(x))",
									By(
										linear[1],
										e.Have(
											"each piece vanishes",
											"∀m:(num → int). m ∈ poisson_indices(n) ⇒ &0 * «fourierTerm»(m, x) = «piece»(k, m, x)",
											Derive(func(f *Argument) {
												f.FixAs[Fun[Nat, Int]]("m")
												f.Assume()
												f.Show(
													"off the cube",
													CondRewrite(),
													ByArith(outside))
											})),
										unordered_sum.SumsEqOn.At(indices, zeroTerms, piece, e.TermAs[Complex]("&0 * «series»(x)"))))
								e.Show(
									"the chosen sum is 0",
									ByArith(
										e.Have(
											"off the cube the integrand is 0",
											"COND(∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1, «series»(x) * «character»(k, x), &0) = &0",
											CondRewrite(),
											ByArith(outside)),
										GroupPremises(
											moved,
											unordered_sum.SumIsLimit.At(indices, piece, e.TermAs[Complex]("&0 * «series»(x)")))))
							})
					}))
				b.Show(
					"the coefficient is the integral of the sum of the pieces",
					By(PoissonCoefDef.At(n, b.TermAs[Fun[Fun[Nat, Real], Complex]]("«series»"), k), pointwise, value))
			}))
		a.Show(
			"sums, continuity, periodicity and coefficients",
			By(summed[0], summed[1], periodic, coefficients))
	}),
})}

// ShiftedDualSums — when the columns of N and M are dual, the moduli of the
// dual Gaussians with widths u(j) ∈ [a, R], shifted by an x with every
// |x(j)| ≤ R, add up over any finite part of the lattice of N to at most one
// bound, the dual scale times the bound of LatticeGaussianSum at the rate
// π/(4R²): GaussianEnvelope bounds each term by the scale times
// e^{−(π/(4R²))|y|²}.
var ShiftedDualSums = shiftedDualSumsThm{family.Add(registry.ProofEntry{
	Name: "ShiftedDualSums",
	Key:  "prop_b342b227bbc07c09",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀M N:(num → num → real). " +
			"∀J:set(num). " +
			"∀a R:real. " +
			"∀S:set(num → real). " +
			"∀u x:(num → real).",
		Hypotheses: []string{
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(N, i), transpose(M, j)) = COND(i = j, &1, &0)",
			"&0 < a",
			"&0 < R",
			"finite(S)",
			"S ⊆ poisson_lattice(n, N)",
			"∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R",
		},
		Conclusion: "Σ_{y∈S} |poisson_dual(n, u, J, λj:num. y(j) - x(j))| ≤ «dualScale» * «latticeBound»",
		Abbrev: Abbrev{
			{Name: "dualScale", Text: "(exp(&1 / (&2 * π) + π / &2) / a) ^ n"},
			{Name: "latticeBound", Text: "(&2 / " +
				"    (&1 - " +
				"        exp(-(π / " +
				"                (&4 * R ^ 2) / " +
				"                (&1 + Σ_{i<n} poisson_dot(n, transpose(M, i), transpose(M, i))))))) ^ " +
				"n"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M, N *Expr[Fun2[Nat, Nat, Real]],
		J *Expr[Set[Nat]],
		a, R *Expr[Real],
		S *Expr[Set[Fun[Nat, Real]]],
		u, x *Expr[Fun[Nat, Real]],
		columns, aPositive, RPositive, finite, inLattice, ranges Fact,
	) {
		dualRate := arg.TermAs[Real]("π / (&4 * R ^ 2)")
		scale := arg.Have(
			"the dual scale is positive",
			"&0 < «dualScale»",
			By(
				arg.Have(
					"its base is positive",
					"&0 < exp(&1 / (&2 * π) + π / &2) / a",
					ByArith(aPositive, real_exp_log.ExpPositive.At(arg.TermAs[Real]("&1 / (&2 * π) + π / &2")))),
				real_pow.PowPos.At(arg.TermAs[Real]("exp(&1 / (&2 * π) + π / &2) / a"), n)))
		each := arg.Have(
			"each term is at most the dual scale times e^{−(π/(4R²))|y|²}",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"y ∈ S",
				},
				Conclusion: "|poisson_dual(n, u, J, λj:num. y(j) - x(j))| ≤ " +
					"«dualScale» * exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				b.Assume()
				b.Show(
					"by the Gaussian envelope",
					By(ranges, aPositive, GaussianEnvelope.At(n, a, R, u, x, y, J)))
			}))
		sums := arg.Have(
			"the Gaussian sum over S is at most the lattice bound",
			"Σ_{y∈S} exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y)) ≤ «latticeBound»",
			By(
				columns,
				arg.Have(
					"the rate π/(4R²) is positive",
					"&0 < π / (&4 * R ^ 2)",
					ByArith(
						real_trigonometry.PiBounds,
						GroupPremises(RPositive, real_pow.PowPos.At(R, arg.TermAs[Nat]("2"))))),
				finite,
				inLattice,
				LatticeGaussianSum.At(n, N, M, dualRate, S)))
		arg.Show(
			"summing the bounds of the terms",
			ByArith(
				finite,
				each,
				scale,
				sums,
				real_sum.Monotone.At(
					S,
					arg.TermAs[Fun[Fun[Nat, Real], Real]](
						"λy:num → real. |poisson_dual(n, u, J, λj:num. y(j) - x(j))|"),
					arg.TermAs[Fun[Fun[Nat, Real], Real]](
						"λy:num → real. «dualScale» * exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y))")),
				real_sum.ScalarLeft.At(
					arg.TermAs[Real]("«dualScale»"),
					arg.TermAs[Fun[Fun[Nat, Real], Real]](
						"λy:num → real. exp(-(π / (&4 * R ^ 2)) * poisson_dot(n, y, y))"),
					S)))
	}),
})}

// GaussianPoisson — Poisson summation for a shifted, modulated Gaussian: the
// dual Gaussians at the points of the dual lattice, against the phases at x,
// sum to |det M| times the periodized Gaussian at x. The coefficients
// c(m), the dual Gaussian at Nm − b, have bounded finite absolute sums
// (ShiftedDualSums), so their Fourier series is continuous and periodic with
// the c(k) as coefficients (FourierSeries); the periodized Gaussian read on
// the coordinates of the lattice of M is continuous and periodic too
// (PeriodizationContinuous, PeriodizationPeriodic), with |det M| times its
// coefficients the same c(k) (LatticePeriodization). Their difference has
// no coefficient, so it vanishes (PeriodicUniqueness); read at Nᵀx, where M
// recovers x (ColumnForm, DualForms), and reindexed onto the dual lattice by
// m ↦ Nm (LatticeIndexing, SumReindex), this is the statement.
var GaussianPoisson = gaussianPoissonThm{family.Add(registry.ProofEntry{
	Name: "GaussianPoisson",
	Key:  "prop_63adff40304aa568",
	Reading: "Poisson summation holds for shifted and modulated Gaussians with the required " +
		"polynomial factors on a full lattice, including the dual lattice, phases and covolume.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M N:(num → num → real). ∀t b:(num → real). ∀J:set(num). ∀x:(num → real).",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, M(i), N(j)) = COND(i = j, &1, &0)",
			"∀j:num. j < n ⇒ &0 < t(j)",
		},
		Conclusion: "unordered_complex_sums(poisson_lattice(n, N), " +
			"    λy:(num → real). poisson_dual(n, t, J, λj:num. y(j) - b(j)) * poisson_phase(n, x, y), " +
			"    complex_of_real(|determinant(real_ring, n, M)|) * poisson_period(n, M, t, J, b, x))",
		Abbrev: Abbrev{
			{Name: "continuous", Text: "λf:((num → real) → complex). ∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)"},
			{Name: "coefficient", Text: "λm:(num → int). " +
				"    poisson_dual(n, t, J, λj:num. poisson_linear(n, N, λi:num. real_of_int(m(i)), j) - b(j))"},
			{Name: "series", Text: "λz:(num → real). " +
				"    unordered_complex_sum(poisson_indices(n), " +
				"        λm:(num → int). «coefficient»(m) * poisson_phase(n, z, λj:num. real_of_int(m(j))))"},
			{Name: "periodized", Text: "λz:(num → real). " +
				"    poisson_period(n, M, t, J, b, poisson_linear(n, M, z))"},
			{Name: "difference", Text: "λz:(num → real). " +
				"    «series»(z) - complex_of_real(|determinant(real_ring, n, M)|) * «periodized»(z)"},
			{Name: "character", Text: "λk:(num → int). λy:(num → real). " +
				"    exp(-complex_i * complex_of_real(&2 * π * poisson_dot(n, y, λj:num. real_of_int(k(j)))))"},
			{Name: "cut", Text: "λf:((num → real) → complex). λk:(num → int). λy:(num → real). " +
				"    COND(∀j:num. j < n ⇒ &0 ≤ y(j) ∧ y(j) ≤ &1, f(y) * «character»(k, y), &0)"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		M, N *Expr[Fun2[Nat, Nat, Real]],
		t, b *Expr[Fun[Nat, Real]],
		J *Expr[Set[Nat]],
		x *Expr[Fun[Nat, Real]],
		nonsingular, dual, positive Fact,
	) {
		indices := a.TermAs[Set[Fun[Nat, Int]]]("poisson_indices(n)")
		below := a.TermAs[Set[Nat]]("{j:num | j < n}")
		symmetric := a.Have(
			"the pairing is symmetric",
			"∀u v:(num → real). poisson_dot(n, u, v) = poisson_dot(n, v, u)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("u")
				c.FixAs[Fun[Nat, Real]]("v")
				c.Show(
					"termwise",
					Simp(Fwd(PoissonDotDef)),
					By(
						c.Have(
							"u(j)v(j) = v(j)u(j)",
							"∀j:num. u(j) * v(j) = v(j) * u(j)",
							c.ForEach(func(j *Expr[Nat]) Action { return ByArith() })),
						real_sum.CongruenceEverywhere.At(
							below,
							c.TermAs[Fun[Nat, Real]]("λj:num. u(j) * v(j)"),
							c.TermAs[Fun[Nat, Real]]("λj:num. v(j) * u(j)"))))
			}))
		dualRows := a.Have(
			"the rows of M and N are dual, written as sums",
			"∀i j:num. i < n ∧ j < n ⇒ Σ_{m<n} M(i, m) * N(j, m) = COND(i = j, &1, &0)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				b.Show(
					"the form of two rows is their sum of products",
					By(
						within,
						dual.At(i, j),
						PoissonDotDef.At(n, b.TermAs[Fun[Nat, Real]]("M(i)"), b.TermAs[Fun[Nat, Real]]("N(j)"))))
			}))
		columns := a.Have(
			"the columns of M and N are dual",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(M, i), transpose(N, j)) = COND(i = j, &1, &0)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				j := c.FixAs[Nat]("j")
				within := c.Assume()
				c.Show(
					"by duality of the rows, written as sums",
					Simp(Fwd(PoissonDotDef), Fwd(matrix.TransposeDef)),
					By(GroupPremises(nonsingular, dualRows, within, determinant.DualColumns.At(n, M, N, i, j))))
			}))
		swapped := a.Have(
			"so are the columns of N and M",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, transpose(N, i), transpose(M, j)) = COND(i = j, &1, &0)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				j := c.FixAs[Nat]("j")
				within := c.Assume()
				c.Show(
					"the pairing is symmetric",
					ByArith(
						GroupPremises(within, columns.At(j, i)),
						symmetric.At(
							c.TermAs[Fun[Nat, Real]]("transpose(N, i)"), c.TermAs[Fun[Nat, Real]]("transpose(M, j)"))))
			}))
		rows := a.Have(
			"and the rows of N and M",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, N(i), M(j)) = COND(i = j, &1, &0)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				j := c.FixAs[Nat]("j")
				within := c.Assume()
				c.Show(
					"the pairing is symmetric",
					ByArith(
						GroupPremises(within, dual.At(j, i)),
						symmetric.At(c.TermAs[Fun[Nat, Real]]("N(i)"), c.TermAs[Fun[Nat, Real]]("M(j)"))))
			}))

		// m ↦ Nm is one-to-one on the indices.
		oneToOne := GroupPremises(swapped, LatticeIndexing.At(n, N, M))

		// The widths and the shift fit in [α, ρ].
		α, ρ, bounds := a.Obtain2As[Real, Real](
			"the widths t(j) and the shifts b(j) lie in one interval [α, ρ]",
			"∃α ρ:real. &0 < α ∧ &1 ≤ ρ ∧ (∀j:num. j < n ⇒ α ≤ t(j) ∧ t(j) ≤ ρ ∧ |b(j)| ≤ ρ)",
			By(
				positive,
				real_sgn_abs.AbsNonneg,
				PoissonWidthBounds.At(n, t, a.TermAs[Fun[Nat, Real]]("λj:num. |b(j)|"))))
		bound := a.Conjuncts(
			bounds,
			"α is positive",
			"ρ is at least 1",
			"the widths t(j) lie in [α, ρ] and the shifts b(j) within ρ")
		αPositive, widths := bound[0], bound[2]
		ρPositive := a.Have(
			"so ρ is positive",
			"&0 < ρ",
			ByArith(bound[1]))

		// The coefficients have bounded finite absolute sums.
		indexingMap := a.TermAs[Fun[Fun[Nat, Int], Fun[Nat, Real]]](
			"λm:(num → int). poisson_linear(n, N, λj:num. real_of_int(m(j)))")
		dualTerm := a.TermAs[Fun[Fun[Nat, Real], Real]](
			"λy:(num → real). |poisson_dual(n, t, J, λj:num. y(j) - b(j))|")
		dualLattice := a.TermAs[Set[Fun[Nat, Real]]]("poisson_lattice(n, N)")
		C, absolute := a.ObtainAs[Real](
			"the finite absolute sums of the coefficients are bounded",
			"∃C:real. ∀F:set(num → int). finite(F) ∧ F ⊆ poisson_indices(n) ⇒ Σ_{m∈F} |«coefficient»(m)| ≤ C",
			Derive(func(c *Argument) {
				c.Take(c.TermAs[Real](
					"(exp(&1 / (&2 * π) + π / &2) / α) ^ n * " +
						"(&2 / " +
						"    (&1 - " +
						"        exp(-(π / " +
						"                (&4 * ρ ^ 2) / " +
						"                (&1 + Σ_{i<n} poisson_dot(n, transpose(M, i), transpose(M, i))))))) ^ " +
						"n"))
				F := c.FixAs[Set[Fun[Nat, Int]]]("F")
				given := c.Conjuncts(
					c.Assume(),
					"F is finite",
					"F lies among the indices")
				image := c.TermAs[Set[Fun[Nat, Real]]](
					"image(λm:(num → int). poisson_linear(n, N, λj:num. real_of_int(m(j))), F)")
				reindexed := c.Have(
					"the sum over F is the sum over its image in the dual lattice",
					"Σ_{y∈image(λm:(num → int). poisson_linear(n, N, λj:num. real_of_int(m(j))), F)} |poisson_dual(n, t, J, λj:num. y(j) - b(j))| = "+
						"Σ_{m∈F} |«coefficient»(m)|",
					By(
						GroupPremises(oneToOne, given[1], functions.InjectiveOnSubset.At(indexingMap, F, indices)),
						real_sum.Image.At(F, indexingMap, dualTerm),
						functions.ComposeApply))
				inside := c.Have(
					"the image lies in the dual lattice",
					"image(λm:(num → int). poisson_linear(n, N, λj:num. real_of_int(m(j))), F) ⊆ poisson_lattice(n, N)",
					By(
						GroupPremises(given[1], set_image.ImageSubset.At(indexingMap, F, indices)),
						PoissonLatticeDef.At(n, N)))
				c.Show(
					"the dual sums over the image are bounded",
					ByArith(
						reindexed,
						GroupPremises(
							swapped,
							αPositive,
							ρPositive,
							GroupPremises(given[0], finite_set.FiniteImage.At(indexingMap, F)),
							inside,
							widths,
							ShiftedDualSums.At(n, M, N, J, α, ρ, image, t, b))))
			}))

		// The Fourier series of the coefficients.
		coefficient := a.TermAs[Fun[Fun[Nat, Int], Complex]]("«coefficient»")
		fourier := a.Conjuncts(
			GroupPremises(absolute, FourierSeries.At(n, coefficient, C)),
			"the series of the coefficients sums at every point",
			"to a continuous function",
			"which is ℤⁿ-periodic",
			"with the coefficients c(k)")
		periodizedContinuous := a.Have(
			"the periodization read on the lattice coordinates is continuous",
			"«continuous»(«periodized»)",
			By(GroupPremises(nonsingular, dual, positive, At(PeriodizationContinuous, n, M, N, t, b, J))))
		constant := a.Have(
			"a constant is continuous",
			"«continuous»(λz:(num → real). complex_of_real(|determinant(real_ring, n, M)|))",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("z")
				c.FixAs[Real]("ε")
				small := c.Assume()
				c.Take(c.TermAs[Real]("&1"))
				c.Show(
					"|w − w| = 0",
					ByArith(small))
			}))
		periodizedFn := a.TermAs[Fun[Fun[Nat, Real], Complex]]("«periodized»")
		seriesFn := a.TermAs[Fun[Fun[Nat, Real], Complex]]("«series»")
		scaledContinuous := a.Conjuncts(
			GroupPremises(
				constant,
				periodizedContinuous,
				ContinuousOperations.At(
					n,
					a.TermAs[Fun[Fun[Nat, Real], Complex]](
						"λz:(num → real). complex_of_real(|determinant(real_ring, n, M)|)"),
					periodizedFn)),
			"|det M| plus the periodization is continuous",
			"|det M| less it is continuous",
			"|det M| times the periodization is continuous")
		differenceContinuous := a.Conjuncts(
			GroupPremises(
				fourier[1],
				scaledContinuous[2],
				ContinuousOperations.At(
					n,
					seriesFn,
					a.TermAs[Fun[Fun[Nat, Real], Complex]](
						"λz:(num → real). complex_of_real(|determinant(real_ring, n, M)|) * «periodized»(z)"))),
			"the series plus |det M| times the periodization is continuous",
			"the difference is continuous",
			"and the product")
		differencePeriodic := a.Have(
			"the difference is ℤⁿ-periodic",
			"∀z:(num → real). ∀k:(num → int). «difference»(λj:num. z(j) + real_of_int(k(j))) = «difference»(z)",
			Derive(func(c *Argument) {
				z := c.FixAs[Fun[Nat, Real]]("z")
				k := c.FixAs[Fun[Nat, Int]]("k")
				c.Show(
					"both parts are periodic",
					By(fourier[2].At(z, k), PeriodizationPeriodic.At(n, M, t, b, J, z, k)))
			}))
		space := a.TermAs[Set[Fun[Nat, Real]]]("{x:num → real | vec⟨n⟩(&0, x)}")
		borel := a.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))")
		measure := a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]](
			"product_lebesgue(n)")
		lebesgue := product_coordinates.ProductLebesgueMeasureOn.At(n)
		differenceCoefficients := a.Have(
			"the coefficients of the difference vanish",
			"∀k:(num → int). k ∈ poisson_indices(n) ⇒ poisson_coef(n, «difference», k) = &0",
			Derive(func(c *Argument) {
				k := c.FixAs[Fun[Nat, Int]]("k")
				kIndex := c.Assume()
				kReal := c.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))")
				split := c.Have(
					"the coefficient's integrand of the difference splits",
					"«cut»(«difference», k) = "+
						"(λy:(num → real). "+
						"    -complex_of_real(|determinant(real_ring, n, M)|) * «cut»(«periodized», k, y) + "+
						"    «cut»(«series», k, y))",
					Funext(),
					c.ForEach(func(y *Expr[Fun[Nat, Real]]) Action { return Chain(CondRewrite(), ByArith()) }))
				cutPeriodized := c.TermAs[Fun[Fun[Nat, Real], Complex]]("«cut»(«periodized», k)")
				cutSeries := c.TermAs[Fun[Fun[Nat, Real], Complex]]("«cut»(«series», k)")
				integrablePeriodized := c.Have(
					"the periodization cut to the cube against the character is integrable",
					"complex_integrable({x:num → real | vec⟨n⟩(&0, x)}, "+
						"    borel_sets(euclidean_topology(n)), "+
						"    product_lebesgue(n), "+
						"    «cut»(«periodized», k))",
					By(periodizedContinuous, CoefficientIntegrable.At(n, periodizedFn, kReal)))
				integrableSeries := c.Have(
					"and so is the series",
					"complex_integrable({x:num → real | vec⟨n⟩(&0, x)}, "+
						"    borel_sets(euclidean_topology(n)), "+
						"    product_lebesgue(n), "+
						"    «cut»(«series», k))",
					By(fourier[1], CoefficientIntegrable.At(n, seriesFn, kReal)))
				linear := c.Conjuncts(
					GroupPremises(
						lebesgue,
						integrablePeriodized,
						integrableSeries,
						complex_measure_integral.ComplexIntegralLinear.At(
							space,
							borel,
							measure,
							cutPeriodized,
							cutSeries,
							c.TermAs[Complex]("-complex_of_real(|determinant(real_ring, n, M)|)"))),
					"the combination is integrable",
					"with the combination of the integrals")
				expanded := c.Have(
					"so the coefficient of the difference is that of the "+
						"series less |det M| times that of the periodization",
					"poisson_coef(n, «difference», k) = "+
						"-complex_of_real(|determinant(real_ring, n, M)|) * poisson_coef(n, «periodized», k) + "+
						"poisson_coef(n, «series», k)",
					By(
						PoissonCoefDef.At(n, c.TermAs[Fun[Fun[Nat, Real], Complex]]("«difference»"), k),
						PoissonCoefDef.At(n, periodizedFn, k),
						PoissonCoefDef.At(n, seriesFn, k),
						split,
						linear[1]))
				c.Show(
					"both are c(k)",
					ByArith(
						expanded,
						GroupPremises(kIndex, fourier[3].At(k)),
						c.Conjuncts(
							GroupPremises(nonsingular, dual, positive, LatticePeriodization.At(n, M, N, t, b, J, k)),
							"|det M| times the coefficient of the periodization is c(k)",
							"the tails")[0]))
			}))
		difference := a.TermAs[Fun[Fun[Nat, Real], Complex]]("«difference»")
		vanishes := a.Have(
			"the difference vanishes everywhere",
			"∀z:(num → real). «difference»(z) = &0",
			Derive(func(c *Argument) {
				z := c.FixAs[Fun[Nat, Real]]("z")
				c.Show(
					"a continuous periodic function with no coefficient",
					By(
						differenceContinuous[1],
						differencePeriodic,
						differenceCoefficients,
						PeriodicUniqueness.At(n, difference, z)))
			}))

		// Read at z = Nᵀx, where M recovers x below n.
		doubleTranspose := a.Have(
			"transposing twice gives the rows back",
			"∀A:(num → num → real). ∀k:num. transpose(transpose(A), k) = A(k)",
			Derive(func(c *Argument) {
				c.FixAs[Fun2[Nat, Nat, Real]]("A")
				c.FixAs[Nat]("k")
				c.Do(Funext())
				c.FixAs[Nat]("j")
				c.Show(
					"by the definition of the transpose",
					Simp(Fwd(matrix.TransposeDef)),
					Refl())
			}))
		transposedN := a.TermAs[Fun2[Nat, Nat, Real]]("transpose(N)")
		transposedM := a.TermAs[Fun2[Nat, Nat, Real]]("transpose(M)")
		recovered := a.Have(
			"M recovers x below n from Nᵀx",
			"∀j:num. j < n ⇒ poisson_linear(n, M, poisson_linear(n, transpose(N), x), j) = x(j)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				jBelow := c.Assume()
				twice := c.Have(
					"the columns of Nᵀ and Mᵀ are the rows of N and M",
					Statement{
						Binders: "∀k l:num.",
						Hypotheses: []string{
							"k < n",
							"l < n",
						},
						Conclusion: "poisson_dot(n, transpose(transpose(N), k), transpose(transpose(M), l)) = " +
							"COND(k = l, &1, &0)",
					},
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						l := d.FixAs[Nat]("l")
						within := d.Assume()
						d.Show(
							"by duality of the rows",
							doubleTranspose.At(N, k).Rw(),
							doubleTranspose.At(M, l).Rw(),
							By(GroupPremises(within, rows.At(k, l))))
					}))
				row := c.Simplified(
					GroupPremises(twice, jBelow, ColumnForm.At(n, transposedN, transposedM, x, j)),
					Fwd(doubleTranspose))
				c.Show(
					"the jth row of M against Nᵀx",
					By(
						jBelow,
						PoissonLinearDef.At(n, M, a.TermAs[Fun[Nat, Real]]("poisson_linear(n, transpose(N), x)")),
						row))
			}))
		recoveredPoint := a.TermAs[Fun[Nat, Real]](
			"poisson_linear(n, M, poisson_linear(n, transpose(N), x))")
		local := a.Have(
			"the Gaussian and the phases read only the coordinates below n",
			Statement{
				Binders:    "∀u v:(num → real).",
				Hypotheses: []string{"∀j:num. j < n ⇒ u(j) = v(j)"},
				Conclusion: "poisson_gaussian(n, t, J, u) = poisson_gaussian(n, t, J, v) ∧ " +
					"(∀w:(num → real). " +
					"    poisson_phase(n, w, u) = poisson_phase(n, w, v) ∧ " +
					"    poisson_phase(n, u, w) = poisson_phase(n, v, w))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("u")
				c.FixAs[Fun[Nat, Real]]("v")
				agree := c.Assume()
				inside := c.Have(
					"below n the coordinates agree",
					"∀j:num. j ∈ {j:num | j < n} ⇒ u(j) = v(j)",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						inRange := d.Assume()
						d.Show(
							"membership in {j | j < n} is j < n, where u and v agree",
							By(GroupPremises(inRange, agree.At(j))))
					}))
				gaussian := c.Have(
					"the Gaussian is a product over j < n",
					"poisson_gaussian(n, t, J, u) = poisson_gaussian(n, t, J, v)",
					Simp(Fwd(PoissonGaussianDef)),
					By(
						c.Have(
							"its factors agree below n",
							Statement{
								Binders: "∀j:num.",
								Hypotheses: []string{
									"j ∈ {j:num | j < n}",
								},
								Conclusion: "COND(j ∈ J, t(j) * u(j), &1) * exp(-π * (t(j) * u(j)) ^ 2) = " +
									"COND(j ∈ J, t(j) * v(j), &1) * exp(-π * (t(j) * v(j)) ^ 2)",
							},
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								inRange := d.Assume()
								d.Show(
									"the coordinates agree at j",
									By(Normalized, GroupPremises(inRange, inside.At(j))))
							})),
						real_product.Congruence.At(
							below,
							c.TermAs[Fun[Nat, Real]]("λj:num. COND(j ∈ J, t(j) * u(j), &1) * exp(-π * (t(j) * u(j)) ^ 2)"),
							c.TermAs[Fun[Nat, Real]]("λj:num. COND(j ∈ J, t(j) * v(j), &1) * exp(-π * (t(j) * v(j)) ^ 2)"))))
				pairings := c.Have(
					"the pairings are sums over j < n",
					"∀w:(num → real). "+
						"    poisson_phase(n, w, u) = poisson_phase(n, w, v) ∧ "+
						"    poisson_phase(n, u, w) = poisson_phase(n, v, w)",
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, Real]]("w")
						d.Show(
							"termwise below n",
							Simp(Fwd(PoissonPhaseDef), Fwd(PoissonDotDef)),
							By(
								d.Have(
									"the terms agree below n",
									"∀j:num. j ∈ {j:num | j < n} ⇒ w(j) * u(j) = w(j) * v(j) ∧ u(j) * w(j) = v(j) * w(j)",
									Derive(func(e *Argument) {
										j := e.FixAs[Nat]("j")
										inRange := e.Assume()
										e.Show(
											"the coordinates agree at j",
											By(Normalized, GroupPremises(inRange, inside.At(j))))
									})),
								real_sum.Congruence.At(
									below,
									d.TermAs[Fun[Nat, Real]]("λj:num. w(j) * u(j)"),
									d.TermAs[Fun[Nat, Real]]("λj:num. w(j) * v(j)")),
								real_sum.Congruence.At(
									below,
									d.TermAs[Fun[Nat, Real]]("λj:num. u(j) * w(j)"),
									d.TermAs[Fun[Nat, Real]]("λj:num. v(j) * w(j)"))))
					}))
				c.Show(
					"the Gaussian and the phases agree",
					By(gaussian, pairings))
			}))
		periodLocal := a.Have(
			"so the periodization at M(Nᵀx) is the periodization at x",
			"poisson_period(n, M, t, J, b, poisson_linear(n, M, poisson_linear(n, transpose(N), x))) = "+
				"poisson_period(n, M, t, J, b, x)",
			Simp(Fwd(PoissonPeriodDef)),
			By(a.Have(
				"term by term",
				"(λy:(num → real). "+
					"    poisson_gaussian(n, "+
					"        t, "+
					"        J, "+
					"        λj:num. y(j) + poisson_linear(n, M, poisson_linear(n, transpose(N), x), j)) * "+
					"    poisson_phase(n, "+
					"        b, "+
					"        λj:num. y(j) + poisson_linear(n, M, poisson_linear(n, transpose(N), x), j))) = "+
					"(λy:(num → real). "+
					"    poisson_gaussian(n, t, J, λj:num. y(j) + x(j)) * poisson_phase(n, b, λj:num. y(j) + x(j)))",
				Funext(),
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Real]]("y")
					shifted := c.TermAs[Fun[Nat, Real]](
						"λj:num. y(j) + poisson_linear(n, M, poisson_linear(n, transpose(N), x), j)")
					target := c.TermAs[Fun[Nat, Real]]("λj:num. y(j) + x(j)")
					c.Show(
						"the shifts agree below n",
						By(
							GroupPremises(
								c.Have(
									"y + M(Nᵀx) and y + x agree below n",
									"∀j:num. j < n ⇒ y(j) + poisson_linear(n, M, poisson_linear(n, transpose(N), x), j) = y(j) + x(j)",
									Derive(func(d *Argument) {
										j := d.FixAs[Nat]("j")
										jBelow := d.Assume()
										d.Show(
											"M recovers x",
											ByArith(GroupPremises(jBelow, recovered.At(j))))
									})),
								local.At(shifted, target))))
				}))))
		phases := a.Have(
			"the phase of Nᵀx at m is the phase of x at Nm",
			"∀m:(num → int). "+
				"    poisson_phase(n, poisson_linear(n, transpose(N), x), λj:num. real_of_int(m(j))) = "+
				"    poisson_phase(n, x, poisson_linear(n, N, λi:num. real_of_int(m(i))))",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Int]]("m")
				frequency := c.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(m(j))")
				image := c.TermAs[Fun[Nat, Real]]("poisson_linear(n, N, λi:num. real_of_int(m(i)))")
				c.Show(
					"⟨Nᵀx, m⟩ = ⟨M(Nᵀx), Nm⟩, and M(Nᵀx) agrees with x below n",
					Simp(Fwd(PoissonPhaseDef)),
					By(
						GroupPremises(
							columns,
							DualForms.At(n, M, N, c.TermAs[Fun[Nat, Real]]("poisson_linear(n, transpose(N), x)"), frequency)),
						GroupPremises(recovered, local.At(recoveredPoint, x)),
						PoissonPhaseDef.At(n, recoveredPoint, image),
						PoissonPhaseDef.At(n, x, image)))
			}))
		value := a.Have(
			"the series at Nᵀx is |det M| times the periodization at x",
			"«series»(poisson_linear(n, transpose(N), x)) = "+
				"complex_of_real(|determinant(real_ring, n, M)|) * poisson_period(n, M, t, J, b, x)",
			ByArith(vanishes.At(a.TermAs[Fun[Nat, Real]]("poisson_linear(n, transpose(N), x)")), periodLocal))
		indexed := a.Have(
			"the dual Gaussians at the Nm against the phases of x sum to it",
			"unordered_complex_sums(poisson_indices(n), "+
				"    λm:(num → int). "+
				"        «coefficient»(m) * "+
				"        poisson_phase(n, x, poisson_linear(n, N, λi:num. real_of_int(m(i)))), "+
				"    complex_of_real(|determinant(real_ring, n, M)|) * poisson_period(n, M, t, J, b, x))",
			By(phases, value, fourier[0].At(a.TermAs[Fun[Nat, Real]]("poisson_linear(n, transpose(N), x)"))))
		a.Show(
			"reindex by m ↦ Nm onto the dual lattice",
			By(
				oneToOne,
				indexed,
				PoissonLatticeDef.At(n, N),
				unordered_sum.SumReindex.At(
					indices,
					dualLattice,
					indexingMap,
					a.TermAs[Fun[Fun[Nat, Real], Complex]](
						"λy:(num → real). poisson_dual(n, t, J, λj:num. y(j) - b(j)) * poisson_phase(n, x, y)"),
					a.TermAs[Complex](
						"complex_of_real(|determinant(real_ring, n, M)|) * poisson_period(n, M, t, J, b, x)")),
				functions.ComposeApply))
	}),
})}
