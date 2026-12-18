package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// SqrtUpperBound — the square root of a nonnegative number is at most any nonnegative
// number whose square bounds it: the root squares back to the number, and squaring is
// strictly increasing on the nonnegative reals.
var SqrtUpperBound = sqrtUpperBoundThm{family.Add(registry.ProofEntry{
	Name: "SqrtUpperBound",
	Key:  "prop_36ab22a9e91f6459",
	Build: family.Theorem(Statement{
		Binders: "∀x y:real.",
		Hypotheses: []string{
			"&0 ≤ x",
			"&0 ≤ y",
			"x ≤ y ^ 2",
		},
		Conclusion: "real_sqrt(x) ≤ y",
	}, func(a *Argument, x, y *Expr[Real], xNonneg, yNonneg, squareBound Fact) {
		a.Show(
			"√x squares to x ≤ y², and a larger root would square to more than y²",
			ByArith(
				squareBound,
				xNonneg,
				yNonneg,
				real_sqrt.SqrtPowTwo.At(x),
				real_pow.PowMonoBaseStrict.At(y, a.TermAs[Real]("real_sqrt(x)"), a.TermAs[Nat]("2"))),
		)
	}),
})}

// MonotoneRightLimit — a nonnegative function increasing on (0, R] has a limit at 0 from
// the right, the infimum l of its values: l bounds every value from below, and a value
// g(δ) below l + e keeps every g(h) with h ≤ δ between l and l + e.
var MonotoneRightLimit = monotoneRightLimitThm{family.Add(registry.ProofEntry{
	Name: "MonotoneRightLimit",
	Key:  "prop_e555990181a47bc3",
	Build: family.Theorem(Statement{
		Binders: "∀g:(real → real). ∀R:real.",
		Hypotheses: []string{
			"&0 < R",
			"∀a b:real. &0 < a ∧ a ≤ b ∧ b ≤ R ⇒ g(a) ≤ g(b)",
			"∀h:real. &0 < h ∧ h ≤ R ⇒ &0 ≤ g(h)",
		},
		Conclusion: "∃l:real. " +
			"    (∀h:real. &0 < h ∧ h ≤ R ⇒ l ≤ g(h)) ∧ " +
			"    (∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ δ ≤ R ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |g(h) - l| < e))",
		Abbrev: Abbrev{
			{Name: "values", Text: "{z:real | ∃h:real. &0 < h ∧ h ≤ R ∧ z = g(h)}"},
		},
	}, func(a *Argument, g *Arrow[Real, Real], R *Expr[Real], positive, increasing, nonneg Fact) {
		values := a.TermAs[Set[Real]]("«values»")
		top := a.Have(
			"g(R) is one of the values",
			"g(R) ∈ «values»",
			BySets(positive, real_order_ring.LessEqRefl.At(R)),
		)
		inhabited := a.Have(
			"so the values are not empty",
			"«values» ≠ ∅",
			BySets(top),
		)
		bounded := a.Have(
			"0 bounds every value from below",
			"∃b:real. ∀x:real. x ∈ «values» ⇒ b ≤ x",
			Witness(a.TermAs[Real]("&0")),
			BySets(nonneg),
		)
		l, infimum := a.ObtainAs[Real](
			"the values have an infimum l",
			"∃l:real. real_has_inf(«values», l)",
			By(inhabited, bounded, real_sup_inf.HasInfExists.At(values)),
		)
		lower := a.Have(
			"l is below every value",
			"∀h:real. &0 < h ∧ h ≤ R ⇒ l ≤ g(h)",
			Derive(func(b *Argument) {
				h := b.FixAs[Real]()
				inRange := b.Assume()
				value := b.Have(
					"g(h) is one of the values",
					"g(h) ∈ «values»",
					BySets(inRange),
				)
				b.Show(
					"an infimum bounds its set from below",
					By(infimum, value, real_sup_inf.HasInfLowerBound.At(values, l, g.Apply(h))),
				)
			}),
		)
		approach := a.Have(
			"g comes within every e > 0 of l near 0",
			"∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ δ ≤ R ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |g(h) - l| < e)",
			Derive(func(b *Argument) {
				b.FixAs[Real]()
				ePositive := b.Assume()
				above := b.Have(
					"l + e lies above l",
					"l < l + e",
					ByArith(ePositive),
				)
				belowAbove := b.Have(
					"some value lies below l + e, since l is the greatest lower bound",
					"∃z:real. z ∈ «values» ∧ z < l + e",
					By(infimum, above, real_sup_inf.HasInfApproach.At(values, l, b.TermAs[Real]("l + e"))),
				)
				δ, witness := b.ObtainAs[Real](
					"it is the value g(δ) at some δ ∈ (0, R]",
					"∃δ:real. &0 < δ ∧ δ ≤ R ∧ g(δ) < l + e",
					BySets(belowAbove),
				)
				b.Take(δ)
				within := b.Have(
					"every h ∈ (0, δ] has l ≤ g(h) ≤ g(δ) < l + e",
					"∀h:real. &0 < h ∧ h ≤ δ ⇒ |g(h) - l| < e",
					Derive(func(c *Argument) {
						h := c.FixAs[Real]()
						belowδ := c.Assume()
						inRange := c.Have(
							"h lies in (0, R]",
							"&0 < h ∧ h ≤ R",
							ByArith(witness, belowδ),
						)
						between := c.Have(
							"l ≤ g(h) by the infimum, and g(h) ≤ g(δ) as g increases",
							"l ≤ g(h) ∧ g(h) ≤ g(δ)",
							By(lower.At(h), increasing.At(h, δ), witness, belowδ, inRange),
						)
						c.Show(
							"so g(h) − l lies in [0, e)",
							ByArith(witness, between, real_sgn_abs.RealAbsDef.At(c.TermAs[Real]("g(h) - l"))),
						)
					}),
				)
				b.Show(
					"δ is a radius for e",
					By(witness, within),
				)
			}),
		)
		a.Take(l)
		a.Show(
			"l is the infimum of g on (0, R] and its limit at 0",
			By(lower, approach),
		)
	}),
})}

// RightLimitUnique — a function has at most one limit at 0 from the right: two limits a ≠ b
// would both lie within |a − b|/2 of f(h) at an h small enough for both radii.
var RightLimitUnique = rightLimitUniqueThm{family.Add(registry.ProofEntry{
	Name: "RightLimitUnique",
	Key:  "prop_5449c5f3a1f17978",
	Build: family.Theorem(Statement{
		Binders: "∀f:(real → real). ∀a b:real.",
		Hypotheses: []string{
			"∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |f(h) - a| < e)",
			"∀e:real. &0 < e ⇒ ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |f(h) - b| < e)",
		},
		Conclusion: "a = b",
	}, func(arg *Argument, f *Arrow[Real, Real], a, b *Expr[Real], toA, toB Fact) {
		apart := arg.SupposeNot()
		E, EDef := arg.LetAs[Real]("E", "|a - b| / &2")
		positive := arg.Have(
			"half the gap is positive, a and b being apart",
			"&0 < E",
			ByArith(apart, EDef),
		)
		c, nearA := arg.ObtainAs[Real](
			"f is within E of a on some (0, c]",
			"∃c:real. &0 < c ∧ (∀h:real. &0 < h ∧ h ≤ c ⇒ |f(h) - a| < E)",
			By(toA.At(E), positive),
		)
		d, nearB := arg.ObtainAs[Real](
			"and within E of b on some (0, d]",
			"∃d:real. &0 < d ∧ (∀h:real. &0 < h ∧ h ≤ d ⇒ |f(h) - b| < E)",
			By(toB.At(E), positive),
		)
		withinA := arg.Conjuncts(
			nearA,
			"c is positive",
			"on (0, c], f is within E of a")
		withinB := arg.Conjuncts(
			nearB,
			"d is positive",
			"on (0, d], f is within E of b")
		m, mDef := arg.LetAs[Real]("m", "min(c, d)")
		inBoth := arg.Have(
			"m = min(c, d) lies in both radii",
			"&0 < m ∧ m ≤ c ∧ m ≤ d",
			ByArith(mDef, withinA[0], withinB[0], real_sup_inf.RealMinDef.At(c, d)),
		)
		arg.Show(
			"so f(m) is within E of both, and a and b are less than 2E = |a − b| apart",
			ByArith(
				withinA[1].At(m),
				withinB[1].At(m),
				EDef,
				inBoth,
				real_sgn_abs.AbsTriangle.At(arg.TermAs[Real]("a - f(m)"), arg.TermAs[Real]("f(m) - b"))),
		)
	}),
})}

// RightDerivativeDilation — the slope at 0 from the right dilates with its argument: when
// q(0) = 0 and q(h)/h tends to l as h decreases to 0, q(k·h)/h tends to k·l for every k ≥ 0,
// within e on (0, c/k] once q(h)/h is within e/k of l on (0, c].
var RightDerivativeDilation = rightDerivativeDilationThm{family.Add(registry.ProofEntry{
	Name: "RightDerivativeDilation",
	Key:  "prop_eb60276dfdbf2abe",
	Build: family.Theorem(Statement{
		Binders: "∀q:(real → real). ∀k l e:real.",
		Hypotheses: []string{
			"&0 ≤ k",
			"q(&0) = &0",
			"∀ε:real. &0 < ε ⇒ ∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |q(h) / h - l| < ε)",
			"&0 < e",
		},
		Conclusion: "∃δ:real. &0 < δ ∧ (∀h:real. &0 < h ∧ h ≤ δ ⇒ |q(k * h) / h - k * l| < e)",
	}, func(
		a *Argument,
		q *Arrow[Real, Real],
		k, l, e *Expr[Real],
		kNonneg, qZero, slope, ePositive Fact,
	) {
		a.Cases(a.TermAs[Bool]("k = &0"))
		a.When(
			"at k = 0 the quotient q(k·h)/h − k·l is q(0)/h = 0, and any radius serves",
			func(b *Argument, zero Fact) {
				b.Take(b.TermAs[Real]("&1"))
				one := b.Have(
					"1 is positive",
					"&0 < &1",
					ByArith(),
				)
				vanishes := b.Have(
					"on (0, 1] the difference vanishes",
					"∀h:real. &0 < h ∧ h ≤ &1 ⇒ |q(k * h) / h - k * l| < e",
					Derive(func(c *Argument) {
						c.FixAs[Real]()
						inRange := c.Assume()
						c.Show(
							"q(0·h) = q(0) = 0, so the difference is 0 < e",
							ByArith(zero, qZero, ePositive, inRange),
						)
					}),
				)
				b.Show(
					"1 is a radius for e",
					By(one, vanishes),
				)
			})
		a.Otherwise(
			"for k > 0, the radius for e/k shrinks by the factor k",
			func(b *Argument, nonzero Fact) {
				zero := b.TermAs[Real]("&0")
				kPositive := b.Have(
					"k is positive, being nonnegative and not 0",
					"&0 < k",
					By(
						nonzero,
						kNonneg,
						real_order_ring.NotLessEq.At(zero, k),
						real_construction.LessEqAntisym.At(zero, k)),
				)
				ratio := b.Have(
					"e/k is positive",
					"&0 < e / k",
					ByArith(kPositive, ePositive),
				)
				_, nearL := b.ObtainAs[Real](
					"q(h)/h is within e/k of l on some (0, c]",
					"∃c:real. &0 < c ∧ (∀h:real. &0 < h ∧ h ≤ c ⇒ |q(h) / h - l| < e / k)",
					By(slope.At(b.TermAs[Real]("e / k")), ratio),
				)
				radius := b.Conjuncts(
					nearL,
					"c is positive",
					"on (0, c], q(h)/h is within e/k of l")
				b.Take(b.TermAs[Real]("c / k"))
				shrunk := b.Have(
					"c/k is positive",
					"&0 < c / k",
					ByArith(kPositive, radius[0]),
				)
				within := b.Have(
					"on (0, c/k], k·h lies in (0, c], and the difference is k times one below e/k",
					"∀h:real. &0 < h ∧ h ≤ c / k ⇒ |q(k * h) / h - k * l| < e",
					Derive(func(c *Argument) {
						c.FixAs[Real]()
						inRange := c.Assume()
						dilated := c.Have(
							"k·h lies in (0, c]",
							"&0 < k * h ∧ k * h ≤ c",
							ByArith(kPositive, inRange),
						)
						factor := c.Have(
							"q(k·h)/h − k·l is k·(q(k·h)/(k·h) − l)",
							"|q(k * h) / h - k * l| = k * |q(k * h) / (k * h) - l|",
							ByArith(
								kPositive,
								inRange,
								dilated,
								real_sgn_abs.AbsMul.At(k, c.TermAs[Real]("q(k * h) / (k * h) - l"))),
						)
						c.Show(
							"which is below k·(e/k) = e",
							ByArith(radius[1].At(c.TermAs[Real]("k * h")), factor, kPositive, dilated),
						)
					}),
				)
				b.Show(
					"c/k is a radius for e",
					By(shrunk, within),
				)
			})
	}),
})}

// DenseSequenceInUnitInterval — the fractions m/(n + 1), capped at 1, run through a sequence
// dense in [0, 1]: for t ∈ [0, 1] and e > 0 take n with n·e > 1, and m the integer part of
// t·(n + 1).
var DenseSequenceInUnitInterval = denseSequenceInUnitIntervalThm{family.Add(registry.ProofEntry{
	Name: "DenseSequenceInUnitInterval",
	Key:  "prop_ed5b8ca06f84f695",
	Build: family.Theorem("∃r:(num → real). "+
		"    (∀k:num. &0 ≤ r(k) ∧ r(k) ≤ &1) ∧ "+
		"    (∀t e:real. &0 ≤ t ∧ t ≤ &1 ∧ &0 < e ⇒ ∃k:num. |r(k) - t| < e)",
		func(a *Argument) {
			one := a.TermAs[Real]("&1")
			a.Take(a.TermAs[Fun[Nat, Real]]("λk:num. min(&1, &num_pair_fst(k) / &(num_pair_snd(k) + 1))"))
			a.Show(
				"the capped fractions lie in [0, 1] and come within every e > 0 of every point of it",
				SplitConj(
					Case(
						"a fraction capped at 1 lies in [0, 1]",
						Derive(func(b *Argument) {
							b.FixAs[Nat]()
							b.Show(
								"the cap is the smaller of 1 and a nonnegative fraction",
								ByArith(
									real_sup_inf.RealMinDef.At(
										one,
										b.TermAs[Real]("&num_pair_fst(k) / &(num_pair_snd(k) + 1)"))),
							)
						}),
					),
					Case(
						"the fractions m/(n + 1) come within e of t once n·e > 1",
						Derive(func(b *Argument) {
							t := b.FixAs[Real]()
							e := b.FixAs[Real]()
							bounds := b.Assume()
							n, large := b.ObtainAs[Nat](
								"take n with n·e > 1",
								"∃n:num. &1 < &n * e",
								By(bounds, real_archimedean.Archimedean.At(e, one)),
							)
							scaled := b.Have(
								"t·(n + 1) lies in [0, n + 2), and (n + 1)·e > 1",
								"&0 ≤ t * &(n + 1) ∧ t * &(n + 1) < &(n + 2) ∧ &1 < &(n + 1) * e",
								ByArith(large, bounds),
							)
							m, floor := b.ObtainAs[Nat](
								"take m the integer part of t·(n + 1)",
								"∃m:num. m < n + 2 ∧ &m ≤ t * &(n + 1) ∧ t * &(n + 1) < &m + &1",
								By(
									scaled,
									real_archimedean.NaturalFloor.At(b.TermAs[Nat]("n + 2"), b.TermAs[Real]("t * &(n + 1)"))),
							)
							b.Take(b.TermAs[Nat]("num_pair(m, n)"))
							fraction := b.Have(
								"m/(n + 1) is at most 1 and within e of t",
								"&m / &(n + 1) ≤ &1 ∧ |&m / &(n + 1) - t| < e",
								ByArith(floor, bounds, scaled),
							)
							b.Show(
								"the pair (m, n) indexes the fraction m/(n + 1), which the cap leaves alone",
								ByArith(
									fraction,
									datatype_universe.NumPairProjections.At(m, n),
									real_sup_inf.RealMinDef.At(one, b.TermAs[Real]("&m / &(n + 1)"))),
							)
							_ = t
						}),
					),
				),
			)
		}),
})}
