package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// WireNormEuclidean — a norm on the plane whose distance tables are admissible to a wire family
// is Euclidean in the coordinates of a maximal inscribed ellipse: read in those coordinates the
// norm keeps every property assumed, its unit ball holds the unit disk as a maximal ellipse,
// the disk touches the unit sphere in two independent directions, and the crossing inequality
// of the family, read at eight points far along the two contact directions, forces the norm to
// take the Euclidean length on every combination of the two contacts.
var WireNormEuclidean = wireNormEuclideanThm{family.Add(registry.ProofEntry{
	Name: "WireNormEuclidean",
	Key:  "prop_f1b2c9672baa65cd",
	Build: family.Sections(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀N:(real → real → real). ∀a b c d x y:real.",
		Hypotheses: []string{
			"wire_family(W)",
			"∀n:num. ∀f:(num → prod(real, real)). " +
				"    W(n, λi:num. λj:num. N(fst(f(i)) - fst(f(j)), snd(f(i)) - snd(f(j))))",
			"∀p q:real. &0 ≤ N(p, q)",
			"∀p q u v:real. N(p + u, q + v) ≤ N(p, q) + N(u, v)",
			"∀p q t:real. N(t * p, t * q) = |t| * N(p, q)",
			"N(&1, &0) = &1",
			"N(&0, &1) = &1",
			"∀p q:real. N(p, q) = &0 ⇒ p = &0 ∧ q = &0",
			"&0 < a * d - b * c",
			"∀u v:real. u ^ 2 + v ^ 2 ≤ &1 ⇒ N(a * u + b * v, c * u + d * v) ≤ &1",
			"∀e f g h:real. " +
				"    (∀u v:real. u ^ 2 + v ^ 2 ≤ &1 ⇒ N(e * u + f * v, g * u + h * v) ≤ &1) ⇒ " +
				"    e * h - f * g ≤ a * d - b * c",
		},
		Conclusion: "N(a * x + b * y, c * x + d * y) ^ 2 = x ^ 2 + y ^ 2",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// Eight points of a space whose finite tables are admissible satisfy the crossing
			// inequality of the wire family with weights t, u and shift s.
			eightPointCrossingTable := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). " +
					"∀D:(A → A → real). " +
					"∀x y z w a b c e:A. " +
					"∀t u s:real.",
				Hypotheses: []string{
					"wire_family(W)",
					"∀n:num. ∀f:(num → A). W(n, λi:num. λj:num. D(f(i), f(j)))",
					"&0 < t",
					"&0 < u",
					"|s| < t ^ 2 + u ^ 2",
				},
				Conclusion: "t * D(x, z) + u * D(y, w) ≤ " +
					"max(t * (D(x, a) + D(z, b)) + u * (D(y, a) + D(w, b)) + real_sqrt(t ^ 2 + u ^ 2 + s) * D(a, b), " +
					"    t * (D(x, c) + D(z, e)) + u * (D(w, c) + D(y, e)) + real_sqrt(t ^ 2 + u ^ 2 - s) * D(c, e))",
			},
				func(
					arg *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					D *Arrow2[A, A, Real],
					wire, admissible Fact,
					x, y, z, w, a, b, c, e *Expr[A],
					t, u, s *Expr[Real],
					tPositive, uPositive, shift Fact,
				) {
					f, listing := arg.ObtainAs[Fun[Nat, A]](
						"list the eight points as f(0), …, f(7)",
						"∃f:(num → A). "+
							"    f(0) = x ∧ f(1) = y ∧ f(2) = z ∧ f(3) = w ∧ f(4) = a ∧ f(5) = b ∧ f(6) = c ∧ f(7) = e",
						Witness(arg.TermAs[Fun[Nat, A]](
							"λi:num. "+
								"    COND(i = 0, "+
								"        x, "+
								"        COND(i = 1, "+
								"            y, "+
								"            COND(i = 2, z, COND(i = 3, w, COND(i = 4, a, COND(i = 5, b, COND(i = 6, c, e)))))))")),
						ByArith(),
					)
					table := arg.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. D(f(i), f(j))")
					admissibleTable := arg.Have(
						"their table is admissible",
						"W(8, λi:num. λj:num. D(f(i), f(j)))",
						By(admissible.At(arg.TermAs[Nat]("8"), f)),
					)
					laws := arg.Conjuncts(
						arg.Unfolded(wire, WireFamilyDef),
						"admissible tables carry the metric and extension laws",
						"the family is closed under approximation")
					crossing := arg.Have(
						"so it obeys the crossing inequality",
						"wire_crossing(8, λi:num. λj:num. D(f(i), f(j)))",
						By(laws[0].At(arg.TermAs[Nat]("8"), table), admissibleTable),
					)
					indices := arg.Have(
						"the indices 0, …, 7 lie below 8",
						"0 < 8 ∧ 1 < 8 ∧ 2 < 8 ∧ 3 < 8 ∧ 4 < 8 ∧ 5 < 8 ∧ 6 < 8 ∧ 7 < 8",
						ByArith(),
					)
					arg.Show(
						"the crossing inequality at the indices 0, …, 7 with weights t, u and shift s",
						By(
							arg.Unfolded(crossing, WireCrossingDef).At(
								arg.TermAs[Nat]("0"),
								arg.TermAs[Nat]("1"),
								arg.TermAs[Nat]("2"),
								arg.TermAs[Nat]("3"),
								arg.TermAs[Nat]("4"),
								arg.TermAs[Nat]("5"),
								arg.TermAs[Nat]("6"),
								arg.TermAs[Nat]("7"),
								t,
								u,
								s),
							tPositive,
							uPositive,
							shift,
							indices,
							listing,
						),
					)
				})
			// Two crossing channels with margins e + (p − A)·a and e + (q − B)·b, one of which is
			// nonnegative at every e > 0, give A ≤ p or B ≤ q.
			crossingLimitDisjunction := ctx.Lemma(Statement{
				Binders: "∀A B a b p q:real.",
				Hypotheses: []string{
					"&0 < a",
					"&0 < b",
					"∀e:real. &0 < e ⇒ &0 ≤ max(e + (p - A) * a, e + (q - B) * b)",
				},
				Conclusion: "A ≤ p ∨ B ≤ q",
			},
				func(arg *Argument, A, B, a, b, p, q *Expr[Real], aPositive, bPositive, margins Fact) {
					contrary := arg.SupposeNot()
					firstGap := arg.Have(
						"A > p, so the first margin (A − p)·a is positive",
						"&0 < (A - p) * a",
						ByArith(contrary, aPositive, real_order_ring.MulPos.At(arg.TermAs[Real]("A - p"), a)),
					)
					secondGap := arg.Have(
						"and B > q, so the second (B − q)·b is too",
						"&0 < (B - q) * b",
						ByArith(contrary, bPositive, real_order_ring.MulPos.At(arg.TermAs[Real]("B - q"), b)),
					)
					e := arg.TermAs[Real]("min((A - p) * a, (B - q) * b) / &2")
					slack := arg.Have(
						"e, half the smaller margin, is positive and below both margins",
						"&0 < min((A - p) * a, (B - q) * b) / &2 ∧ "+
							"min((A - p) * a, (B - q) * b) / &2 < (A - p) * a ∧ "+
							"min((A - p) * a, (B - q) * b) / &2 < (B - q) * b",
						ByArith(
							firstGap,
							secondGap,
							real_sup_inf.RealMinDef.At(arg.TermAs[Real]("(A - p) * a"), arg.TermAs[Real]("(B - q) * b"))),
					)
					arg.Show(
						"at that e both channels are negative, against the hypothesis",
						ByArith(
							margins.At(e),
							slack,
							real_sup_inf.RealMaxDef.At(
								arg.TermAs[Real]("min((A - p) * a, (B - q) * b) / &2 + (p - A) * a"),
								arg.TermAs[Real]("min((A - p) * a, (B - q) * b) / &2 + (q - B) * b"))),
					)
				})
			// Crossing savings: if every split σ of t² + u² lets A or B through as the length of a
			// channel, then A² + B² ≤ 2(t² + u²).
			shiftedSavings := ctx.Lemma(Statement{
				Binders: "∀t u A B:real.",
				Hypotheses: []string{
					"&0 < A",
					"&0 < B",
					"A ≤ t + u",
					"B ≤ t + u",
					"∀s:real. " +
						"    |s| < t ^ 2 + u ^ 2 ⇒ A ≤ real_sqrt(t ^ 2 + u ^ 2 + s) ∨ B ≤ real_sqrt(t ^ 2 + u ^ 2 - s)",
				},
				Conclusion: "A ^ 2 + B ^ 2 ≤ &2 * (t ^ 2 + u ^ 2)",
			},
				func(a *Argument, t, u, A, B *Expr[Real], aPositive, bPositive, aBelow, bBelow, channels Fact) {
					excess := a.SupposeNot()
					σ, σDef := a.LetAs[Real]("σ", "(A ^ 2 - B ^ 2) / &2")
					inRange := a.Have(
						"the split σ = (A² − B²)/2 lies strictly between "+
							"−(t² + u²) and t² + u², A and B being at most t + u",
						"-(t ^ 2 + u ^ 2) < σ ∧ σ < t ^ 2 + u ^ 2",
						ByArith(
							σDef,
							aPositive,
							bPositive,
							aBelow,
							bBelow,
							real_pow.PowMonoBase.At(A, a.TermAs[Real]("t + u"), a.TermAs[Nat]("2")),
							real_pow.PowMonoBase.At(B, a.TermAs[Real]("t + u"), a.TermAs[Nat]("2")),
							real_pow.PowTwoNonneg.At(a.TermAs[Real]("t - u"))),
					)
					admissibleSplit := a.Have(
						"so |σ| < t² + u²",
						"|σ| < t ^ 2 + u ^ 2",
						ByArith(inRange, real_sgn_abs.RealAbsDef.At(σ)),
					)
					firstFails := a.Have(
						"A² + B² > 2(t² + u²) puts t² + u² + σ below A², so A is longer than its channel",
						"¬(A ≤ real_sqrt(t ^ 2 + u ^ 2 + σ))",
						ByArith(
							σDef,
							aPositive,
							inRange,
							excess,
							real_sqrt.SqrtPowTwo.At(a.TermAs[Real]("t ^ 2 + u ^ 2 + σ")),
							real_pow.PowMonoBase.At(A, a.TermAs[Real]("real_sqrt(t ^ 2 + u ^ 2 + σ)"), a.TermAs[Nat]("2"))),
					)
					secondFails := a.Have(
						"and t² + u² − σ below B², so B is longer than its channel",
						"¬(B ≤ real_sqrt(t ^ 2 + u ^ 2 - σ))",
						ByArith(
							σDef,
							bPositive,
							inRange,
							excess,
							real_sqrt.SqrtPowTwo.At(a.TermAs[Real]("t ^ 2 + u ^ 2 - σ")),
							real_pow.PowMonoBase.At(B, a.TermAs[Real]("real_sqrt(t ^ 2 + u ^ 2 - σ)"), a.TermAs[Nat]("2"))),
					)
					a.Show(
						"then neither channel admits the split σ, against the hypothesis",
						By(firstFails, secondFails, admissibleSplit, channels.At(σ)),
					)
				})
			// A seminorm with the crossing savings at the Euclidean lengths x and y of two vectors,
			// a ≤ x and b ≤ y, takes exactly those lengths.
			normFromSquaredSavings := ctx.Lemma(Statement{
				Binders: "∀x y a b A B:real.",
				Hypotheses: []string{
					"&0 < x",
					"&0 < y",
					"a ≤ x",
					"b ≤ y",
					"&0 ≤ A",
					"&0 ≤ B",
					"x ^ 2 ≤ A * a",
					"y ^ 2 ≤ B * b",
					"A ^ 2 + B ^ 2 ≤ x ^ 2 + y ^ 2",
				},
				Conclusion: "a = x ∧ b = y",
			},
				func(
					arg *Argument,
					x, y, a, b, A, B *Expr[Real],
					xPositive, yPositive, aAtMostX, bAtMostY, firstNonneg, secondNonneg, firstSaving, secondSaving, savings Fact,
				) {
					xAtMostA := arg.Have(
						"x ≤ A, since x² ≤ A·a ≤ A·x",
						"x ≤ A",
						ByArith(
							firstSaving,
							aAtMostX,
							firstNonneg,
							xPositive,
							real_order_ring.LessEqMulLeft.At(A, a, x),
							real_order_ring.LessEqMulRightEq.At(x, A, x)),
					)
					yAtMostB := arg.Have(
						"y ≤ B, since y² ≤ B·b ≤ B·y",
						"y ≤ B",
						ByArith(
							secondSaving,
							bAtMostY,
							secondNonneg,
							yPositive,
							real_order_ring.LessEqMulLeft.At(B, b, y),
							real_order_ring.LessEqMulRightEq.At(y, B, y)),
					)
					aIsX := arg.Have(
						"so A = x: A² ≤ x² + y² − B² ≤ x²",
						"A = x",
						ByArith(
							savings,
							xAtMostA,
							yAtMostB,
							xPositive,
							yPositive,
							real_pow.PowMonoBase.At(y, B, arg.TermAs[Nat]("2")),
							real_pow.PowMonoBaseStrict.At(x, A, arg.TermAs[Nat]("2"))),
					)
					bIsY := arg.Have(
						"and B = y: B² ≤ x² + y² − A² ≤ y²",
						"B = y",
						ByArith(
							savings,
							xAtMostA,
							yAtMostB,
							xPositive,
							yPositive,
							real_pow.PowMonoBase.At(x, A, arg.TermAs[Nat]("2")),
							real_pow.PowMonoBaseStrict.At(y, B, arg.TermAs[Nat]("2"))),
					)
					arg.Show(
						"then x² ≤ x·a and y² ≤ y·b force a = x and b = y",
						ByArith(
							firstSaving,
							secondSaving,
							aIsX,
							bIsY,
							aAtMostX,
							bAtMostY,
							xPositive,
							yPositive,
							real_order_ring.LessEqMulRightEq.At(x, a, x),
							real_order_ring.LessEqMulRightEq.At(y, b, y)),
					)
				})
			// Far along two unit directions (x, y) and (u, v), the outer legs of the crossing from
			// R·(x, y) and R·(u, v) to their weighted midpoint (t·(x, y) + r·(u, v))/2, weighted by
			// 2t and 2r, come within e of 2R(t + r) less the squared length of t·(x, y) + r·(u, v).
			weightedCrossingOuterLegs := ctx.Lemma(Statement{
				Binders: "∀N:(real → real → real). ∀x y u v t r e:real.",
				Hypotheses: []string{
					"∀a b:real. N(a, b) ≤ real_sqrt(a ^ 2 + b ^ 2)",
					"x ^ 2 + y ^ 2 = &1",
					"u ^ 2 + v ^ 2 = &1",
					"&0 < t",
					"&0 < r",
					"&0 < e",
				},
				Conclusion: "∃M:real. ∀R:real. " +
					"    M ≤ R ⇒ " +
					"    &2 * t * N(R * x - (t * x + r * u) / &2, R * y - (t * y + r * v) / &2) + " +
					"    &2 * r * N(R * u - (t * x + r * u) / &2, R * v - (t * y + r * v) / &2) ≤ " +
					"    &2 * R * (t + r) - ((t * x + r * u) ^ 2 + (t * y + r * v) ^ 2) + e",
			},
				func(
					arg *Argument,
					N *Arrow2[Real, Real, Real],
					x, y, u, v, t, r, e *Expr[Real],
					belowEuclid, firstUnit, secondUnit, tPositive, rPositive, ePositive Fact,
				) {
					p, pDef := arg.LetAs[Real]("p", "(t * x + r * u) / &2")
					q, qDef := arg.LetAs[Real]("q", "(t * y + r * v) / &2")
					k, kDef := arg.LetAs[Real]("k", "e / (&2 * (t + r))")
					slack := arg.Have(
						"k = e/(2(t + r)) is positive, and 2(t + r)·k = e",
						"&0 < k ∧ &2 * (t + r) * k = e",
						ByArith(kDef, ePositive, rPositive, tPositive),
					)
					m, firstFar := arg.ObtainAs[Real](
						"far along (x, y), the distance to (p, q) is within k of R − (x·p + y·q)",
						"∃m:real. ∀R:real. m ≤ R ⇒ real_sqrt((R * x - p) ^ 2 + (R * y - q) ^ 2) ≤ R - (x * p + y * q) + k",
						By(firstUnit, slack, FarPointDistance.At(x, y, p, q, k)),
					)
					n, secondFar := arg.ObtainAs[Real](
						"and far along (u, v), within k of R − (u·p + v·q)",
						"∃n:real. ∀R:real. n ≤ R ⇒ real_sqrt((R * u - p) ^ 2 + (R * v - q) ^ 2) ≤ R - (u * p + v * q) + k",
						By(secondUnit, slack, FarPointDistance.At(u, v, p, q, k)),
					)
					arg.Take(arg.TermAs[Real]("max(m, n)"))
					R := arg.FixAs[Real]("R")
					beyond := arg.Assume()
					past := arg.Have(
						"R is past both m and n",
						"m ≤ R ∧ n ≤ R",
						ByArith(beyond, real_sup_inf.RealMaxDef.At(m, n)),
					)
					firstLeg := arg.Have(
						"N is below the Euclidean length, so the first leg is within k of R − (x·p + y·q)",
						"N(R * x - p, R * y - q) ≤ R - (x * p + y * q) + k",
						ByArith(
							belowEuclid.At(arg.TermAs[Real]("R * x - p"), arg.TermAs[Real]("R * y - q")),
							firstFar.At(R),
							past),
					)
					secondLeg := arg.Have(
						"and the second within k of R − (u·p + v·q)",
						"N(R * u - p, R * v - q) ≤ R - (u * p + v * q) + k",
						ByArith(
							belowEuclid.At(arg.TermAs[Real]("R * u - p"), arg.TermAs[Real]("R * v - q")),
							secondFar.At(R),
							past),
					)
					weighted := arg.Have(
						"weighted by 2t and 2r",
						"&2 * t * N(R * x - p, R * y - q) + &2 * r * N(R * u - p, R * v - q) ≤ "+
							"&2 * R * (t + r) - &2 * (t * (x * p + y * q) + r * (u * p + v * q)) + &2 * (t + r) * k",
						ByArith(secondLeg, firstLeg, rPositive, tPositive),
					)
					pairing := arg.Have(
						"2(t(x·p + y·q) + r(u·p + v·q)) is the squared length of t·(x, y) + r·(u, v)",
						"&2 * (t * (x * p + y * q) + r * (u * p + v * q)) = (t * x + r * u) ^ 2 + (t * y + r * v) ^ 2",
						ByArith(pDef, qDef),
					)
					arg.Show(
						"and 2(t + r)·k = e",
						ByArith(pDef, qDef, pairing, weighted, slack),
					)
				})
			// The crossing inequality of the family, read at the eight points ±R·(x, y), ±R·(u, v),
			// ±(p, q)/2 and ±(j, k)/2 of the plane under the distance N of two contacts (x, y) and
			// (u, v), its legs paired by the evenness of N.
			crossingForTwoDirections := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). " +
					"∀N:(real → real → real). " +
					"∀x y u v p q j k t r s R:real.",
				Hypotheses: []string{
					"wire_family(W)",
					"∀n:num. ∀f:(num → prod(real, real)). " +
						"    W(n, λi:num. λj:num. N(fst(f(i)) - fst(f(j)), snd(f(i)) - snd(f(j))))",
					"∀a b c:real. N(c * a, c * b) = |c| * N(a, b)",
					"N(x, y) = &1",
					"N(u, v) = &1",
					"&0 < t",
					"&0 < r",
					"|s| < t ^ 2 + r ^ 2",
					"&0 ≤ R",
				},
				Conclusion: "&2 * R * (t + r) ≤ " +
					"max(&2 * t * N(R * x - p / &2, R * y - q / &2) + " +
					"    &2 * r * N(R * u - p / &2, R * v - q / &2) + " +
					"    real_sqrt(t ^ 2 + r ^ 2 + s) * N(p, q), " +
					"    &2 * t * N(R * x - j / &2, R * y - k / &2) + " +
					"    &2 * r * N(-R * u - j / &2, -R * v - k / &2) + " +
					"    real_sqrt(t ^ 2 + r ^ 2 - s) * N(j, k))",
			},
				func(
					arg *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					N *Arrow2[Real, Real, Real],
					x, y, u, v, p, q, j, k, t, r, s, R *Expr[Real],
					wire, tables, homogeneous, firstContact, secondContact, tPositive, rPositive, shift, radius Fact,
				) {
					point := func(text string) *Expr[Prod[Real, Real]] { return arg.TermAs[Prod[Real, Real]](text) }
					minusOne := arg.TermAs[Real]("-&1")
					crossing := arg.Have(
						"the crossing inequality at the eight points, read in coordinates",
						"t * N(R * x - -R * x, R * y - -R * y) + r * N(R * u - -R * u, R * v - -R * v) ≤ "+
							"max(t * (N(R * x - p / &2, R * y - q / &2) + N(-R * x - -p / &2, -R * y - -q / &2)) + "+
							"    r * (N(R * u - p / &2, R * v - q / &2) + N(-R * u - -p / &2, -R * v - -q / &2)) + "+
							"    real_sqrt(t ^ 2 + r ^ 2 + s) * N(p / &2 - -p / &2, q / &2 - -q / &2), "+
							"    t * (N(R * x - j / &2, R * y - k / &2) + N(-R * x - -j / &2, -R * y - -k / &2)) + "+
							"    r * (N(-R * u - j / &2, -R * v - k / &2) + N(R * u - -j / &2, R * v - -k / &2)) + "+
							"    real_sqrt(t ^ 2 + r ^ 2 - s) * N(j / &2 - -j / &2, k / &2 - -k / &2))",
						By(
							wire,
							tables,
							shift,
							rPositive,
							tPositive,
							At(
								ctx.AtTypeVars(eightPointCrossingTable, TypeBinder.BindA[Prod[Real, Real]]()),
								W,
								arg.TermAs[Fun2[Prod[Real, Real], Prod[Real, Real], Real]](
									"λa:prod(real, real). λb:prod(real, real). N(fst(a) - fst(b), snd(a) - snd(b))"),
								point("(R * x, R * y)"),
								point("(R * u, R * v)"),
								point("(-R * x, -R * y)"),
								point("(-R * u, -R * v)"),
								point("(p / &2, q / &2)"),
								point("(-p / &2, -q / &2)"),
								point("(j / &2, k / &2)"),
								point("(-j / &2, -k / &2)"),
								t,
								r,
								s),
							pairs.Fst.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Real]()),
							pairs.Snd.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Real]()),
						),
					)
					firstDiameter := arg.Have(
						"N(2R·(x, y)) = 2R, (x, y) being a contact",
						"N(R * x - -R * x, R * y - -R * y) = &2 * R",
						ByArith(homogeneous.At(x, y, arg.TermAs[Real]("&2 * R")), firstContact, radius),
					)
					secondDiameter := arg.Have(
						"and N(2R·(u, v)) = 2R",
						"N(R * u - -R * u, R * v - -R * v) = &2 * R",
						ByArith(homogeneous.At(u, v, arg.TermAs[Real]("&2 * R")), secondContact, radius),
					)
					firstChord := arg.Have(
						"the chord from −(p, q)/2 to (p, q)/2 is (p, q)",
						"N(p / &2 - -p / &2, q / &2 - -q / &2) = N(p, q)",
						ByArith(),
					)
					secondChord := arg.Have(
						"and the chord from −(j, k)/2 to (j, k)/2 is (j, k)",
						"N(j / &2 - -j / &2, k / &2 - -k / &2) = N(j, k)",
						ByArith(),
					)
					evenXP := arg.Have(
						"N is even, so each leg from a mirrored point has the length of its mirror: −R·(x, y) to −(p, q)/2",
						"N(-R * x - -p / &2, -R * y - -q / &2) = N(R * x - p / &2, R * y - q / &2)",
						ByArith(
							homogeneous.At(arg.TermAs[Real]("R * x - p / &2"), arg.TermAs[Real]("R * y - q / &2"), minusOne)),
					)
					evenUP := arg.Have(
						"likewise from −R·(u, v) to −(p, q)/2",
						"N(-R * u - -p / &2, -R * v - -q / &2) = N(R * u - p / &2, R * v - q / &2)",
						ByArith(
							homogeneous.At(arg.TermAs[Real]("R * u - p / &2"), arg.TermAs[Real]("R * v - q / &2"), minusOne)),
					)
					evenXJ := arg.Have(
						"from −R·(x, y) to −(j, k)/2",
						"N(-R * x - -j / &2, -R * y - -k / &2) = N(R * x - j / &2, R * y - k / &2)",
						ByArith(
							homogeneous.At(arg.TermAs[Real]("R * x - j / &2"), arg.TermAs[Real]("R * y - k / &2"), minusOne)),
					)
					evenUJ := arg.Have(
						"and from R·(u, v) to −(j, k)/2",
						"N(R * u - -j / &2, R * v - -k / &2) = N(-R * u - j / &2, -R * v - k / &2)",
						ByArith(
							homogeneous.At(arg.TermAs[Real]("-R * u - j / &2"), arg.TermAs[Real]("-R * v - k / &2"), minusOne)),
					)
					left := arg.Have(
						"the left side is 2R(t + r)",
						"t * N(R * x - -R * x, R * y - -R * y) + r * N(R * u - -R * u, R * v - -R * v) = &2 * R * (t + r)",
						ByArith(secondDiameter, firstDiameter),
					)
					firstChannel := arg.Have(
						"the first channel pairs its legs",
						"t * (N(R * x - p / &2, R * y - q / &2) + N(-R * x - -p / &2, -R * y - -q / &2)) + "+
							"r * (N(R * u - p / &2, R * v - q / &2) + N(-R * u - -p / &2, -R * v - -q / &2)) + "+
							"real_sqrt(t ^ 2 + r ^ 2 + s) * N(p / &2 - -p / &2, q / &2 - -q / &2) = "+
							"&2 * t * N(R * x - p / &2, R * y - q / &2) + "+
							"&2 * r * N(R * u - p / &2, R * v - q / &2) + "+
							"real_sqrt(t ^ 2 + r ^ 2 + s) * N(p, q)",
						ByArith(firstChord, evenUP, evenXP),
					)
					secondChannel := arg.Have(
						"and so does the second",
						"t * (N(R * x - j / &2, R * y - k / &2) + N(-R * x - -j / &2, -R * y - -k / &2)) + "+
							"r * (N(-R * u - j / &2, -R * v - k / &2) + N(R * u - -j / &2, R * v - -k / &2)) + "+
							"real_sqrt(t ^ 2 + r ^ 2 - s) * N(j / &2 - -j / &2, k / &2 - -k / &2) = "+
							"&2 * t * N(R * x - j / &2, R * y - k / &2) + "+
							"&2 * r * N(-R * u - j / &2, -R * v - k / &2) + "+
							"real_sqrt(t ^ 2 + r ^ 2 - s) * N(j, k)",
						evenUJ.Rw(),
						ByArith(secondChord, evenXJ),
					)
					arg.Show(
						"so the crossing inequality reads as claimed",
						By(secondChannel, firstChannel, left, crossing),
					)
				})
			// With two independent contacts (x, y) and (u, v), N takes the Euclidean length on the
			// two channels t·(x, y) ± r·(u, v): the contacts bound the ratios A, B of their squared
			// lengths to their norms by t + r, the crossing inequality far along the contacts lets
			// A or B through every split of t² + r², and the crossing savings then force both norms
			// to the lengths.
			normOnSignedChannels := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). ∀N:(real → real → real). ∀x y u v t r:real.",
				Hypotheses: []string{
					"wire_family(W)",
					"∀n:num. ∀f:(num → prod(real, real)). " +
						"    W(n, λi:num. λj:num. N(fst(f(i)) - fst(f(j)), snd(f(i)) - snd(f(j))))",
					"∀a b:real. &0 ≤ N(a, b) ∧ N(a, b) ≤ real_sqrt(a ^ 2 + b ^ 2)",
					"∀a b:real. N(a, b) = &0 ⇒ a = &0 ∧ b = &0",
					"∀a b c d:real. N(a + c, b + d) ≤ N(a, b) + N(c, d)",
					"∀a b k:real. N(k * a, k * b) = |k| * N(a, b)",
					"x ^ 2 + y ^ 2 = &1",
					"N(x, y) = &1",
					"u ^ 2 + v ^ 2 = &1",
					"N(u, v) = &1",
					"x * v - y * u ≠ &0",
					"&0 < t",
					"&0 < r",
				},
				Conclusion: "N(t * x + r * u, t * y + r * v) = " +
					"real_sqrt((t * x + r * u) ^ 2 + (t * y + r * v) ^ 2) ∧ " +
					"N(t * x - r * u, t * y - r * v) = real_sqrt((t * x - r * u) ^ 2 + (t * y - r * v) ^ 2)",
			},
				func(
					arg *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					N *Arrow2[Real, Real, Real],
					x, y, u, v, t, r *Expr[Real],
					wire, tables, between, definite, subadditive, homogeneous Fact,
					firstUnit, firstContact, secondUnit, secondContact, independent, tPositive, rPositive Fact,
				) {
					p, pDef := arg.LetAs[Real]("p", "t * x + r * u")
					q, qDef := arg.LetAs[Real]("q", "t * y + r * v")
					j, jDef := arg.LetAs[Real]("j", "t * x - r * u")
					k, kDef := arg.LetAs[Real]("k", "t * y - r * v")
					zero := arg.TermAs[Real]("&0")
					minusU := arg.TermAs[Real]("-u")
					minusV := arg.TermAs[Real]("-v")
					cross := arg.Have(
						"both channels have cross product t(x·v − y·u) with (u, v)",
						"p * v - q * u = t * (x * v - y * u) ∧ j * v - k * u = t * (x * v - y * u)",
						ByArith(jDef, kDef, pDef, qDef),
					)
					nonzero := arg.Have(
						"so neither channel is the zero vector",
						"(p ≠ &0 ∨ q ≠ &0) ∧ (j ≠ &0 ∨ k ≠ &0)",
						Derive(func(b *Argument) {
							scaled := b.Have(
								"t(x·v − y·u) is not zero",
								"t * (x * v - y * u) ≠ &0",
								ByArith(independent, tPositive),
							)
							crossNonzero := b.Have(
								"so neither cross product is zero",
								"p * v - q * u ≠ &0 ∧ j * v - k * u ≠ &0",
								By(scaled, cross),
							)
							b.Show(
								"the zero vector has cross product zero",
								SplitConj(
									Case(
										"(p, q) is not zero",
										Derive(func(c *Argument) {
											vanishing := c.SupposeNot()
											origin := c.Have(
												"else p = q = 0",
												"p = &0 ∧ q = &0",
												By(vanishing),
											)
											c.Show(
												"and its cross product would vanish",
												ByArith(crossNonzero, origin),
											)
										}),
									),
									Case(
										"(j, k) is not zero",
										Derive(func(c *Argument) {
											vanishing := c.SupposeNot()
											origin := c.Have(
												"else j = k = 0",
												"j = &0 ∧ k = &0",
												By(vanishing),
											)
											c.Show(
												"and its cross product would vanish",
												ByArith(crossNonzero, origin),
											)
										}),
									),
								),
							)
						}),
					)
					sumNorm := arg.TermAs[Real]("N(p, q)")
					differenceNorm := arg.TermAs[Real]("N(j, k)")
					sumNonzero := arg.Have(
						"N(p, q) ≠ 0, N vanishing only at the origin",
						"N(p, q) ≠ &0",
						By(definite.At(p, q), nonzero),
					)
					sumPositive := arg.Have(
						"so 0 < N(p, q) ≤ |(p, q)|",
						"&0 < N(p, q) ∧ N(p, q) ≤ real_sqrt(p ^ 2 + q ^ 2)",
						By(
							between.At(p, q),
							sumNonzero,
							real_order_ring.NotLessEq.At(zero, sumNorm),
							real_construction.LessEqAntisym.At(zero, sumNorm)),
					)
					differenceNonzero := arg.Have(
						"likewise N(j, k) ≠ 0",
						"N(j, k) ≠ &0",
						By(definite.At(j, k), nonzero),
					)
					differencePositive := arg.Have(
						"so 0 < N(j, k) ≤ |(j, k)|",
						"&0 < N(j, k) ∧ N(j, k) ≤ real_sqrt(j ^ 2 + k ^ 2)",
						By(
							between.At(j, k),
							differenceNonzero,
							real_order_ring.NotLessEq.At(zero, differenceNorm),
							real_construction.LessEqAntisym.At(zero, differenceNorm)),
					)
					A, aDef := arg.LetAs[Real]("A", "(p ^ 2 + q ^ 2) / N(p, q)")
					B, bDef := arg.LetAs[Real]("B", "(j ^ 2 + k ^ 2) / N(j, k)")
					opposite := arg.Have(
						"−(u, v) is a unit contact too",
						"(-u) ^ 2 + (-v) ^ 2 = &1 ∧ N(-u, -v) = &1",
						ByArith(homogeneous.At(u, v, arg.TermAs[Real]("-&1")), secondUnit, secondContact),
					)
					support := arg.Have(
						"the contacts support N, so (t + r)·N bounds the "+
							"pairings of t·(x, y) and r·(±u, ±v) with each channel",
						"t * (x * p + y * q) + r * (u * p + v * q) ≤ (t + r) * N(p, q) ∧ "+
							"t * (x * j + y * k) + r * (-u * j + -v * k) ≤ (t + r) * N(j, k)",
						Derive(func(b *Argument) {
							xSum := b.Have(
								"x·p + y·q ≤ N(p, q), (x, y) being a contact",
								"x * p + y * q ≤ N(p, q)",
								By(subadditive, homogeneous, between, firstUnit, firstContact, ContactSupport.At(N, x, y, p, q)),
							)
							uSum := b.Have(
								"u·p + v·q ≤ N(p, q), (u, v) being one",
								"u * p + v * q ≤ N(p, q)",
								By(subadditive, homogeneous, between, secondUnit, secondContact, ContactSupport.At(N, u, v, p, q)),
							)
							xDifference := b.Have(
								"x·j + y·k ≤ N(j, k)",
								"x * j + y * k ≤ N(j, k)",
								By(subadditive, homogeneous, between, firstUnit, firstContact, ContactSupport.At(N, x, y, j, k)),
							)
							uDifference := b.Have(
								"−u·j − v·k ≤ N(j, k), −(u, v) being one",
								"-u * j + -v * k ≤ N(j, k)",
								By(subadditive, homogeneous, between, opposite, ContactSupport.At(N, minusU, minusV, j, k)),
							)
							b.Show(
								"weighted by t and r",
								ByArith(uSum, xDifference, xSum, uDifference, rPositive, tPositive),
							)
						}),
					)
					pairings := arg.Have(
						"the pairings are the squared lengths of the channels",
						"t * (x * p + y * q) + r * (u * p + v * q) = p ^ 2 + q ^ 2 ∧ "+
							"t * (x * j + y * k) + r * (-u * j + -v * k) = j ^ 2 + k ^ 2",
						ByArith(jDef, kDef, pDef, qDef),
					)
					savings := arg.Have(
						"so each squared length is at most t + r times its norm",
						"p ^ 2 + q ^ 2 ≤ (t + r) * N(p, q) ∧ j ^ 2 + k ^ 2 ≤ (t + r) * N(j, k)",
						ByArith(pairings, support),
					)
					ratios := arg.Have(
						"so the ratios A = (p² + q²)/N(p, q) and B = (j² + k²)/N(j, k) are positive and at most t + r",
						"&0 < A ∧ "+
							"&0 < B ∧ "+
							"A ≤ t + r ∧ "+
							"B ≤ t + r ∧ "+
							"A * N(p, q) = p ^ 2 + q ^ 2 ∧ "+
							"B * N(j, k) = j ^ 2 + k ^ 2",
						ByArith(aDef, bDef, savings, differencePositive, sumPositive, nonzero),
					)
					channels := arg.Have(
						"every split s of t² + r² lets A or B through as the length of a channel",
						Statement{
							Binders: "∀s:real.",
							Hypotheses: []string{
								"|s| < t ^ 2 + r ^ 2",
							},
							Conclusion: "A ≤ real_sqrt(t ^ 2 + r ^ 2 + s) ∨ B ≤ real_sqrt(t ^ 2 + r ^ 2 - s)",
						},
						Derive(func(b *Argument) {
							s := b.FixAs[Real]("s")
							shift := b.Assume()
							margins := b.Have(
								"at every e > 0 one of the two channel margins is nonnegative",
								Statement{
									Binders: "∀e:real.",
									Hypotheses: []string{
										"&0 < e",
									},
									Conclusion: "&0 ≤ " +
										"max(e + (real_sqrt(t ^ 2 + r ^ 2 + s) - A) * N(p, q), " +
										"    e + (real_sqrt(t ^ 2 + r ^ 2 - s) - B) * N(j, k))",
								},
								Derive(func(c *Argument) {
									e := c.FixAs[Real]("e")
									ePositive := c.Assume()
									belowEuclid := c.Have(
										"N is below the Euclidean length",
										"∀a b:real. N(a, b) ≤ real_sqrt(a ^ 2 + b ^ 2)",
										By(between),
									)
									firstRadius, firstFar := c.ObtainAs[Real](
										"far along the contacts, the outer legs of the sum channel come within e of their bound",
										"∃M₁:real. ∀R:real. "+
											"    M₁ ≤ R ⇒ "+
											"    &2 * t * N(R * x - (t * x + r * u) / &2, R * y - (t * y + r * v) / &2) + "+
											"    &2 * r * N(R * u - (t * x + r * u) / &2, R * v - (t * y + r * v) / &2) ≤ "+
											"    &2 * R * (t + r) - ((t * x + r * u) ^ 2 + (t * y + r * v) ^ 2) + e",
										By(
											belowEuclid,
											secondUnit,
											firstUnit,
											ePositive,
											rPositive,
											tPositive,
											At(weightedCrossingOuterLegs, N, x, y, u, v, t, r, e),
										),
									)
									secondRadius, secondFar := c.ObtainAs[Real](
										"and so do those of the difference channel, along (x, y) and −(u, v)",
										"∃M₂:real. ∀R:real. "+
											"    M₂ ≤ R ⇒ "+
											"    &2 * t * N(R * x - (t * x + r * -u) / &2, R * y - (t * y + r * -v) / &2) + "+
											"    &2 * r * N(R * -u - (t * x + r * -u) / &2, R * -v - (t * y + r * -v) / &2) ≤ "+
											"    &2 * R * (t + r) - ((t * x + r * -u) ^ 2 + (t * y + r * -v) ^ 2) + e",
										By(
											belowEuclid,
											firstUnit,
											ePositive,
											rPositive,
											tPositive,
											opposite,
											At(weightedCrossingOuterLegs, N, x, y, minusU, minusV, t, r, e),
										),
									)
									L, lDef := c.LetAs[Real]("L", "max(&0, max(M₁, M₂))")
									radius := c.Have(
										"L = max(0, M₁, M₂) is nonnegative and past both",
										"&0 ≤ L ∧ M₁ ≤ L ∧ M₂ ≤ L",
										ByArith(
											lDef,
											real_sup_inf.RealMaxDef.At(zero, c.TermAs[Real]("max(M₁, M₂)")),
											real_sup_inf.RealMaxDef.At(firstRadius, secondRadius)),
									)
									_, sumLegsDef := c.LetAs[Real]("C₁",
										"&2 * t * N(L * x - p / &2, L * y - q / &2) + &2 * r * N(L * u - p / &2, L * v - q / &2)")
									_, differenceLegsDef := c.LetAs[Real]("C₂",
										"&2 * t * N(L * x - j / &2, L * y - k / &2) + &2 * r * N(-L * u - j / &2, -L * v - k / &2)")
									I, iDef := c.LetAs[Real]("I", "&2 * L * (t + r)")
									sumLegs := c.Have(
										"at R = L the legs C₁ of the sum channel are within e of I − (p² + q²)",
										"C₁ ≤ I - (p ^ 2 + q ^ 2) + e",
										ByArith(sumLegsDef, iDef, pDef, qDef, radius, firstFar.At(L)),
									)
									differenceLegs := c.Have(
										"and the legs C₂ of the difference channel within e of I − (j² + k²)",
										"C₂ ≤ I - (j ^ 2 + k ^ 2) + e",
										Derive(func(d *Argument) {
											xLeg := d.Have(
												"(t·x + r·(−u))/2 is j/2, so the leg from L·(x, y) is the one to (j, k)/2",
												"N(L * x - (t * x + r * -u) / &2, L * y - (t * y + r * -v) / &2) = "+
													"N(L * x - j / &2, L * y - k / &2)",
												ByArith(jDef, kDef),
											)
											uLeg := d.Have(
												"and the leg from −L·(u, v) likewise",
												"N(L * -u - (t * x + r * -u) / &2, L * -v - (t * y + r * -v) / &2) = "+
													"N(-L * u - j / &2, -L * v - k / &2)",
												ByArith(jDef, kDef),
											)
											length := d.Have(
												"and j² + k² is the squared length of t·(x, y) − r·(u, v)",
												"j ^ 2 + k ^ 2 = (t * x + r * -u) ^ 2 + (t * y + r * -v) ^ 2",
												ByArith(jDef, kDef),
											)
											d.Show(
												"the difference channel's legs at R = L",
												ByArith(secondFar.At(L), differenceLegsDef, iDef, xLeg, uLeg, length, radius),
											)
										}),
									)
									crossing := c.Have(
										"the crossing inequality at radius L bounds I by one of the two channels",
										"I ≤ max(C₁ + real_sqrt(t ^ 2 + r ^ 2 + s) * N(p, q), C₂ + real_sqrt(t ^ 2 + r ^ 2 - s) * N(j, k))",
										By(
											Normalized,
											wire,
											tables,
											homogeneous,
											sumLegsDef,
											differenceLegsDef,
											iDef,
											secondContact,
											firstContact,
											shift,
											rPositive,
											tPositive,
											radius,
											At(crossingForTwoDirections, W, N, x, y, u, v, p, q, j, k, t, r, s, L)),
									)
									sumChannel := c.TermAs[Real]("C₁ + real_sqrt(t ^ 2 + r ^ 2 + s) * N(p, q)")
									differenceChannel := c.TermAs[Real]("C₂ + real_sqrt(t ^ 2 + r ^ 2 - s) * N(j, k)")
									oneChannel := c.Have(
										"so one of the two channels reaches I",
										"I ≤ C₁ + real_sqrt(t ^ 2 + r ^ 2 + s) * N(p, q) ∨ I ≤ C₂ + real_sqrt(t ^ 2 + r ^ 2 - s) * N(j, k)",
										By(crossing, real_sup_inf.LessEqMax.At(sumChannel, differenceChannel, I)),
									)
									sumMargin := c.TermAs[Real]("e + (real_sqrt(t ^ 2 + r ^ 2 + s) - A) * N(p, q)")
									differenceMargin := c.TermAs[Real]("e + (real_sqrt(t ^ 2 + r ^ 2 - s) - B) * N(j, k)")
									c.Show(
										"the channel that reaches I has a nonnegative margin",
										oneChannel.SplitDisj(
											LeftHolds(
												"through the sum channel",
												Given(func(d *Argument, reaches Fact) {
													margin := d.Have(
														"its margin e + (√(t² + r² + s) − A)·N(p, q) is nonnegative",
														"&0 ≤ e + (real_sqrt(t ^ 2 + r ^ 2 + s) - A) * N(p, q)",
														ByArith(sumLegs, reaches, ratios),
													)
													d.Show(
														"so the larger margin is",
														By(margin, real_sup_inf.LessEqMax.At(sumMargin, differenceMargin, zero)),
													)
												}),
											),
											RightHolds(
												"through the difference channel",
												Given(func(d *Argument, reaches Fact) {
													margin := d.Have(
														"its margin e + (√(t² + r² − s) − B)·N(j, k) is nonnegative",
														"&0 ≤ e + (real_sqrt(t ^ 2 + r ^ 2 - s) - B) * N(j, k)",
														ByArith(differenceLegs, reaches, ratios),
													)
													d.Show(
														"so the larger margin is",
														By(margin, real_sup_inf.LessEqMax.At(sumMargin, differenceMargin, zero)),
													)
												}),
											),
										),
									)
								}),
							)
							b.Show(
								"margins nonnegative at every e > 0 give A ≤ √(t² + r² + s) or B ≤ √(t² + r² − s)",
								By(
									margins,
									differencePositive,
									sumPositive,
									At(
										crossingLimitDisjunction,
										A,
										B,
										sumNorm,
										differenceNorm,
										b.TermAs[Real]("real_sqrt(t ^ 2 + r ^ 2 + s)"),
										b.TermAs[Real]("real_sqrt(t ^ 2 + r ^ 2 - s)")),
								),
							)
						}),
					)
					squares := arg.Have(
						"hence A² + B² ≤ 2(t² + r²), by the crossing savings",
						"A ^ 2 + B ^ 2 ≤ &2 * (t ^ 2 + r ^ 2)",
						By(channels, ratios, At(shiftedSavings, t, r, A, B)),
					)
					expanded := arg.Have(
						"the channels' squared lengths add to 2(t²(x² + y²) + r²(u² + v²))",
						"p ^ 2 + q ^ 2 + (j ^ 2 + k ^ 2) = &2 * (t ^ 2 * (x ^ 2 + y ^ 2) + r ^ 2 * (u ^ 2 + v ^ 2))",
						ByArith(jDef, kDef, pDef, qDef),
					)
					total := arg.Have(
						"which is 2(t² + r²), the contacts being unit vectors",
						"p ^ 2 + q ^ 2 + (j ^ 2 + k ^ 2) = &2 * (t ^ 2 + r ^ 2)",
						ByArith(expanded, secondUnit, firstUnit),
					)
					sumLength := arg.Have(
						"the length of (p, q) is positive and squares back to p² + q²",
						"&0 < real_sqrt(p ^ 2 + q ^ 2) ∧ real_sqrt(p ^ 2 + q ^ 2) ^ 2 = p ^ 2 + q ^ 2",
						ByArith(sumPositive, real_sqrt.SqrtPowTwo.At(arg.TermAs[Real]("p ^ 2 + q ^ 2"))),
					)
					differenceLength := arg.Have(
						"and so is that of (j, k)",
						"&0 < real_sqrt(j ^ 2 + k ^ 2) ∧ real_sqrt(j ^ 2 + k ^ 2) ^ 2 = j ^ 2 + k ^ 2",
						ByArith(differencePositive, real_sqrt.SqrtPowTwo.At(arg.TermAs[Real]("j ^ 2 + k ^ 2"))),
					)
					lengthSquares := arg.Have(
						"so A² + B² is at most the sum of the squared lengths",
						"A ^ 2 + B ^ 2 ≤ real_sqrt(p ^ 2 + q ^ 2) ^ 2 + real_sqrt(j ^ 2 + k ^ 2) ^ 2",
						ByArith(expanded, total, squares, differenceLength, sumLength),
					)
					lengthSavings := arg.Have(
						"and each squared length is its ratio times its norm",
						"&0 ≤ A ∧ "+
							"&0 ≤ B ∧ "+
							"real_sqrt(p ^ 2 + q ^ 2) ^ 2 ≤ A * N(p, q) ∧ "+
							"real_sqrt(j ^ 2 + k ^ 2) ^ 2 ≤ B * N(j, k)",
						ByArith(differenceLength, sumLength, ratios),
					)
					arg.Show(
						"so the crossing savings force N to the Euclidean length on both channels",
						By(
							lengthSquares,
							differenceLength,
							sumLength,
							differencePositive,
							sumPositive,
							lengthSavings,
							At(
								normFromSquaredSavings,
								arg.TermAs[Real]("real_sqrt(p ^ 2 + q ^ 2)"),
								arg.TermAs[Real]("real_sqrt(j ^ 2 + k ^ 2)"),
								sumNorm,
								differenceNorm,
								A,
								B)),
					)
				})
			// Up to sign, a point m·(x, y) + n·(u, v) with m, n ≠ 0 is a channel |m|·(x, y) ± |n|·(u, v),
			// so N, Euclidean on the channels and even, is Euclidean there.
			offTheContactLines := ctx.Lemma(Statement{
				Binders: "∀N:(real → real → real). ∀x y u v m n:real.",
				Hypotheses: []string{
					"∀a b c:real. N(c * a, c * b) = |c| * N(a, b)",
					"∀t r:real. " +
						"    &0 < t ∧ &0 < r ⇒ " +
						"    N(t * x + r * u, t * y + r * v) ^ 2 = (t * x + r * u) ^ 2 + (t * y + r * v) ^ 2 ∧ " +
						"    N(t * x - r * u, t * y - r * v) ^ 2 = (t * x - r * u) ^ 2 + (t * y - r * v) ^ 2",
					"m ≠ &0",
					"n ≠ &0",
				},
				Conclusion: "N(x * m + u * n, y * m + v * n) ^ 2 = (x * m + u * n) ^ 2 + (y * m + v * n) ^ 2",
			},
				func(
					arg *Argument,
					N *Arrow2[Real, Real, Real],
					homogeneous Fact,
					x, y, u, v *Expr[Real],
					channels Fact,
					m, n *Expr[Real],
					mNonzero, nNonzero Fact,
				) {
					sizes := arg.Have(
						"|m| and |n| are positive",
						"&0 < |m| ∧ &0 < |n|",
						ByArith(mNonzero, nNonzero),
					)
					atChannels := arg.Have(
						"so N is Euclidean at the channels |m|·(x, y) ± |n|·(u, v)",
						"N(|m| * x + |n| * u, |m| * y + |n| * v) ^ 2 = "+
							"(|m| * x + |n| * u) ^ 2 + (|m| * y + |n| * v) ^ 2 ∧ "+
							"N(|m| * x - |n| * u, |m| * y - |n| * v) ^ 2 = (|m| * x - |n| * u) ^ 2 + (|m| * y - |n| * v) ^ 2",
						By(channels.At(arg.TermAs[Real]("|m|"), arg.TermAs[Real]("|n|")), sizes),
					)
					even := arg.Have(
						"N is even",
						"N(-(x * m + u * n), -(y * m + v * n)) = N(x * m + u * n, y * m + v * n)",
						ByArith(homogeneous.At(
							arg.TermAs[Real]("x * m + u * n"),
							arg.TermAs[Real]("y * m + v * n"),
							arg.TermAs[Real]("-&1"))),
					)
					arg.Cases(arg.TermAs[Bool]("&0 ≤ m"))
					arg.When(
						"for m ≥ 0",
						func(b *Argument, mNonneg Fact) {
							b.Cases(b.TermAs[Bool]("&0 ≤ n"))
							b.When(
								"and n ≥ 0 the point is the sum channel",
								func(c *Argument, nNonneg Fact) {
									sizesAre := c.Have(
										"|m| = m and |n| = n",
										"|m| = m ∧ |n| = n",
										ByArith(mNonneg, nNonneg),
									)
									c.Show(
										"N is Euclidean there",
										ByArith(even, sizesAre, atChannels),
									)
								})
							b.Otherwise(
								"and n < 0 it is the difference channel",
								func(c *Argument, nNegative Fact) {
									sizesAre := c.Have(
										"|m| = m and |n| = −n",
										"|m| = m ∧ |n| = -n",
										ByArith(nNegative, mNonneg),
									)
									same := c.Have(
										"so |m|·(x, y) − |n|·(u, v) is the point",
										"|m| * x - |n| * u = x * m + u * n ∧ |m| * y - |n| * v = y * m + v * n",
										ByArith(sizesAre),
									)
									c.Show(
										"N is Euclidean there",
										By(atChannels, same),
									)
								})
						})
					arg.Otherwise(
						"for m < 0",
						func(b *Argument, mNegative Fact) {
							b.Cases(b.TermAs[Bool]("&0 ≤ n"))
							b.When(
								"and n ≥ 0 the point is minus the difference channel",
								func(c *Argument, nNonneg Fact) {
									sizesAre := c.Have(
										"|m| = −m and |n| = n",
										"|m| = -m ∧ |n| = n",
										ByArith(mNegative, nNonneg),
									)
									same := c.Have(
										"so |m|·(x, y) − |n|·(u, v) is minus the point",
										"|m| * x - |n| * u = -(x * m + u * n) ∧ |m| * y - |n| * v = -(y * m + v * n)",
										ByArith(sizesAre),
									)
									minus := c.Have(
										"N is Euclidean at minus the point",
										"N(-(x * m + u * n), -(y * m + v * n)) ^ 2 = (-(x * m + u * n)) ^ 2 + (-(y * m + v * n)) ^ 2",
										By(atChannels, same),
									)
									c.Show(
										"and N is even",
										ByArith(even, minus),
									)
								})
							b.Otherwise(
								"and n < 0 it is minus the sum channel",
								func(c *Argument, nNegative Fact) {
									sizesAre := c.Have(
										"|m| = −m and |n| = −n",
										"|m| = -m ∧ |n| = -n",
										ByArith(mNegative, nNegative),
									)
									same := c.Have(
										"so |m|·(x, y) + |n|·(u, v) is minus the point",
										"|m| * x + |n| * u = -(x * m + u * n) ∧ |m| * y + |n| * v = -(y * m + v * n)",
										ByArith(sizesAre),
									)
									minus := c.Have(
										"N is Euclidean at minus the point",
										"N(-(x * m + u * n), -(y * m + v * n)) ^ 2 = (-(x * m + u * n)) ^ 2 + (-(y * m + v * n)) ^ 2",
										By(same, atChannels),
									)
									c.Show(
										"and N is even",
										ByArith(even, minus),
									)
								})
						})
				})
			// N, homogeneous and Euclidean on the channels t·(x, y) ± r·(u, v) of two independent
			// unit contacts, is Euclidean: every vector is m·(x, y) + n·(u, v), on a contact line or
			// off both.
			normOnContactCoordinates := ctx.Lemma(Statement{
				Binders: "∀N:(real → real → real). ∀x y u v a b:real.",
				Hypotheses: []string{
					"∀a b c:real. N(c * a, c * b) = |c| * N(a, b)",
					"x ^ 2 + y ^ 2 = &1",
					"N(x, y) = &1",
					"u ^ 2 + v ^ 2 = &1",
					"N(u, v) = &1",
					"x * v - y * u ≠ &0",
					"∀t r:real. " +
						"    &0 < t ∧ &0 < r ⇒ " +
						"    N(t * x + r * u, t * y + r * v) ^ 2 = (t * x + r * u) ^ 2 + (t * y + r * v) ^ 2 ∧ " +
						"    N(t * x - r * u, t * y - r * v) ^ 2 = (t * x - r * u) ^ 2 + (t * y - r * v) ^ 2",
				},
				Conclusion: "N(a, b) ^ 2 = a ^ 2 + b ^ 2",
			},
				func(
					arg *Argument,
					N *Arrow2[Real, Real, Real],
					x, y, u, v *Expr[Real],
					homogeneous, firstUnit, firstContact, secondUnit, secondContact, independent, channels Fact,
					a, b *Expr[Real],
				) {
					determinant := arg.Have(
						"the contacts have nonzero determinant x·v − u·y",
						"x * v - u * y ≠ &0",
						ByArith(independent),
					)
					m, n, coordinates := arg.Obtain2As[Real, Real](
						"so (a, b) = m·(x, y) + n·(u, v) for some m and n",
						"∃m n:real. x * m + u * n = a ∧ y * m + v * n = b",
						By(determinant, CramerSolution.At(x, u, y, v, a, b)),
					)
					combination := arg.Have(
						"N is Euclidean at m·(x, y) + n·(u, v)",
						"N(x * m + u * n, y * m + v * n) ^ 2 = (x * m + u * n) ^ 2 + (y * m + v * n) ^ 2",
						Derive(func(c *Argument) {
							c.Cases(c.TermAs[Bool]("m = &0"))
							c.When(
								"on the line of (u, v), N(n·(u, v)) = |n| is the length",
								func(d *Argument, mZero Fact) {
									scaled := d.Have(
										"N(n·u, n·v) = |n|, whose square is n²",
										"N(n * u, n * v) ^ 2 = n ^ 2",
										ByArith(homogeneous.At(u, v, n), secondContact),
									)
									length := d.Have(
										"the squared length of n·(u, v) is n²(u² + v²)",
										"(n * u) ^ 2 + (n * v) ^ 2 = n ^ 2 * (u ^ 2 + v ^ 2)",
										ByArith(),
									)
									d.Show(
										"both sides are n²",
										ByArith(mZero, secondUnit, length, scaled),
									)
								})
							c.Otherwise(
								"off that line",
								func(d *Argument, mNonzero Fact) {
									d.Cases(d.TermAs[Bool]("n = &0"))
									d.When(
										"on the line of (x, y), N(m·(x, y)) = |m| is the length",
										func(e *Argument, nZero Fact) {
											scaled := e.Have(
												"N(m·x, m·y) = |m|, whose square is m²",
												"N(m * x, m * y) ^ 2 = m ^ 2",
												ByArith(homogeneous.At(x, y, m), firstContact),
											)
											length := e.Have(
												"the squared length of m·(x, y) is m²(x² + y²)",
												"(m * x) ^ 2 + (m * y) ^ 2 = m ^ 2 * (x ^ 2 + y ^ 2)",
												ByArith(),
											)
											e.Show(
												"both sides are m²",
												ByArith(nZero, firstUnit, length, scaled),
											)
										})
									d.Otherwise(
										"off both lines it is a channel up to sign",
										func(e *Argument, nNonzero Fact) {
											e.Show(
												"N is Euclidean off the contact lines",
												By(homogeneous, channels, mNonzero, nNonzero, At(offTheContactLines, N, x, y, u, v, m, n)),
											)
										})
								})
						}),
					)
					arg.Show(
						"and that point is (a, b)",
						By(Normalized, combination, coordinates),
					)
				})
			// N is Euclidean when its tables are admissible and the unit disk is a maximal ellipse
			// inside its unit ball below the Euclidean length: the disk touches the unit sphere in
			// two independent directions, N takes the length on their channels, and so everywhere.
			euclideanWhenDiskMaximal := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). ∀N:(real → real → real). ∀a b:real.",
				Hypotheses: []string{
					"wire_family(W)",
					"∀n:num. ∀f:(num → prod(real, real)). " +
						"    W(n, λi:num. λj:num. N(fst(f(i)) - fst(f(j)), snd(f(i)) - snd(f(j))))",
					"∀a b:real. N(a, b) = &0 ⇒ a = &0 ∧ b = &0",
					"continuous_map(product_topology(real_topology, real_topology), " +
						"    real_topology, " +
						"    λp:prod(real, real). N(fst(p), snd(p)))",
					"∀x y:real. &0 ≤ N(x, y) ∧ N(x, y) ≤ real_sqrt(x ^ 2 + y ^ 2)",
					"∀x y r:real. N(r * x, r * y) = |r| * N(x, y)",
					"∀a b c d:real. " +
						"    (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(a * x + b * y, c * x + d * y) ≤ &1) ⇒ a * d - b * c ≤ &1",
					"∀x y a b:real. N(x + a, y + b) ≤ N(x, y) + N(a, b)",
				},
				Conclusion: "N(a, b) ^ 2 = a ^ 2 + b ^ 2",
			},
				func(
					arg *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					N *Arrow2[Real, Real, Real],
					wire, tables, definite, continuity, between, homogeneous, maximal, subadditive Fact,
					a, b *Expr[Real],
				) {
					x, y, u, v, contacts := arg.Obtain4As[Real, Real, Real, Real](
						"the unit disk touches the unit sphere of N in two independent directions (x, y) and (u, v)",
						"∃x y u v:real. "+
							"    x ^ 2 + y ^ 2 = &1 ∧ N(x, y) = &1 ∧ u ^ 2 + v ^ 2 = &1 ∧ N(u, v) = &1 ∧ x * v - y * u ≠ &0",
						By(subadditive, maximal, homogeneous, between, continuity, At(TwoIndependentContacts, N)),
					)
					touch := arg.Conjuncts(
						contacts,
						"(x, y) is a unit vector",
						"N(x, y) = 1",
						"(u, v) is a unit vector",
						"N(u, v) = 1",
						"they are independent")
					channels := arg.Have(
						"N is Euclidean on the channels t·(x, y) ± r·(u, v)",
						Statement{
							Binders: "∀t r:real.",
							Hypotheses: []string{
								"&0 < t",
								"&0 < r",
							},
							Conclusion: "N(t * x + r * u, t * y + r * v) ^ 2 = (t * x + r * u) ^ 2 + (t * y + r * v) ^ 2 ∧ " +
								"N(t * x - r * u, t * y - r * v) ^ 2 = (t * x - r * u) ^ 2 + (t * y - r * v) ^ 2",
						},
						Derive(func(c *Argument) {
							t := c.FixAs[Real]("t")
							r := c.FixAs[Real]("r")
							positive := c.Assume()
							lengths := c.Have(
								"N takes the Euclidean length there",
								"N(t * x + r * u, t * y + r * v) = real_sqrt((t * x + r * u) ^ 2 + (t * y + r * v) ^ 2) ∧ "+
									"N(t * x - r * u, t * y - r * v) = real_sqrt((t * x - r * u) ^ 2 + (t * y - r * v) ^ 2)",
								By(
									wire,
									touch[4],
									tables,
									subadditive,
									homogeneous,
									definite,
									between,
									touch[3],
									touch[1],
									touch[2],
									touch[0],
									positive,
									At(normOnSignedChannels, W, N, x, y, u, v, t, r)),
							)
							sum := c.TermAs[Real]("(t * x + r * u) ^ 2 + (t * y + r * v) ^ 2")
							difference := c.TermAs[Real]("(t * x - r * u) ^ 2 + (t * y - r * v) ^ 2")
							sumNonneg := c.Have(
								"the squared lengths are nonnegative: of the sum channel",
								"&0 ≤ (t * x + r * u) ^ 2 + (t * y + r * v) ^ 2",
								ByArith(
									real_pow.PowTwoNonneg.At(c.TermAs[Real]("t * x + r * u")),
									real_pow.PowTwoNonneg.At(c.TermAs[Real]("t * y + r * v"))),
							)
							differenceNonneg := c.Have(
								"and of the difference channel",
								"&0 ≤ (t * x - r * u) ^ 2 + (t * y - r * v) ^ 2",
								ByArith(
									real_pow.PowTwoNonneg.At(c.TermAs[Real]("t * x - r * u")),
									real_pow.PowTwoNonneg.At(c.TermAs[Real]("t * y - r * v"))),
							)
							c.Show(
								"so the squares of N are the squared lengths",
								By(
									sumNonneg,
									differenceNonneg,
									lengths,
									real_sqrt.SqrtPowTwo.At(sum),
									real_sqrt.SqrtPowTwo.At(difference)),
							)
						}),
					)
					arg.Show(
						"so N is Euclidean everywhere, in the coordinates of the two contacts",
						By(homogeneous, channels, contacts, At(normOnContactCoordinates, N, x, y, u, v, a, b)),
					)
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					N *Arrow2[Real, Real, Real],
					wire, tables, nonneg, subadditive, homogeneous, firstUnit, secondUnit, definite Fact,
					a, b, c, d *Expr[Real],
					positive, inside, maximal Fact,
					x, y *Expr[Real],
				) {
					coordinates := arg.Have(
						"in the ellipse's coordinates N is below the Euclidean length, and the unit disk is maximal",
						"(∀x y:real. N(a * x + b * y, c * x + d * y) ≤ real_sqrt(x ^ 2 + y ^ 2)) ∧ "+
							"(∀e f g h:real. "+
							"    (∀x y:real. "+
							"        x ^ 2 + y ^ 2 ≤ &1 ⇒ "+
							"        N(a * (e * x + f * y) + b * (g * x + h * y), "+
							"            c * (e * x + f * y) + d * (g * x + h * y)) ≤ "+
							"        &1) ⇒ "+
							"    e * h - f * g ≤ &1)",
						By(maximal, homogeneous, inside, positive, At(MaximalEllipseCoordinates, N, a, b, c, d)),
					)
					continuity := arg.Have(
						"N is continuous",
						"continuous_map(product_topology(real_topology, real_topology), "+
							"    real_topology, "+
							"    λp:prod(real, real). N(fst(p), snd(p)))",
						By(subadditive, homogeneous, secondUnit, firstUnit, At(SeminormContinuous, N)),
					)
					changedContinuous := arg.Have(
						"and so is N in the ellipse's coordinates",
						"continuous_map(product_topology(real_topology, real_topology), "+
							"    real_topology, "+
							"    λp:prod(real, real). N(a * fst(p) + b * snd(p), c * fst(p) + d * snd(p)))",
						By(continuity, At(LinearChangeContinuous, N, a, b, c, d)),
					)
					changedBetween := arg.Have(
						"there N is nonnegative and below the Euclidean length",
						"∀u v:real. "+
							"    &0 ≤ N(a * u + b * v, c * u + d * v) ∧ "+
							"    N(a * u + b * v, c * u + d * v) ≤ real_sqrt(u ^ 2 + v ^ 2)",
						Derive(func(e *Argument) {
							e.FixAs[Real]("u")
							e.FixAs[Real]("v")
							e.Show(
								"N is nonnegative at the image",
								By(nonneg.At(e.TermAs[Real]("a * u + b * v"), e.TermAs[Real]("c * u + d * v")), coordinates),
							)
						}),
					)
					changedSubadditive := arg.Have(
						"subadditive, the change of coordinates being linear",
						"∀u v j k:real. "+
							"    N(a * (u + j) + b * (v + k), c * (u + j) + d * (v + k)) ≤ "+
							"    N(a * u + b * v, c * u + d * v) + N(a * j + b * k, c * j + d * k)",
						Derive(func(e *Argument) {
							e.FixAs[Real]("u")
							e.FixAs[Real]("v")
							e.FixAs[Real]("j")
							e.FixAs[Real]("k")
							e.Show(
								"N is subadditive at the images",
								ByArith(subadditive.At(
									e.TermAs[Real]("a * u + b * v"),
									e.TermAs[Real]("c * u + d * v"),
									e.TermAs[Real]("a * j + b * k"),
									e.TermAs[Real]("c * j + d * k"))),
							)
						}),
					)
					changedHomogeneous := arg.Have(
						"and homogeneous",
						"∀u v s:real. "+
							"    N(a * (s * u) + b * (s * v), c * (s * u) + d * (s * v)) = "+
							"    |s| * N(a * u + b * v, c * u + d * v)",
						Derive(func(e *Argument) {
							e.FixAs[Real]("u")
							e.FixAs[Real]("v")
							s := e.FixAs[Real]("s")
							e.Show(
								"N is homogeneous at the image",
								ByArith(homogeneous.At(e.TermAs[Real]("a * u + b * v"), e.TermAs[Real]("c * u + d * v"), s)),
							)
						}),
					)
					changedDefinite := arg.Have(
						"and vanishing only at the origin, the change of coordinates being invertible",
						"∀u v:real. N(a * u + b * v, c * u + d * v) = &0 ⇒ u = &0 ∧ v = &0",
						Derive(func(e *Argument) {
							e.FixAs[Real]("u")
							e.FixAs[Real]("v")
							zero := e.Assume()
							image := e.Have(
								"the image of (u, v) is the origin",
								"a * u + b * v = &0 ∧ c * u + d * v = &0",
								By(definite.At(e.TermAs[Real]("a * u + b * v"), e.TermAs[Real]("c * u + d * v")), zero),
							)
							inverse := e.Have(
								"and (a·d − b·c)·(u, v) is the adjugate applied to the image",
								"u * (a * d - b * c) = d * (a * u + b * v) - b * (c * u + d * v) ∧ "+
									"v * (a * d - b * c) = a * (c * u + d * v) - c * (a * u + b * v)",
								ByArith(),
							)
							e.Show(
								"so (u, v) is the origin, a·d − b·c being positive",
								ByArith(positive, image, inverse),
							)
						}),
					)
					changedTables := arg.Have(
						"and its tables are admissible, being N's tables of the transformed points",
						"∀n:num. ∀f:(num → prod(real, real)). "+
							"    W(n, "+
							"        λi:num. λj:num. "+
							"            N(a * (fst(f(i)) - fst(f(j))) + b * (snd(f(i)) - snd(f(j))), "+
							"                c * (fst(f(i)) - fst(f(j))) + d * (snd(f(i)) - snd(f(j)))))",
						Derive(func(e *Argument) {
							n := e.FixAs[Nat]("n")
							e.FixAs[Fun[Nat, Prod[Real, Real]]]("f")
							H, hDef := e.LetAs[Fun[Nat, Prod[Real, Real]]](
								"H", "λi:num. (a * fst(f(i)) + b * snd(f(i)), c * fst(f(i)) + d * snd(f(i)))")
							transformed := e.Have(
								"H(i) is f(i) in the ellipse's coordinates",
								"∀i:num. fst(H(i)) = a * fst(f(i)) + b * snd(f(i)) ∧ snd(H(i)) = c * fst(f(i)) + d * snd(f(i))",
								By(
									Normalized,
									hDef,
									pairs.Fst.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Real]()),
									pairs.Snd.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Real]())),
							)
							sameTable := e.Have(
								"so the table of H is the table in question",
								"(λi:num. λj:num. N(fst(H(i)) - fst(H(j)), snd(H(i)) - snd(H(j)))) = "+
									"λi:num. λj:num. "+
									"    N(a * (fst(f(i)) - fst(f(j))) + b * (snd(f(i)) - snd(f(j))), "+
									"        c * (fst(f(i)) - fst(f(j))) + d * (snd(f(i)) - snd(f(j))))",
								Funext(),
								Derive(func(g *Argument) {
									i := g.FixAs[Nat]("i")
									j := g.FixAs[Nat]("j")
									g.Show(
										"entry by entry",
										ByArith(transformed.At(i), transformed.At(j)),
									)
								}),
							)
							e.Show(
								"the table of H is admissible",
								By(tables.At(n, H), sameTable),
							)
						}),
					)
					arg.Show(
						"so N in the ellipse's coordinates is Euclidean",
						By(
							wire,
							changedTables,
							changedSubadditive,
							changedHomogeneous,
							changedDefinite,
							changedBetween,
							coordinates,
							changedContinuous,
							At(
								euclideanWhenDiskMaximal,
								W,
								arg.TermAs[Op[Real]]("λu:real. λv:real. N(a * u + b * v, c * u + d * v)"),
								x,
								y),
						),
					)
				})
		}),
})}

// WireNormFlat — a definite norm on the plane whose difference tables are admissible makes the family
// flat, with a cosine law N(x, −y)² = x² + y² − 2xy·c: N is Euclidean in the coordinates of a maximal
// inscribed ellipse, so every finite table of the Euclidean plane is a difference table of N in those
// coordinates.
var WireNormFlat = wireNormFlatThm{family.Add(registry.ProofEntry{
	Name: "WireNormFlat",
	Key:  "prop_d7997d432377fd8b",
	Build: family.Sections(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀N:(real → real → real).",
		Hypotheses: []string{
			"wire_family(W)",
			"∀a b:real. &0 ≤ N(a, b)",
			"∀a b x y:real. N(a + x, b + y) ≤ N(a, b) + N(x, y)",
			"∀a b t:real. N(t * a, t * b) = |t| * N(a, b)",
			"N(&1, &0) = &1",
			"N(&0, &1) = &1",
			"∀m:num. ∀u v:(num → real). W(m, λi:num. λj:num. N(u(i) - u(j), v(i) - v(j)))",
			"∀a b:real. N(a, b) = &0 ⇒ a = &0 ∧ b = &0",
		},
		Conclusion: "wire_flat(W) ∧ (∃c:real. ∀x y:real. N(x, -y) ^ 2 = x ^ 2 + y ^ 2 - &2 * x * y * c)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A function N that is Euclidean in new coordinates — N(a·x + b·y, c·x + d·y)² = x² + y²
			// for a nonsingular matrix — has N(x, −y)² = x² + y² − 2xyk for a cosine k.
			quadraticFormInNewCoordinates := ctx.Lemma(Statement{
				Binders: "∀N:(real → real → real). ∀a b c d:real.",
				Hypotheses: []string{
					"a * d - b * c ≠ &0",
					"N(&1, &0) = &1",
					"N(&0, &1) = &1",
					"∀x y:real. N(a * x + b * y, c * x + d * y) ^ 2 = x ^ 2 + y ^ 2",
				},
				Conclusion: "∃k:real. ∀x y:real. N(x, -y) ^ 2 = x ^ 2 + y ^ 2 - &2 * x * y * k",
			},
				func(
					arg *Argument,
					N *Arrow2[Real, Real, Real],
					a, b, c, d *Expr[Real],
					nonsingular, firstUnit, secondUnit, isometry Fact,
				) {
					zero := arg.TermAs[Real]("&0")
					one := arg.TermAs[Real]("&1")
					p, q, firstColumn := arg.Obtain2As[Real, Real](
						"the preimage (p, q) of (1, 0)",
						"∃p q:real. a * p + b * q = &1 ∧ c * p + d * q = &0",
						By(nonsingular, At(CramerSolution, a, b, c, d, one, zero)),
					)
					u, v, secondColumn := arg.Obtain2As[Real, Real](
						"and the preimage (u, v) of (0, 1)",
						"∃u v:real. a * u + b * v = &0 ∧ c * u + d * v = &1",
						By(nonsingular, At(CramerSolution, a, b, c, d, zero, one)),
					)
					firstLength := arg.Have(
						"(p, q) is a unit vector, since N(1, 0) = 1",
						"p * p + q * q = &1",
						ByArith(isometry.At(p, q), firstColumn, firstUnit),
					)
					secondLength := arg.Have(
						"and so is (u, v), since N(0, 1) = 1",
						"u * u + v * v = &1",
						ByArith(isometry.At(u, v), secondColumn, secondUnit),
					)
					arg.Take(arg.TermAs[Real]("p * u + q * v"))
					x := arg.FixAs[Real]()
					y := arg.FixAs[Real]()
					firstRows := arg.Conjuncts(
						firstColumn,
						"a·p + b·q = 1",
						"c·p + d·q = 0")
					secondRows := arg.Conjuncts(
						secondColumn,
						"a·u + b·v = 0",
						"c·u + d·v = 1")
					preimage := arg.Have(
						"(x, −y) is the image of (p·x − u·y, q·x − v·y)",
						"a * (p * x - u * y) + b * (q * x - v * y) = x ∧ c * (p * x - u * y) + d * (q * x - v * y) = -y",
						ByArith(
							Scaled(x, firstRows[0]),
							Scaled(x, firstRows[1]),
							Scaled(y, secondRows[0]),
							Scaled(y, secondRows[1])),
					)
					arg.Show(
						"so N(x, −y)² is the squared length of the preimage, x² + y² − 2xy(p·u + q·v)",
						ByArith(
							Scaled(arg.TermAs[Real]("x ^ 2"), firstLength),
							Scaled(arg.TermAs[Real]("y ^ 2"), secondLength),
							preimage,
							isometry.At(arg.TermAs[Real]("p * x - u * y"), arg.TermAs[Real]("q * x - v * y"))),
					)
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					N *Arrow2[Real, Real, Real],
					wire, nonneg, subadditive, homogeneous, firstUnit, secondUnit, tables, definite Fact,
				) {
					ma, mb, mc, md, ellipse := arg.Obtain4As[Real, Real, Real, Real](
						"take a linear image of the unit disk of maximal determinant inside the unit ball of N",
						"∃a b c d:real. "+
							"    &0 < a * d - b * c ∧ "+
							"    (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(a * x + b * y, c * x + d * y) ≤ &1) ∧ "+
							"    (∀e f g h:real. "+
							"        (∀x y:real. x ^ 2 + y ^ 2 ≤ &1 ⇒ N(e * x + f * y, g * x + h * y) ≤ &1) ⇒ "+
							"        e * h - f * g ≤ a * d - b * c)",
						By(
							subadditive,
							homogeneous,
							nonneg,
							definite,
							secondUnit,
							firstUnit,
							At(MaximalInscribedEllipse, N)),
					)
					maximal := arg.Conjuncts(
						ellipse,
						"its determinant is positive",
						"it lies in the unit ball of N",
						"no image of the disk in the ball has a larger determinant")
					pairTables := arg.Have(
						"the difference tables of N at points of the plane are admissible",
						"∀n:num. ∀f:(num → prod(real, real)). "+
							"    W(n, λi:num. λj:num. N(fst(f(i)) - fst(f(j)), snd(f(i)) - snd(f(j))))",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]()
							b.FixAs[Fun[Nat, Prod[Real, Real]]]()
							b.Show(
								"it is the difference table of N at their coordinates",
								By(tables.At(
									n,
									b.TermAs[Fun[Nat, Real]]("λi:num. fst(f(i))"),
									b.TermAs[Fun[Nat, Real]]("λi:num. snd(f(i))"))),
							)
						}),
					)
					euclidean := arg.Have(
						"N is Euclidean in the coordinates of the ellipse",
						"∀x y:real. N(a * x + b * y, c * x + d * y) ^ 2 = x ^ 2 + y ^ 2",
						By(
							wire,
							pairTables,
							subadditive,
							maximal[2],
							homogeneous,
							nonneg,
							definite,
							maximal[1],
							secondUnit,
							firstUnit,
							maximal[0],
							At(WireNormEuclidean, W, N, ma, mb, mc, md)),
					)
					nonsingular := arg.Have(
						"the matrix of the ellipse is nonsingular",
						"a * d - b * c ≠ &0",
						ByArith(maximal[0]),
					)
					arg.Show(
						"so the family is flat and N(x, −y)² is a quadratic form",
						SplitConj(
							Case(
								"every finite table of the Euclidean plane is a "+
									"difference table of N in the coordinates of the ellipse",
								Unfold(WireFlatDef),
								Derive(func(b *Argument) {
									n := b.FixAs[Nat]()
									b.FixAs[Fun[Nat, Fun[Nat, Real]]]()
									b.Assume()
									distances := b.Have(
										"in the coordinates of the ellipse, N measures the Euclidean distances of the points x(i)",
										"∀i j:num. "+
											"    N(a * x(i, 0) + b * x(i, 1) - (a * x(j, 0) + b * x(j, 1)), "+
											"        c * x(i, 0) + d * x(i, 1) - (c * x(j, 0) + d * x(j, 1))) = "+
											"    dist⟨2⟩(x(i), x(j))",
										Derive(func(c *Argument) {
											c.FixAs[Nat]()
											c.FixAs[Nat]()
											linear := c.Have(
												"the coordinates of a difference are the differences of the coordinates",
												"a * x(i, 0) + b * x(i, 1) - (a * x(j, 0) + b * x(j, 1)) = "+
													"a * (x(i, 0) - x(j, 0)) + b * (x(i, 1) - x(j, 1)) ∧ "+
													"c * x(i, 0) + d * x(i, 1) - (c * x(j, 0) + d * x(j, 1)) = "+
													"c * (x(i, 0) - x(j, 0)) + d * (x(i, 1) - x(j, 1))",
												ByArith(),
											)
											squared := c.Have(
												"so the squared N-length of the difference is its squared Euclidean length",
												"(x(i, 0) - x(j, 0)) ^ 2 + (x(i, 1) - x(j, 1)) ^ 2 = "+
													"N(a * x(i, 0) + b * x(i, 1) - (a * x(j, 0) + b * x(j, 1)), "+
													"    c * x(i, 0) + d * x(i, 1) - (c * x(j, 0) + d * x(j, 1))) ^ "+
													"2",
												By(euclidean.At(c.TermAs[Real]("x(i, 0) - x(j, 0)"), c.TermAs[Real]("x(i, 1) - x(j, 1)")), linear),
											)
											length := c.TermAs[Real](
												"N(a * x(i, 0) + b * x(i, 1) - (a * x(j, 0) + b * x(j, 1)), " +
													"    c * x(i, 0) + d * x(i, 1) - (c * x(j, 0) + d * x(j, 1)))")
											positive := c.Have(
												"and the N-length is nonnegative",
												"&0 ≤ "+
													"N(a * x(i, 0) + b * x(i, 1) - (a * x(j, 0) + b * x(j, 1)), "+
													"    c * x(i, 0) + d * x(i, 1) - (c * x(j, 0) + d * x(j, 1)))",
												By(nonneg.At(
													c.TermAs[Real]("a * x(i, 0) + b * x(i, 1) - (a * x(j, 0) + b * x(j, 1))"),
													c.TermAs[Real]("c * x(i, 0) + d * x(i, 1) - (c * x(j, 0) + d * x(j, 1))"))),
											)
											c.Show(
												"so it is the square root of the squared length, the Euclidean distance",
												By(
													squared,
													positive,
													real_sqrt.SqrtUnique.At(
														c.TermAs[Real]("(x(i, 0) - x(j, 0)) ^ 2 + (x(i, 1) - x(j, 1)) ^ 2"),
														length),
													At(PlaneDistanceCoordinates, c.TermAs[Fun[Nat, Real]]("x(i)"), c.TermAs[Fun[Nat, Real]]("x(j)"))),
											)
										}),
									)
									table := b.Have(
										"the difference table of N at the points in the coordinates of the ellipse belongs to W",
										"W(n, "+
											"    λi:num. λj:num. "+
											"        N(a * x(i, 0) + b * x(i, 1) - (a * x(j, 0) + b * x(j, 1)), "+
											"            c * x(i, 0) + d * x(i, 1) - (c * x(j, 0) + d * x(j, 1))))",
										By(tables.At(
											n,
											b.TermAs[Fun[Nat, Real]]("λi:num. a * x(i, 0) + b * x(i, 1)"),
											b.TermAs[Fun[Nat, Real]]("λi:num. c * x(i, 0) + d * x(i, 1)"))),
									)
									euclideanTable := b.Have(
										"and it is the Euclidean distance table of the points",
										"(λi:num. λj:num. "+
											"    N(a * x(i, 0) + b * x(i, 1) - (a * x(j, 0) + b * x(j, 1)), "+
											"        c * x(i, 0) + d * x(i, 1) - (c * x(j, 0) + d * x(j, 1)))) = "+
											"λi:num. λj:num. dist⟨2⟩(x(i), x(j))",
										By(distances),
									)
									b.Show(
										"so the Euclidean table belongs to W",
										By(table, euclideanTable),
									)
								}),
							),
							Case(
								"N(x, −y)² is a quadratic form, N being Euclidean in nonsingular coordinates",
								By(
									nonsingular,
									euclidean,
									secondUnit,
									firstUnit,
									At(quadraticFormInNewCoordinates, N, ma, mb, mc, md)),
							),
						),
					)
				})
		}),
})}
