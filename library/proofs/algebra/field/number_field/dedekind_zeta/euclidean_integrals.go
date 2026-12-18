package dedekind_zeta

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/lattice_poisson"
	"github.com/euc-ai/xugo/library/proofs/complex/unordered_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CountablePartitionIntegral — when countably many measurable pieces E(i)
// cover the points where an integrable h is nonzero, each such point lying in
// exactly one piece, the integrals of h over the pieces sum, unordered, to the
// integral of h. The cut functions are integrable and their finite sums are
// dominated by |h|, so their unordered sum is integrated term by term, and at
// every point of Ω that sum is h.
var CountablePartitionIntegral = countablePartitionIntegralThm{family.Add(registry.ProofEntry{
	Name: "CountablePartitionIntegral",
	Key:  "prop_1fa06976fda2a41f",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀J:set(B). " +
			"∀E:(B → set(A)). " +
			"∀h:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"countable(J)",
			"∀i:B. i ∈ J ⇒ E(i) ∈ S",
			"complex_integrable(Ω, S, μ, h)",
			"∀x:A. x ∈ Ω ∧ h(x) ≠ &0 ⇒ ∃k:B. k ∈ J ∧ (∀i:B. i ∈ J ⇒ (x ∈ E(i) ⇔ i = k))",
		},
		Conclusion: "unordered_complex_sums(J, «pieceIntegrals», complex_measure_integral(Ω, S, μ, h))",
		Abbrev: Abbrev{
			{Name: "piece", Text: "λi:B. λx:A. COND(x ∈ E(i), h(x), complex_of_real(&0))"},
			{Name: "pieceSum", Text: "λx:A. unordered_complex_sum(J, λi:B. «piece»(i, x))"},
			{Name: "pieceIntegrals", Text: "λi:B. complex_measure_integral(Ω, S, μ, «piece»(i))"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ Term,
		J *Expr[Set[B]],
		E *Arrow2[B, A, Bool],
		h *Arrow[A, Complex],
		measure, countableJ, measurable, integrable, onePiece Fact,
	) {
		sigma := a.Have(
			"S is a σ-algebra on Ω",
			"sigma_algebra_on(Ω, S)",
			By(measure, measure_space.MeasureSigmaAlgebra))
		modulus := a.Have(
			"|h| is integrable",
			"real_integrable(Ω, S, μ, λx:A. |h(x)|)",
			By(integrable, complex_measure_integral.ComplexIntegrableDef))
		piecesIntegrable := a.Have(
			"h cut to each piece is integrable",
			"∀i:B. i ∈ J ⇒ complex_integrable(Ω, S, μ, λx:A. «piece»(i, x))",
			Derive(func(b *Argument) {
				b.FixAs[B]("i")
				iInJ := b.Assume()
				b.Show(
					"E(i) is measurable, so h cut to it is integrable",
					By(
						integrable,
						measurable,
						sigma,
						iInJ,
						At(
							complex_measure_integral.ComplexIntegrableOnEvent.Inst[A](),
							Ω,
							S,
							μ,
							b.TermAs[Set[A]]("E(i)"),
							h)))
			}))
		pointwise := a.Have(
			"at each point of Ω the pieces are dominated by |h| and sum to h",
			Statement{
				Binders:    "∀y:A.",
				Hypotheses: []string{"y ∈ Ω"},
				Conclusion: "(∀F:set(B). finite(F) ∧ F ⊆ J ⇒ Σ_{i∈F} |«piece»(i, y)| ≤ |h(y)|) ∧ " +
					"«pieceSum»(y) = h(y)",
			},
			Derive(func(b *Argument) {
				b.FixAs[A]("y")
				yInΩ := b.Assume()
				b.Cases(b.TermAs[Bool]("h(y) = complex_of_real(&0)"))
				b.When(
					"where h vanishes, every piece vanishes",
					func(c *Argument, zero Fact) {
						vanish := c.Have(
							"the finite sums of the moduli of the pieces at y vanish",
							"∀F:set(B). finite(F) ∧ F ⊆ J ⇒ Σ_{i∈F} |«piece»(i, y)| ≤ &0",
							Derive(func(d *Argument) {
								F := d.FixAs[Set[B]]("F")
								d.Assume()
								terms := d.Have(
									"each piece at y has modulus zero",
									"∀i:B. i ∈ F ⇒ |COND(y ∈ E(i), h(y), complex_of_real(&0))| = &0",
									By(zero, complex_abs.AbsOfReal, real_sgn_abs.AbsOfZero))
								d.Show(
									"so their sum is zero",
									ByArith(terms, At(real_sum.EqZero.Inst[B](), F, d.TermAs[Fun[B, Real]]("λi:B. |«piece»(i, y)|"))))
							}))
						bounded := c.Have(
							"so the pieces at y sum to a value of modulus at most zero",
							"|«pieceSum»(y)| ≤ &0",
							By(
								vanish,
								At(
									unordered_sum.SumAbsolute.Inst[B](),
									J,
									c.TermAs[Fun[B, Complex]]("λi:B. «piece»(i, y)"),
									c.TermAs[Real]("&0"))))
						sumZero := c.Have(
							"so that value is zero",
							"|«pieceSum»(y)| = &0",
							ByArith(bounded, complex_abs.AbsNonneg))
						c.Show(
							"which is h(y)",
							By(zero, vanish, sumZero, complex_abs.AbsOfReal, real_sgn_abs.AbsOfZero, complex_abs.AbsEqZero))
					})
				b.Otherwise(
					"where h does not vanish, y lies in exactly one piece",
					func(c *Argument, nonzero Fact) {
						k, only := c.ObtainAs[B](
							"y lies in E(k) and in no other piece",
							"∃k:B. k ∈ J ∧ (∀i:B. i ∈ J ⇒ (y ∈ E(i) ⇔ i = k))",
							By(onePiece, yInΩ, nonzero))
						single := c.Have(
							"so the piece at y is h(y) at k and zero elsewhere",
							"∀i:B. i ∈ J ⇒ «piece»(i, y) = COND(i = k, h(y), complex_of_real(&0))",
							By(Normalized, only))
						dominated := c.Have(
							"the finite sums of the moduli of the pieces at y are at most |h(y)|",
							"∀F:set(B). finite(F) ∧ F ⊆ J ⇒ Σ_{i∈F} |«piece»(i, y)| ≤ |h(y)|",
							Derive(func(d *Argument) {
								F := d.FixAs[Set[B]]("F")
								inJ := d.Assume()
								terms := d.Have(
									"each piece at y has modulus |h(y)| at k and zero elsewhere",
									"∀i:B. i ∈ F ⇒ |COND(y ∈ E(i), h(y), &0)| = COND(i = k, |h(y)|, &0)",
									BySets(single, inJ, complex_abs.AbsOfReal, real_sgn_abs.AbsOfZero))
								d.Show(
									"a sum with one nonzero term is at most that term",
									ByArith(
										terms,
										At(
											real_sum.Congruence.Inst[B](),
											F,
											d.TermAs[Fun[B, Real]]("λi:B. |«piece»(i, y)|"),
											d.TermAs[Fun[B, Real]]("λi:B. COND(i = k, |h(y)|, &0)")),
										At(real_sum.Delta.Inst[B](), d.TermAs[Real]("|h(y)|"), F, k),
										complex_abs.AbsNonneg))
							}))
						sums := c.Have(
							"the pieces at y sum to h(y)",
							"unordered_complex_sums(J, λi:B. «piece»(i, y), h(y))",
							By(
								only,
								single,
								At(
									unordered_sum.SumsSingle.Inst[B](),
									J,
									c.TermAs[Fun[B, Complex]]("λi:B. «piece»(i, y)"),
									k)))
						c.Show(
							"so their unordered sum is h(y)",
							By(
								dominated,
								sums,
								At(
									unordered_sum.SumIsLimit.Inst[B](),
									J,
									c.TermAs[Fun[B, Complex]]("λi:B. «piece»(i, y)"),
									c.TermAs[Complex]("h(y)"))))
					})
			}))
		termwise := a.Have(
			"so the sum of the pieces is integrable, with integral the sum of the pieces' integrals",
			"complex_integrable(Ω, S, μ, «pieceSum») ∧ "+
				"unordered_complex_sums(J, «pieceIntegrals», complex_measure_integral(Ω, S, μ, «pieceSum»))",
			By(
				measure,
				countableJ,
				piecesIntegrable,
				pointwise,
				modulus,
				At(
					complex_measure_integral.UnorderedSumIntegral.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
					Ω,
					S,
					μ,
					J,
					a.TermAs[Fun2[B, A, Complex]]("«piece»"),
					a.TermAs[Fun[A, Real]]("λx:A. |h(x)|"))))
		sameIntegral := a.Have(
			"and the sum of the pieces, being h on Ω, has the integral of h",
			"complex_measure_integral(Ω, S, μ, «pieceSum») = complex_measure_integral(Ω, S, μ, h)",
			By(
				measure,
				termwise,
				pointwise,
				At(
					complex_measure_integral.ComplexIntegrableEqOn.Inst[A](),
					Ω,
					S,
					μ,
					a.TermAs[Fun[A, Complex]]("«pieceSum»"),
					h)))
		a.Show(
			"the integrals of the pieces sum to the integral of h",
			By(termwise, sameIntegral))
	}),
})}

// TranslatedFundamentalDomainIntegral — two fundamental domains B and C of ℝⁿ
// for a countable set D of translations carry the same integral of a
// D-periodic f. B is cut into the pieces landing in C − d and C into those
// landing in B + d; translation by d carries the one piece onto the other
// without changing the integral, and each domain's integral is the unordered
// sum of its pieces' integrals.
var TranslatedFundamentalDomainIntegral = translatedFundamentalDomainIntegralThm{family.Add(registry.ProofEntry{
	Name: "TranslatedFundamentalDomainIntegral",
	Key:  "prop_9a4fd1513391fb0a",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀D B C:set(num → real). ∀f:((num → real) → complex).",
		Hypotheses: []string{
			"countable(D)",
			"∀d:(num → real). d ∈ D ⇒ vec⟨n⟩(&0, d) ∧ «left»(d) ∈ «borel» ∧ «right»(d) ∈ «borel»",
			"∀d x:(num → real). d ∈ D ∧ x ∈ «space» ⇒ f(«plusShift»(d, x)) = f(x)",
			"∀x:(num → real). " +
				"    x ∈ «space» ⇒ ∃d:(num → real). d ∈ D ∧ (∀i:(num → real). i ∈ D ⇒ (x ∈ «left»(i) ⇔ i = d))",
			"∀x:(num → real). " +
				"    x ∈ «space» ⇒ ∃d:(num → real). d ∈ D ∧ (∀i:(num → real). i ∈ D ⇒ (x ∈ «right»(i) ⇔ i = d))",
			"complex_integrable(«space», «borel», product_lebesgue(n), «onB»)",
			"complex_integrable(«space», «borel», product_lebesgue(n), «onC»)",
		},
		Conclusion: "complex_measure_integral(«space», «borel», product_lebesgue(n), «onB») = " +
			"complex_measure_integral(«space», «borel», product_lebesgue(n), «onC»)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "plusShift", Text: "λd x:(num → real). vec_add(real_add, x, d)"},
			{Name: "minusShift", Text: "λd x:(num → real). vec_sub(real_sub, x, d)"},
			{Name: "left", Text: "λd:(num → real). {x:num → real | x ∈ «space» ∧ «plusShift»(d, x) ∈ C}"},
			{Name: "right", Text: "λd:(num → real). {x:num → real | x ∈ «space» ∧ «minusShift»(d, x) ∈ B}"},
			{Name: "onB", Text: "λx:(num → real). COND(x ∈ B, f(x), complex_of_real(&0))"},
			{Name: "onC", Text: "λx:(num → real). COND(x ∈ C, f(x), complex_of_real(&0))"},
			{Name: "leftPiece", Text: "λd x:(num → real). COND(x ∈ «left»(d), «onB»(x), complex_of_real(&0))"},
			{Name: "rightPiece", Text: "λd x:(num → real). " +
				"    COND(x ∈ «right»(d), «onC»(x), complex_of_real(&0))"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		D, B, C *Expr[Set[Fun[Nat, Real]]],
		f *Arrow[Fun[Nat, Real], Complex],
		countableD, pieces, periodic, leftCover, rightCover, integrableB, integrableC Fact,
	) {
		type point = Fun[Nat, Real]
		space := a.TermAs[Set[point]]("«space»")
		borel := a.TermAs[Set[Set[point]]]("«borel»")
		lebesgue := a.Term("product_lebesgue(n)")
		measure := a.Have(
			"Lebesgue measure is a measure on the Borel sets of ℝⁿ",
			"measure_on(«space», «borel», product_lebesgue(n))",
			By(product_coordinates.ProductLebesgueMeasureOn))
		sigma := a.Have(
			"the Borel sets of ℝⁿ form a σ-algebra",
			"sigma_algebra_on(«space», «borel»)",
			By(measure, measure_space.MeasureSigmaAlgebra))
		partition := a.Ctx().AtTypeVars(
			a.Ctx().Dep(CountablePartitionIntegral), TypeBinder.BindA[point](), TypeBinder.BindB[point]())
		leftSums := a.Have(
			"the integrals over the pieces of B sum to the integral over B",
			"unordered_complex_sums(D, "+
				"    λd:(num → real). "+
				"        complex_measure_integral(«space», «borel», product_lebesgue(n), «leftPiece»(d)), "+
				"    complex_measure_integral(«space», «borel», product_lebesgue(n), «onB»))",
			By(
				measure,
				countableD,
				pieces,
				leftCover,
				integrableB,
				At(
					partition,
					space,
					borel,
					lebesgue,
					D,
					a.TermAs[Fun2[point, point, Bool]]("«left»"),
					a.TermAs[Fun[point, Complex]]("«onB»"))))
		rightSums := a.Have(
			"the integrals over the pieces of C sum to the integral over C",
			"unordered_complex_sums(D, "+
				"    λd:(num → real). "+
				"        complex_measure_integral(«space», «borel», product_lebesgue(n), «rightPiece»(d)), "+
				"    complex_measure_integral(«space», «borel», product_lebesgue(n), «onC»))",
			By(
				measure,
				countableD,
				pieces,
				rightCover,
				integrableC,
				At(
					partition,
					space,
					borel,
					lebesgue,
					D,
					a.TermAs[Fun2[point, point, Bool]]("«right»"),
					a.TermAs[Fun[point, Complex]]("«onC»"))))
		translated := a.Have(
			"translation by d carries the piece of C to the piece of B without changing its integral",
			Statement{
				Binders:    "∀d:(num → real).",
				Hypotheses: []string{"d ∈ D"},
				Conclusion: "complex_measure_integral(«space», «borel», product_lebesgue(n), «leftPiece»(d)) = " +
					"complex_measure_integral(«space», «borel», product_lebesgue(n), «rightPiece»(d))",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[point]("d")
				dInD := b.Assume()
				rightIntegrable := b.Have(
					"the piece of C is integrable",
					"complex_integrable(«space», «borel», product_lebesgue(n), «rightPiece»(d))",
					By(
						sigma,
						pieces,
						integrableC,
						dInD,
						At(
							complex_measure_integral.ComplexIntegrableOnEvent.Inst[point](),
							space,
							borel,
							lebesgue,
							b.TermAs[Set[point]]("«right»(d)"),
							b.TermAs[Fun[point, Complex]]("«onC»"))))
				padded := b.Have(
					"d is a padded vector",
					"vec⟨n⟩(&0, d)",
					By(pieces, dInD))
				shifted := b.Have(
					"translating the piece of C by d keeps it integrable, with the same integral",
					"complex_integrable(«space», "+
						"    «borel», "+
						"    product_lebesgue(n), "+
						"    λx:(num → real). «rightPiece»(d, «plusShift»(d, x))) ∧ "+
						"complex_measure_integral(«space», "+
						"    «borel», "+
						"    product_lebesgue(n), "+
						"    λx:(num → real). «rightPiece»(d, «plusShift»(d, x))) = "+
						"complex_measure_integral(«space», «borel», product_lebesgue(n), «rightPiece»(d))",
					By(
						padded,
						rightIntegrable,
						At(product_coordinates.ComplexTranslate, n, d, b.TermAs[Fun[point, Complex]]("«rightPiece»(d)"))))
				pullback := b.Have(
					"on ℝⁿ the translated piece of C is the piece of B",
					"∀x:(num → real). x ∈ «space» ⇒ «rightPiece»(d, «plusShift»(d, x)) = «leftPiece»(d, x)",
					Derive(func(c *Argument) {
						x := c.FixAs[point]("x")
						xIn := c.Assume()
						shiftedIn := c.Have(
							"x + d is a padded vector",
							"«plusShift»(d, x) ∈ «space»",
							BySets(xIn, padded, At(vec_space.VecAdd.Read(real_ring.CommRing), n, x, d)))
						undone := c.Have(
							"subtracting d undoes adding it",
							"«minusShift»(d, «plusShift»(d, x)) = x",
							Funext(),
							c.ForEach(func(i *Expr[Nat]) Action {
								return ByArith(
									At(
										vec_space.VecSubDef.Inst[Real](),
										c.TermAs[Op[Real]]("real_sub"),
										c.TermAs[point]("«plusShift»(d, x)"),
										d,
										i),
									At(vec_space.VecAddDef.Inst[Real](), c.TermAs[Op[Real]]("real_add"), x, d, i))
							}))
						inLeft := c.Have(
							"x lies in the piece of B exactly when x + d lies in C",
							"x ∈ «left»(d) ⇔ «plusShift»(d, x) ∈ C",
							BySets(xIn))
						inRight := c.Have(
							"x + d lies in the piece of C exactly when x lies in B",
							"«plusShift»(d, x) ∈ «right»(d) ⇔ x ∈ B",
							BySets(undone, shiftedIn))
						c.Show(
							"and f takes the same value at x + d as at x",
							By(inLeft, inRight, periodic, xIn, dInD))
					}))
				b.Show(
					"so the two pieces have the same integral",
					By(
						measure,
						shifted,
						pullback,
						At(
							complex_measure_integral.ComplexIntegrableEqOn.Inst[point](),
							space,
							borel,
							lebesgue,
							b.TermAs[Fun[point, Complex]]("λx:(num → real). «rightPiece»(d, «plusShift»(d, x))"),
							b.TermAs[Fun[point, Complex]]("«leftPiece»(d)"))))
			}))
		leftSumsToC := a.Have(
			"so the pieces of C sum to the integral over B as well",
			"unordered_complex_sums(D, "+
				"    λd:(num → real). "+
				"        complex_measure_integral(«space», «borel», product_lebesgue(n), «rightPiece»(d)), "+
				"    complex_measure_integral(«space», «borel», product_lebesgue(n), «onB»))",
			By(
				translated,
				leftSums,
				At(
					unordered_sum.SumsEqOn.Inst[point](),
					D,
					a.TermAs[Fun[point, Complex]](
						"λd:(num → real). complex_measure_integral(«space», «borel», product_lebesgue(n), «leftPiece»(d))"),
					a.TermAs[Fun[point, Complex]](
						"λd:(num → real). "+
							"    complex_measure_integral(«space», «borel», product_lebesgue(n), «rightPiece»(d))"),
					a.TermAs[Complex]("complex_measure_integral(«space», «borel», product_lebesgue(n), «onB»)"))))
		a.Show(
			"an unordered sum has one value",
			By(leftSumsToC, rightSums, unordered_sum.SumUnique))
	}),
})}

// AffinePreimageBorel — the coordinatewise affine map x ↦ k·x + a of ℝⁿ, for a
// padded vector a, pulls Borel sets back to Borel sets: each coordinate
// k·x(i) + a(i) is continuous, so the map is continuous into ℝⁿ and hence
// Borel measurable.
var AffinePreimageBorel = affinePreimageBorelThm{family.Add(registry.ProofEntry{
	Name: "AffinePreimageBorel",
	Key:  "prop_1e10ddb2ca1cf6b",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀k:real. ∀a:(num → real). ∀E:set(num → real).",
		Hypotheses: []string{"vec⟨n⟩(&0, a)", "E ∈ borel_sets(euclidean_topology(n))"},
		Conclusion: "preimage_on(«space», «affine», E) ∈ borel_sets(euclidean_topology(n))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "affine", Text: "λx:(num → real). λi:num. k * x(i) + a(i)"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		k *Expr[Real],
		a *Arrow[Nat, Real],
		E *Expr[Set[Fun[Nat, Real]]],
		paddedA, borelE Fact,
	) {
		type point = Fun[Nat, Real]
		euclidean := arg.TermAs[Set[Set[point]]]("euclidean_topology(n)")
		borel := arg.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(n))")
		space := arg.TermAs[Set[point]]("«space»")
		affine := arg.TermAs[Fun2[point, Nat, Real]]("«affine»")
		topology := arg.Have(
			"ℝⁿ carries its Euclidean topology",
			"is_topology(euclidean_topology(n))",
			By(euclidean_topology.EuclideanTopology))
		points := arg.Have(
			"whose points are the padded vectors",
			"⋃euclidean_topology(n) = «space»",
			By(euclidean_topology.EuclideanSpace))
		padded := arg.Have(
			"the affine map sends padded vectors to padded vectors",
			"∀x:(num → real). x ∈ ⋃euclidean_topology(n) ⇒ vec⟨n⟩(&0, λi:num. «affine»(x, i))",
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				xIn := b.Assume()
				paddedX := b.Have(
					"x is padded",
					"vec⟨n⟩(&0, x)",
					BySets(xIn, points))
				vanish := b.Have(
					"from n on both x and a vanish, and so does k·x + a",
					"∀i:num. n ≤ i ⇒ «affine»(x, i) = &0",
					b.ForEach(func(i *Expr[Nat]) Action {
						return ByArith(
							paddedX,
							paddedA,
							At(vec_space.VecDef.Inst[Real](), b.TermAs[Real]("&0"), n, x),
							At(vec_space.VecDef.Inst[Real](), b.TermAs[Real]("&0"), n, a))
					}))
				b.Show(
					"so k·x + a is padded",
					By(vanish, vec_space.VecDef))
			}))
		coordinates := arg.Have(
			"each coordinate x ↦ k·x(i) + a(i) is continuous",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < n"},
				Conclusion: "continuous_map(euclidean_topology(n), real_topology, λx:(num → real). «affine»(x, i))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Assume()
				scaled := b.Have(
					"x ↦ k·x(i) is continuous",
					"continuous_map(euclidean_topology(n), real_topology, λx:(num → real). k * x(i))",
					By(
						topology,
						At(real_valued.ContinuousRealConstant.Inst[point](), euclidean, k),
						At(euclidean_topology.CoordinateContinuous, n, i),
						At(
							real_valued.ContinuousRealMul.Inst[point](),
							euclidean,
							b.TermAs[Fun[point, Real]]("λx:(num → real). k"),
							b.TermAs[Fun[point, Real]]("λx:(num → real). x(i)"))))
				b.Show(
					"adding the constant a(i) keeps it continuous",
					By(
						topology,
						scaled,
						At(real_valued.ContinuousRealConstant.Inst[point](), euclidean, b.TermAs[Real]("a(i)")),
						At(
							real_valued.ContinuousRealAdd.Inst[point](),
							euclidean,
							b.TermAs[Fun[point, Real]]("λx:(num → real). k * x(i)"),
							b.TermAs[Fun[point, Real]]("λx:(num → real). a(i)"))))
			}))
		continuous := arg.Have(
			"so the affine map is continuous from ℝⁿ to itself",
			"continuous_map(euclidean_topology(n), euclidean_topology(n), «affine»)",
			By(
				topology,
				padded,
				coordinates,
				At(euclidean_topology.ContinuousIffCoordinates.Inst[point](), n, euclidean, affine)))
		measurable := arg.Have(
			"so it is measurable for the Borel sets of ℝⁿ",
			"measurable_map(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    «space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    «affine»)",
			By(
				topology,
				continuous,
				points,
				At(
					borel_space.ContinuousMapBorel.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
					euclidean,
					euclidean,
					affine),
				At(
					borel_space.BorelMapDef.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
					euclidean,
					euclidean,
					affine)))
		arg.Show(
			"so the preimage of the Borel set E is Borel",
			By(
				measurable,
				borelE,
				At(
					measurable_space.MeasurableMapDef.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
					space,
					borel,
					space,
					borel,
					affine)))
	}),
})}

// PermutedAffineMeasurable — permuting the coordinates of ℝⁿ by p, scaling
// them by k and translating by a padded vector a is a Borel measurable map of
// ℝⁿ to itself: coordinate i < n of the image, k·x(p⁻¹(i)) + a(i), is
// continuous, and from n on the image is a, which vanishes there, so the map
// is continuous into ℝⁿ and hence Borel measurable.
var PermutedAffineMeasurable = permutedAffineMeasurableThm{family.Add(registry.ProofEntry{
	Name: "PermutedAffineMeasurable",
	Key:  "prop_d7a2d0c64d61147d",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀p:(num → num). ∀k:real. ∀a:(num → real).",
		Hypotheses: []string{"vec⟨n⟩(&0, a)"},
		Conclusion: "measurable_map(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    «space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    «signedMove»)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "signedMove", Text: "λx:(num → real). λi:num. " +
				"    COND(i < n, k * x(inverse_on({i:num | i < n}, p, i)), &0) + a(i)"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		p *Arrow[Nat, Nat],
		k *Expr[Real],
		a *Arrow[Nat, Real],
		paddedA Fact,
	) {
		type point = Fun[Nat, Real]
		euclidean := arg.TermAs[Set[Set[point]]]("euclidean_topology(n)")
		move := arg.TermAs[Fun2[point, Nat, Real]]("«signedMove»")
		topology := arg.Have(
			"ℝⁿ carries its Euclidean topology",
			"is_topology(euclidean_topology(n))",
			By(euclidean_topology.EuclideanTopology))
		points := arg.Have(
			"whose points are the padded vectors",
			"⋃euclidean_topology(n) = «space»",
			By(euclidean_topology.EuclideanSpace))
		padded := arg.Have(
			"the map sends every point to a padded vector",
			"∀x:(num → real). x ∈ ⋃euclidean_topology(n) ⇒ vec⟨n⟩(&0, λi:num. «signedMove»(x, i))",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				b.Assume()
				vanish := b.Have(
					"from n on only a(i) is left, and it vanishes",
					"∀i:num. n ≤ i ⇒ «signedMove»(x, i) = &0",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						beyond := c.Assume()
						zero := c.Have(
							"a vanishes at i",
							"a(i) = &0",
							By(beyond, paddedA, vec_space.VecDef))
						c.Show(
							"and the scaled coordinate is cut off there",
							ByArith(Normalized, beyond, zero, nat_order.NotLessThan))
					}))
				b.Show(
					"so the image is padded",
					By(vanish, vec_space.VecDef))
			}))
		coordinates := arg.Have(
			"each coordinate i < n of the image is continuous",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < n"},
				Conclusion: "continuous_map(euclidean_topology(n), " +
					"    real_topology, " +
					"    λx:(num → real). «signedMove»(x, i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				below := b.Assume()
				scaled := b.Have(
					"x ↦ k·x(p⁻¹(i)) is continuous",
					"continuous_map(euclidean_topology(n), "+
						"    real_topology, "+
						"    λx:(num → real). k * x(inverse_on({j:num | j < n}, p, i)))",
					By(
						topology,
						At(real_valued.ContinuousRealConstant.Inst[point](), euclidean, k),
						At(euclidean_topology.CoordinateContinuous, n, b.TermAs[Nat]("inverse_on({j:num | j < n}, p, i)")),
						At(
							real_valued.ContinuousRealMul.Inst[point](),
							euclidean,
							b.TermAs[Fun[point, Real]]("λx:(num → real). k"),
							b.TermAs[Fun[point, Real]]("λx:(num → real). x(inverse_on({j:num | j < n}, p, i))"))))
				translated := b.Have(
					"adding the constant a(i) keeps it continuous",
					"continuous_map(euclidean_topology(n), "+
						"    real_topology, "+
						"    λx:(num → real). k * x(inverse_on({j:num | j < n}, p, i)) + a(i))",
					By(
						topology,
						scaled,
						At(real_valued.ContinuousRealConstant.Inst[point](), euclidean, b.TermAs[Real]("a(i)")),
						At(
							real_valued.ContinuousRealAdd.Inst[point](),
							euclidean,
							b.TermAs[Fun[point, Real]]("λx:(num → real). k * x(inverse_on({j:num | j < n}, p, i))"),
							b.TermAs[Fun[point, Real]]("λx:(num → real). a(i)"))))
				coordinate := b.Have(
					"below n, coordinate i of the image is k·x(p⁻¹(i)) + a(i)",
					"(λx:(num → real). «signedMove»(x, i)) = "+
						"λx:(num → real). k * x(inverse_on({j:num | j < n}, p, i)) + a(i)",
					Funext(),
					b.ForEach(func(x *Expr[point]) Action { return By(below) }))
				b.Show(
					"so it is continuous",
					By(coordinate, translated))
			}))
		continuous := arg.Have(
			"so the map is continuous from ℝⁿ to itself",
			"continuous_map(euclidean_topology(n), euclidean_topology(n), «signedMove»)",
			By(
				topology,
				padded,
				coordinates,
				At(euclidean_topology.ContinuousIffCoordinates.Inst[point](), n, euclidean, move)))
		arg.Show(
			"hence measurable for the Borel sets of ℝⁿ",
			By(
				topology,
				continuous,
				points,
				At(
					borel_space.ContinuousMapBorel.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
					euclidean,
					euclidean,
					move),
				At(
					borel_space.BorelMapDef.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
					euclidean,
					euclidean,
					move)))
	}),
})}

// TranslatePreimagesBorel — translating ℝⁿ by a padded vector d, forwards or
// backwards, pulls Borel sets back to Borel sets: x ↦ x + d and x ↦ x − d are
// the affine maps x ↦ 1·x + d and x ↦ 1·x + (−d).
var TranslatePreimagesBorel = translatePreimagesBorelThm{family.Add(registry.ProofEntry{
	Name: "TranslatePreimagesBorel",
	Key:  "prop_37524872b8053250",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀d:(num → real). ∀E:set(num → real).",
		Hypotheses: []string{"vec⟨n⟩(&0, d)", "E ∈ borel_sets(euclidean_topology(n))"},
		Conclusion: "{x:num → real | x ∈ «space» ∧ vec_add(real_add, x, d) ∈ E} ∈ " +
			"borel_sets(euclidean_topology(n)) ∧ " +
			"{x:num → real | x ∈ «space» ∧ vec_sub(real_sub, x, d) ∈ E} ∈ borel_sets(euclidean_topology(n))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		d *Arrow[Nat, Real],
		E *Expr[Set[Fun[Nat, Real]]],
		paddedD, borelE Fact,
	) {
		type point = Fun[Nat, Real]
		negated := a.TermAs[point]("λi:num. -d(i)")
		paddedNegated := a.Have(
			"−d is a padded vector",
			"vec⟨n⟩(&0, λi:num. -d(i))",
			Derive(func(b *Argument) {
				vanish := b.Have(
					"−d vanishes from n on, as d does",
					"∀i:num. n ≤ i ⇒ -d(i) = &0",
					b.ForEach(func(i *Expr[Nat]) Action {
						return ByArith(paddedD, At(vec_space.VecDef.Inst[Real](), b.TermAs[Real]("&0"), n, d))
					}))
				b.Show(
					"so −d is padded",
					By(vanish, vec_space.VecDef))
			}))
		forward := a.Have(
			"translation by d is the affine map x ↦ 1·x + d",
			"(λx:(num → real). vec_add(real_add, x, d)) = λx:(num → real). λi:num. &1 * x(i) + d(i)",
			Funext(),
			a.ForEach(func(x *Expr[point]) Action { return ByArith(vec_space.VecAddDef) }))
		backward := a.Have(
			"translation by −d is the affine map x ↦ 1·x + (−d)",
			"(λx:(num → real). vec_sub(real_sub, x, d)) = "+
				"λx:(num → real). λi:num. &1 * x(i) + (λi:num. -d(i))(i)",
			Funext(),
			a.ForEach(func(x *Expr[point]) Action { return ByArith(vec_space.VecSubDef) }))
		forwardBorel := a.Have(
			"so the preimage of E under translation by d is Borel",
			"preimage_on(«space», λx:(num → real). vec_add(real_add, x, d), E) ∈ "+
				"borel_sets(euclidean_topology(n))",
			By(forward, paddedD, borelE, At(AffinePreimageBorel, n, a.TermAs[Real]("&1"), d, E)))
		backwardBorel := a.Have(
			"and so is its preimage under translation by −d",
			"preimage_on(«space», λx:(num → real). vec_sub(real_sub, x, d), E) ∈ "+
				"borel_sets(euclidean_topology(n))",
			By(backward, paddedNegated, borelE, At(AffinePreimageBorel, n, a.TermAs[Real]("&1"), negated, E)))
		a.Show(
			"these preimages are the two sets",
			By(forwardBorel, backwardBorel, functions.PreimageOnDef))
	}),
})}

// PeriodicMeasurableFromDomain — a function f on ℝⁿ that is periodic under a
// countable nonempty set D of padded translations, and whose cut to a Borel set
// B meeting every orbit is measurable, is measurable. Enumerate D as e(0),
// e(1), …: the preimages of B under the translations by e(i) are Borel and
// cover ℝⁿ, and on the i-th of them f is the cut read through the translation
// by e(i), so ComplexMeasurableCoverPullback applies.
var PeriodicMeasurableFromDomain = periodicMeasurableFromDomainThm{family.Add(registry.ProofEntry{
	Name: "PeriodicMeasurableFromDomain",
	Key:  "prop_2d250ac7fe40bbb5",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀D B:set(num → real). ∀f:((num → real) → complex).",
		Hypotheses: []string{
			"countable(D)",
			"D ≠ ∅",
			"D ⊆ «space»",
			"B ∈ borel_sets(euclidean_topology(n))",
			"∀x:(num → real). x ∈ «space» ⇒ ∃d:(num → real). d ∈ D ∧ «plusShift»(d, x) ∈ B",
			"∀d x:(num → real). d ∈ D ∧ x ∈ «space» ⇒ f(«plusShift»(d, x)) = f(x)",
			"complex_measurable(«space», borel_sets(euclidean_topology(n)), «onB»)",
		},
		Conclusion: "complex_measurable(«space», borel_sets(euclidean_topology(n)), f)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "plusShift", Text: "λd x:(num → real). vec_add(real_add, x, d)"},
			{Name: "onB", Text: "λx:(num → real). COND(x ∈ B, f(x), complex_of_real(&0))"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		D, B *Expr[Set[Fun[Nat, Real]]],
		f *Arrow[Fun[Nat, Real], Complex],
		countableD, nonempty, padded, borelB, cover, periodic, measurableCut Fact,
	) {
		type point = Fun[Nat, Real]
		space := a.TermAs[Set[point]]("«space»")
		borel := a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(n))")
		sigma := a.Have(
			"the Borel sets of ℝⁿ form a σ-algebra",
			"sigma_algebra_on(«space», borel_sets(euclidean_topology(n)))",
			By(
				At(product_coordinates.ProductLebesgueMeasureOn, n),
				At(measure_space.MeasureSigmaAlgebra.Inst[point](), space, borel, a.Term("product_lebesgue(n)"))))
		_, enumeration := a.Obtain(
			"enumerate D as e(0), e(1), …",
			"∃e:(num → num → real). D = image(e, 𝕌)",
			By(countableD, nonempty, At(cardinal.CountableEnumeration.Inst[point](), D)))
		translates := a.Have(
			"each preimage of B under the translation by e(i) is Borel, the translation being measurable",
			"∀i:num. "+
				"    (λi:num. preimage_on(«space», λx:(num → real). «plusShift»(e(i), x), B))(i) ∈ "+
				"    borel_sets(euclidean_topology(n)) ∧ "+
				"    measurable_map(«space», "+
				"        borel_sets(euclidean_topology(n)), "+
				"        «space», "+
				"        borel_sets(euclidean_topology(n)), "+
				"        (λi:num. λx:(num → real). «plusShift»(e(i), x))(i))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				identity := b.TermAs[Fun2[point, Nat, Real]](
					"λx:(num → real). λj:num. " +
						"    COND(j < n, &1 * x(inverse_on({j:num | j < n}, identity_map, j)), &0) + e(i, j)")
				translation := b.TermAs[Fun2[point, Nat, Real]](
					"(λi:num. λx:(num → real). «plusShift»(e(i), x))(i)")
				paddedShift := b.Have(
					"e(i) lies in D, so it is padded",
					"vec⟨n⟩(&0, e(i))",
					BySets(Normalized, enumeration, padded))
				affine := b.Have(
					"permuting the coordinates by the identity and adding e(i) is measurable",
					"measurable_map(«space», "+
						"    borel_sets(euclidean_topology(n)), "+
						"    «space», "+
						"    borel_sets(euclidean_topology(n)), "+
						"    λx:(num → real). λj:num. "+
						"        COND(j < n, &1 * x(inverse_on({j:num | j < n}, identity_map, j)), &0) + e(i, j))",
					By(
						paddedShift,
						At(
							PermutedAffineMeasurable,
							n,
							b.TermAs[Fun[Nat, Nat]]("identity_map"),
							b.TermAs[Real]("&1"),
							b.TermAs[point]("e(i)"))))
				agrees := b.Have(
					"on ℝⁿ that map is the translation by e(i)",
					Statement{
						Binders:    "∀x:(num → real).",
						Hypotheses: []string{"x ∈ «space»"},
						Conclusion: "(λx:(num → real). λj:num. " +
							"    COND(j < n, &1 * x(inverse_on({j:num | j < n}, identity_map, j)), &0) + e(i, j))(x) = " +
							"(λi:num. λx:(num → real). «plusShift»(e(i), x))(i, x)",
					},
					Derive(func(c *Argument) {
						c.FixAs[point]("x")
						xIn := c.Assume()
						c.Do(Funext())
						c.FixAs[Nat]("j")
						c.Cases(c.Term("j < n"))
						c.When(
							"below n the identity permutation fixes j",
							func(d *Argument, below Fact) {
								index := d.Have(
									"j is an index below n",
									"j ∈ {j:num | j < n}",
									BySets(below))
								fixed := d.Have(
									"so the identity's inverse on the indices fixes j",
									"inverse_on({j:num | j < n}, identity_map, j) = j",
									By(
										index,
										At(
											functions.InverseOnIdentity.Inst[Nat](),
											d.TermAs[Set[Nat]]("{j:num | j < n}"),
											d.TermAs[Nat]("j"))))
								d.Show(
									"and both sides are x(j) + e(i, j)",
									ByArith(Normalized, below, fixed, vec_space.VecAddDef))
							})
						c.Otherwise(
							"from n on x vanishes, and both sides are e(i, j)",
							func(d *Argument, beyond Fact) {
								vanishes := d.Have(
									"x vanishes at j",
									"x(j) = &0",
									BySets(Normalized, beyond, xIn, vec_space.VecDef, nat_order.NotLessThan))
								d.Show(
									"so both sides are e(i, j)",
									ByArith(Normalized, beyond, vanishes, vec_space.VecAddDef))
							})
					}))
				measurableShift := b.Have(
					"so the translation by e(i) is measurable",
					"measurable_map(«space», "+
						"    borel_sets(euclidean_topology(n)), "+
						"    «space», "+
						"    borel_sets(euclidean_topology(n)), "+
						"    (λi:num. λx:(num → real). «plusShift»(e(i), x))(i))",
					By(
						agrees,
						affine,
						At(
							measurable_space.MeasurableCongruence.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
							space,
							borel,
							space,
							borel,
							identity,
							translation)))
				b.Show(
					"and it pulls the Borel set B back to a Borel set",
					By(
						borelB,
						measurableShift,
						At(
							measurable_space.MeasurableMapDef.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
							space,
							borel,
							space,
							borel,
							translation)))
			}))
		agrees := a.Have(
			"on the i-th preimage f is the cut read through the translation by e(i)",
			Statement{
				Binders: "∀i:num. ∀x:(num → real).",
				Hypotheses: []string{
					"x ∈ (λi:num. preimage_on(«space», λx:(num → real). «plusShift»(e(i), x), B))(i)",
				},
				Conclusion: "«onB»((λi:num. λx:(num → real). «plusShift»(e(i), x))(i, x)) = f(x)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				x := b.FixAs[point]("x")
				inPreimage := b.Assume()
				moved := b.Have(
					"x is a point of ℝⁿ that e(i) moves into B",
					"x ∈ «space» ∧ (λi:num. λx:(num → real). «plusShift»(e(i), x))(i, x) ∈ B",
					BySets(Normalized, inPreimage))
				inD := b.Have(
					"e(i) lies in D",
					"e(i) ∈ D",
					BySets(enumeration))
				b.Show(
					"so the cut there is f at x moved by e(i), which is f(x) by periodicity",
					By(inD, moved, periodic.At(b.TermAs[point]("e(i)"), x)))
			}))
		covered := a.Have(
			"the preimages cover ℝⁿ",
			"⋃image(λi:num. preimage_on(«space», λx:(num → real). «plusShift»(e(i), x), B), 𝕌) = «space»",
			Derive(func(b *Argument) {
				pointwise := b.Have(
					"every point of ℝⁿ lies in one of them",
					Statement{
						Binders:    "∀x:(num → real).",
						Hypotheses: []string{"x ∈ «space»"},
						Conclusion: "x ∈ ⋃image(λi:num. preimage_on(«space», λx:(num → real). «plusShift»(e(i), x), B), 𝕌)",
					},
					Derive(func(c *Argument) {
						c.FixAs[point]("x")
						xIn := c.Assume()
						_, moved := c.Obtain(
							"some d of D moves x into B",
							"∃d:(num → real). d ∈ D ∧ «plusShift»(d, x) ∈ B",
							By(xIn, cover))
						_, listed := c.Obtain(
							"d is e(i) for some i",
							"∃i:num. e(i) = d",
							BySets(enumeration, moved))
						inPreimage := c.Have(
							"so x lies in the i-th preimage",
							"x ∈ (λi:num. preimage_on(«space», λx:(num → real). «plusShift»(e(i), x), B))(i)",
							BySets(Normalized, listed, xIn, moved))
						c.Show(
							"hence in their union",
							BySets(Normalized, inPreimage))
					}))
				b.Show(
					"and each of them lies in ℝⁿ",
					BySets(Normalized, pointwise, translates))
			}))
		a.Show(
			"pieced together from the measurable cut, f is measurable",
			By(
				agrees,
				translates,
				covered,
				sigma,
				measurableCut,
				At(
					a.Ctx().AtTypeVars(ComplexMeasurableCoverPullback, TypeBinder.BindA[point]()),
					space,
					borel,
					a.TermAs[Fun2[Nat, point, Bool]](
						"λi:num. preimage_on(«space», λx:(num → real). «plusShift»(e(i), x), B)"),
					a.TermAs[Fun3[Nat, point, Nat, Real]]("λi:num. λx:(num → real). «plusShift»(e(i), x)"),
					f,
					a.TermAs[Fun[point, Complex]]("«onB»"))))
	}),
})}

// FundamentalDomainPullback — let p carry a set D of translations of ℝⁿ one to
// one onto a set E, and let F map ℝⁿ into itself with F(x + d) = F(x) + p(d)
// for d in D. If B meets every E-orbit exactly once, then F⁻¹(B) meets every
// D-orbit exactly once: x + e lies in F⁻¹(B) exactly when F(x) + p(e) lies in
// B, which singles out p(e) in E, and so e in D.
var FundamentalDomainPullback = fundamentalDomainPullbackThm{family.Add(registry.ProofEntry{
	Name: "FundamentalDomainPullback",
	Key:  "prop_1caa5d08e567c614",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀D E B:set(num → real). ∀F p:((num → real) → num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"injective_on(D, p)",
			"image(p, D) = E",
			"D ⊆ «space»",
			"∀y:(num → real). y ∈ «space» ⇒ F(y) ∈ «space»",
			"∀y d:(num → real). y ∈ «space» ∧ d ∈ D ⇒ F(«plusShift»(d, y)) = «plusShift»(p(d), F(y))",
			"∀y:(num → real). " +
				"    y ∈ «space» ⇒ " +
				"    ∃d:(num → real). d ∈ E ∧ (∀e:(num → real). e ∈ E ⇒ («plusShift»(e, y) ∈ B ⇔ e = d))",
			"x ∈ «space»",
		},
		Conclusion: "∃d:(num → real). " +
			"    d ∈ D ∧ (∀e:(num → real). e ∈ D ⇒ («plusShift»(e, x) ∈ «pullback» ⇔ e = d))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{v:num → real | vec⟨n⟩(real_of_num(0), v)}"},
			{Name: "plusShift", Text: "λd x:(num → real). vec_add(real_add, x, d)"},
			{Name: "pullback", Text: "preimage_on(«space», F, B)"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		D, E, B *Expr[Set[Fun[Nat, Real]]],
		F, p *Arrow2[Fun[Nat, Real], Nat, Real],
		x *Arrow[Nat, Real],
		injective, onto, padded, preserves, equivariant, fundamental, xIn Fact,
	) {
		type point = Fun[Nat, Real]
		image := a.Have(
			"F(x) is a point of ℝⁿ",
			"F(x) ∈ «space»",
			By(xIn, preserves))
		_, single := a.Obtain(
			"B meets the E-orbit of F(x) at exactly one translation d",
			"∃d:(num → real). d ∈ E ∧ (∀e:(num → real). e ∈ E ⇒ («plusShift»(e, F(x)) ∈ B ⇔ e = d))",
			By(image, fundamental))
		q, source := a.Obtain(
			"d is p(q) for some q of D",
			"∃q:(num → real). q ∈ D ∧ p(q) = d",
			BySets(Normalized, single, onto))
		a.Take(q)
		unique := a.Have(
			"q is the only translation of D that moves x into the pullback",
			"∀e:(num → real). e ∈ D ⇒ («plusShift»(e, x) ∈ «pullback» ⇔ e = q)",
			Derive(func(b *Argument) {
				e := b.FixAs[point]("e")
				eIn := b.Assume()
				mapped := b.Have(
					"p(e) lies in E",
					"p(e) ∈ E",
					BySets(eIn, onto))
				points := b.Have(
					"x and e are points of ℝⁿ",
					"vec⟨n⟩(&0, x) ∧ vec⟨n⟩(&0, e)",
					BySets(eIn, xIn, padded))
				moved := b.Have(
					"so is x + e",
					"vec⟨n⟩(&0, «plusShift»(e, x))",
					By(points, At(vec_space.VecAdd.Read(real_ring.CommRing), n, x, e)))
				membership := b.Have(
					"x + e lies in the pullback exactly when F(x + e) lies in B",
					"«plusShift»(e, x) ∈ «pullback» ⇔ F(«plusShift»(e, x)) ∈ B",
					BySets(Normalized, Broadcast, moved))
				shifted := b.Have(
					"F(x + e) is F(x) + p(e)",
					"F(«plusShift»(e, x)) = «plusShift»(p(e), F(x))",
					By(eIn, xIn, equivariant))
				selected := b.Have(
					"F(x) + p(e) lies in B exactly when p(e) is d",
					"«plusShift»(p(e), F(x)) ∈ B ⇔ p(e) = d",
					By(mapped, single))
				injectivity := b.Have(
					"p(e) is d = p(q) exactly when e is q",
					"p(e) = d ⇔ e = q",
					By(
						Normalized,
						eIn,
						source,
						injective,
						At(
							functions.InjectiveOnDef.Inst(TypeBinder.BindA[point](), TypeBinder.BindB[point]()),
							D,
							p)))
				b.Show(
					"chaining the three equivalences",
					By(injectivity, membership, selected, shifted))
			}))
		a.Show(
			"q lies in D and is the only such translation",
			By(source, unique))
	}),
})}

// GaussianIntegrableEuclidean — the Gaussian exp(−π|x|²) is integrable on ℝⁿ:
// it is the product of the one-dimensional Gaussians exp(−π t²) at the
// coordinates, each integrable and continuous, so the product is integrable
// and its real part is the Gaussian.
var GaussianIntegrableEuclidean = gaussianIntegrableEuclideanThm{family.Add(registry.ProofEntry{
	Name: "GaussianIntegrableEuclidean",
	Key:  "prop_c30e6a5e8a9f0967",
	Build: family.Theorem(Statement{
		Binders: "∀n:num.",
		Conclusion: "real_integrable({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). exp(-π * (Σ_{j<n} x(j) ^ 2)))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "gauss", Text: "λt:real. exp(-π * t ^ 2)"},
			{Name: "product", Text: "λx:(num → real). Π_{j<n} complex_of_real(«gauss»(x(j)))"},
		},
	}, func(a *Argument, n *Expr[Nat]) {
		type point = Fun[Nat, Real]
		atUnitWidth := a.Have(
			"the Gaussian is the Gaussian exponential at width 1 and frequency 0",
			"(λt:real. exp(-π * (&1 * t) ^ 2 + &2 * π * &0 * t)) = «gauss»",
			ByArith())
		lineIntegrable := a.Have(
			"so the Gaussian on the line is Lebesgue integrable",
			"lebesgue_integrable(«gauss»)",
			By(
				atUnitWidth,
				At(lattice_poisson.GaussianExponentialIntegral, a.TermAs[Real]("&1"), a.TermAs[Real]("&0"))))
		lineComplexIntegrable := a.Have(
			"so it is integrable as a complex function on the line",
			"complex_integrable(𝕌, "+
				"    {E:set(real) | lebesgue_measurable(E)}, "+
				"    lebesgue_outer_measure, "+
				"    λt:real. &«gauss»(t))",
			By(
				lineIntegrable,
				At(lebesgue_integral.LebesgueIntegrableIff, a.TermAs[Fun[Real, Real]]("«gauss»")),
				lebesgue_measure.LebesgueSigmaAlgebra,
				At(
					complex_measure_integral.ComplexRealEmbedding.Inst[Real](),
					a.TermAs[Set[Real]]("𝕌"),
					a.TermAs[Set[Set[Real]]]("{E:set(real) | lebesgue_measurable(E)}"),
					a.Term("lebesgue_outer_measure"),
					a.TermAs[Fun[Real, Real]]("«gauss»"))))
		unscaled := a.Have(
			"the Gaussian is the scaled Gaussian at scale 1",
			"(λt:real. «gauss»(&1 * t)) = «gauss»",
			ByArith())
		continuous := a.Have(
			"so the Gaussian on the line is continuous",
			"real_continuous_on(𝕌, «gauss»)",
			By(unscaled, At(lattice_poisson.GaussianContinuous, a.TermAs[Real]("&1"))))
		lineMeasurable := a.Have(
			"so it is Borel measurable as a complex function on the line",
			"complex_measurable(𝕌, borel_sets(real_topology), λt:real. &«gauss»(t))",
			By(
				continuous,
				real_continuous.ContinuousOnConst,
				complex_field.PartsOfReal,
				At(
					complex_measure_integral.ComplexContinuousMeasurable,
					a.TermAs[Fun[Real, Complex]]("λt:real. complex_of_real(«gauss»(t))"))))
		productIntegrable := a.Have(
			"so the product of the coordinate Gaussians is integrable on ℝⁿ",
			"complex_integrable(«space», borel_sets(euclidean_topology(n)), product_lebesgue(n), «product»)",
			By(
				lineComplexIntegrable,
				lineMeasurable,
				At(
					product_coordinates.CoordinateProductIntegral,
					n,
					a.TermAs[Fun2[Nat, Real, Complex]]("λj:num. λt:real. complex_of_real(«gauss»(t))"))))
		finiteRange := a.Have(
			"the coordinates below n are finitely many",
			"finite({j:num | j < n})",
			By(num_segment.HasSizeBelowStrict, cardinality.HasSizeDef))
		realPart := a.Have(
			"the real part of the product is the Gaussian of ℝⁿ",
			"∀x:(num → real). x ∈ «space» ⇒ re(«product»(x)) = exp(-π * (Σ_{j<n} x(j) ^ 2))",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				b.Assume()
				realProduct := b.Have(
					"a product of real numbers is real",
					"Π_{j<n} complex_of_real(«gauss»(x(j))) = complex_of_real(Π_{j<n} «gauss»(x(j)))",
					By(
						finiteRange,
						At(
							complex_field.OfRealProduct.Inst[Nat](),
							b.TermAs[Set[Nat]]("{j:num | j < n}"),
							b.TermAs[Fun[Nat, Real]]("λj:num. «gauss»(x(j))"))))
				exponent := b.Have(
					"a product of exponentials is the exponential of the sum",
					"Π_{j<n} «gauss»(x(j)) = exp(Σ_{j<n} -π * x(j) ^ 2)",
					By(
						finiteRange,
						At(
							real_exp_log.ProductExp.Inst[Nat](),
							b.TermAs[Set[Nat]]("{j:num | j < n}"),
							b.TermAs[Fun[Nat, Real]]("λj:num. -π * x(j) ^ 2"))))
				factor := b.Have(
					"−π factors out of the sum of squares",
					"Σ_{j<n} -π * x(j) ^ 2 = -π * Σ_{j<n} x(j) ^ 2",
					By(At(
						real_sum.ScalarLeft.Inst[Nat](),
						b.TermAs[Real]("-π"),
						b.TermAs[Fun[Nat, Real]]("λj:num. x(j) ^ 2"),
						b.TermAs[Set[Nat]]("{j:num | j < n}"))))
				b.Show(
					"so the real part is exp(−π Σ x(j)²)",
					By(realProduct, exponent, factor, complex_field.PartsOfReal))
			}))
		realIntegrable := a.Have(
			"the real part of an integrable function is integrable",
			"real_integrable(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    λx:(num → real). re(«product»(x)))",
			By(
				productIntegrable,
				At(
					complex_measure_integral.ComplexIntegrableParts.Inst[point](),
					a.TermAs[Set[point]]("«space»"),
					a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(n))"),
					a.Term("product_lebesgue(n)"),
					a.TermAs[Fun[point, Complex]]("«product»"))))
		a.Show(
			"so the Gaussian of ℝⁿ, equal to it on ℝⁿ, is integrable",
			By(
				realIntegrable,
				realPart,
				At(
					measure_integral.RealIntegrableEqOn.Inst[point](),
					a.TermAs[Set[point]]("«space»"),
					a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(n))"),
					a.Term("product_lebesgue(n)"),
					a.TermAs[Fun[point, Real]]("λx:(num → real). re(«product»(x))"),
					a.TermAs[Fun[point, Real]]("λx:(num → real). exp(-π * (Σ_{j<n} x(j) ^ 2))"))))
	}),
})}

// AffineFormMeasurable — an affine form x ↦ b + Σ_{j<n} m(j)·x(j) on ℝⁿ is
// Borel measurable, and the region where it is nonnegative is a Borel set:
// each term m(j)·x(j) is continuous, so the form is continuous and hence Borel
// measurable; the region is the complement of the set where its negative is
// positive, a Borel set as the negative is measurable.
var AffineFormMeasurable = affineFormMeasurableThm{family.Add(registry.ProofEntry{
	Name: "AffineFormMeasurable",
	Key:  "prop_f190b2e59605d90e",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀m:(num → real). ∀b:real.",
		Conclusion: "real_measurable(«space», borel_sets(euclidean_topology(n)), «affine») ∧ " +
			"{x:num → real | x ∈ «space» ∧ &0 ≤ «affine»(x)} ∈ borel_sets(euclidean_topology(n))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "affine", Text: "λx:(num → real). b + (Σ_{j<n} m(j) * x(j))"},
		},
	}, func(a *Argument, n *Expr[Nat], m *Arrow[Nat, Real], b *Expr[Real]) {
		type point = Fun[Nat, Real]
		euclidean := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
		space := a.TermAs[Set[point]]("«space»")
		borel := a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(n))")
		affine := a.TermAs[Fun[point, Real]]("«affine»")
		topology := a.Have(
			"ℝⁿ carries its Euclidean topology",
			"is_topology(euclidean_topology(n))",
			By(euclidean_topology.EuclideanTopology))
		terms := a.Have(
			"each term x ↦ m(j)·x(j) is continuous",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < n"},
				Conclusion: "continuous_map(euclidean_topology(n), real_topology, λx:(num → real). m(j) * x(j))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Assume()
				c.Show(
					"a constant times a coordinate is continuous",
					By(
						topology,
						At(euclidean_topology.CoordinateContinuous, n, j),
						At(real_valued.ContinuousRealConstant.Inst[point](), euclidean, c.TermAs[Real]("m(j)")),
						At(
							real_valued.ContinuousRealMul.Inst[point](),
							euclidean,
							c.TermAs[Fun[point, Real]]("λx:(num → real). m(j)"),
							c.TermAs[Fun[point, Real]]("λx:(num → real). x(j)"))))
			}))
		sum := a.Have(
			"so is their sum over j < n",
			"continuous_map(euclidean_topology(n), real_topology, λx:(num → real). Σ_{j<n} m(j) * x(j))",
			By(
				topology,
				terms,
				At(
					real_valued.ContinuousRealSum.Inst[point](),
					euclidean,
					a.TermAs[Fun2[Nat, point, Real]]("λj:num. λx:(num → real). m(j) * x(j)"),
					n)))
		continuous := a.Have(
			"and so is the affine form, the sum plus the constant b",
			"continuous_map(euclidean_topology(n), real_topology, «affine»)",
			By(
				topology,
				sum,
				At(real_valued.ContinuousRealConstant.Inst[point](), euclidean, b),
				At(
					real_valued.ContinuousRealAdd.Inst[point](),
					euclidean,
					a.TermAs[Fun[point, Real]]("λx:(num → real). b"),
					a.TermAs[Fun[point, Real]]("λx:(num → real). Σ_{j<n} m(j) * x(j)"))))
		measurable := a.Have(
			"a continuous function on ℝⁿ is Borel measurable",
			"real_measurable(«space», borel_sets(euclidean_topology(n)), «affine»)",
			By(continuous, lattice_poisson.EuclideanContinuousMeasurable.At(n, affine)))
		sigma := a.Have(
			"the Borel sets of ℝⁿ are a σ-algebra on it",
			"sigma_algebra_on(«space», borel_sets(euclidean_topology(n)))",
			By(product_coordinates.ProductLebesgueMeasureOn.At(n), measure_space.MeasureOn))
		negated := a.Have(
			"the negative of the form is real measurable",
			"real_measurable(«space», borel_sets(euclidean_topology(n)), λx:(num → real). -«affine»(x))",
			By(
				sigma,
				measurable,
				At(measurable_function.RealMeasurableNeg.Inst[point](), space, borel, affine)))
		rays := a.Have(
			"so the sets where the negative exceeds a constant are Borel",
			"∀c:real. {x:num → real | x ∈ «space» ∧ c < -«affine»(x)} ∈ borel_sets(euclidean_topology(n))",
			By(
				sigma,
				negated,
				At(
					measurable_function.RealMeasurableIffRay.Inst[point](),
					space,
					borel,
					a.TermAs[Fun[point, Real]]("λx:(num → real). -«affine»(x)"))))
		complement := a.Have(
			"and the complement in ℝⁿ of the set where the form is negative is Borel",
			"«space» ∖ {x:num → real | x ∈ «space» ∧ &0 < -«affine»(x)} ∈ borel_sets(euclidean_topology(n))",
			By(
				sigma,
				rays.At(a.TermAs[Real]("&0")),
				At(sigma_algebra.SigmaAlgebraOnDef.Inst[point](), space, borel)))
		nonnegative := a.Have(
			"the form is nonnegative exactly where its negative is not positive",
			"∀x:(num → real). &0 ≤ «affine»(x) ⇔ ¬(&0 < -«affine»(x))",
			ByArith(Normalized, real_order_ring.NotLessThan))
		region := a.Have(
			"so that complement is the region where the form is nonnegative",
			"«space» ∖ {x:num → real | x ∈ «space» ∧ &0 < -«affine»(x)} = "+
				"{x:num → real | x ∈ «space» ∧ &0 ≤ «affine»(x)}",
			BySets(nonnegative))
		a.Show(
			"the form is measurable and its nonnegative region is Borel",
			By(region, complement, measurable))
	}),
})}

// OrthogonalChangeOfVariables — an orthogonal change of variables x ↦ Mx + a of
// ℝⁿ preserves complex integrability and the integral: MᵀM = I gives
// det(Mᵀ)·det(M) = 1 with det(Mᵀ) = det(M), so |det M| = 1 in the linear
// change of variables.
var OrthogonalChangeOfVariables = orthogonalChangeOfVariablesThm{family.Add(registry.ProofEntry{
	Name: "OrthogonalChangeOfVariables",
	Key:  "prop_7cbcc51ecf06fcc6",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀a:(num → real). ∀f:((num → real) → complex).",
		Hypotheses: []string{
			"orthogonal_matrix(real_ring, n, M)",
			"vec⟨n⟩(&0, a)",
			"complex_integrable(«space», borel_sets(euclidean_topology(n)), product_lebesgue(n), f)",
		},
		Conclusion: "complex_integrable(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(«moved»(x))) ∧ " +
			"complex_measure_integral(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(«moved»(x))) = " +
			"complex_measure_integral(«space», borel_sets(euclidean_topology(n)), product_lebesgue(n), f)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "moved", Text: "λx:(num → real). " +
				"    vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, M, x), a)"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M *Arrow2[Nat, Nat, Real],
		a *Arrow[Nat, Real],
		f *Arrow[Fun[Nat, Real], Complex],
		orthogonal, paddedA, integrable Fact,
	) {
		ring := arg.Term("real_ring")
		transposed := arg.TermAs[Fun2[Nat, Nat, Real]]("transpose(M)")
		matrixParts := arg.Have(
			"M is a real matrix with MᵀM = I",
			"matrix_over(real_ring, n, M) ∧ "+
				"matrix_product(real_ring, n, transpose(M), M) = matrix_identity(real_ring, n)",
			By(orthogonal, At(matrix.OrthogonalMatrixDef.Inst[Real](), ring, n, M)))
		realRing := arg.Have(
			"ℝ is a commutative ring",
			"comm_ring_on(real_ring)",
			By(real_ring.CommRingOn))
		vanishing := arg.Have(
			"the entries of M vanish outside the first n rows and columns",
			"∀i j:num. n ≤ i ∨ n ≤ j ⇒ M(i, j) = &0",
			By(
				realRing,
				matrixParts,
				At(matrix.MatrixOverEntries.Inst[Real](), ring, n, M),
				real_ring.RealRingDef))
		transposeVanishing := arg.Have(
			"so do the entries of its transpose",
			"∀i j:num. n ≤ i ∨ n ≤ j ⇒ transpose(M, i, j) = &0",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				beyond := b.Assume()
				b.Show(
					"the entry (i, j) of Mᵀ is the entry (j, i) of M",
					By(Normalized, vanishing.At(j, i), beyond, At(matrix.TransposeDef.Inst[Real](), M, i, j)))
			}))
		transposeEntries := arg.Have(
			"the entries of Mᵀ are real numbers",
			"∀i j:num. transpose(M, i, j) ∈ real_ring.carrier",
			BySets())
		transposeOver := arg.Have(
			"so Mᵀ is a real matrix",
			"matrix_over(real_ring, n, transpose(M))",
			By(
				realRing,
				transposeEntries,
				vanishing,
				transposeVanishing,
				At(matrix.MatrixOverEntries.Inst[Real](), ring, n, transposed),
				real_ring.RealRingDef))
		sameDeterminant := arg.Have(
			"Mᵀ and M have the same determinant",
			"determinant(real_ring, n, transpose(M)) = determinant(real_ring, n, M)",
			By(matrixParts, realRing, At(determinant.DeterminantTranspose.Inst[Real](), ring, n, M)))
		unitProduct := arg.Have(
			"the determinant is multiplicative, so det(Mᵀ)·det(M) = det(I) = 1",
			"determinant(real_ring, n, transpose(M)) * determinant(real_ring, n, M) = &1",
			By(
				realRing,
				sameDeterminant,
				matrixParts,
				transposeOver,
				At(determinant.DeterminantMultiplicative.Inst[Real](), ring, n, transposed, M),
				At(determinant.DeterminantIdentity.Inst[Real](), ring, n),
				real_ring.RealRingDef))
		unimodular := arg.Have(
			"so det M is ±1: nonzero, of absolute value 1",
			"determinant(real_ring, n, M) ≠ &0 ∧ |determinant(real_ring, n, M)| = &1",
			ByArith(
				unitProduct,
				sameDeterminant,
				At(
					real_sgn_abs.AbsBounds, arg.TermAs[Real]("determinant(real_ring, n, M)"), arg.TermAs[Real]("&1"))))
		arg.Show(
			"the linear change of variables, with |det M| = 1",
			ByArith(
				Normalized,
				unimodular,
				paddedA,
				integrable,
				matrixParts,
				At(product_coordinates.ComplexLinearChange, n, M, a, f)))
	}),
})}

// SignedPermutationOrthogonal — the matrix with entry k at (p(j), j) for j < n
// and 0 elsewhere, for p one-to-one on {0, …, n − 1} into itself and k² = 1,
// is orthogonal: the dot product of its columns i and j is a sum over the rows
// with the one possibly nonzero term at row p(i), which is k·k = 1 when i = j
// and 0 otherwise, as p(i) ≠ p(j).
var SignedPermutationOrthogonal = signedPermutationOrthogonalThm{family.Add(registry.ProofEntry{
	Name: "SignedPermutationOrthogonal",
	Key:  "prop_376e8adc55781fbb",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀p:(num → num). ∀k:real.",
		Hypotheses: []string{"injective_on({i:num | i < n}, p)", "∀j:num. j < n ⇒ p(j) < n", "k * k = &1"},
		Conclusion: "orthogonal_matrix(real_ring, n, «signed»)",
		Abbrev: Abbrev{
			{Name: "signed", Text: "λi j:num. COND(i < n ∧ j < n ∧ i = p(j), k, &0)"},
		},
	}, func(a *Argument, n *Expr[Nat], p *Arrow[Nat, Nat], k *Expr[Real], injective, into, unit Fact) {
		ring := a.Term("real_ring")
		signed := a.TermAs[Fun2[Nat, Nat, Real]]("«signed»")
		rows := a.TermAs[Set[Nat]]("{l:num | l < n}")
		realRing := a.Have(
			"ℝ is a commutative ring",
			"comm_ring_on(real_ring)",
			By(real_ring.CommRingOn))
		finiteRows := a.Have(
			"the rows below n are finitely many",
			"finite({l:num | l < n})",
			By(num_segment.FiniteBelowStrict))
		entries := a.Have(
			"the entries are real numbers",
			"∀i j:num. «signed»(i, j) ∈ real_ring.carrier",
			BySets())
		vanishing := a.Have(
			"and vanish outside the first n rows and columns",
			"∀i j:num. n ≤ i ∨ n ≤ j ⇒ «signed»(i, j) = &0",
			By(nat_order.NotLessThan))
		over := a.Have(
			"so it is a real matrix",
			"matrix_over(real_ring, n, «signed»)",
			By(
				realRing,
				entries,
				vanishing,
				At(matrix.MatrixOverEntries.Inst[Real](), ring, n, signed),
				real_ring.RealRingDef))
		columnProducts := a.Have(
			"an entry of the transpose times the matrix is the dot product of two columns",
			"∀i j:num. "+
				"    matrix_product(real_ring, n, transpose(«signed»), «signed», i, j) = "+
				"    Σ_{l<n} «signed»(l, i) * «signed»(l, j)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				product := b.Have(
					"the product entry is a sum over the middle index",
					"matrix_product(real_ring, n, transpose(«signed»), «signed», i, j) = "+
						"module_sum(real_add, &0, {l:num | l < n}, λl:num. transpose(«signed», i, l) * «signed»(l, j))",
					By(
						At(
							matrix.MatrixProductDef.Inst[Real](),
							ring,
							n,
							b.TermAs[Fun2[Nat, Nat, Real]]("transpose(«signed»)"),
							signed,
							i,
							j),
						real_ring.RealRingDef))
				swapped := b.Have(
					"an entry of the transpose is the swapped entry",
					"(λl:num. transpose(«signed», i, l) * «signed»(l, j)) = λl:num. «signed»(l, i) * «signed»(l, j)",
					Funext(),
					b.ForEach(
						func(l *Expr[Nat]) Action { return By(At(matrix.TransposeDef.Inst[Real](), signed, i, l)) }))
				b.Show(
					"a finite module sum of reals is their sum",
					By(
						finiteRows,
						swapped,
						product,
						At(
							real_sum.RealModuleSum.Inst[Nat](),
							b.TermAs[Fun[Nat, Real]]("λl:num. transpose(«signed», i, l) * «signed»(l, j)"),
							rows)))
			}))
		orthonormal := a.Have(
			"the columns are orthonormal",
			"∀i j:num. Σ_{l<n} «signed»(l, i) * «signed»(l, j) = matrix_identity(real_ring, n, i, j)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				b.Cases(b.Term("i < n ∧ j < n"))
				b.When(
					"for columns i and j below n only the row p(i) contributes",
					func(c *Argument, inside Fact) {
						indices := c.Have(
							"i and j are rows below n",
							"i ∈ {l:num | l < n} ∧ j ∈ {l:num | l < n}",
							BySets(inside))
						rowBelow := c.Have(
							"p(i) is a row below n",
							"p(i) ∈ {l:num | l < n}",
							BySets(into, inside))
						oneToOne := c.Have(
							"p(i) = p(j) only when i = j",
							"p(i) = p(j) ⇒ i = j",
							By(indices, injective, functions.InjectiveOnDef))
						termwise := c.Have(
							"in row l the product of the two column entries is 1 at l = p(i) when i = j, and 0 otherwise",
							Statement{
								Binders:    "∀l:num.",
								Hypotheses: []string{"l ∈ {l:num | l < n}"},
								Conclusion: "«signed»(l, i) * «signed»(l, j) = COND(l = p(i), COND(i = j, &1, &0), &0)",
							},
							Derive(func(d *Argument) {
								d.FixAs[Nat]("l")
								lBelow := d.Have(
									"l is below n",
									"l < n",
									BySets(d.Assume()))
								d.Cases(d.Term("l = p(i)"))
								d.When(
									"in row p(i)",
									func(e *Argument, atRow Fact) {
										e.Cases(e.Term("i = j"))
										e.When(
											"with i = j the product is k·k = 1",
											func(g *Argument, same Fact) {
												g.Show(
													"k·k = 1",
													ByArith(Normalized, lBelow, same, atRow, inside, unit))
											})
										e.Otherwise(
											"with i ≠ j the row p(i) is not p(j), so the column j entry vanishes",
											func(g *Argument, different Fact) {
												otherRow := g.Have(
													"l is not p(j)",
													"l ≠ p(j)",
													By(Normalized, different, atRow, oneToOne))
												g.Show(
													"so the product is 0",
													ByArith(Normalized, different, otherRow))
											})
									})
								d.Otherwise(
									"in any other row the column i entry vanishes",
									func(e *Argument, offRow Fact) {
										e.Show(
											"so the product is 0",
											ByArith(Normalized, offRow))
									})
							}))
						reduced := c.Have(
							"so the dot product is a sum with one possibly nonzero term",
							"Σ_{l<n} «signed»(l, i) * «signed»(l, j) = Σ_{l<n} COND(l = p(i), COND(i = j, &1, &0), &0)",
							By(
								termwise,
								At(
									real_sum.Congruence.Inst[Nat](),
									rows,
									c.TermAs[Fun[Nat, Real]]("λl:num. «signed»(l, i) * «signed»(l, j)"),
									c.TermAs[Fun[Nat, Real]]("λl:num. COND(l = p(i), COND(i = j, &1, &0), &0)"))))
						single := c.Have(
							"which is that term",
							"Σ_{l<n} COND(l = p(i), COND(i = j, &1, &0), &0) = COND(i = j, &1, &0)",
							By(
								rowBelow,
								At(
									real_sum.Delta.Inst[Nat](),
									c.TermAs[Real]("COND(i = j, &1, &0)"),
									rows,
									c.TermAs[Nat]("p(i)"))))
						c.Show(
							"the identity entry at i and j below n",
							By(
								reduced,
								single,
								inside,
								At(matrix.MatrixIdentityDef.Inst[Real](), ring, n, i, j),
								real_ring.RealRingDef))
					})
				b.Otherwise(
					"when column i or column j lies beyond n both sides vanish",
					func(c *Argument, outside Fact) {
						termwise := c.Have(
							"each product of the two column entries vanishes",
							"∀l:num. l ∈ {l:num | l < n} ⇒ «signed»(l, i) * «signed»(l, j) = &0",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("l")
								d.Assume()
								d.Cases(d.Term("i < n"))
								d.When(
									"column i lies below n, so column j does not",
									func(e *Argument, iBelow Fact) {
										jBeyond := e.Have(
											"j is not below n",
											"¬(j < n)",
											By(outside, iBelow))
										e.Show(
											"so the column j entry vanishes",
											ByArith(jBeyond))
									})
								d.Otherwise(
									"column i lies beyond n",
									func(e *Argument, iBeyond Fact) {
										e.Show(
											"so the column i entry vanishes",
											ByArith(iBeyond))
									})
							}))
						zero := c.Have(
							"so the dot product vanishes",
							"Σ_{l<n} «signed»(l, i) * «signed»(l, j) = &0",
							By(
								termwise,
								At(
									real_sum.EqZero.Inst[Nat](),
									rows,
									c.TermAs[Fun[Nat, Real]]("λl:num. «signed»(l, i) * «signed»(l, j)"))))
						c.Show(
							"as does the identity entry there",
							By(outside, zero, At(matrix.MatrixIdentityDef.Inst[Real](), ring, n, i, j), real_ring.RealRingDef))
					})
			}))
		identity := a.Have(
			"so the transpose times the matrix is the identity",
			"matrix_product(real_ring, n, transpose(«signed»), «signed») = matrix_identity(real_ring, n)",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				b.Show(
					"entry by entry",
					By(orthonormal, columnProducts))
			}))
		a.Show(
			"a real matrix with MᵀM = I is orthogonal",
			By(identity, over, At(matrix.OrthogonalMatrixDef.Inst[Real](), ring, n, signed)))
	}),
})}

// CoveringTranslatesPositiveMeasure — a Borel set E of ℝᵏ of finite measure
// whose translates E − d, for d in a countable nonempty set D of vectors, cover
// ℝᵏ has positive measure: were E null, so would be each translate and their
// countable union, which contains the unit cube of measure 1.
var CoveringTranslatesPositiveMeasure = coveringTranslatesPositiveMeasureThm{family.Add(registry.ProofEntry{
	Name: "CoveringTranslatesPositiveMeasure",
	Key:  "prop_a9a98caaed58a831",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀D E:set(num → real).",
		Hypotheses: []string{
			"countable(D)",
			"D ≠ ∅",
			"D ⊆ {x:num → real | vec⟨k⟩(&0, x)}",
			"E ∈ borel_sets(euclidean_topology(k))",
			"product_lebesgue(k, E) ≠ extended_infinity",
			"∀x:(num → real). " +
				"    x ∈ {x:num → real | vec⟨k⟩(&0, x)} ⇒ ∃d:(num → real). d ∈ D ∧ «plusShift»(d, x) ∈ E",
		},
		Conclusion: "&0 < extended_to_real(product_lebesgue(k, E))",
		Abbrev: Abbrev{
			{Name: "plusShift", Text: "λd x:(num → real). vec_add(real_add, x, d)"},
			{Name: "translate", Text: "λi:num. " +
				"    {x:num → real | x ∈ {x:num → real | vec⟨k⟩(&0, x)} ∧ «plusShift»(f(i), x) ∈ E}"},
		},
	}, func(
		a *Argument,
		k *Expr[Nat],
		D, E *Expr[Set[Fun[Nat, Real]]],
		countableD, nonempty, inSpace, borelE, finiteE, covering Fact,
	) {
		type point = Fun[Nat, Real]
		space := a.TermAs[Set[point]]("{x:num → real | vec⟨k⟩(&0, x)}")
		borel := a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(k))")
		lebesgue := a.Term("product_lebesgue(k)")
		measureE := a.Term("product_lebesgue(k, E)")
		_, enumeration := a.Obtain(
			"D is countable and not empty, so it is the range of a sequence f",
			"∃f:(num → num → real). D = image(f, 𝕌)",
			By(countableD, nonempty, At(cardinal.CountableEnumeration.Inst[point](), D)),
			Named("f"))
		measure := a.Have(
			"Lebesgue measure on ℝᵏ",
			"measure_on({x:num → real | vec⟨k⟩(&0, x)}, "+
				"    borel_sets(euclidean_topology(k)), "+
				"    product_lebesgue(k))",
			By(At(product_coordinates.ProductLebesgueMeasureOn, k)))
		realMeasure := a.Have(
			"the measure of E is a finite real number, nonnegative",
			"&0 ≤ extended_to_real(product_lebesgue(k, E)) ∧ "+
				"extended_of_real(extended_to_real(product_lebesgue(k, E))) = product_lebesgue(k, E)",
			By(
				finiteE,
				At(extended_nonneg_real.ToRealNonneg, measureE),
				At(extended_nonneg_real.OfRealToReal, measureE)))
		a.Cases(a.Term("product_lebesgue(k, E) = &0"))
		a.When(
			"E cannot be null: its translates would cover ℝᵏ by a null set",
			func(b *Argument, null Fact) {
				translatesNull := b.Have(
					"each translate E − f(i) is null",
					"∀i:num. "+
						"    measure_null({x:num → real | vec⟨k⟩(&0, x)}, "+
						"        borel_sets(euclidean_topology(k)), "+
						"        product_lebesgue(k), "+
						"        «translate»(i))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						vector := c.Have(
							"f(i) is a vector of ℝᵏ",
							"vec⟨k⟩(&0, f(i))",
							BySets(Normalized, enumeration, inSpace))
						shifted := c.Have(
							"the translate is Borel, with the measure of E, zero",
							"«translate»(i) ∈ borel_sets(euclidean_topology(k)) ∧ product_lebesgue(k, «translate»(i)) = &0",
							By(
								null,
								borelE,
								finiteE,
								vector,
								At(product_coordinates.TranslateVolume, k, c.TermAs[point]("f(i)"), E)))
						inside := c.Have(
							"it lies in ℝᵏ",
							"«translate»(i) ⊆ {x:num → real | vec⟨k⟩(&0, x)} ∧ «translate»(i) ⊆ «translate»(i)",
							BySets())
						c.Show(
							"a Borel set of measure zero is null",
							By(
								shifted,
								inside,
								At(
									measure_space.NullSetDef.Inst[point](),
									space,
									borel,
									lebesgue,
									c.TermAs[Set[point]]("«translate»(i)"))))
					}))
				unionNull := b.Have(
					"so is their countable union",
					"measure_null({x:num → real | vec⟨k⟩(&0, x)}, "+
						"    borel_sets(euclidean_topology(k)), "+
						"    product_lebesgue(k), "+
						"    ⋃image(«translate», 𝕌))",
					By(
						translatesNull,
						measure,
						At(
							measure_space.NullCountableUnion.Inst[point](),
							space,
							borel,
							lebesgue,
							b.TermAs[Fun2[Nat, point, Bool]]("«translate»"))))
				N, covered := b.ObtainAs[Set[point]](
					"the union lies in a Borel set N of measure zero",
					"∃N:set(num → real). "+
						"    N ∈ borel_sets(euclidean_topology(k)) ∧ "+
						"    product_lebesgue(k, N) = &0 ∧ "+
						"    ⋃image(«translate», 𝕌) ⊆ N",
					By(
						unionNull,
						At(
							measure_space.NullSetDef.Inst[point](),
							space,
							borel,
							lebesgue,
							b.TermAs[Set[point]]("⋃image(«translate», 𝕌)"))),
					Named("N"))
				spaceCovered := b.Have(
					"the translates cover ℝᵏ",
					"∀x:(num → real). x ∈ {x:num → real | vec⟨k⟩(&0, x)} ⇒ x ∈ ⋃image(«translate», 𝕌)",
					Derive(func(c *Argument) {
						c.FixAs[point]("x")
						xIn := c.Assume()
						_, shift := c.Obtain(
							"some d in D moves x into E",
							"∃d:(num → real). d ∈ D ∧ «plusShift»(d, x) ∈ E",
							By(xIn, covering),
							Named("d"))
						_, index := c.Obtain(
							"d is f(i) for some i",
							"∃i:num. f(i) = d",
							BySets(enumeration, shift),
							Named("i"))
						c.Show(
							"so x lies in the translate of index i",
							BySets(Normalized, index, xIn, shift))
					}))
				cubeInSpace := b.Have(
					"the unit cube lies in ℝᵏ",
					"unit_cube(k) ⊆ {x:num → real | vec⟨k⟩(&0, x)}",
					BySets(At(euclidean_topology.UnitCubeDef, k)))
				cubeInN := b.Have(
					"so the unit cube lies in N",
					"unit_cube(k) ⊆ N",
					BySets(spaceCovered, cubeInSpace, covered))
				cubeMeasure := b.Have(
					"and its measure is at most that of N",
					"product_lebesgue(k, unit_cube(k)) ≤ product_lebesgue(k, N)",
					By(
						cubeInN,
						covered,
						measure,
						At(product_coordinates.ClosedCubeBorel, k),
						At(
							measure_space.MeasureMono.Inst[point](),
							space,
							borel,
							lebesgue,
							b.TermAs[Set[point]]("unit_cube(k)"),
							N)))
				oneBelowZero := b.Have(
					"but the unit cube has measure 1 and N measure 0",
					"extended_of_real(&1) ≤ &0",
					By(cubeMeasure, covered, At(product_coordinates.ClosedUnitCubeMeasure, k)))
				absurd := b.Have(
					"so 1 ≤ 0",
					"&1 ≤ &0",
					By(
						oneBelowZero,
						At(extended_nonneg_real.OfRealLe, b.TermAs[Real]("&1"), b.TermAs[Real]("&0")),
						At(real_order_ring.LessEqRefl, b.TermAs[Real]("&0"))))
				b.Show(
					"which is false",
					ByArith(absurd))
			})
		a.Otherwise(
			"a nonzero finite measure is positive",
			func(b *Argument, nonzero Fact) {
				realNonzero := b.Have(
					"its real value is not zero",
					"extended_to_real(product_lebesgue(k, E)) ≠ &0",
					By(Normalized, nonzero, realMeasure))
				b.Show(
					"and it is nonnegative",
					ByArith(Normalized, realNonzero, realMeasure))
			})
	}),
})}

// SignedPermutationChangeOfVariables — permuting the coordinates of ℝⁿ by a
// permutation p of {0, …, n − 1}, multiplying them by a sign k with k² = 1 and
// translating by a vector a preserves complex integrability and the integral:
// the map is x ↦ Mx + a for the signed permutation matrix M, which is
// orthogonal, and M acts by x ↦ k·x(p⁻¹(i)) in coordinate i.
var SignedPermutationChangeOfVariables = signedPermutationChangeOfVariablesThm{family.Add(registry.ProofEntry{
	Name: "SignedPermutationChangeOfVariables",
	Key:  "prop_a8b4b20f71b094ba",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀p:(num → num). ∀k:real. ∀a:(num → real). ∀f:((num → real) → complex).",
		Hypotheses: []string{
			"injective_on({i:num | i < n}, p)",
			"image(p, {i:num | i < n}) = {i:num | i < n}",
			"k * k = &1",
			"vec⟨n⟩(&0, a)",
			"complex_integrable(«space», borel_sets(euclidean_topology(n)), product_lebesgue(n), f)",
		},
		Conclusion: "complex_integrable(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(«signedMove»(x))) ∧ " +
			"complex_measure_integral(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(«signedMove»(x))) = " +
			"complex_measure_integral(«space», borel_sets(euclidean_topology(n)), product_lebesgue(n), f)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "signed", Text: "λi j:num. COND(i < n ∧ j < n ∧ i = p(j), k, &0)"},
			{Name: "signedMove", Text: "λx:(num → real). λi:num. " +
				"    COND(i < n, k * x(inverse_on({i:num | i < n}, p, i)), &0) + a(i)"},
			{Name: "plusShift", Text: "λd x:(num → real). vec_add(real_add, x, d)"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		p *Arrow[Nat, Nat],
		k *Expr[Real],
		a *Arrow[Nat, Real],
		f *Arrow[Fun[Nat, Real], Complex],
		injective, onto, unit, paddedA, integrable Fact,
	) {
		type point = Fun[Nat, Real]
		add := arg.TermAs[Op[Real]]("real_add")
		mul := arg.TermAs[Op[Real]]("real_mul")
		rows := arg.TermAs[Set[Nat]]("{i:num | i < n}")
		signed := arg.TermAs[Fun2[Nat, Nat, Real]]("«signed»")
		into := arg.Have(
			"p maps the indices below n into themselves",
			"∀j:num. j < n ⇒ p(j) < n",
			BySets(onto))
		orthogonal := arg.Have(
			"the signed permutation matrix is orthogonal",
			"orthogonal_matrix(real_ring, n, «signed»)",
			By(injective, into, unit, At(SignedPermutationOrthogonal, n, p, k)))
		action := arg.Have(
			"the matrix sends x to k·x(p⁻¹(r)) in each coordinate r below n, and to 0 beyond",
			"∀x:(num → real). ∀r:num. "+
				"    matrix_act⟨n⟩(real_add, real_mul, «signed», x, r) = "+
				"    COND(r < n, k * x(inverse_on({i:num | i < n}, p, r)), &0)",
			Derive(func(b *Argument) {
				x := b.FixAs[point]("x")
				r := b.FixAs[Nat]("r")
				sum := b.Have(
					"each coordinate of the image is a sum over the columns",
					"matrix_act⟨n⟩(real_add, real_mul, «signed», x, r) = "+
						"Σ_{j<n} COND(r < n ∧ j < n ∧ r = p(j), k, &0) * x(j)",
					By(
						At(matrix.MatrixActDef.Inst[Real](), add, mul, n, signed, x, r),
						At(
							dot.DotDef.Inst[Real](),
							add,
							mul,
							n,
							b.TermAs[Fun[Nat, Real]]("λj:num. COND(r < n ∧ j < n ∧ r = p(j), k, &0)"),
							x),
						real_sum.RealSumDef))
				b.Cases(b.Term("r < n"))
				b.When(
					"for a row below n only the column p⁻¹(r) contributes",
					func(c *Argument, rBelow Fact) {
						inImage := c.Have(
							"r is a value of p",
							"r ∈ image(p, {i:num | i < n})",
							BySets(rBelow, onto))
						preimage := c.Have(
							"so p⁻¹(r) is an index below n that p sends to r",
							"inverse_on({i:num | i < n}, p, r) ∈ {i:num | i < n} ∧ p(inverse_on({i:num | i < n}, p, r)) = r",
							By(
								inImage,
								At(functions.InverseOnIn.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), rows, p, r),
								At(functions.InverseOnRight.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), rows, p, r)))
						termwise := c.Have(
							"the term in column j is k·x(p⁻¹(r)) at j = p⁻¹(r) and 0 elsewhere",
							Statement{
								Binders:    "∀j:num.",
								Hypotheses: []string{"j ∈ {i:num | i < n}"},
								Conclusion: "(λj:num. «signed»(r, j) * x(j))(j) = " +
									"(λj:num. " +
									"    COND(j = inverse_on({i:num | i < n}, p, r), k * x(inverse_on({i:num | i < n}, p, r)), &0))( " +
									"    j)",
							},
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								jIn := d.Assume()
								jBelow := d.Have(
									"j is below n",
									"j < n",
									BySets(jIn))
								match := d.Have(
									"p is one-to-one, so p(j) = r exactly when j = p⁻¹(r)",
									"r = p(j) ⇔ j = inverse_on({i:num | i < n}, p, r)",
									By(
										jIn,
										preimage,
										injective,
										At(functions.InjectiveOnDef.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), rows, p)))
								d.Show(
									"so the entry (r, j) is k there and 0 elsewhere",
									ByArith(Normalized, rBelow, jBelow, match))
							}))
						selected := c.Have(
							"so the sum selects the column p⁻¹(r)",
							"Σ_{j<n} «signed»(r, j) * x(j) = "+
								"Σ_{j<n} COND(j = inverse_on({i:num | i < n}, p, r), k * x(inverse_on({i:num | i < n}, p, r)), &0)",
							By(
								termwise,
								At(
									real_sum.Congruence.Inst[Nat](),
									rows,
									c.TermAs[Fun[Nat, Real]](
										"λj:num. "+
											"    COND(j = inverse_on({i:num | i < n}, p, r), k * x(inverse_on({i:num | i < n}, p, r)), &0)"),
									c.TermAs[Fun[Nat, Real]]("λj:num. «signed»(r, j) * x(j)"))))
						single := c.Have(
							"which is k·x(p⁻¹(r))",
							"Σ_{j<n} COND(j = inverse_on({i:num | i < n}, p, r), k * x(inverse_on({i:num | i < n}, p, r)), &0) = "+
								"k * x(inverse_on({i:num | i < n}, p, r))",
							By(
								preimage,
								At(
									real_sum.Delta.Inst[Nat](),
									c.TermAs[Real]("k * x(inverse_on({i:num | i < n}, p, r))"),
									rows,
									c.TermAs[Nat]("inverse_on({i:num | i < n}, p, r)"))))
						c.Show(
							"which is coordinate r of the image",
							By(rBelow, selected, single, sum))
					})
				b.Otherwise(
					"beyond n the row is zero",
					func(c *Argument, rBeyond Fact) {
						termwise := c.Have(
							"every term of the row vanishes",
							"∀j:num. j ∈ {i:num | i < n} ⇒ (λj:num. «signed»(r, j) * x(j))(j) = &0",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								d.Assume()
								d.Show(
									"the entries of row r are 0",
									ByArith(rBeyond))
							}))
						zero := c.Have(
							"so the sum is 0",
							"Σ_{j<n} «signed»(r, j) * x(j) = &0",
							By(
								termwise,
								At(
									real_sum.EqZero.Inst[Nat](),
									rows,
									c.TermAs[Fun[Nat, Real]]("λj:num. «signed»(r, j) * x(j)"))))
						c.Show(
							"which is coordinate r of the image",
							By(rBeyond, zero, sum))
					})
			}))
		moved := arg.Have(
			"so x ↦ Mx + a is the signed permutation followed by the translation",
			"(λx:(num → real). «plusShift»(a, matrix_act⟨n⟩(real_add, real_mul, «signed», x))) = «signedMove»",
			Funext(),
			arg.ForEach(func(x *Expr[point]) Action { return By(action, vec_space.VecAddDef) }))
		arg.Show(
			"an orthogonal change of variables preserves integrability and the integral",
			By(moved, paddedA, integrable, orthogonal, At(OrthogonalChangeOfVariables, n, signed, a, f)))
	}),
})}

// NegationChangeOfVariables — the reflection x ↦ −x of ℝⁿ preserves complex
// integrability and the integral: on ℝⁿ it is the signed permutation of the
// coordinates with the identity permutation, the sign −1 and no translation.
var NegationChangeOfVariables = negationChangeOfVariablesThm{family.Add(registry.ProofEntry{
	Name: "NegationChangeOfVariables",
	Key:  "prop_54298b9e036d5858",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀f:((num → real) → complex).",
		Hypotheses: []string{
			"complex_integrable(«space», borel_sets(euclidean_topology(n)), product_lebesgue(n), f)",
		},
		Conclusion: "complex_integrable(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(λi:num. -x(i))) ∧ " +
			"complex_measure_integral(«space», " +
			"    borel_sets(euclidean_topology(n)), " +
			"    product_lebesgue(n), " +
			"    λx:(num → real). f(λi:num. -x(i))) = " +
			"complex_measure_integral(«space», borel_sets(euclidean_topology(n)), product_lebesgue(n), f)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "signedNegation", Text: "λx:(num → real). λi:num. " +
				"    COND(i < n, -&1 * x(inverse_on({i:num | i < n}, identity_map, i)), &0) + &0"},
		},
	}, func(a *Argument, n *Expr[Nat], f *Arrow[Fun[Nat, Real], Complex], integrable Fact) {
		type point = Fun[Nat, Real]
		rows := a.TermAs[Set[Nat]]("{i:num | i < n}")
		identity := a.Have(
			"the identity permutes the indices below n",
			"injective_on({i:num | i < n}, identity_map) ∧ "+
				"image(identity_map, {i:num | i < n}) = {i:num | i < n}",
			By(functions.IdentityInjective, set_image.ImageI))
		noShift := a.Have(
			"the zero vector lies in ℝⁿ",
			"vec⟨n⟩(&0, λi:num. &0)",
			By(vec_space.VecDef))
		signed := a.Have(
			"so the signed permutation with sign −1 preserves integrability and the integral",
			"complex_integrable(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    λx:(num → real). f(«signedNegation»(x))) ∧ "+
				"complex_measure_integral(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    λx:(num → real). f(«signedNegation»(x))) = "+
				"complex_measure_integral(«space», borel_sets(euclidean_topology(n)), product_lebesgue(n), f)",
			ByArith(
				Normalized,
				identity,
				noShift,
				integrable,
				At(
					SignedPermutationChangeOfVariables,
					n,
					a.TermAs[Fun[Nat, Nat]]("identity_map"),
					a.TermAs[Real]("-&1"),
					a.TermAs[Fun[Nat, Real]]("λi:num. &0"),
					f)))
		agree := a.Have(
			"on ℝⁿ that signed permutation is the negation",
			Statement{
				Binders:    "∀x:(num → real).",
				Hypotheses: []string{"x ∈ «space»"},
				Conclusion: "(λx:(num → real). f(«signedNegation»(x)))(x) = (λx:(num → real). f(λi:num. -x(i)))(x)",
			},
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				inSpace := b.Assume()
				padded := b.Have(
					"x vanishes from index n on",
					"vec⟨n⟩(&0, x)",
					BySets(inSpace))
				coordinatewise := b.Have(
					"the two vectors agree coordinatewise",
					"«signedNegation»(x) = (λi:num. -x(i))",
					Funext(),
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Cases(c.Term("i < n"))
						c.When(
							"below n the inverse of the identity fixes i, and the coordinate is −x(i)",
							func(d *Argument, below Fact) {
								inRows := d.Have(
									"i is an index below n",
									"i ∈ {i:num | i < n}",
									BySets(below))
								fixed := d.Have(
									"the inverse of the identity fixes i",
									"inverse_on({i:num | i < n}, identity_map, i) = i",
									By(inRows, At(functions.InverseOnIdentity.Inst[Nat](), rows, i)))
								d.Show(
									"so the coordinate is −x(i)",
									ByArith(Normalized, below, fixed))
							})
						c.Otherwise(
							"from n on both coordinates vanish",
							func(d *Argument, beyond Fact) {
								zero := d.Have(
									"x(i) is 0",
									"x(i) = &0",
									By(beyond, padded, vec_space.VecDef, nat_order.NotLessThan))
								d.Show(
									"so both coordinates are 0",
									ByArith(Normalized, beyond, zero))
							})
					}))
				b.Show(
					"so f takes one value at the two vectors",
					By(coordinatewise))
			}))
		a.Show(
			"negation preserves integrability and the integral",
			By(
				agree,
				signed,
				integrable,
				product_coordinates.ProductLebesgueMeasureOn.At(n),
				At(
					complex_measure_integral.ComplexIntegrableEqOn.Inst[point](),
					a.TermAs[Set[point]]("«space»"),
					a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(n))"),
					a.TermAs[Fun[Set[point], ExtendedNonnegReal]]("product_lebesgue(n)"),
					a.TermAs[Fun[point, Complex]]("λx:(num → real). f(«signedNegation»(x))"),
					a.TermAs[Fun[point, Complex]]("λx:(num → real). f(λi:num. -x(i))"))))
	}),
})}
