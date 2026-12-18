package finite_probability

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteProductL2 — a finite product of probability distributions has total mass one and
// factors the expectation of an observable of one coordinate times one of another, and over
// any finite sample with nonnegative weights a complex table satisfies the weighted L²
// triangle inequality and a second-moment tail bound: summing over the assignments one
// coordinate at a time turns the sum of products into the product of the coordinate sums,
// which gives the mass and, with the factors at the two coordinates reweighted by the
// observables, the expectation; along an enumeration of the sample the weighted moduli form
// a Euclidean vector, whose triangle inequality is the L² one, and on the exceptional set
// r² is at most |f|².
var FiniteProductL2 = finiteProductL2Thm{family.Add(registry.ProofEntry{
	Name: "FiniteProductL2",
	Key:  "prop_fbc0e1889a342dd6",
	Reading: "Finite product probabilities have total mass one and factor " +
		"expectations for distinct coordinates. Complex tables satisfy the " +
		"weighted L² triangle inequality and a second-moment tail bound.",
	Build: family.Sections(Statement{
		Binders: "∀K:set(I). " +
			"∀X:(I → set(A)). " +
			"∀p:(I → A → real). " +
			"∀a:(I → A). " +
			"∀Y:set(I → A). " +
			"∀w:((I → A) → real). " +
			"∀f g:((I → A) → complex). " +
			"∀r:real.",
		Hypotheses: []string{
			"finite(K)",
			"∀i:I. i ∈ K ⇒ finite(X(i)) ∧ (∀x:A. x ∈ X(i) ⇒ &0 ≤ p(i, x)) ∧ Σ_{x∈X(i)} p(i, x) = &1",
			"Y = indexed_functions(K, a, X)",
			"w = λy:(I → A). real_product(K, λi:I. p(i, y(i)))",
			"&0 < r",
		},
		Conclusion: "Σ_{y∈Y} w(y) = &1 ∧ " +
			"(∀i j:I. ∀u v:(A → real). " +
			"    i ∈ K ∧ j ∈ K ∧ i ≠ j ⇒ " +
			"    Σ_{y∈Y} w(y) * u(y(i)) * v(y(j)) = " +
			"    (Σ_{x∈X(i)} p(i, x) * u(x)) * Σ_{x∈X(j)} p(j, x) * v(x)) ∧ " +
			"real_sqrt(Σ_{y∈Y} w(y) * |f(y) + g(y)| ^ 2) ≤ " +
			"real_sqrt(Σ_{y∈Y} w(y) * |f(y)| ^ 2) + real_sqrt(Σ_{y∈Y} w(y) * |g(y)| ^ 2) ∧ " +
			"r ^ 2 * (Σ_{y∈{x:I → A | x ∈ Y ∧ r ≤ |f(x)|}} w(y)) ≤ Σ_{y∈Y} w(y) * |f(y)| ^ 2",
	}, finiteProductL2Sections),
})}

// outcome is the type of an assignment of a value to each coordinate.
type outcome = Fun[I, A]

func finiteProductL2Sections(ctx *Script, headline string) *GoalStackNode {
	expectation := ctx.Lemma(Statement{
		Binders: "∀K:set(I). " +
			"∀X:(I → set(A)). " +
			"∀p:(I → A → real). " +
			"∀a:(I → A). " +
			"∀Y:set(I → A). " +
			"∀w:((I → A) → real). " +
			"∀i j:I. " +
			"∀u v:(A → real).",
		Hypotheses: []string{
			"finite(K)",
			"∀i:I. i ∈ K ⇒ finite(X(i)) ∧ (∀x:A. x ∈ X(i) ⇒ &0 ≤ p(i, x)) ∧ Σ_{x∈X(i)} p(i, x) = &1",
			"Y = indexed_functions(K, a, X)",
			"w = λy:(I → A). real_product(K, λi:I. p(i, y(i)))",
			"i ∈ K",
			"j ∈ K",
			"i ≠ j",
		},
		Conclusion: "Σ_{y∈Y} w(y) * u(y(i)) * v(y(j)) = " +
			"(Σ_{x∈X(i)} p(i, x) * u(x)) * Σ_{x∈X(j)} p(j, x) * v(x)",
	}, distinctCoordinateExpectation)
	triangle := ctx.Lemma(Statement{
		Binders:    "∀Y:set(B). ∀w:(B → real). ∀f g:(B → complex).",
		Hypotheses: []string{"finite(Y)", "∀y:B. y ∈ Y ⇒ &0 ≤ w(y)"},
		Conclusion: "real_sqrt(Σ_{y∈Y} w(y) * |f(y) + g(y)| ^ 2) ≤ " +
			"real_sqrt(Σ_{y∈Y} w(y) * |f(y)| ^ 2) + real_sqrt(Σ_{y∈Y} w(y) * |g(y)| ^ 2)",
	}, weightedTriangle)
	tail := ctx.Lemma(Statement{
		Binders:    "∀Y:set(B). ∀w:(B → real). ∀f:(B → complex). ∀r:real.",
		Hypotheses: []string{"finite(Y)", "∀y:B. y ∈ Y ⇒ &0 ≤ w(y)", "&0 < r"},
		Conclusion: "r ^ 2 * (Σ_{y∈{x:B | x ∈ Y ∧ r ≤ |f(x)|}} w(y)) ≤ Σ_{y∈Y} w(y) * |f(y)| ^ 2",
	}, weightedTail)
	return ctx.Theorem(headline, func(
		arg *Argument, K *Expr[Set[I]], X *Arrow[I, Set[A]], p *Arrow2[I, A, Real],
		a *Arrow[I, A], Y *Expr[Set[outcome]], w *Arrow[outcome, Real], f, g *Arrow[outcome, Complex],
		r *Expr[Real], finiteIndices, probabilities, outcomes, weights, positiveThreshold Fact,
	) {
		finiteFactors := arg.Have(
			"each coordinate has finitely many values",
			"∀k:I. k ∈ K ⇒ finite(X(k))",
			By(probabilities))
		finiteY := arg.Have(
			"the sample space is finite",
			"finite(Y)",
			By(
				Normalized,
				finiteIndices,
				finiteFactors,
				outcomes,
				indexed_functions.IndexedFunctionsFinite.At(K, a, X)))
		nonnegative := arg.Have(
			"each sample has nonnegative weight",
			"∀y:(I → A). y ∈ Y ⇒ &0 ≤ w(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[outcome]("y")
				sample := b.Assume()
				factors := b.Have(
					"each factor of this sample weight is nonnegative",
					"∀k:I. k ∈ K ⇒ &0 ≤ p(k, y(k))",
					Derive(func(c *Argument) {
						k := c.FixAs[I]("k")
						indexed := c.Assume()
						c.Show(
							"the sample coordinate lies among the values of its factor",
							By(
								indexed,
								sample,
								outcomes,
								probabilities.At(k),
								indexed_functions.IndexedFunctionsCoordinate.At(K, a, X, k, y)))
					}))
				b.Show(
					"a finite product of nonnegative weights is nonnegative",
					By(
						Normalized,
						factors,
						weights,
						real_product.Nonneg.At(K, b.TermAs[Fun[I, Real]]("λk:I. p(k, y(k))"))))
			}))
		arg.Show(
			"total mass, distinct-coordinate expectations, and the weighted bounds",
			SplitConjAll(
				Case(
					"normalization of each coordinate gives total mass one",
					Derive(func(b *Argument) {
						mass := b.Have(
							"the total mass is the product of the coordinate masses",
							"(Σ_{y∈Y} w(y)) = Π_{k∈K} Σ_{x∈X(k)} p(k, x)",
							By(finiteIndices, finiteFactors, outcomes, weights, real_product.IndexedProductsSum.At(K, X, a, p)))
						b.Show(
							"each coordinate mass is one",
							By(probabilities, mass, real_product.EqOne))
					})),
				Case(
					"the two-coordinate expectation factors",
					Derive(func(b *Argument) {
						i := b.FixAs[I]("i")
						j := b.FixAs[I]("j")
						u := b.FixAs[Fun[A, Real]]("u")
						v := b.FixAs[Fun[A, Real]]("v")
						distinguished := b.Assume()
						b.Show(
							"the expectation lemma at these coordinates and observables",
							By(
								finiteIndices,
								probabilities,
								outcomes,
								weights,
								distinguished,
								At(expectation, K, X, p, a, Y, w, i, j, u, v)))
					})),
				Case(
					"the weighted triangle inequality",
					By(finiteY, nonnegative, triangle)),
				Case(
					"the second-moment tail bound",
					By(finiteY, nonnegative, positiveThreshold, tail))))
	})
}

// distinctCoordinateExpectation proves the expectation lemma: reweighting the factors at i and
// j by u and v makes each sample weight carry u(y(i)) * v(y(j)), and summing the reweighted
// product over the assignments factors it into the coordinate sums, all of them one but two.
func distinctCoordinateExpectation(
	arg *Argument, K *Expr[Set[I]], X *Arrow[I, Set[A]], p *Arrow2[I, A, Real], a *Arrow[I, A],
	Y *Expr[Set[outcome]], w *Arrow[outcome, Real], i, j *Expr[I], u, v *Arrow[A, Real],
	finiteK, probabilities, outcomes, weights, inI, inJ, distinct Fact,
) {
	finiteFactors := arg.Have(
		"each coordinate has finitely many values",
		"∀k:I. k ∈ K ⇒ finite(X(k))",
		By(probabilities))
	q, qDef := arg.LetAs[Fun2[I, A, Real]]("q",
		"λk:I. λx:A. p(k, x) * COND(k = i, u(x), COND(k = j, v(x), &1))")
	jointWeights := arg.Have(
		"the modified product is the sample weight times the two observables",
		"∀y:(I → A). (Π_{k∈K} q(k, y(k))) = w(y) * u(y(i)) * v(y(j))",
		Derive(func(c *Argument) {
			c.FixAs[outcome]("y")
			m, mDef := c.LetAs[Fun[I, Real]]("m",
				"λk:I. COND(k = i, u(y(k)), COND(k = j, v(y(k)), &1))")
			factors := c.Have(
				"the reweighted factor is the original weight times the multiplier",
				"∀k:I. q(k, y(k)) = p(k, y(k)) * m(k)",
				By(qDef, mDef))
			product := c.Have(
				"the product of the modified factors splits into weight and multipliers",
				"(Π_{k∈K} q(k, y(k))) = w(y) * (Π_{k∈K} m(k))",
				By(
					factors,
					finiteK,
					weights,
					real_product.Congruence.At(K, c.TermAs[Fun[I, Real]]("λk:I. q(k, y(k))"),
						c.TermAs[Fun[I, Real]]("λk:I. p(k, y(k)) * m(k)")),
					real_product.Pointwise.At(K, c.TermAs[Fun[I, Real]]("λk:I. p(k, y(k))"), m)))
			unit := c.Have(
				"the multiplier is one away from the two marked coordinates",
				"∀k:I. k ∈ K ∧ k ≠ i ∧ k ≠ j ⇒ m(k) = &1",
				By(mDef))
			multipliers := c.Have(
				"the multiplier product is the product of the two observables",
				"(Π_{k∈K} m(k)) = u(y(i)) * v(y(j))",
				By(inI, inJ, distinct, unit, mDef, real_product.TwoFactors.At(K, i, j, m)))
			associated := c.Have(
				"the two observables multiply the sample weight",
				"w(y) * (u(y(i)) * v(y(j))) = w(y) * u(y(i)) * v(y(j))",
				ByArith())
			c.Show(
				"multiply the sample weight by the observed values",
				By(product, multipliers, associated))
		}))
	qAtI := arg.Have(
		"the first coordinate is weighted by its first observable",
		"∀x:A. q(i, x) = p(i, x) * u(x)",
		By(qDef))
	qAtJ := arg.Have(
		"the second coordinate is weighted by its second observable",
		"∀x:A. q(j, x) = p(j, x) * v(x)",
		By(qDef, distinct))
	others := arg.Have(
		"every remaining coordinate retains its unit mass",
		"∀k:I. k ∈ K ∧ k ≠ i ∧ k ≠ j ⇒ (Σ_{x∈X(k)} q(k, x)) = &1",
		Derive(func(c *Argument) {
			k := c.FixAs[I]("k")
			other := c.Conjuncts(
				c.Assume(),
				"the coordinate is active",
				"it is distinct from the first",
				"it is distinct from the second")
			same := c.Have(
				"the modified weight equals the original weight at this coordinate",
				"∀x:A. q(k, x) = p(k, x)",
				By(qDef, other[1], other[2], real_ring.MulRightId))
			c.Show(
				"sum the original normalized weights",
				By(
					Normalized,
					other[0],
					probabilities.At(k),
					same,
					real_sum.CongruenceEverywhere.At(X.Apply(k),
						c.TermAs[Fun[A, Real]]("q(k)"), c.TermAs[Fun[A, Real]]("p(k)"))))
		}))
	twoMeans := arg.Have(
		"the modified coordinate sums multiply to the two prescribed means",
		"(Π_{k∈K} Σ_{x∈X(k)} q(k, x)) = (Σ_{x∈X(i)} p(i, x) * u(x)) * (Σ_{x∈X(j)} p(j, x) * v(x))",
		Derive(func(c *Argument) {
			twoSums := c.Have(
				"the other coordinate sums are all one",
				"(Π_{k∈K} Σ_{x∈X(k)} q(k, x)) = (Σ_{x∈X(i)} q(i, x)) * (Σ_{x∈X(j)} q(j, x))",
				By(
					inI,
					inJ,
					distinct,
					others,
					real_product.TwoFactors.At(K, i, j,
						c.TermAs[Fun[I, Real]]("λk:I. Σ_{x∈X(k)} q(k, x)"))))
			c.Show(
				"the two modified sums are the observed means",
				By(
					twoSums,
					qAtI,
					qAtJ,
					real_sum.CongruenceEverywhere.At(X.Apply(i),
						c.TermAs[Fun[A, Real]]("q(i)"), c.TermAs[Fun[A, Real]]("λx:A. p(i, x) * u(x)")),
					real_sum.CongruenceEverywhere.At(X.Apply(j),
						c.TermAs[Fun[A, Real]]("q(j)"), c.TermAs[Fun[A, Real]]("λx:A. p(j, x) * v(x)"))))
		}))
	total := arg.Have(
		"summing the modified weights gives the product of the modified coordinate sums",
		"(Σ_{y∈Y} Π_{k∈K} q(k, y(k))) = Π_{k∈K} Σ_{x∈X(k)} q(k, x)",
		By(finiteK, finiteFactors, outcomes, real_product.IndexedProductsSum.At(K, X, a, q)))
	arg.Show(
		"the joint expectation is the product of the two coordinate means",
		By(
			jointWeights,
			twoMeans,
			total,
			real_sum.CongruenceEverywhere.At(Y,
				arg.TermAs[Fun[outcome, Real]]("λy:(I → A). w(y) * u(y(i)) * v(y(j))"),
				arg.TermAs[Fun[outcome, Real]]("λy:(I → A). Π_{k∈K} q(k, y(k))"))))
}

// weightedTriangle proves the weighted L² triangle inequality: along an enumeration of the sample
// the weighted moduli are a Euclidean vector, whose norm is the weighted second-moment root.
func weightedTriangle(
	arg *Argument,
	Y *Expr[Set[B]],
	w *Arrow[B, Real],
	f, g *Arrow[B, Complex],
	finiteY, nonnegative Fact,
) {
	e, enumeration := arg.ObtainAs[Fun[Nat, B]](
		"enumerate the sample without repetition",
		"∃e:(num → B). "+
			"    (∀k:num. k < card(Y) ⇒ e(k) ∈ Y) ∧ "+
			"    (∀y:B. y ∈ Y ⇒ ∃k:num. k < card(Y) ∧ e(k) = y) ∧ "+
			"    injective_on({k:num | k < card(Y)}, e)",
		By(finiteY, num_segment.FiniteEnumeration.At(Y)),
		Named("e"))
	image := arg.Have(
		"the enumeration has exactly the sample as its image",
		"image(e, {k:num | k < card(Y)}) = Y",
		BySets(enumeration))
	_, coordinateDef := arg.LetAs[Fun2[Fun[B, Complex], Nat, Real]]("P",
		"λh:(B → complex). λk:num. real_sqrt(w(e(k))) * |h(e(k))|")
	weightAtIndex := arg.Have(
		"every listed sample weight is nonnegative",
		"∀k:num. k < card(Y) ⇒ &0 ≤ w(e(k))",
		By(enumeration, nonnegative))
	diagonal := arg.Have(
		"the square of each coordinate is the weighted square of the modulus",
		"∀h:(B → complex). ∀k:num. k < card(Y) ⇒ P(h, k) * P(h, k) = w(e(k)) * |h(e(k))| ^ 2",
		Derive(func(b *Argument) {
			b.FixAs[Fun[B, Complex]]("h")
			k := b.FixAs[Nat]("k")
			listed := b.Assume()
			square := b.Have(
				"square the two factors of the coordinate",
				"P(h, k) * P(h, k) = real_sqrt(w(e(k))) ^ 2 * |h(e(k))| ^ 2",
				ByArith(coordinateDef))
			b.Show(
				"the square of the weight root is the weight",
				By(square, listed, weightAtIndex.At(k), real_sqrt.SqrtPowTwo.At(w.Apply(b.TermAs[B]("e(k)")))))
		}))
	n := arg.TermAs[Nat]("card(Y)")
	rangeBelow := arg.TermAs[Set[Nat]]("{k:num | k < card(Y)}")
	norm := arg.Have(
		"the Euclidean norm is the weighted second-moment root",
		"∀h:(B → complex). ‖P(h)‖_(card(Y)) = real_sqrt(Σ_{y∈Y} w(y) * |h(y)| ^ 2)",
		Derive(func(b *Argument) {
			h := b.FixAs[Fun[B, Complex]]("h")
			composed := b.Have(
				"reindex the weighted squares by the injective enumeration",
				"(Σ_{y∈Y} w(y) * |h(y)| ^ 2) = real_sum({k:num | k < card(Y)}, (λy:B. w(y) * |h(y)| ^ 2) ∘ e)",
				By(
					enumeration,
					image,
					real_sum.Image.At(rangeBelow, e, b.TermAs[Fun[B, Real]]("λy:B. w(y) * |h(y)| ^ 2"))))
			reindexed := b.Simplified(composed, Fwd(functions.ComposeApply))
			b.Show(
				"insert the squares of the coordinates into the Euclidean norm",
				Simp(Fwd(euclidean.VecNormDef), Fwd(euclidean.DotIsSum)),
				By(
					diagonal.At(h),
					reindexed,
					real_sum.Congruence.At(rangeBelow, b.TermAs[Fun[Nat, Real]]("λk:num. P(h, k) * P(h, k)"),
						b.TermAs[Fun[Nat, Real]]("λk:num. w(e(k)) * |h(e(k))| ^ 2"))))
		}))
	pointwise := arg.Have(
		"the squared coordinate for the sum is bounded by the square of the coordinate sum",
		Statement{Binders: "∀k:num.", Hypotheses: []string{"k < card(Y)"},
			Conclusion: "P(λy:B. f(y) + g(y), k) * P(λy:B. f(y) + g(y), k) ≤ " +
				"vec_add(real_add, P(f), P(g), k) * vec_add(real_add, P(f), P(g), k)"},
		Derive(func(b *Argument) {
			k := b.FixAs[Nat]("k")
			listed := b.Assume()
			z, t := f.Apply(b.TermAs[B]("e(k)")), g.Apply(b.TermAs[B]("e(k)"))
			scalar := b.TermAs[Real]("real_sqrt(w(e(k)))")
			magnitude := b.TermAs[Real]("|f(e(k)) + g(e(k))|")
			zt := b.TermAs[Complex]("f(e(k)) + g(e(k))")
			scalarNonneg := b.Have(
				"the square root of the sample weight is nonnegative",
				"&0 ≤ real_sqrt(w(e(k)))",
				By(listed, weightAtIndex.At(k), real_sqrt.SqrtNonneg.At(w.Apply(b.TermAs[B]("e(k)")))))
			coordinateLe := b.Have(
				"multiply the modulus triangle inequality by the weight root",
				"P(λy:B. f(y) + g(y), k) ≤ vec_add(real_add, P(f), P(g), k)",
				ByArith(
					coordinateDef,
					scalarNonneg,
					complex_abs.AbsTriangle.At(z, t),
					real_order_ring.LessEqMulLeft.At(scalar, magnitude, b.TermAs[Real]("|f(e(k))| + |g(e(k))|")),
					vec_space.VecAddDef))
			coordinateNonneg := b.Have(
				"the weighted modulus is nonnegative",
				"&0 ≤ P(λy:B. f(y) + g(y), k)",
				ByArith(
					coordinateDef,
					scalarNonneg,
					complex_abs.AbsNonneg.At(zt),
					real_order_ring.LessEqMulLeft.At(scalar, b.TermAs[Real]("&0"), magnitude)))
			b.Show(
				"squaring preserves the order on nonnegative coordinates",
				By(
					coordinateNonneg,
					coordinateLe,
					real_pow.PowMonoBase.At(
						b.TermAs[Real]("P(λy:B. f(y) + g(y), k)"),
						b.TermAs[Real]("vec_add(real_add, P(f), P(g), k)"), b.TermAs[Nat]("2")),
					real_pow.PowTwo))
		}))
	sumModulus := arg.VecAt[Real](n, "P(λy:B. f(y) + g(y))")
	u, v := arg.VecAt[Real](n, "P(f)"), arg.VecAt[Real](n, "P(g)")
	squares := arg.Have(
		"sum the coordinate inequalities",
		"‖P(λy:B. f(y) + g(y))‖_(card(Y)) ^ 2 ≤ "+
			"Σ_{k<card(Y)} vec_add(real_add, P(f), P(g), k) * vec_add(real_add, P(f), P(g), k)",
		Simp(Fwd(euclidean.NormPow2), Fwd(euclidean.DotIsSum)),
		By(pointwise, real_sum.Monotone, num_segment.FiniteBelowStrict))
	comparison := arg.Have(
		"the norm of the weighted moduli of the sum is at most the norm of the coordinate sum",
		"‖P(λy:B. f(y) + g(y))‖_(card(Y)) ≤ ‖vec_add(real_add, P(f), P(g))‖_(card(Y))",
		Simp(Fwd(euclidean.VecNormDef), Fwd(euclidean.DotIsSum)),
		By(
			squares,
			real_sqrt.SqrtLowerBound.At(arg.TermAs[Real]("‖P(λy:B. f(y) + g(y))‖_(card(Y))"),
				arg.TermAs[Real](
					"Σ_{k<card(Y)} vec_add(real_add, P(f), P(g), k) * vec_add(real_add, P(f), P(g), k)")),
			At(euclidean.VecNormDef, n, sumModulus),
			euclidean.DotIsSum.At(sumModulus, sumModulus)))
	arg.Show(
		"the Euclidean triangle inequality bounds the coordinate sum",
		ByArith(
			norm.At(arg.TermAs[Fun[B, Complex]]("λy:B. f(y) + g(y)")),
			norm.At(f),
			norm.At(g),
			comparison,
			euclidean.NormTriangle.At(u, v)))
}

// weightedTail proves the second-moment tail bound: on the exceptional set r² w(y) is at most
// w(y) |f(y)|², and the exceptional second moment is at most the whole one.
func weightedTail(
	arg *Argument,
	Y *Expr[Set[B]],
	w *Arrow[B, Real],
	f *Arrow[B, Complex],
	r *Expr[Real],
	finiteY, nonnegative, positive Fact,
) {
	exceptional := arg.TermAs[Set[B]]("{x:B | x ∈ Y ∧ r ≤ |f(x)|}")
	nonnegativeMoment := arg.Have(
		"each weighted square on the sample is nonnegative",
		"∀y:B. y ∈ Y ⇒ &0 ≤ w(y) * |f(y)| ^ 2",
		Derive(func(b *Argument) {
			y := b.FixAs[B]("y")
			sample := b.Assume()
			b.Show(
				"a nonnegative weight multiplies a nonnegative square",
				ByArith(
					sample,
					nonnegative.At(y),
					real_pow.PowTwoNonneg,
					real_order_ring.LessEqMulLeft.At(w.Apply(y), b.TermAs[Real]("&0"), b.TermAs[Real]("|f(y)| ^ 2"))))
		}))
	restricted := arg.Have(
		"the exceptional second moment is at most the whole sample's second moment",
		"(Σ_{y∈{x:B | x ∈ Y ∧ r ≤ |f(x)|}} w(y) * |f(y)| ^ 2) ≤ Σ_{y∈Y} w(y) * |f(y)| ^ 2",
		BySets(finiteY, nonnegativeMoment, real_sum.Subset))
	threshold := arg.Have(
		"the threshold squared times the weight is bounded by the weighted square on the exceptional set",
		"∀y:B. y ∈ {x:B | x ∈ Y ∧ r ≤ |f(x)|} ⇒ r ^ 2 * w(y) ≤ w(y) * |f(y)| ^ 2",
		Derive(func(b *Argument) {
			y := b.FixAs[B]("y")
			exceeds := b.Assume()
			b.Show(
				"the modulus is at least the positive threshold and the weight is nonnegative",
				ByArith(
					exceeds,
					positive,
					nonnegative.At(y),
					real_pow.PowMonoBase.At(r, b.TermAs[Real]("|f(y)|"), b.TermAs[Nat]("2")),
					real_order_ring.LessEqMulLeft.At(
						w.Apply(y), b.TermAs[Real]("r ^ 2"), b.TermAs[Real]("|f(y)| ^ 2"))))
		}))
	massBound := arg.Have(
		"sum the threshold bounds over the exceptional set",
		"(Σ_{y∈{x:B | x ∈ Y ∧ r ≤ |f(x)|}} r ^ 2 * w(y)) ≤ "+
			"Σ_{y∈{x:B | x ∈ Y ∧ r ≤ |f(x)|}} w(y) * |f(y)| ^ 2",
		By(finiteY, threshold, finite_set.FiniteRestrict, real_sum.Monotone))
	arg.Show(
		"pull out the constant squared threshold and compare with the full moment",
		ByArith(massBound, restricted, real_sum.ScalarLeft.At(arg.TermAs[Real]("r ^ 2"), w, exceptional)))
}
