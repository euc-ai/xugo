package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	fieldpkg "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

// wireRateLimits gives the limit laws the bit-rate comparison reads: a
// nonnegative scale keeps a bound by a maximum, a weighted sum of two
// convergent sequences converges, and a channel's cost divided by the index
// converges to its price at the rates, since the shared-bit price is fixed
// and its quotient by the index tends to zero.
func wireRateLimits(ctx *Script) (nonnegativeScale, weighted, channelRate *GoalStackNode) {
	nonnegativeScale = ctx.Lemma(Statement{
		Binders:    "∀k a b c h:real.",
		Hypotheses: []string{"&0 ≤ k", "a ≤ max(b, c) + h"},
		Conclusion: "k * a ≤ max(k * b + k * h, k * c + k * h)",
	}, func(arg *Argument, k, a, b, c, h *Expr[Real], nonnegative, bound Fact) {
		arg.Show(
			"a nonnegative scale preserves the two bounds",
			ByArith(nonnegative, bound))
	})
	weighted = ctx.Lemma(Statement{
		Binders:    "∀a b:(num → real). ∀x y p q:real.",
		Hypotheses: []string{"a ⟶ x", "b ⟶ y"},
		Conclusion: "(λn:num. p * a(n) + q * b(n)) ⟶ p * x + q * y",
	}, func(arg *Argument, a, b *Arrow[Nat, Real], x, y, p, q *Expr[Real], al, bl Fact) {
		first := arg.Have(
			"scale the first sequence",
			"(λn:num. p * a(n)) ⟶ p * x",
			By(al, real_sequences.LimitScale.At(a, x, p)))
		second := arg.Have(
			"scale the second sequence",
			"(λn:num. q * b(n)) ⟶ q * y",
			By(bl, real_sequences.LimitScale.At(b, y, q)))
		arg.Show(
			"add the two scaled limits",
			By(
				first,
				second,
				At(real_sequences.LimitAdd,
					arg.Term("λn:num. p * a(n)"), arg.Term("λn:num. q * b(n)"), arg.Term("p * x"), arg.Term("q * y"))))
	})
	channelRate = ctx.Lemma(Statement{
		Binders:    "∀a b c:(num → real). ∀x y z p q r w:real.",
		Hypotheses: []string{"a ⟶ x", "b ⟶ y", "c ⟶ z"},
		Conclusion: "(λn:num. p * a(n) + q * b(n) + r * c(n) + w * real_inv(&n)) ⟶ p * x + q * y + r * z",
	}, func(
		arg *Argument,
		a, b, c *Arrow[Nat, Real],
		x, y, z, p, q, r, w *Expr[Real],
		al, bl, cl Fact,
	) {
		pair := arg.Have(
			"the first two contributions converge to their weighted sum",
			"(λn:num. p * a(n) + q * b(n)) ⟶ p * x + q * y",
			By(al, bl, At(weighted, a, b, x, y, p, q)))
		third := arg.Have(
			"scale the third sequence",
			"(λn:num. r * c(n)) ⟶ r * z",
			By(cl, real_sequences.LimitScale.At(c, z, r)))
		three := arg.Have(
			"add the third contribution",
			"(λn:num. p * a(n) + q * b(n) + r * c(n)) ⟶ p * x + q * y + r * z",
			By(
				pair,
				third,
				At(
					real_sequences.LimitAdd,
					arg.Term("λn:num. p * a(n) + q * b(n)"),
					arg.Term("λn:num. r * c(n)"),
					arg.Term("p * x + q * y"),
					arg.Term("r * z"))))
		overhead := arg.Have(
			"a fixed multiple of the reciprocal tends to zero",
			"(λn:num. w * real_inv(&n)) ⟶ &0",
			ByArith(
				real_sequences.ReciprocalTendsToZero,
				At(real_sequences.LimitScale, arg.Term("λn:num. real_inv(&n)"), arg.Term("&0"), w)))
		arg.Show(
			"adding the vanishing overhead preserves the limit",
			ByArith(
				three,
				overhead,
				At(real_sequences.LimitAdd,
					arg.Term("λn:num. p * a(n) + q * b(n) + r * c(n)"), arg.Term("λn:num. w * real_inv(&n)"),
					arg.Term("p * x + q * y + r * z"), arg.Term("&0"))))
	})
	return
}

// The first inequality of joint motion is the cost of moving the legs.
// A zero interpolation fraction reads it without changing either placement.
func wireMotionBound(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀I:set(num). " +
			"∀T:site_tensor(A, num). " +
			"∀x y:(num → B).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, M, H)",
			"site_tensor_on(R, I, T)",
			"site_nonzero(R, T)",
			"∀i:num. i ∈ I ⇒ x(i) ∈ M ∧ y(i) ∈ M",
		},
		Conclusion: "H(site_group(R, T, x)) ≤ H(site_group(R, T, y)) + «MotionSum» / log(&2)",
		Abbrev: Abbrev{{
			Name: "MotionSum",
			Text: "Σ_{i∈I} price_distance(R, H, x(i), y(i)) * log(&card(T.labels(i)))",
		}},
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		I *Expr[Set[Nat]],
		T *Expr[site_tensor.SiteTensor[A, Nat]],
		x, y *Arrow[Nat, B],
		fieldRing, prices, onIndices, nonzero, placements Fact,
	) {
		metric := a.Have(
			"wire prices supply the metric on the sites",
			"metric_space(M, price_distance(R, H))",
			By(prices, At(spectral_prices.PriceMetric, R, M, H)))
		positive := a.Have(
			"the binary logarithm divisor is positive",
			"&0 < log(&2)",
			ByArith(real_exp_log.LogPos.At(a.TermAs[Real]("&2"))))
		stationary := a.Have(
			"every leg stays at its source at fraction zero",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ I"},
				Conclusion: "x(i) ∈ M ∧ " +
					"y(i) ∈ M ∧ " +
					"x(i) ∈ M ∧ " +
					"price_distance(R, H, x(i), x(i)) = &0 * price_distance(R, H, x(i), y(i)) ∧ " +
					"price_distance(R, H, x(i), y(i)) = (&1 - &0) * price_distance(R, H, x(i), y(i))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				active := b.Assume()
				b.Show(
					"the distance from a point to itself vanishes",
					ByArith(active, placements.At(i), Read(metric_space.DistSelf, metric).At(x.Apply(i))))
			}))
		fraction := a.Have(
			"zero is an admissible interpolation fraction",
			"&0 ≤ &0 ∧ &0 ≤ &1",
			ByArith())
		motion := a.Have(
			"joint motion bounds the absolute price change in natural units",
			"|H(site_group(R, T, x)) - H(site_group(R, T, y))| * log(&2) ≤ «MotionSum» ∧ "+
				"H(site_group(R, T, x)) ≤ (&1 - &0) * H(site_group(R, T, x)) + &0 * H(site_group(R, T, y))",
			By(
				fieldRing,
				prices,
				onIndices,
				nonzero,
				stationary,
				fraction,
				At(tensor_spectrum_geometry.JointMotion, R, M, H, I, T, x, y, x, a.Term("&0"))))
		a.Show(
			"divide the signed change by log two",
			ByArith(motion, positive))
	})
}

type wireLabelLaws struct {
	numberValue, numberInjective, diagonalLabels, diagonalCoefficients *GoalStackNode
	wireChoice, productCard                                            *GoalStackNode
}

func wireLabels(ctx *Script) wireLabelLaws {
	var labels wireLabelLaws
	labels.numberValue = ctx.Lemma(Statement{
		Binders:    "∀p:num. ∀l:(num → num).",
		Hypotheses: []string{"l ∈ number_labels(p)"},
		Conclusion: "l(0) < p ∧ l = number_label(l(0))",
	}, func(a *Argument, p *Expr[Nat], l *Arrow[Nat, Nat], numbered Fact) {
		k, label := a.ObtainAs[Nat](
			"read the number carried by the label",
			"∃k:num. k < p ∧ l = number_label(k)",
			BySets(numbered),
			Named("k"))
		a.Show(
			"the first coordinate recovers the number",
			ByArith(label, site_tensor.NumberLabelDef.At(k, a.TermAs[Nat]("0"))))
	})
	labels.numberInjective = ctx.Lemma("∀m n:num. number_label(m) = number_label(n) ⇔ m = n",
		func(a *Argument, m, n *Expr[Nat]) {
			a.Iff()
			a.Forward(
				"equal labels carry the same number",
				func(b *Argument, same Fact) {
					entries := b.Have(
						"read both labels at zero",
						"number_label(m, 0) = number_label(n, 0)",
						By(Normalized, same))
					b.Show(
						"the entries give the original numbers",
						ByArith(
							entries,
							site_tensor.NumberLabelDef.At(m, b.TermAs[Nat]("0")),
							site_tensor.NumberLabelDef.At(n, b.TermAs[Nat]("0"))))
				})
			a.Backward(
				"the label is determined by the number",
				func(b *Argument, same Fact) {
					b.Show(
						"apply the same label map",
						By(Normalized, same))
				})
		})
	labels.diagonalLabels = ctx.Lemma(
		"∀R:ring_ops(A). ∀I:set(num). ∀L:set(num → num). ∀i:num. "+
			"    site_diagonal(R, I, L).labels(i) = COND(i ∈ I, L, {λk:num. 0})",
		func(
			a *Argument,
			R *Expr[module_record.RingOps[A]],
			I *Expr[Set[Nat]],
			L *Expr[Set[Fun[Nat, Nat]]],
			i *Expr[Nat],
		) {
			a.Show(
				"the diagonal uses L on its indices and the unit label elsewhere",
				Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteLabelsDef)),
				Refl())
		})
	labels.diagonalCoefficients = ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀L:set(num → num). ∀y:(num → num → num).",
		Conclusion: "site_diagonal(R, I, L).coeff(y) = " +
			"COND(∃l:(num → num). l ∈ L ∧ y = «DiagChoice»(I, l), R.one, R.zero)",
		Abbrev: Abbrev{
			{Name: "DiagChoice", Text: "λI:set(num). λl:(num → num). λi:num. COND(i ∈ I, l, λk:num. 0)"},
		},
	},
		func(
			a *Argument,
			R *Expr[module_record.RingOps[A]],
			I *Expr[Set[Nat]],
			L *Expr[Set[Fun[Nat, Nat]]],
			y *Expr[Fun2[Nat, Nat, Nat]],
		) {
			a.Show(
				"each constant choice on the diagonal contributes one",
				Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
				Refl())
		})
	labels.wireChoice = ctx.Lemma(Statement{
		Binders:    "∀R:ring_ops(A). ∀i j:num. ∀L:set(num → num). ∀y:(num → num → num).",
		Hypotheses: []string{"∀k:num. y(k) ∈ site_diagonal(R, {i, j}, L).labels(k)"},
		Conclusion: "y(i) ∈ L ∧ " +
			"y(j) ∈ L ∧ " +
			"site_diagonal(R, {i, j}, L).coeff(y) = COND(y(i) = y(j), R.one, R.zero)",
		Abbrev: Abbrev{
			{Name: "DiagChoice", Text: "λI:set(num). λl:(num → num). λi:num. COND(i ∈ I, l, λk:num. 0)"},
		},
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		i, j *Expr[Nat],
		L *Expr[Set[Fun[Nat, Nat]]],
		y *Expr[Fun2[Nat, Nat, Nat]],
		choice Fact,
	) {
		ends := a.TermAs[Set[Nat]]("{i, j}")
		labelsAtEnds := a.Have(
			"both ends of the wire take a label of L",
			"y(i) ∈ L ∧ y(j) ∈ L",
			BySets(choice.At(i), choice.At(j)))
		offEnds := a.Have(
			"all other positions take the unit label",
			"∀k:num. k ∉ {i, j} ⇒ y(k) = λl:num. 0",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				outside := b.Assume()
				b.Show(
					"read the diagonal labels off the wire",
					BySets(choice.At(k), outside))
			}))
		constant := a.Have(
			"a diagonal choice is exactly a choice that agrees at the ends",
			"(∃l:(num → num). l ∈ L ∧ y = «DiagChoice»({i, j}, l)) ⇔ y(i) = y(j)",
			BySets(labelsAtEnds, offEnds))
		a.Show(
			"the coefficient is the indicator that the labels agree",
			By(labelsAtEnds, constant, At(labels.diagonalCoefficients, R, ends, L, y)))
	})
	labels.productCard = ctx.Lemma(Statement{
		Binders:    "∀R:ring_ops(A). ∀T U:site_tensor(A, num). ∀i:num.",
		Hypotheses: []string{"finite(T.labels(i))", "finite(U.labels(i))"},
		Conclusion: "card(site_product(R, T, U).labels(i)) = card(T.labels(i)) * card(U.labels(i))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		T, U *Expr[site_tensor.SiteTensor[A, Nat]],
		i *Expr[Nat],
		finiteT, finiteU Fact,
	) {
		a.Show(
			"the count of pairs multiplies the two label counts",
			Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
			By(finiteT, finiteU, At(site_tensor.LabelPairsCard, a.Term("T.labels(i)"), a.Term("U.labels(i)"))))
	})
	return labels
}

// wireIntegerSum reads the signed factorization in the field's ring.
// The integer map preserves the coefficient sum in every characteristic.
func wireIntegerSum(ctx *Script, labels wireLabelLaws) (labelSum, indicator *GoalStackNode) {
	plain := ctx.Lemma(Statement{
		Binders:    "∀R:ring_ops(A). ∀p:num. ∀f g:(num → int).",
		Hypotheses: []string{"comm_ring_on(R)"},
		Conclusion: "integer_map(R, Σ_{s<p} int_mul(f(s), g(s))) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    {s:num | s < p}, " +
			"    λs:num. R.mul(integer_map(R, f(s)), integer_map(R, g(s))))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		p *Expr[Nat],
		f, g *Arrow[Nat, Int],
		ring Fact,
	) {
		rng := a.TermAs[Set[Nat]]("{s:num | s < p}")
		hom := Read(characteristic_zero.IntegerMapHom, ring)
		mapped := a.Have(
			"pass the integer map through the sum",
			"integer_map(R, Σ_{s<p} int_mul(f(s), g(s))) = "+
				"module_sum(R.add, R.zero, {s:num | s < p}, λs:num. integer_map(R, int_mul(f(s), g(s))))",
			By(
				num_segment.FiniteBelowStrict.At(p),
				Read(characteristic_zero.IntegerMapSum, ring).At(rng, a.Term("λs:num. int_mul(f(s), g(s))"))))
		products := a.Have(
			"each mapped product is the product of the images",
			"∀s:num. integer_map(R, int_mul(f(s), g(s))) = R.mul(integer_map(R, f(s)), integer_map(R, g(s)))",
			a.ForEach(func(s *Expr[Nat]) Action { return By(hom) }))
		a.Show(
			"replace the summands by products in the ring",
			By(
				mapped,
				products,
				At(finite_sum.ModuleSumCongruence,
					a.Term("R.add"), a.Term("R.zero"), rng, a.Term("λs:num. integer_map(R, int_mul(f(s), g(s)))"),
					a.Term("λs:num. R.mul(integer_map(R, f(s)), integer_map(R, g(s)))"))))
	})
	labelSum = ctx.Lemma(Statement{
		Binders:    "∀R:ring_ops(A). ∀p:num. ∀f g:(num → int).",
		Hypotheses: []string{"comm_ring_on(R)"},
		Conclusion: "integer_map(R, Σ_{s<p} int_mul(f(s), g(s))) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    number_labels(p), " +
			"    λl:(num → num). R.mul(integer_map(R, f(l(0))), integer_map(R, g(l(0)))))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		p *Expr[Nat],
		f, g *Arrow[Nat, Int],
		ring Fact,
	) {
		rng := a.TermAs[Set[Nat]]("{i:num | i < p}")
		image := a.Have(
			"the wire labels enumerate the numbers below p",
			"image(number_label, {i:num | i < p}) = number_labels(p)",
			BySets())
		injection := a.Have(
			"distinct numbers give distinct wire labels",
			"injective_on({i:num | i < p}, number_label)",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				y := b.FixAs[Nat]("y")
				sameLabel := b.Assume()
				b.Show(
					"agreement of the labels forces agreement of the numbers",
					By(sameLabel, At(labels.numberInjective, x, y)))
			}))
		inRing := a.Have(
			"the product weight of a number label lies in the ring",
			"∀i:num. "+
				"    R.mul(integer_map(R, f(number_label(i, 0))), integer_map(R, g(number_label(i, 0)))) ∈ "+
				"    R.carrier",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"multiply two images in the ring carrier",
					By(
						ring,
						At(characteristic_zero.IntegerMapInCarrier, R, b.Term("f(number_label(i, 0))")),
						At(characteristic_zero.IntegerMapInCarrier, R, b.Term("g(number_label(i, 0))")),
						Read(comm_ring.MulIn, ring).At(b.Term("integer_map(R, f(number_label(i, 0)))"),
							b.Term("integer_map(R, g(number_label(i, 0)))"))))
			}))
		reindexed := a.Have(
			"sum the label weights along their numbering",
			"module_sum(R.add, "+
				"    R.zero, "+
				"    number_labels(p), "+
				"    λl:(num → num). R.mul(integer_map(R, f(l(0))), integer_map(R, g(l(0))))) = "+
				"module_sum(R.add, "+
				"    R.zero, "+
				"    {i:num | i < p}, "+
				"    λi:num. R.mul(integer_map(R, f(number_label(i, 0))), integer_map(R, g(number_label(i, 0)))))",
			By(
				image,
				injection,
				inRing,
				num_segment.FiniteBelowStrict.At(p),
				Read(finite_sum.ModuleSumImage, Read(comm_ring.AddMonoidOn, ring)).At(rng, a.Term("number_label"),
					a.Term("λl:(num → num). R.mul(integer_map(R, f(l(0))), integer_map(R, g(l(0))))"))))
		readNumber := a.Have(
			"the first coordinate in a numbered label returns its index",
			"∀i:num. "+
				"    R.mul(integer_map(R, f(number_label(i, 0))), integer_map(R, g(number_label(i, 0)))) = "+
				"    R.mul(integer_map(R, f(i)), integer_map(R, g(i)))",
			a.ForEach(func(i *Expr[Nat]) Action {
				return By(Normalized, site_tensor.NumberLabelDef.At(i, a.TermAs[Nat]("0")))
			}))
		a.Show(
			"the integer factor sum is the weighted label sum",
			By(
				ring,
				reindexed,
				readNumber,
				At(plain, R, p, f, g),
				At(finite_sum.ModuleSumCongruence, a.Term("R.add"), a.Term("R.zero"), rng,
					a.Term(
						"λi:num. R.mul(integer_map(R, f(number_label(i, 0))), integer_map(R, g(number_label(i, 0))))"),
					a.Term("λi:num. R.mul(integer_map(R, f(i)), integer_map(R, g(i)))"))))
	})
	indicator = ctx.Lemma(Statement{
		Binders:    "∀R:ring_ops(A). ∀p:bool. ∀m n:int.",
		Hypotheses: []string{"comm_ring_on(R)", "COND(p, int_of_num(1), int_of_num(0)) = int_add(m, n)"},
		Conclusion: "COND(p, R.one, R.zero) = R.add(integer_map(R, m), integer_map(R, n))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		p *Expr[Bool],
		m, n *Expr[Int],
		ring, factorization Fact,
	) {
		hom := Read(characteristic_zero.IntegerMapHom, ring)
		a.Cases(p)
		a.When(
			"a diagonal entry maps from one",
			func(b *Argument, diagonal Fact) {
				b.Show(
					"apply the additive integer map to the factorization",
					By(Normalized, diagonal, factorization, hom))
			})
		a.Otherwise(
			"an off-diagonal entry maps from zero",
			func(b *Argument, offDiagonal Fact) {
				b.Show(
					"apply the additive integer map to the factorization",
					By(Normalized, offDiagonal, factorization, hom))
			})
	})
	return
}

// wireChannelTensor gives a coefficient array the labels of the input wires.
func wireChannelTensor(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀I:set(num). " +
			"∀U:site_tensor(A, num). " +
			"∀L:set(num → num). " +
			"∀F G:((num → num → num) → (num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)", "site_tensor_on(R, I, U)", "finite(L)",
			"∀y:(num → num → num). ∀l:(num → num). F(y, l) ∈ R.carrier ∧ G(y, l) ∈ R.carrier",
		},
		Conclusion: "∃T:site_tensor(A, num). " +
			"    site_tensor_on(R, I, T) ∧ " +
			"    T.labels = U.labels ∧ " +
			"    (∀y:(num → num → num). " +
			"        y ∈ indexed_functions(I, λi k:num. 0, T.labels) ⇒ " +
			"        T.coeff(y) = module_sum(R.add, R.zero, L, λl:(num → num). R.mul(F(y, l), G(y, l))))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		I *Expr[Set[Nat]],
		U *Expr[site_tensor.SiteTensor[A, Nat]],
		L *Expr[Set[Fun[Nat, Nat]]],
		F, G *Expr[Fun2[Fun2[Nat, Nat, Nat], Fun[Nat, Nat], A]],
		ring, input, finite, entries Fact,
	) {
		products := a.Have(
			"each product of entries lies in the ring",
			"∀y:(num → num → num). ∀l:(num → num). R.mul(F(y, l), G(y, l)) ∈ R.carrier",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				l := b.FixAs[Fun[Nat, Nat]]("l")
				b.Show(
					"closure under multiplication",
					By(entries.At(y, l), Read(comm_ring.MulIn, ring).At(b.Term("F(y, l)"), b.Term("G(y, l)"))))
			}))
		a.Take(a.TermAs[site_tensor.SiteTensor[A, Nat]](
			"site_tensor_of(U.labels, " +
				"    λy:(num → num → num). " +
				"        COND(y ∈ indexed_functions(I, λi k:num. 0, U.labels), " +
				"            module_sum(R.add, R.zero, L, λl:(num → num). R.mul(F(y, l), G(y, l))), " +
				"            R.zero))"))
		a.Do(Simp(
			Fwd(site_tensor.SiteTensorOnDef),
			Fwd(site_tensor.SiteLabelsDef),
			Fwd(site_tensor.SiteCoeffDef)))
		i := a.FixAs[Nat]("i")
		a.FixAs[Fun[Nat, Nat]]("label")
		a.FixAs[Fun2[Nat, Nat, Nat]]("y")
		a.Show(
			"the tensor keeps the input labels and uses zero outside their choices",
			By(
				Normalized,
				input,
				products,
				finite,
				At(site_tensor.OnFinite, R, I, U),
				At(site_tensor.OnLabelsFinite, R, I, U, i),
				At(site_tensor.OnOutside, R, I, U, i),
				Read(finite_sum.ModuleSumIn, Read(comm_ring.AddMonoidOn, ring)).At(
					L, a.Term("λl:(num → num). R.mul(F(y, l), G(y, l))"))))
	})
}

// When each factor reads only one endpoint, their sum is a restriction of
// the diagonal wire. The two gate factors meet at the wire's common label.
func wireChannelRestriction(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀I:set(num). " +
			"∀S:set(B). " +
			"∀T:site_tensor(A, num). " +
			"∀x:(num → B). " +
			"∀a b:B. " +
			"∀L:set(num → num). " +
			"∀F G:((num → num → num) → (num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"site_tensor_on(R, I, T)",
			"finite(S)",
			"image(x, I) ⊆ S",
			"a ∈ S",
			"b ∈ S",
			"finite(L)",
			"∀t:(num → num → num). ∀l:(num → num). F(t, l) ∈ R.carrier ∧ G(t, l) ∈ R.carrier",
			"∀t:(num → num → num). ∀l:(num → num). " +
				"    F(t, l) = F(«AtSite»(x, t, a), l) ∧ G(t, l) = G(«AtSite»(x, t, b), l)",
			"∀t:(num → num → num). " +
				"    t ∈ indexed_functions(I, λi k:num. 0, T.labels) ⇒ " +
				"    T.coeff(t) = module_sum(R.add, R.zero, L, λl:(num → num). R.mul(F(t, l), G(t, l)))",
		},
		Conclusion: "site_restriction(R, " +
			"    S, " +
			"    site_group(R, T, x), " +
			"    site_group(R, site_diagonal(R, «ChannelLegs», L), «ChannelPlacement»(a, b)))",
		Abbrev: Abbrev{
			{Name: "DiagChoice", Text: "λI:set(num). λl:(num → num). λi:num. COND(i ∈ I, l, λk:num. 0)"},
			{Name: "AtSite", Text: "λz:(num → B). λt:(num → num → num). λs:B. λi:num. " +
				"    COND(z(i) = s, t(i), λk:num. 0)"},
			{Name: "ChannelPlacement", Text: "λa b:B. λg:num. COND(g = 0, a, b)"},
			{Name: "ChannelLegs", Text: "{0, 1}"},
			{Name: "ChannelGate", Text: "λF G:((num → num → num) → (num → num) → A). " +
				"λg:num. " +
				"λt u:(num → num → num). " +
				"    COND(g = 0, F(t, u(0)), G(t, u(1)))"},
			{Name: "GateWeight", Text: "λt u:(num → num → num). R.mul(F(t, u(0)), G(t, u(1)))"},
			{Name: "GateProduct", Text: "λt u:(num → num → num). " +
				"    module_sum(R.mul, R.one, «ChannelLegs», λg:num. «ChannelGate»(F, G, g, t, u))"},
			{Name: "ChannelWire", Text: "site_diagonal(R, «ChannelLegs», L)"},
			{Name: "ChannelChoices", Text: "indexed_functions(«ChannelLegs», " +
				"    λi k:num. 0, " +
				"    «ChannelWire».labels)"},
			{Name: "Endpoints", Text: "«ChannelPlacement»(a, b)"},
		},
	}, func(arg *Argument, R *Expr[module_record.RingOps[A]], I *Expr[Set[Nat]], S *Expr[Set[B]], T *Expr[site_tensor.SiteTensor[A, Nat]],
		x *Arrow[Nat, B], a, b *Expr[B], L *Expr[Set[Fun[Nat, Nat]]],
		F, G *Expr[Fun2[Fun2[Nat, Nat, Nat], Fun[Nat, Nat], A]], ring, onIndices, finiteS, placed, aIn, bIn, finiteL,
		entries, local, coefficients Fact) {
		legs := arg.TermAs[Set[Nat]]("«ChannelLegs»")
		ends := arg.Term("«Endpoints»")
		wire := arg.Term("«ChannelWire»")
		wireChoices := arg.Term("«ChannelChoices»")
		finiteEnds := arg.Have(
			"the channel has a finite nonempty pair of ends",
			"finite(«ChannelLegs») ∧ «ChannelLegs» ≠ ∅",
			BySets(
				finite_set.FiniteInsert.At(arg.TermAs[Nat]("0"), arg.TermAs[Set[Nat]]("{1}")),
				finite_set.FiniteSing.At(arg.TermAs[Nat]("1"))))
		endsIn := arg.Have(
			"both ends are placed in the support",
			"image(«Endpoints», «ChannelLegs») ⊆ S",
			BySets(aIn, bIn))
		wireOn := arg.Have(
			"the diagonal wire is a tensor on its ends",
			"site_tensor_on(R, «ChannelLegs», «ChannelWire»)",
			By(
				ring,
				finiteEnds,
				finiteL,
				At(site_tensor.DiagonalOn, R, legs, legs, L),
				At(set_order.SubsetRefl, legs)))
		gatesIn := arg.Have(
			"each endpoint gate takes its entries in the ring",
			"∀g:num. ∀t u:(num → num → num). «ChannelGate»(F, G, g, t, u) ∈ R.carrier",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("g")
				t := d.FixAs[Fun2[Nat, Nat, Nat]]("t")
				d.FixAs[Fun2[Nat, Nat, Nat]]("u")
				d.Cases(d.Term("g = 0"))
				d.When(
					"the first gate reads the first wire end",
					func(f *Argument, first Fact) {
						f.Show(
							"use the first factor array",
							By(first, entries.At(t, f.Term("u(0)"))))
					})
				d.Otherwise(
					"the second gate reads the second wire end",
					func(f *Argument, second Fact) {
						f.Show(
							"use the second factor array",
							By(second, entries.At(t, f.Term("u(1)"))))
					})
			}))
		gatesLocal := arg.Have(
			"a gate needs only labels located at its endpoint",
			"∀g:num. ∀t u:(num → num → num). "+
				"    «ChannelGate»(F, G, g, t, u) = "+
				"    «ChannelGate»(F, "+
				"        G, "+
				"        g, "+
				"        «AtSite»(x, t, «ChannelPlacement»(a, b, g)), "+
				"        «AtSite»(«Endpoints», u, «ChannelPlacement»(a, b, g)))",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("g")
				t := d.FixAs[Fun2[Nat, Nat, Nat]]("t")
				d.FixAs[Fun2[Nat, Nat, Nat]]("u")
				d.Cases(d.Term("g = 0"))
				d.When(
					"at the first end the first label is local",
					func(f *Argument, first Fact) {
						f.Show(
							"the first factor uses only the first endpoint",
							By(first, local.At(t, f.Term("u(0)"))))
					})
				d.Otherwise(
					"at the second end the second label is local",
					func(f *Argument, second Fact) {
						f.Show(
							"the second factor uses only the second endpoint",
							ByArith(second, local.At(t, f.Term("u(1)"))))
					})
			}))
		endIndices := arg.Have(
			"the second end stands apart from the first",
			"0 ∉ {1} ∧ 1 ∈ {1}",
			Derive(func(d *Argument) {
				apart := d.Have(
					"the two gate indices are distinct",
					"0 ≠ 1",
					ByArith())
				d.Show(
					"only the second end is in its singleton",
					BySets(apart))
			}))
		gateProduct := arg.Have(
			"the two gates contribute the product of the two factors",
			"∀t u:(num → num → num). «GateProduct»(t, u) = «GateWeight»(t, u)",
			Derive(func(d *Argument) {
				t := d.FixAs[Fun2[Nat, Nat, Nat]]("t")
				u := d.FixAs[Fun2[Nat, Nat, Nat]]("u")
				gate := d.Term("λg:num. «ChannelGate»(F, G, g, t, u)")
				secondCarrier := d.Have(
					"the remaining gate takes values in the ring",
					"∀g:num. g ∈ {1} ⇒ «ChannelGate»(F, G, g, t, u) ∈ R.carrier",
					d.ForEach(func(g *Expr[Nat]) Action { return By(gatesIn.At(g, t, u)) }))
				zero, one := d.TermAs[Nat]("0"), d.TermAs[Nat]("1")
				tail := d.TermAs[Set[Nat]]("{1}")
				product := Read(comm_ring.MulMonoidOn, ring)
				d.Show(
					"split off the first gate and evaluate the singleton",
					ByArith(
						endIndices,
						gatesIn.At(zero, t, u),
						gatesIn.At(one, t, u),
						secondCarrier,
						finite_set.FiniteSing.At(one),
						At(set_order.SubsetRefl, tail),
						Read(finite_sum.ModuleSumInsert, product).At(tail, zero, gate),
						Read(finite_sum.ModuleSumSingle, product).At(tail, one, gate)))
			}))
		evaluation := arg.Have(
			"the gate network computes the supplied coefficient array",
			Statement{
				Binders:    "∀t:(num → num → num).",
				Hypotheses: []string{"t ∈ indexed_functions(I, λi k:num. 0, T.labels)"},
				Conclusion: "T.coeff(t) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    «ChannelChoices», " +
					"    λu:(num → num → num). R.mul(«GateProduct»(t, u), «ChannelWire».coeff(u)))",
			},
			Derive(func(d *Argument) {
				t := d.FixAs[Fun2[Nat, Nat, Nat]]("t")
				choice := d.Assume()
				inRing := d.Have(
					"every product of the two gate values lies in the ring",
					"∀u:(num → num → num). «GateWeight»(t, u) ∈ R.carrier",
					Derive(func(f *Argument) {
						f.FixAs[Fun2[Nat, Nat, Nat]]("u")
						f.Show(
							"both local coefficients and their product lie in the ring",
							By(
								entries.At(t, f.Term("u(0)")),
								entries.At(t, f.Term("u(1)")),
								Read(comm_ring.MulIn, ring).At(f.Term("F(t, u(0))"), f.Term("G(t, u(1))"))))
					}))
				diagonal := d.Have(
					"the wire restricts the sum to diagonal choices",
					"module_sum(R.add, "+
						"    R.zero, "+
						"    «ChannelChoices», "+
						"    λu:(num → num → num). R.mul(«GateWeight»(t, u), «ChannelWire».coeff(u))) = "+
						"module_sum(R.add, "+
						"    R.zero, "+
						"    L, "+
						"    λl:(num → num). "+
						"        R.mul(F(t, «DiagChoice»(«ChannelLegs», l, 0)), G(t, «DiagChoice»(«ChannelLegs», l, 1))))",
					By(
						finiteEnds,
						finiteL,
						inRing,
						Read(site_tensor.DiagonalWordSum, ring).At(legs, L, d.Term("«GateWeight»(t)"))))
				gateTerms := d.Have(
					"replace the gate fold by the product of the two endpoint entries",
					"∀u:(num → num → num). "+
						"    R.mul(«GateProduct»(t, u), «ChannelWire».coeff(u)) = "+
						"    R.mul(«GateWeight»(t, u), «ChannelWire».coeff(u))",
					d.ForEach(func(u *Expr[Fun2[Nat, Nat, Nat]]) Action { return By(gateProduct.At(t, u)) }))
				oneLabel := d.Have(
					"a diagonal choice reads the same label at both ends",
					"∀l:(num → num). "+
						"    R.mul(F(t, «DiagChoice»(«ChannelLegs», l, 0)), G(t, «DiagChoice»(«ChannelLegs», l, 1))) = "+
						"    R.mul(F(t, l), G(t, l))",
					d.ForEach(func(l *Expr[Fun[Nat, Nat]]) Action { return BySets() }))
				d.Show(
					"identify the network sum with the formula on the labels",
					By(
						choice,
						coefficients.At(t),
						diagonal,
						gateTerms,
						oneLabel,
						At(finite_sum.ModuleSumCongruence, d.Term("R.add"), d.Term("R.zero"), wireChoices,
							d.Term("λu:(num → num → num). R.mul(«GateProduct»(t, u), «ChannelWire».coeff(u))"),
							d.Term("λu:(num → num → num). R.mul(«GateWeight»(t, u), «ChannelWire».coeff(u))")),
						At(finite_sum.ModuleSumCongruence, d.Term("R.add"), d.Term("R.zero"), L,
							d.Term(
								"λl:(num → num). "+
									"    R.mul(F(t, «DiagChoice»(«ChannelLegs», l, 0)), G(t, «DiagChoice»(«ChannelLegs», l, 1)))"),
							d.Term("λl:(num → num). R.mul(F(t, l), G(t, l))"))))
			}))
		arg.Show(
			"the two local gates restrict the channel wire to the placed tensor",
			By(
				ring,
				onIndices,
				wireOn,
				finiteS,
				placed,
				endsIn,
				finiteEnds,
				gatesIn,
				gatesLocal,
				evaluation,
				At(
					index_placement.NetworkRestriction,
					R,
					I,
					legs,
					legs,
					S,
					T,
					wire,
					x,
					ends,
					ends,
					arg.Term("«ChannelGate»(F, G)"))))
	})
}

// The input tensor is the product of the wires on 0–2 and 1–3.
// The two projections expose the row and column indices of the crossing.
func wireInputData(ctx *Script, labels wireLabelLaws) (entries, dimensions *GoalStackNode) {
	indicatorProduct := ctx.Lemma(Statement{
		Binders:    "∀R:ring_ops(A). ∀p q:bool.",
		Hypotheses: []string{"comm_ring_on(R)"},
		Conclusion: "R.mul(COND(p, R.one, R.zero), COND(q, R.one, R.zero)) = COND(p ∧ q, R.one, R.zero)",
	}, func(a *Argument, R *Expr[module_record.RingOps[A]], p, q *Expr[Bool], ring Fact) {
		a.Cases(p)
		a.When(
			"the first wire agrees at its ends",
			func(b *Argument, first Fact) {
				b.Cases(q)
				b.When(
					"both wires agree",
					func(c *Argument, second Fact) {
						c.Show(
							"both coefficients are one",
							ByArith(ring, first, second))
					})
				b.Otherwise(
					"the second wire disagrees",
					func(c *Argument, second Fact) {
						c.Show(
							"the second coefficient vanishes",
							ByArith(ring, first, second))
					})
			})
		a.Otherwise(
			"the first wire disagrees at its ends",
			func(b *Argument, first Fact) {
				b.Cases(q)
				b.When(
					"the second wire agrees",
					func(c *Argument, second Fact) {
						c.Show(
							"the first coefficient vanishes",
							ByArith(ring, first, second))
					})
				b.Otherwise(
					"both wires disagree",
					func(c *Argument, second Fact) {
						c.Show(
							"both coefficients vanish",
							ByArith(ring, first, second))
					})
			})
	})
	entries = ctx.Lemma(Statement{
		Binders:    "∀R:ring_ops(A). ∀m n:num. ∀y:(num → num → num).",
		Hypotheses: []string{"comm_ring_on(R)", "∀i:num. y(i) ∈ «InputWires»(R, m, n).labels(i)"},
		Conclusion: "y(0, 0) < m ∧ " +
			"y(2, 0) < m ∧ " +
			"y(1, 1) < n ∧ " +
			"y(3, 1) < n ∧ " +
			"«InputWires»(R, m, n).coeff(y) = COND(y(0, 0) = y(2, 0) ∧ y(1, 1) = y(3, 1), R.one, R.zero)",
		Abbrev: Abbrev{
			{Name: "RowLabel", Text: "λl:(num → num). λk:num. l(2 * k)"},
			{Name: "ColumnLabel", Text: "λl:(num → num). λk:num. l(2 * k + 1)"},
			{Name: "RowWire", Text: "λR:ring_ops(A). λm:num. site_diagonal(R, {0, 2}, number_labels(m))"},
			{Name: "ColumnWire", Text: "λR:ring_ops(A). λn:num. site_diagonal(R, {1, 3}, number_labels(n))"},
			{Name: "InputWires", Text: "λR:ring_ops(A). λm n:num. " +
				"    site_product(R, «RowWire»(R, m), «ColumnWire»(R, n))"},
		},
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		m, n *Expr[Nat],
		y *Expr[Fun2[Nat, Nat, Nat]],
		ring, choice Fact,
	) {
		rowWire := a.TermAs[site_tensor.SiteTensor[A, Nat]]("«RowWire»(R, m)")
		columnWire := a.TermAs[site_tensor.SiteTensor[A, Nat]]("«ColumnWire»(R, n)")
		halves := a.Conjuncts(
			GroupPremises(choice, tensor_spectrum_geometry.ProductWordComponents.At(R, rowWire, columnWire, y)),
			"the even halves of the labels read the first wire",
			"the odd halves read the second wire",
			"the halves pair back to the choice",
			"the input coefficient multiplies the wire coefficients")
		rowChoice, columnChoice, product := halves[0], halves[1], halves[3]
		first := a.Have(
			"the first wire carries two numbered labels and compares them",
			"«RowLabel»(y(0)) ∈ number_labels(m) ∧ "+
				"«RowLabel»(y(2)) ∈ number_labels(m) ∧ "+
				"«RowWire»(R, m).coeff(λi:num. «RowLabel»(y(i))) = "+
				"COND(«RowLabel»(y(0)) = «RowLabel»(y(2)), R.one, R.zero)",
			By(
				rowChoice,
				At(labels.wireChoice, R, a.Term("0"), a.Term("2"), a.Term("number_labels(m)"),
					a.Term("λi:num. «RowLabel»(y(i))"))))
		second := a.Have(
			"the second wire carries two numbered labels and compares them",
			"«ColumnLabel»(y(1)) ∈ number_labels(n) ∧ "+
				"«ColumnLabel»(y(3)) ∈ number_labels(n) ∧ "+
				"«ColumnWire»(R, n).coeff(λi:num. «ColumnLabel»(y(i))) = "+
				"COND(«ColumnLabel»(y(1)) = «ColumnLabel»(y(3)), R.one, R.zero)",
			By(
				columnChoice,
				At(labels.wireChoice, R, a.Term("1"), a.Term("3"), a.Term("number_labels(n)"),
					a.Term("λi:num. «ColumnLabel»(y(i))"))))
		beginM := a.Have(
			"read the initial row index",
			"y(0, 0) < m ∧ «RowLabel»(y(0)) = number_label(y(0, 0))",
			ByArith(first, At(labels.numberValue, m, a.Term("«RowLabel»(y(0))"))))
		endM := a.Have(
			"read the terminal row index",
			"y(2, 0) < m ∧ «RowLabel»(y(2)) = number_label(y(2, 0))",
			ByArith(first, At(labels.numberValue, m, a.Term("«RowLabel»(y(2))"))))
		beginN := a.Have(
			"read the initial column index",
			"y(1, 1) < n ∧ «ColumnLabel»(y(1)) = number_label(y(1, 1))",
			ByArith(second, At(labels.numberValue, n, a.Term("«ColumnLabel»(y(1))"))))
		endN := a.Have(
			"read the terminal column index",
			"y(3, 1) < n ∧ «ColumnLabel»(y(3)) = number_label(y(3, 1))",
			ByArith(second, At(labels.numberValue, n, a.Term("«ColumnLabel»(y(3))"))))
		rowCoeff := a.Have(
			"the first coefficient detects equal row indices",
			"«RowWire»(R, m).coeff(λi:num. «RowLabel»(y(i))) = COND(y(0, 0) = y(2, 0), R.one, R.zero)",
			By(beginM, endM, first, At(labels.numberInjective, a.Term("y(0, 0)"), a.Term("y(2, 0)"))))
		columnCoeff := a.Have(
			"the second coefficient detects equal column indices",
			"«ColumnWire»(R, n).coeff(λi:num. «ColumnLabel»(y(i))) = COND(y(1, 1) = y(3, 1), R.one, R.zero)",
			By(beginN, endN, second, At(labels.numberInjective, a.Term("y(1, 1)"), a.Term("y(3, 1)"))))
		a.Show(
			"both coincidences are needed for a nonzero input coefficient",
			By(
				ring,
				beginM,
				endM,
				beginN,
				endN,
				rowCoeff,
				columnCoeff,
				product,
				At(indicatorProduct, R, a.Term("y(0, 0) = y(2, 0)"), a.Term("y(1, 1) = y(3, 1)"))))
	})
	dimensions = ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). ∀m n:num.",
		Hypotheses: []string{
			"site_tensor_on(R, «ExternalLegs», «RowWire»(R, m))",
			"site_tensor_on(R, «ExternalLegs», «ColumnWire»(R, n))",
		},
		Conclusion: "card(«InputWires»(R, m, n).labels(0)) = m ∧ " +
			"card(«InputWires»(R, m, n).labels(1)) = n ∧ " +
			"card(«InputWires»(R, m, n).labels(2)) = m ∧ " +
			"card(«InputWires»(R, m, n).labels(3)) = n",
		Abbrev: Abbrev{
			{Name: "RowWire", Text: "λR:ring_ops(A). λm:num. site_diagonal(R, {0, 2}, number_labels(m))"},
			{Name: "ColumnWire", Text: "λR:ring_ops(A). λn:num. site_diagonal(R, {1, 3}, number_labels(n))"},
			{Name: "InputWires", Text: "λR:ring_ops(A). λm n:num. " +
				"    site_product(R, «RowWire»(R, m), «ColumnWire»(R, n))"},
		},
	}, func(a *Argument, R *Expr[module_record.RingOps[A]], m, n *Expr[Nat], rowOn, columnOn Fact) {
		legs := a.Term("«ExternalLegs»")
		rowWire, columnWire := a.Term("«RowWire»(R, m)"), a.Term("«ColumnWire»(R, n)")
		distinct := a.Have(
			"the four indices belong to separate positions",
			"0 ≠ 1 ∧ 0 ≠ 2 ∧ 0 ≠ 3 ∧ 1 ≠ 2 ∧ 1 ≠ 3 ∧ 2 ≠ 3",
			ByArith())
		parts := a.Have(
			"each index lies on just one input wire",
			"0 ∈ {0, 2} ∧ "+
				"2 ∈ {0, 2} ∧ "+
				"1 ∉ {0, 2} ∧ "+
				"3 ∉ {0, 2} ∧ "+
				"0 ∉ {1, 3} ∧ "+
				"2 ∉ {1, 3} ∧ "+
				"1 ∈ {1, 3} ∧ "+
				"3 ∈ {1, 3}",
			BySets(distinct))
		rowCount := a.Have(
			"the first wire has m labels",
			"card(number_labels(m)) = m",
			By(site_tensor.NumberLabelsCard.At(m)))
		columnCount := a.Have(
			"the second wire has n labels",
			"card(number_labels(n)) = n",
			By(site_tensor.NumberLabelsCard.At(n)))
		perLeg := a.Have(
			"each external index carries the labels of the input wires through it",
			"∀i:num. "+
				"    card(«InputWires»(R, m, n).labels(i)) = "+
				"    card(COND(i ∈ {0, 2}, number_labels(m), {λk:num. 0})) * "+
				"    card(COND(i ∈ {1, 3}, number_labels(n), {λk:num. 0}))",
			a.ForEach(func(i *Expr[Nat]) Action {
				return By(
					rowOn,
					columnOn,
					At(labels.productCard, R, rowWire, columnWire, i),
					At(site_tensor.OnLabelsFinite, R, legs, rowWire, i),
					At(site_tensor.OnLabelsFinite, R, legs, columnWire, i),
					At(labels.diagonalLabels, R, a.Term("{0, 2}"), a.Term("number_labels(m)"), i),
					At(labels.diagonalLabels, R, a.Term("{1, 3}"), a.Term("number_labels(n)"), i))
			}))
		a.Show(
			"read the four widths off their input wires",
			ByArith(
				parts,
				rowCount,
				columnCount,
				perLeg.At(a.TermAs[Nat]("0")),
				perLeg.At(a.TermAs[Nat]("1")),
				perLeg.At(a.TermAs[Nat]("2")),
				perLeg.At(a.TermAs[Nat]("3")),
				At(cardinality.CardSing, a.Term("λk:num. 0"))))
	})
	return
}

func wireFourTermSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀f:(num → real). Σ_{i∈«ExternalLegs»} f(i) = f(0) + f(1) + f(2) + f(3)",
		func(a *Argument, f *Arrow[Nat, Real]) {
			distinct := a.Have(
				"the four positions are distinct",
				"0 ≠ 1 ∧ 0 ≠ 2 ∧ 0 ≠ 3 ∧ 1 ≠ 2 ∧ 1 ≠ 3 ∧ 2 ≠ 3",
				ByArith())
			fresh := a.Have(
				"each index is fresh when inserted before the later indices",
				"0 ∉ {1, 2, 3} ∧ 1 ∉ {2, 3} ∧ 2 ∉ {3} ∧ 3 ∉ ∅⟨A:num⟩",
				BySets(distinct))
			clauses := a.Conjuncts(
				real_sum.Clauses.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindC[Nat]()),
				"the empty sum is zero",
				"insertion adds the new term")
			one, two, three := a.TermAs[Nat]("1"), a.TermAs[Nat]("2"), a.TermAs[Nat]("3")
			a.Show(
				"peel off the four summands",
				ByArith(
					fresh,
					finite_set.FiniteRules.Inst[Nat](),
					clauses[0].At(f),
					clauses[1].At(f, a.Term("0"), a.Term("{1, 2, 3}")),
					clauses[1].At(f, one, a.Term("{2, 3}")),
					clauses[1].At(f, two, a.Term("{3}")),
					clauses[1].At(f, three, a.Term("∅⟨A:num⟩"))))
		})
}

// A channel whose two factor arrays each read only the legs placed at one
// endpoint is a restriction of the middle wire between the endpoints. Its
// price combines the price of that wire and the cost of moving the four
// external legs from the two endpoints to their given sites.
func wireChannelPrice(
	ctx *Script,
	channelRestriction, motion, fourSum *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M S:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀T:site_tensor(A, num). " +
			"∀x y:(num → B). " +
			"∀a b:B. " +
			"∀m n p:num. " +
			"∀F G:((num → num → num) → (num → num) → A).",
		Hypotheses: []string{
			"∃K:field_ops(A). field_on(K) ∧ R = field_ring(K)",
			"comm_ring_on(R)",
			"spectral_prices(R, M, H)",
			"∃u v:B. u ∈ M ∧ v ∈ M ∧ u ≠ v",
			"finite(S)",
			"S ⊆ M",
			"image(x, «ExternalLegs») ⊆ M",
			"image(y, «ExternalLegs») ⊆ S",
			"a ∈ S",
			"b ∈ S",
			"site_tensor_on(R, «ExternalLegs», T)",
			"0 < p",
			"card(T.labels(0)) = m ∧ card(T.labels(1)) = n ∧ card(T.labels(2)) = m ∧ card(T.labels(3)) = n",
			"∀t:(num → num → num). ∀l:(num → num). F(t, l) ∈ R.carrier ∧ G(t, l) ∈ R.carrier",
			"∀t:(num → num → num). ∀l:(num → num). " +
				"    F(t, l) = F(«AtSite»(y, t, a), l) ∧ G(t, l) = G(«AtSite»(y, t, b), l)",
			"∀t:(num → num → num). " +
				"    t ∈ indexed_functions(«ExternalLegs», λi k:num. 0, T.labels) ⇒ " +
				"    T.coeff(t) = " +
				"    module_sum(R.add, R.zero, number_labels(p), λl:(num → num). R.mul(F(t, l), G(t, l)))",
		},
		Conclusion: "(∀z:(B → num → num). site_group(R, T, x).coeff(z) = R.zero) ∨ " +
			"H(site_group(R, T, x)) ≤ " +
			"«TravelCost»(R, H, x, y, m, n) + price_distance(R, H, a, b) * (log(&p) / log(&2))",
		Abbrev: Abbrev{
			{Name: "AtSite", Text: "λz:(num → B). λt:(num → num → num). λs:B. λi:num. " +
				"    COND(z(i) = s, t(i), λk:num. 0)"},
			{Name: "ChannelPlacement", Text: "λa b:B. λg:num. COND(g = 0, a, b)"},
			{Name: "ChannelLegs", Text: "{0, 1}"},
			{Name: "ChannelMiddle", Text: "site_group(R, " +
				"    site_diagonal(R, «ChannelLegs», number_labels(p)), " +
				"    «ChannelPlacement»(a, b))"},
			{Name: "ChannelBasePrice", Text: "H(site_group(R, T, y))"},
			{Name: "LegSum", Text: "Σ_{i∈«ExternalLegs»} price_distance(R, H, x(i), y(i)) * " +
				"log(&card(T.labels(i)))"},
		},
	}, func(arg *Argument, R *Expr[module_record.RingOps[A]], M, S *Expr[Set[B]], H *Arrow[site_tensor.SiteTensor[A, B], Real],
		T *Expr[site_tensor.SiteTensor[A, Nat]], x, y *Arrow[Nat, B], a, b *Expr[B], m, n, p *Expr[Nat],
		F, G *Expr[Fun2[Fun2[Nat, Nat, Nat], Fun[Nat, Nat], A]],
		fieldRing, ring, prices, twoSites, finiteS, support, inputInM, placedInS, aIn, bIn, onIndices, positive,
		widths, entries, local, coefficients Fact) {
		legs := arg.TermAs[Set[Nat]]("«ExternalLegs»")
		initial := arg.Term("site_group(R, T, x)")
		collapsed := arg.Term("site_group(R, T, y)")
		middle := arg.Term("«ChannelMiddle»")
		restriction := arg.Have(
			"the channel is a restriction of its middle wire",
			"site_restriction(R, S, site_group(R, T, y), «ChannelMiddle»)",
			By(
				ring,
				onIndices,
				finiteS,
				placedInS,
				aIn,
				bIn,
				local,
				coefficients,
				entries,
				site_tensor.NumberLabelsCard.At(p),
				At(channelRestriction, R, legs, S, T, y, a, b, arg.Term("number_labels(p)"), F, G)))
		endsInM := arg.Have(
			"both endpoints are sites of the price system",
			"a ∈ M ∧ b ∈ M",
			BySets(aIn, bIn, support))
		placements := arg.Have(
			"each leg moves between sites of the price system",
			"∀i:num. i ∈ «ExternalLegs» ⇒ x(i) ∈ M ∧ y(i) ∈ M",
			BySets(inputInM, placedInS, support))
		arg.Cases(arg.Term("site_nonzero(R, site_group(R, T, x))"))
		arg.When(
			"a nonzero summand contributes a channel price",
			func(d *Argument, nonzero Fact) {
				d.Do(Right())
				onT := d.Have(
					"a nonzero placed coefficient comes from a nonzero input coefficient",
					"site_nonzero(R, T)",
					By(nonzero, At(index_placement.GroupSiteNonzeroConverse, R, T, x)))
				onCollapsed := d.Have(
					"the summand is still nonzero at the collapsed placement",
					"site_nonzero(R, site_group(R, T, y))",
					By(onIndices, onT, At(index_placement.GroupSiteNonzero, R, legs, T, y)))
				bound := d.Have(
					"restriction bounds the collapsed price by the middle wire",
					"«ChannelBasePrice» ≤ H(«ChannelMiddle»)",
					By(
						ring,
						prices,
						twoSites,
						support,
						restriction,
						onCollapsed,
						At(spectral_prices.PriceRestriction, R, M, H, S, collapsed, middle)))
				labels := d.Have(
					"the middle wire has p labels",
					"finite(number_labels(p)) ∧ card(number_labels(p)) = p ∧ number_labels(p) ≠ ∅",
					ByArith(
						positive,
						site_tensor.NumberLabelsCard.At(p),
						At(cardinality.CardEqZero, d.Term("number_labels(p)"))))
				ends := d.Have(
					"the two wire ends lie in the spectral set",
					"«ChannelPlacement»(a, b, 0) ∈ M ∧ «ChannelPlacement»(a, b, 1) ∈ M",
					ByArith(endsInM))
				wirePrice := d.Have(
					"the middle wire costs its length times its bit count",
					"H(«ChannelMiddle») = price_distance(R, H, a, b) * (log(&p) / log(&2))",
					ByArith(
						ring,
						prices,
						twoSites,
						ends,
						labels,
						At(placed_networks.PlacedWirePrice,
							R, M, H, d.Term("0"), d.Term("1"), d.Term("number_labels(p)"), d.Term("«ChannelPlacement»(a, b)"))))
				moves := d.Have(
					"the motion bound charges each external leg according to its width",
					"H(site_group(R, T, x)) ≤ «ChannelBasePrice» + «LegSum» / log(&2)",
					By(fieldRing, prices, onIndices, onT, placements, At(motion, R, M, H, legs, T, x, y)))
				expanded := d.Have(
					"the displacements sum over the four named legs",
					"«LegSum» = "+
						"price_distance(R, H, x(0), y(0)) * log(&card(T.labels(0))) + "+
						"price_distance(R, H, x(1), y(1)) * log(&card(T.labels(1))) + "+
						"price_distance(R, H, x(2), y(2)) * log(&card(T.labels(2))) + "+
						"price_distance(R, H, x(3), y(3)) * log(&card(T.labels(3)))",
					By(At(fourSum, d.Term("λi:num. price_distance(R, H, x(i), y(i)) * log(&card(T.labels(i)))"))))
				positiveLog := d.Have(
					"the conversion to bits has positive divisor",
					"&0 < log(&2)",
					ByArith(real_exp_log.LogPos.At(d.TermAs[Real]("&2"))))
				travel := d.Have(
					"combine the moves of the two legs of each input wire",
					"«LegSum» / log(&2) = «TravelCost»(R, H, x, y, m, n)",
					ByArith(expanded, widths, positiveLog))
				d.Show(
					"add the central wire and the external moves",
					ByArith(bound, wirePrice, moves, travel))
			})
		arg.Otherwise(
			"a zero summand requires no price bound",
			func(d *Argument, zero Fact) {
				d.Show(
					"all placed coefficients vanish",
					Left(),
					By(zero, At(site_tensor.SiteNonzeroDef, R, initial)))
			})
	})
}

// The two channel arrays add coefficientwise to the product of the input
// wires. Their common labels let the sum keep those labels.
func wireJoinChannels(
	ctx *Script,
	labels wireLabelLaws,
	inputEntries, labelSum, indicator *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀m n p q:num. " +
			"∀F G J K:(num → num → num → int). " +
			"∀T U:site_tensor(A, num).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"site_tensor_on(R, «ExternalLegs», «InputWires»(R, m, n))",
			"site_tensor_on(R, «ExternalLegs», T)",
			"site_tensor_on(R, «ExternalLegs», U)",
			"T.labels = «InputWires»(R, m, n).labels",
			"U.labels = «InputWires»(R, m, n).labels",
			"∀i j k l:num. " +
				"    i < m ∧ k < m ∧ j < n ∧ l < n ⇒ " +
				"    COND(i = k ∧ j = l, int_of_num(1), int_of_num(0)) = " +
				"    Σ_{s<p} F(i, j, s) * G(k, l, s) + Σ_{s<q} J(i, l, s) * K(k, j, s)",
			"∀y:(num → num → num). " +
				"    y ∈ indexed_functions(«ExternalLegs», λi k:num. 0, T.labels) ⇒ " +
				"    T.coeff(y) = «FirstCoefficient»(R, p, F, G, y)",
			"∀y:(num → num → num). " +
				"    y ∈ indexed_functions(«ExternalLegs», λi k:num. 0, U.labels) ⇒ " +
				"    U.coeff(y) = «SecondCoefficient»(R, q, J, K, y)",
		},
		Conclusion: "site_sum(R, T, U) = «InputWires»(R, m, n)",
		Abbrev: Abbrev{
			{Name: "RowWire", Text: "λR:ring_ops(A). λm:num. site_diagonal(R, {0, 2}, number_labels(m))"},
			{Name: "ColumnWire", Text: "λR:ring_ops(A). λn:num. site_diagonal(R, {1, 3}, number_labels(n))"},
			{Name: "InputWires", Text: "λR:ring_ops(A). λm n:num. " +
				"    site_product(R, «RowWire»(R, m), «ColumnWire»(R, n))"},
			{Name: "FirstAtA", Text: "λR:ring_ops(A). " +
				"λF:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"λl:(num → num). " +
				"    integer_map(R, F(y(0, 0), y(1, 1), l(0)))"},
			{Name: "FirstAtB", Text: "λR:ring_ops(A). " +
				"λF:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"λl:(num → num). " +
				"    integer_map(R, F(y(2, 0), y(3, 1), l(0)))"},
			{Name: "SecondAtC", Text: "λR:ring_ops(A). " +
				"λF:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"λl:(num → num). " +
				"    integer_map(R, F(y(0, 0), y(3, 1), l(0)))"},
			{Name: "SecondAtE", Text: "λR:ring_ops(A). " +
				"λF:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"λl:(num → num). " +
				"    integer_map(R, F(y(2, 0), y(1, 1), l(0)))"},
			{Name: "FirstCoefficient", Text: "λR:ring_ops(A). " +
				"λp:num. " +
				"λF G:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        number_labels(p), " +
				"        λl:(num → num). R.mul(«FirstAtA»(R, F, y, l), «FirstAtB»(R, G, y, l)))"},
			{Name: "SecondCoefficient", Text: "λR:ring_ops(A). " +
				"λp:num. " +
				"λF G:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        number_labels(p), " +
				"        λl:(num → num). R.mul(«SecondAtC»(R, F, y, l), «SecondAtE»(R, G, y, l)))"},
			{Name: "FirstInteger", Text: "λy:(num → num → num). " +
				"    Σ_{s<p} F(y(0, 0), y(1, 1), s) * G(y(2, 0), y(3, 1), s)"},
			{Name: "SecondInteger", Text: "λy:(num → num → num). " +
				"    Σ_{s<q} J(y(0, 0), y(3, 1), s) * K(y(2, 0), y(1, 1), s)"},
		},
	}, func(a *Argument, R *Expr[module_record.RingOps[A]], m, n, p, q *Expr[Nat], F, G, J, K *Expr[Fun3[Nat, Nat, Nat, Int]],
		T, U *Expr[site_tensor.SiteTensor[A, Nat]], ring, inputOn, firstOn, secondOn, firstLabels, secondLabels,
		factors, firstCoefficients, secondCoefficients Fact) {
		input := a.TermAs[site_tensor.SiteTensor[A, Nat]]("«InputWires»(R, m, n)")
		legs := a.TermAs[Set[Nat]]("«ExternalLegs»")
		coefficients := a.Have(
			"the channel coefficients add to the input coefficient",
			"∀y:(num → num → num). R.add(T.coeff(y), U.coeff(y)) = «InputWires»(R, m, n).coeff(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				b.Cases(b.Term("y ∈ indexed_functions(«ExternalLegs», λi k:num. 0, «InputWires»(R, m, n).labels)"))
				b.When(
					"a label choice reads one entry of the crossing",
					func(c *Argument, choice Fact) {
						allLabels := c.Have(
							"every position takes a label of the input",
							"∀i:num. y(i) ∈ «InputWires»(R, m, n).labels(i)",
							c.ForEach(func(i *Expr[Nat]) Action {
								return By(inputOn, choice, tensor_spectrum_geometry.WordLabelAtSite.At(R, legs, input, y, i))
							}))
						indices := c.Have(
							"the row and column indices are in range, and the coefficient tests equality",
							"y(0, 0) < m ∧ "+
								"y(2, 0) < m ∧ "+
								"y(1, 1) < n ∧ "+
								"y(3, 1) < n ∧ "+
								"«InputWires»(R, m, n).coeff(y) = COND(y(0, 0) = y(2, 0) ∧ y(1, 1) = y(3, 1), R.one, R.zero)",
							By(ring, allLabels, At(inputEntries, R, m, n, y)))
						image := c.Have(
							"the signed factor sums give the input coefficient in the field",
							"«InputWires»(R, m, n).coeff(y) = "+
								"R.add(integer_map(R, «FirstInteger»(y)), integer_map(R, «SecondInteger»(y)))",
							By(
								ring,
								indices,
								factors.At(c.Term("y(0, 0)"), c.Term("y(1, 1)"), c.Term("y(2, 0)"), c.Term("y(3, 1)")),
								At(indicator, R, c.Term("y(0, 0) = y(2, 0) ∧ y(1, 1) = y(3, 1)"),
									c.Term("«FirstInteger»(y)"), c.Term("«SecondInteger»(y)"))))
						c.Show(
							"replace the two integer sums by the sums of their numbered label factors",
							By(
								ring,
								choice,
								firstLabels,
								secondLabels,
								image,
								firstCoefficients.At(y),
								secondCoefficients.At(y),
								At(
									labelSum, R, p, c.Term("λs:num. F(y(0, 0), y(1, 1), s)"), c.Term("λs:num. G(y(2, 0), y(3, 1), s)")),
								At(
									labelSum,
									R,
									q,
									c.Term("λs:num. J(y(0, 0), y(3, 1), s)"),
									c.Term("λs:num. K(y(2, 0), y(1, 1), s)"))))
					})
				b.Otherwise(
					"outside the common choices all three coefficients vanish",
					func(c *Argument, off Fact) {
						c.Show(
							"use the common labels and the zero outside each tensor",
							ByArith(
								ring,
								off,
								inputOn,
								firstOn,
								secondOn,
								firstLabels,
								secondLabels,
								At(site_tensor.OnOffChoiceZero, R, legs, input, y),
								At(site_tensor.OnOffChoiceZero, R, legs, T, y),
								At(site_tensor.OnOffChoiceZero, R, legs, U, y)))
					})
			}))
		added := a.Have(
			"the coefficient function of the sum is the input coefficient function",
			"fun_add(R.add, T.coeff, U.coeff) = «InputWires»(R, m, n).coeff",
			Funext(),
			a.ForEach(func(y *Expr[Fun2[Nat, Nat, Nat]]) Action {
				return By(coefficients.At(y), function_module.FunAddDef)
			}))
		a.Show(
			"the tensors have the same labels and coefficients",
			By(
				firstLabels,
				added,
				At(site_tensor.SiteTensorData.Ext, a.Term("site_sum(R, T, U)"), input),
				At(site_tensor.SiteSumDef, R, T, U),
				site_tensor.SiteLabelsDef,
				site_tensor.SiteCoeffDef))
	})
}

// The sum estimate uses a single finite support for every size of the
// crossing matrices. Only its shared-bit price is an overhead.
func wireFiniteComparison(
	ctx *Script,
	channelTensor, channelJoin, channelPrice, inputDimensions *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M S:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀x:(num → B). " +
			"∀a b c e:B. " +
			"∀m n p q:num.",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)", "spectral_prices(R, M, H)",
			"finite(S)", "S ⊆ M", "∃u v:B. u ∈ S ∧ v ∈ S ∧ u ≠ v",
			"image(x, «ExternalLegs») ⊆ S", "a ∈ S", "b ∈ S", "c ∈ S", "e ∈ S",
			"0 < m", "0 < n", "0 < p", "0 < q", "crossing_matrices(m, n, p, q)",
		},
		Conclusion: "«InitialPrice»(R, H, x, m, n) ≤ " +
			"«CrossingBudget»(R, H, x, a, b, c, e, m, n, p, q) + price_diversity(R, H, S)",
		Abbrev: Abbrev{
			{Name: "AtSite", Text: "λz:(num → B). λt:(num → num → num). λs:B. λi:num. " +
				"    COND(z(i) = s, t(i), λk:num. 0)"},
			{Name: "RowWire", Text: "λR:ring_ops(A). λm:num. site_diagonal(R, {0, 2}, number_labels(m))"},
			{Name: "ColumnWire", Text: "λR:ring_ops(A). λn:num. site_diagonal(R, {1, 3}, number_labels(n))"},
			{Name: "InputWires", Text: "λR:ring_ops(A). λm n:num. " +
				"    site_product(R, «RowWire»(R, m), «ColumnWire»(R, n))"},
			{Name: "FirstAtA", Text: "λR:ring_ops(A). " +
				"λF:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"λl:(num → num). " +
				"    integer_map(R, F(y(0, 0), y(1, 1), l(0)))"},
			{Name: "FirstAtB", Text: "λR:ring_ops(A). " +
				"λF:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"λl:(num → num). " +
				"    integer_map(R, F(y(2, 0), y(3, 1), l(0)))"},
			{Name: "SecondAtC", Text: "λR:ring_ops(A). " +
				"λF:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"λl:(num → num). " +
				"    integer_map(R, F(y(0, 0), y(3, 1), l(0)))"},
			{Name: "SecondAtE", Text: "λR:ring_ops(A). " +
				"λF:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"λl:(num → num). " +
				"    integer_map(R, F(y(2, 0), y(1, 1), l(0)))"},
			{Name: "FirstCoefficient", Text: "λR:ring_ops(A). " +
				"λp:num. " +
				"λF G:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        number_labels(p), " +
				"        λl:(num → num). R.mul(«FirstAtA»(R, F, y, l), «FirstAtB»(R, G, y, l)))"},
			{Name: "SecondCoefficient", Text: "λR:ring_ops(A). " +
				"λp:num. " +
				"λF G:(num → num → num → int). " +
				"λy:(num → num → num). " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        number_labels(p), " +
				"        λl:(num → num). R.mul(«SecondAtC»(R, F, y, l), «SecondAtE»(R, G, y, l)))"},
		},
	}, func(arg *Argument, R *Expr[module_record.RingOps[A]], M, S *Expr[Set[B]], H *Arrow[site_tensor.SiteTensor[A, B], Real],
		x *Arrow[Nat, B], a, b, c, e *Expr[B], m, n, p, q *Expr[Nat],
		fieldRing, prices, finiteS, support, pairInS, inputSites, aIn, bIn, cIn, eIn,
		positiveM, positiveN, positiveP, positiveQ, crossing Fact) {
		field, givenField := arg.UnpackAs[fieldpkg.FieldOps[A]](fieldRing, "field")
		fieldWitness := arg.Have(
			"retain the field witness for moving the placed indices",
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			Witness(field),
			By(givenField))
		structures := arg.Have(
			"the field ring is a commutative integral domain",
			"comm_ring_on(R) ∧ integral_domain_on(R)",
			By(Normalized, givenField, At(fieldpkg.FieldIntegralDomain, field), At(fieldpkg.RingOn, field)))
		parts := arg.Conjuncts(
			structures,
			"the field ring is a commutative ring",
			"the field ring is an integral domain")
		ring, domain := parts[0], parts[1]
		nontrivial := arg.Have(
			"the field ring has distinct zero and one",
			"R.one ≠ R.zero",
			By(domain, At(integral_domain.OneNotZero, R)))
		twoInM := arg.Have(
			"the two distinct support points also belong to the price system",
			"∃u v:B. u ∈ M ∧ v ∈ M ∧ u ≠ v",
			Derive(func(d *Argument) {
				u, v, pair := d.Unpack2As[B, B](pairInS, "u", "v")
				d.Take(u)
				d.Take(v)
				d.Show(
					"inclusion of the support carries both points",
					BySets(pair, support))
			}))
		legs := arg.TermAs[Set[Nat]]("«ExternalLegs»")
		input := arg.TermAs[site_tensor.SiteTensor[A, Nat]]("«InputWires»(R, m, n)")
		rowWire := arg.TermAs[site_tensor.SiteTensor[A, Nat]]("«RowWire»(R, m)")
		columnWire := arg.TermAs[site_tensor.SiteTensor[A, Nat]]("«ColumnWire»(R, n)")
		inputInM := arg.Have(
			"the original placement lies in the price system",
			"image(x, «ExternalLegs») ⊆ M",
			BySets(inputSites, support))
		finiteLegs := arg.Have(
			"the four external positions are finite",
			"finite(«ExternalLegs»)",
			By(
				finite_set.FiniteInsert.At(arg.TermAs[Nat]("0"), arg.TermAs[Set[Nat]]("{1, 2, 3}")),
				finite_set.FiniteInsert.At(arg.TermAs[Nat]("1"), arg.TermAs[Set[Nat]]("{2, 3}")),
				finite_set.FiniteInsert.At(arg.TermAs[Nat]("2"), arg.TermAs[Set[Nat]]("{3}")),
				finite_set.FiniteSing.At(arg.TermAs[Nat]("3"))))
		supports := arg.Have(
			"both input wires use only the four external positions",
			"{0, 2} ⊆ «ExternalLegs» ∧ {1, 3} ⊆ «ExternalLegs»",
			BySets())
		rowLabels := arg.Have(
			"the first input wire has m labels and is nonempty",
			"finite(number_labels(m)) ∧ card(number_labels(m)) = m ∧ number_labels(m) ≠ ∅",
			ByArith(
				positiveM,
				site_tensor.NumberLabelsCard.At(m),
				At(cardinality.CardEqZero, arg.Term("number_labels(m)"))))
		columnLabels := arg.Have(
			"the second input wire has n labels and is nonempty",
			"finite(number_labels(n)) ∧ card(number_labels(n)) = n ∧ number_labels(n) ≠ ∅",
			ByArith(
				positiveN,
				site_tensor.NumberLabelsCard.At(n),
				At(cardinality.CardEqZero, arg.Term("number_labels(n)"))))
		rowOn := arg.Have(
			"the first input wire is a nonzero tensor on the external positions",
			"site_tensor_on(R, «ExternalLegs», «RowWire»(R, m)) ∧ site_nonzero(R, «RowWire»(R, m))",
			By(
				ring,
				nontrivial,
				finiteLegs,
				supports,
				rowLabels,
				At(site_tensor.DiagonalOn, R, legs, arg.Term("{0, 2}"), arg.Term("number_labels(m)")),
				At(site_tensor.DiagonalNonzero, R, arg.Term("{0, 2}"), arg.Term("number_labels(m)"))))
		columnOn := arg.Have(
			"the second input wire is a nonzero tensor on the external positions",
			"site_tensor_on(R, «ExternalLegs», «ColumnWire»(R, n)) ∧ site_nonzero(R, «ColumnWire»(R, n))",
			By(
				ring,
				nontrivial,
				finiteLegs,
				supports,
				columnLabels,
				At(site_tensor.DiagonalOn, R, legs, arg.Term("{1, 3}"), arg.Term("number_labels(n)")),
				At(site_tensor.DiagonalNonzero, R, arg.Term("{1, 3}"), arg.Term("number_labels(n)"))))
		inputOn := arg.Have(
			"the product of the input wires is a tensor on the four positions",
			"site_tensor_on(R, «ExternalLegs», «InputWires»(R, m, n))",
			By(ring, rowOn, columnOn, At(site_tensor.ProductOn, R, legs, rowWire, columnWire)))
		widths := arg.Have(
			"the projected dimensions are those of the corresponding input wires",
			"card(«InputWires»(R, m, n).labels(0)) = m ∧ "+
				"card(«InputWires»(R, m, n).labels(1)) = n ∧ "+
				"card(«InputWires»(R, m, n).labels(2)) = m ∧ "+
				"card(«InputWires»(R, m, n).labels(3)) = n",
			By(rowOn, columnOn, At(inputDimensions, R, m, n)))
		xInM := arg.Have(
			"all four original locations lie in the price system",
			"x(0) ∈ M ∧ x(1) ∈ M ∧ x(2) ∈ M ∧ x(3) ∈ M",
			BySets(inputInM))
		initialPrice := arg.Have(
			"the product costs the sum of the two input wires",
			"H(site_group(R, «InputWires»(R, m, n), x)) = «InitialPrice»(R, H, x, m, n)",
			ByArith(
				ring,
				domain,
				prices,
				twoInM,
				rowOn,
				columnOn,
				inputInM,
				xInM,
				rowLabels,
				columnLabels,
				At(placed_networks.PlacedProductPrice, R, M, H, legs, rowWire, columnWire, x),
				At(
					placed_networks.PlacedWirePrice,
					R,
					M,
					H,
					arg.Term("0"),
					arg.Term("2"),
					arg.Term("number_labels(m)"),
					x),
				At(
					placed_networks.PlacedWirePrice,
					R,
					M,
					H,
					arg.Term("1"),
					arg.Term("3"),
					arg.Term("number_labels(n)"),
					x)))
		F, G, J, K, factors := arg.Unpack4As[Fun3[Nat, Nat, Nat, Int], Fun3[Nat, Nat, Nat, Int],
			Fun3[Nat, Nat, Nat, Int], Fun3[Nat, Nat, Nat, Int]](
			arg.Unfolded(crossing, CrossingMatricesDef), "F", "G", "J", "K")
		entriesIn := arg.Have(
			"all four factor arrays take values in the field ring",
			"∀y:(num → num → num). ∀l:(num → num). "+
				"    «FirstAtA»(R, F, y, l) ∈ R.carrier ∧ "+
				"    «FirstAtB»(R, G, y, l) ∈ R.carrier ∧ "+
				"    «SecondAtC»(R, J, y, l) ∈ R.carrier ∧ "+
				"    «SecondAtE»(R, K, y, l) ∈ R.carrier",
			Derive(func(d *Argument) {
				d.FixAs[Fun2[Nat, Nat, Nat]]("y")
				d.FixAs[Fun[Nat, Nat]]("l")
				d.Show(
					"each signed matrix entry maps into the carrier",
					By(
						ring,
						At(characteristic_zero.IntegerMapInCarrier, R, d.Term("F(y(0, 0), y(1, 1), l(0))")),
						At(characteristic_zero.IntegerMapInCarrier, R, d.Term("G(y(2, 0), y(3, 1), l(0))")),
						At(characteristic_zero.IntegerMapInCarrier, R, d.Term("J(y(0, 0), y(3, 1), l(0))")),
						At(characteristic_zero.IntegerMapInCarrier, R, d.Term("K(y(2, 0), y(1, 1), l(0))"))))
			}))
		first, firstChannel := arg.ObtainAs[site_tensor.SiteTensor[A, Nat]](
			"the first channel is a tensor with the common input labels",
			"∃T:site_tensor(A, num). "+
				"    site_tensor_on(R, «ExternalLegs», T) ∧ "+
				"    T.labels = «InputWires»(R, m, n).labels ∧ "+
				"    (∀y:(num → num → num). "+
				"        y ∈ indexed_functions(«ExternalLegs», λi k:num. 0, T.labels) ⇒ "+
				"        T.coeff(y) = «FirstCoefficient»(R, p, F, G, y))",
			By(
				ring,
				inputOn,
				entriesIn,
				At(site_tensor.NumberLabelsCard, p),
				At(
					channelTensor,
					R,
					legs,
					input,
					arg.Term("number_labels(p)"),
					arg.Term("«FirstAtA»(R, F)"),
					arg.Term("«FirstAtB»(R, G)"))),
			Named("T"))
		second, secondChannel := arg.ObtainAs[site_tensor.SiteTensor[A, Nat]](
			"the crossed channel is a tensor with the same labels",
			"∃U:site_tensor(A, num). "+
				"    site_tensor_on(R, «ExternalLegs», U) ∧ "+
				"    U.labels = «InputWires»(R, m, n).labels ∧ "+
				"    (∀y:(num → num → num). "+
				"        y ∈ indexed_functions(«ExternalLegs», λi k:num. 0, U.labels) ⇒ "+
				"        U.coeff(y) = «SecondCoefficient»(R, q, J, K, y))",
			By(
				ring,
				inputOn,
				entriesIn,
				At(site_tensor.NumberLabelsCard, q),
				At(
					channelTensor,
					R,
					legs,
					input,
					arg.Term("number_labels(q)"),
					arg.Term("«SecondAtC»(R, J)"),
					arg.Term("«SecondAtE»(R, K)"))),
			Named("U"))
		firstData := arg.Conjuncts(
			firstChannel,
			"the first channel has the external support",
			"the first channel keeps the input labels",
			"read the first channel coefficients")
		secondData := arg.Conjuncts(
			secondChannel,
			"the crossed channel has the external support",
			"the crossed channel keeps the input labels",
			"read the crossed channel coefficients")
		firstOn, firstLabels, firstCoefficients := firstData[0], firstData[1], firstData[2]
		secondOn, secondLabels, secondCoefficients := secondData[0], secondData[1], secondData[2]
		splitInput := arg.Have(
			"the crossing identity is the sum of the channel tensors",
			"site_sum(R, T, U) = «InputWires»(R, m, n)",
			By(
				ring,
				inputOn,
				firstOn,
				secondOn,
				firstLabels,
				secondLabels,
				factors,
				firstCoefficients,
				secondCoefficients,
				At(channelJoin, R, m, n, p, q, F, G, J, K, first, second)))
		placedSum := arg.Have(
			"placement preserves the sum of the two common-label tensors",
			"site_group(R, «InputWires»(R, m, n), x) = site_sum(R, site_group(R, T, x), site_group(R, U, x))",
			By(
				Normalized,
				ring,
				splitInput,
				firstLabels,
				secondLabels,
				At(index_placement.GroupSum, R, first, second, x)))
		groupedOn := arg.Have(
			"the placed channels both fit in the finite support",
			"site_tensor_on(R, S, site_group(R, T, x)) ∧ site_tensor_on(R, S, site_group(R, U, x))",
			By(
				ring,
				firstOn,
				secondOn,
				finiteS,
				inputSites,
				At(index_placement.GroupOn, R, legs, first, x),
				At(index_placement.GroupOn, R, legs, second, x),
				At(site_tensor.OnMono, R, arg.Term("image(x, «ExternalLegs»)"), S, arg.Term("site_group(R, T, x)")),
				At(
					site_tensor.OnMono, R, arg.Term("image(x, «ExternalLegs»)"), S, arg.Term("site_group(R, U, x)"))))
		groupedLabels := arg.Have(
			"the placed channel labels still agree",
			"site_group(R, T, x).labels = site_group(R, U, x).labels",
			Simp(Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
			firstLabels.Rw(),
			secondLabels.Rw(),
			TrivialNormalized())
		productNonzero := arg.Have(
			"the input product has a nonzero coefficient",
			"site_nonzero(R, «InputWires»(R, m, n))",
			Derive(func(d *Argument) {
				y, rowCoeff := d.ObtainAs[Fun2[Nat, Nat, Nat]](
					"choose a nonzero coefficient of the first wire",
					"∃y:(num → num → num). «RowWire»(R, m).coeff(y) ≠ R.zero",
					By(rowOn, At(site_tensor.SiteNonzeroDef, R, rowWire)),
					Named("y"))
				z, columnCoeff := d.ObtainAs[Fun2[Nat, Nat, Nat]](
					"choose a nonzero coefficient of the second wire",
					"∃z:(num → num → num). «ColumnWire»(R, n).coeff(z) ≠ R.zero",
					By(columnOn, At(site_tensor.SiteNonzeroDef, R, columnWire)),
					Named("z"))
				d.Do(Simp(Fwd(site_tensor.SiteNonzeroDef)))
				d.Take(d.Term("λi:num. label_pair(y(i), z(i))"))
				d.Show(
					"pair the nonzero coefficients of the two wires",
					By(
						domain,
						rowOn,
						columnOn,
						rowCoeff,
						columnCoeff,
						At(site_tensor.ProductNonzero, R, legs, rowWire, columnWire, y, z)))
			}))
		inputNonzero := arg.Have(
			"placing the product retains its nonzero coefficient",
			"site_nonzero(R, site_group(R, «InputWires»(R, m, n), x))",
			By(inputOn, productNonzero, At(index_placement.GroupSiteNonzero, R, legs, input, x)))
		sumNonzero := arg.Have(
			"the placed sum is nonzero",
			"site_nonzero(R, site_sum(R, site_group(R, T, x), site_group(R, U, x)))",
			By(placedSum, inputNonzero))
		nonzeroEntry := arg.Have(
			"some pair of placed coefficients has a nonzero sum",
			"∃z:(B → num → num). R.add(site_group(R, T, x).coeff(z), site_group(R, U, x).coeff(z)) ≠ R.zero",
			Derive(func(d *Argument) {
				witness := d.Unfolded(sumNonzero, site_tensor.SiteNonzeroDef)
				z, nonzero := d.UnpackAs[Fun2[B, Nat, Nat]](witness, "z")
				d.Take(z)
				summand := d.Have(
					"read the coefficient of the placed tensor sum",
					"site_sum(R, site_group(R, T, x), site_group(R, U, x)).coeff(z) = "+
						"R.add(site_group(R, T, x).coeff(z), site_group(R, U, x).coeff(z))",
					Simp(Fwd(site_tensor.SiteSumDef), Fwd(site_tensor.SiteCoeffDef), Fwd(function_module.FunAddDef)),
					Refl())
				d.Show(
					"use the same nonzero coefficient",
					By(summand, nonzero))
			}))
		firstPlacement := arg.TermAs[Fun[Nat, B]]("«FirstPlacement»(a, b)")
		firstRoute := arg.Have(
			"the first channel groups the assigned pair of legs at each endpoint",
			"«FirstPlacement»(a, b, 0) = a ∧ "+
				"«FirstPlacement»(a, b, 1) = a ∧ "+
				"«FirstPlacement»(a, b, 2) = b ∧ "+
				"«FirstPlacement»(a, b, 3) = b",
			ByArith())
		firstImage := arg.Have(
			"the first channel stays in the finite support",
			"image(«FirstPlacement»(a, b), «ExternalLegs») ⊆ S",
			BySets(firstRoute, aIn, bIn))
		firstLocal := arg.Have(
			"the first channel factors read only the legs at their own endpoint",
			"∀t:(num → num → num). ∀l:(num → num). "+
				"    «FirstAtA»(R, F, t, l) = «FirstAtA»(R, F, «AtSite»(«FirstPlacement»(a, b), t, a), l) ∧ "+
				"    «FirstAtB»(R, G, t, l) = «FirstAtB»(R, G, «AtSite»(«FirstPlacement»(a, b), t, b), l)",
			Derive(func(d *Argument) {
				d.FixAs[Fun2[Nat, Nat, Nat]]("t")
				d.FixAs[Fun[Nat, Nat]]("l")
				d.Show(
					"the local projections retain the arguments of the two factor arrays",
					By(firstRoute))
			}))
		firstPrice := arg.Have(
			"the nonzero first channel costs at most its middle wire and its moves",
			"(∀z:(B → num → num). site_group(R, T, x).coeff(z) = R.zero) ∨ "+
				"H(site_group(R, T, x)) ≤ «ChannelCost»(R, H, x, «FirstPlacement»(a, b), a, b, m, n, p)",
			By(
				fieldWitness,
				ring,
				prices,
				twoInM,
				finiteS,
				support,
				inputInM,
				firstImage,
				aIn,
				bIn,
				firstOn,
				positiveP,
				widths,
				firstLabels,
				entriesIn,
				firstLocal,
				firstCoefficients,
				At(channelPrice, R, M, S, H, first, x, firstPlacement, a, b, m, n, p,
					arg.Term("«FirstAtA»(R, F)"), arg.Term("«FirstAtB»(R, G)"))))
		firstBelowMax := arg.Have(
			"the first channel price is bounded by the larger channel cost",
			"(∀z:(B → num → num). site_group(R, T, x).coeff(z) = R.zero) ∨ "+
				"H(site_group(R, T, x)) ≤ «CrossingBudget»(R, H, x, a, b, c, e, m, n, p, q)",
			By(
				firstPrice,
				At(
					real_sup_inf.LessEqMax,
					arg.Term("«ChannelCost»(R, H, x, «FirstPlacement»(a, b), a, b, m, n, p)"),
					arg.Term("«ChannelCost»(R, H, x, «SecondPlacement»(c, e), c, e, m, n, q)"),
					arg.Term("H(site_group(R, T, x))"))))
		secondPlacement := arg.TermAs[Fun[Nat, B]]("«SecondPlacement»(c, e)")
		secondRoute := arg.Have(
			"the second channel groups the assigned pair of legs at each endpoint",
			"«SecondPlacement»(c, e, 0) = c ∧ "+
				"«SecondPlacement»(c, e, 3) = c ∧ "+
				"«SecondPlacement»(c, e, 1) = e ∧ "+
				"«SecondPlacement»(c, e, 2) = e",
			ByArith())
		secondImage := arg.Have(
			"the second channel stays in the finite support",
			"image(«SecondPlacement»(c, e), «ExternalLegs») ⊆ S",
			BySets(secondRoute, cIn, eIn))
		secondLocal := arg.Have(
			"the second channel factors read only the legs at their own endpoint",
			"∀t:(num → num → num). ∀l:(num → num). "+
				"    «SecondAtC»(R, J, t, l) = «SecondAtC»(R, J, «AtSite»(«SecondPlacement»(c, e), t, c), l) ∧ "+
				"    «SecondAtE»(R, K, t, l) = «SecondAtE»(R, K, «AtSite»(«SecondPlacement»(c, e), t, e), l)",
			Derive(func(d *Argument) {
				d.FixAs[Fun2[Nat, Nat, Nat]]("t")
				d.FixAs[Fun[Nat, Nat]]("l")
				d.Show(
					"the local projections retain the arguments of the two factor arrays",
					By(secondRoute))
			}))
		secondPrice := arg.Have(
			"the nonzero second channel costs at most its middle wire and its moves",
			"(∀z:(B → num → num). site_group(R, U, x).coeff(z) = R.zero) ∨ "+
				"H(site_group(R, U, x)) ≤ «ChannelCost»(R, H, x, «SecondPlacement»(c, e), c, e, m, n, q)",
			By(
				fieldWitness,
				ring,
				prices,
				twoInM,
				finiteS,
				support,
				inputInM,
				secondImage,
				cIn,
				eIn,
				secondOn,
				positiveQ,
				widths,
				secondLabels,
				entriesIn,
				secondLocal,
				secondCoefficients,
				At(channelPrice, R, M, S, H, second, x, secondPlacement, c, e, m, n, q,
					arg.Term("«SecondAtC»(R, J)"), arg.Term("«SecondAtE»(R, K)"))))
		secondBelowMax := arg.Have(
			"the second channel price is bounded by the larger channel cost",
			"(∀z:(B → num → num). site_group(R, U, x).coeff(z) = R.zero) ∨ "+
				"H(site_group(R, U, x)) ≤ «CrossingBudget»(R, H, x, a, b, c, e, m, n, p, q)",
			By(
				secondPrice,
				At(
					real_sup_inf.LessEqMax,
					arg.Term("«ChannelCost»(R, H, x, «FirstPlacement»(a, b), a, b, m, n, p)"),
					arg.Term("«ChannelCost»(R, H, x, «SecondPlacement»(c, e), c, e, m, n, q)"),
					arg.Term("H(site_group(R, U, x))"))))
		sumBound := arg.Have(
			"the ordinary sum costs at most the common bound plus one shared bit of S",
			"H(site_sum(R, site_group(R, T, x), site_group(R, U, x))) ≤ "+
				"«CrossingBudget»(R, H, x, a, b, c, e, m, n, p, q) + price_diversity(R, H, S)",
			By(
				ring,
				prices,
				support,
				pairInS,
				groupedOn,
				groupedLabels,
				nonzeroEntry,
				firstBelowMax,
				secondBelowMax,
				At(
					spectral_prices.PriceSum,
					R,
					M,
					H,
					S,
					arg.Term("site_group(R, T, x)"),
					arg.Term("site_group(R, U, x)"),
					arg.Term("«CrossingBudget»(R, H, x, a, b, c, e, m, n, p, q)"))))
		arg.Show(
			"read back the input price from the placed sum",
			By(placedSum, initialPrice, sumBound))
	})
}

// PriceDistanceCrossing — the price distances among sites of a spectral price system over a field obey
// the wire crossing law: integral crossings whose bit rates tend to the weights bound the input
// price at each index by the larger channel cost plus the fixed price of a finite support, and
// dividing by the index and passing to the limit leaves the shifted crossing inequality.
var PriceDistanceCrossing = priceDistanceCrossingThm{family.Add(registry.ProofEntry{
	Name:    "PriceDistanceCrossing",
	Key:     "prop_f2458eaf07aefe3e",
	Reading: "Spectral wire prices obey the shifted crossing inequality.",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀M:set(B). ∀H:(site_tensor(A, B) → real). ∀n:num. ∀x:(num → B).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, M, H)",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"∀i:num. i < n ⇒ x(i) ∈ M",
		},
		Conclusion: "wire_crossing(n, λi:num. λj:num. price_distance(R, H, x(i), x(j)))",
		Abbrev: Abbrev{
			{Name: "ExternalLegs", Text: "{0, 1, 2, 3}"},
			{Name: "FirstPlacement", Text: "λa b:B. λi:num. COND(i = 0 ∨ i = 1, a, b)"},
			{Name: "SecondPlacement", Text: "λc e:B. λi:num. COND(i = 0 ∨ i = 3, c, e)"},
			{Name: "RowMoves", Text: "λR:ring_ops(A). λH:(site_tensor(A, B) → real). λx y:(num → B). " +
				"    price_distance(R, H, x(0), y(0)) + price_distance(R, H, x(2), y(2))"},
			{Name: "ColumnMoves", Text: "λR:ring_ops(A). λH:(site_tensor(A, B) → real). λx y:(num → B). " +
				"    price_distance(R, H, x(1), y(1)) + price_distance(R, H, x(3), y(3))"},
			{Name: "TravelCost", Text: "λR:ring_ops(A). " +
				"λH:(site_tensor(A, B) → real). " +
				"λx y:(num → B). " +
				"λm n:num. " +
				"    «RowMoves»(R, H, x, y) * (log(&m) / log(&2)) + " +
				"    «ColumnMoves»(R, H, x, y) * (log(&n) / log(&2))"},
			{Name: "ChannelCost", Text: "λR:ring_ops(A). " +
				"λH:(site_tensor(A, B) → real). " +
				"λx y:(num → B). " +
				"λa b:B. " +
				"λm n p:num. " +
				"    «TravelCost»(R, H, x, y, m, n) + price_distance(R, H, a, b) * (log(&p) / log(&2))"},
			{Name: "InitialPrice", Text: "λR:ring_ops(A). " +
				"λH:(site_tensor(A, B) → real). " +
				"λx:(num → B). " +
				"λm n:num. " +
				"    price_distance(R, H, x(0), x(2)) * (log(&m) / log(&2)) + " +
				"    price_distance(R, H, x(1), x(3)) * (log(&n) / log(&2))"},
			{Name: "CrossingBudget", Text: "λR:ring_ops(A). " +
				"λH:(site_tensor(A, B) → real). " +
				"λx:(num → B). " +
				"λa b c e:B. " +
				"λm n p q:num. " +
				"    max(«ChannelCost»(R, H, x, «FirstPlacement»(a, b), a, b, m, n, p), " +
				"        «ChannelCost»(R, H, x, «SecondPlacement»(c, e), c, e, m, n, q))"},
			{Name: "Rate", Text: "λf:(num → num). λk:num. log(&f(k)) / (&k * log(&2))"},
			{Name: "ShiftPlus", Text: "λt u s:real. real_sqrt(t ^ 2 + u ^ 2 + s)"},
			{Name: "ShiftMinus", Text: "λt u s:real. real_sqrt(t ^ 2 + u ^ 2 - s)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		nonnegativeScale, weighted, channelRate := wireRateLimits(ctx)
		labels := wireLabels(ctx)
		labelSum, indicator := wireIntegerSum(ctx, labels)
		inputEntries, inputDimensions := wireInputData(ctx, labels)
		channels := wireChannelTensor(ctx)
		channelJoin := wireJoinChannels(ctx, labels, inputEntries, labelSum, indicator)
		channelRestriction := wireChannelRestriction(ctx)
		motion := wireMotionBound(ctx)
		fourSum := wireFourTermSum(ctx)
		channelPrice := wireChannelPrice(ctx, channelRestriction, motion, fourSum)
		finiteCrossing := wireFiniteComparison(
			ctx, channels, channelJoin, channelPrice, inputDimensions)
		return ctx.Theorem(headline, func(
			arg *Argument,
			R *Expr[module_record.RingOps[A]],
			M *Expr[Set[B]],
			H *Arrow[site_tensor.SiteTensor[A, B], Real],
			n *Expr[Nat],
			x *Arrow[Nat, B],
			fieldRing, prices, twoSites, indexedInM Fact,
		) {
			// The crossing comparison follows from the four limiting rates.
			arg.Do(Unfold(WireCrossingDef))
			i := arg.FixAs[Nat]("i")
			j := arg.FixAs[Nat]("j")
			k := arg.FixAs[Nat]("k")
			l := arg.FixAs[Nat]("l")
			a := arg.FixAs[Nat]("a")
			b := arg.FixAs[Nat]("b")
			c := arg.FixAs[Nat]("c")
			e := arg.FixAs[Nat]("e")
			t := arg.FixAs[Real]("t")
			u := arg.FixAs[Real]("u")
			s := arg.FixAs[Real]("s")
			indices := arg.Assume()
			positions := arg.Have(
				"the eight indexed sites lie in the price system",
				"x(i) ∈ M ∧ x(j) ∈ M ∧ x(k) ∈ M ∧ x(l) ∈ M ∧ x(a) ∈ M ∧ x(b) ∈ M ∧ x(c) ∈ M ∧ x(e) ∈ M",
				By(
					indices,
					indexedInM.At(i),
					indexedInM.At(j),
					indexedInM.At(k),
					indexedInM.At(l),
					indexedInM.At(a),
					indexedInM.At(b),
					indexedInM.At(c),
					indexedInM.At(e)))
			r, z, distinct := arg.Unpack2As[B, B](twoSites, "r", "z")
			S, supportDef := arg.LetAs[Set[B]]("S", "{r, z, x(i), x(j), x(k), x(l), x(a), x(b), x(c), x(e)}")
			finiteS := arg.Have(
				"all sampled crossings share a single finite support",
				"finite(S)",
				By(
					supportDef,
					At(finite_set.FiniteInsert, r, arg.Term("{z, x(i), x(j), x(k), x(l), x(a), x(b), x(c), x(e)}")),
					At(finite_set.FiniteInsert, z, arg.Term("{x(i), x(j), x(k), x(l), x(a), x(b), x(c), x(e)}")),
					At(finite_set.FiniteInsert, x.Apply(i), arg.Term("{x(j), x(k), x(l), x(a), x(b), x(c), x(e)}")),
					At(finite_set.FiniteInsert, x.Apply(j), arg.Term("{x(k), x(l), x(a), x(b), x(c), x(e)}")),
					At(finite_set.FiniteInsert, x.Apply(k), arg.Term("{x(l), x(a), x(b), x(c), x(e)}")),
					At(finite_set.FiniteInsert, x.Apply(l), arg.Term("{x(a), x(b), x(c), x(e)}")),
					At(finite_set.FiniteInsert, x.Apply(a), arg.Term("{x(b), x(c), x(e)}")),
					At(finite_set.FiniteInsert, x.Apply(b), arg.Term("{x(c), x(e)}")),
					At(finite_set.FiniteInsert, x.Apply(c), arg.Term("{x(e)}")),
					At(finite_set.FiniteSing, x.Apply(e))))
			sites := arg.Have(
				"the support contains the eight sites and the distinct pair, all in M",
				"S ⊆ M ∧ "+
					"r ∈ S ∧ "+
					"z ∈ S ∧ "+
					"x(i) ∈ S ∧ "+
					"x(j) ∈ S ∧ "+
					"x(k) ∈ S ∧ "+
					"x(l) ∈ S ∧ "+
					"x(a) ∈ S ∧ "+
					"x(b) ∈ S ∧ "+
					"x(c) ∈ S ∧ "+
					"x(e) ∈ S",
				BySets(supportDef, distinct, positions))
			pair := arg.Have(
				"the support retains two distinct sites",
				"∃u v:B. u ∈ S ∧ v ∈ S ∧ u ≠ v",
				Witness(r),
				Witness(z),
				By(sites, distinct))
			X, placed := arg.LetAs[Fun[Nat, B]](
				"X", "λm:num. COND(m = 0, x(i), COND(m = 1, x(j), COND(m = 2, x(k), x(l))))")
			coordinates := arg.Have(
				"the four legs are at the original wire ends",
				"X(0) = x(i) ∧ X(1) = x(j) ∧ X(2) = x(k) ∧ X(3) = x(l)",
				ByArith(placed))
			inputSites := arg.Have(
				"the original placement lies in the finite support",
				"image(X, «ExternalLegs») ⊆ S",
				BySets(coordinates, sites))
			_, _, _, _, decompositions := arg.Obtain4As[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]](
				"choose integral crossings whose bit rates converge",
				"∃α β π ρ:(num → num). "+
					"    (∀k:num. "+
					"        0 < k ⇒ "+
					"        0 < α(k) ∧ "+
					"        0 < β(k) ∧ "+
					"        0 < π(k) ∧ "+
					"        0 < ρ(k) ∧ "+
					"        crossing_matrices(α(k), β(k), π(k), ρ(k))) ∧ "+
					"    «Rate»(α) ⟶ t ∧ "+
					"    «Rate»(β) ⟶ u ∧ "+
					"    «Rate»(π) ⟶ «ShiftPlus»(t, u, s) ∧ "+
					"    «Rate»(ρ) ⟶ «ShiftMinus»(t, u, s)",
				By(indices, At(ShiftedCrossing, t, u, s)),
				Named("α", "β", "π", "ρ"))
			rates := arg.Conjuncts(
				decompositions,
				"positive indices give crossing matrices",
				"the first input rate tends to t",
				"the second input rate tends to u",
				"the first channel rate tends to the root with +s",
				"the second channel rate tends to the root with −s")
			inputScaled, inputScaledDef := arg.LetAs[Fun[Nat, Real]](
				"P₀",
				"λh:num. "+
					"    price_distance(R, H, X(0), X(2)) * «Rate»(α, h) + "+
					"    price_distance(R, H, X(1), X(3)) * «Rate»(β, h)")
			firstScaled, firstScaledDef := arg.LetAs[Fun[Nat, Real]](
				"P₁",
				"λh:num. "+
					"    «RowMoves»(R, H, X, «FirstPlacement»(x(a), x(b))) * «Rate»(α, h) + "+
					"    «ColumnMoves»(R, H, X, «FirstPlacement»(x(a), x(b))) * «Rate»(β, h) + "+
					"    price_distance(R, H, x(a), x(b)) * «Rate»(π, h) + "+
					"    price_diversity(R, H, S) * real_inv(&h)")
			secondScaled, secondScaledDef := arg.LetAs[Fun[Nat, Real]](
				"P₂",
				"λh:num. "+
					"    «RowMoves»(R, H, X, «SecondPlacement»(x(c), x(e))) * «Rate»(α, h) + "+
					"    «ColumnMoves»(R, H, X, «SecondPlacement»(x(c), x(e))) * «Rate»(β, h) + "+
					"    price_distance(R, H, x(c), x(e)) * «Rate»(ρ, h) + "+
					"    price_diversity(R, H, S) * real_inv(&h)")
			inputLimit, inputLimitDef := arg.LetAs[Real](
				"L₀", "price_distance(R, H, X(0), X(2)) * t + price_distance(R, H, X(1), X(3)) * u")
			firstLimit, firstLimitDef := arg.LetAs[Real](
				"L₁",
				"«RowMoves»(R, H, X, «FirstPlacement»(x(a), x(b))) * t + "+
					"«ColumnMoves»(R, H, X, «FirstPlacement»(x(a), x(b))) * u + "+
					"price_distance(R, H, x(a), x(b)) * «ShiftPlus»(t, u, s)")
			secondLimit, secondLimitDef := arg.LetAs[Real](
				"L₂",
				"«RowMoves»(R, H, X, «SecondPlacement»(x(c), x(e))) * t + "+
					"«ColumnMoves»(R, H, X, «SecondPlacement»(x(c), x(e))) * u + "+
					"price_distance(R, H, x(c), x(e)) * «ShiftMinus»(t, u, s)")
			eventually := arg.Have(
				"divided by its index, each finite estimate compares the scaled prices",
				"∀h:num. 1 ≤ h ⇒ P₀(h) ≤ max(P₁(h), P₂(h))",
				Derive(func(f *Argument) {
					h := f.FixAs[Nat]("h")
					later := f.Assume()
					matrix := f.Have(
						"the dimensions at this index are positive and admit the crossing",
						"0 < α(h) ∧ 0 < β(h) ∧ 0 < π(h) ∧ 0 < ρ(h) ∧ crossing_matrices(α(h), β(h), π(h), ρ(h))",
						ByArith(later, rates[0].At(h)))
					finite := f.Have(
						"the estimate at this index has only the fixed support overhead",
						"«InitialPrice»(R, H, X, α(h), β(h)) ≤ "+
							"«CrossingBudget»(R, H, X, x(a), x(b), x(c), x(e), α(h), β(h), π(h), ρ(h)) + "+
							"price_diversity(R, H, S)",
						By(
							fieldRing,
							prices,
							finiteS,
							sites,
							pair,
							inputSites,
							matrix,
							At(
								finiteCrossing,
								R,
								M,
								S,
								H,
								X,
								x.Apply(a),
								x.Apply(b),
								x.Apply(c),
								x.Apply(e),
								f.Term("α(h)"),
								f.Term("β(h)"),
								f.Term("π(h)"),
								f.Term("ρ(h)"))))
					f.Show(
						"dividing by h turns the logarithms into the four bit rates",
						ByArith(
							later,
							finite,
							inputScaledDef,
							firstScaledDef,
							secondScaledDef,
							real_order_field.InvPos.At(f.TermAs[Real]("&h")),
							At(
								nonnegativeScale,
								f.Term("real_inv(&h)"),
								f.Term("«InitialPrice»(R, H, X, α(h), β(h))"),
								f.Term(
									"«ChannelCost»(R, H, X, «FirstPlacement»(x(a), x(b)), x(a), x(b), α(h), β(h), π(h))"),
								f.Term(
									"«ChannelCost»(R, H, X, «SecondPlacement»(x(c), x(e)), x(c), x(e), α(h), β(h), ρ(h))"),
								f.Term("price_diversity(R, H, S)"))))
				}))
			inputConverges := arg.Have(
				"the scaled input price converges to its price at the rates t and u",
				"P₀ ⟶ L₀",
				By(
					rates[1],
					rates[2],
					inputScaledDef,
					inputLimitDef,
					At(weighted, arg.Term("«Rate»(α)"), arg.Term("«Rate»(β)"), t, u,
						arg.Term("price_distance(R, H, X(0), X(2))"), arg.Term("price_distance(R, H, X(1), X(3))"))))
			firstConverges := arg.Have(
				"the scaled first channel cost converges to its cost at the rates t, u and the root with +s",
				"P₁ ⟶ L₁",
				By(
					rates[1],
					rates[2],
					rates[3],
					firstScaledDef,
					firstLimitDef,
					At(channelRate, arg.Term("«Rate»(α)"), arg.Term("«Rate»(β)"), arg.Term("«Rate»(π)"),
						t, u, arg.Term("«ShiftPlus»(t, u, s)"),
						arg.Term("«RowMoves»(R, H, X, «FirstPlacement»(x(a), x(b)))"),
						arg.Term("«ColumnMoves»(R, H, X, «FirstPlacement»(x(a), x(b)))"),
						arg.Term("price_distance(R, H, x(a), x(b))"),
						arg.Term("price_diversity(R, H, S)"))))
			secondConverges := arg.Have(
				"the scaled second channel cost converges to its cost at the rates t, u and the root with −s",
				"P₂ ⟶ L₂",
				By(
					rates[1],
					rates[2],
					rates[4],
					secondScaledDef,
					secondLimitDef,
					At(channelRate, arg.Term("«Rate»(α)"), arg.Term("«Rate»(β)"), arg.Term("«Rate»(ρ)"),
						t, u, arg.Term("«ShiftMinus»(t, u, s)"),
						arg.Term("«RowMoves»(R, H, X, «SecondPlacement»(x(c), x(e)))"),
						arg.Term("«ColumnMoves»(R, H, X, «SecondPlacement»(x(c), x(e)))"),
						arg.Term("price_distance(R, H, x(c), x(e))"),
						arg.Term("price_diversity(R, H, S)"))))
			limitPrice := arg.Have(
				"so the limiting input price is at most the larger limiting channel cost",
				"L₀ ≤ max(L₁, L₂)",
				By(
					eventually,
					inputConverges,
					firstConverges,
					secondConverges,
					At(real_sequences.LimitLessEqMax, inputScaled, firstScaled, secondScaled,
						inputLimit, firstLimit, secondLimit, arg.Term("1"))))
			arg.Show(
				"read the two channel costs at the original indexed sites",
				ByArith(coordinates, limitPrice, inputLimitDef, firstLimitDef, secondLimitDef))
		})
	}),
})}
