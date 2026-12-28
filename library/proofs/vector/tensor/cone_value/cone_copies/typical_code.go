// typical_code.go — the typical code of the values of f on N copies of a context: a code F of the N
// values splits the assignments of the copies into classes; the assignments whose class is small
// against exp(N · (H + ε)), H the entropy of f, are exponentially rare, and the classes that are
// not small number at most exp(N · (H + ε)), so numbering them gives a coarser code of about N · (H
// + ε) nats that still determines F off a rare set.

package cone_copies

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeCopiesRareCodes — let t > 0 and c bound the sum over the assignments of
// C of exp(t · ℓ), ℓ minus the logarithm of the share, by the number of
// assignments times exp(t · (H + ε) − c), and let F be a code of the N values
// of f on N copies. Then the assignments of the copies whose class under F is
// small — its size times exp(N · (H + ε)) falls short of the number of all
// assignments — number at most exp(−c · N) times all of them: the share of
// the class of x is the product of the shares of the parts of x, so a small
// class gives the weight Π exp(t · ℓ(part)) at least exp(t · N · (H + ε)),
// while the weights of all the assignments sum to the N-th power of the sum
// over C.
var ConeCopiesRareCodes = coneCopiesRareCodesThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesRareCodes",
	Key:  "prop_e41f8d68af4e060c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀ε t c:real. " +
			"∀N:num. " +
			"∀F:((num → num) → num).",
		Hypotheses: []string{
			"finite(cone_assignments(C))",
			"cone_assignments(C) ≠ ∅",
			"&0 < t",
			"Σ_{z∈cone_assignments(C)} exp(t * -log(«share»(z))) ≤ " +
				"&card(cone_assignments(C)) * exp(t * (cone_entropy(C, f) + ε) - c)",
			"∀x y:(num → num). " +
				"    x ∈ «all» ∧ y ∈ «all» ⇒ (F(x) = F(y) ⇔ ∀i:num. i < N ⇒ f(«part»(i, x)) = f(«part»(i, y)))",
		},
		Conclusion: "&card({x:num → num | " +
			"        x ∈ «all» ∧ " +
			"        ¬(&card(«all») ≤ " +
			"            &card({y:num → num | y ∈ «all» ∧ F(y) = F(x)}) * " +
			"            exp(&N * (cone_entropy(C, f) + ε)))}) ≤ " +
			"exp(-(c * &N)) * &card(«all»)",
		Abbrev: Abbrev{
			{Name: "share", Text: "λz:(num → num). " +
				"    &card({y:num → num | y ∈ cone_assignments(C) ∧ f(y) = f(z)}) / &card(cone_assignments(C))"},
			{Name: "all", Text: "cone_assignments(cone_copies(K, C, N))"},
			{Name: "weight", Text: "λx:(num → num). Π_{i<N} exp(t * -log(«share»(«part»(i, x))))"},
			{Name: "moment", Text: "Σ_{z∈cone_assignments(C)} exp(t * -log(«share»(z)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		ε, t, c *Expr[Real],
		N *Expr[Nat],
		F *Arrow[Fun[Nat, Nat], Nat],
		finiteC, nonempty, rate, moment, code Fact,
	) {
		ofC := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		below := a.TermAs[Set[Nat]]("{i:num | i < N}")
		total := a.TermAs[Real]("&card(cone_assignments(C))")
		count := a.Have(
			"the assignments of the copies are finitely many, the N-th power of those of C",
			"finite(«all») ∧ card(«all») = card(cone_assignments(C)) ^ N",
			By(finiteC, At(ConeCopiesAssignmentsCard, K, C, N)))
		Y, allDef := a.LetAs[Set[Fun[Nat, Nat]]]("Y", "«all»")
		u, exponentDef := a.LetAs[Real]("u", "&N * (cone_entropy(C, f) + ε)")
		atLeastOne := a.Have(
			"C has an assignment",
			"1 ≤ card(cone_assignments(C))",
			ByArith(finiteC, nonempty, cardinality.CardEqZero.At(ofC)))
		realCount := a.Have(
			"as real numbers, the assignments of the copies number the N-th power of those of C",
			"&card(Y) = &card(cone_assignments(C)) ^ N",
			ByArith(count, real_pow.OfNumPow.At(a.TermAs[Nat]("card(cone_assignments(C))"), N)))
		countSign := a.Have(
			"a positive number",
			"&0 < &card(cone_assignments(C)) ^ N",
			ByArith(atLeastOne, real_pow.PowPos.At(total, N)))
		heavy := a.Have(
			"an assignment with a small class has a weight of at least exp(t · u)",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ Y",
					"¬(&card(Y) ≤ &card({y:num → num | y ∈ Y ∧ F(y) = F(x)}) * exp(u))",
				},
				Conclusion: "exp(t * u) ≤ «weight»(x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]()
				small := b.Assume()
				classBox := b.Have(
					"the class of x is the box of the assignments whose parts have the values of the parts of x",
					"{y:num → num | y ∈ Y ∧ F(y) = F(x)} = "+
						"{y:num → num | y ∈ Y ∧ ∀i:num. i < N ⇒ f(«part»(i, y)) = f(«part»(i, x))}",
					BySets(code, small))
				boxShare := b.Have(
					"whose proportion among the assignments of the copies is the product of the shares of the parts",
					"&card({y:num → num | y ∈ Y ∧ ∀i:num. i < N ⇒ f(«part»(i, y)) = f(«part»(i, x))}) / &card(Y) = "+
						"Π_{i<N} «share»(«part»(i, x))",
					By(finiteC, nonempty, allDef, At(ConeCopiesCodeShare, K, C, f, N, x)))
				shares := b.Have(
					"the shares of the parts are positive",
					"∀i:num. i ∈ {i:num | i < N} ⇒ &0 < «share»(«part»(i, x))",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]()
						isIndex := d.Assume()
						partIn := d.Have(
							"the part i of x is an assignment of C",
							"«part»(i, x) ∈ cone_assignments(C)",
							BySets(allDef, isIndex, small, At(ConeCopiesAssignmentParts, K, C, N, x, i)))
						d.Show(
							"and the share of an assignment is positive",
							By(
								partIn,
								finiteC,
								nonempty,
								At(ConeValueShareBounds, C, f, d.TermAs[Fun[Nat, Nat]]("«part»(i, x)"))))
					}))
				logs := b.Have(
					"so their product is positive, with the sum of their logarithms for logarithm",
					"&0 < Π_{i<N} «share»(«part»(i, x)) ∧ "+
						"log(Π_{i<N} «share»(«part»(i, x))) = Σ_{i<N} log(«share»(«part»(i, x)))",
					By(
						shares,
						num_segment.FiniteBelowStrict.At(N),
						real_exp_log.LogProduct.At(below, b.TermAs[Fun[Nat, Real]]("λi:num. «share»(«part»(i, x))"))))
				r, _ := b.LetAs[Real]("r", "Π_{i<N} «share»(«part»(i, x))")
				classShare := b.Have(
					"the class of x makes up the proportion r of the assignments of the copies",
					"&card({y:num → num | y ∈ Y ∧ F(y) = F(x)}) / &card(Y) = r",
					By(classBox, boxShare))
				belowOne := b.Have(
					"which, the class being small, is less than exp(−u)",
					"r * exp(u) < &1",
					ByArith(realCount, classShare, countSign, small))
				belowInverse := b.Have(
					"that is",
					"r < exp(-u)",
					ByArith(belowOne, real_exp_log.ExpPositive.At(u), real_exp_log.ExpNeg.At(u)))
				minusU := b.TermAs[Real]("-u")
				logBelow := b.Have(
					"so its logarithm is less than −u",
					"log(r) < -u",
					ByArith(
						belowInverse,
						logs,
						real_exp_log.ExpPositive.At(minusU),
						real_exp_log.LogLessIff.At(r, b.TermAs[Real]("exp(-u)")),
						real_exp_log.LogExp.At(minusU)))
				exponent := b.Have(
					"the exponent of the weight is t times minus the sum of the logarithms of the shares",
					"Σ_{i<N} t * -log(«share»(«part»(i, x))) = t * -(Σ_{i<N} log(«share»(«part»(i, x))))",
					By(
						real_sum.ScalarLeft.At(t, b.TermAs[Fun[Nat, Real]]("λi:num. -log(«share»(«part»(i, x)))"), below),
						real_sum.Neg.At(b.TermAs[Fun[Nat, Real]]("λi:num. log(«share»(«part»(i, x)))"), below)))
				asExponential := b.Have(
					"the weight is the exponential of that exponent",
					"«weight»(x) = exp(Σ_{i<N} t * -log(«share»(«part»(i, x))))",
					By(
						num_segment.FiniteBelowStrict.At(N),
						real_exp_log.ProductExp.At(
							below, b.TermAs[Fun[Nat, Real]]("λi:num. t * -log(«share»(«part»(i, x)))"))))
				above := b.Have(
					"and the exponent exceeds t · u",
					"t * u < Σ_{i<N} t * -log(«share»(«part»(i, x)))",
					ByArith(exponent, logBelow, rate, logs))
				b.Show(
					"where the exponential is increasing",
					ByArith(
						asExponential,
						above,
						real_exp_log.ExpLessIff.At(
							b.TermAs[Real]("t * u"), b.TermAs[Real]("Σ_{i<N} t * -log(«share»(«part»(i, x)))"))))
			}))
		R, rareDef := a.LetAs[Set[Fun[Nat, Nat]]](
			"R", "{x:num → num | x ∈ Y ∧ ¬(&card(Y) ≤ &card({y:num → num | y ∈ Y ∧ F(y) = F(x)}) * exp(u))}")
		onRare := a.Have(
			"the assignments with a small class are assignments "+
				"of the copies, each of weight at least exp(t · u)",
			"R ⊆ Y ∧ (∀x:(num → num). x ∈ R ⇒ exp(t * u) ≤ «weight»(x))",
			BySets(heavy, rareDef))
		finiteRare := a.Have(
			"finitely many",
			"finite(R)",
			By(count, onRare, finite_set.FiniteSubset.At(R, Y)))
		lower := a.Have(
			"so their weights sum to at least their number times exp(t · u)",
			"&card(R) * exp(t * u) ≤ Σ_{x∈R} «weight»(x)",
			ByArith(
				finiteRare,
				onRare,
				real_sum.Const.At(R, a.TermAs[Real]("exp(t * u)")),
				real_sum.Monotone.At(
					R,
					a.TermAs[Fun[Fun[Nat, Nat], Real]]("λx:(num → num). exp(t * u)"),
					a.TermAs[Fun[Fun[Nat, Nat], Real]]("λx:(num → num). «weight»(x)"))))
		weights := a.Have(
			"a weight, a product of exponentials, is not negative",
			"∀x:(num → num). &0 ≤ «weight»(x)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]()
				factors := b.Have(
					"its factors are exponentials",
					"∀i:num. i ∈ {i:num | i < N} ⇒ &0 ≤ exp(t * -log(«share»(«part»(i, x))))",
					Derive(func(d *Argument) {
						d.FixAs[Nat]()
						d.Assume()
						d.Show(
							"and an exponential is positive",
							ByArith(real_exp_log.ExpPositive.At(d.TermAs[Real]("t * -log(«share»(«part»(i, x)))"))))
					}))
				b.Show(
					"and a product of nonnegative factors is not negative",
					By(
						factors,
						real_product.Nonneg.At(
							below, b.TermAs[Fun[Nat, Real]]("λi:num. exp(t * -log(«share»(«part»(i, x))))"))))
			}))
		upper := a.Have(
			"so the weights of the assignments with a small class sum to at most the weights of all",
			"Σ_{x∈R} «weight»(x) ≤ Σ_{x∈Y} «weight»(x)",
			By(
				weights,
				count,
				onRare,
				real_sum.Subset.At(R, Y, a.TermAs[Fun[Fun[Nat, Nat], Real]]("λx:(num → num). «weight»(x)"))))
		whole := a.Have(
			"which is the N-th power of the sum over the assignments of C",
			"Σ_{x∈Y} «weight»(x) = «moment» ^ N",
			By(
				allDef,
				finiteC,
				nonempty,
				At(
					ConeCopiesAssignmentsSum,
					K,
					C,
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Real]]("λi:num. λz:(num → num). exp(t * -log(«share»(z)))"),
					N),
				real_product.ProductConst.At(below, a.TermAs[Real]("«moment»")),
				num_segment.FiniteBelowStrict.At(N),
				num_segment.CardBelowStrict.At(N)))
		terms := a.Have(
			"the terms of that sum are exponentials, not negative",
			"∀z:(num → num). z ∈ cone_assignments(C) ⇒ &0 ≤ exp(t * -log(«share»(z)))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]()
				b.Assume()
				b.Show(
					"an exponential is positive",
					ByArith(real_exp_log.ExpPositive.At(b.TermAs[Real]("t * -log(«share»(z))"))))
			}))
		momentSign := a.Have(
			"so the sum is not negative",
			"&0 ≤ «moment»",
			By(
				terms,
				real_sum.Nonneg.At(
					ofC, a.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). exp(t * -log(«share»(z)))"))))
		powered := a.Have(
			"and its N-th power is at most that of its bound",
			"«moment» ^ N ≤ (&card(cone_assignments(C)) * exp(t * (cone_entropy(C, f) + ε) - c)) ^ N",
			By(
				momentSign,
				moment,
				real_pow.PowMonoBase.At(
					a.TermAs[Real]("«moment»"),
					a.TermAs[Real]("&card(cone_assignments(C)) * exp(t * (cone_entropy(C, f) + ε) - c)"),
					N)))
		exponents := a.Have(
			"N times the exponent of the bound is t · u − c · N",
			"&N * (t * (cone_entropy(C, f) + ε) - c) = t * u + -(c * &N)",
			ByArith(exponentDef))
		split := a.Have(
			"so the N-th power of the exponential of the bound is exp(t · u) times exp(−c · N)",
			"exp(t * (cone_entropy(C, f) + ε) - c) ^ N = exp(t * u) * exp(-(c * &N))",
			By(
				exponents,
				real_exp_log.ExpNatMul.At(N, a.TermAs[Real]("t * (cone_entropy(C, f) + ε) - c")),
				real_exp_log.ExpAdd.At(a.TermAs[Real]("t * u"), a.TermAs[Real]("-(c * &N)"))))
		closed := a.Have(
			"and the N-th power of the bound is the number of assignments of the copies times that",
			"(&card(cone_assignments(C)) * exp(t * (cone_entropy(C, f) + ε) - c)) ^ N = "+
				"&card(Y) * (exp(t * u) * exp(-(c * &N)))",
			ByArith(
				realCount,
				split,
				real_pow.MulPowDistrib.At(total, a.TermAs[Real]("exp(t * (cone_entropy(C, f) + ε) - c)"), N)))
		a.Show(
			"the positive factor exp(t · u) cancels",
			ByArith(closed, whole, lower, powered, upper, real_exp_log.ExpPositive.At(a.TermAs[Real]("t * u"))))
	}),
})}

// ConeCopiesTypicalCode — for a context C with finitely many assignments, at least one, a
// value f and ε > 0 there is c > 0 such that every code F of the N values of f
// on N copies of C has a coarser code G below a bound q with
// log q ≤ N · (H + ε) + log 2, H the entropy of f: G is a function of F,
// determines F where it is not 0, and is 0 on at most exp(−c · N) times all
// the assignments. The typical assignments are those whose class under F,
// times exp(N · (H + ε)), covers all the assignments; their classes number at
// most exp(N · (H + ε)), G numbers them from 1 and is 0 elsewhere (the lemma on
// coding the large classes of a map on a finite set), and the assignments that
// are not typical are rare (ConeCopiesRareCodes).
var ConeCopiesTypicalCode = coneCopiesTypicalCodeThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesTypicalCode",
	Key:  "prop_8b42012b15d7cf8c",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). ∀C:cone_context(A). ∀f:((num → num) → num). ∀ε:real.",
		Hypotheses: []string{
			"finite(cone_assignments(C))",
			"cone_assignments(C) ≠ ∅",
			"&0 < ε",
		},
		Conclusion: "∃c:real. " +
			"    &0 < c ∧ " +
			"    (∀N:num. ∀F:((num → num) → num). " +
			"        (∀x y:(num → num). " +
			"            x ∈ «all»(N) ∧ y ∈ «all»(N) ⇒ " +
			"            (F(x) = F(y) ⇔ ∀i:num. i < N ⇒ f(«part»(i, x)) = f(«part»(i, y)))) ⇒ " +
			"        ∃G:((num → num) → num). ∃q:num. " +
			"            0 < q ∧ " +
			"            log(&q) ≤ &N * (cone_entropy(C, f) + ε) + log(&2) ∧ " +
			"            (∀x:(num → num). x ∈ «all»(N) ⇒ G(x) < q) ∧ " +
			"            (∀x y:(num → num). x ∈ «all»(N) ∧ y ∈ «all»(N) ∧ F(x) = F(y) ⇒ G(x) = G(y)) ∧ " +
			"            (∀x y:(num → num). " +
			"                x ∈ «all»(N) ∧ y ∈ «all»(N) ∧ G(x) = G(y) ∧ G(x) ≠ 0 ⇒ F(x) = F(y)) ∧ " +
			"            &card({x:num → num | x ∈ «all»(N) ∧ G(x) = 0}) ≤ exp(-(c * &N)) * &card(«all»(N)))",
		Abbrev: Abbrev{
			{Name: "share", Text: "λz:(num → num). " +
				"    &card({y:num → num | y ∈ cone_assignments(C) ∧ f(y) = f(z)}) / &card(cone_assignments(C))"},
			{Name: "all", Text: "λn:num. cone_assignments(cone_copies(K, C, n))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Coding the large classes of a map on a finite set: the classes that, times E, cover the set
		// number at most E, so a code G numbers them from 1 and is 0 on the rest.
		coding := ctx.Lemma(Statement{
			Binders: "∀Y:set(num → num). ∀F:((num → num) → num). ∀E:real.",
			Hypotheses: []string{
				"finite(Y)",
				"Y ≠ ∅",
				"&1 ≤ E",
			},
			Conclusion: "∃G:((num → num) → num). ∃q:num. " +
				"    0 < q ∧ " +
				"    &q ≤ &2 * E ∧ " +
				"    (∀x:(num → num). x ∈ Y ⇒ G(x) < q) ∧ " +
				"    (∀x y:(num → num). x ∈ Y ∧ y ∈ Y ∧ F(x) = F(y) ⇒ G(x) = G(y)) ∧ " +
				"    (∀x y:(num → num). x ∈ Y ∧ y ∈ Y ∧ G(x) = G(y) ∧ G(x) ≠ 0 ⇒ F(x) = F(y)) ∧ " +
				"    {x:num → num | x ∈ Y ∧ G(x) = 0} = " +
				"    {x:num → num | x ∈ Y ∧ ¬(&card(Y) ≤ &card({y:num → num | y ∈ Y ∧ F(y) = F(x)}) * E)}",
		}, func(
			b *Argument,
			Y *Expr[Set[Fun[Nat, Nat]]],
			F *Arrow[Fun[Nat, Nat], Nat],
			E *Expr[Real],
			finiteY, nonemptyY, atLeastOne Fact,
		) {
			T, typicalDef := b.LetAs[Set[Fun[Nat, Nat]]](
				"T", "{x:num → num | x ∈ Y ∧ &card(Y) ≤ &card({y:num → num | y ∈ Y ∧ F(y) = F(x)}) * E}")
			typical := b.Have(
				"an element is typical when its class, times E, covers Y",
				"∀x:(num → num). x ∈ T ⇔ x ∈ Y ∧ &card(Y) ≤ &card({y:num → num | y ∈ Y ∧ F(y) = F(x)}) * E",
				BySets(typicalDef))
			largeClasses := b.Have(
				"the typical elements are elements of Y with large classes",
				"T ⊆ Y ∧ (∀x:(num → num). x ∈ T ⇒ &card(Y) ≤ &card({y:num → num | y ∈ Y ∧ F(y) = F(x)}) * E)",
				BySets(typical))
			classes := b.Conjuncts(
				largeClasses,
				"the typical elements are elements of Y",
				"the class of each, times E, covers Y")
			inside, large := classes[0], classes[1]
			some := b.Have(
				"some number of elements, times E, covers Y: the size of Y, E being at least 1",
				"∃m:num. &card(Y) ≤ &m * E",
				Derive(func(d *Argument) {
					d.Take(d.TermAs[Nat]("card(Y)"))
					d.Show(
						"E is at least 1",
						ByArith(atLeastOne))
				}))
			m, least := b.ObtainAs[Nat](
				"let m be the least such number",
				"∃m:num. &card(Y) ≤ &m * E ∧ (∀k:num. k < m ⇒ ¬(&card(Y) ≤ &k * E))",
				By(some, nat_order.WellOrdering.At(b.TermAs[Fun[Nat, Bool]]("λm:num. &card(Y) ≤ &m * E"))),
				Named("m"))
			leastParts := b.Conjuncts(
				least,
				"m elements, times E, cover Y",
				"and no fewer do")
			covers, minimal := leastParts[0], leastParts[1]
			classSizes := b.Have(
				"the class of a typical element, which times E covers Y, has at least m elements",
				"∀x:(num → num). x ∈ T ⇒ m ≤ card({y:num → num | y ∈ Y ∧ F(y) = F(x)})",
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]("x")
					isTypical := d.Assume()
					d.Show(
						"fewer than m elements do not cover Y",
						ByArith(
							isTypical,
							large.At(x),
							minimal.At(d.TermAs[Nat]("card({y:num → num | y ∈ Y ∧ F(y) = F(x)})"))))
				}))
			counted := b.Have(
				"so m times the number of codes of the typical elements is at most the size of Y",
				"m * card(image(F, T)) ≤ card(Y)",
				By(finiteY, inside, classSizes, At(nat_sum.LargeFibresCount, Y, T, F, m)))
			inhabited := b.Have(
				"Y has an element",
				"1 ≤ card(Y)",
				ByArith(finiteY, nonemptyY, cardinality.CardEqZero.At(Y)))
			positive := b.Have(
				"so m is not 0",
				"0 < m",
				ByArith(inhabited, covers))
			fewCodes := b.Have(
				"and the codes of the typical elements number at most E, m times E covering Y",
				"&card(image(F, T)) ≤ E",
				ByArith(positive, counted, covers))
			S, codesDef := b.LetAs[Set[Nat]]("S", "image(F, T)")
			finiteCodes := b.Have(
				"they are finitely many",
				"finite(S)",
				By(
					Normalized,
					codesDef,
					finiteY,
					largeClasses,
					finite_set.FiniteSubset.At(T, Y),
					finite_set.FiniteImage.At(F, T)))
			ι, numbering := b.ObtainAs[Fun[Nat, Nat]](
				"a numbering ι of the typical codes by the numbers from 1 to their count",
				"∃ι:(num → num). injective_on(S, ι) ∧ (∀c:num. c ∈ S ⇒ 1 ≤ ι(c) ∧ ι(c) < 1 + card(S))",
				By(finiteCodes, num_segment.FiniteNumberingFrom.At(S, b.TermAs[Nat]("1"))))
			b.Take(b.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). COND(x ∈ T, ι(F(x)), 0)"))
			b.Take(b.TermAs[Nat]("1 + card(S)"))
			doubled := b.Have(
				"the bound q, one more than the count of the typical codes, is at most 2 · E",
				"&(1 + card(S)) ≤ &2 * E",
				ByArith(atLeastOne, fewCodes))
			numbered := b.Have(
				"the code of a typical element has a number from 1 to the count",
				"∀x:(num → num). x ∈ T ⇒ 1 ≤ ι(F(x)) ∧ ι(F(x)) < 1 + card(S)",
				BySets(codesDef, numbering))
			bounded := b.Have(
				"so G stays below q",
				"∀x:(num → num). x ∈ Y ⇒ COND(x ∈ T, ι(F(x)), 0) < 1 + card(S)",
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]()
					d.Assume()
					d.Show(
						"it is 0 or the number of a typical code",
						ByArith(numbered.At(x)))
				}))
			constant := b.Have(
				"G is the same on two elements with one code",
				"∀x y:(num → num). x ∈ Y ∧ y ∈ Y ∧ F(x) = F(y) ⇒ COND(x ∈ T, ι(F(x)), 0) = COND(y ∈ T, ι(F(y)), 0)",
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]()
					y := d.FixAs[Fun[Nat, Nat]]()
					sameCode := d.Assume()
					sameClass := d.Have(
						"they have one class",
						"{z:num → num | z ∈ Y ∧ F(z) = F(x)} = {z:num → num | z ∈ Y ∧ F(z) = F(y)}",
						BySets(sameCode))
					alike := d.Have(
						"so one is typical exactly when the other is",
						"x ∈ T ⇔ y ∈ T",
						By(typical.At(x), typical.At(y), sameClass, sameCode))
					d.Show(
						"and G numbers the one code, or is 0 on both",
						By(Normalized, alike, sameCode))
				}))
			separating := b.Have(
				"two elements where G takes one value other than 0 have one code",
				Statement{
					Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"x ∈ Y",
						"y ∈ Y",
						"COND(x ∈ T, ι(F(x)), 0) = COND(y ∈ T, ι(F(y)), 0)",
						"COND(x ∈ T, ι(F(x)), 0) ≠ 0",
					},
					Conclusion: "F(x) = F(y)",
				},
				Derive(func(d *Argument) {
					d.FixAs[Fun[Nat, Nat]]()
					d.FixAs[Fun[Nat, Nat]]()
					sameNumber := d.Assume()
					both := d.Have(
						"both are typical, their codes with one number",
						"x ∈ T ∧ y ∈ T ∧ ι(F(x)) = ι(F(y))",
						By(sameNumber))
					codes := d.Have(
						"their codes are typical codes",
						"F(x) ∈ S ∧ F(y) ∈ S",
						BySets(codesDef, both))
					d.Show(
						"which the numbering tells apart",
						By(numbering, codes, both, functions.InjectiveOnDef.At(S, ι)))
				}))
			zeroOff := b.Have(
				"G is 0 exactly off the typical elements",
				"∀x:(num → num). COND(x ∈ T, ι(F(x)), 0) = 0 ⇔ x ∉ T",
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]()
					d.Cases(d.TermAs[Bool]("x ∈ T"))
					d.When(
						"at a typical element",
						func(e *Argument, isTypical Fact) {
							e.Show(
								"G is the number of its code, at least 1",
								ByArith(numbered.At(x), isTypical))
						})
					d.Otherwise(
						"at the others",
						func(e *Argument, notTypical Fact) {
							e.Show(
								"G is 0",
								By(notTypical))
						})
				}))
			zeroSet := b.Have(
				"so the elements where G is 0 are those with a small class",
				"{x:num → num | x ∈ Y ∧ COND(x ∈ T, ι(F(x)), 0) = 0} = "+
					"{x:num → num | x ∈ Y ∧ ¬(&card(Y) ≤ &card({y:num → num | y ∈ Y ∧ F(y) = F(x)}) * E)}",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]()
					d.Show(
						"an element that is not typical has a small class",
						BySets(zeroOff.At(x), typical.At(x)))
				}))
			b.Show(
				"so G and q are as required",
				ByArith(doubled, bounded, constant, separating, zeroSet))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C *Expr[ConeContext[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			ε *Expr[Real],
			finiteC, nonempty, positive Fact,
		) {
			ofC := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
			t, c, rate := a.Obtain2As[Real, Real](
				"a rate t and a margin c bounding the exponential moment of the lengths",
				"∃t c:real. "+
					"    &0 < t ∧ "+
					"    &0 < c ∧ "+
					"    Σ_{z∈cone_assignments(C)} exp(t * -log(«share»(z))) ≤ "+
					"    &card(cone_assignments(C)) * exp(t * (cone_entropy(C, f) + ε) - c)",
				By(finiteC, nonempty, positive, At(ConeEntropyExponentialMoment, C, f, ε)))
			a.Take(c)
			a.Show(
				"the margin c serves for every N and every code",
				SplitConj(
					Case(
						"the margin is positive",
						By(rate)),
					Case(
						"every code has a coarser code that is short and vanishes on few assignments",
						Derive(func(b *Argument) {
							N := b.FixAs[Nat]()
							F := b.FixAs[Fun[Fun[Nat, Nat], Nat]]()
							code := b.Assume()
							count := b.Have(
								"the assignments of the copies are finitely many, the N-th power of those of C",
								"finite(«all»(N)) ∧ card(«all»(N)) = card(cone_assignments(C)) ^ N",
								By(finiteC, At(ConeCopiesAssignmentsCard, K, C, N)))
							rare := b.Have(
								"the assignments whose class under F is small against exp(N · (H + ε)) are rare",
								"&card({x:num → num | "+
									"        x ∈ «all»(N) ∧ "+
									"        ¬(&card(«all»(N)) ≤ "+
									"            &card({y:num → num | y ∈ «all»(N) ∧ F(y) = F(x)}) * "+
									"            exp(&N * (cone_entropy(C, f) + ε)))}) ≤ "+
									"exp(-(c * &N)) * &card(«all»(N))",
								By(finiteC, nonempty, rate, code, At(ConeCopiesRareCodes, K, C, f, ε, t, c, N, F)))
							entropySign := b.Have(
								"the entropy is not negative",
								"&0 ≤ cone_entropy(C, f)",
								By(finiteC, nonempty, At(ConeEntropyNonneg, C, f)))
							Y, _ := b.LetAs[Set[Fun[Nat, Nat]]]("Y", "«all»(N)")
							E, boundDef := b.LetAs[Real]("E", "exp(&N * (cone_entropy(C, f) + ε))")
							exponentSign := b.Have(
								"the exponent N · (H + ε) is not negative",
								"&0 ≤ &N * (cone_entropy(C, f) + ε)",
								ByArith(entropySign, positive))
							atLeastOne := b.Have(
								"so E is at least 1",
								"&1 ≤ E",
								ByArith(
									boundDef,
									exponentSign,
									real_exp_log.ExpTangent.At(b.TermAs[Real]("&N * (cone_entropy(C, f) + ε)"))))
							someC := b.Have(
								"C has an assignment",
								"1 ≤ card(cone_assignments(C))",
								ByArith(finiteC, nonempty, cardinality.CardEqZero.At(ofC)))
							someY := b.Have(
								"so the copies have one",
								"1 ≤ card(Y)",
								ByArith(someC, count))
							nonemptyY := b.Have(
								"and their assignments are not empty",
								"Y ≠ ∅",
								ByArith(someY, count, cardinality.CardEqZero.At(Y)))
							G, q, coded := b.Unpack2As[Fun[Fun[Nat, Nat], Nat], Nat](
								GroupPremises(count, nonemptyY, atLeastOne, At(coding, Y, F, E)), "G", "q")
							coarse := b.Conjuncts(
								coded,
								"the bound q is positive",
								"and at most 2 · E",
								"G stays below q",
								"G is the same on two assignments with one code",
								"two assignments where G takes one value other than 0 have one code",
								"the assignments where G is 0 are those with a small class")
							positiveQ, doubled, bounded, constant, separating, zeroSet := coarse[0],
								coarse[1],
								coarse[2],
								coarse[3],
								coarse[4],
								coarse[5]
							b.Take(G)
							b.Take(q)
							logBound := b.Have(
								"the logarithm of q is at most log 2 + N · (H + ε)",
								"log(&q) ≤ &N * (cone_entropy(C, f) + ε) + log(&2)",
								ByArith(
									boundDef,
									atLeastOne,
									positiveQ,
									doubled,
									real_exp_log.LogLessIff.At(b.TermAs[Real]("&2 * E"), b.TermAs[Real]("&q")),
									real_exp_log.LogMul.At(b.TermAs[Real]("&2"), E),
									real_exp_log.LogExp.At(b.TermAs[Real]("&N * (cone_entropy(C, f) + ε)"))))
							few := b.Have(
								"the assignments where G is 0, those with a small class, are rare",
								"&card({x:num → num | x ∈ Y ∧ G(x) = 0}) ≤ exp(-(c * &N)) * &card(Y)",
								By(zeroSet, rare))
							b.Show(
								"so G and q are as required",
								ByArith(positiveQ, constant, separating, bounded, logBound, few))

						}))))
		})
	}),
})}
