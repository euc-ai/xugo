package finite_polyhedra

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteProjection eliminates coordinates from finite weak affine inequalities.
// Nonnegative row combinations certify the projected inequalities, with rational
// combinations when the matrix is rational.
var FiniteProjection = finiteProjectionThm{family.Add(registry.ProofEntry{
	Name: "FiniteProjection",
	Key:  "prop_dfd43ac57f41426e",
	Reading: "Eliminating coordinates from finite weak affine inequalities " +
		"gives an equivalent projected system with nonnegative row certificates and " +
		"feasible back-substitution. Rational matrices allow rational multipliers.",
	Build: family.Sections(Statement{
		Binders: "∀m n k:num. ∀A:(num → num → real). ∀b:(num → real).",
		Hypotheses: []string{
			"k ≤ n",
		},
		Conclusion: "∃C:set(num → real). " +
			"    finite(C) ∧ " +
			"    (∀w:(num → real). " +
			"        w ∈ C ⇒ " +
			"        (∀i:num. " +
			"            i < m ⇒ " +
			"            &0 ≤ w(i) ∧ rational(w(i)) ∨ " +
			"            (¬(∀p q:num. p < m ∧ q < n ⇒ rational(A(p, q))) ∧ &0 ≤ w(i))) ∧ " +
			"        (∀j:num. k ≤ j ∧ j < n ⇒ Σ_{i<m} w(i) * A(i, j) = &0)) ∧ " +
			"    (∀x:(num → real). " +
			"        (∀w:(num → real). w ∈ C ⇒ Σ_{i<m} w(i) * (Σ_{j<k} A(i, j) * x(j) - b(i)) ≤ &0) ⇔ " +
			"        ∃y:(num → real). " +
			"            (∀j:num. j < k ⇒ y(j) = x(j)) ∧ (∀i:num. i < m ⇒ Σ_{j<n} A(i, j) * y(j) ≤ b(i)))",
		Abbrev: Abbrev{
			{Name: "zeroRows", Text: "{r:B | r ∈ S ∧ a(r) = &0}"},
			{Name: "negative", Text: "{v:B | v ∈ S ∧ a(v) < &0}"},
			{Name: "positive", Text: "{w:B | w ∈ S ∧ &0 < a(w)}"},
			{Name: "lower", Text: "image(λv:B. c(v) / -a(v), «negative»)"},
			{Name: "upper", Text: "image(λw:B. -c(w) / a(w), «positive»)"},
			{Name: "paired", Text: "{f(v, w) | v:B, w:B | v ∈ «negative» ∧ w ∈ «positive»}"},
			{Name: "updated", Text: "λj:num. COND(j = k, t, x(j))"},
			{Name: "slope", Text: "λi:num. w(i) * A(i, k)"},
			{Name: "intercept", Text: "λi:num. w(i) * (Σ_{j<k} A(i, j) * x(j) - b(i))"},
			{Name: "augmented", Text: "λi:num. w(i) * (Σ_{j<suc(k)} A(i, j) * «updated»(j) - b(i))"},
			{Name: "formation", Text: "λS:set(B). λa:(B → real). λf:(B → B → B). λD:set(B). ∀r:B. " +
				"    r ∈ D ⇔ r ∈ S ∧ a(r) = &0 ∨ (∃v w:B. v ∈ S ∧ w ∈ S ∧ a(v) < &0 ∧ &0 < a(w) ∧ r = f(v, w))"},
			{Name: "combination", Text: "λa c:(B → real). λf:(B → B → B). ∀v w:B. " +
				"    c(f(v,w)) = -a(v) * c(w) + a(w) * c(v)"},
			{Name: "criterion", Text: "λS:set(B). λa c:(B → real). " +
				"    (∀w:B. w ∈ S ∧ a(w) = &0 ⇒ c(w) ≤ &0) ∧ " +
				"    (∀v w:B. v ∈ S ∧ w ∈ S ∧ a(v) < &0 ∧ &0 < a(w) ⇒ -a(v) * c(w) + a(w) * c(v) ≤ &0)"},
			{Name: "certificate", Text: "λk:num. λw:(num → real). " +
				"    (∀i:num. " +
				"        i < m ⇒ " +
				"        &0 ≤ w(i) ∧ rational(w(i)) ∨ " +
				"        (¬(∀p q:num. p < m ∧ q < n ⇒ rational(A(p, q))) ∧ &0 ≤ w(i))) ∧ " +
				"    (∀j:num. k ≤ j ∧ j < n ⇒ Σ_{i<m} w(i) * A(i, j) = &0)"},
			{Name: "Q", Text: "(∀p q:num. p < m ∧ q < n ⇒ rational(A(p, q)))"},
			{Name: "coefficientAt", Text: "λv:(num → real). Σ_{i<m} v(i) * A(i, k)"},
			{Name: "pair", Text: "λv w:(num → real). λi:num. " +
				"    -«coefficientAt»(v) * w(i) + «coefficientAt»(w) * v(i)"},
			{Name: "column", Text: "λj:num. λi:num. A(i,j)"},
			{Name: "residual", Text: "λk:num. λx w:(num → real). " +
				"    Σ_{i<m} w(i) * (Σ_{j<k} A(i, j) * x(j) - b(i))"},
			{Name: "feasible", Text: "λk:num. λx:(num → real). ∃y:(num → real). " +
				"    (∀j:num. j < k ⇒ y(j) = x(j)) ∧ (∀i:num. i < m ⇒ Σ_{j<n} A(i, j) * y(j) ≤ b(i))"},
			{Name: "basis", Text: "λl i:num. COND(i = l, &1, &0)"},
			{Name: "standard", Text: "image(«basis», {i:num | i < m})"},
			{Name: "projected", Text: "λk:num. ∃C:set(num → real). " +
				"    finite(C) ∧ " +
				"    (∀w:(num → real). w ∈ C ⇒ «certificate»(k,w)) ∧ " +
				"    (∀x:(num → real). (∀w:(num → real). w ∈ C ⇒ «residual»(k,x,w) ≤ &0) ⇔ «feasible»(k,x))"},
			{Name: "lifted", Text: "λC:set(num → real). λx:(num → real). ∃t:real. ∀w:(num → real). " +
				"    w ∈ C ⇒ «coefficientAt»(w) * t + «residual»(k,x,w) ≤ &0"},
			{Name: "slopeInput", Text: "λx:(num → real). λi:num. (Σ_{j<k} A(i,j) * x(j)) - b(i)"},
			{Name: "changeAt", Text: "λx:(num → real). λk:num. λt:real. λj:num. COND(j = k, t, x(j))"},
			{Name: "testAt", Text: "λC:set(num → real). λk:num. λx:(num → real). ∀w:(num → real). " +
				"    w ∈ C ⇒ «residual»(k,x,w) ≤ &0"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			intersectBounds := ctx.Lemma(Statement{
				Binders: "∀L U:set(real).",
				Hypotheses: []string{
					"finite(L)",
					"finite(U)",
					"∀l u:real. l ∈ L ∧ u ∈ U ⇒ l ≤ u",
				},
				Conclusion: "∃t:real. (∀l:real. l ∈ L ⇒ l ≤ t) ∧ (∀u:real. u ∈ U ⇒ t ≤ u)",
			}, func(a *Argument, L, U *Expr[Set[Real]], bounds Fact) {
				a.Cases(a.TermAs[Bool]("L = ∅"))
				a.When(
					"there is no lower bound",
					func(b *Argument, lowerEmpty Fact) {
						b.Cases(b.TermAs[Bool]("U = ∅"))
						b.When(
							"zero satisfies the empty system",
							func(c *Argument, upperEmpty Fact) {
								c.Take(c.TermAs[Real]("&0"))
								c.Show(
									"both families of bounds are empty",
									BySets(lowerEmpty, upperEmpty))
							})
						b.Otherwise(
							"take the smallest upper endpoint",
							func(c *Argument, upperNonempty Fact) {
								c.Take(c.TermAs[Real]("inf(U)"))
								c.Show(
									"the smallest upper endpoint satisfies all bounds",
									SplitConj(
										Case(
											"there are no lower bounds to check",
											BySets(lowerEmpty)),
										Case(
											"the infimum lies below every upper bound",
											By(upperNonempty, bounds, At(real_sup_inf.InfFiniteAttained, U))),
									))
							})
					})
				a.Otherwise(
					"take the largest lower endpoint",
					func(b *Argument, lowerNonempty Fact) {
						parts := b.Conjuncts(
							bounds,
							"the lower bounds are finite",
							"the upper bounds are finite",
							"every lower bound lies below every upper bound")
						greatest := b.Have(
							"the finite lower bounds attain their maximum",
							"sup(L) ∈ L ∧ (∀l:real. l ∈ L ⇒ l ≤ sup(L))",
							By(lowerNonempty, bounds, At(real_sup_inf.SupFiniteAttained, L)))
						facts := b.Conjuncts(
							greatest,
							"the maximum is a lower bound value",
							"the maximum dominates the lower bounds")
						b.Take(b.TermAs[Real]("sup(L)"))
						b.Show(
							"the maximum of the lower bounds lies in the interval",
							SplitConj(
								Case(
									"the maximum dominates the lower bounds",
									By(facts[1])),
								Case(
									"the maximum is below each upper bound",
									Derive(func(c *Argument) {
										u := c.FixAs[Real]("upperBound")
										upperMember := c.Assume()
										c.Show(
											"compare the attained lower maximum with this upper bound",
											By(facts[0], upperMember, parts[2].At(c.TermAs[Real]("sup(L)"), u)))
									})),
							))
					})
			})
			eliminateScalar := ctx.Lemma(Statement{
				Binders:    "∀S:set(B). ∀a c:(B → real).",
				Hypotheses: []string{"finite(S)"},
				Conclusion: "(∃t:real. ∀w:B. w ∈ S ⇒ a(w) * t + c(w) ≤ &0) ⇔ «criterion»(S, a, c)",
			}, func(block *Argument, S *Expr[Set[B]], a, c *Arrow[B, Real], finiteRows Fact) {
				block.Iff()
				block.Forward(
					"a feasible scalar satisfies the zero and paired constraints",
					func(a *Argument, feasible Fact) {
						_, rowsHold := a.UnpackAs[Real](feasible, "value")
						a.Show(
							"read the zero rows and combine the signed rows",
							SplitConj(
								Case(
									"a zero coefficient leaves its constant term",
									Derive(func(b *Argument) {
										row := b.FixAs[B]("row")
										zeroRow := b.Assume()
										premises := b.Conjuncts(
											zeroRow,
											"the row belongs to the system",
											"the row coefficient vanishes")
										b.Show(
											"the constant term already satisfies its inequality",
											ByArith(premises[0], premises[1], rowsHold.At(row)))
									})),
								Case(
									"pair one lower row with one upper row",
									Derive(func(b *Argument) {
										lower := b.FixAs[B]("lowerRow")
										upper := b.FixAs[B]("upperRow")
										pair := b.Assume()
										premises := b.Conjuncts(
											pair,
											"the lower row belongs to the system",
											"the upper row belongs to the system",
											"the lower coefficient is negative",
											"the upper coefficient is positive")
										lowerHolds := b.Have(
											"the given scalar satisfies the lower row",
											"a(lowerRow) * value + c(lowerRow) ≤ &0",
											By(premises[0], rowsHold.At(lower)))
										upperHolds := b.Have(
											"the given scalar satisfies the upper row",
											"a(upperRow) * value + c(upperRow) ≤ &0",
											By(premises[1], rowsHold.At(upper)))
										b.Show(
											"add the rows with positive weights to cancel the scalar",
											ByArith(premises[2], premises[3], lowerHolds, upperHolds))
									})),
							))
					})
				block.Backward(
					"the zero and paired constraints give a feasible scalar",
					func(a *Argument, criteria Fact) {
						conditions := a.Conjuncts(
							criteria,
							"every zero row holds",
							"every signed pair satisfies its compatibility inequality")
						negativeRows := a.Have(
							"the negative rows form a finite set",
							"finite(«negative»)",
							By(finiteRows, finite_set.FiniteRestrict.At(S, a.TermAs[Set[B]]("λv:B. a(v) < &0"))))
						positiveRows := a.Have(
							"the positive rows form a finite set",
							"finite(«positive»)",
							By(finiteRows, finite_set.FiniteRestrict.At(S, a.TermAs[Set[B]]("λw:B. &0 < a(w)"))))
						lowerFinite := a.Have(
							"there are finitely many lower bounds",
							"finite(«lower»)",
							By(
								negativeRows,
								finite_set.FiniteImage.At(
									a.TermAs[Fun[B, Real]]("λv:B. c(v) / -a(v)"), a.TermAs[Set[B]]("«negative»"))))
						upperFinite := a.Have(
							"there are finitely many upper bounds",
							"finite(«upper»)",
							By(
								positiveRows,
								finite_set.FiniteImage.At(
									a.TermAs[Fun[B, Real]]("λw:B. -c(w) / a(w)"), a.TermAs[Set[B]]("«positive»"))))
						compatible := a.Have(
							"every lower bound lies below every upper bound",
							"∀l u:real. l ∈ «lower» ∧ u ∈ «upper» ⇒ l ≤ u",
							Derive(func(b *Argument) {
								b.FixAs[Real]("lowerValue")
								b.FixAs[Real]("upperValue")
								members := b.Conjuncts(
									b.Assume(),
									"a lower bound value",
									"an upper bound value")
								lower, lowerDetails := b.Obtain(
									"the row determining the lower bound",
									"∃v:B. v ∈ S ∧ a(v) < &0 ∧ lowerValue = c(v) / -a(v)",
									Named("lowerRow"),
									BySets(members[0]))
								lowerFacts := b.Conjuncts(
									lowerDetails,
									"lower row membership",
									"negative coefficient",
									"the exact lower bound")
								upper, upperDetails := b.Obtain(
									"the row determining the upper bound",
									"∃w:B. w ∈ S ∧ &0 < a(w) ∧ upperValue = -c(w) / a(w)",
									Named("upperRow"),
									BySets(members[1]))
								upperFacts := b.Conjuncts(
									upperDetails,
									"upper row membership",
									"positive coefficient",
									"the exact upper bound")
								comparison := b.Have(
									"the two rows have compatible bounds",
									"-a(lowerRow) * c(upperRow) + a(upperRow) * c(lowerRow) ≤ &0",
									By(lowerFacts[1], upperFacts[1], lowerFacts[0], upperFacts[0], conditions[1].At(lower, upper)))
								positiveDivisor := b.Have(
									"the lower bound has a positive divisor",
									"&0 < -a(lowerRow)",
									ByArith(lowerFacts[1]))
								b.Show(
									"divide by the positive coefficients",
									ByArith(positiveDivisor, upperFacts[1], lowerFacts[2], upperFacts[2], comparison))
							}))
						value, interval := a.ObtainAs[Real](
							"choose a scalar in the common interval",
							"∃t:real. (∀l:real. l ∈ «lower» ⇒ l ≤ t) ∧ (∀u:real. u ∈ «upper» ⇒ t ≤ u)",
							Named("value"),
							By(
								lowerFinite,
								upperFinite,
								compatible,
								At(intersectBounds, a.TermAs[Set[Real]]("«lower»"), a.TermAs[Set[Real]]("«upper»"))))
						bounds := a.Conjuncts(
							interval,
							"the scalar lies above all lower bounds",
							"the scalar lies below all upper bounds")
						a.Take(value)
						row := a.FixAs[B]("row")
						membership := a.Assume()
						a.Cases(a.TermAs[Bool]("a(row) = &0"))
						a.When(
							"the scalar coefficient vanishes",
							func(b *Argument, zero Fact) {
								constantHolds := b.Have(
									"the zero row requires only its constant term",
									"c(row) ≤ &0",
									By(membership, zero, conditions[0].At(row)))
								b.Show(
									"substitute the zero coefficient",
									ByArith(constantHolds, zero))
							})
						a.Otherwise(
							"the scalar coefficient has strict sign",
							func(b *Argument, nonzero Fact) {
								b.Cases(b.TermAs[Bool]("a(row) < &0"))
								b.When(
									"the row imposes a lower bound",
									func(c *Argument, negative Fact) {
										lower := c.TermAs[Real]("c(row) / -a(row)")
										lowerIn := c.Have(
											"the lower bound is in the finite family",
											"c(row) / -a(row) ∈ «lower»",
											BySets(membership, negative))
										above := c.Have(
											"the chosen scalar is above this lower bound",
											"c(row) / -a(row) ≤ value",
											By(lowerIn, bounds[0].At(lower)))
										divisor := c.Have(
											"the lower bound has a positive divisor",
											"&0 < -a(row)",
											ByArith(negative))
										c.Show(
											"multiply the lower bound by its positive divisor",
											ByArith(above, divisor))
									})
								b.Otherwise(
									"the row imposes an upper bound",
									func(c *Argument, notNegative Fact) {
										positive := c.Have(
											"the remaining sign is positive",
											"&0 < a(row)",
											ByArith(nonzero, notNegative))
										upper := c.TermAs[Real]("-c(row) / a(row)")
										upperIn := c.Have(
											"the upper bound is in the finite family",
											"-c(row) / a(row) ∈ «upper»",
											BySets(membership, positive))
										below := c.Have(
											"the chosen scalar lies below this upper bound",
											"value ≤ -c(row) / a(row)",
											By(upperIn, bounds[1].At(upper)))
										c.Show(
											"multiply the upper bound by its positive coefficient",
											ByArith(below, positive))
									})
							})
					})
			})
			combineRowSums := ctx.Lemma("∀m:num. ∀v w f:(num → real). ∀p q:real. "+
				"    Σ_{i<m} (p * v(i) + q * w(i)) * f(i) = p * (Σ_{i<m} v(i) * f(i)) + q * (Σ_{i<m} w(i) * f(i))",
				func(a *Argument, m *Expr[Nat], v, w, f *Arrow[Nat, Real], p, q *Expr[Real]) {
					indices := a.TermAs[Set[Nat]]("{i:num | i < m}")
					finiteIndices := a.Have(
						"there are finitely many rows",
						"finite({i:num | i < m})",
						By(At(num_segment.FiniteBelowStrict, m)))
					firstScale := a.Have(
						"distribute the first scalar into its finite sum",
						"p * (Σ_{i<m} v(i) * f(i)) = Σ_{i<m} p * (v(i) * f(i))",
						By(At(
							real_sum.ScalarLeft.Inst[Nat](), p, a.TermAs[Fun[Nat, Real]]("λi:num. v(i) * f(i)"), indices)))
					secondScale := a.Have(
						"distribute the second scalar into its finite sum",
						"q * (Σ_{i<m} w(i) * f(i)) = Σ_{i<m} q * (w(i) * f(i))",
						By(At(
							real_sum.ScalarLeft.Inst[Nat](), q, a.TermAs[Fun[Nat, Real]]("λi:num. w(i) * f(i)"), indices)))
					addSums := a.Have(
						"add the scaled sums termwise",
						"(Σ_{i<m} p * (v(i) * f(i))) + (Σ_{i<m} q * (w(i) * f(i))) = "+
							"Σ_{i<m} (p * (v(i) * f(i)) + q * (w(i) * f(i)))",
						By(
							finiteIndices,
							At(real_sum.Add.Inst[Nat](), a.TermAs[Fun[Nat, Real]]("λi:num. p * (v(i) * f(i))"),
								a.TermAs[Fun[Nat, Real]]("λi:num. q * (w(i) * f(i))"), indices)))
					regroup := a.Have(
						"distribute each weighted entry",
						"∀i:num. (p * v(i) + q * w(i)) * f(i) = p * (v(i) * f(i)) + q * (w(i) * f(i))",
						StripQuant(),
						ByArith())
					combined := a.Have(
						"the combined row has the termwise sum",
						"Σ_{i<m} (p * v(i) + q * w(i)) * f(i) = Σ_{i<m} (p * (v(i) * f(i)) + q * (w(i) * f(i)))",
						By(
							regroup,
							At(real_sum.CongruenceEverywhere.Inst[Nat](), indices,
								a.TermAs[Fun[Nat, Real]]("λi:num. (p * v(i) + q * w(i)) * f(i)"),
								a.TermAs[Fun[Nat, Real]]("λi:num. p * (v(i) * f(i)) + q * (w(i) * f(i))"))))
					a.Show(
						"the row sum is linear",
						ByArith(firstScale, secondScale, addSums, combined))
				})
			extendCoordinateSum := ctx.Lemma("∀k:num. ∀f x:(num → real). ∀t:real. "+
				"    Σ_{j<suc(k)} f(j) * COND(j = k, t, x(j)) = (Σ_{j<k} f(j) * x(j)) + f(k) * t",
				func(a *Argument, k *Expr[Nat], f, x *Arrow[Nat, Real], t *Expr[Real]) {
					updatedSummand := a.TermAs[Fun[Nat, Real]]("λj:num. f(j) * COND(j = k, t, x(j))")
					lastTerm := a.Have(
						"peel the summand at the newly introduced coordinate",
						"Σ_{j<suc(k)} f(j) * COND(j = k, t, x(j)) = (Σ_{j<k} f(j) * COND(j = k, t, x(j))) + f(k) * t",
						ByArith(At(real_sum.BelowClauses, updatedSummand)))
					unchangedTerms := a.Have(
						"the earlier summands have unchanged coordinates",
						"∀j:num. j ∈ {i:num | i < k} ⇒ f(j) * COND(j = k, t, x(j)) = f(j) * x(j)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("index")
							member := b.Assume()
							earlier := b.Have(
								"this coordinate precedes the new coordinate",
								"index < k",
								BySets(member))
							b.Show(
								"use the original coordinate",
								ByArith(earlier))
						}))
					unchangedSum := a.Have(
						"the prefix sum is unchanged",
						"Σ_{j<k} f(j) * COND(j = k, t, x(j)) = Σ_{j<k} f(j) * x(j)",
						By(
							unchangedTerms,
							At(real_sum.Congruence.Inst[Nat](), a.TermAs[Set[Nat]]("{i:num | i < k}"),
								updatedSummand, a.TermAs[Fun[Nat, Real]]("λj:num. f(j) * x(j)"))))
					a.Show(
						"append the new summand to the old prefix sum",
						ByArith(lastTerm, unchangedSum))
				})
			formPairedRows := ctx.Lemma(Statement{
				Binders:    "∀S:set(B). ∀a:(B → real). ∀f:(B → B → B).",
				Hypotheses: []string{"finite(S)"},
				Conclusion: "∃D:set(B). finite(D) ∧ «formation»(S, a, f, D)",
			}, func(block *Argument, S *Expr[Set[B]], a *Arrow[B, Real], f *Arrow2[B, B, B], finiteRows Fact) {
				zeroFinite := block.Have(
					"the zero rows are finite",
					"finite(«zeroRows»)",
					By(finiteRows, finite_set.FiniteRestrict.At(S, block.TermAs[Set[B]]("λv:B. a(v) = &0"))))
				negativeFinite := block.Have(
					"the negative rows are finite",
					"finite(«negative»)",
					By(finiteRows, finite_set.FiniteRestrict.At(S, block.TermAs[Set[B]]("λv:B. a(v) < &0"))))
				positiveFinite := block.Have(
					"the positive rows are finite",
					"finite(«positive»)",
					By(finiteRows, finite_set.FiniteRestrict.At(S, block.TermAs[Set[B]]("λw:B. &0 < a(w)"))))
				upperFiberFinite := block.Have(
					"each lower row has a finite set of partners",
					"∀v:B. v ∈ «negative» ⇒ finite(«positive»)",
					By(positiveFinite))
				pairedFinite := block.Have(
					"the set of signed row pairs is finite",
					"finite(«paired»)",
					By(
						negativeFinite,
						upperFiberFinite,
						finite_set.FiniteProductDependent.At(
							f, block.TermAs[Set[B]]("«negative»"), block.TermAs[Fun2[B, B, Bool]]("λv:B. «positive»"))))
				block.Take(block.TermAs[Set[B]]("«zeroRows» ∪ «paired»"))
				block.Show(
					"the union describes all formed rows",
					SplitConj(
						Case(
							"the union is finite",
							By(
								zeroFinite,
								pairedFinite,
								finite_set.FiniteUnionImp.At(
									block.TermAs[Set[B]]("«zeroRows»"), block.TermAs[Set[B]]("«paired»")))),
						Case(
							"classify membership in the union",
							Derive(func(b *Argument) {
								b.FixAs[B]("row")
								membership := b.Have(
									"a member is a zero row or a pair of signed rows",
									"row ∈ («zeroRows» ∪ «paired») ⇔ "+
										"row ∈ S ∧ a(row) = &0 ∨ (∃v w:B. (v ∈ S ∧ a(v) < &0) ∧ (w ∈ S ∧ &0 < a(w)) ∧ row = f(v, w))",
									BySets())
								b.Show(
									"reassociate parent membership and sign conditions",
									By(membership))
							})),
					))
			})
			expandLiftedResidual := ctx.Lemma("∀m k:num. "+
				"∀A:(num → num → real). "+
				"∀b x w:(num → real). "+
				"∀t:real. "+
				"    «residual»(suc(k), «updated», w) = «coefficientAt»(w) * t + «residual»(k, x, w)",
				func(
					a *Argument,
					m, k *Expr[Nat],
					A *Arrow2[Nat, Nat, Real],
					b, x, w *Arrow[Nat, Real],
					t *Expr[Real],
				) {
					indices := a.TermAs[Set[Nat]]("{i:num | i < m}")
					entries := a.Have(
						"the last coordinate contributes one term in each original row",
						"∀i:num. «augmented»(i) = «slope»(i) * t + «intercept»(i)",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("rowIndex")
							last := d.Have(
								"split off the newly added coordinate",
								"Σ_{j<suc(k)} A(rowIndex, j) * «changeAt»(x, k, t, j) = "+
									"(Σ_{j<k} A(rowIndex, j) * x(j)) + A(rowIndex, k) * t",
								By(At(extendCoordinateSum, k, d.TermAs[Fun[Nat, Real]]("λj:num. A(rowIndex, j)"), x, t)))
							d.Show(
								"multiply the split row expression by its weight",
								last.Rw(),
								ByArith())
						}))
					pointwise := a.Have(
						"read the lifted finite sum term by term",
						"«residual»(suc(k), «updated», w) = Σ_{i<m} («slope»(i) * t + «intercept»(i))",
						By(
							entries,
							At(real_sum.CongruenceEverywhere.Inst[Nat](), indices, a.TermAs[Fun[Nat, Real]]("«augmented»"),
								a.TermAs[Fun[Nat, Real]]("λi:num. «slope»(i) * t + «intercept»(i)"))))
					finiteIndices := a.Have(
						"there are finitely many original rows",
						"finite({i:num | i < m})",
						By(At(num_segment.FiniteBelowStrict, m)))
					addSums := a.Have(
						"separate the old residual from the new summands",
						"(Σ_{i<m} «slope»(i) * t) + «residual»(k, x, w) = Σ_{i<m} («slope»(i) * t + «intercept»(i))",
						By(
							finiteIndices,
							At(real_sum.Add.Inst[Nat](), a.TermAs[Fun[Nat, Real]]("λi:num. «slope»(i) * t"),
								a.TermAs[Fun[Nat, Real]]("«intercept»"), indices)))
					factor := a.Have(
						"factor the new coordinate out of its finite sum",
						"«coefficientAt»(w) * t = Σ_{i<m} «slope»(i) * t",
						By(At(real_sum.ScalarRight.Inst[Nat](), t, a.TermAs[Fun[Nat, Real]]("«slope»"), indices)))
					a.Show(
						"the new coordinate contributes its coefficient times its value",
						ByArith(addSums, factor, pointwise))
				})
			rationalColumnSum := ctx.Lemma(Statement{
				Binders:    "∀m n k:num. ∀A:(num → num → real). ∀w:(num → real).",
				Hypotheses: []string{"k < n", "«Q»", "∀i:num. i < m ⇒ rational(w(i))"},
				Conclusion: "rational(«coefficientAt»(w))",
			}, func(
				a *Argument,
				m, n, k *Expr[Nat],
				A *Arrow2[Nat, Nat, Real],
				w *Arrow[Nat, Real],
				data Fact,
			) {
				premises := a.Conjuncts(
					data,
					"this coordinate is in the original matrix",
					"the matrix is rational",
					"the row weights are rational")
				products := a.Have(
					"every weighted column entry is rational",
					"∀i:num. i ∈ {j:num | j < m} ⇒ rational(«slope»(i))",
					Derive(func(b *Argument) {
						row := b.FixAs[Nat]("rowIndex")
						member := b.Assume()
						inRange := b.Have(
							"this is an original row index",
							"rowIndex < m",
							BySets(member))
						entry := b.Have(
							"the matrix entry is rational",
							"rational(A(rowIndex, k))",
							By(inRange, premises[0], premises[1].At(row, k)))
						weight := b.Have(
							"the row weight is rational",
							"rational(w(rowIndex))",
							By(inRange, premises[2].At(row)))
						b.Show(
							"the product of the weight and entry is rational",
							By(
								entry,
								weight,
								At(rational.RationalMul, b.TermAs[Real]("w(rowIndex)"), b.TermAs[Real]("A(rowIndex, k)"))))
					}))
				a.Show(
					"sum the rational weighted entries",
					By(
						products,
						At(rational.RationalSum.Inst[Nat](),
							a.TermAs[Set[Nat]]("{j:num | j < m}"), a.TermAs[Fun[Nat, Real]]("«slope»"))))
			})
			testPairedRows := ctx.Lemma(Statement{
				Binders:    "∀S D:set(B). ∀a c:(B → real). ∀f:(B → B → B).",
				Hypotheses: []string{"finite(S)", "«formation»(S, a, f, D)", "«combination»(a, c, f)"},
				Conclusion: "(∀r:B. r ∈ D ⇒ c(r) ≤ &0) ⇔ ∃t:real. ∀w:B. w ∈ S ⇒ a(w) * t + c(w) ≤ &0",
			}, func(block *Argument, S, D *Expr[Set[B]], a, c *Arrow[B, Real], f *Arrow2[B, B, B], data Fact) {
				conditions := block.Conjuncts(
					data,
					"the original rows are finite",
					"classify the formed rows",
					"evaluate a formed pair by its parent rows")
				scalarCriterion := At(eliminateScalar, S, a, c)
				block.Iff()
				block.Forward(
					"the formed rows impose the scalar compatibility constraints",
					func(a *Argument, formedRowsHold Fact) {
						compatible := a.Have(
							"all zero rows and paired constraints hold",
							"«criterion»(S, a, c)",
							SplitConj(
								Case(
									"zero rows appear in the formed system",
									Derive(func(b *Argument) {
										row := b.FixAs[B]("row")
										zeroRow := b.Conjuncts(
											b.Assume(),
											"original row membership",
											"zero eliminated coefficient")
										member := b.Have(
											"a zero row belongs to the new system",
											"row ∈ D",
											By(zeroRow[1], zeroRow[0], conditions[1].At(row)))
										b.Show(
											"apply its inequality in the formed system",
											By(member, formedRowsHold.At(row)))
									})),
								Case(
									"the formed system contains every signed pair",
									Derive(func(b *Argument) {
										lower := b.FixAs[B]("lowerRow")
										upper := b.FixAs[B]("upperRow")
										parents := b.Conjuncts(
											b.Assume(),
											"lower row membership",
											"upper row membership",
											"negative lower coefficient",
											"positive upper coefficient")
										pair := b.TermAs[B]("f(lowerRow, upperRow)")
										pairWitness := b.Have(
											"these signed rows witness the pair's formation",
											"∃v w:B. v ∈ S ∧ w ∈ S ∧ a(v) < &0 ∧ &0 < a(w) ∧ f(lowerRow, upperRow) = f(v, w)",
											By(parents[0], parents[1], parents[2], parents[3]))
										member := b.Have(
											"the pair belongs to the new system",
											"f(lowerRow, upperRow) ∈ D",
											By(pairWitness, conditions[1].At(pair)))
										pairHolds := b.Have(
											"the pair's inequality holds",
											"c(f(lowerRow, upperRow)) ≤ &0",
											By(member, formedRowsHold.At(pair)))
										b.Show(
											"evaluate the pair inequality in the original row constants",
											By(pairHolds, conditions[2].At(lower, upper)))
									})),
							))
						a.Show(
							"choose a scalar by the compatibility criterion",
							By(conditions[0], compatible, scalarCriterion))
					})
				block.Backward(
					"a feasible scalar satisfies every formed row",
					func(a *Argument, feasible Fact) {
						compatible := a.Have(
							"the feasible scalar satisfies the compatibility criterion",
							"«criterion»(S, a, c)",
							By(conditions[0], feasible, scalarCriterion))
						criteria := a.Conjuncts(
							compatible,
							"all zero rows hold",
							"all signed pairs satisfy their compatibility inequality")
						row := a.FixAs[B]("row")
						member := a.Assume()
						formed := a.Have(
							"classify this formed row",
							"row ∈ S ∧ a(row) = &0 ∨ (∃v w:B. v ∈ S ∧ w ∈ S ∧ a(v) < &0 ∧ &0 < a(w) ∧ row = f(v, w))",
							By(member, conditions[1].At(row)))
						a.Show(
							"apply the relevant compatibility condition",
							formed.SplitDisj(
								LeftHolds(
									"the row has zero coefficient",
									Given(func(b *Argument, zeroRow Fact) {
										b.Show(
											"use the zero row condition",
											By(zeroRow, criteria[0].At(row)))
									})),
								RightHolds(
									"the row is formed from a signed pair",
									Given(func(b *Argument, existsPair Fact) {
										lower, upper, pair := b.Unpack2(existsPair, "lowerRow", "upperRow")
										parents := b.Conjuncts(
											pair,
											"lower row membership",
											"upper row membership",
											"negative lower coefficient",
											"positive upper coefficient",
											"the pair equals the formed row")
										b.Show(
											"use the pair condition at the originating rows",
											By(
												parents[0],
												parents[1],
												parents[2],
												parents[3],
												parents[4],
												conditions[2].At(lower, upper),
												criteria[1].At(lower, upper)))
									})),
							))
					})
			})
			certifyPairedRow := ctx.Lemma(Statement{
				Binders: "∀m n k:num. ∀A:(num → num → real). ∀v w:(num → real).",
				Hypotheses: []string{
					"k < n", "«certificate»(suc(k), v)", "«certificate»(suc(k), w)",
					"«coefficientAt»(v) < &0", "&0 < «coefficientAt»(w)",
				},
				Conclusion: "«certificate»(k, «pair»(v, w))",
			}, func(
				a *Argument,
				m, n, k *Expr[Nat],
				A *Arrow2[Nat, Nat, Real],
				v, w *Arrow[Nat, Real],
				data Fact,
			) {
				premises := a.Conjuncts(
					data,
					"the coordinate lies in the matrix",
					"lower row weights and rationality",
					"lower row column cancellation",
					"upper row weights and rationality",
					"upper row column cancellation",
					"negative lower coefficient",
					"positive upper coefficient")
				a.Show(
					"a signed pair is a certificate for the shorter prefix",
					SplitConj(
						Case(
							"the resulting weights are nonnegative and conditionally rational",
							Derive(func(b *Argument) {
								i := b.FixAs[Nat]("rowIndex")
								index := b.Assume()
								lowerWeight := b.Have(
									"the lower row weight is nonnegative",
									"&0 ≤ v(rowIndex)",
									By(index, premises[1].At(i)))
								upperWeight := b.Have(
									"the upper row weight is nonnegative",
									"&0 ≤ w(rowIndex)",
									By(index, premises[3].At(i)))
								lowerFactor := b.Have(
									"the negated lower coefficient is positive",
									"&0 < -«coefficientAt»(v)",
									ByArith(premises[5]))
								nonnegative := b.Have(
									"the positive combination has nonnegative weights",
									"&0 ≤ «pair»(v, w, rowIndex)",
									ByArith(lowerWeight, upperWeight, lowerFactor, premises[6]))
								b.Cases(b.TermAs[Bool]("«Q»"))
								b.When(
									"the original matrix is rational",
									func(c *Argument, matrixRational Fact) {
										lowerAll := c.Have(
											"the lower row has rational weights",
											"∀j:num. j < m ⇒ rational(v(j))",
											By(matrixRational, premises[1]))
										upperAll := c.Have(
											"the upper row has rational weights",
											"∀j:num. j < m ⇒ rational(w(j))",
											By(matrixRational, premises[3]))
										lowerCoef := c.Have(
											"the lower eliminated coefficient is rational",
											"rational(«coefficientAt»(v))",
											By(premises[0], matrixRational, lowerAll, At(rationalColumnSum, m, n, k, A, v)))
										upperCoef := c.Have(
											"the upper eliminated coefficient is rational",
											"rational(«coefficientAt»(w))",
											By(premises[0], matrixRational, upperAll, At(rationalColumnSum, m, n, k, A, w)))
										vRational := c.Have(
											"the particular lower row weight is rational",
											"rational(v(rowIndex))",
											By(index, lowerAll.At(i)))
										wRational := c.Have(
											"the particular upper row weight is rational",
											"rational(w(rowIndex))",
											By(index, upperAll.At(i)))
										lowerNeg := c.Have(
											"the negated lower coefficient is rational",
											"rational(-«coefficientAt»(v))",
											By(lowerCoef, At(rational.RationalNeg, c.TermAs[Real]("«coefficientAt»(v)"))))
										first := c.Have(
											"the weighted upper row entry is rational",
											"rational(-«coefficientAt»(v) * w(rowIndex))",
											By(
												lowerNeg,
												wRational,
												At(rational.RationalMul, c.TermAs[Real]("-«coefficientAt»(v)"), c.TermAs[Real]("w(rowIndex)"))))
										second := c.Have(
											"the weighted lower row entry is rational",
											"rational(«coefficientAt»(w) * v(rowIndex))",
											By(
												upperCoef,
												vRational,
												At(rational.RationalMul, c.TermAs[Real]("«coefficientAt»(w)"), c.TermAs[Real]("v(rowIndex)"))))
										c.Show(
											"the new weight is a sum of rational products",
											By(
												nonnegative,
												first,
												second,
												At(
													rational.RationalAdd,
													c.TermAs[Real]("-«coefficientAt»(v) * w(rowIndex)"),
													c.TermAs[Real]("«coefficientAt»(w) * v(rowIndex)"))))
									})
								b.Otherwise(
									"the matrix is not rational",
									func(c *Argument, notRational Fact) {
										c.Show(
											"the positive combination still gives nonnegative weights",
											By(notRational, nonnegative))
									})
							})),
						Case(
							"the resulting row vanishes on eliminated columns",
							Derive(func(b *Argument) {
								j := b.FixAs[Nat]("columnIndex")
								limits := b.Conjuncts(
									b.Assume(),
									"the column is being eliminated",
									"the column lies in the original matrix")
								b.Cases(b.TermAs[Bool]("columnIndex = k"))
								b.When(
									"this is the newly eliminated column",
									func(c *Argument, equals Fact) {
										c.Do(equals.Rw())
										combined := c.Have(
											"evaluate the pair in its own eliminated column",
											"Σ_{i<m} «pair»(v, w, i) * A(i, k) = "+
												"-«coefficientAt»(v) * «coefficientAt»(w) + «coefficientAt»(w) * «coefficientAt»(v)",
											By(At(combineRowSums, m, w, v, c.TermAs[Fun[Nat, Real]]("«column»(k)"),
												c.TermAs[Real]("-«coefficientAt»(v)"), c.TermAs[Real]("«coefficientAt»(w)"))))
										c.Show(
											"the two products cancel",
											ByArith(combined))
									})
								b.Otherwise(
									"this column was already eliminated",
									func(c *Argument, different Fact) {
										previous := c.Have(
											"the column was eliminated at the successor",
											"suc(k) ≤ columnIndex",
											ByArith(limits[0], different))
										lowerZero := c.Have(
											"the lower row vanishes in this column",
											"Σ_{i<m} v(i) * A(i, columnIndex) = &0",
											By(previous, limits[1], premises[2].At(j)))
										upperZero := c.Have(
											"the upper row vanishes in this column",
											"Σ_{i<m} w(i) * A(i, columnIndex) = &0",
											By(previous, limits[1], premises[4].At(j)))
										combined := c.Have(
											"evaluate the signed pair termwise in this column",
											"Σ_{i<m} «pair»(v, w, i) * A(i, columnIndex) = "+
												"-«coefficientAt»(v) * (Σ_{i<m} w(i) * A(i, columnIndex)) + "+
												"«coefficientAt»(w) * (Σ_{i<m} v(i) * A(i, columnIndex))",
											By(At(combineRowSums, m, w, v, c.TermAs[Fun[Nat, Real]]("«column»(columnIndex)"),
												c.TermAs[Real]("-«coefficientAt»(v)"), c.TermAs[Real]("«coefficientAt»(w)"))))
										c.Show(
											"both parents vanish in this column",
											ByArith(lowerZero, upperZero, combined))
									})
							})),
					))
			})
			certifyUnchangedRow := ctx.Lemma(Statement{
				Binders:    "∀m n k:num. ∀A:(num → num → real). ∀w:(num → real).",
				Hypotheses: []string{"«certificate»(suc(k), w)", "«coefficientAt»(w) = &0"},
				Conclusion: "«certificate»(k, w)",
			}, func(
				a *Argument,
				m, n, k *Expr[Nat],
				A *Arrow2[Nat, Nat, Real],
				w *Arrow[Nat, Real],
				data Fact,
			) {
				premises := a.Conjuncts(
					data,
					"the row weights satisfy the certificate condition",
					"previously eliminated columns vanish",
					"the newly eliminated coefficient is zero")
				a.Show(
					"the unchanged row also certifies the shorter prefix",
					SplitConj(
						Case(
							"the weights have not changed",
							By(premises[0])),
						Case(
							"all eliminated columns vanish",
							Derive(func(b *Argument) {
								j := b.FixAs[Nat]("columnIndex")
								limits := b.Conjuncts(
									b.Assume(),
									"the column is being eliminated",
									"the column lies in the matrix")
								b.Cases(b.TermAs[Bool]("columnIndex = k"))
								b.When(
									"the newly eliminated column",
									func(c *Argument, same Fact) {
										c.Show(
											"its coefficient is zero",
											same.Rw(),
											By(premises[2]))
									})
								b.Otherwise(
									"a previously eliminated column",
									func(c *Argument, different Fact) {
										previous := c.Have(
											"the column was eliminated at the successor",
											"suc(k) ≤ columnIndex",
											ByArith(limits[0], different))
										c.Show(
											"reuse the previous column cancellation",
											By(previous, limits[1], premises[1].At(j)))
									})
							})),
					))
			})
			evaluateIdentityRow := ctx.Lemma(Statement{
				Binders:    "∀m l:num. ∀f:(num → real).",
				Hypotheses: []string{"l < m"},
				Conclusion: "Σ_{i<m} «basis»(l, i) * f(i) = f(l)",
			}, func(a *Argument, m, l *Expr[Nat], f *Arrow[Nat, Real], inRange Fact) {
				indices := a.TermAs[Set[Nat]]("{i:num | i < m}")
				entries := a.Have(
					"only the selected coordinate contributes",
					"∀i:num. «basis»(l, i) * f(i) = COND(i = l, f(l), &0)",
					StripQuant(),
					ByArith())
				asDelta := a.Have(
					"the finite sum contains just the coordinate delta",
					"Σ_{i<m} «basis»(l, i) * f(i) = Σ_{i<m} COND(i = l, f(l), &0)",
					By(
						entries,
						At(
							real_sum.CongruenceEverywhere.Inst[Nat](),
							indices,
							a.TermAs[Fun[Nat, Real]]("λi:num. «basis»(l, i) * f(i)"),
							a.TermAs[Fun[Nat, Real]]("λi:num. COND(i = l, f(l), &0)"))))
				deltaSum := a.Have(
					"the delta sum takes the selected value when the index is present",
					"Σ_{i<m} COND(i = l, f(l), &0) = COND(l ∈ {i:num | i < m}, f(l), &0)",
					By(At(real_sum.Delta.Inst[Nat](), a.TermAs[Real]("f(l)"), indices, l)))
				member := a.Have(
					"the selected index lies in the sum",
					"l ∈ {i:num | i < m}",
					BySets(inRange))
				a.Show(
					"read the selected coordinate value",
					ByArith(asDelta, deltaSum, member))
			})
			originalSystem := ctx.Lemma("∀m n:num. ∀A:(num → num → real). ∀b:(num → real). «projected»(n)",
				func(a *Argument, m, n *Expr[Nat], A *Arrow2[Nat, Nat, Real], b *Arrow[Nat, Real]) {
					indices := a.TermAs[Set[Nat]]("{i:num | i < m}")
					basis := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«basis»")
					a.Take(a.TermAs[Set[Fun[Nat, Real]]]("«standard»"))
					a.Show(
						"identity rows represent the system before elimination",
						SplitConj(
							Case(
								"the identity rows form a finite set of certificates",
								SplitConj(
									Case(
										"the identity rows form a finite image",
										Derive(func(c *Argument) {
											finiteIndices := c.Have(
												"there are finitely many original row indices",
												"finite({i:num | i < m})",
												By(At(num_segment.FiniteBelowStrict, m)))
											c.Show(
												"take the image of these indices under the identity row map",
												By(finiteIndices, finite_set.FiniteImage.At(basis, indices)))
										})),
									Case(
										"every identity row qualifies as a certificate",
										Derive(func(c *Argument) {
											c.FixAs[Fun[Nat, Real]]("row")
											member := c.Assume()
											_, atIndex := c.ObtainAs[Nat](
												"identify the index of this identity row",
												"∃l:num. l < m ∧ row = «basis»(l)",
												Named("basisIndex"),
												BySets(member))
											rowParts := c.Conjuncts(
												atIndex,
												"the selected index is an original row",
												"the row equals the indexed identity row")
											c.Show(
												"the identity row meets the sign, rationality, and cancellation conditions",
												SplitConj(
													Case(
														"each weight is zero or one",
														Derive(func(d *Argument) {
															d.FixAs[Nat]("rowIndex")
															d.Assume()
															d.Do(rowParts[1].Rw())
															d.Cases(d.TermAs[Bool]("rowIndex = basisIndex"))
															d.When(
																"the selected entry is one",
																func(e *Argument, selected Fact) {
																	one := e.Have(
																		"the selected weight is one",
																		"«basis»(basisIndex, rowIndex) = &1",
																		ByArith(selected))
																	positive := e.Have(
																		"the selected weight is nonnegative",
																		"&0 ≤ «basis»(basisIndex, rowIndex)",
																		ByArith(one))
																	e.Show(
																		"one is a rational weight",
																		By(positive, one, At(rational.OfNumRational, e.Ctx().Nat(1))))
																})
															d.Otherwise(
																"all other entries are zero",
																func(e *Argument, other Fact) {
																	zero := e.Have(
																		"the unselected weight is zero",
																		"«basis»(basisIndex, rowIndex) = &0",
																		ByArith(other))
																	positive := e.Have(
																		"the unselected weight is nonnegative",
																		"&0 ≤ «basis»(basisIndex, rowIndex)",
																		ByArith(zero))
																	e.Show(
																		"zero is a rational weight",
																		By(positive, zero, At(rational.OfNumRational, e.Ctx().Nat(0))))
																})
														})),
													Case(
														"no coordinate has yet been eliminated",
														Derive(func(d *Argument) {
															d.FixAs[Nat]("columnIndex")
															limits := d.Conjuncts(
																d.Assume(),
																"at or beyond the original dimension",
																"before the original dimension")
															d.Show(
																"there is no such column",
																ByArith(limits[0], limits[1]))
														})),
												))
										})),
								)),
							Case(
								"the identity tests are equivalent to the original inequalities",
								Derive(func(c *Argument) {
									prefix := c.FixAs[Fun[Nat, Real]]("prefix")
									c.Iff()
									c.Forward(
										"the prefix itself is a feasible extension",
										func(d *Argument, tests Fact) {
											d.Take(prefix)
											d.Show(
												"use the same point with every original inequality",
												SplitConj(
													Case(
														"the prefix agrees with itself",
														StripQuant(),
														StripImp(),
														Refl()),
													Case(
														"each original inequality follows from its identity row",
														Derive(func(e *Argument) {
															i := e.FixAs[Nat]("rowIndex")
															inRange := e.Assume()
															row := e.TermAs[Fun[Nat, Real]]("«basis»(rowIndex)")
															member := e.Have(
																"the current identity row belongs to the set",
																"«basis»(rowIndex) ∈ «standard»",
																BySets(inRange))
															weighted := e.Have(
																"the identity test for this row holds",
																"«residual»(n, prefix, «basis»(rowIndex)) ≤ &0",
																By(member, tests.At(row)))
															unweighted := e.Have(
																"the identity row selects the current original inequality",
																"«residual»(n, prefix, «basis»(rowIndex)) = (Σ_{j<n} A(rowIndex, j) * prefix(j)) - b(rowIndex)",
																By(
																	inRange,
																	At(evaluateIdentityRow, m, i,
																		e.TermAs[Fun[Nat, Real]]("λr:num. (Σ_{j<n} A(r, j) * prefix(j)) - b(r)"))))
															e.Show(
																"the unweighted original inequality holds",
																ByArith(unweighted, weighted))
														})),
												))
										})
									c.Backward(
										"an extension passes every identity test",
										func(d *Argument, feasible Fact) {
											_, extension := d.UnpackAs[Fun[Nat, Real]](feasible, "extension")
											original := d.Conjuncts(
												extension,
												"agreement with the prefix",
												"the original inequalities hold")
											d.FixAs[Fun[Nat, Real]]("row")
											member := d.Assume()
											i, atIndex := d.ObtainAs[Nat](
												"identify the index of the identity test",
												"∃l:num. l < m ∧ row = «basis»(l)",
												Named("basisIndex"),
												BySets(member))
											rowParts := d.Conjuncts(
												atIndex,
												"the selected index is an original row",
												"the row equals the indexed identity row")
											d.Do(rowParts[1].Rw())
											unweighted := d.Have(
												"the identity row selects the original inequality at this index",
												"«residual»(n, prefix, «basis»(basisIndex)) = "+
													"(Σ_{j<n} A(basisIndex, j) * prefix(j)) - b(basisIndex)",
												By(
													rowParts[0],
													At(evaluateIdentityRow, m, i,
														d.TermAs[Fun[Nat, Real]]("λr:num. (Σ_{j<n} A(r, j) * prefix(j)) - b(r)"))))
											originalRow := d.Have(
												"the extension satisfies this original inequality",
												"Σ_{j<n} A(basisIndex, j) * extension(j) ≤ b(basisIndex)",
												By(rowParts[0], original[1].At(i)))
											pointwise := d.Have(
												"the original sum has equal summands on agreeing prefixes",
												"∀j:num. j ∈ {k:num | k < n} ⇒ A(basisIndex, j) * extension(j) = A(basisIndex, j) * prefix(j)",
												Derive(func(e *Argument) {
													j := e.FixAs[Nat]("columnIndex")
													inSet := e.Assume()
													less := e.Have(
														"the column is in the prefix",
														"columnIndex < n",
														BySets(inSet))
													e.Show(
														"use equality of the coordinates",
														By(Normalized, less, original[0].At(j)))
												}))
											congruent := d.Have(
												"the original finite sums agree",
												"Σ_{j<n} A(basisIndex, j) * extension(j) = Σ_{j<n} A(basisIndex, j) * prefix(j)",
												By(
													pointwise,
													At(real_sum.Congruence.Inst[Nat](), d.TermAs[Set[Nat]]("{k:num | k < n}"),
														d.TermAs[Fun[Nat, Real]]("λj:num. A(basisIndex, j) * extension(j)"),
														d.TermAs[Fun[Nat, Real]]("λj:num. A(basisIndex, j) * prefix(j)"))))
											d.Show(
												"the extension's inequality gives the prefix test",
												ByArith(unweighted, congruent, originalRow))
										})
								})),
						))
				})
			extendPrefixAgreement := ctx.Lemma("∀k:num. ∀x y:(num → real). "+
				"    (∀j:num. j < k ⇒ y(j) = x(j)) ⇔ (∀j:num. j < suc(k) ⇒ y(j) = «changeAt»(x, k, y(k), j))",
				func(a *Argument, k *Expr[Nat], x, y *Arrow[Nat, Real]) {
					a.Iff()
					a.Forward(
						"updating the new coordinate extends the agreement",
						func(b *Argument, agreement Fact) {
							j := b.FixAs[Nat]("index")
							inLift := b.Assume()
							b.Cases(b.TermAs[Bool]("index = k"))
							b.When(
								"the new coordinate is filled with the extension's value",
								func(c *Argument, same Fact) {
									c.Show(
										"the update uses the value of the extension at this coordinate",
										ByArith(same))
								})
							b.Otherwise(
								"the coordinate precedes the update",
								func(c *Argument, different Fact) {
									before := c.Have(
										"the coordinate already lies in the shorter prefix",
										"index < k",
										ByArith(different, inLift))
									unchanged := c.Have(
										"the original prefix values agree",
										"y(index) = x(index)",
										By(before, agreement.At(j)))
									c.Show(
										"the update preserves the earlier coordinate",
										ByArith(different, unchanged))
								})
						})
					a.Backward(
						"agreement with the lift gives agreement on the shorter prefix",
						func(b *Argument, agreement Fact) {
							j := b.FixAs[Nat]("index")
							before := b.Assume()
							inLift := b.Have(
								"the earlier index is also in the lifted prefix",
								"index < suc(k)",
								ByArith(before))
							lifted := b.Have(
								"the extension agrees with the lifted prefix",
								"y(index) = «changeAt»(x, k, y(k), index)",
								By(inLift, agreement.At(j)))
							b.Show(
								"the lift leaves this earlier coordinate unchanged",
								ByArith(before, lifted))
						})
				})
			liftProjectedPrefix := ctx.Lemma(Statement{
				Binders: "∀m n k:num. ∀A:(num → num → real). ∀b:(num → real). ∀oldRows newRows:set(num → real).",
				Hypotheses: []string{
					"finite(oldRows)",
					"«formation»(oldRows, «coefficientAt», «pair», newRows)",
					"∀x:(num → real). «testAt»(oldRows, suc(k), x) ⇔ «feasible»(suc(k), x)",
				},
				Conclusion: "∀x:(num → real). «testAt»(newRows, k, x) ⇔ «feasible»(k, x)",
			}, func(
				c *Argument,
				m, n, k *Expr[Nat],
				A *Arrow2[Nat, Nat, Real],
				b *Arrow[Nat, Real],
				oldRows, newRows *Expr[Set[Fun[Nat, Real]]],
				certification Fact,
			) {
				facts := c.Conjuncts(
					certification,
					"the old row set is finite",
					"the new rows are exactly the zero rows and signed pairs",
					"the old tests characterize feasible extensions")
				oldRowsFinite := facts[0]
				newRowOrigins := facts[1]
				oldTestsCharacterizeFeasibility := facts[2]
				slopes := c.TermAs[Fun[Fun[Nat, Real], Real]]("«coefficientAt»")
				pairRows := c.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Real], Fun[Nat, Real]]]("«pair»")
				prefix := c.FixAs[Fun[Nat, Real]]("prefix")
				rowLinear := c.Have(
					"a paired residual combines the residuals of its parents",
					"∀v w:(num → real). "+
						"    «residual»(k, prefix, «pair»(v, w)) = "+
						"    -«coefficientAt»(v) * «residual»(k, prefix, w) + "+
						"    «coefficientAt»(w) * «residual»(k, prefix, v)",
					Derive(func(d *Argument) {
						lower := d.FixAs[Fun[Nat, Real]]("lowerRow")
						upper := d.FixAs[Fun[Nat, Real]]("upperRow")
						d.Show(
							"use linearity of the finite combination",
							By(At(combineRowSums, m, upper, lower,
								d.TermAs[Fun[Nat, Real]]("«slopeInput»(prefix)"), d.TermAs[Real]("-«coefficientAt»(lowerRow)"),
								d.TermAs[Real]("«coefficientAt»(upperRow)"))))
					}))
				scalar := c.Have(
					"the projected tests are equivalent to the existence of a scalar value",
					"«testAt»(newRows, k, prefix) ⇔ «lifted»(oldRows, prefix)",
					By(
						oldRowsFinite,
						newRowOrigins,
						rowLinear,
						At(ctx.AtTypeVars(testPairedRows, TypeBinder.BindB[Fun[Nat, Real]]()),
							oldRows, newRows, slopes, c.TermAs[Fun[Fun[Nat, Real], Real]]("«residual»(k, prefix)"), pairRows)))
				affine := c.Have(
					"each lifted residual is affine in the added coordinate",
					"∀t:real. ∀w:(num → real). "+
						"    «residual»(suc(k), «changeAt»(prefix, k, t), w) = "+
						"    «coefficientAt»(w) * t + «residual»(k, prefix, w)",
					Derive(func(d *Argument) {
						value := d.FixAs[Real]("coordinate")
						row := d.FixAs[Fun[Nat, Real]]("row")
						d.Show(
							"expand the weighted sums at the new coordinate",
							By(At(expandLiftedResidual, m, k, A, b, prefix, row, value)))
					}))
				liftTests := c.Have(
					"the scalar system reads as the previous tests on the lifted prefix",
					"∀t:real. "+
						"    (∀w:(num → real). w ∈ oldRows ⇒ «coefficientAt»(w) * t + «residual»(k, prefix, w) ≤ &0) ⇔ "+
						"    «testAt»(oldRows, suc(k), «changeAt»(prefix, k, t))",
					Derive(func(d *Argument) {
						value := d.FixAs[Real]("coordinate")
						d.Show(
							"read each row at the lift",
							By(affine.At(value)))
					}))
				c.Iff()
				c.Forward(
					"lift a point satisfying the new projected tests",
					func(d *Argument, newTests Fact) {
						value, scalarTests := d.ObtainAs[Real](
							"obtain a coordinate satisfying the scalar system",
							"∃t:real. ∀w:(num → real). w ∈ oldRows ⇒ «coefficientAt»(w) * t + «residual»(k, prefix, w) ≤ &0",
							Named("coordinate"),
							By(scalar, newTests))
						lift := d.TermAs[Fun[Nat, Real]]("«changeAt»(prefix, k, coordinate)")
						liftedTests := d.Have(
							"the coordinate lift satisfies the preceding projection",
							"«testAt»(oldRows, suc(k), «changeAt»(prefix, k, coordinate))",
							By(scalarTests, liftTests.At(value)))
						extension, feasible := d.ObtainAs[Fun[Nat, Real]](
							"extend the lifted prefix to a point of the original system",
							"«feasible»(suc(k), «changeAt»(prefix, k, coordinate))",
							Named("extension"),
							By(liftedTests, oldTestsCharacterizeFeasibility.At(lift)))
						feasibleFacts := d.Conjuncts(
							feasible,
							"the extension agrees with the lifted prefix",
							"the extension satisfies the original inequalities")
						d.Take(extension)
						d.Show(
							"the extension also agrees with the shorter prefix",
							SplitConj(
								Case(
									"coordinate agreement before the eliminated coordinate",
									Derive(func(e *Argument) {
										j := e.FixAs[Nat]("index")
										earlier := e.Assume()
										inLift := e.Have(
											"this index is also in the lifted prefix",
											"index < suc(k)",
											ByArith(earlier))
										agreement := e.Have(
											"the extension agrees with the updated coordinate",
											"extension(index) = «changeAt»(prefix, k, coordinate, index)",
											By(inLift, feasibleFacts[0].At(j)))
										e.Show(
											"the update leaves this coordinate unchanged",
											ByArith(earlier, agreement))
									})),
								Case(
									"the original inequalities already hold",
									By(feasibleFacts[1])),
							))
					})
				c.Backward(
					"a feasible extension supplies the eliminated coordinate",
					func(d *Argument, feasible Fact) {
						extension, point := d.UnpackAs[Fun[Nat, Real]](feasible, "extension")
						pointFacts := d.Conjuncts(
							point,
							"the extension agrees with the shorter prefix",
							"the extension satisfies the original inequalities")
						lift := d.TermAs[Fun[Nat, Real]]("«changeAt»(prefix, k, extension(k))")
						feasibleLift := d.Have(
							"the same extension witnesses feasibility for the lifted prefix",
							"«feasible»(suc(k), «changeAt»(prefix, k, extension(k)))",
							Witness(extension),
							SplitConj(
								Case(
									"the extension agrees with the lifted prefix",
									By(pointFacts[0], At(extendPrefixAgreement, k, prefix, extension))),
								Case(
									"the original inequalities are satisfied",
									By(pointFacts[1])),
							))
						previousTests := d.Have(
							"the lifted prefix passes every previous test",
							"«testAt»(oldRows, suc(k), «changeAt»(prefix, k, extension(k)))",
							By(feasibleLift, oldTestsCharacterizeFeasibility.At(lift)))
						value := d.TermAs[Real]("extension(k)")
						scalarTests := d.Have(
							"the extension's coordinate satisfies the scalar system",
							"«lifted»(oldRows, prefix)",
							Witness(value),
							By(previousTests, liftTests.At(value)))
						d.Show(
							"apply the scalar elimination criterion",
							By(scalarTests, scalar))
					})
			})
			projectPreviousCoordinate := ctx.Lemma(Statement{
				Binders:    "∀m n k:num. ∀A:(num → num → real). ∀b:(num → real).",
				Hypotheses: []string{"k < n", "«projected»(suc(k))"},
				Conclusion: "«projected»(k)",
			}, func(
				a *Argument,
				m, n, k *Expr[Nat],
				A *Arrow2[Nat, Nat, Real],
				b *Arrow[Nat, Real],
				descent Fact,
			) {
				stage := a.Conjuncts(
					descent,
					"there is a coordinate to eliminate",
					"the preceding projection exists")
				oldRows, previous := a.UnpackAs[Set[Fun[Nat, Real]]](stage[1], "oldRows")
				previousFacts := a.Conjuncts(
					previous,
					"the preceding row set is finite",
					"its rows are certificates",
					"its tests characterize feasibility")
				slopes := a.TermAs[Fun[Fun[Nat, Real], Real]]("«coefficientAt»")
				pairRows := a.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Real], Fun[Nat, Real]]]("«pair»")
				newRows, formed := a.ObtainAs[Set[Fun[Nat, Real]]](
					"form the zero rows and all signed pairs",
					"∃D:set(num → real). finite(D) ∧ «formation»(oldRows, «coefficientAt», «pair», D)",
					Named("newRows"),
					By(
						previousFacts[0],
						At(ctx.AtTypeVars(formPairedRows, TypeBinder.BindB[Fun[Nat, Real]]()), oldRows, slopes, pairRows)))
				newFacts := a.Conjuncts(
					formed,
					"the new row set is finite",
					"each new row has a zero or paired origin")
				a.Take(newRows)
				a.Show(
					"the formed rows represent projection onto the earlier coordinates",
					SplitConj(
						Case(
							"the new set is finite and every row is a certificate",
							SplitConj(
								Case(
									"the new set is finite",
									By(newFacts[0])),
								Case(
									"every new row is a nonnegative certificate",
									Derive(func(c *Argument) {
										row := c.FixAs[Fun[Nat, Real]]("row")
										member := c.Assume()
										origin := c.Have(
											"classify the new row by its origin",
											"row ∈ oldRows ∧ «coefficientAt»(row) = &0 ∨ "+
												"(∃v w:(num → real). "+
												"    v ∈ oldRows ∧ "+
												"    w ∈ oldRows ∧ "+
												"    «coefficientAt»(v) < &0 ∧ "+
												"    &0 < «coefficientAt»(w) ∧ "+
												"    row = «pair»(v, w))",
											By(member, newFacts[1].At(row)))
										c.Show(
											"certify the zero and paired rows in their own cases",
											origin.SplitDisj(
												LeftHolds(
													"an old row already vanishes in the eliminated coordinate",
													Given(func(d *Argument, zeroRow Fact) {
														zero := d.Conjuncts(
															zeroRow,
															"old row membership",
															"zero eliminated coefficient")
														cert := d.Have(
															"the old row is already a certificate at the successor",
															"«certificate»(suc(k), row)",
															By(zero[0], previousFacts[1].At(row)))
														d.Show(
															"its certificate extends to the newly eliminated column",
															By(cert, zero[1], At(certifyUnchangedRow, m, n, k, A, row)))
													})),
												RightHolds(
													"a signed pair gives the new row",
													Given(func(d *Argument, pair Fact) {
														lower, upper, origin := d.Unpack2As[Fun[Nat, Real], Fun[Nat, Real]](pair, "lowerRow", "upperRow")
														parents := d.Conjuncts(
															origin,
															"lower row membership",
															"upper row membership",
															"negative lower coefficient",
															"positive upper coefficient",
															"the new row is the positive combination")
														lowerCert := d.Have(
															"the lower row is a certificate at the successor",
															"«certificate»(suc(k), lowerRow)",
															By(parents[0], previousFacts[1].At(lower)))
														upperCert := d.Have(
															"the upper row is a certificate at the successor",
															"«certificate»(suc(k), upperRow)",
															By(parents[1], previousFacts[1].At(upper)))
														d.Show(
															"the signed row combination is a certificate at the predecessor",
															parents[4].Rw(),
															By(
																stage[0],
																lowerCert,
																upperCert,
																parents[2],
																parents[3],
																At(certifyPairedRow, m, n, k, A, lower, upper)))
													})),
											))
									})),
							)),
						Case(
							"the new tests characterize existence of an extension",
							By(
								previousFacts[0],
								newFacts[1],
								previousFacts[2],
								At(liftProjectedPrefix, m, n, k, A, b, oldRows, newRows))),
					))
			})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					m, n, k *Expr[Nat],
					A *Arrow2[Nat, Nat, Real],
					b *Arrow[Nat, Real],
					requestedRange Fact,
				) {
					allPrefixes := a.Have(
						"every prefix within the original dimension has a finite projection",
						"∀l:num. l ≤ n ⇒ «projected»(l)",
						ByInduction(At(nat_order.DownwardInduction,
							a.TermAs[Set[Nat]]("λl:num. l ≤ n ⇒ «projected»(l)"), n),
							Case(
								"at the original dimension use the identity rows",
								Derive(func(d *Argument) {
									d.FixAs[Nat]("l")
									atLeast := d.Assume()
									atMost := d.Assume()
									originalDimension := d.Have(
										"the prefix is the full original dimension",
										"l = n",
										ByArith(atLeast, atMost))
									d.Show(
										"the identity rows represent the unprojected system",
										originalDimension.Rw(),
										By(At(originalSystem, m, n, A, b)))
								})),
							Case(
								"eliminate one coordinate from the successor projection",
								Derive(func(d *Argument) {
									l := d.FixAs[Nat]("l")
									descent := d.Assume()
									d.Assume()
									facts := d.Conjuncts(
										descent,
										"the current dimension lies below the original dimension",
										"higher prefixes within the original dimension have projections")
									successor := d.TermAs[Nat]("suc(l)")
									strictlyAbove := d.Have(
										"the successor lies above the current dimension",
										"l < suc(l)",
										ByArith())
									inRange := d.Have(
										"the successor lies within the original dimension",
										"suc(l) ≤ n",
										ByArith(facts[0]))
									d.Show(
										"reduce the successor projection to the current dimension",
										By(
											facts[0],
											strictlyAbove,
											inRange,
											facts[1].At(successor),
											At(projectPreviousCoordinate, m, n, l, A, b)))
								})),
						))
					a.Show(
						"take the projection at the requested prefix length",
						By(requestedRange, allPrefixes.At(k)))
				})
		}),
})}
