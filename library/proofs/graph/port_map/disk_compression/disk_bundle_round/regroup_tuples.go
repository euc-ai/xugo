package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// BundleRegrouping — a bundle sum regroups along a map of its configurations: if at every
// occurrence i the upper configurations X(i) lie over the lower ones O(i) through Φ(i) — finitely
// many, sent into O(i) keeping the exponent and every gate charge, and the weight ω(i, T) of a
// lower configuration T the sum of the weights of the upper configurations sent to T — then the
// bundle sum of the upper configurations at the product weights equals the bundle sum of the
// lower configurations at the weights ω. Applying Φ occurrence
// by occurrence sends an accepted upper tuple to an accepted lower one with the same exponent, so
// the sum regroups over the lower tuples (real_sum.Regroup); the upper tuples over a lower tuple
// Y are the tuples of upper configurations sent to its coordinates (CoordinatewiseFibre), and
// their weights multiply out to the product of the sums over the coordinates (IndexedProductsSum).
var BundleRegrouping = bundleRegroupingThm{family.Add(registry.ProofEntry{
	Name: "BundleRegrouping",
	Key:  "prop_ad2bd88adacd91f0",
	Reading: "J is the set of occurrences of a bundle, b its exterior exponent and G " +
		"its gate. An upper configuration is a set of records with exponents e, weights g " +
		"and gate charges c, a lower one a set of records with exponents e' and charges c'.",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(num). " +
			"∀X:(num → set(set(E))). " +
			"∀O:(num → set(set(D))). " +
			"∀Φ:(num → set(E) → set(D)). " +
			"∀e g:(num → E → int). " +
			"∀c:(num → E → num → int). " +
			"∀e':(num → D → int). " +
			"∀c':(num → D → num → int). " +
			"∀ω:(num → set(D) → int). " +
			"∀G:disk_gate. " +
			"∀b:int.",
		Hypotheses: []string{
			"finite(J)",
			"∀i:num. i ∈ J ⇒ disk_lies_over(G.size, O(i), e'(i), c'(i), ω(i), Φ(i), X(i), e(i), c(i), g(i))",
		},
		Conclusion: "disk_bundle_sum(J, X, e, λi:num. λS:set(E). Π_{j∈S} g(i, j), c, G, b) = " +
			"disk_bundle_sum(J, O, e', ω, c', G, b)",
		Abbrev: Abbrev{
			{Name: "upper accepted", Text: "disk_accepted_tuples(J, X, e, c, G, b)"},
			{Name: "lower accepted", Text: "disk_accepted_tuples(J, O, e', c', G, b)"},
		},
	},
		func(
			arg *Argument,
			J *Expr[Set[Nat]],
			X *Arrow[Nat, Set[Set[E]]],
			O *Arrow[Nat, Set[Set[D]]],
			Φ *Arrow2[Nat, Set[E], Set[D]],
			e, g *Arrow2[Nat, E, Int],
			c *Expr[Fun3[Nat, E, Nat, Int]],
			eʹ *Arrow2[Nat, D, Int],
			cʹ *Expr[Fun3[Nat, D, Nat, Int]],
			ω *Arrow2[Nat, Set[D], Int],
			G *Expr[disk_knit.DiskGate],
			b *Expr[Int],
			finite, lies Fact,
		) {
			clauses := arg.Conjuncts(
				arg.Have(
					"at an occurrence the upper configurations lie over the lower "+
						"ones: finitely many, keeping exponents and charges, weights summed",
					"(∀i:num. i ∈ J ⇒ finite(X(i))) ∧ "+
						"(∀i:num. ∀S:set(E). "+
						"    i ∈ J ∧ S ∈ X(i) ⇒ "+
						"    Φ(i, S) ∈ O(i) ∧ "+
						"    Σ_{q∈Φ(i, S)} e'(i, q) = Σ_{j∈S} e(i, j) ∧ "+
						"    (∀k:num. k < G.size ⇒ Σ_{q∈Φ(i, S)} c'(i, q, k) = Σ_{j∈S} c(i, j, k))) ∧ "+
						"(∀i:num. ∀T:set(D). "+
						"    i ∈ J ∧ T ∈ O(i) ⇒ ω(i, T) = Σ_{S∈{S:set(E) | S ∈ X(i) ∧ Φ(i, S) = T}} Π_{j∈S} g(i, j))",
					Unfold(disk_knit.DiskLiesOverDef),
					By(lies)),
				"the upper configurations are finitely many",
				"Φ keeps the exponent and the gate charges",
				"and the weights sum over the fibres")
			finitely, kept, weights := clauses[0], clauses[1], clauses[2]
			Ψ, tupleMap := arg.LetAs[Fun[Fun[Nat, Set[E]], Fun[Nat, Set[D]]]](
				"Ψ", "λC:(num → set(E)). λi:num. COND(i ∈ J, Φ(i, C(i)), ∅)")
			upper := arg.TermAs[Set[Fun[Nat, Set[E]]]]("«upper accepted»")
			lower := arg.TermAs[Set[Fun[Nat, Set[D]]]]("«lower accepted»")
			noneE := arg.TermAs[Fun[Nat, Set[E]]]("λi:num. ∅")
			noneD := arg.TermAs[Fun[Nat, Set[D]]]("λi:num. ∅")
			coordinates := arg.Have(
				"at an occurrence Ψ applies Φ to the configuration there",
				Statement{
					Binders: "∀C:(num → set(E)).",
					Hypotheses: []string{
						"C ∈ indexed_functions(J, λi:num. ∅, X)",
					},
					Conclusion: "∀i:num. i ∈ J ⇒ Ψ(C, i) = Φ(i, C(i)) ∧ C(i) ∈ X(i)",
				},
				By(tupleMap, indexed_functions.IndexedFunctionsCoordinate))
			sums := arg.Have(
				"so Ψ keeps the exponent and every gate charge of a tuple",
				Statement{
					Binders: "∀C:(num → set(E)).",
					Hypotheses: []string{
						"C ∈ indexed_functions(J, λi:num. ∅, X)",
					},
					Conclusion: "Σ_{i∈J} Σ_{q∈Ψ(C, i)} e'(i, q) = Σ_{i∈J} Σ_{j∈C(i)} e(i, j) ∧ " +
						"(∀k:num. k < G.size ⇒ Σ_{i∈J} Σ_{q∈Ψ(C, i)} c'(i, q, k) = Σ_{i∈J} Σ_{j∈C(i)} c(i, j, k))",
				},
				Derive(func(p *Argument) {
					C := p.FixAs[Fun[Nat, Set[E]]]("C")
					tuple := p.Assume()
					each := p.Have(
						"at an occurrence Φ keeps the exponent and the gate charges of the configuration there",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ J",
							},
							Conclusion: "Σ_{q∈Ψ(C, i)} e'(i, q) = Σ_{j∈C(i)} e(i, j) ∧ " +
								"(∀k:num. k < G.size ⇒ Σ_{q∈Ψ(C, i)} c'(i, q, k) = Σ_{j∈C(i)} c(i, j, k))",
						},
						By(coordinates.At(C), tuple, kept))
					p.Show(
						"and a sum over the occurrences is taken occurrence by occurrence",
						SplitConj(
							Case(
								"the exponent",
								By(
									each,
									int_sum.Congruence.At(
										J,
										p.TermAs[Fun[Nat, Int]]("λi:num. Σ_{q∈Ψ(C, i)} e'(i, q)"),
										p.TermAs[Fun[Nat, Int]]("λi:num. Σ_{j∈C(i)} e(i, j)")))),
							Case(
								"each gate charge",
								Derive(func(q *Argument) {
									q.FixAs[Nat]("k")
									below := q.Assume()
									q.Show(
										"the charge k",
										By(
											each,
											below,
											int_sum.Congruence.At(
												J,
												q.TermAs[Fun[Nat, Int]]("λi:num. Σ_{q∈Ψ(C, i)} c'(i, q, k)"),
												q.TermAs[Fun[Nat, Int]]("λi:num. Σ_{j∈C(i)} c(i, j, k)"))))
								}))))
				}))
			lowerTuple := arg.Have(
				"Ψ carries a tuple of upper configurations to one of lower configurations",
				Statement{
					Binders: "∀C:(num → set(E)).",
					Hypotheses: []string{
						"C ∈ indexed_functions(J, λi:num. ∅, X)",
					},
					Conclusion: "Ψ(C) ∈ indexed_functions(J, λi:num. ∅, O)",
				},
				Derive(func(p *Argument) {
					C := p.FixAs[Fun[Nat, Set[E]]]("C")
					tuple := p.Assume()
					onJ := p.Have(
						"at an occurrence Ψ(C) is Φ of an upper configuration, a lower one",
						"∀i:num. i ∈ J ⇒ Ψ(C, i) ∈ O(i)",
						By(coordinates.At(C), kept, tuple))
					offJ := p.Have(
						"off the occurrences Ψ(C) is empty",
						"∀i:num. ¬(i ∈ J) ⇒ Ψ(C, i) = ∅",
						By(tupleMap))
					p.Show(
						"so Ψ(C) is a tuple of lower configurations",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						By(offJ, onJ))
				}))
			acceptance := arg.Have(
				"a tuple of upper configurations is accepted exactly when Ψ carries it to an accepted tuple",
				Statement{
					Binders: "∀C:(num → set(E)).",
					Hypotheses: []string{
						"C ∈ indexed_functions(J, λi:num. ∅, X)",
					},
					Conclusion: "C ∈ «upper accepted» ⇔ Ψ(C) ∈ «lower accepted»",
				},
				Derive(func(p *Argument) {
					C := p.FixAs[Fun[Nat, Set[E]]]("C")
					tuple := p.Assume()
					same := p.Conjuncts(
						GroupPremises(tuple, sums.At(C)),
						"Ψ keeps the exponent of C",
						"and each of its gate charges")
					sameExponent, sameCharges := same[0], same[1]
					p.Iff()
					p.Forward(
						"the gate reads on Ψ(C) the charges and the exponent of C",
						func(q *Argument, upperC Fact) {
							accepted := q.Conjuncts(
								q.Unfolded(upperC, disk_knit.DiskAcceptedTuplesDef),
								"C is a tuple of upper configurations",
								"its charges pass the gate",
								"and its exponent is at most 0")
							gatePasses, exponentPasses := accepted[1], accepted[2]
							gate := q.Have(
								"the charges of Ψ(C) pass the gate",
								"disk_gate_passes(G, b, λk:num. Σ_{i∈J} Σ_{q∈Ψ(C, i)} c'(i, q, k))",
								Unfold(disk_knit.DiskGatePassesDef),
								By(sameCharges, gatePasses))
							q.Show(
								"and its exponent is at most 0",
								Unfold(disk_knit.DiskAcceptedTuplesDef),
								By(lowerTuple.At(C), tuple, gate, sameExponent, exponentPasses))
						})
					p.Backward(
						"the gate reads on C the charges and the exponent of Ψ(C)",
						func(q *Argument, lowerC Fact) {
							accepted := q.Conjuncts(
								q.Unfolded(lowerC, disk_knit.DiskAcceptedTuplesDef),
								"Ψ(C) is a tuple of lower configurations",
								"its charges pass the gate",
								"and its exponent is at most 0")
							gatePasses, exponentPasses := accepted[1], accepted[2]
							gate := q.Have(
								"the charges of C pass the gate",
								"disk_gate_passes(G, b, λk:num. Σ_{i∈J} Σ_{j∈C(i)} c(i, j, k))",
								Unfold(disk_knit.DiskGatePassesDef),
								By(sameCharges, gatePasses))
							q.Show(
								"and its exponent is at most 0",
								Unfold(disk_knit.DiskAcceptedTuplesDef),
								By(tuple, gate, sameExponent, exponentPasses))
						})
				}))
			tuples := arg.Have(
				"an accepted upper tuple is a tuple of upper configurations",
				"«upper accepted» ⊆ indexed_functions(J, λi:num. ∅, X)",
				Unfold(disk_knit.DiskAcceptedTuplesDef),
				BySets())
			finiteUpper := arg.Have(
				"so the accepted upper tuples are finitely many",
				"finite(«upper accepted»)",
				By(
					tuples,
					finite,
					finitely,
					indexed_functions.IndexedFunctionsFinite.At(J, noneE, X),
					finite_set.FiniteSubset.At(
						upper, arg.TermAs[Set[Fun[Nat, Set[E]]]]("indexed_functions(J, λi:num. ∅, X)"))))
			inside := arg.Have(
				"Ψ sends the accepted upper tuples into the accepted lower ones",
				"image(Ψ, «upper accepted») ⊆ «lower accepted»",
				BySets(acceptance))
			fibre := arg.Have(
				"the upper tuples sent to an accepted lower tuple Y weigh "+
					"two to the exponent of Y times the product of its weights",
				Statement{
					Binders: "∀Y:(num → set(D)).",
					Hypotheses: []string{
						"Y ∈ «lower accepted»",
					},
					Conclusion: "Σ_{C∈{C:num → set(E) | C ∈ «upper accepted» ∧ Ψ(C) = Y}} real_zpow(&2, b + Σ_{i∈J} Σ_{j∈C(i)} e(i, j)) * " +
						"real_of_int(Π_{i∈J} Π_{j∈C(i)} g(i, j)) = " +
						"real_zpow(&2, b + Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q)) * real_of_int(Π_{i∈J} ω(i, Y(i)))",
				},
				Derive(func(p *Argument) {
					Y := p.FixAs[Fun[Nat, Set[D]]]("Y")
					inLower := p.Assume()
					lowerY := p.Have(
						"Y is a tuple of lower configurations",
						"Y ∈ indexed_functions(J, λi:num. ∅, O)",
						BySets(p.Unfolded(inLower, disk_knit.DiskAcceptedTuplesDef)))
					F, fibres := p.LetAs[Fun[Nat, Set[Set[E]]]](
						"F", "λi:num. {S:set(E) | S ∈ X(i) ∧ Φ(i, S) = Y(i)}")
					emptyOff := p.Have(
						"off the occurrences Y is empty",
						"∀i:num. i ∉ J ⇒ Y(i) = ∅",
						BySets(lowerY, indexed_functions.IndexedFunctionsInactive))
					fibreOverY := p.Have(
						"the tuples of upper configurations that Ψ sends to Y "+
							"are the tuples of configurations sent to its coordinates",
						"{C:num → set(E) | C ∈ indexed_functions(J, λi:num. ∅, X) ∧ Ψ(C) = Y} = "+
							"indexed_functions(J, λi:num. ∅, F)",
						By(emptyOff, tupleMap, fibres, At(indexed_functions.CoordinatewiseFibre, J, noneE, X, noneD, Φ, Y)))
					over := p.Have(
						"so the accepted upper tuples that Ψ sends to Y are those tuples, accepted as Y is",
						"∀C:(num → set(E)). C ∈ «upper accepted» ∧ Ψ(C) = Y ⇔ C ∈ indexed_functions(J, λi:num. ∅, F)",
						Derive(func(q *Argument) {
							C := q.FixAs[Fun[Nat, Set[E]]]("C")
							q.Iff()
							q.Forward(
								"an accepted tuple sent to Y is a tuple of upper configurations sent to Y",
								func(r *Argument, sent Fact) {
									r.Show(
										"one of the tuples of configurations sent to its coordinates",
										BySets(sent, fibreOverY))
								})
							q.Backward(
								"a tuple of configurations sent to the coordinates of Y is accepted as Y is",
								func(r *Argument, chosen Fact) {
									sent := r.Have(
										"it is a tuple of upper configurations that Ψ sends to Y",
										"C ∈ indexed_functions(J, λi:num. ∅, X) ∧ Ψ(C) = Y",
										BySets(chosen, fibreOverY))
									r.Show(
										"and Ψ carries it to the accepted tuple Y",
										By(acceptance.At(C), sent, inLower))
								})
						}))
					fibreSet := p.Have(
						"so they form the set of those tuples",
						"{C:num → set(E) | C ∈ «upper accepted» ∧ Ψ(C) = Y} = indexed_functions(J, λi:num. ∅, F)",
						BySets(over))
					valueOn := p.Have(
						"a tuple sent to Y has the exponent of Y, and its weight is a product over the occurrences",
						Statement{
							Binders: "∀C:(num → set(E)).",
							Hypotheses: []string{
								"C ∈ indexed_functions(J, λi:num. ∅, F)",
							},
							Conclusion: "real_zpow(&2, b + Σ_{i∈J} Σ_{j∈C(i)} e(i, j)) * " +
								"real_of_int(Π_{i∈J} Π_{j∈C(i)} g(i, j)) = " +
								"real_zpow(&2, b + Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q)) * Π_{i∈J} real_of_int(Π_{j∈C(i)} g(i, j))",
						},
						Derive(func(q *Argument) {
							C := q.FixAs[Fun[Nat, Set[E]]]("C")
							chosen := q.Assume()
							sent := q.Have(
								"C is an upper tuple that Ψ sends to Y",
								"C ∈ indexed_functions(J, λi:num. ∅, X) ∧ Ψ(C) = Y",
								BySets(over.At(C), chosen))
							exponent := q.Have(
								"so its exponent is that of Y",
								"Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q) = Σ_{i∈J} Σ_{j∈C(i)} e(i, j)",
								By(sums.At(C), sent))
							q.Show(
								"and an integer product read in ℝ is the product of its factors",
								By(
									exponent,
									finite,
									real_int_product.IntProductBridge.At(J, q.TermAs[Fun[Nat, Int]]("λi:num. Π_{j∈C(i)} g(i, j)"))))
						}))
					within := p.Have(
						"the configurations sent to a coordinate of Y are upper configurations",
						"∀i:num. F(i) ⊆ X(i)",
						BySets(fibres))
					finiteFibres := p.Have(
						"so they are finitely many",
						"∀i:num. i ∈ J ⇒ finite(F(i))",
						By(within, finitely, finite_set.FiniteSubset))
					fibreWeight := p.Have(
						"the configurations sent to Y(i) weigh ω(i, Y(i)), in ℝ",
						"∀i:num. i ∈ J ⇒ Σ_{S∈F(i)} real_of_int(Π_{j∈S} g(i, j)) = real_of_int(ω(i, Y(i)))",
						Derive(func(q *Argument) {
							i := q.FixAs[Nat]("i")
							occurs := q.Assume()
							weight := q.Have(
								"the weight of Y(i) is the sum over the configurations sent to it",
								"ω(i, Y(i)) = Σ_{S∈F(i)} Π_{j∈S} g(i, j)",
								By(
									weights.At(i, q.TermAs[Set[D]]("Y(i)")),
									occurs,
									lowerY,
									fibres,
									indexed_functions.IndexedFunctionsCoordinate.At(J, noneD, O, i, Y)))
							q.Show(
								"a sum of integers read in ℝ",
								By(
									weight,
									finiteFibres,
									occurs,
									real_int.IntSumBridge.At(
										q.TermAs[Set[Set[E]]]("F(i)"),
										q.TermAs[Fun[Set[E], Int]]("λS:set(E). Π_{j∈S} g(i, j)"))))
						}))
					sentTuples := p.TermAs[Set[Fun[Nat, Set[E]]]]("indexed_functions(J, λi:num. ∅, F)")
					p.Show(
						"sum over the tuples sent to Y",
						fibreSet.Rw(),
						CalcEq(
							Leg(
								p.TermAs[Real](
									"Σ_{C∈indexed_functions(J, λi:num. ∅, F)} real_zpow(&2, b + Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q)) * "+
										"Π_{i∈J} real_of_int(Π_{j∈C(i)} g(i, j))"),
								"each tuple has the exponent of Y",
								By(
									valueOn,
									real_sum.Congruence.At(
										sentTuples,
										p.TermAs[Fun[Fun[Nat, Set[E]], Real]](
											"λC:(num → set(E)). "+
												"    real_zpow(&2, b + Σ_{i∈J} Σ_{j∈C(i)} e(i, j)) * real_of_int(Π_{i∈J} Π_{j∈C(i)} g(i, j))"),
										p.TermAs[Fun[Fun[Nat, Set[E]], Real]](
											"λC:(num → set(E)). "+
												"    real_zpow(&2, b + Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q)) * Π_{i∈J} real_of_int(Π_{j∈C(i)} g(i, j))")))),
							Leg(
								p.TermAs[Real](
									"real_zpow(&2, b + Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q)) * "+
										"Σ_{C∈indexed_functions(J, λi:num. ∅, F)} Π_{i∈J} real_of_int(Π_{j∈C(i)} g(i, j))"),
								"the common factor leaves the sum",
								By(
									real_sum.ScalarLeft.At(
										p.TermAs[Real]("real_zpow(&2, b + Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q))"),
										p.TermAs[Fun[Fun[Nat, Set[E]], Real]](
											"λC:(num → set(E)). Π_{i∈J} real_of_int(Π_{j∈C(i)} g(i, j))"),
										sentTuples))),
							Leg(
								p.TermAs[Real](
									"real_zpow(&2, b + Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q)) * Π_{i∈J} Σ_{S∈F(i)} real_of_int(Π_{j∈S} g(i, j))"),
								"a sum over the tuples of a product is the product of the sums (IndexedProductsSum)",
								By(
									finite,
									finiteFibres,
									real_product.IndexedProductsSum.At(
										J,
										F,
										noneE,
										p.TermAs[Fun2[Nat, Set[E], Real]]("λi:num. λS:set(E). real_of_int(Π_{j∈S} g(i, j))")))),
							FinalLeg(
								"each factor is a weight, and the product of the weights is read in ℝ",
								By(
									fibreWeight,
									finite,
									real_product.Congruence.At(
										J,
										p.TermAs[Fun[Nat, Real]]("λi:num. Σ_{S∈F(i)} real_of_int(Π_{j∈S} g(i, j))"),
										p.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(ω(i, Y(i)))")),
									real_int_product.IntProductBridge.At(J, p.TermAs[Fun[Nat, Int]]("λi:num. ω(i, Y(i))"))))))
				}))
			arg.Show(
				"sum over the accepted lower tuples through Ψ",
				Unfold(disk_knit.DiskBundleSumDef),
				CalcEq(
					Leg(
						arg.TermAs[Real](
							"Σ_{Y∈«lower accepted»} Σ_{C∈{C:num → set(E) | C ∈ «upper accepted» ∧ Ψ(C) = Y}} real_zpow(&2, b + Σ_{i∈J} Σ_{j∈C(i)} e(i, j)) * "+
								"real_of_int(Π_{i∈J} Π_{j∈C(i)} g(i, j))"),
						"the sum regroups over the lower tuples, each collecting the upper tuples that Ψ sends to it",
						By(
							finiteUpper,
							inside,
							real_sum.Regroup.At(
								upper,
								Ψ,
								arg.TermAs[Fun[Fun[Nat, Set[E]], Real]](
									"λC:(num → set(E)). "+
										"    real_zpow(&2, b + Σ_{i∈J} Σ_{j∈C(i)} e(i, j)) * real_of_int(Π_{i∈J} Π_{j∈C(i)} g(i, j))"),
								lower))),
					FinalLeg(
						"and the tuples collected at Y weigh two to its exponent times the product of its weights",
						By(
							fibre,
							real_sum.Congruence.At(
								lower,
								arg.TermAs[Fun[Fun[Nat, Set[D]], Real]](
									"λY:(num → set(D)). "+
										"    Σ_{C∈{C:num → set(E) | C ∈ «upper accepted» ∧ Ψ(C) = Y}} real_zpow(&2, b + Σ_{i∈J} Σ_{j∈C(i)} e(i, j)) * "+
										"    real_of_int(Π_{i∈J} Π_{j∈C(i)} g(i, j))"),
								arg.TermAs[Fun[Fun[Nat, Set[D]], Real]](
									"λY:(num → set(D)). "+
										"    real_zpow(&2, b + Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q)) * real_of_int(Π_{i∈J} ω(i, Y(i)))"))))))
		}),
})}
