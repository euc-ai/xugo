package fock_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// FockRemoveSite — taking an occupied site x out of a finite set of sites leaves a
// finite set with one site fewer, whose weight is lower by 2x + 1 and whose site sum is
// lower by x. The difference s ∖ {x} is the deletion of x, so the count is
// CountsOneMore, and the weight and the site sum are the sums of 2i + 1 and of i with
// the term at x split off.
var FockRemoveSite = fockRemoveSiteThm{family.Add(registry.ProofEntry{
	Name: "FockRemoveSite",
	Key:  "prop_b00ea842cc2e5158",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(num). ∀x:num.",
		Hypotheses: []string{"finite(s)", "x ∈ s"},
		Conclusion: "finite(s ∖ {x}) ∧ " +
			"card(s) = card(s ∖ {x}) + 1 ∧ " +
			"fock_weight(s) = fock_weight(s ∖ {x}) + 2 * x + 1 ∧ " +
			"Σ_{i∈s} i = Σ_{i∈s ∖ {x}} i + x",
	}, func(a *Argument, s *Expr[Set[Nat]], x *Expr[Nat], finite, occupied Fact) {
		deleted := a.Have(
			"removing the site x is deleting it",
			"s ∖ {x} = delete(s, x)",
			BySets())
		a.Show(
			"the count drops by one, the weight by the term 2x + 1 at x and the site sum by x",
			ByArith(
				finite,
				occupied,
				deleted,
				At(finite_set.FiniteDiff, s, a.TermAs[Set[Nat]]("{x}")),
				At(cardinality.CountsOneMore, s, x),
				At(monoidal.Delete, a.Term("λi:num. λj:num. i + j"), s, a.Term("λi:num. 2 * i + 1"), x),
				At(monoidal.Delete, a.Term("λi:num. λj:num. i + j"), s, a.Term("λi:num. i"), x),
				nat_sum.MonoidalNatAdd,
				nat_sum.NatSumDef,
				FockWeightDef))
	}),
})}

// FockSignInsert — occupying a vacant site s flips the sign at a site r exactly when
// s lies below r: the occupied sites below r gain s in that case and are unchanged
// otherwise.
var FockSignInsert = fockSignInsertThm{family.Add(registry.ProofEntry{
	Name: "FockSignInsert",
	Key:  "prop_590edb09c44e8885",
	Build: family.Theorem(Statement{
		Binders:    "∀U:set(num). ∀s r:num.",
		Hypotheses: []string{"finite(U)", "s ∉ U"},
		Conclusion: "fock_sign(r, insert(s, U)) = COND(s < r, -fock_sign(r, U), fock_sign(r, U))",
	}, func(a *Argument, U *Expr[Set[Nat]], s, r *Expr[Nat], finite, vacant Fact) {
		a.Cases(a.Term("s < r"))
		a.When(
			"s lies below r and joins the occupied sites below r",
			func(b *Argument, below Fact) {
				joins := b.Have(
					"the occupied sites below r gain s",
					"{j:num | j ∈ insert(s, U) ∧ j < r} = insert(s, {j:num | j ∈ U ∧ j < r})",
					BySets(below))
				counted := b.Have(
					"so there is one more of them",
					"card({j:num | j ∈ insert(s, U) ∧ j < r}) = suc(card({j:num | j ∈ U ∧ j < r}))",
					By(
						joins,
						finite,
						vacant,
						cardinality.CardClauses,
						At(finite_set.FiniteRestrict.Inst[Nat](), U, b.TermAs[Set[Nat]]("λj:num. j < r"))))
				b.Show(
					"one more occupied site below r flips the sign",
					ByArith(
						below,
						counted,
						At(FockSignDef, r, U),
						At(FockSignDef, r, b.TermAs[Set[Nat]]("insert(s, U)")),
						At(int_pow.PowClauses, b.TermAs[Int]("-int_of_num(1)"))))
			})
		a.Otherwise(
			"s does not lie below r",
			func(b *Argument, above Fact) {
				same := b.Have(
					"the occupied sites below r are unchanged",
					"{j:num | j ∈ insert(s, U) ∧ j < r} = {j:num | j ∈ U ∧ j < r}",
					BySets(above))
				b.Show(
					"so is the sign",
					By(above, same, FockSignDef))
			})
	}),
})}

// SignDelete — taking a site k out of a finite set of sites changes the sign of a site l
// exactly when k lies below l: J is J ∖ {k} with k put back, and putting k back flips
// the sign at l exactly when k lies below l (FockSignInsert).
var SignDelete = signDeleteThm{family.Add(registry.ProofEntry{
	Name: "SignDelete",
	Key:  "prop_f80378d084cd72ee",
	Build: family.Theorem(Statement{
		Binders:    "∀J:set(num). ∀k l:num.",
		Hypotheses: []string{"finite(J)", "k ∈ J"},
		Conclusion: "fock_sign(l, J ∖ {k}) = COND(k < l, -fock_sign(l, J), fock_sign(l, J))",
	}, func(a *Argument, J *Expr[Set[Nat]], k, l *Expr[Nat], finite, occupied Fact) {
		rest := a.TermAs[Set[Nat]]("J ∖ {k}")
		putBack := a.Have(
			"putting k back into J ∖ {k} flips the sign at l exactly when k < l",
			"fock_sign(l, J) = COND(k < l, -fock_sign(l, J ∖ {k}), fock_sign(l, J ∖ {k}))",
			By(
				a.Have(
					"J is J ∖ {k} with k put back",
					"J = insert(k, J ∖ {k})",
					BySets(occupied)),
				a.Have(
					"k is vacant in J ∖ {k}",
					"k ∉ J ∖ {k}",
					BySets()),
				At(finite_set.FiniteDiff, J, a.TermAs[Set[Nat]]("{k}")),
				finite,
				At(FockSignInsert, rest, k, l)))
		a.Show(
			"so taking k out flips it back",
			ByArith(putBack))
	}),
})}

// fockSignSquare — a sign squares to one: it is a power of −1.
var fockSignSquare = fockSignSquareThm{family.Add(registry.ProofEntry{
	Name: "fockSignSquare",
	Key:  "prop_bf5f7432b5c2db73",
	Build: family.Theorem("∀r:num. ∀U:set(num). fock_sign(r, U) * fock_sign(r, U) = &1",
		func(a *Argument, r *Expr[Nat], U *Expr[Set[Nat]]) {
			a.Show(
				"the sign is 1 or −1",
				ByArith(
					At(FockSignDef, r, U),
					At(int_pow.NegOnePowValues, a.TermAs[Nat]("card({j:num | j ∈ U ∧ j < r})"))))
		}),
})}

// FockModesExist — the recursion that defines the Fock mode coefficients has a
// solution: it is a recursion along the least mode of a finite set of modes, the table
// on no modes being the identity at shift 0.
var FockModesExist = fockModesExistThm{family.Add(registry.ProofEntry{
	Name: "FockModesExist",
	Key:  "prop_636a0512b182edd2",
	Build: family.Theorem("∃Y:(set(num) → int → set(num) → set(num) → int). fock_modes(Y)",
		func(a *Argument) {
			Y, solved := a.UnpackAs[Fun[Set[Nat], Fun3[Int, Set[Nat], Set[Nat], Int]]](
				At(cardinality.LeastRecursion,
					a.Term("λb:int. λU:set(num). λV:set(num). "+
						"    COND(b = int_of_num(0) ∧ U = V, int_of_num(1), int_of_num(0))"),
					a.Term("λI:set(num). "+
						"λj:num. "+
						"λH:(int → set(num) → set(num) → int). "+
						"λb:int. "+
						"λU:set(num). "+
						"λV:set(num). "+
						"    Σ_{r∈U} int_of_num(binomial(r, j)) * "+
						"    fock_sign(r, U) * "+
						"    H(b - int_of_num(r) + int_of_num(j), U ∖ {r}, V) + "+
						"    (-int_of_num(1)) ^ (card(I) - 1 + j) * "+
						"    Σ_{r∈V} int_of_num(binomial(r + j, j)) * "+
						"    fock_sign(r, V) * "+
						"    H(b + int_of_num(r + 1 + j), U, V ∖ {r})")),
				"Y")
			a.Take(Y)
			parts := a.Conjuncts(
				solved,
				"with no modes the table is the identity at shift 0",
				"on a finite set of modes the table peels off the least mode")
			a.Show(
				"the recursion along the least mode is the defining recursion",
				Unfold(FockModes),
				By(parts[0], parts[1]))
		}),
})}

// FockModesHomogeneous — a Fock mode coefficient is homogeneous: Y(I, b, U, V) vanishes
// unless 2b = w(U) − w(V) − w(I). By induction on the modes, removing the least one.
// With none, Y is the identity at shift 0. Otherwise expand Y along the least mode j: a
// nonzero coefficient has a nonzero term, either a creation at some site r of U, at shift
// b − r + j between U ∖ {r} and V, or a contraction at some site r of V, at shift
// b + r + 1 + j between U and V ∖ {r}; the hypothesis of induction balances that term,
// and putting the sites r and j back restores the balance at b.
var FockModesHomogeneous = fockModesHomogeneousThm{family.Add(registry.ProofEntry{
	Name: "FockModesHomogeneous",
	Key:  "prop_f94369d262751dcb",
	Build: family.Sections(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀I U V:set(num). ∀b:int.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(I)",
			"finite(U)",
			"finite(V)",
			"Y(I, b, U, V) ≠ &0",
		},
		Conclusion: "&2 * b = &fock_weight(U) - &fock_weight(V) - &fock_weight(I)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		nonzeroTerm := ctx.Lemma(Statement{
			Binders:    "∀s:set(num). ∀f:(num → int).",
			Hypotheses: []string{"Σ_{r∈s} f(r) ≠ &0"},
			Conclusion: "∃r:num. r ∈ s ∧ f(r) ≠ &0",
		}, func(arg *Argument, s *Expr[Set[Nat]], f *Arrow[Nat, Int], nonzero Fact) {
			arg.Show(
				"a sum all of whose terms vanish is zero",
				By(nonzero, At(int_sum.Vanish, s, f)))
		})
		return ctx.Theorem(headline, func(arg *Argument, Y Term, I, U, V *Expr[Set[Nat]], b *Expr[Int],
			modes, finI, finU, finV, nonzero Fact) {
			balanced := arg.Have(
				"the balance holds on the modes I at every pair of states and every shift",
				Statement{
					Binders:    "∀W X:set(num). ∀t:int.",
					Hypotheses: []string{"finite(W)", "finite(X)", "Y(I, t, W, X) ≠ &0"},
					Conclusion: "&2 * t = &fock_weight(W) - &fock_weight(X) - &fock_weight(I)",
				},
				ByInduction(finite_set.FiniteInductLeast, finI,
					Case(
						"with no modes the coefficient is the identity at shift 0",
						Derive(func(e *Argument) {
							W := e.FixAs[Set[Nat]]("W")
							X := e.FixAs[Set[Nat]]("X")
							t := e.FixAs[Int]("t")
							parts := e.Conjuncts(
								e.Assume(),
								"W is finite",
								"X is finite",
								"the coefficient is nonzero")
							diagonal := e.Have(
								"a nonzero identity coefficient sits at shift 0 on the diagonal",
								"t = &0 ∧ W = X",
								By(Normalized, parts[2], FockModesEmpty.Read(modes).At(t, W, X)))
							e.Show(
								"the empty set of modes weighs nothing",
								ByArith(diagonal, At(FockWeightDef, e.TermAs[Set[Nat]]("∅")), nat_sum.Clauses))
						})),
					Case(
						"expand along the least mode j and balance the nonzero term",
						Derive(func(e *Argument) {
							J := e.FixAs[Set[Nat]]("J")
							j := e.FixAs[Nat]("j")
							facts := e.Conjuncts(
								e.Assume(),
								"J is finite",
								"j is a mode of J",
								"no mode of J lies below j",
								"the balance holds on the modes J ∖ {j}")
							lowest, ih := facts[:3], facts[3]
							W := e.FixAs[Set[Nat]]("W")
							X := e.FixAs[Set[Nat]]("X")
							t := e.FixAs[Int]("t")
							parts := e.Conjuncts(
								e.Assume(),
								"W is finite",
								"X is finite",
								"the coefficient is nonzero")
							rest := e.Have(
								"J ∖ {j} weighs 2j + 1 less",
								"fock_weight(J) = fock_weight(J ∖ {j}) + 2 * j + 1",
								ByArith(At(FockRemoveSite, J, j), lowest[0], lowest[1]))
							expansion := e.Have(
								"expand the coefficient along j",
								"Y(J, t, W, X) = "+
									"Σ_{r∈W} &binomial(r, j) * fock_sign(r, W) * Y(J ∖ {j}, t - &r + &j, W ∖ {r}, X) + "+
									"(-&1) ^ (card(J) - 1 + j) * "+
									"Σ_{r∈X} &binomial(r + j, j) * "+
									"fock_sign(r, X) * "+
									"Y(J ∖ {j}, t + &(r + 1 + j), W, X ∖ {r})",
								By(
									FockModesExpand.Read(modes).At(J, W, X, j, t),
									lowest[0],
									parts[0],
									parts[1],
									lowest[1],
									lowest[2]))
							e.Cases(
								e.Term("Σ_{r∈W} &binomial(r, j) * fock_sign(r, W) * Y(J ∖ {j}, t - &r + &j, W ∖ {r}, X) = &0"))
							e.Otherwise(
								"a creation term is nonzero",
								func(g *Argument, created Fact) {
									_, term := g.Obtain(
										"at some site r of W",
										"∃r:num. r ∈ W ∧ &binomial(r, j) * fock_sign(r, W) * Y(J ∖ {j}, t - &r + &j, W ∖ {r}, X) ≠ &0",
										By(
											created,
											At(nonzeroTerm, W,
												g.Term("λr:num. &binomial(r, j) * fock_sign(r, W) * Y(J ∖ {j}, t - &r + &j, W ∖ {r}, X)"))),
										Named("r"))
									shorter := g.Have(
										"the coefficient on the modes J ∖ {j} is nonzero",
										"Y(J ∖ {j}, t - &r + &j, W ∖ {r}, X) ≠ &0",
										ByArith(term))
									removed := g.Conjuncts(
										term,
										"r is a site of W",
										"the term is nonzero")
									g.Show(
										"the hypothesis of induction balances it, and r and j are put back",
										ByArith(
											ih.At(g.TermAs[Set[Nat]]("W ∖ {r}"), X, g.TermAs[Int]("t - &r + &j")),
											rest,
											shorter,
											parts[0],
											parts[1],
											At(FockRemoveSite, W, g.TermAs[Nat]("r")),
											removed[0]))
								})
							e.When(
								"the creation terms cancel, so a contraction term is nonzero",
								func(g *Argument, cancelled Fact) {
									contracted := g.Have(
										"the contraction sum is nonzero",
										"Σ_{r∈X} &binomial(r + j, j) * fock_sign(r, X) * Y(J ∖ {j}, t + &(r + 1 + j), W, X ∖ {r}) ≠ &0",
										ByArith(parts[2], expansion, cancelled))
									_, term := g.Obtain(
										"at some site r of X",
										"∃r:num. "+
											"    r ∈ X ∧ &binomial(r + j, j) * fock_sign(r, X) * Y(J ∖ {j}, t + &(r + 1 + j), W, X ∖ {r}) ≠ &0",
										By(
											contracted,
											At(nonzeroTerm, X,
												g.Term(
													"λr:num. &binomial(r + j, j) * fock_sign(r, X) * Y(J ∖ {j}, t + &(r + 1 + j), W, X ∖ {r})"))),
										Named("r"))
									shorter := g.Have(
										"the coefficient on the modes J ∖ {j} is nonzero",
										"Y(J ∖ {j}, t + &(r + 1 + j), W, X ∖ {r}) ≠ &0",
										ByArith(term))
									removed := g.Conjuncts(
										term,
										"r is a site of X",
										"the term is nonzero")
									g.Show(
										"the hypothesis of induction balances it, and r and j are put back",
										ByArith(
											ih.At(W, g.TermAs[Set[Nat]]("X ∖ {r}"), g.TermAs[Int]("t + &(r + 1 + j)")),
											rest,
											shorter,
											parts[0],
											parts[1],
											At(FockRemoveSite, X, g.TermAs[Nat]("r")),
											removed[0]))
								})
						}))))
			arg.Show(
				"read the balance at U, V and b",
				By(balanced.At(U, V, b), finU, finV, nonzero))
		})
	}),
})}

// FockEvalChannels — on states of one weight, evaluating the first factor at its
// homogeneous shift changes neither channel of the binomially weighted supercommutator.
// A term Y(I, ·, U, Z) · Y(J, s₁ − a, Z, V) of the first channel is nonzero only where
// the second factor balances, 2(s₁ − a) = w(Z) − w(V) − w(J); with w(U) = w(V) and
// w(I) + w(J) = 2L + 2 the homogeneous shift of the first factor is then
// (w(U) − w(Z) − w(I)) / 2 = a − s₁ − (L + 1). The second channel is the same reading
// with the factors in the other order.
var FockEvalChannels = fockEvalChannelsThm{family.Add(registry.ProofEntry{
	Name: "FockEvalChannels",
	Key:  "prop_244c9b1a4bccf98f",
	Build: family.Sections(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀I J U V:set(num). " +
			"∀s₁:int. " +
			"∀L n:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(J)",
			"finite(U)",
			"finite(V)",
			"2 * L + 2 = fock_weight(I) + fock_weight(J)",
			"fock_weight(U) = fock_weight(V)",
		},
		Conclusion: "Σ_{a<L + 1} (-int_of_num(1)) ^ a * " +
			"int_of_num(binomial(L, a)) * " +
			"(Σ_{Z∈fock_cut(n)} fock_eval(Y, I, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) - " +
			"    (-int_of_num(1)) ^ (card(I) * card(J)) * " +
			"    Σ_{Z∈fock_cut(n)} Y(J, s₁ - int_of_num(a), U, Z) * " +
			"    fock_eval(Y, I, Z, V)) = " +
			"fock_weighted_supercommutator(Y, n, I, J, L, s₁, s₁, U, V)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		termwise := ctx.Lemma(Statement{
			Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). " +
				"∀I J U V Z:set(num). " +
				"∀s₁:int. " +
				"∀L a:num.",
			Hypotheses: []string{
				"fock_modes(Y)",
				"finite(J)",
				"finite(U)",
				"finite(V)",
				"finite(Z)",
				"2 * L + 2 = fock_weight(I) + fock_weight(J)",
				"fock_weight(U) = fock_weight(V)",
			},
			Conclusion: "fock_eval(Y, I, U, Z) * Y(J, s₁ - &a, Z, V) = " +
				"Y(I, &a - s₁ - &(L + 1), U, Z) * Y(J, s₁ - &a, Z, V) ∧ " +
				"Y(J, s₁ - &a, U, Z) * fock_eval(Y, I, Z, V) = " +
				"Y(J, s₁ - &a, U, Z) * Y(I, &a - s₁ - &(L + 1), Z, V)",
		}, func(arg *Argument, Y Term, I, J, U, V, Z *Expr[Set[Nat]], s1 *Expr[Int], L, a *Expr[Nat],
			modes, finJ, finU, finV, finZ, weightIJ, balanced Fact) {
			shift := arg.TermAs[Int]("s₁ - int_of_num(a)")
			two := arg.TermAs[Int]("int_of_num(2)")
			target := arg.TermAs[Int]("int_of_num(a) - s₁ - int_of_num(L + 1)")
			zero := arg.TermAs[Int]("int_of_num(0)")
			first := arg.Have(
				"where Y(J, s₁ − a, Z, V) is nonzero, the homogeneous shift of Y(I, ·, U, Z) is a − s₁ − (L + 1)",
				Statement{
					Hypotheses: []string{"Y(J, s₁ - &a, Z, V) ≠ &0"},
					Conclusion: "div(&fock_weight(U) - &fock_weight(Z) - &fock_weight(I), &2) = &a - s₁ - &(L + 1)",
				},
				Derive(func(d *Argument) {
					nonzero := d.Assume()
					d.Show(
						"the second factor balances, which makes the numerator twice the shift",
						ByArith(
							modes,
							finJ,
							finV,
							finZ,
							nonzero,
							balanced,
							weightIJ,
							At(FockModesHomogeneous, Y, J, Z, V, shift),
							At(int_div_rem.DivUnique,
								d.TermAs[Int](
									"int_of_num(fock_weight(U)) - int_of_num(fock_weight(Z)) - int_of_num(fock_weight(I))"),
								two, target, zero)))
				}))
			second := arg.Have(
				"where Y(J, s₁ − a, U, Z) is nonzero, the homogeneous shift of Y(I, ·, Z, V) is a − s₁ − (L + 1)",
				Statement{
					Hypotheses: []string{"Y(J, s₁ - &a, U, Z) ≠ &0"},
					Conclusion: "div(&fock_weight(Z) - &fock_weight(V) - &fock_weight(I), &2) = &a - s₁ - &(L + 1)",
				},
				Derive(func(d *Argument) {
					nonzero := d.Assume()
					d.Show(
						"the second factor balances, which makes the numerator twice the shift",
						ByArith(
							modes,
							finJ,
							finU,
							finZ,
							nonzero,
							balanced,
							weightIJ,
							At(FockModesHomogeneous, Y, J, U, Z, shift),
							At(int_div_rem.DivUnique,
								d.TermAs[Int](
									"int_of_num(fock_weight(Z)) - int_of_num(fock_weight(V)) - int_of_num(fock_weight(I))"),
								two, target, zero)))
				}))
			firstChannel := arg.Have(
				"the first channel",
				"fock_eval(Y, I, U, Z) * Y(J, s₁ - &a, Z, V) = "+
					"Y(I, &a - s₁ - &(L + 1), U, Z) * Y(J, s₁ - &a, Z, V)",
				Derive(func(d *Argument) {
					d.Cases(d.Term("Y(J, s₁ - &a, Z, V) = &0"))
					d.When(
						"the second factor vanishes on both sides",
						func(e *Argument, vanishes Fact) {
							e.Show(
								"both products are zero",
								ByArith(vanishes))
						})
					d.Otherwise(
						"the first factor is evaluated at the shift a − s₁ − (L + 1)",
						func(e *Argument, nonzero Fact) {
							e.Show(
								"by the definition of fock_eval",
								By(nonzero, first, At(FockEvalDef, Y, I, U, Z)))
						})
				}))
			secondChannel := arg.Have(
				"the second channel",
				"Y(J, s₁ - &a, U, Z) * fock_eval(Y, I, Z, V) = "+
					"Y(J, s₁ - &a, U, Z) * Y(I, &a - s₁ - &(L + 1), Z, V)",
				Derive(func(d *Argument) {
					d.Cases(d.Term("Y(J, s₁ - &a, U, Z) = &0"))
					d.When(
						"the first factor vanishes on both sides",
						func(e *Argument, vanishes Fact) {
							e.Show(
								"both products are zero",
								ByArith(vanishes))
						})
					d.Otherwise(
						"the second factor is evaluated at the shift a − s₁ − (L + 1)",
						func(e *Argument, nonzero Fact) {
							e.Show(
								"by the definition of fock_eval",
								By(nonzero, second, At(FockEvalDef, Y, I, Z, V)))
						})
				}))
			arg.Show(
				"both channels",
				By(firstChannel, secondChannel))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			Y Term,
			I, J, U, V *Expr[Set[Nat]],
			s1 *Expr[Int],
			L, n *Expr[Nat],
			modes, finJ, finU, finV, weightIJ, balanced Fact,
		) {
			cutFinite := arg.Have(
				"every state below the cutoff is finite",
				"∀Z:set(num). Z ∈ fock_cut(n) ⇒ finite(Z)",
				BySets(FockCutDef))
			inner := arg.Have(
				"at every a the evaluated channels sum to the shifted ones",
				"∀a:num. "+
					"    Σ_{Z∈fock_cut(n)} fock_eval(Y, I, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) = "+
					"    Σ_{Z∈fock_cut(n)} Y(I, int_of_num(a) - s₁ - int_of_num(L + 1), U, Z) * "+
					"    Y(J, s₁ - int_of_num(a), Z, V) ∧ "+
					"    Σ_{Z∈fock_cut(n)} Y(J, s₁ - int_of_num(a), U, Z) * fock_eval(Y, I, Z, V) = "+
					"    Σ_{Z∈fock_cut(n)} Y(J, s₁ - int_of_num(a), U, Z) * "+
					"    Y(I, int_of_num(a) - s₁ - int_of_num(L + 1), Z, V)",
				Derive(func(d *Argument) {
					a := d.FixAs[Nat]("a")
					pointwise := d.Have(
						"term by term over the states below the cutoff",
						Statement{
							Binders:    "∀Z:set(num).",
							Hypotheses: []string{"Z ∈ fock_cut(n)"},
							Conclusion: "fock_eval(Y, I, U, Z) * Y(J, s₁ - &a, Z, V) = " +
								"Y(I, &a - s₁ - &(L + 1), U, Z) * Y(J, s₁ - &a, Z, V) ∧ " +
								"Y(J, s₁ - &a, U, Z) * fock_eval(Y, I, Z, V) = " +
								"Y(J, s₁ - &a, U, Z) * Y(I, &a - s₁ - &(L + 1), Z, V)",
						},
						Derive(func(e *Argument) {
							Z := e.FixAs[Set[Nat]]("Z")
							below := e.Assume()
							e.Show(
								"a state below the cutoff is finite, so the termwise reading applies",
								By(
									modes,
									finJ,
									finU,
									finV,
									cutFinite.At(Z),
									below,
									weightIJ,
									balanced,
									At(termwise, Y, I, J, U, V, Z, s1, L, a)))
						}))
					d.Show(
						"sums of equal terms are equal",
						By(
							pointwise,
							int_sum.Congruence.At(
								d.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
								d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). fock_eval(Y, I, U, Z) * Y(J, s₁ - &a, Z, V)"),
								d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Y(I, &a - s₁ - &(L + 1), U, Z) * Y(J, s₁ - &a, Z, V)")),
							int_sum.Congruence.At(
								d.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
								d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Y(J, s₁ - &a, U, Z) * fock_eval(Y, I, Z, V)"),
								d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Y(J, s₁ - &a, U, Z) * Y(I, &a - s₁ - &(L + 1), Z, V)"))))
				}))
			arg.Show(
				"so the binomially weighted sums agree term by term",
				Simp(Fwd(FockWeightedSupercommutatorDef), Fwd(FockSupercommutatorDef), Fwd(FockProductDef)),
				By(inner))
		})
	}),
})}
