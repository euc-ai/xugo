// sums.go — finite sums in a ring: the finite sum of the ring's additive
// monoid (finite_sum) read at the ring, a factor common to every term
// coming out of the sum on either side, the binomial theorem for two
// members whose product commutes, and in prime characteristic p the
// additivity of the p-th power on them.

package ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// LeftDistribSumOn — a factor common to every term of a finite sum comes
// out of it on the left: multiplying by c keeps zero (MulRightZeroOn) and
// carries a sum to the sum of the products (LeftDistribOn), so it passes
// through the fold of the additive monoid
// (finite_sum.ModuleSumMonoidHomomorphism).
var LeftDistribSumOn = leftDistribSumOnThm{family.Add(registry.ProofEntry{
	Name: "LeftDistribSumOn",
	Key:  "prop_a7103c8461065de9",
	Build: RingOn.Law(Statement{
		Binders: "∀s:set(D). ∀c:A. ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"c ∈ R.carrier",
			"∀x:D. x ∈ s ⇒ F(x) ∈ R.carrier",
		},
		Conclusion: "c * module_sum(R.add, R.zero, s, F) = module_sum(R.add, R.zero, s, λx:D. c * F(x))",
	},
		func(
			a *Argument,
			ring RingFact[on.R],
			s *Expr[Set[D]],
			c *Expr[A],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"c lies in the ring",
				"F lies in the ring on s")
			finite, cIn, onS := parts[0], parts[1], parts[2]
			cR := a.MemberOf[on.R](c, cIn)
			a.Show(
				"multiplication by c keeps zero and carries a sum to "+
					"the sum of the products, so it passes through the fold",
				By(
					finite,
					onS,
					cIn,
					MulRightZeroOn.Read(ring).At(cR),
					LeftDistribOn.Read(ring),
					finite_sum.ModuleSumMonoidHomomorphism.Read(abelian_group.MonoidOn.Read(AddGroupOn.Read(ring))).At(
						a.TermAs[Op[A]]("R.add"),
						a.TermAs[A]("R.zero"),
						a.TermAs[Fun[A, A]]("λu:A. c * u"),
						s,
						F)))
		}),
})}

// RightDistribSumOn — a factor common to every term of a finite sum comes
// out of it on the right: multiplying by c from the right keeps zero
// (MulLeftZeroOn) and carries a sum to the sum of the products
// (RightDistribOn), so it passes through the fold.
var RightDistribSumOn = rightDistribSumOnThm{family.Add(registry.ProofEntry{
	Name: "RightDistribSumOn",
	Key:  "prop_24bd80416462e00f",
	Build: RingOn.Law(Statement{
		Binders: "∀s:set(D). ∀c:A. ∀F:(D → A).",
		Hypotheses: []string{
			"finite(s)",
			"c ∈ R.carrier",
			"∀x:D. x ∈ s ⇒ F(x) ∈ R.carrier",
		},
		Conclusion: "module_sum(R.add, R.zero, s, F) * c = module_sum(R.add, R.zero, s, λx:D. F(x) * c)",
	},
		func(
			a *Argument,
			ring RingFact[on.R],
			s *Expr[Set[D]],
			c *Expr[A],
			F *Arrow[D, A],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"s is finite",
				"c lies in the ring",
				"F lies in the ring on s")
			finite, cIn, onS := parts[0], parts[1], parts[2]
			cR := a.MemberOf[on.R](c, cIn)
			a.Show(
				"multiplication by c from the right keeps zero and carries a "+
					"sum to the sum of the products, so it passes through the fold",
				By(
					finite,
					onS,
					cIn,
					MulLeftZeroOn.Read(ring).At(cR),
					RightDistribOn.Read(ring),
					finite_sum.ModuleSumMonoidHomomorphism.Read(abelian_group.MonoidOn.Read(AddGroupOn.Read(ring))).At(
						a.TermAs[Op[A]]("R.add"),
						a.TermAs[A]("R.zero"),
						a.TermAs[Fun[A, A]]("λu:A. u * c"),
						s,
						F)))
		}),
})}

// BinomialTheoremCommuting — the binomial theorem for two members whose
// product commutes: (c + d)ⁿ is the sum over k ≤ n of the k-th binomial
// coefficient times cᵏ times dⁿ⁻ᵏ. By induction on n: (c + d)ⁿ⁺¹ is
// c·(c + d)ⁿ plus d·(c + d)ⁿ; each factor passes through the row's sum
// (LeftDistribSumOn), and in each term c raises the power of c and d the
// power of d — the numerals commute with both (NumeralCommuteOn) and the
// powers of c with d (PowCommuteOn) — so Pascal's rule joins the two
// shifted rows into the next one.
var BinomialTheoremCommuting = binomialTheoremCommutingThm{family.Add(registry.ProofEntry{
	Name: "BinomialTheoremCommuting",
	Key:  "prop_cd8dcd18b8e105ac",
	Build: RingOn.Law(Statement{
		Binders: "∀c d:A. ∀n:num.",
		Hypotheses: []string{
			"c ∈ R.carrier",
			"d ∈ R.carrier",
			"c * d = d * c",
		},
		Conclusion: "monoid_pow(R.mul, R.one, c + d, n) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    0 .. n, " +
			"    λk:num. " +
			"        monoid_pow(R.add, R.zero, R.one, binomial(n, k)) * " +
			"        monoid_pow(R.mul, R.one, c, k) * " +
			"        monoid_pow(R.mul, R.one, d, n - k))",
		Abbrev: Abbrev{
			{Name: "coefficient", Text: "λi:num. monoid_pow(R.add, R.zero, R.one, i)"},
			{Name: "leftPower", Text: "λk:num. monoid_pow(R.mul, R.one, c, k)"},
			{Name: "rightPower", Text: "λk:num. monoid_pow(R.mul, R.one, d, k)"},
			{Name: "binomialRow", Text: "λm:num. λj:num. " +
				"    «coefficient»(binomial(m, j)) * «leftPower»(j) * «rightPower»(m - j)"},
			{Name: "rowSum", Text: "module_sum(R.add, R.zero, 0 .. n, «binomialRow»(n))"},
		},
	},
		func(a *Argument, ring RingFact[on.R], c, d *Member[A, on.R], n *Expr[Nat], commute Fact) {
			additive := abelian_group.MonoidOn.Read(AddGroupOn.Read(ring))
			// A chain of products regrouped to the right: two sides equal up
			// to associativity meet, each factor's membership read off the
			// closure laws.
			regroup := Simp(
				Rev(MulAssocOn.Read(ring)),
				Fwd(MulIn.Read(ring)),
				Fwd(PowIn.Read(ring)),
				Fwd(OneIn.Read(ring)),
				Fwd(comm_monoid.PowIn.Read(additive)))
			productsIn := a.Have(
				"every summand of every row lies in the carrier",
				"∀i j k:num. «coefficient»(i) * «leftPower»(j) * «rightPower»(k) ∈ R.carrier",
				By(ring, c, d, MulIn, PowIn, OneIn, comm_monoid.PowIn.Read(additive)))
			coefficientAdd := a.Have(
				"the numerals add as their indices do",
				"∀i j:num. «coefficient»(i + j) = «coefficient»(i) + «coefficient»(j)",
				By(OneIn.Read(ring), comm_monoid.PowAddOn.Read(additive)))
			raiseC := a.Have(
				"c times a summand raises its power of c: c passes the numeral",
				"∀i j k:num. "+
					"    c * («coefficient»(i) * «leftPower»(j) * «rightPower»(k)) = "+
					"    «coefficient»(i) * «leftPower»(suc(j)) * «rightPower»(k)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					b.FixAs[Nat]("k")
					b.Show(
						"regrouped to the right, c and the numeral swap",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						regroup,
						By(
							MulLeftCommuteOn.Read(ring),
							NumeralCommuteOn.Read(ring),
							MulIn.Read(ring),
							PowIn.Read(ring),
							OneIn.Read(ring),
							comm_monoid.PowIn.Read(additive),
							c,
							d))
				}))
			raiseD := a.Have(
				"d times a summand raises its power of d: d passes the numeral and the power of c",
				"∀i j k:num. "+
					"    d * («coefficient»(i) * «leftPower»(j) * «rightPower»(k)) = "+
					"    «coefficient»(i) * «leftPower»(j) * «rightPower»(suc(k))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					b.FixAs[Nat]("k")
					passPower := b.Have(
						"d passes the power of c",
						"d * («leftPower»(j) * «rightPower»(k)) = «leftPower»(j) * (d * «rightPower»(k))",
						By(MulLeftCommuteOn.Read(ring), PowCommuteOn.Read(ring), PowIn.Read(ring), commute, c, d))
					b.Show(
						"regrouped to the right, d passes the numeral and then the power of c",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						regroup,
						CalcEq(
							Leg(
								b.TermAs[A]("«coefficient»(i) * (d * («leftPower»(j) * «rightPower»(k)))"),
								"d passes the numeral",
								By(
									MulLeftCommuteOn.Read(ring),
									NumeralCommuteOn.Read(ring),
									MulIn.Read(ring),
									PowIn.Read(ring),
									OneIn.Read(ring),
									comm_monoid.PowIn.Read(additive),
									c,
									d)),
							FinalLeg(
								"and then the power of c",
								passPower.Rw(),
								Basic())))
				}))
			a.Induct(n)
			a.Base(
				"the zeroth row is the single term one",
				func(b *Argument) {
					b.Do(Simp(Fwd(num_segment.Sing), Fwd(comm_monoid.MonoidPowDef)))
					corner := b.Have(
						"the one term of the zeroth row is one",
						"«binomialRow»(0, 0) = R.one",
						Simp(Fwd(binomial.Clauses), Fwd(nat_monus.Sub), Fwd(comm_monoid.MonoidPowDef)),
						Simp(Fwd(comm_monoid.PowOneOn.Read(additive)), Fwd(OneMulOn.Read(ring)), Fwd(OneIn.Read(ring))),
						Basic())
					singleton := b.TermAs[Set[Nat]]("{0}")
					initialTerms := b.TermAs[Fun[Nat, A]]("«binomialRow»(0)")
					b.Show(
						"the singleton sum is its only term",
						By(
							OneIn.Read(ring),
							corner,
							finite_sum.ModuleSumSingle.Read(additive).At(singleton, b.Ctx().Nat(0), initialTerms),
							set_order.SubsetRefl.At(singleton),
							set_basic.InSing))
				})
			a.Step(
				"c and d each shift the row, and Pascal's rule joins the two shifted rows",
				func(b *Argument, ih Fact) {
					above, aboveDef := b.LetAs[Fun[Nat, A]](
						"above", "λk:num. «coefficient»(binomial(n, k)) * «leftPower»(k) * «rightPower»(suc(n) - k)")
					aboveLeft, aboveLeftDef := b.LetAs[Fun[Nat, A]](
						"aboveLeft",
						"λk:num. "+
							"    COND(k = 0, "+
							"        R.zero, "+
							"        «coefficient»(binomial(n, k - 1)) * «leftPower»(k) * «rightPower»(suc(n) - k))")
					zeroIn := b.Have(
						"zero lies in the carrier",
						"R.zero ∈ R.carrier",
						By(comm_monoid.IdentityIn.Read(additive)))
					sharesIn := b.Have(
						"both shares lie in the carrier at every index",
						"∀k:num. above(k) ∈ R.carrier ∧ aboveLeft(k) ∈ R.carrier",
						Simp(Fwd(aboveDef), Fwd(aboveLeftDef)),
						By(zeroIn, productsIn))
					pascal := b.Have(
						"each term of the next row is the sum of its two shares",
						"∀k:num. «binomialRow»(suc(n), k) = aboveLeft(k) + above(k)",
						Derive(func(e *Argument) {
							e.FixAs[Nat]("k")
							e.Cases(e.TermAs[Bool]("k = 0"))
							e.When(
								"column zero has no share from above-left",
								func(f *Argument, isZero Fact) {
									f.Show(
										"column zero receives only the share from above",
										Simp(Fwd(aboveDef), Fwd(aboveLeftDef), Fwd(isZero), Fwd(binomial.Clauses)),
										By(comm_monoid.LeftIdentityOn.Read(additive), productsIn))
								})
							e.Otherwise(
								"positive columns satisfy Pascal's rule",
								func(f *Argument, nonzero Fact) {
									coefficient := f.Have(
										"Pascal adds the two preceding coefficients",
										"binomial(suc(n), k) = binomial(n, k - 1) + binomial(n, k)",
										By(nonzero, binomial.BinomialDef))
									f.Show(
										"the coefficient sum distributes over the powers",
										Simp(Fwd(aboveDef), Fwd(aboveLeftDef), Fwd(nonzero), Fwd(coefficient), Fwd(coefficientAdd)),
										Simp(
											Fwd(RightDistribOn.Read(ring)),
											Fwd(MulIn.Read(ring)),
											Fwd(PowIn.Read(ring)),
											Fwd(OneIn.Read(ring)),
											Fwd(comm_monoid.PowIn.Read(additive))),
										Basic())
								})
						}))
					n := b.TermAs[Nat]("n")
					next := b.TermAs[Nat]("suc(n)")
					row := b.TermAs[Set[Nat]]("0 .. n")
					nextRow := b.TermAs[Set[Nat]]("0 .. suc(n)")
					terms := b.TermAs[Fun[Nat, A]]("«binomialRow»(n)")
					ringAdd := b.TermAs[Op[A]]("R.add")
					ringZero := b.TermAs[A]("R.zero")
					sumIn := b.Have(
						"the preceding row's sum lies in the carrier",
						"«rowSum» ∈ R.carrier",
						By(productsIn, num_segment.Finite, finite_sum.ModuleSumIn.Read(additive).At(row, terms)))
					dShare := b.Have(
						"the shares from above sum to d times the preceding row",
						"module_sum(R.add, R.zero, 0 .. suc(n), above) = d * «rowSum»",
						Derive(func(e *Argument) {
							topCoefficient := e.Have(
								"the preceding row ends before the new endpoint",
								"binomial(n, suc(n)) = 0",
								ByArith(binomial.EqZero.At(n, next)))
							top := e.Have(
								"the extra share from above is zero",
								"above(suc(n)) = R.zero",
								Simp(Fwd(aboveDef), Fwd(topCoefficient), Fwd(comm_monoid.MonoidPowDef)),
								Simp(Fwd(MulLeftZeroOn.Read(ring)), Fwd(MulIn.Read(ring)), Fwd(PowIn.Read(ring))),
								Basic())
							pointwise := e.Have(
								"d times each term of the preceding row is its share from above",
								"∀k:num. k ≤ n ⇒ above(k) = d * «binomialRow»(n, k)",
								Derive(func(f *Argument) {
									k := f.FixAs[Nat]("k")
									bound := f.Assume()
									exponent := f.Have(
										"the exponent of d gains one",
										"suc(n) - k = suc(n - k)",
										ByArith(bound))
									f.Show(
										"d raises the power of d by one",
										Simp(Fwd(aboveDef), Fwd(exponent)),
										By(raiseD.At(f.TermAs[Nat]("binomial(n, k)"), k, f.TermAs[Nat]("n - k"))))
								}))
							interval := e.Have(
								"the next interval appends its new endpoint",
								"0 .. suc(n) = insert(suc(n), 0 .. n)",
								By(num_segment.Rec, nat_order.ZeroLessEq))
							fresh := e.Have(
								"the new endpoint is absent from the preceding interval",
								"suc(n) ∉ 0 .. n",
								ByArith())
							appendTerm := e.Have(
								"the next sum appends its endpoint term",
								"module_sum(R.add, R.zero, 0 .. suc(n), above) = "+
									"above(suc(n)) + module_sum(R.add, R.zero, 0 .. n, above)",
								Simp(Fwd(interval)),
								By(
									fresh,
									sharesIn,
									num_segment.Finite,
									finite_sum.ModuleSumInsert.Read(additive).At(row, next, above)))
							scaledByD := e.TermAs[Fun[Nat, A]]("λk:num. d * «binomialRow»(n, k)")
							termwise := e.Have(
								"the preceding interval reads the same summands",
								"module_sum(R.add, R.zero, 0 .. n, above) = "+
									"module_sum(R.add, R.zero, 0 .. n, λk:num. d * «binomialRow»(n, k))",
								By(pointwise, finite_sum.ModuleSumCongruence.At(ringAdd, ringZero, row, above, scaledByD)))
							scaled := e.Have(
								"multiplication by d passes through the sum",
								"d * «rowSum» = module_sum(R.add, R.zero, 0 .. n, λk:num. d * «binomialRow»(n, k))",
								By(d, productsIn, num_segment.Finite, LeftDistribSumOn.Read(ring).At(row, d, terms)))
							e.Show(
								"the zero endpoint adds nothing to d times the row",
								Simp(Fwd(appendTerm), Fwd(top), Fwd(termwise), Rev(scaled)),
								By(comm_monoid.LeftIdentityOn.Read(additive), MulIn.Read(ring), d, sumIn))
						}))
					cShare := b.Have(
						"the shares from above-left sum to c times the preceding row",
						"module_sum(R.add, R.zero, 0 .. suc(n), aboveLeft) = c * «rowSum»",
						Derive(func(e *Argument) {
							pointwise := e.Have(
								"c times each term of the preceding row is the share from above-left one column on",
								"∀k:num. aboveLeft(k + 1) = c * «binomialRow»(n, k)",
								Derive(func(f *Argument) {
									k := f.FixAs[Nat]("k")
									indices := f.Have(
										"the shift keeps the complementary exponent",
										"k + 1 ≠ 0 ∧ k + 1 - 1 = k ∧ suc(n) - (k + 1) = n - k ∧ k + 1 = suc(k)",
										ByArith())
									share := f.Have(
										"the share one column on is the term with one more power of c",
										"aboveLeft(k + 1) = «coefficient»(binomial(n, k)) * «leftPower»(suc(k)) * «rightPower»(n - k)",
										By(aboveLeftDef, indices))
									f.Show(
										"c raises the power of c by one",
										share.Rw(),
										By(raiseC.At(f.TermAs[Nat]("binomial(n, k)"), k, f.TermAs[Nat]("n - k"))))
								}))
							interval := e.Have(
								"the next interval begins with column zero",
								"0 .. suc(n) = insert(0, 1 .. suc(n))",
								Derive(func(f *Argument) {
									bounds := f.Have(
										"the initial endpoint is in range",
										"0 ≤ suc(n) ∧ 0 + 1 = 1",
										ByArith())
									f.Show(
										"the left interval clause selects zero",
										By(bounds, num_segment.RecLeft.At(f.Ctx().Nat(0), next)))
								}))
							fresh := e.Have(
								"zero is absent from the positive columns",
								"0 ∉ 1 .. suc(n)",
								ByArith())
							zero := e.Have(
								"column zero has no share from above-left",
								"aboveLeft(0) = R.zero",
								By(aboveLeftDef))
							positive := e.TermAs[Set[Nat]]("1 .. suc(n)")
							prependTerm := e.Have(
								"the sum splits off column zero",
								"module_sum(R.add, R.zero, 0 .. suc(n), aboveLeft) = "+
									"aboveLeft(0) + module_sum(R.add, R.zero, 1 .. suc(n), aboveLeft)",
								Simp(Fwd(interval)),
								By(
									fresh,
									sharesIn,
									num_segment.Finite,
									finite_sum.ModuleSumInsert.Read(additive).At(positive, e.Ctx().Nat(0), aboveLeft)))
							image := e.Have(
								"the positive columns are the shifted preceding interval",
								"1 .. suc(n) = image(λj:num. j + 1, 0 .. n)",
								Derive(func(f *Argument) {
									endpoints := f.Have(
										"shifting both endpoints gives the positive interval",
										"0 + 1 = 1 ∧ n + 1 = suc(n)",
										ByArith())
									f.Show(
										"translation gives the required image",
										By(endpoints, num_segment.OffsetImage.At(f.Ctx().Nat(0), n, f.Ctx().Nat(1))))
								}))
							injective := e.Have(
								"the shift is injective",
								"injective_on(0 .. n, λj:num. j + 1)",
								Unfold(functions.InjectiveOnDef),
								ByArith())
							successor := e.TermAs[Fun[Nat, Nat]]("λj:num. j + 1")
							shift := e.Have(
								"reindex the positive columns by the shift",
								"module_sum(R.add, R.zero, 1 .. suc(n), aboveLeft) = "+
									"module_sum(R.add, R.zero, 0 .. n, λj:num. aboveLeft(j + 1))",
								Simp(Fwd(image)),
								By(
									injective,
									sharesIn,
									num_segment.Finite,
									finite_sum.ModuleSumImage.Read(additive).At(row, successor, aboveLeft)))
							shifted := e.TermAs[Fun[Nat, A]]("λj:num. aboveLeft(j + 1)")
							scaledByC := e.TermAs[Fun[Nat, A]]("λj:num. c * «binomialRow»(n, j)")
							termwise := e.Have(
								"the shifted shares are c times the preceding summands",
								"module_sum(R.add, R.zero, 0 .. n, λj:num. aboveLeft(j + 1)) = "+
									"module_sum(R.add, R.zero, 0 .. n, λj:num. c * «binomialRow»(n, j))",
								By(pointwise, finite_sum.ModuleSumCongruence.At(ringAdd, ringZero, row, shifted, scaledByC)))
							scaled := e.Have(
								"multiplication by c passes through the sum",
								"c * «rowSum» = module_sum(R.add, R.zero, 0 .. n, λj:num. c * «binomialRow»(n, j))",
								By(c, productsIn, num_segment.Finite, LeftDistribSumOn.Read(ring).At(row, c, terms)))
							e.Show(
								"the zero initial share adds nothing to c times the row",
								Simp(Fwd(prependTerm), Fwd(zero), Fwd(shift), Fwd(termwise), Rev(scaled)),
								By(comm_monoid.LeftIdentityOn.Read(additive), MulIn.Read(ring), c, sumIn))
						}))
					nextTerms := b.TermAs[Fun[Nat, A]]("«binomialRow»(suc(n))")
					shares := b.TermAs[Fun[Nat, A]]("λk:num. aboveLeft(k) + above(k)")
					split := b.Have(
						"Pascal's rule holds under the sum",
						"module_sum(R.add, R.zero, 0 .. suc(n), «binomialRow»(suc(n))) = "+
							"module_sum(R.add, R.zero, 0 .. suc(n), λk:num. aboveLeft(k) + above(k))",
						By(pascal, finite_sum.ModuleSumCongruence.At(ringAdd, ringZero, nextRow, nextTerms, shares)))
					sumSplits := b.Have(
						"the sum distributes over the two shares",
						"module_sum(R.add, R.zero, 0 .. suc(n), λk:num. aboveLeft(k) + above(k)) = "+
							"module_sum(R.add, R.zero, 0 .. suc(n), aboveLeft) + module_sum(R.add, R.zero, 0 .. suc(n), above)",
						By(
							sharesIn,
							num_segment.Finite,
							finite_sum.ModuleSumAdd.Read(additive).At(nextRow, aboveLeft, above)))
					b.Show(
						"(c + d) times the preceding row is c times it plus d times it",
						Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(ih), Fwd(split), Fwd(sumSplits), Fwd(cShare), Fwd(dShare)),
						By(RightDistribOn, ring, c, d, sumIn))
				})
		}),
})}

// FrobeniusCommuting — in prime characteristic p the p-th power is
// additive on two members whose product commutes: by the binomial theorem
// (BinomialTheoremCommuting) (c + d)ᵖ is the sum of the binomial terms,
// every coefficient strictly between 0 and p is a multiple of p and so
// zero in the ring, and the two endpoint terms are cᵖ and dᵖ.
var FrobeniusCommuting = frobeniusCommutingThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusCommuting",
	Key:  "prop_210b9c7c635281d3",
	Build: RingOn.Law(Statement{
		Binders: "∀p:num. ∀c d:A.",
		Hypotheses: []string{
			"ring_prime_characteristic(R, p)",
			"c ∈ R.carrier",
			"d ∈ R.carrier",
			"c * d = d * c",
		},
		Conclusion: "monoid_pow(R.mul, R.one, c + d, p) = " +
			"monoid_pow(R.mul, R.one, c, p) + monoid_pow(R.mul, R.one, d, p)",
		Abbrev: Abbrev{
			{Name: "coefficient", Text: "λi:num. monoid_pow(R.add, R.zero, R.one, i)"},
			{Name: "leftPower", Text: "λk:num. monoid_pow(R.mul, R.one, c, k)"},
			{Name: "rightPower", Text: "λk:num. monoid_pow(R.mul, R.one, d, k)"},
			{Name: "row", Text: "λj:num. «coefficient»(binomial(p, j)) * «leftPower»(j) * «rightPower»(p - j)"},
		},
	},
		func(
			a *Argument,
			ring RingFact[on.R],
			p *Expr[Nat],
			characteristic Fact,
			c, d *Member[A, on.R],
			commute Fact,
		) {
			additive := abelian_group.MonoidOn.Read(AddGroupOn.Read(ring))
			prime := a.Unfolded(characteristic, PrimeCharacteristicDef)
			parts := a.Conjuncts(
				prime,
				"p is prime",
				"and p copies of one are zero")
			bound := a.Have(
				"a prime characteristic separates the two endpoints",
				"2 ≤ p",
				By(parts[0], nat_prime.PrimeAtLeastTwo))
			values := a.Have(
				"every binomial term lies in the carrier",
				"∀j:num. «row»(j) ∈ R.carrier",
				By(ring, c, d, MulIn, PowIn, OneIn, comm_monoid.PowIn.Read(additive)))
			initial := a.Have(
				"column zero contributes the power of d",
				"«row»(0) = «rightPower»(p)",
				Simp(Fwd(binomial.Clauses), Fwd(comm_monoid.MonoidPowDef), Fwd(nat_monus.Sub)),
				Simp(
					Fwd(comm_monoid.PowOneOn.Read(additive)),
					Fwd(OneMulOn.Read(ring)),
					Fwd(OneIn.Read(ring)),
					Fwd(PowIn.Read(ring))),
				Basic())
			last := a.Have(
				"column p contributes the power of c",
				"«row»(p) = «leftPower»(p)",
				Derive(func(b *Argument) {
					complement := b.Have(
						"the last complementary exponent is zero",
						"p - p = 0",
						ByArith())
					b.Show(
						"the diagonal coefficient and the zeroth power are one",
						Simp(Fwd(binomial.Diagonal), Fwd(complement), Fwd(comm_monoid.MonoidPowDef)),
						Simp(
							Fwd(comm_monoid.PowOneOn.Read(additive)),
							Fwd(OneMulOn.Read(ring)),
							Fwd(MulOneOn.Read(ring)),
							Fwd(OneIn.Read(ring)),
							Fwd(PowIn.Read(ring))),
						Basic())
				}))
			interior := a.Have(
				"every interior term vanishes: its coefficient is a multiple of p",
				"∀j:num. 0 < j ∧ j < p ⇒ «row»(j) = R.zero",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					inside := b.Assume()
					_, multiple := b.ObtainAs[Nat](
						"p divides the interior binomial coefficient",
						"∃m:num. binomial(p, j) = p * m",
						By(parts[0], inside, nat_prime.PrimeDividesBinomial.At(p, j), nat_divides.DividesFactor))
					b.Show(
						"p·m copies of one are m times p copies, which are zero, and zero kills the term",
						Simp(
							Fwd(multiple),
							Rev(comm_monoid.PowPowOn.Read(additive)),
							Fwd(parts[1]),
							Fwd(comm_monoid.IdentityPowOn.Read(additive)),
							Fwd(OneIn.Read(ring))),
						Simp(Fwd(MulLeftZeroOn.Read(ring)), Fwd(MulIn.Read(ring)), Fwd(PowIn.Read(ring))),
						Basic())
				}))
			endpointsIn := a.Have(
				"both endpoints belong to the summation interval",
				"0 ∈ 0 .. p ∧ p ∈ 0 .. p",
				ByArith())
			endpointsSubset := a.Have(
				"the endpoint pair lies in the interval",
				"{0, p} ⊆ 0 .. p",
				BySets(endpointsIn))
			zeroOffEndpoints := a.Have(
				"the interval has no other nonzero terms",
				"∀j:num. j ∈ 0 .. p ∧ j ∉ {0, p} ⇒ «row»(j) = R.zero",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					located := b.Assume()
					away := b.Have(
						"away from both endpoints an interval index is at most p",
						"j ≠ 0 ∧ j ≠ p ∧ j ≤ p",
						BySets(located))
					inside := b.Have(
						"such an index lies strictly between zero and p",
						"0 < j ∧ j < p",
						ByArith(away))
					b.Show(
						"the interior terms vanish",
						By(inside, interior.At(j)))
				}))
			indices := a.TermAs[Set[Nat]]("0 .. p")
			pair := a.TermAs[Set[Nat]]("{0, p}")
			singleton := a.TermAs[Set[Nat]]("{p}")
			row := a.TermAs[Fun[Nat, A]]("«row»")
			support := a.Have(
				"the sum is the sum over its two endpoints",
				"module_sum(R.add, R.zero, 0 .. p, «row») = module_sum(R.add, R.zero, {0, p}, «row»)",
				By(
					values,
					endpointsSubset,
					zeroOffEndpoints,
					num_segment.Finite,
					finite_sum.ModuleSumSupport.Read(additive).At(indices, pair, row)))
			fresh := a.Have(
				"the two endpoints are distinct",
				"0 ∉ {p}",
				ByArith(bound, set_basic.InSing))
			finite := a.Have(
				"the last endpoint forms a finite singleton",
				"finite({p})",
				By(finite_set.FiniteRules))
			split := a.Have(
				"the endpoint pair splits into its two terms",
				"module_sum(R.add, R.zero, {0, p}, «row») = «row»(0) + module_sum(R.add, R.zero, {p}, «row»)",
				By(
					values,
					fresh,
					finite,
					finite_sum.ModuleSumInsert.Read(additive).At(singleton, a.Ctx().Nat(0), row)))
			point := a.Have(
				"the singleton sum is its one term",
				"module_sum(R.add, R.zero, {p}, «row») = «row»(p)",
				By(
					values,
					set_order.SubsetRefl.At(singleton),
					set_basic.InSing,
					finite_sum.ModuleSumSingle.Read(additive).At(singleton, p, row)))
			a.Show(
				"expand the p-th power and keep its two endpoint terms",
				CalcEq(
					Leg(
						a.TermAs[A]("module_sum(R.add, R.zero, 0 .. p, «row»)"),
						"the binomial theorem for the commuting c and d",
						By(BinomialTheoremCommuting.Read(ring).At(c, d, p), commute)),
					Leg(
						a.TermAs[A]("«rightPower»(p) + «leftPower»(p)"),
						"only the endpoint terms remain",
						Simp(Fwd(support), Fwd(split), Fwd(point), Fwd(initial), Fwd(last)),
						Basic()),
					FinalLeg(
						"the sum commutes",
						By(abelian_group.CommOn.Read(AddGroupOn.Read(ring)), PowIn, ring, c, d)),
				))
		}),
})}
