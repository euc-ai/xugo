// sums.go — finite sums in a commutative ring on a set: the finite sum
// of the ring's additive monoid (finite_sum) read at the ring, the
// numeral of a sum and the geometric sum, and the binomial theorem and
// in prime characteristic p the additivity of the p-th power, each the
// ring's law for two members that commute; then the sums the ring's
// product meets: a sum over two indices, a sum weighted by an
// indicator, the exchange of a convolution with a sum, a finite product
// of finite sums expanded over the selections of one index per factor,
// and a finite product of deltas.

package comm_ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// NatSumNumeral — the numeral of a finite sum of naturals is the sum of
// their numerals: the numeral of n is the ring's one added to itself n
// times, a power of one in the additive monoid (finite_sum.PowNatSum).
var NatSumNumeral = natSumNumeralThm{family.Add(registry.ProofEntry{
	Name: "NatSumNumeral",
	Key:  "prop_49e9a8152aaee487",
	Build: CommRingOn.Law(Statement{
		Binders: "∀s:set(D). ∀m:(D → num).",
		Hypotheses: []string{
			"finite(s)",
		},
		Conclusion: "monoid_pow(R.add, R.zero, R.one, nat_sum(s, m)) = " +
			"module_sum(R.add, R.zero, s, λi:D. monoid_pow(R.add, R.zero, R.one, m(i)))",
	},
		func(
			a *Argument,
			ring CommRingFact[on.R],
			s *Expr[Set[D]],
			m *Arrow[D, Nat],
			finite Fact,
		) {
			a.Show(
				"the ring's one, a member of its additive monoid, raised to the sum",
				By(
					finite,
					OneIn.Read(ring),
					finite_sum.PowNatSum.Read(AddMonoidOn.Read(ring)).AsFact().At(
						a.TermAs[A]("R.one"), s, m)))
		}),
})}

// GeometricSum — in a commutative ring, w − 1 times the sum of w⁰, …, wⁿ⁻¹
// is wⁿ − 1. By induction on n: the range below suc(n) is the range below
// n with n laid in, so the sum adds wⁿ (finite_sum.ModuleSumInsert),
// and (w − 1)·wⁿ = wⁿ⁺¹ − wⁿ telescopes.
var GeometricSum = geometricSumThm{family.Add(registry.ProofEntry{
	Name: "GeometricSum",
	Key:  "prop_89fe7df16a1f0eb6",
	Build: CommRingOn.Law(Statement{
		Binders: "∀w:A. ∀n:num.",
		Hypotheses: []string{
			"w ∈ R.carrier",
		},
		Conclusion: "(w - R.one) * " +
			"module_sum(R.add, R.zero, {a:num | a < n}, λa:num. monoid_pow(R.mul, R.one, w, a)) = " +
			"monoid_pow(R.mul, R.one, w, n) - R.one",
	},
		func(arg *Argument, ring CommRingFact[on.R], w *Member[A, on.R], n *Expr[Nat]) {
			powersIn := comm_monoid.PowIn.Read(MulMonoidOn.Read(ring))
			arg.Induct(n)
			arg.Base(
				"the empty sum is zero and w⁰ is one",
				Simp(
					Fwd(num_segment.BelowStrictClauses),
					Fwd(finite_sum.ModuleSumEmpty),
					Fwd(comm_monoid.MonoidPowDef)),
				ByArith(ring, w))
			arg.Step(
				"the sum below suc(n) adds wⁿ, and (w − 1)·wⁿ is wⁿ⁺¹ − wⁿ",
				func(b *Argument, ih Fact) {
					below := b.TermAs[Set[Nat]]("{a:num | a < n}")
					powers := b.TermAs[Fun[Nat, A]]("λa:num. monoid_pow(R.mul, R.one, w, a)")
					fresh := b.Have(
						"n is not among the naturals below n",
						"n ∉ {a:num | a < n}",
						BySets(nat_order.LessThanIrrefl.At(n)))
					last := b.Have(
						"the range below suc(n) is the range below n with n laid in, so the sum adds wⁿ",
						"module_sum(R.add, R.zero, {a:num | a < suc(n)}, λa:num. monoid_pow(R.mul, R.one, w, a)) = "+
							"monoid_pow(R.mul, R.one, w, n) + "+
							"module_sum(R.add, R.zero, {a:num | a < n}, λa:num. monoid_pow(R.mul, R.one, w, a))",
						Simp(Fwd(num_segment.BelowStrictClauses)),
						By(
							fresh,
							num_segment.FiniteBelowStrict.At(n),
							powersIn,
							w,
							finite_sum.ModuleSumInsert.Read(AddMonoidOn.Read(ring)).At(below, n, powers)))
					partialIn := b.Have(
						"the sum below n lies in the ring",
						"module_sum(R.add, R.zero, {a:num | a < n}, λa:num. monoid_pow(R.mul, R.one, w, a)) ∈ R.carrier",
						By(
							finite_sum.ModuleSumIn.Read(AddMonoidOn.Read(ring)).At(below, powers),
							num_segment.FiniteBelowStrict,
							powersIn,
							w))
					b.Show(
						"(w − 1)·(Σ_{a<n} wᵃ + wⁿ) is wⁿ − 1 + wⁿ⁺¹ − wⁿ",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						last.Rw(),
						ByArith(ring, ih, w, partialIn))
				})
		}),
})}

// carrierFoldAsModuleSum reads an additive fold as a finite sum in the ring carrier.
func carrierFoldAsModuleSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀s:set(num). ∀F:(num → A).",
		Hypotheses: []string{
			"finite(s)",
			"∀i:num. F(i) ∈ R.carrier",
		},
		Conclusion: "set_fold(λi:num. λz:A. F(i) + z, s, R.zero) = module_sum(R.add, R.zero, s, F)",
		Abbrev: Abbrev{
			{Name: "plainStep", Text: "λx:num. λz:A. F(x) + z"},
			{Name: "guardedStep", Text: "λx:num. λz:A. COND(x ∈ s, F(x) + z, z)"},
		},
	}, func(
		arg *Argument,
		R CommRingFact[on.R],
		s *Expr[Set[Nat]],
		F *Arrow[Nat, A],
		finite, values Fact,
	) {
		arg.Do(Unfold(finite_sum.ModuleSumDef))
		agree := arg.Have(
			"The steps agree on the index set",
			"∀x:num. x ∈ s ⇒ «plainStep»(x) = «guardedStep»(x)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				inS := b.Assume()
				b.Show(
					"The membership guard selects the additive step",
					By(inS))
			}))
		plainClosed := arg.Have(
			"The additive step preserves the carrier",
			"∀x:num. ∀z:A. z ∈ R.carrier ⇒ «plainStep»(x, z) ∈ R.carrier",
			By(AddIn.Read(R), values))
		plainCommutes := arg.Have(
			"The additive steps commute on the carrier",
			Statement{
				Binders:    "∀x y:num. ∀z:A.",
				Hypotheses: []string{"x ≠ y", "z ∈ R.carrier"},
				Conclusion: "«plainStep»(x, «plainStep»(y, z)) = «plainStep»(y, «plainStep»(x, z))",
			},
			By(comm_monoid.LeftCommOn.Read(AddMonoidOn.Read(R)), values))
		guardedClosed := arg.Have(
			"The guarded step preserves the carrier",
			"∀x:num. ∀z:A. z ∈ R.carrier ⇒ «guardedStep»(x, z) ∈ R.carrier",
			By(AddIn.Read(R), values))
		guardedCommutes := arg.Have(
			"The guarded steps commute on the carrier",
			Statement{
				Binders:    "∀x y:num. ∀z:A.",
				Hypotheses: []string{"x ≠ y", "z ∈ R.carrier"},
				Conclusion: "«guardedStep»(x, «guardedStep»(y, z)) = «guardedStep»(y, «guardedStep»(x, z))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				y := b.FixAs[Nat]("y")
				z := b.FixAs[A]("z")
				guard := b.Assume()
				inX := b.Assuming(
					b.Term("x ∈ s"),
					"When the first index lies off the index set the first step is the identity",
					Given(func(c *Argument, offX Fact) {
						c.Show(
							"The identity step commutes with the second step",
							By(offX))
					}))
				inY := b.Assuming(
					b.Term("y ∈ s"),
					"When the second index lies off the index set the second step is the identity",
					Given(func(c *Argument, offY Fact) {
						c.Show(
							"The identity step commutes with the first step",
							By(offY))
					}))
				b.Show(
					"At two indices the additive steps commute within the carrier",
					By(inX, inY, guard, plainCommutes.At(x, y, z)))
			}))
		arg.Show(
			"The two folds agree from the ring's zero",
			By(
				ZeroIn.Read(R),
				finite,
				guardedClosed,
				plainClosed,
				guardedCommutes,
				plainCommutes,
				agree,
				Where(cardinality.FoldOfAgreeingStepsWithin, "K", arg.TermAs[Set[A]]("R.carrier"))))
	})
}

// BinomialTheoremRing — the binomial expansion in a commutative ring on a
// set: any two members commute, so the ring's binomial theorem
// (ring.BinomialTheoremCommuting) expands (a + b)ⁿ, and the finite sum it
// expands to is the displayed fold.
var BinomialTheoremRing = binomialTheoremRingThm{family.Add(registry.ProofEntry{
	Name: "BinomialTheoremRing",
	Key:  "prop_81d89fd2b01af5fd",
	Reading: "Every summand lies in the ring carrier for every natural index, including indices " +
		"outside the displayed interval. The fold therefore needs no off-carrier ring laws; n=0 gives one.",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀a b:A. ∀n:num.",
		Hypotheses: []string{
			"a ∈ R.carrier",
			"b ∈ R.carrier",
		},
		Conclusion: "monoid_pow(R.mul, R.one, a + b, n) = " +
			"set_fold(λj:num. λs:A. " +
			"        monoid_pow(R.add, R.zero, R.one, binomial(n, j)) * " +
			"        monoid_pow(R.mul, R.one, a, j) * " +
			"        monoid_pow(R.mul, R.one, b, n - j) + " +
			"        s, " +
			"    0 .. n, " +
			"    R.zero)",
		Abbrev: Abbrev{
			{Name: "binomialRow", Text: "λm:num. λj:num. " +
				"    monoid_pow(R.add, R.zero, R.one, binomial(m, j)) * " +
				"    monoid_pow(R.mul, R.one, a, j) * " +
				"    monoid_pow(R.mul, R.one, b, m - j)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		foldAsSum := carrierFoldAsModuleSum(ctx)
		return ctx.Theorem(headline, func(
			arg *Argument,
			R CommRingFact[on.R],
			a, b *Member[A, on.R],
			n *Expr[Nat],
		) {
			values := arg.Have(
				"every displayed summand lies in the carrier at every index",
				"∀j:num. «binomialRow»(n, j) ∈ R.carrier",
				By(
					R,
					a,
					b,
					OneIn,
					MulIn,
					comm_monoid.PowIn.Read(AddMonoidOn.Read(R)),
					comm_monoid.PowIn.Read(MulMonoidOn.Read(R))))
			finite := arg.Have(
				"the index interval is finite",
				"finite(0 .. n)",
				By(num_segment.Finite))
			record := arg.TermAs[RingOps[A]]("R")
			indices := arg.TermAs[Set[Nat]]("0 .. n")
			terms := arg.TermAs[Fun[Nat, A]]("«binomialRow»(n)")
			bridge := arg.Have(
				"the displayed fold is the finite ring sum",
				"set_fold(λj:num. λs:A. «binomialRow»(n, j) + s, 0 .. n, R.zero) = "+
					"module_sum(R.add, R.zero, 0 .. n, «binomialRow»(n))",
				By(R, finite, values, At(foldAsSum, record, indices, terms)))
			arg.Show(
				"a and b commute, so the ring's binomial theorem expands the power",
				bridge.Rw(),
				By(ring.BinomialTheoremCommuting.Read(RingOn.Read(R)).At(a, b, n), MulCommOn.Read(R).At(a, b)))
		})
	}),
})}

// FrobeniusAdditive — the p-th power preserves addition in prime
// characteristic: any two members commute, so the ring's Frobenius
// (ring.FrobeniusCommuting) applies.
var FrobeniusAdditive = frobeniusAdditiveThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusAdditive",
	Key:  "prop_675ed7d79890f990",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀p:num. ∀a b:A.",
		Hypotheses: []string{
			"ring_prime_characteristic(R, p)",
			"a ∈ R.carrier",
			"b ∈ R.carrier",
		},
		Conclusion: "monoid_pow(R.mul, R.one, a + b, p) = " +
			"monoid_pow(R.mul, R.one, a, p) + monoid_pow(R.mul, R.one, b, p)",
	}, func(
		arg *Argument,
		R CommRingFact[on.R],
		p *Expr[Nat],
		characteristic Fact,
		a, b *Member[A, on.R],
	) {
		arg.Show(
			"a and b commute, so the ring's Frobenius applies",
			By(
				characteristic,
				ring.FrobeniusCommuting.Read(RingOn.Read(R)).At(p, a, b),
				MulCommOn.Read(R).At(a, b)))
	}),
})}

// PairSum — a sum over two distinct indices is the sum of their two terms.
var PairSum = pairSumThm{family.Add(registry.ProofEntry{
	Name: "PairSum",
	Key:  "prop_fc43978da2678e4f",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀f:(B → A). ∀u v:B.",
		Hypotheses: []string{
			"u ≠ v",
			"f(u) ∈ R.carrier",
			"f(v) ∈ R.carrier",
		},
		Conclusion: "module_sum(R.add, R.zero, {u, v}, f) = f(u) + f(v)",
	}, func(
		a *Argument,
		R CommRingFact[on.R],
		f *Arrow[B, A],
		u, v *Expr[B],
		distinct, termU, termV Fact,
	) {
		additive := AddMonoidOn.Read(R)
		single := a.TermAs[Set[B]]("{v}")
		restTerms := a.Have(
			"the term at v lies in the carrier",
			"∀w:B. w ∈ {v} ⇒ f(w) ∈ R.carrier",
			By(Normalized, termV, set_basic.InSing))
		rest := a.Have(
			"the sum over {v} is its one term",
			"module_sum(R.add, R.zero, {v}, f) = f(v)",
			By(
				termV,
				finite_sum.ModuleSumSingle.Read(additive).AsFact().At(single, v, f),
				set_order.SubsetRefl.At(single),
				set_basic.InSing.At(v, v)))
		a.Show(
			"u is a new index of {v}, so its term comes off the sum",
			By(
				distinct,
				termU,
				restTerms,
				rest,
				additive,
				finite_set.FiniteSing.At(v),
				set_basic.InSing.At(u, v),
				finite_sum.ModuleSumInsert.Read(additive).AsFact().At(single, u, f)))
	}),
})}

// IndicatorWeightedSum — weighting the terms of a finite sum by the indicator of a part K of its
// index set sums the terms over K alone: off K every weighted term is zero, and on K the weight is one.
var IndicatorWeightedSum = indicatorWeightedSumThm{family.Add(registry.ProofEntry{
	Name: "IndicatorWeightedSum",
	Key:  "prop_8fced380522ecdd4",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀L K:set(B). ∀f:(B → A).",
		Hypotheses: []string{
			"finite(L)",
			"K ⊆ L",
			"∀u:B. u ∈ L ⇒ f(u) ∈ R.carrier",
		},
		Conclusion: "module_sum(R.add, R.zero, L, λu:B. COND(u ∈ K, R.one, R.zero) * f(u)) = " +
			"module_sum(R.add, R.zero, K, f)",
	}, func(
		a *Argument,
		R CommRingFact[on.R],
		L, K *Expr[Set[B]],
		f *Arrow[B, A],
		finiteL, part, terms Fact,
	) {
		weighted := a.TermAs[Fun[B, A]]("λu:B. COND(u ∈ K, R.one, R.zero) * f(u)")
		additive := AddMonoidOn.Read(R)
		weightedTerms := a.Have(
			"every weighted term lies in the carrier",
			"∀u:B. u ∈ L ⇒ COND(u ∈ K, R.one, R.zero) * f(u) ∈ R.carrier",
			Derive(func(b *Argument) {
				u := b.FixAs[B]("u")
				inL := b.Assume()
				b.Show(
					"the weight is one or zero",
					By(
						inL,
						terms.At(u),
						OneIn.Read(R),
						ZeroIn.Read(R),
						MulIn.Read(R).AsFact().At(b.TermAs[A]("COND(u ∈ K, R.one, R.zero)"), f.Apply(u))))
			}))
		offK := a.Have(
			"off K the weighted terms vanish",
			"∀u:B. u ∈ L ∧ u ∉ K ⇒ COND(u ∈ K, R.one, R.zero) * f(u) = R.zero",
			Derive(func(b *Argument) {
				u := b.FixAs[B]("u")
				outside := b.Assume()
				b.Show(
					"the weight is zero",
					ByArith(R, outside, terms.At(u)))
			}))
		onK := a.Have(
			"on K the weight is one",
			"∀u:B. u ∈ K ⇒ COND(u ∈ K, R.one, R.zero) * f(u) = f(u)",
			Derive(func(b *Argument) {
				u := b.FixAs[B]("u")
				inside := b.Assume()
				inL := b.Have(
					"u lies in L",
					"u ∈ L",
					BySets(inside, part))
				b.Show(
					"the term is its own multiple by one",
					ByArith(R, inside, inL, terms.At(u)))
			}))
		a.Show(
			"discard the vanishing terms off K, then drop the unit weights on K",
			By(
				finiteL,
				part,
				weightedTerms,
				offK,
				onK,
				additive,
				finite_sum.ModuleSumSupport.Read(additive).AsFact().At(L, K, weighted),
				finite_sum.ModuleSumCongruence.At(a.TermAs[Op[A]]("R.add"), a.TermAs[A]("R.zero"), K, weighted, f)))
	}),
})}

// ConvolutionInterchange — in a commutative ring, the finite sum over u of c(u)
// times the finite sum over z of p(u, z)·a(z) is the finite sum over z of the
// convolution Σ_u c(u)·p(u, z), times a(z): distribute, swap the two finite sums,
// and factor a(z) back out.
var ConvolutionInterchange = convolutionInterchangeThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionInterchange",
	Key:  "prop_770afdeb02e3c79b",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I:set(D). ∀K:set(E). ∀c:(D → A). ∀p:(D → E → A). ∀a:(E → A).",
		Hypotheses: []string{
			"finite(I)",
			"finite(K)",
			"∀u:D. c(u) ∈ R.carrier",
			"∀u:D. ∀z:E. p(u, z) ∈ R.carrier",
			"∀z:E. a(z) ∈ R.carrier",
		},
		Conclusion: "module_sum(R.add, " +
			"    R.zero, " +
			"    I, " +
			"    λu:D. c(u) * module_sum(R.add, R.zero, K, λz:E. p(u, z) * a(z))) = " +
			"module_sum(R.add, R.zero, K, λz:E. module_sum(R.add, R.zero, I, λu:D. c(u) * p(u, z)) * a(z))",
	}, func(
		arg *Argument,
		R CommRingFact[on.R],
		I *Expr[Set[D]],
		K *Expr[Set[E]],
		c *Arrow[D, A],
		p *Arrow2[D, E, A],
		a *Arrow[E, A],
		finiteI, finiteK, cIn, pIn, aIn Fact,
	) {
		ringOps := arg.TermAs[RingOps[A]]("R")
		add := arg.TermAs[Op[A]]("R.add")
		zero := arg.TermAs[A]("R.zero")
		isRing := arg.Have(
			"R is a ring",
			"ring_on(R)",
			By(R, At(RingOn.Inst[A](), ringOps)))
		paIn := arg.Have(
			"each p(u, z)·a(z) lies in R",
			"∀u:D. ∀z:E. p(u, z) * a(z) ∈ R.carrier",
			By(R, pIn, aIn, At(MulIn.Inst[A](), ringOps)))
		cpaIn := arg.Have(
			"each c(u)·(p(u, z)·a(z)) lies in R",
			"∀u:D. ∀z:E. c(u) * (p(u, z) * a(z)) ∈ R.carrier",
			By(R, cIn, paIn, At(MulIn.Inst[A](), ringOps)))
		cpIn := arg.Have(
			"each c(u)·p(u, z) lies in R",
			"∀u:D. ∀z:E. c(u) * p(u, z) ∈ R.carrier",
			By(R, cIn, pIn, At(MulIn.Inst[A](), ringOps)))
		distributed := arg.Have(
			"c(u) distributes over the inner sum",
			"∀u:D. "+
				"    c(u) * module_sum(R.add, R.zero, K, λz:E. p(u, z) * a(z)) = "+
				"    module_sum(R.add, R.zero, K, λz:E. c(u) * (p(u, z) * a(z)))",
			Derive(func(b *Argument) {
				b.FixAs[D]("u")
				b.Show(
					"left distributivity over a finite sum",
					By(
						isRing,
						finiteK,
						cIn,
						paIn,
						At(
							ring.LeftDistribSumOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[E]()),
							ringOps,
							K,
							b.TermAs[A]("c(u)"),
							b.TermAs[Fun[E, A]]("λz:E. R.mul(p(u, z), a(z))"))))
			}))
		doubleSum := arg.Have(
			"so the left side is a double sum",
			"module_sum(R.add, R.zero, I, λu:D. c(u) * module_sum(R.add, R.zero, K, λz:E. p(u, z) * a(z))) = "+
				"module_sum(R.add, R.zero, I, λu:D. module_sum(R.add, R.zero, K, λz:E. c(u) * (p(u, z) * a(z))))",
			By(
				distributed,
				finite_sum.ModuleSumCongruence.At(
					add,
					zero,
					I,
					arg.TermAs[Fun[D, A]](
						"λu:D. R.mul(c(u), module_sum(R.add, R.zero, K, λz:E. R.mul(p(u, z), a(z))))"),
					arg.TermAs[Fun[D, A]](
						"λu:D. module_sum(R.add, R.zero, K, λz:E. R.mul(c(u), R.mul(p(u, z), a(z))))"))))
		swapped := arg.Have(
			"a finite double sum may be summed in either order",
			"module_sum(R.add, "+
				"    R.zero, "+
				"    I, "+
				"    λu:D. module_sum(R.add, R.zero, K, λz:E. c(u) * (p(u, z) * a(z)))) = "+
				"module_sum(R.add, R.zero, K, λz:E. module_sum(R.add, R.zero, I, λu:D. c(u) * (p(u, z) * a(z))))",
			By(
				finiteI,
				finiteK,
				cpaIn,
				At(
					finite_sum.ModuleSumSwap.Read(AddMonoidOn.Read(R)),
					I,
					K,
					arg.TermAs[Fun2[D, E, A]]("λu:D. λz:E. R.mul(c(u), R.mul(p(u, z), a(z)))"))))
		factored := arg.Have(
			"for each z, the inner sum regroups and a(z) factors out",
			"∀z:E. "+
				"    module_sum(R.add, R.zero, I, λu:D. c(u) * (p(u, z) * a(z))) = "+
				"    module_sum(R.add, R.zero, I, λu:D. c(u) * p(u, z)) * a(z)",
			Derive(func(b *Argument) {
				b.FixAs[E]("z")
				regroup := b.Have(
					"regroup each term",
					"∀u:D. c(u) * (p(u, z) * a(z)) = c(u) * p(u, z) * a(z)",
					By(isRing, cIn, pIn, aIn, At(ring.MulAssocOn.Inst[A](), ringOps)))
				regrouped := b.Have(
					"so the two sums over I agree",
					"module_sum(R.add, R.zero, I, λu:D. c(u) * (p(u, z) * a(z))) = "+
						"module_sum(R.add, R.zero, I, λu:D. c(u) * p(u, z) * a(z))",
					By(
						regroup,
						finite_sum.ModuleSumCongruence.At(
							add,
							zero,
							I,
							b.TermAs[Fun[D, A]]("λu:D. R.mul(c(u), R.mul(p(u, z), a(z)))"),
							b.TermAs[Fun[D, A]]("λu:D. R.mul(R.mul(c(u), p(u, z)), a(z))"))))
				b.Show(
					"right distributivity factors a(z) out",
					By(
						isRing,
						finiteI,
						aIn,
						cpIn,
						regrouped,
						At(
							ring.RightDistribSumOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[D]()),
							ringOps,
							I,
							b.TermAs[A]("a(z)"),
							b.TermAs[Fun[D, A]]("λu:D. R.mul(c(u), p(u, z))"))))
			}))
		outer := arg.Have(
			"so the swapped sum is the right side",
			"module_sum(R.add, "+
				"    R.zero, "+
				"    K, "+
				"    λz:E. module_sum(R.add, R.zero, I, λu:D. c(u) * (p(u, z) * a(z)))) = "+
				"module_sum(R.add, R.zero, K, λz:E. module_sum(R.add, R.zero, I, λu:D. c(u) * p(u, z)) * a(z))",
			By(
				factored,
				finite_sum.ModuleSumCongruence.At(
					add,
					zero,
					K,
					arg.TermAs[Fun[E, A]](
						"λz:E. module_sum(R.add, R.zero, I, λu:D. R.mul(c(u), R.mul(p(u, z), a(z))))"),
					arg.TermAs[Fun[E, A]](
						"λz:E. R.mul(module_sum(R.add, R.zero, I, λu:D. R.mul(c(u), p(u, z))), a(z))"))))
		arg.Show(
			"chain the three equations",
			By(doubleSum, swapped, outer))
	}),
})}

// ProductOfSumsOn — in a commutative ring a finite product of finite sums is the sum, over the
// selections h of an index h(s) ∈ X(s) at every site s of J, of the products of the selected terms:
// by induction on J, adjoining a site x splits each selection into its index at x and its restriction
// to the earlier sites, and the sum at x distributes over the product on the earlier sites.
var ProductOfSumsOn = productOfSumsOnThm{family.Add(registry.ProofEntry{
	Name: "ProductOfSumsOn",
	Key:  "prop_6b8022a4c53614ed",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀z:(B → D). ∀X:(B → set(D)). ∀F:(B → D → A).",
		Hypotheses: []string{
			"finite(J)",
			"∀s:B. s ∈ J ⇒ finite(X(s))",
			"∀s:B. ∀i:D. s ∈ J ∧ i ∈ X(s) ⇒ F(s, i) ∈ R.carrier",
		},
		Conclusion: "module_sum(R.mul, R.one, J, λs:B. module_sum(R.add, R.zero, X(s), F(s))) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    indexed_functions(J, z, X), " +
			"    λh:(B → D). module_sum(R.mul, R.one, J, λs:B. F(s, h(s))))",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λs:B. module_sum(R.add, R.zero, X(s), F(s))"},
			{Name: "selections", Text: "λP:set(B). indexed_functions(P, z, X)"},
			{Name: "selectionProduct", Text: "λP:set(B). λh:(B → D). " +
				"    module_sum(R.mul, R.one, P, λs:B. F(s, h(s)))"},
		},
	}, func(
		a *Argument,
		R CommRingFact[on.R],
		J *Expr[Set[B]],
		z *Arrow[B, D],
		X *Arrow[B, Set[D]],
		F *Arrow2[B, D, A],
		finiteJ, finiteIndexSets, entriesIn Fact,
	) {
		ringOps := a.TermAs[RingOps[A]]("R")
		add := a.TermAs[Op[A]]("R.add")
		zero := a.TermAs[A]("R.zero")
		mul := a.TermAs[Op[A]]("R.mul")
		one := a.TermAs[A]("R.one")
		factors := a.TermAs[Fun[B, A]]("«factors»")
		productsIn := a.Have(
			"the product of the terms a selection picks on a finite set of sites lies in the ring",
			Statement{
				Binders: "∀P:set(B). ∀g:(B → D).",
				Hypotheses: []string{
					"finite(P)",
					"∀s:B. ∀i:D. s ∈ P ∧ i ∈ X(s) ⇒ F(s, i) ∈ R.carrier",
					"g ∈ «selections»(P)",
				},
				Conclusion: "«selectionProduct»(P, g) ∈ R.carrier",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Set[B]]("P")
				g := b.FixAs[Fun[B, D]]("g")
				given := b.Conjuncts(
					b.Assume(),
					"P is finite",
					"the terms at the sites of P lie in the ring",
					"g picks an index of X(t) at every site t of P")
				finiteP, termsIn, picks := given[0], given[1], given[2]
				picked := b.Have(
					"each picked term lies in the ring",
					"∀t:B. t ∈ P ⇒ F(t, g(t)) ∈ R.carrier",
					Derive(func(c *Argument) {
						t := c.FixAs[B]("t")
						inP := c.Assume()
						c.Show(
							"g picks an index of X(t) at t",
							By(
								inP,
								picks,
								termsIn.At(t, c.TermAs[D]("g(t)")),
								indexed_functions.IndexedFunctionsCoordinate.At(P, z, X, t, g)))
					}))
				b.Show(
					"so does their finite product",
					By(
						finiteP,
						picked,
						finite_sum.ModuleSumIn.Read(MulMonoidOn.Read(R)).At(
							P, b.TermAs[Fun[B, A]]("λt:B. F(t, g(t))"))))
			}))
		a.Show(
			"induct on the finite set of sites, carrying the hypotheses on them",
			ByInduction(
				finite_set.FiniteInductFresh.Inst[B](),
				finiteJ,
				Generalizing(finiteIndexSets, entriesIn),
				Case(
					"on no sites both sides are one, the padding being the only selection",
					Derive(func(b *Argument) {
						b.Assume()
						none := b.TermAs[Set[B]]("∅⟨A:B⟩")
						onlyPadding := b.Have(
							"the padding is the only selection on no sites",
							"«selections»(∅⟨A:B⟩) = {z}",
							BySets(Normalized, indexed_functions.IndexedFunctionsDef.At(none, z, X)))
						paddingOnly := b.TermAs[Set[Fun[B, D]]]("{z}")
						b.Show(
							"the sum over the one selection is its empty product",
							Simp(Fwd(onlyPadding), Fwd(finite_sum.ModuleSumEmpty)),
							By(
								finite_sum.ModuleSumSingle.Read(AddMonoidOn.Read(R)).At(
									paddingOnly,
									z,
									b.TermAs[Fun[Fun[B, D], A]]("λh:(B → D). R.one")),
								OneIn.At(ringOps),
								set_basic.InInsert.At(b.TermAs[Set[Fun[B, D]]]("∅"), z, z),
								set_order.SubsetRefl.At(paddingOnly)))
					})),
				Case(
					"adjoin a site x outside a finite set P of earlier sites",
					Derive(func(b *Argument) {
						x := b.FixAs[B]("x")
						P := b.FixAs[Set[B]]("P")
						step := b.Conjuncts(
							b.Assume(),
							"the expansion holds on P under its hypotheses",
							"x is not in P",
							"P is finite")
						earlier, fresh, finiteP := step[0], step[1], step[2]
						given := b.Conjuncts(
							b.Assume(),
							"the index sets at the sites of insert(x, P) are finite",
							"the terms at those sites lie in the ring")
						finiteIndices, termsIn := given[0], given[1]
						finiteIndicesP := b.Have(
							"so are the index sets at the sites of P",
							"∀s:B. s ∈ P ⇒ finite(X(s))",
							BySets(finiteIndices))
						termsInP := b.Have(
							"and the terms at the sites of P lie in the ring",
							"∀s:B. ∀i:D. s ∈ P ∧ i ∈ X(s) ⇒ F(s, i) ∈ R.carrier",
							BySets(termsIn))
						termsAtX := b.Have(
							"as do the terms at x",
							"∀i:D. i ∈ X(x) ⇒ F(x, i) ∈ R.carrier",
							BySets(termsIn))
						factorsIn := b.Have(
							"each factor, a finite sum of ring elements, lies in the ring",
							"∀s:B. s ∈ insert(x, P) ⇒ «factors»(s) ∈ R.carrier",
							Derive(func(c *Argument) {
								c.FixAs[B]("s")
								site := c.Assume()
								c.Show(
									"its index set is finite and its terms lie in the ring",
									By(
										site,
										finiteIndices,
										termsIn,
										finite_sum.ModuleSumIn.Read(AddMonoidOn.Read(R)).At(
											c.TermAs[Set[D]]("X(s)"),
											c.TermAs[Fun[D, A]]("F(s)"))))
							}))
						earlierSelections := b.TermAs[Set[Fun[B, D]]]("«selections»(P)")
						earlierProduct := b.TermAs[A]("module_sum(R.mul, R.one, P, «factors»)")
						earlierProductIn := b.Have(
							"the product of the factors over P lies in the ring",
							"module_sum(R.mul, R.one, P, «factors») ∈ R.carrier",
							BySets(factorsIn, finiteP, finite_sum.ModuleSumIn.Read(MulMonoidOn.Read(R)).At(P, factors)))
						finiteSelections := b.Have(
							"there are finitely many selections on P",
							"finite(«selections»(P))",
							By(finiteIndicesP, finiteP, indexed_functions.IndexedFunctionsFinite.At(P, z, X)))
						adjoined := b.Have(
							"adjoining x keeps the sites finite",
							"finite(insert(x, P))",
							By(finiteP, finite_set.FiniteInsert))
						factorAtX := b.Have(
							"the product over the larger set is the factor at x times the product over P",
							"module_sum(R.mul, R.one, insert(x, P), «factors») = "+
								"«factors»(x) * module_sum(R.mul, R.one, P, «factors»)",
							BySets(
								finiteP,
								fresh,
								factorsIn,
								finite_sum.ModuleSumInsert.Read(MulMonoidOn.Read(R)).At(P, x, factors)))
						distributed := b.Have(
							"and the factor at x distributes over the product over P",
							"module_sum(R.mul, R.one, insert(x, P), «factors») = "+
								"module_sum(R.add, R.zero, X(x), λi:D. F(x, i) * module_sum(R.mul, R.one, P, «factors»))",
							BySets(
								factorAtX,
								termsAtX,
								finiteIndices.At(x),
								earlierProductIn,
								At(
									ring.RightDistribSumOn.Read(RingOn.Read(R)),
									b.TermAs[Set[D]]("X(x)"),
									earlierProduct,
									b.TermAs[Fun[D, A]]("λi:D. F(x, i)"))))
						split := b.Have(
							"split each selection on the larger set into its index at x and its restriction to P",
							"module_sum(R.add, R.zero, «selections»(insert(x, P)), «selectionProduct»(insert(x, P))) = "+
								"module_sum(R.add, "+
								"    R.zero, "+
								"    X(x), "+
								"    λi:D. "+
								"        module_sum(R.add, "+
								"            R.zero, "+
								"            «selections»(P), "+
								"            λg:(B → D). «selectionProduct»(insert(x, P), λs:B. COND(s = x, i, g(s)))))",
							By(
								finiteP,
								fresh,
								finiteIndices,
								adjoined,
								termsIn,
								productsIn.At(b.TermAs[Set[B]]("insert(x, P)")),
								finite_sum.ModuleSumIndexedFunctionsInsert.Read(AddMonoidOn.Read(R)).At(
									P,
									x,
									z,
									X,
									b.TermAs[Fun[Fun[B, D], A]]("«selectionProduct»(insert(x, P))"))))
						extended := b.Have(
							"a selection on P extended by the index i at x multiplies its product by F(x, i)",
							Statement{
								Binders: "∀i:D. ∀g:(B → D).",
								Hypotheses: []string{
									"i ∈ X(x)",
									"g ∈ «selections»(P)",
								},
								Conclusion: "«selectionProduct»(insert(x, P), λs:B. COND(s = x, i, g(s))) = " +
									"F(x, i) * «selectionProduct»(P, g)",
							},
							Derive(func(c *Argument) {
								i := c.FixAs[D]("i")
								g := c.FixAs[Fun[B, D]]("g")
								given := c.Conjuncts(
									c.Assume(),
									"i is an index of X(x)",
									"g is a selection on P")
								index, selection := given[0], given[1]
								unchanged := c.Have(
									"on P the extended selection agrees with g, since x is not in P",
									"∀t:B. t ∈ P ⇒ F(t, COND(t = x, i, g(t))) = F(t, g(t))",
									Derive(func(d *Argument) {
										d.FixAs[B]("t")
										inP := d.Assume()
										d.Show(
											"t lies in P, so it is not x",
											By(inP, fresh))
									}))
								unchangedProduct := c.Have(
									"so its product over P is that of g",
									"«selectionProduct»(P, λt:B. COND(t = x, i, g(t))) = «selectionProduct»(P, g)",
									By(
										unchanged,
										finite_sum.ModuleSumCongruence.At(
											mul,
											one,
											P,
											c.TermAs[Fun[B, A]]("λt:B. F(t, COND(t = x, i, g(t)))"),
											c.TermAs[Fun[B, A]]("λt:B. F(t, g(t))"))))
								extendedIn := c.Have(
									"its terms on P lie in the ring",
									"∀t:B. t ∈ P ⇒ F(t, COND(t = x, i, g(t))) ∈ R.carrier",
									Derive(func(d *Argument) {
										t := d.FixAs[B]("t")
										inP := d.Assume()
										d.Show(
											"they are the terms g picks",
											By(
												inP,
												selection,
												unchanged.At(t),
												termsInP.At(t, d.TermAs[D]("g(t)")),
												indexed_functions.IndexedFunctionsCoordinate.At(P, z, X, t, g)))
									}))
								atX := c.Have(
									"at x the extended selection takes the index i",
									"F(x, COND(x = x, i, g(x))) = F(x, i)",
									TrivialNormalized())
								c.Show(
									"split off the term at x",
									By(
										termsAtX.At(i),
										index,
										finiteP,
										fresh,
										extendedIn,
										atX,
										unchangedProduct,
										finite_sum.ModuleSumInsert.Read(MulMonoidOn.Read(R)).At(
											P,
											x,
											c.TermAs[Fun[B, A]]("λt:B. F(t, COND(t = x, i, g(t)))"))))
							}))
						fixedIndex := b.Have(
							"for a fixed index v at x the selections on P sum to F(x, v) times the product over P",
							Statement{
								Binders: "∀v:D.",
								Hypotheses: []string{
									"v ∈ X(x)",
								},
								Conclusion: "module_sum(R.add, " +
									"    R.zero, " +
									"    «selections»(P), " +
									"    λg:(B → D). «selectionProduct»(insert(x, P), λs:B. COND(s = x, v, g(s)))) = " +
									"F(x, v) * module_sum(R.mul, R.one, P, «factors»)",
							},
							Derive(func(c *Argument) {
								v := c.FixAs[D]("v")
								index := c.Assume()
								termwise := c.Have(
									"each extended product is F(x, v) times the product of g",
									"module_sum(R.add, "+
										"    R.zero, "+
										"    «selections»(P), "+
										"    λg:(B → D). «selectionProduct»(insert(x, P), λs:B. COND(s = x, v, g(s)))) = "+
										"module_sum(R.add, R.zero, «selections»(P), λg:(B → D). F(x, v) * «selectionProduct»(P, g))",
									By(
										extended.At(v),
										index,
										finite_sum.ModuleSumCongruence.At(
											add,
											zero,
											earlierSelections,
											c.TermAs[Fun[Fun[B, D], A]](
												"λg:(B → D). «selectionProduct»(insert(x, P), λs:B. COND(s = x, v, g(s)))"),
											c.TermAs[Fun[Fun[B, D], A]]("λg:(B → D). F(x, v) * «selectionProduct»(P, g)"))))
								c.Show(
									"factor F(x, v) out and read the sum by the expansion on P",
									By(
										index,
										termsAtX.At(v),
										finiteP,
										finiteIndicesP,
										termsInP,
										productsIn.At(P),
										finiteSelections,
										earlier,
										termwise,
										At(
											ring.LeftDistribSumOn.Read(RingOn.Read(R)),
											earlierSelections,
											c.TermAs[A]("F(x, v)"),
											c.TermAs[Fun[Fun[B, D], A]]("«selectionProduct»(P)"))))
							}))
						b.Show(
							"the two expansions agree index by index at x",
							By(
								fixedIndex,
								distributed,
								split,
								finite_sum.ModuleSumCongruence.At(
									add,
									zero,
									b.TermAs[Set[D]]("X(x)"),
									b.TermAs[Fun[D, A]](
										"λv:D. "+
											"    module_sum(R.add, "+
											"        R.zero, "+
											"        «selections»(P), "+
											"        λg:(B → D). «selectionProduct»(insert(x, P), λs:B. COND(s = x, v, g(s))))"),
									b.TermAs[Fun[D, A]]("λv:D. F(x, v) * module_sum(R.mul, R.one, P, «factors»)"))))
					}))))
	}),
})}

// SitewiseDeltaProduct — for two words y and z, indexed by B, that agree off a
// finite set J of sites, the product over J of the deltas of their letters is the
// delta of the two words: one when they agree everywhere, and zero once a factor
// is zero.
var SitewiseDeltaProduct = sitewiseDeltaProductThm{family.Add(registry.ProofEntry{
	Name: "SitewiseDeltaProduct",
	Key:  "prop_366e4653357ce8a1",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀y z:(B → num → num).",
		Hypotheses: []string{
			"finite(J)",
			"∀s:B. s ∉ J ⇒ y(s) = z(s)",
		},
		Conclusion: "module_sum(R.mul, R.one, J, λs:B. COND(y(s) = z(s), R.one, R.zero)) = " +
			"COND(y = z, R.one, R.zero)",
	}, func(
		a *Argument,
		R CommRingFact[on.R],
		J *Expr[Set[B]],
		y, z *Arrow2[B, Nat, Nat],
		finiteJ, agreeOff Fact,
	) {
		ringOps := a.TermAs[RingOps[A]]("R")
		deltas := a.TermAs[Fun[B, A]]("λs:B. COND(y(s) = z(s), R.one, R.zero)")
		a.Cases(a.TermAs[Bool]("y = z"))
		a.When(
			"if the words are equal, every factor is one",
			func(b *Argument, same Fact) {
				b.Show(
					"a product of ones is one",
					By(same, finiteJ, At(finite_sum.ModuleSumIdentity.Read(MulMonoidOn.Read(R)), J, deltas)))
			})
		a.Otherwise(
			"if they differ, they differ at a site of J, whose factor is zero",
			func(b *Argument, differ Fact) {
				s, differAt := b.ObtainAs[B](
					"they differ at a site s of J",
					"∃s:B. s ∈ J ∧ y(s) ≠ z(s)",
					By(differ, agreeOff),
					Named("s"))
				inR := b.Have(
					"each factor is one or zero, which lie in R",
					"∀s:B. COND(y(s) = z(s), R.one, R.zero) ∈ R.carrier",
					By(R, At(OneIn.Inst[A](), ringOps), At(ZeroIn.Inst[A](), ringOps)))
				b.Show(
					"a product with a zero factor is zero",
					By(
						Normalized,
						finiteJ,
						differ,
						differAt,
						inR,
						At(
							finite_sum.ModuleSumAbsorbing.Read(MulMonoidOn.Read(R)),
							J,
							s,
							b.TermAs[A]("R.zero"),
							deltas),
						At(MulLeftZeroOn.Inst[A](), ringOps)))
			})
	}),
})}

// IndicatorProduct — in a commutative ring the product of the indicators of two conditions is the
// indicator of their conjunction: each indicator is one or zero as its condition holds or fails.
var IndicatorProduct = indicatorProductThm{family.Add(registry.ProofEntry{
	Name: "IndicatorProduct",
	Key:  "prop_be56f2a711ae751b",
	Build: family.Theorem("∀R:comm_ring_on(A). ∀p q:bool. "+
		"    COND(p, R.one, R.zero) * COND(q, R.one, R.zero) = COND(p ∧ q, R.one, R.zero)",
		func(a *Argument, R CommRingFact[on.R], p, q *Expr[Bool]) {
			a.Cases(p)
			a.When(
				"p holds, so the first indicator is one",
				func(b *Argument) {
					b.Cases(q)
					b.When(
						"q holds too: one times one is one",
						TrivialSimplify(),
						ByArith(Normalized, R))
					b.Otherwise(
						"q fails: one times zero is zero",
						TrivialSimplify(),
						ByArith(Normalized, R))
				})
			a.Otherwise(
				"p fails, so the first indicator is zero",
				func(b *Argument) {
					b.Cases(q)
					b.When(
						"zero times one is zero",
						TrivialSimplify(),
						ByArith(Normalized, R))
					b.Otherwise(
						"zero times zero is zero",
						TrivialSimplify(),
						ByArith(Normalized, R))
				})
		}),
})}

// IndicatorSumAtMostOne — in a commutative ring, summing the indicator of a condition over a finite
// set on which it holds at most once gives the indicator that it holds somewhere there: the one term
// where it holds is one, and every other term is zero.
var IndicatorSumAtMostOne = indicatorSumAtMostOneThm{family.Add(registry.ProofEntry{
	Name: "IndicatorSumAtMostOne",
	Key:  "prop_ab03a0a7f9ffa616",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀K:set(B). ∀P:(B → bool).",
		Hypotheses: []string{
			"finite(K)",
			"∀x y:B. x ∈ K ∧ y ∈ K ∧ P(x) ∧ P(y) ⇒ x = y",
		},
		Conclusion: "module_sum(R.add, R.zero, K, λk:B. COND(P(k), R.one, R.zero)) = " +
			"COND(∃k:B. k ∈ K ∧ P(k), R.one, R.zero)",
	}, func(
		a *Argument,
		R CommRingFact[on.R],
		K *Expr[Set[B]],
		P *Expr[Set[B]],
		finiteK, atMostOnce Fact,
	) {
		additive := AddMonoidOn.Read(R)
		indicator := a.TermAs[Fun[B, A]]("λk:B. COND(P(k), R.one, R.zero)")
		a.Cases(a.TermAs[Bool]("∃k:B. k ∈ K ∧ P(k)"))
		a.When(
			"P holds at some k of K, and only there",
			func(b *Argument, somewhere Fact) {
				b.Do(TrivialSimplify())
				k, atK := b.UnpackAs[B](somewhere, "k")
				b.Show(
					"the sum is its one term at k, which is one",
					By(
						OneIn.Read(R),
						ZeroIn.Read(R),
						finiteK,
						atMostOnce,
						atK,
						finite_sum.ModuleSumAtOneIndex.Read(additive).AsFact().At(K, k, indicator)))
			})
		a.Otherwise(
			"P holds nowhere in K, so every term is zero",
			func(b *Argument, nowhere Fact) {
				never := b.Have(
					"the condition is false",
					"(∃k:B. k ∈ K ∧ P(k)) ⇔ ⊥",
					By(nowhere))
				b.Show(
					"a sum of zeros is zero",
					never.Rw(),
					By(finiteK, never, finite_sum.ModuleSumIdentity.Read(additive).AsFact().At(K, indicator)))
			})
	}),
})}
