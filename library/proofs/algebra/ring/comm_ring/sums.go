// sums.go — finite sums in a commutative ring on a set: the finite sum
// of the ring's additive monoid (finite_sum) read at the ring, the
// numeral of a sum and the geometric sum, and the binomial theorem and
// in prime characteristic p the additivity of the p-th power, each the
// ring's law for two members that commute.

package comm_ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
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
