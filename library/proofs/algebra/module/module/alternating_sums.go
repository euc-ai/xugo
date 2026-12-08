// alternating_sums.go — alternating sums in a module: terms weighted by the
// alternating signs of the ring. The alternating sum of two values vanishes
// exactly when the two agree; a vanishing alternating sum gives its first
// term as the alternating sum of the others read one index down, which is
// how a contraction of a coface complex telescopes.

package module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// AlternatingPairSumZero — in a module, v(0) − v(1), the alternating sum
// over the indices 0 and 1, is zero exactly when v(0) and v(1) agree.
var AlternatingPairSumZero = alternatingPairSumZeroThm{family.Add(registry.ProofEntry{
	Name: "AlternatingPairSumZero",
	Key:  "prop_d40fd7326653924e",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(B). ∀N:module_ops(B,D). ∀v:(num→D).",
		Hypotheses: []string{"module_on(R,N)", "v(0)∈N.carrier", "v(1)∈N.carrier"},
		Conclusion: "module_sum(N.add,N.zero,0 .. 1,«summands»)=N.zero ⇔ v(0)=v(1)",
		Abbrev: Abbrev{
			{Name: "summands", Text: "λj:num. N.smul(alternating_sign(R.one,R.neg,j),v(j))"},
		},
	}, func(b *Argument, R *Expr[RingOps[B]], N *Expr[ModuleOps[B, D]], v *Arrow[Nat, D], given Fact) {
		h := b.Conjuncts(
			given,
			"the module",
			"the first value",
			"the second value")
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		u, w := b.TermAs[D]("v(0)"), b.TermAs[D]("v(1)")
		summands := b.TermAs[Fun[Nat, D]]("«summands»")
		singleton := b.TermAs[Set[Nat]]("{0}")
		indices := b.Have(
			"the indices at most one are zero and one",
			"∀j:num. j≤1 ⇔ j=0 ∨ j=1",
			ByArith())
		nonnegative := b.Have(
			"the indices are all nonnegative",
			"∀j:num. 0≤j",
			ByArith())
		rangeEq := b.Have(
			"the alternating sum has precisely the two indices",
			"0 .. 1={1,0}",
			BySets(indices, nonnegative))
		signs := b.Have(
			"the signs are one and minus one",
			"alternating_sign(R.one,R.neg,0)=R.one ∧ alternating_sign(R.one,R.neg,1)=R.neg(R.one)",
			Simp(Fwd(nat_arith.OneIsSucZero), Fwd(group.AlternatingSignDef)),
			Basic())
		values := b.Have(
			"the signed values are the first value and the negative of the second",
			"«summands»(0)=v(0) ∧ «summands»(1)=N.neg(v(1))",
			By(given, signs, SmulOne.Read(h[0]).AsFact().At(u), NegOneSmul.Read(h[0]).AsFact().At(w)))
		in := b.Have(
			"both signed values belong to the carrier",
			"«summands»(0)∈N.carrier ∧ «summands»(1)∈N.carrier",
			By(given, values, group.InvIn.Read(AddGroupOn.Read(h[0])).AsFact().At(w)))
		monoid := AddMonoidOn.Read(h[0])
		single := b.Have(
			"the sum at zero alone is the first value",
			"module_sum(N.add,N.zero,{0},«summands»)=v(0)",
			By(
				in,
				values,
				At(finite_sum.ModuleSumSingle.Read(monoid), singleton, zero, summands),
				set_basic.InSing.At(zero, zero),
				set_order.SubsetRefl.At(singleton)))
		total := b.Have(
			"the alternating sum is the difference of the two values",
			"module_sum(N.add,N.zero,{1,0},«summands»)=N.add(N.neg(v(1)),v(0))",
			BySets(
				in,
				values,
				single,
				At(finite_sum.ModuleSumInsert.Read(monoid), singleton, one, summands),
				finite_set.FiniteSing.At(zero),
				set_basic.InSing,
				nat_arith.OneNotZero))
		b.Show(
			"the difference vanishes exactly when its two values agree",
			By(given, rangeEq, total, group.InvMulEqOneOn.Read(AddGroupOn.Read(h[0])).AsFact().At(w, u)))
	}),
})}

// AlternatingSumFirstTerm — when the alternating sum of F over 0 .. n + 1
// vanishes, its first term F(0) is the alternating sum over 0 .. n of the
// remaining terms read one index down, G(j) = F(j + 1): the sum is F(0)
// minus the alternating sum of the shifted terms (ModuleSumAlternatingFirst),
// and the shifted terms are those of G.
var AlternatingSumFirstTerm = alternatingSumFirstTermThm{family.Add(registry.ProofEntry{
	Name: "AlternatingSumFirstTerm",
	Key:  "prop_ad3b9ee803d9d640",
	Build: ModuleOn.Law(Statement{
		Binders: "∀n:num. ∀F G:(num → B).",
		Hypotheses: []string{
			"∀j:num. j ≤ n + 1 ⇒ F(j) ∈ M.carrier",
			"∀j:num. j ≤ n ⇒ F(j + 1) = G(j)",
			"module_sum(M.add, M.zero, 0 .. n + 1, «signed F») = M.zero",
		},
		Conclusion: "module_sum(M.add, M.zero, 0 .. n, «signed G») = F(0)",
		Abbrev: Abbrev{
			{Name: "signed F", Text: "λj:num. alternating_sign(j) • F(j)"},
			{Name: "signed G", Text: "λj:num. alternating_sign(j) • G(j)"},
		},
	},
		func(
			a *Argument,
			module ModuleFact[on.R, on.M],
			n *Expr[Nat],
			F, G *Arrow[Nat, B],
			terms, shifted, vanishing Fact,
		) {
			signs := comm_ring.AlternatingSignIn.Read(RingOn.Read(module))
			zero := a.TermAs[Nat]("0")
			lower := a.TermAs[Set[Nat]]("0 .. n")
			down := a.TermAs[Fun[Nat, B]]("λi:num. alternating_sign(i) • F(i + 1)")
			T := a.TermAs[B]("module_sum(M.add, M.zero, 0 .. n, «signed G»)")
			agree := a.Have(
				"read one index down, the signed terms of F are those of G, and lie in M",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ 0 .. n",
					},
					Conclusion: "alternating_sign(i) • F(i + 1) = alternating_sign(i) • G(i) ∧ " +
						"alternating_sign(i) • F(i + 1) ∈ M.carrier",
				},
				Simp(Fwd(num_segment.MembershipFromZero)),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inside := b.Assume()
					bound := b.Have(
						"the index one up is in range",
						"i + 1 ≤ n + 1",
						ByArith(inside))
					b.Show(
						"a term of F one index up is the term of G, a scalar multiple of a vector of M",
						By(inside, bound, shifted.At(i), terms.At(b.TermAs[Nat]("i + 1")), signs, SmulIn.Read(module)))
				}))
			sum := a.Have(
				"so the alternating sum of the shifted terms is that of G, which lies in M",
				"module_sum(M.add, M.zero, 0 .. n, λi:num. alternating_sign(i) • F(i + 1)) = "+
					"module_sum(M.add, M.zero, 0 .. n, «signed G») ∧ "+
					"module_sum(M.add, M.zero, 0 .. n, «signed G») ∈ M.carrier",
				By(
					agree,
					num_segment.Finite.At(zero, n),
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Fun2[B, B, B]]("M.add"),
						a.TermAs[B]("M.zero"),
						lower,
						down,
						a.TermAs[Fun[Nat, B]]("«signed G»")),
					ModuleSumIn.Read(module).AsFact().At(lower, down)))
			start := a.Have(
				"F(0) lies in M",
				"F(0) ∈ M.carrier",
				ByArith(terms))
			cancel := a.Have(
				"F(0) minus the alternating sum of G vanishes",
				"F(0) + -module_sum(M.add, M.zero, 0 .. n, «signed G») = M.zero",
				By(vanishing, sum, terms, ModuleSumAlternatingFirst.Read(module).At(n, F)))
			additive := AddGroupOn.Read(module)
			negIn := a.Have(
				"minus the alternating sum of G lies in M",
				"-module_sum(M.add, M.zero, 0 .. n, «signed G») ∈ M.carrier",
				By(sum, group.InvIn.Read(additive).AsFact().At(T)))
			a.Show(
				"a zero difference is an equation",
				By(
					start,
					sum,
					negIn,
					cancel,
					AddComm.Read(module).AsFact().At(
						F.Apply(zero), a.TermAs[B]("-module_sum(M.add, M.zero, 0 .. n, «signed G»)")),
					group.InvMulEqOneOn.Read(additive).AsFact().At(T, F.Apply(zero))))
		}),
})}

// ModuleSumAlternatingFirst — an alternating sum over 0 .. k + 1 is its
// first term minus the alternating sum of the shifted terms over 0 .. k:
// Σᵢ (−1)ⁱ g(i) = g(0) − Σᵢ (−1)ⁱ g(i + 1), since the sign at 0 is one and
// each later sign negates the one before.
var ModuleSumAlternatingFirst = moduleSumAlternatingFirstThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumAlternatingFirst",
	Key:  "prop_6091556de5141d53",
	Build: ModuleOn.Law(Statement{
		Binders: "∀k:num. ∀g:(num → B).",
		Hypotheses: []string{
			"∀i:num. i ≤ k + 1 ⇒ g(i) ∈ M.carrier",
		},
		Conclusion: "module_sum(M.add, M.zero, 0 .. k + 1, λi:num. alternating_sign(i) • g(i)) = " +
			"g(0) + -module_sum(M.add, M.zero, 0 .. k, λi:num. alternating_sign(i) • g(i + 1))",
	},
		func(a *Argument, module ModuleFact[on.R, on.M], k *Expr[Nat], g *Arrow[Nat, B], terms Fact) {
			signs := comm_ring.AlternatingSignIn.Read(RingOn.Read(module))
			zero := a.TermAs[Nat]("0")
			signed := a.Have(
				"the signed terms lie in M",
				"∀j:num. j ≤ k + 1 ⇒ alternating_sign(j) • g(j) ∈ M.carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Show(
						"a scalar multiple of a vector",
						By(b.Assume(), terms.At(j), signs, SmulIn.Read(module)))
				}))
			shifted := a.Have(
				"and so do the shifted terms over 0 .. k",
				"∀i:num. i ∈ 0 .. k ⇒ alternating_sign(i) • g(i + 1) ∈ M.carrier",
				Simp(Fwd(num_segment.MembershipFromZero)),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					bound := b.Have(
						"the shifted index is in range",
						"i + 1 ≤ k + 1",
						ByArith(b.Assume()))
					b.Show(
						"a scalar multiple of a vector",
						By(bound, terms.At(b.TermAs[Nat]("i + 1")), signs, SmulIn.Read(module)))
				}))
			negated := a.Have(
				"each later sign negates the one before",
				"∀i:num. i ∈ 0 .. k ⇒ alternating_sign(i + 1) • g(i + 1) = -(alternating_sign(i) • g(i + 1))",
				Simp(Fwd(num_segment.MembershipFromZero)),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					bound := b.Have(
						"the shifted index is in range",
						"i + 1 ≤ k + 1",
						ByArith(b.Assume()))
					sign := b.Have(
						"the sign at i + 1 is the negative of the sign at i",
						"alternating_sign(i + 1) = -alternating_sign(i)",
						Simp(Rev(nat_arith.Add1), Fwd(group.AlternatingSignDef)),
						Basic())
					b.Show(
						"scaling by a negated scalar negates",
						By(
							sign,
							bound,
							terms.At(b.TermAs[Nat]("i + 1")),
							signs,
							NegSmul.Read(module).AsFact().At(b.TermAs[A]("alternating_sign(i)"), b.TermAs[B]("g(i + 1)"))))
				}))
			start := a.Have(
				"g(0) lies in M",
				"g(0) ∈ M.carrier",
				ByArith(terms))
			first := a.Have(
				"the first sign is one",
				"alternating_sign(0) • g(0) = g(0)",
				Simp(Fwd(group.AlternatingSignDef)),
				By(start, SmulOne.Read(module)))
			a.Show(
				"split off the first term and negate the rest",
				CalcEq(
					Leg(
						a.TermAs[B]("alternating_sign(0) • g(0) + "+
							"module_sum(M.add, M.zero, 0 .. k, λi:num. alternating_sign(i + 1) • g(i + 1))"),
						"the first term of the segment",
						By(
							signed,
							finite_sum.ModuleSumSegmentFirst.Read(AddMonoidOn.Read(module)).At(
								k, a.TermAs[Fun[Nat, B]]("λj:num. alternating_sign(j) • g(j)")))),
					Leg(
						a.TermAs[B]("g(0) + module_sum(M.add, M.zero, 0 .. k, λi:num. -(alternating_sign(i) • g(i + 1)))"),
						"the first sign is one and the later ones negate",
						By(
							first,
							negated,
							finite_sum.ModuleSumCongruence.At(
								a.TermAs[Op[B]]("M.add"), a.TermAs[B]("M.zero"), a.TermAs[Set[Nat]]("0 .. k"),
								a.TermAs[Fun[Nat, B]]("λi:num. alternating_sign(i + 1) • g(i + 1)"),
								a.TermAs[Fun[Nat, B]]("λi:num. -(alternating_sign(i) • g(i + 1))")))),
					FinalLeg(
						"the sum of the negatives is the negative of the sum",
						By(
							shifted,
							num_segment.Finite.At(zero, k),
							finite_sum.ModuleSumNeg.Read(AddAbelianGroupOn.Read(module)).At(
								a.TermAs[Set[Nat]]("0 .. k"), a.TermAs[Fun[Nat, B]]("λi:num. alternating_sign(i) • g(i + 1)")))),
				))
		}),
})}
