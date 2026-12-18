package valuation_order

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// UniqueExtremeOrderNonzero — a unique term of least order determines
// the order of a finite sum: the other terms are zero or of greater order,
// so their sum is too, and it cannot cancel the distinguished term.
var UniqueExtremeOrderNonzero = uniqueExtremeOrderNonzeroThm{family.Add(registry.ProofEntry{
	Name: "UniqueExtremeOrderNonzero",
	Key:  "prop_df073a587ee68c38",
	Reading: "The conclusion reads v only at the nonzero sum and the nonzero term. Over a " +
		"ring with zero divisors the product law does constrain v(0); nothing here depends on it.",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀v:(A → int). ∀E:set(B). ∀f:(B → A). ∀i:B.",
		Hypotheses: []string{
			"valuation_order(R, v)",
			"finite(E)",
			"i ∈ E",
			"∀j:B. j ∈ E ⇒ f(j) ∈ R.carrier",
			"f(i) ≠ R.zero",
			"∀j:B. j ∈ E ∧ j ≠ i ∧ f(j) ≠ R.zero ⇒ v(f(i)) < v(f(j))",
		},
		Conclusion: "module_sum(R.add, R.zero, E, f) ≠ R.zero ∧ " +
			"v(module_sum(R.add, R.zero, E, f)) = v(f(i))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		v *Arrow[A, Int],
		E *Expr[Set[B]],
		f *Arrow[B, A],
		i *Expr[B],
		valuation, finite, distinguishedIn, values, distinguishedNonzero, uniqueOrder Fact,
	) {
		additive := comm_ring.AddMonoidOn.Read(R)
		restIndices := a.TermAs[Set[B]]("delete(E, i)")
		rest, restDef := a.LetAs[A]("rest", "module_sum(R.add, R.zero, delete(E, i), f)")
		restTerms := a.Have(
			"Every other term is zero or of order above v(f(i))",
			"∀j:B. j ∈ delete(E, i) ⇒ f(j) ∈ R.carrier ∧ (f(j) = R.zero ∨ v(f(i)) + &1 ≤ &1 * v(f(j)))",
			Derive(func(b *Argument) {
				j := b.FixAs[B]("j")
				inRest := b.Assume()
				b.Show(
					"j is another index of E",
					ByArith(inRest, set_basic.InDelete.At(E, j, i), values.At(j), uniqueOrder.At(j)))
			}))
		restSum := a.Have(
			"The rest of the sum is zero or of order at least v(f(i)) + 1",
			"rest = R.zero ∨ v(f(i)) + &1 ≤ &1 * v(rest)",
			By(
				Normalized,
				R,
				restDef,
				valuation,
				finite,
				restTerms,
				finite_set.FiniteDeleteImp.At(E, i),
				SumOrderBound.At(
					a.TermAs[RingOps[A]]("R"), v, a.TermAs[Nat]("1"), a.TermAs[Int]("v(f(i)) + &1"), f, restIndices)))
		restBound := a.Have(
			"The rest of the sum is zero or of greater order",
			"rest = R.zero ∨ v(f(i)) < v(rest)",
			ByArith(restSum))
		peel := a.Have(
			"The whole sum is the distinguished term plus the rest",
			"module_sum(R.add, R.zero, E, f) = f(i) + rest",
			By(
				Normalized,
				restDef,
				finite,
				distinguishedIn,
				values,
				finite_sum.ModuleSumDelete.Read(additive).At(E, i, f)))
		restIn := a.Have(
			"The rest lies in the ring carrier",
			"rest ∈ R.carrier",
			By(
				finite,
				values,
				restDef,
				finite_sum.ModuleSumIn.Read(additive).At(restIndices, f),
				finite_set.FiniteDeleteImp.At(E, i),
				set_basic.InDelete))
		nonzeroRest := a.Assuming(
			a.TermAs[Bool]("rest ≠ R.zero"),
			"A zero rest leaves the distinguished term unchanged",
			Given(func(b *Argument, zeroRest Fact) {
				b.Show(
					"The whole sum has the distinguished term's value and order",
					By(
						Normalized,
						comm_monoid.RightIdentityOn.Read(additive),
						distinguishedNonzero,
						values.At(i),
						zeroRest,
						peel,
						distinguishedIn))
			}))
		laws := a.Unfolded(valuation, ValuationOrderDef)
		a.Show(
			"Unequal orders prevent cancellation and select the distinguished order",
			ByArith(
				nonzeroRest,
				distinguishedNonzero,
				laws.At(f.Apply(i), rest),
				values.At(i),
				peel,
				restIn,
				distinguishedIn,
				restBound))
	}),
})}

// InverseOrder — under a valuation on a field, one has order zero and the
// inverse of a nonzero element has the opposite order: one is its own square,
// so its order is twice itself, and x⁻¹·x = 1 adds the orders of x⁻¹ and x to
// that of one.
var InverseOrder = inverseOrderThm{family.Add(registry.ProofEntry{
	Name: "InverseOrder",
	Key:  "prop_955f7ade3e90d334",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀v:(A → int).",
		Hypotheses: []string{"valuation_order(field_ring(L), v)"},
		Conclusion: "v(L.one) = &0 ∧ (∀x:A. x ∈ L.carrier ∧ x ≠ L.zero ⇒ v(L.inv(x)) = -v(x))",
	}, func(a *Argument, L field.FieldFact[on.L], v *Arrow[A, Int], valuation Fact) {
		ring := field.RingOn.Read(L)
		laws := a.Unfolded(valuation, ValuationOrderDef)
		one := a.MemberOf[on.L](a.TermAs[A]("L.one"), comm_ring.OneIn.Read(ring))
		oneOrder := a.Have(
			"one has order zero, being nonzero and its own square",
			"v(L.one) = &0",
			ByArith(
				laws.At(one, one),
				field.OneNotZeroOn.Read(L),
				one,
				comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring))))
		inverses := a.Have(
			"an inverse has the opposite order",
			"∀x:A. x ∈ L.carrier ∧ x ≠ L.zero ⇒ v(L.inv(x)) = -v(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in L",
					"x is not zero")
				xm := b.MemberOf[on.L](x, given[0])
				inverse := field.InvIn.Read(L).At(xm)
				b.Show(
					"the orders of x⁻¹ and x add to that of x⁻¹·x = 1, which is zero",
					ByArith(
						oneOrder,
						given[1],
						inverse,
						xm,
						field.InvEqZeroOn.Read(L).At(xm),
						field.MulLeftInverseOn.Read(L).At(xm),
						laws.At(inverse, xm)))
			}))
		a.Show(
			"one has order zero, and an inverse the opposite order",
			By(oneOrder, inverses))
	}),
})}

// PowerOrder — a nonzero element of a field has nonzero powers, and the order of
// a power is the exponent times the order of the element: induction on the
// exponent, one being of order zero since it is its own square, and each new
// factor adding the order of the element.
var PowerOrder = powerOrderThm{family.Add(registry.ProofEntry{
	Name: "PowerOrder",
	Key:  "prop_4875442b02ac98a5",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀v:(A → int). ∀z:A. ∀n:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"z ∈ L.carrier",
			"z ≠ L.zero",
		},
		Conclusion: "monoid_pow(L.mul, L.one, z, n) ≠ L.zero ∧ " +
			"v(monoid_pow(L.mul, L.one, z, n)) = &n * v(z)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[A, Int],
		z *Expr[A],
		n *Expr[Nat],
		valuation, zIn, zNonzero Fact,
	) {
		ring := field.RingOn.Read(L)
		multiplicative := comm_ring.MulMonoidOn.Read(ring)
		laws := a.Unfolded(valuation, ValuationOrderDef)
		one := a.TermAs[A]("L.one")
		a.Induct(n)
		a.Base(
			"The empty product is one, nonzero and its own square, so of order zero",
			Simp(Fwd(comm_monoid.MonoidPowDef)),
			ByArith(
				laws.At(one, one),
				field.OneNotZeroOn.Read(L),
				comm_ring.OneIn.Read(ring),
				comm_monoid.LeftIdentityOn.Read(multiplicative)))
		a.Step(
			"One more factor keeps the product nonzero and adds the order of z",
			func(b *Argument, ih Fact) {
				power := b.TermAs[A]("monoid_pow(L.mul, L.one, z, n)")
				factor := b.Have(
					"z times its n-th power is nonzero, of the sum of the two orders",
					"z * monoid_pow(L.mul, L.one, z, n) ≠ L.zero ∧ "+
						"v(z * monoid_pow(L.mul, L.one, z, n)) = v(z) + &n * v(z)",
					By(
						zIn,
						zNonzero,
						ih,
						laws.At(z, power),
						comm_monoid.PowIn.Read(multiplicative).AsFact().At(z, n),
						field.MulEqZeroOn.Read(L).AsFact().At(z, power)))
				b.Show(
					"The cast of the successor distributes over the order of z",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					ByArith(factor, Scaled(v.Apply(z), int_embed.OfNumSuc.At(n))))
			})
	}),
})}

// DistinctOrdersSumNonzero — a finite sum, not all of whose terms vanish, is
// nonzero when its nonzero terms have pairwise different orders: the nonzero
// term of least order is the unique extreme term of UniqueExtremeOrderNonzero.
var DistinctOrdersSumNonzero = distinctOrdersSumNonzeroThm{family.Add(registry.ProofEntry{
	Name: "DistinctOrdersSumNonzero",
	Key:  "prop_e3c7f2bac998ef70",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀v:(A → int). ∀E:set(B). ∀f:(B → A). ∀j:B.",
		Hypotheses: []string{
			"valuation_order(R, v)",
			"finite(E)",
			"∀i:B. i ∈ E ⇒ f(i) ∈ R.carrier",
			"j ∈ E",
			"f(j) ≠ R.zero",
			"injective_on(«support», λi:B. v(f(i)))",
		},
		Conclusion: "module_sum(R.add, R.zero, E, f) ≠ R.zero",
		Abbrev: Abbrev{
			{Name: "support", Text: "{i:B | i ∈ E ∧ f(i) ≠ R.zero}"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		v *Arrow[A, Int],
		E *Expr[Set[B]],
		f *Arrow[B, A],
		j *Expr[B],
		valuation, finite, values, jIn, jNonzero, distinct Fact,
	) {
		support := a.TermAs[Set[B]]("«support»")
		order := a.TermAs[Fun[B, Int]]("λi:B. v(f(i))")
		m, least := a.ObtainAs[B](
			"Some nonzero term has least order",
			"∃m:B. m ∈ «support» ∧ (∀i:B. i ∈ «support» ⇒ v(f(m)) ≤ v(f(i)))",
			By(
				jIn,
				jNonzero,
				int_ring.FiniteLeastValue.At(order, support, j),
				finite,
				finite_set.FiniteRestrict.At(E, a.TermAs[Fun[B, Bool]]("λi:B. f(i) ≠ R.zero"))))
		parts := a.Conjuncts(
			least,
			"m indexes a nonzero term",
			"no nonzero term is of lesser order")
		injective := a.Unfolded(distinct, functions.InjectiveOnDef)
		unique := a.Have(
			"Every other nonzero term is of strictly greater order",
			"∀i:B. i ∈ E ∧ i ≠ m ∧ f(i) ≠ R.zero ⇒ v(f(m)) < v(f(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[B]("i")
				other := b.Assume()
				b.Show(
					"Equal orders would make i the index m",
					ByArith(parts[1].At(i), injective.At(m, i), parts[0], other))
			}))
		a.Show(
			"The nonzero term of least order is the unique extreme term",
			By(R, valuation, finite, values, unique, parts[0], UniqueExtremeOrderNonzero))
	}),
})}
