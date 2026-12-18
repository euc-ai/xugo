// rising.go — the rising factorial s(s + 1)…(s + n − 1): the empty one is 1,
// each next one takes the factor s + n, it peels off its first factor s
// against the rising factorial of s + 1, and it vanishes only through a
// factor.

package complex_field

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexRisingZero — the rising factorial of length 0 is the empty product 1.
var ComplexRisingZero = complexRisingZeroThm{family.Add(registry.ProofEntry{
	Name: "ComplexRisingZero",
	Key:  "prop_a3303786708f1fe0",
	Build: family.Theorem("∀s:complex. complex_rising(s, 0) = &1",
		func(a *Argument, s *Expr[Complex]) {
			a.Show(
				"a product over no index is the neutral element 1",
				Simp(Fwd(ComplexRisingDef)),
				ByArith(
					comm_monoid.Monoidal.Read(MulMonoid),
					ComplexProductDef,
					monoidal.BelowClauses.At(
						a.TermAs[Op[Complex]]("complex_mul"), a.TermAs[Fun[Nat, Complex]]("λj:num. s + &j")),
					comm_monoid.Neutral.Read(MulMonoid)))
		}),
})}

// ComplexRisingSucc — the rising factorial of length n + 1 is the one of length
// n times the next factor s + n: the indices below n + 1 are those below n with
// n added.
var ComplexRisingSucc = complexRisingSuccThm{family.Add(registry.ProofEntry{
	Name: "ComplexRisingSucc",
	Key:  "prop_42ce41b2916cafe7",
	Build: family.Theorem("∀s:complex. ∀n:num. "+
		"    complex_rising(s, n + 1) = (s + &n) * complex_rising(s, n)",
		func(a *Argument, s *Expr[Complex], n *Expr[Nat]) {
			a.Do(Simp(Fwd(ComplexRisingDef)))
			segment := a.Have(
				"the indices below n + 1 are those below n with n added",
				"{j:num | j < n + 1} = insert(n, {j:num | j < n})",
				Simp(Rev(nat_arith.Add1), Fwd(num_segment.BelowStrictClauses)),
				Refl())
			fresh := a.Have(
				"n is not below itself",
				"n ∉ {j:num | j < n}",
				ByArith())
			a.Do(segment.Rw())
			a.Show(
				"a product over a set with one new point peels off that point's factor",
				By(
					fresh,
					num_segment.FiniteBelowStrict.At(n),
					comm_monoid.Monoidal.Read(MulMonoid),
					ComplexProductDef,
					monoidal.OneTurn.At(
						a.TermAs[Op[Complex]]("complex_mul"),
						a.TermAs[Set[Nat]]("{j:num | j < n}"),
						n,
						a.TermAs[Fun[Nat, Complex]]("λj:num. s + &j"))))
		}),
})}

// ComplexRisingShift — s(s + 1)…(s + n) is s times (s + 1)(s + 2)…(s + n), the
// rising factorial of s + 1 of length n: induction on n, peeling the last
// factor from both.
var ComplexRisingShift = complexRisingShiftThm{family.Add(registry.ProofEntry{
	Name: "ComplexRisingShift",
	Key:  "prop_1c7fc428ab29bb23",
	Build: family.Theorem("∀s:complex. ∀n:num. "+
		"    complex_rising(s, n + 1) = s * complex_rising(s + &1, n)",
		func(a *Argument, s *Expr[Complex]) {
			a.Induct("n")
			a.Base(
				"at length 1 both sides are s, the empty rising factorials being 1",
				func(b *Argument) {
					b.Do(Simp(Fwd(ComplexRisingZero)))
					first := b.Simplified(ComplexRisingSucc.At(s, b.TermAs[Nat]("0")), Fwd(ComplexRisingZero))
					b.Show(
						"the rising factorial of length 1 is s + 0",
						ByArith(first))
				})
			a.Step(
				"peel the last factor from both",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(nat_arith.Add1)))
					cast := b.Have(
						"the cast of n + 1 is that of n plus 1",
						"complex_of_real(&(n + 1)) = complex_of_real(&n) + complex_of_real(&1)",
						ByArith(OfRealAdd.At(b.TermAs[Real]("&n"), b.TermAs[Real]("&1"))))
					left := b.Have(
						"the rising factorial of length n + 2 peels off s + n + 1",
						"complex_rising(s, n + 1 + 1) = (s + &(n + 1)) * complex_rising(s, n + 1)",
						By(ComplexRisingSucc.At(s, b.TermAs[Nat]("n + 1"))))
					right := b.Have(
						"the one of s + 1 of length n + 1 peels off s + 1 + n",
						"complex_rising(s + &1, n + 1) = (s + &1 + &n) * complex_rising(s + &1, n)",
						By(ComplexRisingSucc.At(b.TermAs[Complex]("s + &1"), b.TermAs[Nat]("n"))))
					b.Do(left.Rw(), right.Rw(), ih.Rw())
					b.Show(
						"both sides are s·(s + n + 1) times the rising factorial of s + 1 of length n",
						ByArith(Scaled(b.TermAs[Complex]("s * complex_rising(s + &1, n)"), cast)))
				})
		}),
})}

// ComplexRisingNonzero — the rising factorial is not zero when none of its
// factors is: the nonzero complex numbers contain the empty product 1 and are
// closed under the product.
var ComplexRisingNonzero = complexRisingNonzeroThm{family.Add(registry.ProofEntry{
	Name: "ComplexRisingNonzero",
	Key:  "prop_94cd93014d936ba7",
	Build: family.Theorem(Statement{
		Binders:    "∀s:complex. ∀n:num.",
		Hypotheses: []string{"∀j:num. j < n ⇒ s + &j ≠ &0"},
		Conclusion: "complex_rising(s, n) ≠ &0",
	}, func(a *Argument, s *Expr[Complex], n *Expr[Nat], factors Fact) {
		unit := a.Have(
			"the empty product 1 is not zero",
			"neutral_elem(complex_mul) ≠ &0",
			ByArith(comm_monoid.Neutral.Read(MulMonoid)))
		products := a.Have(
			"a product of nonzero complex numbers is nonzero",
			"∀x y:complex. x ≠ &0 ∧ y ≠ &0 ⇒ x * y ≠ &0",
			Derive(func(b *Argument) {
				b.FixAs[Complex]()
				b.FixAs[Complex]()
				both := b.Assume()
				b.Show(
					"ℂ is a field",
					ByArith(both))
			}))
		a.Show(
			"so the nonzero complex numbers are closed under the product",
			Simp(Fwd(ComplexRisingDef)),
			By(
				unit,
				products,
				factors,
				comm_monoid.Monoidal.Read(MulMonoid),
				ComplexProductDef,
				monoidal.Closed.At(
					a.TermAs[Op[Complex]]("complex_mul"),
					a.TermAs[Set[Complex]]("λz:complex. z ≠ &0"),
					a.TermAs[Set[Nat]]("{j:num | j < n}"),
					a.TermAs[Fun[Nat, Complex]]("λj:num. s + &j"))))
	}),
})}
