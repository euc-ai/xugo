// ladder.go — Lemma C's construction: a function less its translate, one rung, and the ladder.

package group_cm_type

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/proofs/complex/group_fourier"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// translateDifferenceCoefficient — subtracting from a real function f its
// translate f(a⁻¹·) multiplies its Fourier coefficient at each homomorphism ψ
// into the nonzero complex numbers by 1 − ψ(a): the translate's coefficient is
// ψ(a) times f's.
var translateDifferenceCoefficient = translateDifferenceCoefficientThm{family.Add(registry.ProofEntry{
	Name: "translateDifferenceCoefficient",
	Key:  "prop_f26803e3346dfd37",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀ψ:(A → complex). ∀f:(A → real). ∀a:A.",
		Hypotheses: []string{
			"finite(G.carrier)",
			"group_homomorphism(G, field_units(complex_field_ops), ψ)",
			"a ∈ G.carrier",
		},
		Conclusion: "Σ_{t∈G.carrier} &(f(t) - f(G.inv(a) * t)) * ψ(t) = " +
			"(&1 - ψ(a)) * Σ_{t∈G.carrier} &(f(t)) * ψ(t)",
	},
		func(
			arg *Argument,
			G *Expr[GroupOps[A]],
			ψ *Arrow[A, Complex],
			f *Arrow[A, Real],
			a *Expr[A],
			finite, hom, aIn Fact,
		) {
			carrier := arg.TermAs[Set[A]]("G.carrier")
			complexAdd := arg.TermAs[Op[Complex]]("complex_add")
			termwise := arg.Have(
				"at each point the two summands add up to &f(t)·ψ(t)",
				"∀t:A. &(f(t) - f(G.inv(a) * t)) * ψ(t) + &(f(G.inv(a) * t)) * ψ(t) = &(f(t)) * ψ(t)",
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					b.Show(
						"the embedding of ℝ carries the difference to the difference, times ψ(t)",
						ByArith(Scaled(
							ψ.Apply(t),
							complex_field.OfRealSub.At(f.Apply(t), f.Apply(b.TermAs[A]("G.inv(a) * t"))))))
				}))
			split := arg.Have(
				"so the coefficient of f is that of f − f(a⁻¹·) plus that of f(a⁻¹·)",
				"Σ_{t∈G.carrier} &(f(t) - f(G.inv(a) * t)) * ψ(t) + Σ_{t∈G.carrier} &(f(G.inv(a) * t)) * ψ(t) = "+
					"Σ_{t∈G.carrier} &(f(t)) * ψ(t)",
				By(
					finite,
					termwise,
					comm_ring.MonoidalAdd.Read(complex_field.CommRing),
					monoidal.Pointwise.At(
						complexAdd,
						arg.TermAs[Fun[A, Complex]]("λt:A. &(f(t) - f(G.inv(a) * t)) * ψ(t)"),
						arg.TermAs[Fun[A, Complex]]("λt:A. &(f(G.inv(a) * t)) * ψ(t)"),
						carrier),
					monoidal.Congruence.At(
						complexAdd,
						carrier,
						arg.TermAs[Fun[A, Complex]](
							"λt:A. &(f(t) - f(G.inv(a) * t)) * ψ(t) + &(f(G.inv(a) * t)) * ψ(t)"),
						arg.TermAs[Fun[A, Complex]]("λt:A. &(f(t)) * ψ(t)"))))
			arg.Show(
				"take away the translated coefficient, which is ψ(a) times f's",
				ByArith(
					split,
					finite,
					hom,
					aIn,
					group_fourier.FourierTranslation.At(G, arg.TermAs[Fun[A, Complex]]("λt:A. &(f(t))"), ψ, a)))
		}),
})}

// ladderRung — one rung of Lemma C's construction. Let x take the values 0
// and ±1, change sign under translation by c and vanish where χ(t)^M ≠ 1, and
// let χ(w) have prime order q not dividing M. Then x − x(w⁻¹·) takes the
// values 0 and ±1 again, changes sign under c, vanishes where χ(t)^(M·q) ≠ 1,
// and has at each ψ the coefficient of x times 1 − ψ(w). The values stay in
// {0, ±1} because t and w⁻¹·t never both lie in {s : χ(s)^M = 1}, which holds
// the support of x: χ(t)^M = χ(w)^M·χ(w⁻¹·t)^M, and χ(w)^M ≠ 1 as q does not
// divide M.
var ladderRung = ladderRungThm{family.Add(registry.ProofEntry{
	Name: "ladderRung",
	Key:  "prop_6d88244cda2b0731",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀c w:A. ∀χ:(A → complex). ∀x:(A → real). ∀M q:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"finite(G.carrier)",
			"c ∈ G.carrier",
			"w ∈ G.carrier",
			"group_homomorphism(G, field_units(complex_field_ops), χ)",
			"nat_prime(q)",
			"χ(w) ^ q = &1",
			"χ(w) ≠ &1",
			"¬(q ∣ M)",
			"∀t:A. t ∈ G.carrier ⇒ x(t) = &0 ∨ x(t) = &1 ∨ x(t) = -&1",
			"∀t:A. t ∈ G.carrier ⇒ x(c * t) = -x(t)",
			"∀t:A. t ∈ G.carrier ∧ x(t) ≠ &0 ⇒ χ(t) ^ M = &1",
		},
		Conclusion: "(∀t:A. t ∈ G.carrier ⇒ «next»(t) = &0 ∨ «next»(t) = &1 ∨ «next»(t) = -&1) ∧ " +
			"(∀t:A. t ∈ G.carrier ⇒ «next»(c * t) = -«next»(t)) ∧ " +
			"(∀t:A. t ∈ G.carrier ∧ «next»(t) ≠ &0 ⇒ χ(t) ^ (M * q) = &1) ∧ " +
			"(∀ψ:(A → complex). " +
			"    group_homomorphism(G, field_units(complex_field_ops), ψ) ⇒ " +
			"    Σ_{t∈G.carrier} &(«next»(t)) * ψ(t) = (&1 - ψ(w)) * Σ_{t∈G.carrier} &(x(t)) * ψ(t))",
		Abbrev: Abbrev{
			{Name: "next", Text: "λt:A. x(t) - x(G.inv(w) * t)"},
		},
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			c, w *Expr[A],
			χ *Arrow[A, Complex],
			x *Arrow[A, Real],
			M, q *Expr[Nat],
			abelian abelian_group.AbelianGroupFact[on.G],
			finite, cIn, wIn, hom, prime, order, nontrivial, notDividing, values, odd, support Fact,
		) {
			grp := abelian_group.GroupOn.Read(abelian)
			cm := a.MemberOf[on.G](c, cIn)
			wm := a.MemberOf[on.G](w, wIn)
			wInverse := group.InvIn.Read(grp).At(wm)
			mul := a.TermAs[Op[Complex]]("complex_mul")
			one := a.TermAs[Complex]("complex_of_real(&1)")
			escapes := a.Have(
				"χ(w), of prime order q, is no root of unity of order dividing M",
				"χ(w) ^ M ≠ &1",
				By(
					prime,
					nontrivial,
					notDividing,
					order,
					set_basic.InUniv.At(χ.Apply(w)),
					roots_of_unity.PowIdentityIffPrimeDivides.Read(
						comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)).AsFact().At(χ.Apply(w), q, M)))
			split := a.Have(
				"t = w·(w⁻¹·t), so χ(t) = χ(w)·χ(w⁻¹·t), with w⁻¹·t in G",
				"∀t:A. t ∈ G.carrier ⇒ G.inv(w) * t ∈ G.carrier ∧ χ(t) = χ(w) * χ(G.inv(w) * t)",
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					tm := b.MemberOf[on.G](t, b.Assume())
					shifted := group.MulIn.Read(grp).At(wInverse, tm)
					b.Show(
						"χ is multiplicative, and w·(w⁻¹·t) = t",
						By(
							hom,
							shifted,
							group.MulInvCancelLeftOn.Read(grp).At(wm, tm),
							group_character.CharacterMul.At(G, χ, wm, shifted)))
				}))
			disjoint := a.Have(
				"x vanishes at t or at w⁻¹·t: were both nonzero, χ(w)^M = χ(t)^M/χ(w⁻¹·t)^M would be 1",
				"∀t:A. t ∈ G.carrier ⇒ x(t) = &0 ∨ x(G.inv(w) * t) = &0",
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					tIn := b.Assume()
					shifted := b.TermAs[A]("G.inv(w) * t")
					b.Show(
						"χ(t)^M = χ(w)^M·χ(w⁻¹·t)^M",
						By(
							escapes,
							tIn,
							split.At(t),
							support.At(t),
							support.At(shifted),
							complex_field.MulMonoid,
							comm_monoid.MulPow.At(mul, one, χ.Apply(w), χ.Apply(shifted), M),
							comm_monoid.RightIdentity.At(mul, one, b.TermAs[Complex]("χ(w) ^ M"))))
				}))
			wRoot := a.Have(
				"χ(w)^(M·q) = (χ(w)^q)^M = 1",
				"χ(w) ^ (M * q) = &1",
				By(
					order,
					complex_field.MulMonoid,
					comm_monoid.PowPow.At(mul, one, χ.Apply(w), q, M),
					comm_monoid.IdentityPow.At(mul, one, M),
					nat_arith.MulSym.At(q, M)))
			widened := a.Have(
				"where x is nonzero, χ(t)^(M·q) = (χ(t)^M)^q = 1",
				"∀t:A. t ∈ G.carrier ∧ x(t) ≠ &0 ⇒ χ(t) ^ (M * q) = &1",
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					nonzero := b.Assume()
					b.Show(
						"raise χ(t)^M = 1 to the power q",
						By(
							nonzero,
							support.At(t),
							complex_field.MulMonoid,
							comm_monoid.PowPow.At(mul, one, χ.Apply(t), M, q),
							comm_monoid.IdentityPow.At(mul, one, q)))
				}))
			a.Do(SplitConjAll(
				Case(
					"x(t) − x(w⁻¹·t) takes the values 0 and ±1, one of the two terms being 0",
					Derive(func(b *Argument) {
						t := b.FixAs[A]("t")
						tIn := b.Assume()
						b.Show(
							"each term is 0 or ±1, and one is 0",
							ByArith(tIn, split.At(t), disjoint.At(t), values.At(t), values.At(b.TermAs[A]("G.inv(w) * t"))))
					})),
				Case(
					"it changes sign under c, translations commuting in the abelian group",
					Derive(func(b *Argument) {
						t := b.FixAs[A]("t")
						tIn := b.Assume()
						tm := b.MemberOf[on.G](t, tIn)
						b.Show(
							"w⁻¹·(c·t) = c·(w⁻¹·t), and x changes sign at t and at w⁻¹·t",
							comm_monoid.LeftCommOn.Read(abelian_group.MonoidOn.Read(abelian)).At(wInverse, cm, tm).Rw(),
							ByArith(tIn, split.At(t), odd.At(t), odd.At(b.TermAs[A]("G.inv(w) * t"))))
					})),
				Case(
					"it vanishes off {t : χ(t)^(M·q) = 1}",
					Derive(func(b *Argument) {
						t := b.FixAs[A]("t")
						given := b.Conjuncts(
							b.Assume(),
							"t lies in G",
							"x(t) − x(w⁻¹·t) ≠ 0")
						tIn, nonzero := given[0], given[1]
						b.Cases(b.Term("x(t) = &0"))
						b.When(
							"x(t) = 0, so x is nonzero at w⁻¹·t",
							func(d *Argument, zero Fact) {
								shiftedNonzero := d.Have(
									"x(w⁻¹·t) ≠ 0",
									"x(G.inv(w) * t) ≠ &0",
									ByArith(zero, nonzero))
								shifted := d.TermAs[A]("G.inv(w) * t")
								d.Show(
									"χ(t)^(M·q) = χ(w)^(M·q)·χ(w⁻¹·t)^(M·q) = 1·1",
									By(
										tIn,
										split.At(t),
										shiftedNonzero,
										wRoot,
										widened.At(shifted),
										complex_field.MulMonoid,
										comm_monoid.MulPow.At(mul, one, χ.Apply(w), χ.Apply(shifted), d.TermAs[Nat]("M * q")),
										comm_monoid.LeftIdentity.At(mul, one, one)))
							})
						b.Otherwise(
							"x(t) ≠ 0: t lies in x's own support",
							func(d *Argument, nonzeroAtT Fact) {
								d.Show(
									"where χ(t)^(M·q) = 1 already",
									By(tIn, nonzeroAtT, widened.At(t)))
							})
					})),
				Case(
					"its coefficient is (1 − ψ(w)) times x's",
					Derive(func(b *Argument) {
						ψ := b.FixAs[Fun[A, Complex]]("ψ")
						homψ := b.Assume()
						b.Show(
							"subtracting the translate by w multiplies the coefficient by 1 − ψ(w)",
							By(finite, homψ, wIn, translateDifferenceCoefficient.At(G, ψ, x, w)))
					}))))
		}),
})}

// kernelLadder — for c of order two in a finite abelian group and a character
// χ with χ(c) = −1, a function with values 0 and ±1 that changes sign under
// translation by c, whose Fourier coefficient at each character ψ is ψ summed
// over the kernel of χ, times 1 − ψ(c), and times 1 − ψ(w) for each odd prime
// q ≤ k at which χ takes a value of order q, w the chosen element with χ(w) of
// order q; and the function vanishes where χ(t)^(2·k!) ≠ 1. By induction on k:
// start from the kernel's indicator less its translate by c, which vanishes
// where χ(t)² ≠ 1; where k + 1 is such a prime, take the rung at w, k + 1 not
// dividing 2·k! as a prime other than 2 and above k.
var kernelLadder = kernelLadderThm{family.Add(registry.ProofEntry{
	Name: "kernelLadder",
	Key:  "prop_f509174891154b42",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀c:A. ∀χ:(A → complex). ∀k:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"finite(G.carrier)",
			"c ∈ G.carrier",
			"c * c = G.one",
			"group_character(G, χ)",
			"χ(c) = -&1",
		},
		Conclusion: "∃x:(A → real). " +
			"    (∀t:A. t ∈ G.carrier ⇒ x(t) = &0 ∨ x(t) = &1 ∨ x(t) = -&1) ∧ " +
			"    (∀t:A. t ∈ G.carrier ⇒ x(c * t) = -x(t)) ∧ " +
			"    (∀ψ:(A → complex). " +
			"        group_character(G, ψ) ⇒ " +
			"        Σ_{t∈G.carrier} &(x(t)) * ψ(t) = " +
			"        (&1 - ψ(c)) * " +
			"        product(«oddPrimes»(k), λq:num. &1 - ψ(«orderWitness»(q))) * " +
			"        «kernelSum»(ψ)) ∧ " +
			"    (∀t:A. t ∈ G.carrier ∧ x(t) ≠ &0 ⇒ χ(t) ^ (2 * factorial(k)) = &1)",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			c *Expr[A],
			χ *Arrow[A, Complex],
			abelian abelian_group.AbelianGroupFact[on.G],
			finite, cIn, square, character, minusOne Fact,
		) {
			grp := abelian_group.GroupOn.Read(abelian)
			hom := a.Conjuncts(
				a.Unfolded(character, group_character.GroupCharacterDef),
				"χ is a homomorphism into the nonzero complex numbers",
				"and vanishes off the carrier")[0]
			mul := a.TermAs[Op[Complex]]("complex_mul")
			one := a.TermAs[Complex]("complex_of_real(&1)")
			a.Induct("k")
			a.Base(
				"at 0 there is no odd prime: take the indicator of ker χ less its translate by c",
				func(b *Argument) {
					flip := b.Have(
						"χ(c·t) = χ(c)·χ(t) = −χ(t)",
						"∀t:A. t ∈ G.carrier ⇒ χ(c * t) = -χ(t)",
						Derive(func(d *Argument) {
							t := d.FixAs[A]("t")
							tIn := d.Assume()
							d.Show(
								"χ is multiplicative and χ(c) = −1",
								ByArith(Scaled(χ.Apply(t), minusOne), hom, cIn, tIn, group_character.CharacterMul.At(G, χ, c, t)))
						}))
					inverse := b.Conjuncts(
						GroupPremises(grp, cIn, square, involutionInverse.At(G, c)),
						"c is its own inverse",
						"c·(c·t) = t")
					selfInverse, involution := inverse[0], inverse[1]
					outside := b.Have(
						"c lies outside ker χ: χ(c) = −1, and −1 ≠ 1 as reals",
						"χ(c) ≠ &1",
						ByArith(
							minusOne,
							complex_field.OfRealNeg.At(b.TermAs[Real]("&1")),
							complex_field.OfRealInjective.At(b.TermAs[Real]("-&1"), b.TermAs[Real]("&1"))))
					noPrime := b.Have(
						"no number at most 0 is prime, a prime being at least 2",
						"∀q:num. q ≤ 0 ⇒ ¬nat_prime(q)",
						b.ForEach(func(q *Expr[Nat]) Action { return ByArith(nat_prime.PrimeAtLeastTwo.At(q)) }))
					empty := b.Have(
						"so no odd prime is at most 0",
						"«oddPrimes»(0) = ∅",
						BySets(noPrime))
					x0, x0Def := b.LetAs[Fun[A, Real]](
						"x₀", "λt:A. COND(χ(t) = &1, &1, &0) - COND(χ(c * t) = &1, &1, &0)")
					classified := b.Have(
						"x₀ is 1 on ker χ, −1 on its translate c·ker χ and 0 elsewhere; where it is nonzero, χ(t) = ±1",
						"∀t:A. t ∈ G.carrier ⇒ (x₀(t) = &0 ∨ x₀(t) = &1 ∨ x₀(t) = -&1) ∧ (x₀(t) ≠ &0 ⇒ χ(t) ^ 2 = &1)",
						Derive(func(d *Argument) {
							t := d.FixAs[A]("t")
							tIn := d.Assume()
							d.Cases(d.Term("χ(t) = &1"))
							d.When(
								"t ∈ ker χ: then χ(c·t) = −1 ≠ 1, and x₀(t) = 1",
								func(e *Argument, inKernel Fact) {
									e.Show(
										"x₀(t) = 1 − 0 and χ(t)² = 1",
										ByArith(outside, minusOne, inKernel, x0Def, tIn, flip.At(t)))
								})
							d.Otherwise(
								"t ∉ ker χ",
								func(e *Argument, notInKernel Fact) {
									e.Cases(e.Term("χ(c * t) = &1"))
									e.When(
										"c·t ∈ ker χ: then χ(t) = −χ(c·t) = −1, and x₀(t) = −1",
										func(m *Argument, translateIn Fact) {
											minus := m.Have(
												"χ(t) = −χ(c·t) = −1",
												"χ(t) = -&1",
												ByArith(translateIn, tIn, flip.At(t)))
											m.Show(
												"x₀(t) = 0 − 1 and χ(t)² = (−1)² = 1",
												ByArith(notInKernel, Scaled(χ.Apply(t), minus), translateIn, x0Def))
										})
									e.Otherwise(
										"neither t nor c·t lies in ker χ: x₀(t) = 0",
										func(m *Argument, translateOut Fact) {
											m.Show(
												"both indicators vanish at t",
												ByArith(notInKernel, translateOut, x0Def))
										})
								})
						}))
					b.Take(x0)
					b.Do(SplitConjAll(
						Case(
							"x₀ takes the values 0 and ±1",
							Derive(func(d *Argument) {
								t := d.FixAs[A]("t")
								tIn := d.Assume()
								d.Show(
									"the first half of x₀'s classification at t",
									By(tIn, classified.At(t)))
							})),
						Case(
							"x₀ changes sign under c: c·(c·t) = t swaps its two indicators",
							Derive(func(d *Argument) {
								t := d.FixAs[A]("t")
								tIn := d.Assume()
								d.Show(
									"x₀(c·t) = [χ(c·t) = 1] − [χ(t) = 1] = −x₀(t)",
									ByArith(tIn, involution.At(t), x0Def))
							})),
						Case(
							"its coefficient at ψ is (1 − ψ(c))·Σ_{ker χ} ψ, the product over no prime being 1",
							Derive(func(d *Argument) {
								ψ := d.FixAs[Fun[A, Complex]]("ψ")
								homψ := d.Conjuncts(
									d.Unfolded(d.Assume(), group_character.GroupCharacterDef),
									"ψ is a homomorphism into the nonzero complex numbers",
									"and vanishes off the carrier")[0]
								pointwise := d.Have(
									"&[χ(t) = 1]·ψ(t) is ψ(t) on ker χ and 0 off it",
									"∀t:A. &(COND(χ(t) = &1, &1, &0)) * ψ(t) = COND(χ(t) = &1, ψ(t), &0)",
									Derive(func(e *Argument) {
										e.FixAs[A]("t")
										e.Cases(e.Term("χ(t) = &1"))
										e.When(
											"t ∈ ker χ",
											func(m *Argument, inKernel Fact) {
												m.Show(
													"the indicator is 1",
													ByArith(inKernel))
											})
										e.Otherwise(
											"t ∉ ker χ",
											func(m *Argument, notInKernel Fact) {
												m.Show(
													"the indicator is 0",
													ByArith(notInKernel))
											})
									}))
								carrier := d.TermAs[Set[A]]("G.carrier")
								complexAdd := d.TermAs[Op[Complex]]("complex_add")
								kernelSum := d.Have(
									"so the coefficient of ker χ's indicator is ψ summed over ker χ",
									"Σ_{t∈G.carrier} &(COND(χ(t) = &1, &1, &0)) * ψ(t) = «kernelSum»(ψ)",
									By(
										pointwise,
										comm_ring.MonoidalAdd.Read(complex_field.CommRing),
										comm_ring.NeutralAdd.Read(complex_field.CommRing),
										group_homomorphism.GroupKernelDef.At(one, carrier, χ),
										monoidal.Restrict.At(
											complexAdd, carrier, d.TermAs[Set[A]]("λt:A. χ(t) = &1"), ψ),
										monoidal.Congruence.At(
											complexAdd,
											carrier,
											d.TermAs[Fun[A, Complex]]("λt:A. &(COND(χ(t) = &1, &1, &0)) * ψ(t)"),
											d.TermAs[Fun[A, Complex]]("λt:A. COND(χ(t) = &1, ψ(t), &0)"))))
								emptyProduct := d.Have(
									"a product over no prime is 1",
									"product(«oddPrimes»(0), λq:num. &1 - ψ(«orderWitness»(q))) = &1",
									empty.Rw(),
									Unfold(complex_field.ComplexProductDef),
									By(
										complex_field.MulMonoid,
										comm_monoid.Monoidal.At(mul, one),
										comm_monoid.Neutral.At(mul, one),
										monoidal.ClausesGen.At(
											mul, d.TermAs[Fun[Nat, Complex]]("λq:num. &1 - ψ(«orderWitness»(q))"))))
								d.Show(
									"x₀ is ker χ's indicator less its translate by c = c⁻¹",
									ByArith(
										finite,
										homψ,
										cIn,
										square,
										selfInverse,
										x0Def,
										emptyProduct,
										kernelSum,
										translateDifferenceCoefficient.At(
											G, ψ, d.TermAs[Fun[A, Real]]("λt:A. COND(χ(t) = &1, &1, &0)"), c)))
							})),
						Case(
							"x₀ vanishes off {t : χ(t)² = 1}, and 2·0! = 2",
							Derive(func(d *Argument) {
								t := d.FixAs[A]("t")
								parts := d.Conjuncts(
									d.Assume(),
									"t lies in G",
									"x₀(t) ≠ 0")
								d.Show(
									"where x₀ is nonzero, χ(t)² = 1",
									ByArith(parts[0], parts[1], classified.At(t), nat_arith.Factorial))
							}))))
				})
			a.Step(
				"one rung up: where χ takes a value of odd prime order k + 1, "+
					"subtract from x its translate by the chosen w; otherwise keep x",
				func(b *Argument, ih Fact) {
					x, invariant := b.UnpackAs[Fun[A, Real]](ih, "x")
					parts := b.Conjuncts(
						invariant,
						"x takes the values 0 and ±1",
						"x changes sign under c",
						"x has the coefficient of rung k",
						"x vanishes off {t : χ(t)^(2·k!) = 1}")
					values, odd, coefficient, support := parts[0], parts[1], parts[2], parts[3]
					following := b.TermAs[Nat]("suc(k)")
					exponent := b.TermAs[Nat]("2 * factorial(k)")
					grown := b.Have(
						"2·(k + 1)! = 2·k!·(k + 1)",
						"2 * factorial(suc(k)) = 2 * factorial(k) * suc(k)",
						ByArith(nat_arith.Factorial))
					upToNext := b.Have(
						"a number up to k + 1 is one up to k, or k + 1 itself",
						"∀m:num. m ≤ suc(k) ⇔ m ≤ k ∨ m = suc(k)",
						By(nat_order.LessEqSucClause))
					b.Cases(
						b.Term("nat_prime(suc(k)) ∧ suc(k) ≠ 2 ∧ (∃h:A. h ∈ G.carrier ∧ χ(h) ^ suc(k) = &1 ∧ χ(h) ≠ &1)"))
					b.When(
						"k + 1 is an odd prime at which χ takes a value of order k + 1: take the rung at the chosen w",
						func(d *Argument, entering Fact) {
							condition := d.Conjuncts(
								entering,
								"k + 1 is prime",
								"k + 1 is not 2",
								"χ takes a value of order k + 1")
							prime, notTwo, exists := condition[0], condition[1], condition[2]
							w, wDef := d.LetAs[A]("w", "«orderWitness»(suc(k))")
							chosen := d.Conjuncts(
								d.Have(
									"w is the chosen such element",
									"w ∈ G.carrier ∧ χ(w) ^ suc(k) = &1 ∧ χ(w) ≠ &1",
									By(HilbertDenoted, exists, wDef)),
								"w lies in G",
								"χ(w)^(k + 1) = 1",
								"χ(w) ≠ 1")
							wIn, wOrder, wNontrivial := chosen[0], chosen[1], chosen[2]
							notDividing := d.Have(
								"k + 1 does not divide 2·k!: as a prime it would divide 2 or k!, and it is neither 2 nor at most k",
								"¬(suc(k) ∣ 2 * factorial(k))",
								ByArith(
									prime,
									notTwo,
									nat_prime.PrimeTwo,
									nat_prime.EuclidLemma.At(following, d.TermAs[Nat]("2"), d.TermAs[Nat]("factorial(k)")),
									nat_prime.PrimeDividesFactorial.At(following, d.TermAs[Nat]("k")),
									nat_prime.PrimeDividesPrime.At(following, d.TermAs[Nat]("2"))))
							rung := d.Conjuncts(
								GroupPremises(
									abelian,
									finite,
									cIn,
									wIn,
									hom,
									prime,
									wOrder,
									wNontrivial,
									notDividing,
									values,
									odd,
									support,
									ladderRung.At(G, c, w, χ, x, exponent, following)),
								"x − x(w⁻¹·) takes the values 0 and ±1",
								"it changes sign under c",
								"it vanishes off {t : χ(t)^(2·k!·(k + 1)) = 1}",
								"its coefficient is (1 − ψ(w)) times x's")
							gained := d.Have(
								"the odd primes up to k + 1 are those up to k and k + 1 itself",
								"∀q:num. q ∈ «oddPrimes»(suc(k)) ⇔ q ∈ «oddPrimes»(k) ∨ q = suc(k)",
								d.ForEach(func(n *Expr[Nat]) Action { return By(entering, upToNext.At(n)) }))
							inserted := d.Have(
								"so the set at k + 1 is the set at k with k + 1 added",
								"«oddPrimes»(suc(k)) = insert(suc(k), «oddPrimes»(k))",
								BySets(gained))
							bounded := d.Have(
								"the odd primes up to k lie in {0, …, k}",
								"«oddPrimes»(k) ⊆ {n:num | n ≤ k}",
								BySets())
							finitePrimes := d.Have(
								"so they are finitely many",
								"finite(«oddPrimes»(k))",
								By(
									bounded,
									num_segment.FiniteBelow.At(d.TermAs[Nat]("k")),
									finite_set.FiniteSubset.At(
										d.TermAs[Set[Nat]]("«oddPrimes»(k)"), d.TermAs[Set[Nat]]("{n:num | n ≤ k}"))))
							fresh := d.Have(
								"and k + 1 is not among them",
								"suc(k) ∉ «oddPrimes»(k)",
								ByArith())
							d.Take(d.TermAs[Fun[A, Real]]("λt:A. x(t) - x(G.inv(w) * t)"))
							d.Do(SplitConjAll(
								Case(
									"the rung keeps the values 0 and ±1",
									By(rung[0])),
								Case(
									"and the sign change under c",
									By(rung[1])),
								Case(
									"its coefficient is (1 − ψ(w)) times x's, the factor joining the product",
									Derive(func(e *Argument) {
										ψ := e.FixAs[Fun[A, Complex]]("ψ")
										ψCharacter := e.Assume()
										factor := e.Have(
											"the product over the primes up to k + 1 is (1 − ψ(w)) times the one up to k",
											"product(«oddPrimes»(suc(k)), λq:num. &1 - ψ(«orderWitness»(q))) = "+
												"(&1 - ψ(w)) * product(«oddPrimes»(k), λq:num. &1 - ψ(«orderWitness»(q)))",
											inserted.Rw(),
											Unfold(complex_field.ComplexProductDef),
											By(
												finitePrimes,
												fresh,
												wDef,
												complex_field.MulMonoid,
												comm_monoid.Monoidal.At(mul, one),
												monoidal.OneTurn.At(
													mul,
													e.TermAs[Set[Nat]]("«oddPrimes»(k)"),
													following,
													e.TermAs[Fun[Nat, Complex]]("λq:num. &1 - ψ(«orderWitness»(q))"))))
										rescaled := e.Have(
											"the rung multiplies x's coefficient by 1 − ψ(w)",
											"Σ_{t∈G.carrier} &(x(t) - x(G.inv(w) * t)) * ψ(t) = "+
												"(&1 - ψ(w)) * "+
												"((&1 - ψ(c)) * product(«oddPrimes»(k), λq:num. &1 - ψ(«orderWitness»(q))) * «kernelSum»(ψ))",
											By(ψCharacter, coefficient.At(ψ), group_character.GroupCharacterDef.At(G, ψ), rung[3].At(ψ)))
										e.Show(
											"the factor 1 − ψ(w) goes into the product",
											ByArith(rescaled, Scaled(e.TermAs[Complex]("(&1 - ψ(c)) * «kernelSum»(ψ)"), factor)))
									})),
								Case(
									"it vanishes off {t : χ(t)^(2·(k + 1)!) = 1}, as 2·(k + 1)! = 2·k!·(k + 1)",
									grown.Rw(),
									By(rung[2]))))
						})
					b.Otherwise(
						"no odd prime enters at k + 1: the set is unchanged and x serves again",
						func(d *Argument, notEntering Fact) {
							kept := d.Have(
								"an odd prime up to k + 1 is one up to k, k + 1 being none",
								"∀q:num. q ∈ «oddPrimes»(suc(k)) ⇔ q ∈ «oddPrimes»(k)",
								d.ForEach(func(n *Expr[Nat]) Action { return By(notEntering, upToNext.At(n)) }))
							same := d.Have(
								"so the set at k + 1 is the set at k",
								"«oddPrimes»(suc(k)) = «oddPrimes»(k)",
								BySets(kept))
							widened := d.Have(
								"where x is nonzero, χ(t)^(2·(k + 1)!) = (χ(t)^(2·k!))^(k + 1) = 1",
								"∀t:A. t ∈ G.carrier ∧ x(t) ≠ &0 ⇒ χ(t) ^ (2 * factorial(suc(k))) = &1",
								Derive(func(e *Argument) {
									t := e.FixAs[A]("t")
									nonzero := e.Assume()
									e.Show(
										"raise χ(t)^(2·k!) = 1 to the power k + 1",
										By(
											grown,
											nonzero,
											support.At(t),
											complex_field.MulMonoid,
											comm_monoid.PowPow.At(mul, one, χ.Apply(t), exponent, following),
											comm_monoid.IdentityPow.At(mul, one, following)))
								}))
							d.Take(x)
							d.Show(
								"x keeps its values, its sign change and its coefficient, and its support widens",
								same.Rw(),
								By(values, odd, coefficient, widened))
						})
				})
		}),
})}
