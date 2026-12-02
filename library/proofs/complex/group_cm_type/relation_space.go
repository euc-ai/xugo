// relation_space.go — the space of relations, and the Fourier facts about real functions it reads.

package group_cm_type

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/proofs/complex/group_fourier"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// relationOdd — a rational-valued function f of V with f + f∘c constant
// changes sign under translation by c: f + f∘c lies in V, as a sum of f and a
// translate, and is a constant k on G; were k not 0, (1/k)·(f + f∘c) would lie
// in V, k = f(t) + f(c·t) being rational, and be 1 on G.
var relationOdd = relationOddThm{family.Add(registry.ProofEntry{
	Name: "relationOdd",
	Key:  "prop_14dc07dd50020ac6",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀c:A. ∀V:set(A → real). ∀f:(A → real). ∀t:A.",
		Hypotheses: []string{
			"group_on(G)",
			"c ∈ G.carrier",
			"∀g h:(A → real). g ∈ V ∧ h ∈ V ⇒ (λs:A. g(s) + h(s)) ∈ V",
			"∀g:(A → real). ∀r:real. g ∈ V ∧ rational(r) ⇒ (λs:A. r * g(s)) ∈ V",
			"∀g:(A → real). ∀a:A. g ∈ V ∧ a ∈ G.carrier ⇒ (λs:A. g(a * s)) ∈ V",
			"¬(∃g:(A → real). g ∈ V ∧ (∀s:A. s ∈ G.carrier ⇒ g(s) = &1))",
			"f ∈ V",
			"∀s:A. s ∈ G.carrier ⇒ rational(f(s))",
			"∃k:real. ∀s:A. s ∈ G.carrier ⇒ f(s) + f(c * s) = k",
			"t ∈ G.carrier",
		},
		Conclusion: "f(c * t) = -f(t)",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			c *Expr[A],
			V *Expr[Set[Fun[A, Real]]],
			f *Arrow[A, Real],
			t *Expr[A],
			grp group.GroupFact[on.G],
			cIn, sums, multiples, translates, noOne, fIn, rationalValues, constantPair, tIn Fact,
		) {
			pairIn := a.Have(
				"f + f∘c lies in V: f translated by c does, and V is closed under sums",
				"(λs:A. f(s) + f(c * s)) ∈ V",
				By(fIn, cIn, translates.At(f, c), sums.At(f, a.TermAs[Fun[A, Real]]("λs:A. f(c * s)"))))
			k, pairs := a.UnpackAs[Real](constantPair, "k")
			zero := a.Have(
				"k = 0: otherwise (1/k)·(f + f∘c) would be the constant 1 in V",
				"k = &0",
				Derive(func(b *Argument) {
					nonzero := b.SupposeNot()
					ct := group.MulIn.Read(grp).At(b.MemberOf[on.G](c, cIn), b.MemberOf[on.G](t, tIn))
					rationalK := b.Have(
						"k = f(t) + f(c·t) is rational",
						"rational(k)",
						By(
							tIn,
							ct,
							pairs.At(t),
							rationalValues.At(t),
							rationalValues.At(ct),
							rational.RationalAdd.At(f.Apply(t), f.Apply(ct))))
					scaledIn := b.Have(
						"(1/k)·(f + f∘c) lies in V, 1/k being rational",
						"(λs:A. real_inv(k) * (f(s) + f(c * s))) ∈ V",
						By(
							pairIn,
							rationalK,
							rational.RationalInv.At(k),
							multiples.At(b.TermAs[Fun[A, Real]]("λs:A. f(s) + f(c * s)"), b.TermAs[Real]("real_inv(k)"))))
					one := b.Have(
						"and it is 1 on G",
						"∀s:A. s ∈ G.carrier ⇒ real_inv(k) * (f(s) + f(c * s)) = &1",
						Derive(func(d *Argument) {
							s := d.FixAs[A]("s")
							sIn := d.Assume()
							d.Show(
								"f(s) + f(c·s) is k, which is not 0",
								ByArith(sIn, nonzero, pairs.At(s)))
						}))
					b.Show(
						"but V holds no constant 1",
						By(Normalized, noOne, scaledIn, one))
				}))
			a.Show(
				"so f(t) + f(c·t) = k = 0",
				ByArith(tIn, zero, pairs.At(t)))
		}),
})}

// rationalConvolutionClosed — V is closed under convolution with a rational
// function u on G: s ↦ Σ_{a∈T} u(a)·f(a⁻¹·s) lies in V for every finite T
// inside G, by induction on T. Over ∅ it is 0·f, and adding a point x adds
// u(x)·f(x⁻¹·s), the rational multiple u(x) of f translated by x⁻¹.
var rationalConvolutionClosed = rationalConvolutionClosedThm{family.Add(registry.ProofEntry{
	Name: "rationalConvolutionClosed",
	Key:  "prop_9ec84ab69379a1b8",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀V:set(A → real). ∀u f:(A → real).",
		Hypotheses: []string{
			"group_on(G)",
			"finite(G.carrier)",
			"∀g h:(A → real). g ∈ V ∧ h ∈ V ⇒ (λs:A. g(s) + h(s)) ∈ V",
			"∀g:(A → real). ∀r:real. g ∈ V ∧ rational(r) ⇒ (λs:A. r * g(s)) ∈ V",
			"∀g:(A → real). ∀a:A. g ∈ V ∧ a ∈ G.carrier ⇒ (λs:A. g(a * s)) ∈ V",
			"∀a:A. a ∈ G.carrier ⇒ rational(u(a))",
			"f ∈ V",
		},
		Conclusion: "(λs:A. Σ_{a∈G.carrier} u(a) * f(G.inv(a) * s)) ∈ V",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			V *Expr[Set[Fun[A, Real]]],
			u, f *Arrow[A, Real],
			grp group.GroupFact[on.G],
			finite, sums, multiples, translates, rationalWeights, fIn Fact,
		) {
			a.Show(
				"by induction over the finite subsets T of G, one point at a time",
				ByInduction(
					At(
						finite_set.FiniteInductFreshOn.Inst[A](),
						a.TermAs[Fun[Set[A], Bool]]("λT:set(A). (λs:A. Σ_{a∈T} u(a) * f(G.inv(a) * s)) ∈ V"),
						a.TermAs[Fun[A, Bool]]("λy:A. y ∈ G.carrier")),
					finite,
					Case(
						"over ∅ the sum is 0·f, a rational multiple of f",
						Derive(func(b *Argument) {
							empty := b.Have(
								"the empty sum is 0·f(s) at each s",
								"∀s:A. Σ_{a∈∅⟨A:A⟩} u(a) * f(G.inv(a) * s) = &0 * f(s)",
								b.ForEach(func(s *Expr[A]) Action { return ByArith(real_sum.Clauses) }))
							b.Show(
								"so the empty sum is 0·f, which lies in V as 0 is rational",
								By(
									empty,
									fIn,
									multiples.At(f, b.TermAs[Real]("&0")),
									rational.OfNumRational.At(b.TermAs[Nat]("0"))))
						})),
					Case(
						"a point x of G outside T adds u(x)·f(x⁻¹·s), a rational multiple of a translate of f",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							b.FixAs[Set[A]]("T")
							step := b.Conjuncts(
								b.Assume(),
								"the sum over T lies in V",
								"x is not in T",
								"T is finite",
								"x lies in G",
								"T lies in G")
							xInverse := group.InvIn.Read(grp).At(b.MemberOf[on.G](x, step[3]))
							term := b.Have(
								"u(x)·f(x⁻¹·s) lies in V: f translated by x⁻¹, times the rational u(x)",
								"(λs:A. u(x) * f(G.inv(x) * s)) ∈ V",
								By(
									fIn,
									xInverse,
									rationalWeights.At(x),
									translates.At(f, xInverse),
									multiples.At(b.TermAs[Fun[A, Real]]("λs:A. f(G.inv(x) * s)"), u.Apply(x))))
							added := b.Have(
								"the sum over T with x is that term plus the sum over T",
								"∀s:A. "+
									"    Σ_{a∈insert(x, T)} u(a) * f(G.inv(a) * s) = "+
									"    u(x) * f(G.inv(x) * s) + Σ_{a∈T} u(a) * f(G.inv(a) * s)",
								b.ForEach(func(s *Expr[A]) Action { return By(step[1], step[2], real_sum.Clauses) }))
							b.Show(
								"V is closed under sums",
								By(
									added,
									term,
									step[0],
									sums.At(
										b.TermAs[Fun[A, Real]]("λs:A. u(x) * f(G.inv(x) * s)"),
										b.TermAs[Fun[A, Real]]("λs:A. Σ_{a∈T} u(a) * f(G.inv(a) * s)"))))
						}))))
		}),
})}

// realConvolutionCoefficient — the Fourier coefficient of the convolution
// s ↦ Σ_a u(a)·f(a⁻¹·s) of two real functions is the product of their
// coefficients: the embedding of ℝ carries the real convolution to the
// complex convolution of &u and &f, whose coefficient FourierConvolution
// gives.
var realConvolutionCoefficient = realConvolutionCoefficientThm{family.Add(registry.ProofEntry{
	Name: "realConvolutionCoefficient",
	Key:  "prop_67a5f20b62500b2b",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀u f:(A → real). ∀χ:(A → complex).",
		Hypotheses: []string{
			"finite(G.carrier)",
			"group_homomorphism(G, field_units(complex_field_ops), χ)",
		},
		Conclusion: "Σ_{t∈G.carrier} &(Σ_{s∈G.carrier} u(s) * f(G.inv(s) * t)) * χ(t) = " +
			"(Σ_{s∈G.carrier} &(u(s)) * χ(s)) * Σ_{t∈G.carrier} &(f(t)) * χ(t)",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			u, f *Arrow[A, Real],
			χ *Arrow[A, Complex],
			finite, hom Fact,
		) {
			embedded := a.Have(
				"at each t the embedding of ℝ passes through the sum and the products",
				"∀t:A. &(Σ_{s∈G.carrier} u(s) * f(G.inv(s) * t)) = Σ_{s∈G.carrier} &(u(s)) * &(f(G.inv(s) * t))",
				a.ForEach(func(t *Expr[A]) Action {
					return Chain(Simp(Fwd(complex_field.OfRealSum), Fwd(complex_field.OfRealMul)), Refl())
				}))
			a.Show(
				"the coefficient is that of the complex convolution of &u and &f",
				CalcEq(
					Leg(
						a.TermAs[Complex]("Σ_{t∈G.carrier} (Σ_{s∈G.carrier} &(u(s)) * &(f(G.inv(s) * t))) * χ(t)"),
						"the embedding goes into each summand",
						By(embedded, comm_ring.MonoidalAdd.Read(complex_field.CommRing))),
					FinalLeg(
						"the coefficient of a convolution is the product of the coefficients",
						By(
							finite,
							hom,
							group_fourier.FourierConvolution.At(
								G,
								a.TermAs[Fun[A, Complex]]("λs:A. &(u(s))"),
								a.TermAs[Fun[A, Complex]]("λs:A. &(f(s))"),
								χ)))))
		}),
})}

// oddCoefficientSign — a function that changes sign under translation by an
// element c of order dividing two has its nonzero Fourier coefficients only at
// characters with χ(c) = −1: the terms of f∘c and f cancel, so their
// coefficients add up to 0, while translating by c multiplies the coefficient
// by χ(c⁻¹) = χ(c); hence (χ(c) + 1)·f̂(χ) = 0.
var oddCoefficientSign = oddCoefficientSignThm{family.Add(registry.ProofEntry{
	Name: "oddCoefficientSign",
	Key:  "prop_bf6cb1829efbfc5f",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀c:A. ∀f:(A → real). ∀χ:(A → complex).",
		Hypotheses: []string{
			"finite(G.carrier)",
			"c ∈ G.carrier",
			"c * c = G.one",
			"group_homomorphism(G, field_units(complex_field_ops), χ)",
			"∀t:A. t ∈ G.carrier ⇒ f(c * t) = -f(t)",
			"Σ_{t∈G.carrier} &(f(t)) * χ(t) ≠ &0",
		},
		Conclusion: "χ(c) = -&1",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			c *Expr[A],
			f *Arrow[A, Real],
			χ *Arrow[A, Complex],
			finite, cIn, square, hom, odd, nonzero Fact,
		) {
			complexAdd := a.TermAs[Op[Complex]]("complex_add")
			carrier := a.TermAs[Set[A]]("G.carrier")
			coefficient := a.TermAs[Complex]("Σ_{t∈G.carrier} &(f(t)) * χ(t)")
			cancel := a.Have(
				"at each t of G the terms of f∘c and of f cancel",
				"∀t:A. t ∈ G.carrier ⇒ &(f(c * t)) * χ(t) + &(f(t)) * χ(t) = &0",
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					tIn := b.Assume()
					flipped := b.Have(
						"f(c·t) = −f(t), which the embedding of ℝ keeps",
						"&(f(c * t)) = -&(f(t))",
						By(Normalized, tIn, odd.At(t), complex_field.OfRealNeg.At(f.Apply(t))))
					b.Show(
						"so the two terms cancel",
						ByArith(flipped))
				}))
			vanishing := a.Have(
				"so the coefficients of f∘c and of f add up to 0",
				"Σ_{t∈G.carrier} &(f(c * t)) * χ(t) + Σ_{t∈G.carrier} &(f(t)) * χ(t) = &0",
				By(
					finite,
					cancel,
					comm_ring.MonoidalAdd.Read(complex_field.CommRing),
					comm_ring.NeutralAdd.Read(complex_field.CommRing),
					monoidal.Pointwise.At(
						complexAdd,
						a.TermAs[Fun[A, Complex]]("λt:A. &(f(c * t)) * χ(t)"),
						a.TermAs[Fun[A, Complex]]("λt:A. &(f(t)) * χ(t)"),
						carrier),
					monoidal.EqNeutral))
			selfInverse := a.Conjuncts(
				GroupPremises(group_homomorphism.Source.Read(hom), cIn, square, involutionInverse.At(G, c)),
				"c is its own inverse",
				"c·(c·t) = t")[0]
			a.Show(
				"translating by c multiplies the coefficient by "+
					"χ(c⁻¹) = χ(c), so (χ(c) + 1)·f̂(χ) = 0 with f̂(χ) ≠ 0",
				ByArith(
					finite,
					hom,
					cIn,
					selfInverse,
					vanishing,
					nonzero,
					group_fourier.FourierTranslation.At(G, a.TermAs[Fun[A, Complex]]("λs:A. &(f(s))"), χ, c),
					field.MulEqZero.Read(complex_field.Field).At(a.TermAs[Complex]("χ(c) + &1"), coefficient)))
		}),
})}

// realCoefficientsDetermine — a real function on a finite abelian group is
// determined by its Fourier coefficients: where p and q have the same
// coefficients, those of &p − &q vanish, so &p − &q is zero on G by Fourier
// uniqueness, and the embedding of ℝ is one-to-one.
var realCoefficientsDetermine = realCoefficientsDetermineThm{family.Add(registry.ProofEntry{
	Name: "realCoefficientsDetermine",
	Key:  "prop_65049cb7ac21e82d",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀p q:(A → real). ∀t:A.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"finite(G.carrier)",
			"∀ψ:(A → complex). " +
				"    group_character(G, ψ) ⇒ Σ_{s∈G.carrier} &(p(s)) * ψ(s) = Σ_{s∈G.carrier} &(q(s)) * ψ(s)",
			"t ∈ G.carrier",
		},
		Conclusion: "p(t) = q(t)",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			p, q *Arrow[A, Real],
			t *Expr[A],
			abelian abelian_group.AbelianGroupFact[on.G],
			finite, sameCoefficients, tIn Fact,
		) {
			vanish := a.Have(
				"the coefficients of &p − &q all vanish",
				"∀ψ:(A → complex). group_character(G, ψ) ⇒ Σ_{s∈G.carrier} (&(p(s)) - &(q(s))) * ψ(s) = &0",
				Derive(func(b *Argument) {
					ψ := b.FixAs[Fun[A, Complex]]("ψ")
					character := b.Assume()
					regrouped := b.Have(
						"each term of &p − &q, plus that of &q, is that of &p",
						"∀s:A. (&(p(s)) - &(q(s))) * ψ(s) + &(q(s)) * ψ(s) = &(p(s)) * ψ(s)",
						b.ForEach(func(s *Expr[A]) Action { return ByArith() }))
					complexAdd := b.TermAs[Op[Complex]]("complex_add")
					carrier := b.TermAs[Set[A]]("G.carrier")
					b.Show(
						"the coefficient of &p − &q is that of &p less that of &q, and those agree",
						ByArith(
							finite,
							regrouped,
							character,
							sameCoefficients.At(ψ),
							comm_ring.MonoidalAdd.Read(complex_field.CommRing),
							monoidal.Pointwise.At(
								complexAdd,
								b.TermAs[Fun[A, Complex]]("λs:A. (&(p(s)) - &(q(s))) * ψ(s)"),
								b.TermAs[Fun[A, Complex]]("λs:A. &(q(s)) * ψ(s)"),
								carrier),
							monoidal.Congruence.At(
								complexAdd,
								carrier,
								b.TermAs[Fun[A, Complex]]("λs:A. (&(p(s)) - &(q(s))) * ψ(s) + &(q(s)) * ψ(s)"),
								b.TermAs[Fun[A, Complex]]("λs:A. &(p(s)) * ψ(s)"))))
				}))
			a.Show(
				"so &p(t) − &q(t) = 0 by Fourier uniqueness, and the embedding of ℝ is one-to-one",
				ByArith(
					abelian,
					finite,
					vanish,
					tIn,
					group_fourier.FourierUniqueness.At(G, a.TermAs[Fun[A, Complex]]("λs:A. &(p(s)) - &(q(s))"), t),
					complex_field.OfRealInjective.At(p.Apply(t), q.Apply(t))))
		}),
})}

// GroupCmTypeRelationSpace — the space of relations: in a set V of functions
// on a finite abelian group, closed under sums, rational multiples and
// translation, and holding neither the constant 1 nor a difference of two
// distinct CM types, a rational-valued f with f + f∘c constant is zero on the
// group. Were f(t) ≠ 0, some character χ would have
// f̂(χ) ≠ 0, with χ(c) = −1 since f changes sign under c. Lemma C gives CM
// types S, S′ whose difference x has x̂(ψ) ≠ 0 exactly on the kernel class of
// χ, and the rational inverse gives u with û·f̂ = 1 there; y = x ∗ (u ∗ f) lies
// in V and has ŷ = x̂·û·f̂ = x̂ at every character, so y = x on the group.
var GroupCmTypeRelationSpace = groupCmTypeRelationSpaceThm{family.Add(registry.ProofEntry{
	Name: "GroupCmTypeRelationSpace",
	Key:  "prop_7cd87d2a0549f2fd",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀c:A. ∀V:set(A → real). ∀f:(A → real). ∀t:A.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"finite(G.carrier)",
			"c ∈ G.carrier",
			"c * c = G.one",
			"∀g h:(A → real). g ∈ V ∧ h ∈ V ⇒ (λs:A. g(s) + h(s)) ∈ V",
			"∀g:(A → real). ∀r:real. g ∈ V ∧ rational(r) ⇒ (λs:A. r * g(s)) ∈ V",
			"∀g:(A → real). ∀a:A. g ∈ V ∧ a ∈ G.carrier ⇒ (λs:A. g(a * s)) ∈ V",
			"¬(∃g:(A → real). g ∈ V ∧ (∀s:A. s ∈ G.carrier ⇒ g(s) = &1))",
			"¬(∃g:(A → real). ∃S S':set(A). " +
				"        g ∈ V ∧ " +
				"        group_cm_type(G, c, S) ∧ " +
				"        group_cm_type(G, c, S') ∧ " +
				"        S ≠ S' ∧ " +
				"        (∀s:A. s ∈ G.carrier ⇒ g(s) = COND(s ∈ S, &1, &0) - COND(s ∈ S', &1, &0)))",
			"f ∈ V",
			"∀s:A. s ∈ G.carrier ⇒ rational(f(s))",
			"∃k:real. ∀s:A. s ∈ G.carrier ⇒ f(s) + f(c * s) = k",
			"t ∈ G.carrier",
		},
		Conclusion: "f(t) = &0",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			c *Expr[A],
			V *Expr[Set[Fun[A, Real]]],
			f *Arrow[A, Real],
			t *Expr[A],
			abelian abelian_group.AbelianGroupFact[on.G],
			finite, cIn, square, sums, multiples, translates, noOne, noTypeDifference Fact,
			fIn, rationalValues, constantPair, tIn Fact,
		) {
			grp := abelian_group.GroupOn.Read(abelian)
			nonzero := a.SupposeNot()
			odd := a.Have(
				"f changes sign under c",
				"∀s:A. s ∈ G.carrier ⇒ f(c * s) = -f(s)",
				By(grp, cIn, sums, multiples, translates, noOne, fIn, rationalValues, constantPair, relationOdd))
			χ, coefficient := a.ObtainAs[Fun[A, Complex]](
				"some character χ has a nonzero coefficient of f, or f would vanish on G",
				"∃χ:(A → complex). group_character(G, χ) ∧ Σ_{s∈G.carrier} &(f(s)) * χ(s) ≠ &0",
				By(
					abelian,
					finite,
					nonzero,
					tIn,
					group_fourier.FourierUniqueness.At(G, a.TermAs[Fun[A, Complex]]("λs:A. &(f(s))"), t),
					complex_field.OfRealInjective.At(f.Apply(t), a.TermAs[Real]("&0"))))
			coefficientParts := a.Conjuncts(
				coefficient,
				"χ is a character",
				"f's coefficient at χ is not 0")
			character, nonzeroCoefficient := coefficientParts[0], coefficientParts[1]
			minusOne := a.Have(
				"χ(c) = −1, as f changes sign under c",
				"χ(c) = -&1",
				By(
					finite,
					cIn,
					square,
					character,
					odd,
					nonzeroCoefficient,
					group_character.GroupCharacterDef.At(G, χ),
					oddCoefficientSign.At(G, c, f, χ)))
			S, SPrime, types := a.Unpack2As[Set[A], Set[A]](
				GroupPremises(
					abelian, finite, cIn, square, character, minusOne, GroupCmTypeKernelDifference.At(G, c, χ)),
				"S",
				"S'")
			typeParts := a.Conjuncts(
				types,
				"S is a CM type",
				"S′ is a CM type",
				"S and S′ separate exactly the characters with the kernel of χ")
			cmS, cmSPrime, separates := typeParts[0], typeParts[1], typeParts[2]
			u, inverse := a.UnpackAs[Fun[A, Real]](
				GroupPremises(
					finite, rationalValues, character, nonzeroCoefficient, rationalKernelInverse.At(G, f, χ)),
				"u")
			inverseParts := a.Conjuncts(
				inverse,
				"u is rational-valued",
				"û·f̂ = 1 on the kernel class of χ")
			uRational, inverts := inverseParts[0], inverseParts[1]
			g, gDef := a.LetAs[Fun[A, Real]]("g", "λs:A. Σ_{a∈G.carrier} u(a) * f(G.inv(a) * s)")
			gIn := a.Have(
				"g = u ∗ f lies in V",
				"g ∈ V",
				By(
					gDef,
					grp,
					finite,
					sums,
					multiples,
					translates,
					uRational,
					fIn,
					rationalConvolutionClosed.At(G, V, u, f)))
			x, xDef := a.LetAs[Fun[A, Real]]("x", "λs:A. COND(s ∈ S, &1, &0) - COND(s ∈ S', &1, &0)")
			xValues := a.Have(
				"x is 1_S − 1_S′",
				"∀s:A. s ∈ G.carrier ⇒ x(s) = COND(s ∈ S, &1, &0) - COND(s ∈ S', &1, &0)",
				By(Normalized, xDef))
			xRational := a.Have(
				"x takes the rational values 0 and ±1",
				"∀s:A. s ∈ G.carrier ⇒ rational(x(s))",
				By(xDef, rational.OfNumRational, rational.RationalSub))
			y, yDef := a.LetAs[Fun[A, Real]]("y", "λs:A. Σ_{a∈G.carrier} x(a) * g(G.inv(a) * s)")
			yIn := a.Have(
				"y = x ∗ g lies in V",
				"y ∈ V",
				By(
					yDef,
					grp,
					finite,
					sums,
					multiples,
					translates,
					xRational,
					gIn,
					rationalConvolutionClosed.At(G, V, x, g)))
			inG := a.Have(
				"both CM types lie in G",
				"S ⊆ G.carrier ∧ S' ⊆ G.carrier",
				By(cmS, cmSPrime, GroupCmTypeDef))
			sameCoefficients := a.Have(
				"y and x have the same coefficient at every character ψ",
				Statement{
					Binders:    "∀ψ:(A → complex).",
					Hypotheses: []string{"group_character(G, ψ)"},
					Conclusion: "Σ_{s∈G.carrier} &(y(s)) * ψ(s) = Σ_{s∈G.carrier} &(x(s)) * ψ(s)",
				},
				Derive(func(b *Argument) {
					ψ := b.FixAs[Fun[A, Complex]]("ψ")
					characterψ := b.Assume()
					convolved := b.Have(
						"ŷ(ψ) = x̂(ψ)·û(ψ)·f̂(ψ), the coefficient of a convolution being the product of the coefficients",
						"Σ_{s∈G.carrier} &(y(s)) * ψ(s) = "+
							"(Σ_{s∈G.carrier} &(x(s)) * ψ(s)) * "+
							"((Σ_{s∈G.carrier} &(u(s)) * ψ(s)) * Σ_{s∈G.carrier} &(f(s)) * ψ(s))",
						By(
							yDef,
							gDef,
							finite,
							characterψ,
							group_character.GroupCharacterDef.At(G, ψ),
							realConvolutionCoefficient.At(G, x, g, ψ),
							realConvolutionCoefficient.At(G, u, f, ψ)))
					b.Cases(b.Term("∀t:A. t ∈ G.carrier ⇒ (ψ(t) = &1 ⇔ χ(t) = &1)"))
					b.When(
						"ψ has the kernel of χ, where û(ψ)·f̂(ψ) = 1",
						func(d *Argument, sameKernel Fact) {
							d.Show(
								"so ŷ(ψ) = x̂(ψ)",
								ByArith(convolved, characterψ, sameKernel, inverts.At(ψ)))
						})
					b.Otherwise(
						"ψ has another kernel, where Lemma C makes x̂(ψ) vanish",
						func(d *Argument, otherKernel Fact) {
							equalSums := d.Have(
								"ψ sums to the same over S and over S′",
								"Σ_{t∈S} ψ(t) = Σ_{t∈S'} ψ(t)",
								By(otherKernel, characterψ, separates.At(ψ)))
							vanishing := d.Have(
								"so x̂(ψ), the sum over S less the sum over S′, is 0",
								"Σ_{s∈G.carrier} &(x(s)) * ψ(s) = &0",
								ByArith(
									finite,
									inG,
									xValues,
									equalSums,
									indicatorCoefficient.At(d.TermAs[Set[A]]("G.carrier"), ψ, x, S, SPrime)))
							d.Show(
								"and ŷ(ψ) = 0 = x̂(ψ)",
								ByArith(convolved, vanishing))
						})
				}))
			agree := a.Have(
				"so y is 1_S − 1_S′ on G, a real function being determined by its coefficients",
				"∀s:A. s ∈ G.carrier ⇒ y(s) = COND(s ∈ S, &1, &0) - COND(s ∈ S', &1, &0)",
				Derive(func(b *Argument) {
					s := b.FixAs[A]("s")
					sIn := b.Assume()
					b.Show(
						"y(s) = x(s)",
						By(abelian, finite, sameCoefficients, sIn, xValues.At(s), realCoefficientsDetermine.At(G, y, x, s)))
				}))
			distinct := a.Have(
				"S ≠ S′: their sums of χ differ, χ having its own kernel",
				"S ≠ S'",
				By(character, separates.At(χ)))
			a.Show(
				"then y is a difference of two distinct CM types in V",
				By(noTypeDifference, yIn, cmS, cmSPrime, distinct, agree))
		}),
})}
