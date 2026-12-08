// divisor.go — the divisors of a curve over the projective line: integer
// multiplicities on finitely many regular points; the pair O(D) of a
// divisor, the product over its support of the powers P^(−D(P)); and
// its degree, which O(D) shares.

package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/signed_power"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// Divisors
// ---------------------------------------------------------------------------

// CurveDivisorDef — `curve_divisor(L, k, A₀, A₁, A₀₁, D)`: D is a divisor
// of the curve, an integer multiplicity at every pair of subsets of the
// field, nonzero at finitely many pairs and only at regular points.
var CurveDivisorDef = curveDivisorDefThm{family.Define(registry.DefEntry{
	Name:     "CurveDivisorDef",
	Key:      "prop_7330d3b89bfd7e79",
	Const:    "curve_divisor",
	Type:     "ring_ops(A) → set(A) → set(A) → set(A) → set(A) → (prod(set(A), set(A)) → int) → bool",
	Implicit: []string{},
	Bundles:  []string{},
	Reading: "A point is its ideal pair, so a divisor is a function on pairs of subsets; " +
		"at every pair that is not a regular point it is zero. Points that are rational but " +
		"not regular — the cusp of k[u², u³] — carry no multiplicity: their ideals are not " +
		"invertible, so a twist there leaves the invertible pairs and P · P⁻¹ is not O.",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀k:set(A). " +
			"∀A₀:set(A). " +
			"∀A₁:set(A). " +
			"∀A₀₁:set(A). " +
			"∀D:(prod(set(A), set(A)) → int). " +
			"    curve_divisor(R, k, A₀, A₁, A₀₁, D) ⇔ " +
			"    finite(fun_support(int_of_num(0), D)) ∧ " +
			"    (∀P:prod(set(A), set(A)). D(P) ≠ &0 ⇒ biaffine_regular_point(R, k, A₀, A₁, A₀₁, P))",
	},
})}

// CurveDivisorDegreeDef — `curve_divisor_degree(D)`, written deg D: the
// sum of the multiplicities of D over its support.
var CurveDivisorDegreeDef = curveDivisorDegreeDefThm{family.Define(registry.DefEntry{
	Name:  "CurveDivisorDegreeDef",
	Key:   "prop_8c1105a946c38751",
	Const: "curve_divisor_degree",
	Type:  "(prod(set(A), set(A)) → int) → int",
	Equations: []string{
		"∀D:(prod(set(A), set(A)) → int). " +
			"    curve_divisor_degree(D) = int_sum(fun_support(int_of_num(0), D), D)",
	},
})}

// CurveDivisorDegreeIntDegree — the degree of a divisor is the degree of
// its multiplicities as an integer function on pairs: both are the sum of
// the multiplicities over the support.
var CurveDivisorDegreeIntDegree = curveDivisorDegreeIntDegreeThm{family.Add(registry.ProofEntry{
	Name: "CurveDivisorDegreeIntDegree",
	Key:  "prop_f9f54681e4c27ecf",
	Build: family.Theorem("∀D:(prod(set(A), set(A)) → int). curve_divisor_degree(D) = int_degree(D)",
		func(a *Argument, D *Arrow[_LatticePair, Int]) {
			a.Show(
				"both are the sum of the multiplicities over the support",
				Simp(Fwd(CurveDivisorDegreeDef), Fwd(int_sum.IntDegreeDef)),
				Refl())
		}),
})}

// CurveDivisorPairDef — `curve_divisor_pair(L, A₀, A₁, A₀₁, D)`, written
// O(D): the product over the support of D of the powers P^(−D(P)) of its
// points' ideal pairs, P⁻¹ = O(P) taken D(P) times where D(P) > 0 and P
// itself −D(P) times where D(P) < 0, starting from the structure pair. The
// product is a fold over the support, each step multiplying by the power
// at one pair; a pair that is not invertible leaves the product alone, so
// the steps commute on invertible pairs and the fold does not depend on
// an order.
var CurveDivisorPairDef = curveDivisorPairDefThm{family.Define(registry.DefEntry{
	Name:  "CurveDivisorPairDef",
	Key:   "prop_a467d70aa1c02779",
	Const: "curve_divisor_pair",
	Type: "ring_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"set(A) → " +
		"(prod(set(A), set(A)) → int) → " +
		"prod(set(A), set(A))",
	Implicit: []string{},
	Bundles:  []string{},
	Reading: "The fold is determined because its steps commute on the invertible pairs, a " +
		"set holding the structure pair and closed under every step (FiniteRecursionWithin): at an " +
		"invertible P the step multiplies by an invertible power, and products of lattice pairs " +
		"commute and associate. A divisor's support is regular points, where the guard holds. They " +
		"commute only at a curve datum, which MulAssoc and MulComm need; the guard makes a " +
		"non-invertible pair a neutral step, so the steps at any two distinct pairs commute.",
	Equations: []string{
		"∀R:ring_ops(A). ∀A₀:set(A). ∀A₁:set(A). ∀A₀₁:set(A). ∀D:(prod(set(A), set(A)) → int). " +
			"    curve_divisor_pair(R, A₀, A₁, A₀₁, D) = " +
			"    set_fold(λP:prod(set(A), set(A)). λN:prod(set(A), set(A)). " +
			"            COND(invertible_lattice_pair(R, A₀, A₁, A₀₁, P), " +
			"                lattice_pair_mul(R, " +
			"                    A₀, " +
			"                    A₁, " +
			"                    COND(&0 ≤ D(P), " +
			"                        monoid_pow((λX:prod(set(A), set(A)). λY:prod(set(A), set(A)). " +
			"                                lattice_pair_mul(R, A₀, A₁, X, Y)), " +
			"                            (A₀, A₁), " +
			"                            lattice_pair_inverse(R, A₀, A₁, P), " +
			"                            num_of_int(D(P))), " +
			"                        monoid_pow((λX:prod(set(A), set(A)). λY:prod(set(A), set(A)). " +
			"                                lattice_pair_mul(R, A₀, A₁, X, Y)), " +
			"                            (A₀, A₁), " +
			"                            P, " +
			"                            num_of_int(-D(P)))), " +
			"                    N), " +
			"                N), " +
			"        fun_support(int_of_num(0), D), " +
			"        (A₀, A₁))",
	},
})}

// DivisorFoldRecursion — the fold that builds a divisor's pair, over any
// finite set of pairs, starts at O, takes a new pair by its step, and is
// invertible: the steps keep the invertible pairs and commute there.
var DivisorFoldRecursion = divisorFoldRecursionThm{family.Add(registry.ProofEntry{
	Name: "DivisorFoldRecursion",
	Key:  "prop_ee108a14ef41a908",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀D:(prod(set(A), set(A)) → int).",
		Hypotheses: []string{
			"«wcDatum»",
		},
		Conclusion: "set_fold(«divisorStep», ∅, (A₀, A₁)) = (A₀, A₁) ∧ " +
			"(∀P:prod(set(A), set(A)). ∀s:set(prod(set(A), set(A))). " +
			"    finite(s) ∧ P ∉ s ⇒ " +
			"    set_fold(«divisorStep», insert(P, s), (A₀, A₁)) = " +
			"    «divisorStep»(P, set_fold(«divisorStep», s, (A₀, A₁)))) ∧ " +
			"(∀s:set(prod(set(A), set(A))). finite(s) ⇒ «wdInvertible»(set_fold(«divisorStep», s, (A₀, A₁))))",
		Abbrev: Abbrev{
			{Name: "divisorStep", Text: "λP:prod(set(A), set(A)). λN:prod(set(A), set(A)). " +
				"    COND(«wdInvertible»(P), " +
				"        «wdMul»(COND(&0 ≤ D(P), " +
				"                monoid_pow(λX:prod(set(A), set(A)). λY:prod(set(A), set(A)). " +
				"                        lattice_pair_mul(field_ring(L), A₀, A₁, X, Y), " +
				"                    (A₀, A₁), " +
				"                    «wdInverse»(P), " +
				"                    num_of_int(D(P))), " +
				"                monoid_pow(λX:prod(set(A), set(A)). λY:prod(set(A), set(A)). " +
				"                        lattice_pair_mul(field_ring(L), A₀, A₁, X, Y), " +
				"                    (A₀, A₁), " +
				"                    P, " +
				"                    num_of_int(-D(P)))), " +
				"            N), " +
				"        N)"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			D *Arrow[_LatticePair, Int],
			datum Fact,
		) {
			data := a.Conjuncts(
				GroupPremises(datum, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)),
				"the overlap lies in the field",
				"the charts and their overlap are a biaffine datum",
				"k is a subfield",
				"the structure pair is a lattice pair",
				"its ambient is the overlap",
				"the structure pair is invertible",
				"the constants form a field under L's operations",
				"the constants lie in both charts")
			overlapInField, biaffine, structureInvertible := data[0], data[1], data[5]
			O, structure := a.LetAs[_LatticePair]("O", "(A₀, A₁)")
			_, multiplication := a.LetAs[Op[_LatticePair]](
				"mul", "λX:prod(set(A), set(A)). λY:prod(set(A), set(A)). «wdMul»(X, Y)")

			monoid := a.Have(
				"the invertible pairs form a commutative monoid under the product, with O its unit",
				"comm_monoid_on({N:prod(set(A), set(A)) | «wdInvertible»(N)}, mul, O)",
				By(
					multiplication,
					structure,
					overlapInField,
					biaffine,
					invertible_lattice_pair.InvertiblePairsCommMonoid.Read(L).At(A0, A1, A01, t)))

			_, signedPower := a.LetAs[Fun[_LatticePair, _LatticePair]](
				"power",
				"λP:prod(set(A), set(A)). "+
					"    COND(&0 ≤ D(P), "+
					"        monoid_pow(mul, O, «wdInverse»(P), num_of_int(D(P))), "+
					"        monoid_pow(mul, O, P, num_of_int(-D(P))))")
			signedPowers := a.Have(
				"the signed power at an invertible pair is invertible",
				"∀P:prod(set(A), set(A)). «wdInvertible»(P) ⇒ «wdInvertible»(power(P))",
				Derive(func(b *Argument) {
					P := b.FixAs[_LatticePair]("P")
					invertible := b.Assume()
					b.Cases(b.TermAs[Bool]("&0 ≤ D(P)"))
					b.When(
						"a nonnegative multiplicity uses a power of the inverse pair",
						func(c *Argument, nonnegative Fact) {
							c.Show(
								"the inverse pair and all its powers are invertible",
								Simp(Fwd(signedPower)),
								By(
									comm_monoid.PowIn.Read(monoid).AsFact().At(
										c.TermAs[_LatticePair]("«wdInverse»(P)"), c.TermAs[Nat]("num_of_int(D(P))")),
									overlapInField,
									biaffine,
									invertible,
									invertible_lattice_pair.InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, P)))
						})
					b.Otherwise(
						"a negative multiplicity uses a power of the pair itself",
						func(c *Argument, negative Fact) {
							c.Show(
								"this natural power is invertible",
								Simp(Fwd(signedPower)),
								By(comm_monoid.PowIn.Read(monoid).AsFact().At(P, c.TermAs[Nat]("num_of_int(-D(P))")), invertible))
						})
				}))

			step, divisorStep := a.LetAs[Op[_LatticePair]](
				"step",
				"λP:prod(set(A), set(A)). λN:prod(set(A), set(A)). COND(«wdInvertible»(P), mul(power(P), N), N)")
			invertibles, invertiblePairs := a.LetAs[Set[_LatticePair]](
				"invertibles", "{N:prod(set(A), set(A)) | «wdInvertible»(N)}")
			preserves := a.Have(
				"each divisor step preserves the invertible pairs",
				"∀P N:prod(set(A), set(A)). N ∈ invertibles ⇒ step(P, N) ∈ invertibles",
				Derive(func(b *Argument) {
					P, N := b.FixAs[_LatticePair]("P"), b.FixAs[_LatticePair]("N")
					inInvertibles := b.Assume()
					b.Cases(b.TermAs[Bool]("«wdInvertible»(P)"))
					b.When(
						"an invertible P contributes an invertible factor",
						func(c *Argument, invertible Fact) {
							c.Show(
								"the product stays among the invertible pairs",
								Simp(Fwd(invertiblePairs), Fwd(divisorStep)),
								invertiblePairs.Rw(),
								BySets(
									Normalized,
									signedPowers.At(P),
									inInvertibles,
									invertible,
									comm_monoid.OpIn.Read(monoid).AsFact().At(c.TermAs[_LatticePair]("power(P)"), N)))
						})
					b.Otherwise(
						"a noninvertible P has the identity step",
						func(c *Argument, noninvertible Fact) {
							c.Show(
								"the pair stays among the invertible pairs",
								Simp(Fwd(divisorStep)),
								By(inInvertibles))
						})
				}))
			commutes := a.Have(
				"any two divisor steps commute on the invertible pairs",
				"∀P Q N:prod(set(A), set(A)). N ∈ invertibles ⇒ step(P, step(Q, N)) = step(Q, step(P, N))",
				Derive(func(b *Argument) {
					P, Q, N := b.FixAs[_LatticePair]("P"), b.FixAs[_LatticePair]("Q"), b.FixAs[_LatticePair]("N")
					inInvertibles := b.Assume()
					b.Do(invertiblePairs.Rw(), Simp(Fwd(divisorStep)))
					pInvertible := b.Assuming(
						b.Term("«wdInvertible»(P)"),
						"a noninvertible P acts as the identity",
						Derive(func(c *Argument) {
							c.Show(
								"the two orders agree",
								By(c.Hyp("¬«wdInvertible»(P)")))
						}))
					qInvertible := b.Assuming(
						b.Term("«wdInvertible»(Q)"),
						"a noninvertible Q acts as the identity",
						Derive(func(c *Argument) {
							c.Show(
								"the two orders agree",
								By(c.Hyp("¬«wdInvertible»(Q)")))
						}))
					b.Show(
						"the two invertible signed powers interchange",
						BySets(
							Normalized,
							comm_monoid.LeftCommOn.Read(monoid).AsFact().At(
								b.TermAs[_LatticePair]("power(P)"), b.TermAs[_LatticePair]("power(Q)"), N),
							signedPowers.At(P),
							signedPowers.At(Q),
							inInvertibles,
							pInvertible,
							qInvertible))
				}))
			base := a.Have(
				"the structure pair lies in the invertible pairs",
				"O ∈ invertibles",
				invertiblePairs.Rw(),
				BySets(structureInvertible))
			recursion := a.Have(
				"closure and commutation give the finite recursion equations",
				"set_fold(step, ∅, O) = O ∧ "+
					"(∀P:prod(set(A), set(A)). ∀s:set(prod(set(A), set(A))). "+
					"    finite(s) ⇒ "+
					"    set_fold(step, insert(P, s), O) = "+
					"    COND(P ∈ s, set_fold(step, s, O), step(P, set_fold(step, s, O))))",
				By(commutes, preserves, base, cardinality.FiniteRecursionWithin.At(step, O, invertibles)))
			folds := a.Have(
				"every finite fold lies among the invertible pairs",
				"∀s:set(prod(set(A), set(A))). finite(s) ⇒ set_fold(step, s, O) ∈ invertibles",
				Derive(func(b *Argument) {
					b.FixAs[Set[_LatticePair]]("s")
					finite := b.Assume()
					b.Show(
						"induct over the finite set by adjoining a fresh point",
						ByInduction(finite_set.FiniteInductFresh, finite,
							Case(
								"the empty fold is the invertible structure pair",
								Simp(Fwd(recursion)),
								By(base)),
							Case(
								"adjoining a fresh point preserves the invariant",
								Derive(func(c *Argument) {
									P := c.FixAs[_LatticePair]("P")
									c.FixAs[Set[_LatticePair]]("u")
									fresh := c.Assume()
									c.Show(
										"apply the step to the inductively invertible fold",
										Simp(Fwd(recursion)),
										By(preserves.At(P, c.TermAs[_LatticePair]("set_fold(step, u, O)")), fresh))
								}))))
				}))
			a.Show(
				"the fold of the divisor steps starts at O, takes a new pair by its step, and stays invertible",
				Simp(Rev(multiplication), Rev(signedPower), Rev(divisorStep)),
				invertiblePairs.Rw(),
				BySets(Normalized, recursion, folds))
		}),
})}

// DivisorLatticeInvertible — the pair of a divisor is an invertible pair.
var DivisorLatticeInvertible = divisorLatticeInvertibleThm{family.Add(registry.ProofEntry{
	Name: "DivisorLatticeInvertible",
	Key:  "prop_a040adc45cea588e",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀D:(prod(set(A), set(A)) → int).",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdDivisor»(D)",
		},
		Conclusion: "«wdInvertible»(«wdDivisorPair»(D))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			D *Arrow[_LatticePair, Int],
			h Fact,
		) {
			given := a.Conjuncts(
				h,
				"the curve datum",
				"D is a divisor")
			support := a.TermAs[Set[_LatticePair]]("fun_support(int_of_num(0), D)")
			fold := a.Conjuncts(
				GroupPremises(given[0], DivisorFoldRecursion.Read(L).At(k, A0, A1, A01, t, D)),
				"the empty fold is O",
				"a new pair applies its step to the fold before it",
				"every finite fold is invertible")
			a.Show(
				"O(D) is the fold over the finite support, so it is invertible",
				Unfold(CurveDivisorPairDef),
				By(
					given[1],
					CurveDivisorDef.At(a.TermAs[RingOps[A]]("field_ring(L)"), k, A0, A1, A01, D),
					fold[2].At(support)))
		}),
})}

// DivisorLatticeProduct — the pair of an integer function with finite
// support at invertible pairs is invertible, and it is the product over
// the support of the powers P^(−D(P)): the fold that defines it and the
// product take each new pair by the same factor, so the two agree on
// every finite set of invertible pairs.
var DivisorLatticeProduct = divisorLatticeProductThm{family.Add(registry.ProofEntry{
	Name: "DivisorLatticeProduct",
	Key:  "prop_6ced03c701e39394",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀D:(prod(set(A), set(A)) → int).",
		Hypotheses: []string{
			"«wcDatum»",
			"finite(fun_support(int_of_num(0), D))",
			"∀P:prod(set(A), set(A)). D(P) ≠ 0 ⇒ «wdInvertible»(P)",
		},
		Conclusion: "«wdInvertible»(«wdDivisorPair»(D)) ∧ " +
			"«wdDivisorPair»(D) = " +
			"module_sum(«wdMul», " +
			"    (A₀, A₁), " +
			"    fun_support(int_of_num(0), D), " +
			"    λP:prod(set(A), set(A)). «pairPower»(P, D(P)))",
		Abbrev: Abbrev{
			{Name: "invertiblePairs", Text: "{N:prod(set(A), set(A)) | «wdInvertible»(N)}"},
			{Name: "pairPower", Text: "λP:prod(set(A), set(A)). λn:int. " +
				"    COND(&0 ≤ n, " +
				"        monoid_pow(«wdMul», (A₀, A₁), «wdInverse»(P), num_of_int(n)), " +
				"        monoid_pow(«wdMul», (A₀, A₁), P, num_of_int(-n)))"},
			{Name: "divisorStep", Text: "λP:prod(set(A), set(A)). λN:prod(set(A), set(A)). " +
				"    COND(«wdInvertible»(P), «wdMul»(«pairPower»(P, D(P)), N), N)"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			D *Arrow[_LatticePair, Int],
			curve, finiteSupport, invertibleSupport Fact,
		) {
			data := a.Conjuncts(
				GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)),
				"the overlap lies in the field",
				"the charts and their overlap are a biaffine datum",
				"k is a subfield",
				"the structure pair is a lattice pair",
				"its ambient is the overlap",
				"the structure pair is invertible",
				"the constants form a field under L's operations",
				"the constants lie in both charts")
			overlapInField, biaffine := data[0], data[1]
			monoid := a.Have(
				"the invertible pairs form a commutative monoid "+
					"under the product, with the structure pair its unit",
				"comm_monoid_on(«invertiblePairs», «wdMul», (A₀, A₁))",
				By(
					overlapInField,
					biaffine,
					invertible_lattice_pair.InvertiblePairsCommMonoid.Read(L).At(A0, A1, A01, t)))
			powers := a.Have(
				"every integer power of an invertible pair is invertible",
				"∀P:prod(set(A), set(A)). «wdInvertible»(P) ⇒ ∀n:int. «pairPower»(P, n) ∈ «invertiblePairs»",
				Derive(func(b *Argument) {
					P := b.FixAs[_LatticePair]("P")
					invertible := b.Assume()
					inverse := b.Conjuncts(
						GroupPremises(
							overlapInField,
							biaffine,
							invertible,
							invertible_lattice_pair.InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, P)),
						"the inverse pair is invertible",
						"P times its inverse is the structure pair",
						"the inverse of the inverse is P")
					b.Show(
						"P and its inverse are inverse members of the monoid",
						By(
							invertible,
							inverse[0],
							inverse[1],
							Read(signed_power.SignedPowerLaws, monoid).At(P, b.TermAs[_LatticePair]("«wdInverse»(P)"))))
				}))
			fold := a.Conjuncts(
				GroupPremises(curve, DivisorFoldRecursion.Read(L).At(k, A0, A1, A01, t, D)),
				"the empty fold is the structure pair",
				"a new pair applies its step to the fold before it",
				"every finite fold is invertible")
			term := a.TermAs[Fun[_LatticePair, _LatticePair]]("λP:prod(set(A), set(A)). «pairPower»(P, D(P))")
			support := a.TermAs[Set[_LatticePair]]("fun_support(int_of_num(0), D)")
			invertible := a.Have(
				"the fold over the finite support is invertible",
				"«wdInvertible»(set_fold(«divisorStep», fun_support(int_of_num(0), D), (A₀, A₁)))",
				By(finiteSupport, fold[2].At(support)))
			value := a.Have(
				"the fold and the product agree on every finite set of invertible pairs, the support among them",
				"set_fold(«divisorStep», fun_support(int_of_num(0), D), (A₀, A₁)) = "+
					"module_sum(«wdMul», "+
					"    (A₀, A₁), "+
					"    fun_support(int_of_num(0), D), "+
					"    λP:prod(set(A), set(A)). «pairPower»(P, D(P)))",
				ByInduction(
					finite_set.FiniteInductFreshOn.At(
						a.TermAs[Set[Set[_LatticePair]]](
							"λu:set(prod(set(A), set(A))). "+
								"    set_fold(«divisorStep», u, (A₀, A₁)) = "+
								"    module_sum(«wdMul», (A₀, A₁), u, λP:prod(set(A), set(A)). «pairPower»(P, D(P)))"),
						a.TermAs[Set[_LatticePair]]("λP:prod(set(A), set(A)). «wdInvertible»(P)"),
						support),
					finiteSupport,
					invertibleSupport,
					functions.InFunSupport,
					Case(
						"the empty fold and the empty product are the structure pair",
						By(fold[0], finite_sum.ModuleSumEmpty)),
					Case(
						"a new pair multiplies both by its power",
						Derive(func(c *Argument) {
							P := c.FixAs[_LatticePair]("P")
							u := c.FixAs[Set[_LatticePair]]("u")
							carried := c.Conjuncts(
								c.Assume(),
								"the fold and the product agree on u",
								"P is a new pair of u",
								"u is finite",
								"P is invertible",
								"the pairs of u are invertible")
							agree, fresh, finite, invertible, onU := carried[0], carried[1], carried[2], carried[3], carried[4]
							powersOnU := c.Have(
								"the powers of a pair of u are invertible",
								"∀Q:prod(set(A), set(A)). Q ∈ u ⇒ «pairPower»(Q, D(Q)) ∈ «invertiblePairs»",
								Derive(func(d *Argument) {
									Q := d.FixAs[_LatticePair]("Q")
									inU := d.Assume()
									d.Show(
										"Q is invertible",
										By(inU, onU.At(Q), powers.At(Q)))
								}))
							stepped := c.Have(
								"the fold takes P by its step",
								"set_fold(«divisorStep», insert(P, u), (A₀, A₁)) = "+
									"«wdMul»(«pairPower»(P, D(P)), set_fold(«divisorStep», u, (A₀, A₁)))",
								By(fresh, finite, invertible, fold[1].At(P, u)))
							power := c.Have(
								"the power at P is invertible",
								"«pairPower»(P, D(P)) ∈ «invertiblePairs»",
								By(invertible, powers.At(P)))
							taken := c.Have(
								"the product takes P by its power",
								"module_sum(«wdMul», (A₀, A₁), insert(P, u), λQ:prod(set(A), set(A)). «pairPower»(Q, D(Q))) = "+
									"«wdMul»(«pairPower»(P, D(P)), "+
									"    module_sum(«wdMul», (A₀, A₁), u, λQ:prod(set(A), set(A)). «pairPower»(Q, D(Q))))",
								By(fresh, finite, power, powersOnU, Read(finite_sum.ModuleSumInsert, monoid).At(u, P, term)))
							c.Show(
								"both take the factor at P",
								By(agree, stepped, taken))
						}))))
			a.Show(
				"the pair of D is the fold over its support, the invertible pair that is the product",
				Unfold(CurveDivisorPairDef),
				By(invertible, value))
		}),
})}

// DivisorLatticeDegree — the pair of a divisor has the divisor's degree.
var DivisorLatticeDegree = divisorLatticeDegreeThm{family.Add(registry.ProofEntry{
	Name: "DivisorLatticeDegree",
	Key:  "prop_1723202762a2d797",
	Reading: "A point counts with degree one because its ideal pair is invertible " +
		"with residue field k: deg O(P) = deg O + 1 (DegreeTwist), so deg P = −1 and " +
		"deg P^(−n) = n by additivity. At a point of higher residue degree the count " +
		"would be that degree; the divisors here are on rational points.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀D:(prod(set(A), set(A)) → int).",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdDivisor»(D)",
		},
		Conclusion: "«wdDegree»(«wdDivisorPair»(D)) = curve_divisor_degree(D)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			D *Arrow[_LatticePair, Int],
			h Fact,
		) {
			given := a.Conjuncts(
				h,
				"the curve datum",
				"D is a divisor")
			data := a.Conjuncts(
				GroupPremises(given[0], algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)),
				"the overlap lies in the field",
				"the charts and their overlap are a biaffine datum",
				"k is a subfield",
				"the structure pair is a lattice pair",
				"its ambient is the overlap",
				"the structure pair is invertible",
				"the constants form a field under L's operations",
				"the constants lie in both charts")
			overlapInField, biaffine, structureInvertible := data[0], data[1], data[5]
			O, structure := a.LetAs[_LatticePair]("O", "(A₀, A₁)")
			_, multiplication := a.LetAs[Op[_LatticePair]](
				"mul", "λX:prod(set(A), set(A)). λY:prod(set(A), set(A)). «wdMul»(X, Y)")

			monoid := a.Have(
				"the invertible pairs form a commutative monoid under the product, with O its unit",
				"comm_monoid_on({N:prod(set(A), set(A)) | «wdInvertible»(N)}, mul, O)",
				By(
					multiplication,
					structure,
					overlapInField,
					biaffine,
					invertible_lattice_pair.InvertiblePairsCommMonoid.Read(L).At(A0, A1, A01, t)))

			powers := a.Have(
				"the degree of a natural power of an invertible pair is the exponent times its degree",
				Statement{
					Binders:    "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{"«wdInvertible»(P)"},
					Conclusion: "∀n:num. «wdDegree»(monoid_pow(mul, O, P, n)) = int_of_num(n) * «wdDegree»(P)",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[_LatticePair]("P")
					invertible := b.Assume()
					n := b.FixAs[Nat]("n")
					b.Induct(n)
					b.Base(
						"the zeroth power is O, of degree zero",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						ByArith(structure, DegreeStructure.Read(L).At(k, A0, A1, A01)))
					b.Step(
						"adjoin one invertible factor and add its degree",
						func(c *Argument, ih Fact) {
							naturalPower := c.TermAs[_LatticePair]("monoid_pow(mul, O, P, n)")
							degree := c.TermAs[Int]("«wdDegree»(P)")
							powerInvertible := c.Have(
								"the power is invertible, a power in the monoid of invertible pairs",
								"«wdInvertible»(monoid_pow(mul, O, P, n))",
								By(comm_monoid.PowIn.Read(monoid).AsFact().At(P, c.TermAs[Nat]("n")), invertible))
							c.Show(
								"the successor's degree is the degree of P plus that of the power",
								Simp(Fwd(comm_monoid.MonoidPowDef)),
								ByArith(
									multiplication,
									invertible,
									powerInvertible,
									ih,
									given[0],
									DegreeAdditive.Read(L).At(k, A0, A1, A01, t, P, naturalPower),
									int_embed.OfNumSuc.At(c.TermAs[Nat]("n")),
									int_real_lift.RightDistrib.At(c.TermAs[Int]("n"), c.TermAs[Int]("&1"), degree)))
						})
				}))

			pointDegrees := a.Have(
				"a regular point has degree minus one and its inverse has degree one",
				Statement{
					Binders:    "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{"«wdPoint»(P)"},
					Conclusion: "«wdInvertible»(P) ∧ " +
						"«wdInvertible»(«wdInverse»(P)) ∧ " +
						"«wdDegree»(P) = -&1 ∧ " +
						"«wdDegree»(«wdInverse»(P)) = &1",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[_LatticePair]("P")
					regular := b.Assume()
					ring := b.TermAs[RingOps[A]]("field_ring(L)")
					invertible := b.Have(
						"the regular point is invertible",
						"«wdInvertible»(P)",
						By(regular, lattice_pair_twist.BiaffineRegularPointDef.At(ring, k, A0, A1, A01, P)))
					inverse := b.TermAs[_LatticePair]("«wdInverse»(P)")
					inverseInvertible := b.Have(
						"its inverse is invertible",
						"«wdInvertible»(«wdInverse»(P))",
						By(
							overlapInField,
							biaffine,
							invertible,
							invertible_lattice_pair.InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, P)))
					inverseDegree := b.Have(
						"twisting O shows that the inverse point has degree one",
						"«wdDegree»(«wdInverse»(P)) = &1",
						Derive(func(c *Argument) {
							twist := c.Have(
								"the product of the inverse point with O raises degree by one",
								"«wdDegree»(«wdMul»(«wdInverse»(P), O)) = «wdDegree»(O) + &1",
								By(
									given[0],
									structureInvertible,
									regular,
									DegreeTwist.Read(L).At(k, A0, A1, A01, t, O, P),
									lattice_pair_twist.LatticePairTwistDef.At(ring, A0, A1, O, P)))
							c.Show(
								"cancel the degree of O from product additivity",
								ByArith(
									twist,
									given[0],
									structureInvertible,
									inverseInvertible,
									DegreeAdditive.Read(L).At(k, A0, A1, A01, t, inverse, O)))
						}))
					degree := b.Have(
						"the point's degree is the negative of its inverse's",
						"«wdDegree»(P) = -&1",
						ByArith(inverseDegree, given[0], invertible, DegreeInverse.Read(L).At(k, A0, A1, A01, t, P)))
					b.Show(
						"both degree values and invertibility statements hold",
						By(invertible, inverseInvertible, degree, inverseDegree))
				}))

			_, signedPower := a.LetAs[Fun[_LatticePair, _LatticePair]](
				"power",
				"λP:prod(set(A), set(A)). "+
					"    COND(&0 ≤ D(P), "+
					"        monoid_pow(mul, O, «wdInverse»(P), num_of_int(D(P))), "+
					"        monoid_pow(mul, O, P, num_of_int(-D(P))))")
			signedDegrees := a.Have(
				"the signed factor at a regular point is invertible and has its multiplicity as degree",
				"∀P:prod(set(A), set(A)). «wdPoint»(P) ⇒ «wdInvertible»(power(P)) ∧ «wdDegree»(power(P)) = D(P)",
				Derive(func(b *Argument) {
					P := b.FixAs[_LatticePair]("P")
					regular := b.Assume()
					b.Cases(b.TermAs[Bool]("&0 ≤ D(P)"))
					b.When(
						"a nonnegative multiplicity uses the inverse point",
						func(c *Argument, nonnegative Fact) {
							c.Show(
								"a power of the invertible, degree-one inverse is invertible and has degree D(P)",
								Simp(Fwd(signedPower)),
								ByArith(
									powers.At(c.TermAs[_LatticePair]("«wdInverse»(P)"), c.TermAs[Nat]("num_of_int(D(P))")),
									comm_monoid.PowIn.Read(monoid).AsFact().At(
										c.TermAs[_LatticePair]("«wdInverse»(P)"), c.TermAs[Nat]("num_of_int(D(P))")),
									pointDegrees.At(P),
									regular,
									nonnegative,
									int_embed.NumOfIntSection.At(c.TermAs[Int]("D(P)"))))
						})
					b.Otherwise(
						"a negative multiplicity uses the point itself",
						func(c *Argument, negative Fact) {
							nonnegative := c.Have(
								"the negated multiplicity is nonnegative",
								"&0 ≤ -D(P)",
								ByArith(negative))
							c.Show(
								"the power is invertible, and the degree minus one cancels the sign of the exponent",
								Simp(Fwd(signedPower)),
								ByArith(
									powers.At(P, c.TermAs[Nat]("num_of_int(-D(P))")),
									comm_monoid.PowIn.Read(monoid).AsFact().At(P, c.TermAs[Nat]("num_of_int(-D(P))")),
									pointDegrees.At(P),
									regular,
									nonnegative,
									int_embed.NumOfIntSection.At(c.TermAs[Int]("-D(P)"))))
						})
				}))

			_, divisorStep := a.LetAs[Op[_LatticePair]](
				"step",
				"λP:prod(set(A), set(A)). λN:prod(set(A), set(A)). COND(«wdInvertible»(P), mul(power(P), N), N)")
			fold := a.Conjuncts(
				a.Have(
					"the fold of the steps starts at O, takes a new pair by its step, and stays invertible",
					"set_fold(step, ∅, O) = O ∧ "+
						"(∀P:prod(set(A), set(A)). ∀s:set(prod(set(A), set(A))). "+
						"    finite(s) ∧ P ∉ s ⇒ set_fold(step, insert(P, s), O) = step(P, set_fold(step, s, O))) ∧ "+
						"(∀s:set(prod(set(A), set(A))). finite(s) ⇒ «wdInvertible»(set_fold(step, s, O)))",
					Simp(Fwd(divisorStep), Fwd(signedPower), Fwd(multiplication), Fwd(structure)),
					By(given[0], DivisorFoldRecursion.Read(L).At(k, A0, A1, A01, t, D))),
				"the empty fold is O",
				"a new pair applies its step to the fold before it",
				"every finite fold is invertible")
			support, supportSet := a.LetAs[Set[_LatticePair]]("support", "fun_support(int_of_num(0), D)")
			supportData := a.Have(
				"the divisor has finite support consisting of regular points",
				"finite(support) ∧ (∀P:prod(set(A), set(A)). P ∈ support ⇒ «wdPoint»(P))",
				BySets(
					Normalized,
					supportSet,
					given[1],
					CurveDivisorDef.At(a.TermAs[RingOps[A]]("field_ring(L)"), k, A0, A1, A01, D)))
			degrees := a.Have(
				"a fold over part of the support has degree the sum of its multiplicities",
				Statement{
					Binders:    "∀s:set(prod(set(A), set(A))).",
					Hypotheses: []string{"finite(s)"},
					Conclusion: "s ⊆ support ⇒ «wdDegree»(set_fold(step, s, O)) = sum(s, D)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Set[_LatticePair]]("s")
					finite := b.Assume()
					b.Show(
						"induct by adjoining a fresh support point",
						ByInduction(finite_set.FiniteInductFresh, finite,
							Case(
								"the empty fold is O and the empty sum is zero",
								Derive(func(c *Argument) {
									c.Assume()
									c.Show(
										"the empty fold has degree zero",
										Simp(Fwd(fold[0]), Fwd(int_sum.IntSumClauses)),
										By(Normalized, structure, DegreeStructure.Read(L).At(k, A0, A1, A01)))
								})),
							Case(
								"adjoining a fresh point adds its multiplicity to the degree",
								Derive(func(c *Argument) {
									P := c.FixAs[_LatticePair]("P")
									u := c.FixAs[Set[_LatticePair]]("u")
									fresh := c.Assume()
									included := c.Assume()
									inSupport := c.Have(
										"the previous set and the new point lie in the support",
										"u ⊆ support ∧ P ∈ support",
										BySets(included))
									previous := c.Have(
										"the induction hypothesis applies to the previous support subset",
										"«wdDegree»(set_fold(step, u, O)) = sum(u, D)",
										By(fresh, inSupport))
									points := c.Conjuncts(
										supportData,
										"the support is finite",
										"every support point is regular")
									factor := c.Have(
										"the new factor is invertible and has degree D(P)",
										"«wdInvertible»(P) ∧ «wdInvertible»(power(P)) ∧ «wdDegree»(power(P)) = D(P)",
										By(inSupport, points[1].At(P), pointDegrees.At(P), signedDegrees.At(P)))
									oldFold := c.TermAs[_LatticePair]("set_fold(step, u, O)")
									oldInvertible := c.Have(
										"the previous fold is invertible",
										"«wdInvertible»(set_fold(step, u, O))",
										By(fresh, fold[2].At(u)))
									stepDegree := c.Have(
										"the new step adds D(P) to the previous degree",
										"«wdDegree»(step(P, set_fold(step, u, O))) = D(P) + sum(u, D)",
										Derive(func(d *Argument) {
											active := d.Have(
												"the guard is true at this support point",
												"step(P, set_fold(step, u, O)) = mul(power(P), set_fold(step, u, O))",
												By(Normalized, divisorStep, factor))
											product := d.Have(
												"product additivity computes the new degree",
												"«wdDegree»(mul(power(P), set_fold(step, u, O))) = D(P) + sum(u, D)",
												ByArith(
													Normalized,
													multiplication,
													given[0],
													factor,
													oldInvertible,
													previous,
													DegreeAdditive.Read(L).At(k, A0, A1, A01, t, d.TermAs[_LatticePair]("power(P)"), oldFold)))
											d.Show(
												"replace the guarded step by its active product",
												By(Normalized, active, product))
										}))
									c.Show(
										"the fresh insertion adds D(P) to the degree",
										Simp(Fwd(fold[1]), Fwd(int_sum.IntSumClauses)),
										By(stepDegree, fresh))
								}))))
				}))
			degree := a.Have(
				"the fold over the whole support has the required degree",
				"«wdDegree»(set_fold(step, support, O)) = sum(support, D)",
				By(supportData, degrees.At(support), set_order.SubsetRefl.At(support)))
			pair := a.Have(
				"the divisor pair is the guarded fold over its support",
				"«wdDivisorPair»(D) = set_fold(step, support, O)",
				By(
					multiplication,
					signedPower,
					divisorStep,
					supportSet,
					structure,
					CurveDivisorPairDef.At(a.TermAs[RingOps[A]]("field_ring(L)"), A0, A1, A01, D)))
			divisorDegree := a.Have(
				"the divisor degree is the sum over the same support",
				"curve_divisor_degree(D) = sum(support, D)",
				By(supportSet, CurveDivisorDegreeDef.At(D)))
			a.Show(
				"the divisor pair and divisor have the same degree",
				By(Normalized, pair, divisorDegree, degree))
		}),
})}

// DivisorLatticeAdd — the sum of two divisors is a divisor, and its pair
// is the product of their pairs.
var DivisorLatticeAdd = divisorLatticeAddThm{family.Add(registry.ProofEntry{
	Name: "DivisorLatticeAdd",
	Key:  "prop_554d34b0eb56ec1e",
	Reading: "The support of D + E may be smaller than the union of the " +
		"supports, where multiplicities cancel; there the two powers P^(−a) " +
		"and P^a multiply to O (InvertibleLatticeInverse), which is why the " +
		"product is computed over the union and the cancelled points drop out.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀D E:(prod(set(A), set(A)) → int).",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdDivisor»(D)",
			"«wdDivisor»(E)",
		},
		Conclusion: "«wdDivisor»(λP:prod(set(A), set(A)). D(P) + E(P)) ∧ " +
			"«wdDivisorPair»(λP:prod(set(A), set(A)). D(P) + E(P)) = " +
			"«wdMul»(«wdDivisorPair»(D), «wdDivisorPair»(E))",
		Abbrev: Abbrev{
			{Name: "invertiblePairs", Text: "{N:prod(set(A), set(A)) | «wdInvertible»(N)}"},
			{Name: "pairPower", Text: "λP:prod(set(A), set(A)). λn:int. " +
				"    COND(&0 ≤ n, " +
				"        monoid_pow(«wdMul», (A₀, A₁), «wdInverse»(P), num_of_int(n)), " +
				"        monoid_pow(«wdMul», (A₀, A₁), P, num_of_int(-n)))"},
			{Name: "supports", Text: "fun_support(int_of_num(0), D) ∪ fun_support(int_of_num(0), E)"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			D, E *Arrow[_LatticePair, Int],
			curve, divD, divE Fact,
		) {
			data := a.Conjuncts(
				GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)),
				"the overlap lies in the field",
				"the charts and their overlap are a biaffine datum",
				"k is a subfield",
				"the structure pair is a lattice pair",
				"its ambient is the overlap",
				"the structure pair is invertible",
				"the constants form a field under L's operations",
				"the constants lie in both charts")
			overlapInField, biaffine := data[0], data[1]
			monoid := a.Have(
				"the invertible pairs form a commutative monoid "+
					"under the product, with the structure pair its unit",
				"comm_monoid_on(«invertiblePairs», «wdMul», (A₀, A₁))",
				By(
					overlapInField,
					biaffine,
					invertible_lattice_pair.InvertiblePairsCommMonoid.Read(L).At(A0, A1, A01, t)))
			powers := a.Have(
				"at an invertible pair the integer powers follow the signed power laws",
				Statement{
					Binders:    "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{"«wdInvertible»(P)"},
					Conclusion: "«pairPower»(P, int_of_num(0)) = (A₀, A₁) ∧ " +
						"(∀n:int. «pairPower»(P, n) ∈ «invertiblePairs») ∧ " +
						"(∀i j:int. «pairPower»(P, i + j) = «wdMul»(«pairPower»(P, i), «pairPower»(P, j)))",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[_LatticePair]("P")
					invertible := b.Assume()
					inverse := b.Conjuncts(
						GroupPremises(
							data[0],
							data[1],
							invertible,
							invertible_lattice_pair.InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, P)),
						"the inverse pair is invertible",
						"P times its inverse is the structure pair",
						"the inverse of the inverse is P")
					b.Show(
						"P and its inverse are inverse members of the monoid",
						By(
							invertible,
							inverse[0],
							inverse[1],
							Read(signed_power.SignedPowerLaws, monoid).At(P, b.TermAs[_LatticePair]("«wdInverse»(P)"))))
				}))
			divisorD := a.Conjuncts(
				a.Unfolded(divD, CurveDivisorDef),
				"the support of D is finite",
				"its pairs are regular points")
			divisorE := a.Conjuncts(
				a.Unfolded(divE, CurveDivisorDef),
				"the support of E is finite",
				"its pairs are regular points")
			supportD := a.TermAs[Set[_LatticePair]]("fun_support(int_of_num(0), D)")
			supportE := a.TermAs[Set[_LatticePair]]("fun_support(int_of_num(0), E)")
			supports := a.TermAs[Set[_LatticePair]]("«supports»")
			finiteSupports := a.Have(
				"the two supports together are finite",
				"finite(«supports»)",
				By(divisorD[0], divisorE[0], finite_set.FiniteUnion.At(supportD, supportE)))
			inD := a.Have(
				"they hold the support of D",
				"∀P:prod(set(A), set(A)). D(P) ≠ 0 ⇒ P ∈ «supports»",
				BySets())
			inE := a.Have(
				"and the support of E",
				"∀P:prod(set(A), set(A)). E(P) ≠ 0 ⇒ P ∈ «supports»",
				BySets())
			inSum := a.Have(
				"and the support of D + E, whose coefficient vanishes where both do",
				"∀P:prod(set(A), set(A)). D(P) + E(P) ≠ 0 ⇒ P ∈ «supports»",
				Derive(func(b *Argument) {
					b.FixAs[_LatticePair]("P")
					nonzero := b.Assume()
					off := b.SupposeNot()
					vanishes := b.Have(
						"off the two supports both coefficients vanish",
						"D(P) = 0 ∧ E(P) = 0",
						BySets(off))
					b.Show(
						"so their sum vanishes",
						ByArith(nonzero, vanishes))
				}))
			regularPoints := a.Have(
				"the pairs of the two supports are regular points",
				"∀P:prod(set(A), set(A)). P ∈ «supports» ⇒ «wdPoint»(P)",
				a.ForEach(func(P *Expr[_LatticePair]) Action {
					return BySets(divisorD[1].At(P), divisorE[1].At(P))
				}))
			sumSupport := a.TermAs[Set[_LatticePair]](
				"fun_support(int_of_num(0), λP:prod(set(A), set(A)). D(P) + E(P))")
			part := a.Have(
				"the support of the sum lies in the union",
				"fun_support(int_of_num(0), λP:prod(set(A), set(A)). D(P) + E(P)) ⊆ «supports»",
				BySets(inSum))
			divisor := a.Have(
				"the sum has finite support at regular points",
				"«wdDivisor»(λP:prod(set(A), set(A)). D(P) + E(P))",
				Unfold(CurveDivisorDef),
				By(finiteSupports, part, regularPoints, inSum, finite_set.FiniteSubset.At(sumSupport, supports)))
			invertibleSupport := a.Have(
				"every nonzero coefficient of a divisor occurs at an invertible pair",
				Statement{Binders: "∀F:(prod(set(A), set(A)) → int).",
					Hypotheses: []string{"«wdDivisor»(F)"},
					Conclusion: "finite(fun_support(int_of_num(0), F)) ∧ " +
						"(∀P:prod(set(A), set(A)). F(P) ≠ 0 ⇒ «wdInvertible»(P))"},
				Derive(func(b *Argument) {
					b.FixAs[Fun[_LatticePair, Int]]("F")
					points := b.Unfolded(b.Assume(), CurveDivisorDef)
					b.Show(
						"regular points are invertible",
						By(points, lattice_pair_twist.BiaffineRegularPointDef))
				}))

			laws := a.Have(
				"at each point of the two supports the power reads its integer additively",
				Statement{
					Binders: "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"P ∈ «supports»",
					},
					Conclusion: "(∀n:int. «pairPower»(P, n) ∈ «invertiblePairs») ∧ " +
						"«pairPower»(P, int_of_num(0)) = (A₀, A₁) ∧ " +
						"(∀i j:int. «pairPower»(P, i + j) = «wdMul»(«pairPower»(P, i), «pairPower»(P, j)))",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[_LatticePair]("P")
					inSupports := b.Assume()
					b.Show(
						"each is a regular point",
						By(inSupports, regularPoints.At(P), lattice_pair_twist.BiaffineRegularPointDef, powers.At(P)))
				}))
			sum := a.TermAs[Fun[_LatticePair, Int]]("λP:prod(set(A), set(A)). D(P) + E(P)")
			intAdd := a.TermAs[Fun2[Int, Int, Int]]("int_add")
			intZero := a.TermAs[Int]("0")
			pair := a.Have(
				"the pair of D + E is the product of the two pairs",
				"«wdDivisorPair»(λP:prod(set(A), set(A)). D(P) + E(P)) = "+
					"«wdMul»(«wdDivisorPair»(D), «wdDivisorPair»(E))",
				CalcEq(
					Leg(
						a.TermAs[_LatticePair](
							"module_sum(«wdMul», "+
								"    (A₀, A₁), "+
								"    fun_support(int_of_num(0), λP:prod(set(A), set(A)). D(P) + E(P)), "+
								"    λP:prod(set(A), set(A)). «pairPower»(P, D(P) + E(P)))"),
						"the pair of the divisor D + E is the product of its powers",
						By(
							curve,
							divisor,
							invertibleSupport.At(sum),
							DivisorLatticeProduct.Read(L).At(k, A0, A1, A01, t, sum))),
					Leg(
						a.TermAs[_LatticePair](
							"«wdMul»(module_sum(«wdMul», "+
								"        (A₀, A₁), "+
								"        fun_support(int_of_num(0), D), "+
								"        λP:prod(set(A), set(A)). «pairPower»(P, D(P))), "+
								"    module_sum(«wdMul», "+
								"        (A₀, A₁), "+
								"        fun_support(int_of_num(0), E), "+
								"        λP:prod(set(A), set(A)). «pairPower»(P, E(P))))"),
						"the sum over the supports splits",
						By(
							finiteSupports,
							inD,
							inE,
							laws,
							finite_sum.SupportSumAdditive.Read(monoid).At(
								supports, intAdd, intZero, D, E, a.TermAs[Fun2[_LatticePair, Int, _LatticePair]]("«pairPower»")))),
					FinalLeg(
						"the two products are the pairs of D and E",
						By(
							curve,
							divD,
							divE,
							invertibleSupport.At(D),
							invertibleSupport.At(E),
							DivisorLatticeProduct.Read(L).At(k, A0, A1, A01, t, D),
							DivisorLatticeProduct.Read(L).At(k, A0, A1, A01, t, E)))))
			a.Show(
				"addition of divisors multiplies their pairs",
				By(divisor, pair))
		}),
})}

// DivisorLatticePoint — the divisor n·P of one regular point P with
// multiplicity n is a divisor of degree n, the pair of P is the twist of O
// at P, and the pair of −P is P itself: the support of n·P lies in {P}, so
// its degree is n and its pair, the product of the powers over the support,
// is the one factor P^(−n).
var DivisorLatticePoint = divisorLatticePointThm{family.Add(registry.ProofEntry{
	Name:    "DivisorLatticePoint",
	Key:     "prop_b33d080fcbe8bbf7",
	Reading: "n = 0 is allowed: the divisor is zero, its support empty, and its degree 0.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)). ∀n:int.",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdPoint»(P)",
		},
		Conclusion: "«wdDivisor»(«pointDivisor»(n)) ∧ " +
			"curve_divisor_degree(«pointDivisor»(n)) = n ∧ " +
			"«wdDivisorPair»(«pointDivisor»(int_of_num(1))) = «wdTwist»((A₀, A₁), P) ∧ " +
			"«wdDivisorPair»(«pointDivisor»(-int_of_num(1))) = P",
		Abbrev: Abbrev{
			{Name: "pointDivisor", Text: "λi:int. λQ:prod(set(A), set(A)). COND(Q = P, i, int_of_num(0))"},
			{Name: "pairPower", Text: "λX:prod(set(A), set(A)). λi:int. " +
				"    COND(&0 ≤ i, " +
				"        monoid_pow(«wdMul», (A₀, A₁), «wdInverse»(X), num_of_int(i)), " +
				"        monoid_pow(«wdMul», (A₀, A₁), X, num_of_int(-i)))"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			P *Expr[_LatticePair],
			n *Expr[Int],
			curve, regular Fact,
		) {
			data := a.Conjuncts(
				GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)),
				"the overlap lies in the field",
				"the charts and their overlap are a biaffine datum",
				"k is a subfield",
				"the structure pair is a lattice pair",
				"its ambient is the overlap",
				"the structure pair is invertible",
				"the constants form a field under L's operations",
				"the constants lie in both charts")
			overlapInField, biaffine := data[0], data[1]
			monoid := a.Have(
				"the invertible pairs form a commutative monoid "+
					"under the product, with the structure pair its unit",
				"comm_monoid_on({N:prod(set(A), set(A)) | «wdInvertible»(N)}, «wdMul», (A₀, A₁))",
				By(
					overlapInField,
					biaffine,
					invertible_lattice_pair.InvertiblePairsCommMonoid.Read(L).At(A0, A1, A01, t)))
			ring := a.TermAs[RingOps[A]]("field_ring(L)")
			invertible := a.Have(
				"the regular point P is invertible",
				"«wdInvertible»(P)",
				By(regular, lattice_pair_twist.BiaffineRegularPointDef.At(ring, k, A0, A1, A01, P)))
			inverse := a.Conjuncts(
				GroupPremises(
					overlapInField,
					biaffine,
					invertible,
					invertible_lattice_pair.InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, P)),
				"the inverse pair is invertible",
				"P times its inverse is the structure pair",
				"the inverse of the inverse is P")
			inverseP := a.TermAs[_LatticePair]("«wdInverse»(P)")
			powers := a.Conjuncts(
				GroupPremises(
					invertible,
					inverse[0],
					inverse[1],
					Read(signed_power.SignedPowerLaws, monoid).At(P, inverseP)),
				"the zeroth power of P is the structure pair",
				"the power at multiplicity −1 is P itself",
				"every integer power of P is invertible",
				"the powers of P add their exponents")

			within := a.Have(
				"the support of m·P lies in {P}",
				"∀m:int. fun_support(int_of_num(0), «pointDivisor»(m)) ⊆ {P}",
				BySets())
			single := a.TermAs[Set[_LatticePair]]("{P}")
			divisor := a.Have(
				"n·P is a divisor: its support lies in the finite {P}, and its multiplicity sits at the regular P",
				"«wdDivisor»(«pointDivisor»(n))",
				Unfold(CurveDivisorDef),
				By(
					within.At(n),
					regular,
					finite_set.FiniteSubset.At(
						a.TermAs[Set[_LatticePair]]("fun_support(int_of_num(0), «pointDivisor»(n))"), single),
					finite_set.FiniteSing.At(P)))
			degree := a.Have(
				"n·P has degree n",
				"curve_divisor_degree(«pointDivisor»(n)) = n",
				Derive(func(b *Argument) {
					divisorN := b.TermAs[Fun[_LatticePair, Int]]("«pointDivisor»(n)")
					b.Cases(b.TermAs[Bool]("n = &0"))
					b.When(
						"at n = 0 the divisor is zero, and its degree is the empty sum",
						func(c *Argument, zero Fact) {
							empty := c.Have(
								"no pair has a nonzero multiplicity",
								"fun_support(int_of_num(0), «pointDivisor»(n)) = ∅",
								BySets(zero))
							c.Show(
								"the sum over the empty support is zero",
								By(empty, zero, CurveDivisorDegreeDef.At(divisorN), int_sum.IntSumClauses))
						})
					b.Otherwise(
						"otherwise the support is {P}, and the degree is the multiplicity at P",
						func(c *Argument, nonzero Fact) {
							support := c.Have(
								"P is the one pair of nonzero multiplicity",
								"fun_support(int_of_num(0), «pointDivisor»(n)) = {P}",
								BySets(nonzero))
							c.Show(
								"the sum over {P} is the multiplicity n at P",
								Unfold(CurveDivisorDegreeDef),
								support.Rw(),
								Simp(Fwd(int_sum.IntSumClauses), Fwd(finite_set.FiniteRules)),
								ByArith(set_basic.NotInEmpty.At(P)))
						})
				}))

			pairs := a.Have(
				"the pair of m·P is P^(−m)",
				"∀m:int. «wdDivisorPair»(«pointDivisor»(m)) = «pairPower»(P, m)",
				Derive(func(b *Argument) {
					m := b.FixAs[Int]("m")
					support := b.TermAs[Set[_LatticePair]]("fun_support(int_of_num(0), «pointDivisor»(m))")
					invertibleSupport := b.Have(
						"the support of m·P is finite, and its multiplicities sit at the invertible P",
						"finite(fun_support(int_of_num(0), «pointDivisor»(m))) ∧ "+
							"(∀Q:prod(set(A), set(A)). «pointDivisor»(m, Q) ≠ &0 ⇒ «wdInvertible»(Q))",
						By(
							within.At(m),
							invertible,
							finite_set.FiniteSubset.At(support, single),
							finite_set.FiniteSing.At(P)))
					product := b.Conjuncts(
						GroupPremises(
							curve,
							invertibleSupport,
							DivisorLatticeProduct.Read(L).At(
								k, A0, A1, A01, t, b.TermAs[Fun[_LatticePair, Int]]("«pointDivisor»(m)"))),
						"the pair of m·P is invertible",
						"it is the product of the powers over the support")
					b.Show(
						"over a support within {P} the product is its one factor, P^(−m)",
						By(
							product[1],
							within.At(m),
							powers[0],
							powers[2].At(m),
							Read(finite_sum.ModuleSumSingle, monoid).At(
								support,
								P,
								b.TermAs[Fun[_LatticePair, _LatticePair]](
									"λQ:prod(set(A), set(A)). «pairPower»(Q, «pointDivisor»(m, Q))"))))
				}))
			structure := a.TermAs[_LatticePair]("(A₀, A₁)")
			twist := a.Have(
				"the pair of P is P⁻¹ = P⁻¹ · O, the twist of O at P",
				"«wdDivisorPair»(«pointDivisor»(int_of_num(1))) = «wdTwist»((A₀, A₁), P)",
				ByArith(
					pairs.At(a.TermAs[Int]("int_of_num(1)")),
					inverse[0],
					int_embed.OfNumRetract.At(a.TermAs[Nat]("1")),
					comm_monoid.PowOneOn.Read(monoid).AsFact().At(inverseP),
					comm_monoid.RightIdentityOn.Read(monoid).AsFact().At(inverseP),
					lattice_pair_twist.LatticePairTwistDef.At(ring, A0, A1, structure, P)))
			a.Show(
				"n·P is a divisor of degree n, P has the twist of O as its pair, and −P has P",
				By(Normalized, divisor, degree, twist, pairs.At(a.TermAs[Int]("-int_of_num(1)")), powers[1]))
		}),
})}

// PrincipalDivisorDegree — a divisor whose pair is a nonzero multiple of
// the structure pair has degree zero: principal divisors have degree zero.
// The degree of D is that of its pair a · O, scaling by a nonzero a does
// not change the degree of the invertible O, and O has degree zero.
var PrincipalDivisorDegree = principalDivisorDegreeThm{family.Add(registry.ProofEntry{
	Name: "PrincipalDivisorDegree",
	Key:  "prop_73e7f373e5d6d00c",
	Reading: "O(D) = a · O says D is the divisor of inv(a): its sections are the " +
		"multiples of a, the functions with poles bounded by D. The divisor of a function " +
		"is not formed here, so principality is stated through the pair. The hypothesis a " +
		"≠ zero is implied by the others — O(D) is invertible (DivisorLatticeInvertible) " +
		"and zero · O = ({zero}, {zero}) is not — and is stated because DegreeScale asks it.",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀D:(prod(set(A), set(A)) → int). ∀a:A.",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdDivisor»(D)",
			"a ∈ L.carrier",
			"a ≠ L.zero",
			"«wdDivisorPair»(D) = lattice_pair_scale(a, (A₀, A₁))",
		},
		Conclusion: "curve_divisor_degree(D) = &0",
	},
		func(
			arg *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			D *Arrow[_LatticePair, Int],
			a *Expr[A],
			h Fact,
		) {
			given := arg.Conjuncts(
				h,
				"the curve datum",
				"D is a divisor",
				"a lies in L",
				"a is nonzero",
				"the pair of D is a times O")
			curve, divisor, nonzero, principal := given[0], given[1], given[3], given[4]
			scalar := arg.MemberOf[on.L](a, given[2])
			structure := arg.TermAs[_LatticePair]("(A₀, A₁)")
			arg.Show(
				"D has degree zero",
				CalcEq(
					Leg(
						arg.TermAs[Int]("«wdDegree»(«wdDivisorPair»(D))"),
						"a divisor has the degree of its pair",
						By(curve, divisor, DivisorLatticeDegree.Read(L).At(k, A0, A1, A01, t, D))),
					Leg(
						arg.TermAs[Int]("«wdDegree»(lattice_pair_scale(a, (A₀, A₁)))"),
						"the pair of D is a times O",
						By(Normalized, principal)),
					Leg(
						arg.TermAs[Int]("«wdDegree»((A₀, A₁))"),
						"a nonzero multiple of the invertible structure pair has its degree",
						By(
							curve,
							nonzero,
							algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t),
							DegreeScale.Read(L).At(k, A0, A1, A01, t, scalar, structure))),
					FinalLeg(
						"the structure pair has degree zero",
						Cite(DegreeStructure.Read(L))),
				))
		}),
})}
