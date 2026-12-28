// frobenius_weight.go — the Frobenius weight of a Galois element at an
// unramified rational prime: the total weight of the primes above p at which
// the element satisfies the Frobenius congruence, which is spread evenly
// over the conjugacy class of the Frobenius elements.

package galois_primes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// PrimeWeightSum — the normalized weights e·f/[K : ℚ] of the primes above a
// rational prime p sum to one: the local degrees above p sum to the degree,
// which is positive.
var PrimeWeightSum = primeWeightSumThm{family.Add(registry.ProofEntry{
	Name: "PrimeWeightSum",
	Key:  "prop_20e4085fdb06b22f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
		},
		Conclusion: "sum(nf_above(K, p), nf_weight(K)) = &1",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], p *Expr[Nat], host, prime Fact) {
		fibre := a.TermAs[Set[Set[Complex]]]("nf_above(K, p)")
		positive := GroupPremises(host, number_field_places.DegreePositive.At(K))
		realDegrees := a.Have(
			"the local degrees e·f above p sum to the degree, in the reals as in ℕ",
			"sum(nf_above(K, p), λP:set(complex). real_of_num(nf_e(K, P) * nf_f(K, P))) = "+
				"real_of_num(nf_degree(K))",
			By(
				host,
				prime,
				number_field_places.PrimeDegreeSum.At(K, p),
				real_sum.RealOfNatSum.At(
					fibre,
					a.TermAs[Fun[Set[Complex], Nat]]("λP:set(complex). nf_e(K, P) * nf_f(K, P)"))))
		weights := a.Have(
			"each weight is its local degree over the degree",
			Statement{
				Binders:    "∀P:set(complex).",
				Hypotheses: []string{"P ∈ nf_above(K, p)"},
				Conclusion: "nf_weight(K, P) = (&1 / &nf_degree(K)) * real_of_num(nf_e(K, P) * nf_f(K, P))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[Complex]]("P")
				b.Assume()
				b.Show(
					"the weight of P is e·f divided by the positive degree",
					Simp(Fwd(number_field_places.NfWeightDef)),
					ByArith(positive))
			}))
		total := a.Have(
			"so the weights sum to the degree divided by itself",
			"sum(nf_above(K, p), nf_weight(K)) = (&1 / &nf_degree(K)) * real_of_num(nf_degree(K))",
			By(
				weights,
				realDegrees,
				real_sum.Congruence.At(
					fibre,
					a.TermAs[Fun[Set[Complex], Real]]("nf_weight(K)"),
					a.TermAs[Fun[Set[Complex], Real]](
						"λP:set(complex). (&1 / &nf_degree(K)) * real_of_num(nf_e(K, P) * nf_f(K, P))")),
				real_sum.ScalarLeft.At(
					a.TermAs[Real]("&1 / real_of_num(nf_degree(K))"),
					a.TermAs[Fun[Set[Complex], Real]]("λP:set(complex). real_of_num(nf_e(K, P) * nf_f(K, P))"),
					fibre)))
		a.Show(
			"which is one, the degree being positive",
			ByArith(positive, total))
	}),
})}

// ConjugateCongruence — a permutation k that is, with its inverse, a ring
// homomorphism of a commutative ring R carries a congruence h(y) ≡ yⁿ modulo W
// on R to the congruence of k h k⁻¹ modulo k(W): apply k to the congruence at
// k⁻¹(x).
var ConjugateCongruence = conjugateCongruenceThm{family.Add(registry.ProofEntry{
	Name: "ConjugateCongruence",
	Key:  "prop_cc57c5693311d82d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(complex). ∀k h:permutation(complex). ∀n:num. ∀W:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"ring_homomorphism(R, R, permutation_map(k))",
			"ring_homomorphism(R, R, permutation_map(permutation_inverse(k)))",
			"ring_homomorphism(R, R, permutation_map(h))",
			"∀y:complex. y ∈ R.carrier ⇒ R.sub(permutation_map(h, y), monoid_pow(R.mul, R.one, y, n)) ∈ W",
			"x ∈ R.carrier",
		},
		Conclusion: "R.sub(permutation_map(k * h * permutation_inverse(k), x), " +
			"    monoid_pow(R.mul, R.one, x, n)) ∈ " +
			"image(permutation_map(k), W)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[Complex]],
			k, h *Expr[Permutation[Complex]],
			n *Expr[Nat],
			W *Expr[Set[Complex]],
			x *Expr[Complex],
			ring, homK, homInverse, homH, congruence, inR Fact,
		) {
			back := a.TermAs[Complex]("permutation_map(permutation_inverse(k), x)")
			lifted := a.TermAs[Complex]("permutation_map(h, permutation_map(permutation_inverse(k), x))")
			power := a.TermAs[Complex](
				"monoid_pow(R.mul, R.one, permutation_map(permutation_inverse(k), x), n)")
			backInR := a.Have(
				"k⁻¹(x) lies in R",
				"permutation_map(permutation_inverse(k), x) ∈ R.carrier",
				By(inR, homInverse, ring_homomorphism.MapIn))
			liftedInR := a.Have(
				"and so does h(k⁻¹(x))",
				"permutation_map(h, permutation_map(permutation_inverse(k), x)) ∈ R.carrier",
				By(backInR, homH, ring_homomorphism.MapIn))
			powerInR := a.Have(
				"and k⁻¹(x)ⁿ",
				"monoid_pow(R.mul, R.one, permutation_map(permutation_inverse(k), x), n) ∈ R.carrier",
				By(ring, backInR, comm_ring.MulMonoidOn, comm_monoid.PowIn))
			moved := a.Have(
				"the congruence holds at k⁻¹(x), so k carries the difference into k(W)",
				"permutation_map(k, "+
					"    R.sub(permutation_map(h, permutation_map(permutation_inverse(k), x)), "+
					"        monoid_pow(R.mul, R.one, permutation_map(permutation_inverse(k), x), n))) ∈ "+
					"image(permutation_map(k), W)",
				By(
					backInR,
					congruence,
					set_image.FunInImage.At(
						a.TermAs[Fun[Complex, Complex]]("permutation_map(k)"),
						W,
						a.TermAs[Complex](
							"R.sub(permutation_map(h, permutation_map(permutation_inverse(k), x)), "+
								"    monoid_pow(R.mul, R.one, permutation_map(permutation_inverse(k), x), n))"))))
			keepsDifference := a.Have(
				"k keeps differences",
				"permutation_map(k, "+
					"    R.sub(permutation_map(h, permutation_map(permutation_inverse(k), x)), "+
					"        monoid_pow(R.mul, R.one, permutation_map(permutation_inverse(k), x), n))) = "+
					"R.sub(permutation_map(k, permutation_map(h, permutation_map(permutation_inverse(k), x))), "+
					"    permutation_map(k, monoid_pow(R.mul, R.one, permutation_map(permutation_inverse(k), x), n)))",
				By(liftedInR, powerInR, At(ring_homomorphism.MapSub.Read(homK), lifted, power)))
			keepsPower := a.Have(
				"and powers, so it takes k⁻¹(x)ⁿ to xⁿ, k undoing k⁻¹",
				"permutation_map(k, monoid_pow(R.mul, R.one, permutation_map(permutation_inverse(k), x), n)) = "+
					"monoid_pow(R.mul, R.one, x, n)",
				By(
					backInR,
					symmetric_group.MapInverseRight.At(k, x),
					At(ring_homomorphism.RingMapPower.Read(homK), n, back)))
			composed := a.Have(
				"k h k⁻¹ at x is k after h after k⁻¹",
				"permutation_map(k * h * permutation_inverse(k), x) = "+
					"permutation_map(k, permutation_map(h, permutation_map(permutation_inverse(k), x)))",
				By(
					symmetric_group.MapCompose.At(
						a.TermAs[Permutation[Complex]]("k * h"),
						a.TermAs[Permutation[Complex]]("permutation_inverse(k)"),
						x),
					symmetric_group.MapCompose.At(k, h, back)))
			a.Show(
				"so k h k⁻¹ satisfies the congruence modulo k(W)",
				By(Normalized, keepsDifference, keepsPower, composed, moved))
		}),
})}

// FrobeniusWeight — at a prime p unramified in a Galois host K, the
// Frobenius weight of g, the total weight of the primes above p at which g
// satisfies the Frobenius congruence, is one over the size of the conjugacy
// class of g when the Frobenius element at a prime P above p is conjugate to
// g, and zero otherwise. Over the rational subfield F the primes above p are
// the primes over the prime Q of F of norm p, which the Galois group G
// permutes transitively. Each carries one Frobenius element, the element of
// G satisfying the congruence there, and moving a prime by h conjugates its
// Frobenius element by h; the weights of the primes are equal and sum to
// one, so the Frobenius elements spread the mass evenly over one conjugacy
// class.
var FrobeniusWeight = frobeniusWeightThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusWeight",
	Key:  "prop_6fb2b8a20bf2c774",
	Reading: "At an unramified prime the local weight assigned to g is the " +
		"indicator of its Frobenius conjugacy class divided by the class size.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀g:permutation(complex). ∀p:num. ∀P:set(complex).",
		Hypotheses: []string{
			"nf_galois(K)",
			"g ∈ nf_group(K).carrier",
			"nf_unramified(K, p)",
			"P ∈ nf_above(K, p)",
		},
		Conclusion: "nf_frob_weight(K, g, p) = " +
			"COND(∃h:permutation(complex). " +
			"        h ∈ nf_conjugates(K, g) ∧ " +
			"        (∀x:complex. " +
			"            x ∈ nf_integers(K).carrier ⇒ " +
			"            permutation_map(h, x) - monoid_pow(complex_mul, complex_of_real(&1), x, p) ∈ P), " +
			"    &1 / &card(nf_conjugates(K, g)), " +
			"    &0)",
		Abbrev: Abbrev{
			{Name: "conjugation", Text: "λG:group_ops(permutation(complex)). " +
				"λh:permutation(complex). " +
				"λu:permutation(complex). " +
				"    G.mul(G.mul(h, u), G.inv(h))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A ring homomorphism h of R satisfying h(x) ≡ xⁿ modulo a maximal
		// ideal W, n positive, maps W into W: for x in W, h(x) differs from
		// xⁿ, which W holds, by a member of W. As h(W) is maximal too, the
		// two are equal.
		stabilizes := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(complex). ∀h:permutation(complex). ∀n:num. ∀W:set(complex).",
			Hypotheses: []string{
				"comm_ring_on(R)",
				"ring_homomorphism(R, R, permutation_map(h))",
				"maximal_ideal(R, W)",
				"maximal_ideal(R, image(permutation_map(h), W))",
				"0 < n",
				"∀x:complex. x ∈ R.carrier ⇒ R.sub(permutation_map(h, x), monoid_pow(R.mul, R.one, x, n)) ∈ W",
			},
			Conclusion: "image(permutation_map(h), W) = W",
		},
			func(
				a *Argument,
				R *Expr[RingOps[Complex]],
				h *Expr[Permutation[Complex]],
				n *Expr[Nat],
				W *Expr[Set[Complex]],
				ring, hom, maximal, maximalImage, positive, congruence Fact,
			) {
				hMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(h)")
				ideal := a.Have(
					"W is an ideal",
					"ring_ideal(R, W)",
					By(maximal, ring_ideal.MaximalIdealIdeal.At(R, W)))
				into := a.Have(
					"h maps W into W",
					"∀x:complex. x ∈ W ⇒ permutation_map(h, x) ∈ W",
					Derive(func(b *Argument) {
						x := b.FixAs[Complex]("x")
						inW := b.Assume()
						lower := b.TermAs[Complex]("monoid_pow(R.mul, R.one, x, n - 1)")
						power := b.TermAs[Complex]("monoid_pow(R.mul, R.one, x, n)")
						inR := b.Have(
							"x lies in R",
							"x ∈ R.carrier",
							BySets(inW, ideal, ring_ideal.IdealSubset.At(R, W)))
						imageInR := b.Have(
							"so does h(x)",
							"permutation_map(h, x) ∈ R.carrier",
							By(hom, inR, ring_homomorphism.MapIn.At(R, R, hMap, x)))
						lowerInR := b.Have(
							"and the power x^(n - 1)",
							"monoid_pow(R.mul, R.one, x, n - 1) ∈ R.carrier",
							By(ring, inR, comm_ring.MulMonoidOn, comm_monoid.PowIn))
						successor := b.Have(
							"n is positive, so a successor",
							"n = suc(n - 1)",
							ByArith(positive))
						powerInW := b.Have(
							"W holds xⁿ = x · x^(n - 1)",
							"monoid_pow(R.mul, R.one, x, n) ∈ W",
							Derive(func(c *Argument) {
								expanded := c.Have(
									"x at the successor of n - 1 is x times x^(n - 1)",
									"monoid_pow(R.mul, R.one, x, suc(n - 1)) = R.mul(x, monoid_pow(R.mul, R.one, x, n - 1))",
									Simp(Fwd(comm_monoid.MonoidPowDef)),
									Refl())
								c.Show(
									"an ideal absorbs products with its members",
									By(
										inW,
										ring,
										ideal,
										inR,
										successor,
										expanded,
										lowerInR,
										ring_ideal.IdealMul.At(R, W, lower, x),
										comm_ring.MulCommOn.At(R, x, lower)))
							}))
						powerInR := b.Have(
							"xⁿ lies in R",
							"monoid_pow(R.mul, R.one, x, n) ∈ R.carrier",
							By(ring, inR, comm_ring.MulMonoidOn, comm_monoid.PowIn))
						b.Show(
							"the congruence puts h(x) - xⁿ in W, so h(x) = (h(x) - xⁿ) + xⁿ lies in W",
							By(
								ring,
								ideal,
								inR,
								congruence,
								powerInW,
								imageInR,
								powerInR,
								ring_ideal.IdealAdd.At(
									R,
									W,
									b.TermAs[Complex]("R.sub(permutation_map(h, x), monoid_pow(R.mul, R.one, x, n))"),
									power),
								comm_ring.SubAddCancelOn.At(R, b.TermAs[Complex]("permutation_map(h, x)"), power)))
					}))
				inside := a.Have(
					"so h(W) lies in W",
					"image(permutation_map(h), W) ⊆ W",
					BySets(into))
				a.Show(
					"h(W) is maximal and lies in the proper ideal W, so it is W",
					By(
						Normalized,
						inside,
						maximal,
						maximalImage,
						ring_ideal.MaximalIdealMaximal.At(R, a.TermAs[Set[Complex]]("image(permutation_map(h), W)"), W),
						ring_ideal.MaximalIdealProper.At(R, W),
						ring_ideal.MaximalIdealIdeal.At(R, W)))
			})
		// An element h of G is the Frobenius element at a prime W over Q
		// exactly when it satisfies the congruence h(x) ≡ x^p modulo W, Q
		// having norm p: the congruence forces h to fix W, h(W) being a
		// maximal ideal too.
		criterion := ctx.Lemma(Statement{
			Binders: "∀F K:field_ops(complex). ∀Q W:set(complex). ∀p:num. ∀h:permutation(complex).",
			Hypotheses: []string{
				"number_ideal_norm(field_ring(F), Q) = p",
				"nf_unramified(K, p)",
				"«galoisSetting»(F, K, Q)",
				"W ∈ nf_fibre(F, K, Q)",
				"h ∈ nf_relative_group(F, K).carrier",
			},
			Conclusion: "nf_frobenius(F, K, Q, W, h) ⇔ " +
				"(∀x:complex. " +
				"    x ∈ nf_integers(K).carrier ⇒ permutation_map(h, x) - monoid_pow(complex_mul, &1, x, p) ∈ W)",
		},
			func(
				a *Argument,
				F, K *Expr[FieldOps[Complex]],
				Q, W *Expr[Set[Complex]],
				p *Expr[Nat],
				h *Expr[Permutation[Complex]],
				norm, unramified, setting, over, inGroup Fact,
			) {
				positive := a.Have(
					"p is prime, so positive",
					"0 < p",
					ByArith(unramified, number_field_places.NfUnramifiedDef.At(K, p), nat_prime.PrimeAtLeastTwo.At(p)))
				integers := a.TermAs[RingOps[Complex]]("nf_integers(K)")
				s := ReadGaloisSetting(a, setting)
				moved := a.Have(
					"h moves W to a prime over Q",
					"image(permutation_map(h), W) ∈ nf_fibre(F, K, Q)",
					By(
						s.FibreAction,
						inGroup,
						over,
						group_action.ActIn.At(
							a.TermAs[GroupOps[Permutation[Complex]]]("nf_relative_group(F, K)"),
							a.TermAs[Set[Set[Complex]]]("nf_fibre(F, K, Q)"),
							a.TermAs[Fun2[Permutation[Complex], Set[Complex], Set[Complex]]]("«primeAction»"),
							h,
							W)))
				bothMaximal := a.Have(
					"W and h(W) are maximal ideals",
					"maximal_ideal(nf_integers(K), W) ∧ maximal_ideal(nf_integers(K), image(permutation_map(h), W))",
					By(s.FibrePrimes, over, moved))
				a.Iff()
				a.Forward(
					"a Frobenius element satisfies the congruence, Q having norm p",
					func(b *Argument, frobenius Fact) {
						b.Show(
							"read the definition of the Frobenius element",
							By(norm, frobenius, number_field_places.NfFrobeniusDef.At(F, K, Q, W, h)))
					})
				a.Backward(
					"the congruence forces h to fix W, so h is the Frobenius element at W",
					func(b *Argument, congruent Fact) {
						native := b.Have(
							"read the congruence in the operations of the integers",
							Statement{
								Binders:    "∀x:complex.",
								Hypotheses: []string{"x ∈ nf_integers(K).carrier"},
								Conclusion: "nf_integers(K).sub(permutation_map(h, x), " +
									"    monoid_pow(nf_integers(K).mul, nf_integers(K).one, x, p)) ∈ " +
									"W",
							},
							By(Normalized, s.Mul, s.One, s.Sub, congruent))
						homomorphism := b.Have(
							"h is a ring homomorphism of the integers, a commutative ring",
							"comm_ring_on(nf_integers(K)) ∧ "+
								"ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(h))",
							By(
								s.Domain,
								s.Automorphisms,
								inGroup,
								integral_domain.Ring.At(integers),
								ring_homomorphism.RingIsomorphismDef.At(
									integers, integers, b.TermAs[Fun[Complex, Complex]]("permutation_map(h)"))))
						fixes := b.Have(
							"so h fixes W",
							"image(permutation_map(h), W) = W",
							By(homomorphism, positive, bothMaximal, native, At(stabilizes, integers, h, p, W)))
						decomposition := b.Have(
							"and lies in the decomposition group of W",
							"h ∈ nf_stabilizer(F, K, W)",
							BySets(inGroup, fixes, number_field_places.NfStabilizerDef.At(F, K, W)))
						b.Show(
							"so h is the Frobenius element at W",
							By(
								Normalized,
								norm,
								decomposition,
								congruent,
								number_field_places.NfFrobeniusDef.At(F, K, Q, W, h)))
					})
			})
		// Over an unramified Q every prime W over Q is unramified, so it has
		// one Frobenius element, which the criterion makes the one element of
		// G satisfying the congruence at W; choosing it at every W gives f.
		lifts := ctx.Lemma(Statement{
			Binders: "∀F K:field_ops(complex). ∀Q:set(complex). ∀p:num.",
			Hypotheses: []string{
				"nf_extension(F, K)",
				"nf_prime(F, Q)",
				"galois_over(K, F.carrier, K.carrier)",
				"nf_fibre(F, K, Q) = nf_above(K, p)",
				"number_ideal_norm(field_ring(F), Q) = p",
				"nf_e(F, Q) = 1",
				"nf_unramified(K, p)",
				"«galoisSetting»(F, K, Q)",
			},
			Conclusion: "∃f:(set(complex) → permutation(complex)). ∀W:set(complex). " +
				"    W ∈ nf_fibre(F, K, Q) ⇒ " +
				"    f(W) ∈ nf_relative_group(F, K).carrier ∧ " +
				"    (∀k:permutation(complex). " +
				"        k ∈ nf_relative_group(F, K).carrier ⇒ " +
				"        ((∀x:complex. " +
				"                x ∈ nf_integers(K).carrier ⇒ " +
				"                permutation_map(k, x) - monoid_pow(complex_mul, &1, x, p) ∈ W) ⇔ " +
				"            k = f(W)))",
		},
			func(
				a *Argument,
				F, K *Expr[FieldOps[Complex]],
				Q *Expr[Set[Complex]],
				p *Expr[Nat],
				extension, primeQ, galois, fibreIsAbove, norm, unramifiedQ, unramified, setting Fact,
			) {
				unique := a.Have(
					"at every prime W over Q one element of G satisfies the congruence",
					Statement{
						Binders:    "∀W:set(complex).",
						Hypotheses: []string{"W ∈ nf_fibre(F, K, Q)"},
						Conclusion: "∃h:permutation(complex). " +
							"    h ∈ nf_relative_group(F, K).carrier ∧ " +
							"    (∀k:permutation(complex). " +
							"        k ∈ nf_relative_group(F, K).carrier ⇒ " +
							"        ((∀x:complex. " +
							"                x ∈ nf_integers(K).carrier ⇒ " +
							"                permutation_map(k, x) - monoid_pow(complex_mul, &1, x, p) ∈ W) ⇔ " +
							"            k = h))",
					},
					Derive(func(b *Argument) {
						W := b.FixAs[Set[Complex]]("W")
						over := b.Assume()
						absolute := b.Have(
							"W lies above the unramified p",
							"nf_e(K, W) = 1",
							By(Normalized, fibreIsAbove, unramified, over, number_field_places.NfUnramifiedDef.At(K, p)))
						relative := b.Have(
							"so W is unramified over Q, Q being unramified",
							"nf_rel_e(F, K, Q, W) = 1",
							ByArith(
								extension,
								primeQ,
								unramifiedQ,
								over,
								absolute,
								relative_primes.RelativePrimeSplitting.At(F, K, Q, W)))
						frobenius, isFrobenius := b.ObtainAs[Permutation[Complex]](
							"so W has a unique Frobenius element h",
							"∃h:permutation(complex). "+
								"    nf_frobenius(F, K, Q, W, h) ∧ (∀k:permutation(complex). nf_frobenius(F, K, Q, W, k) ⇒ k = h)",
							By(extension, primeQ, galois, over, relative, GaloisPrimeAction.At(F, K, Q, W)),
							Named("h"))
						b.Take(frobenius)
						inG := b.Have(
							"h lies in G",
							"h ∈ nf_relative_group(F, K).carrier",
							BySets(
								isFrobenius,
								number_field_places.NfFrobeniusDef.At(F, K, Q, W, frobenius),
								number_field_places.NfStabilizerDef.At(F, K, W)))
						exactly := b.Have(
							"an element of G is the Frobenius element at W exactly when it satisfies the congruence",
							Statement{
								Binders:    "∀k:permutation(complex).",
								Hypotheses: []string{"k ∈ nf_relative_group(F, K).carrier"},
								Conclusion: "nf_frobenius(F, K, Q, W, k) ⇔ " +
									"(∀x:complex. " +
									"    x ∈ nf_integers(K).carrier ⇒ permutation_map(k, x) - monoid_pow(complex_mul, &1, x, p) ∈ W)",
							},
							Derive(func(c *Argument) {
								k := c.FixAs[Permutation[Complex]]("k")
								kInG := c.Assume()
								c.Show(
									"by the Frobenius criterion",
									By(norm, unramified, setting, over, kInG, At(criterion, F, K, Q, W, p, k)))
							}))
						b.Show(
							"so h is the one element of G satisfying the congruence",
							By(inG, isFrobenius, exactly))
					}))
				a.Show(
					"choose it at every prime over Q",
					By(unique))
			})
		// Moving a prime W over Q by h conjugates its Frobenius element by h:
		// h f(W) h⁻¹ satisfies the congruence at h(W), by the transport, and
		// f(h(W)) is the one element of G that does.
		conjugateLifts := ctx.Lemma(Statement{
			Binders: "∀F K:field_ops(complex). " +
				"∀Q:set(complex). " +
				"∀p:num. " +
				"∀f:(set(complex) → permutation(complex)). " +
				"∀h:permutation(complex). " +
				"∀W:set(complex).",
			Hypotheses: []string{
				"∀V:set(complex). " +
					"    V ∈ nf_fibre(F, K, Q) ⇒ " +
					"    f(V) ∈ nf_relative_group(F, K).carrier ∧ " +
					"    (∀k:permutation(complex). " +
					"        k ∈ nf_relative_group(F, K).carrier ⇒ " +
					"        ((∀x:complex. " +
					"                x ∈ nf_integers(K).carrier ⇒ " +
					"                permutation_map(k, x) - monoid_pow(complex_mul, &1, x, p) ∈ V) ⇔ " +
					"            k = f(V)))",
				"«galoisSetting»(F, K, Q)",
				"h ∈ nf_relative_group(F, K).carrier",
				"W ∈ nf_fibre(F, K, Q)",
			},
			Conclusion: "f(image(permutation_map(h), W)) = " +
				"nf_relative_group(F, K).mul(nf_relative_group(F, K).mul(h, f(W)), nf_relative_group(F, K).inv(h))",
		},
			func(
				a *Argument,
				F, K *Expr[FieldOps[Complex]],
				Q *Expr[Set[Complex]],
				p *Expr[Nat],
				f *Arrow[Set[Complex], Permutation[Complex]],
				h *Expr[Permutation[Complex]],
				W *Expr[Set[Complex]],
				lifting, setting, inGroup, over Fact,
			) {
				G := a.TermAs[GroupOps[Permutation[Complex]]]("nf_relative_group(F, K)")
				integers := a.TermAs[RingOps[Complex]]("nf_integers(K)")
				liftW := a.TermAs[Permutation[Complex]]("f(W)")
				s := ReadGaloisSetting(a, setting)
				moved := a.Have(
					"h moves W to a prime over Q",
					"image(permutation_map(h), W) ∈ nf_fibre(F, K, Q)",
					By(
						s.FibreAction,
						inGroup,
						over,
						group_action.ActIn.At(
							G,
							a.TermAs[Set[Set[Complex]]]("nf_fibre(F, K, Q)"),
							a.TermAs[Fun2[Permutation[Complex], Set[Complex], Set[Complex]]]("«primeAction»"),
							h,
							W)))
				liftInG := a.Have(
					"f(W) lies in G",
					"f(W) ∈ nf_relative_group(F, K).carrier",
					By(lifting, over))
				conjugateInG := a.Have(
					"so does its conjugate by h",
					"nf_relative_group(F, K).mul(nf_relative_group(F, K).mul(h, f(W)), "+
						"    nf_relative_group(F, K).inv(h)) ∈ "+
						"nf_relative_group(F, K).carrier",
					By(
						s.Group,
						inGroup,
						liftInG,
						group.InvIn.At(G, h),
						group.MulIn.At(G, h, liftW),
						group.MulIn.At(
							G,
							a.TermAs[Permutation[Complex]]("nf_relative_group(F, K).mul(h, f(W))"),
							a.TermAs[Permutation[Complex]]("nf_relative_group(F, K).inv(h)"))))
				inverseInG := a.Have(
					"and h⁻¹",
					"permutation_inverse(h) ∈ nf_relative_group(F, K).carrier",
					By(s.Group, s.Inverse, inGroup, group.InvIn.At(G, h)))
				atW := a.Have(
					"f(W) satisfies the congruence at W",
					Statement{
						Binders:    "∀x:complex.",
						Hypotheses: []string{"x ∈ nf_integers(K).carrier"},
						Conclusion: "permutation_map(f(W), x) - monoid_pow(complex_mul, &1, x, p) ∈ W",
					},
					By(lifting, over, liftInG))
				nativeAtW := a.Have(
					"read in the operations of the integers",
					Statement{
						Binders:    "∀x:complex.",
						Hypotheses: []string{"x ∈ nf_integers(K).carrier"},
						Conclusion: "nf_integers(K).sub(permutation_map(f(W), x), " +
							"    monoid_pow(nf_integers(K).mul, nf_integers(K).one, x, p)) ∈ " +
							"W",
					},
					By(Normalized, s.Mul, s.One, s.Sub, atW))
				homs := a.Have(
					"h, h⁻¹ and f(W) are ring homomorphisms of the integers",
					"ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(h)) ∧ "+
						"ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(permutation_inverse(h))) ∧ "+
						"ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(f(W)))",
					By(s.Automorphisms, inGroup, liftInG, inverseInG, ring_homomorphism.RingIsomorphismDef))
				transported := a.Have(
					"so h f(W) h⁻¹ satisfies the congruence at h(W)",
					Statement{
						Binders:    "∀x:complex.",
						Hypotheses: []string{"x ∈ nf_integers(K).carrier"},
						Conclusion: "nf_integers(K).sub(permutation_map(h * f(W) * permutation_inverse(h), x), " +
							"    monoid_pow(nf_integers(K).mul, nf_integers(K).one, x, p)) ∈ " +
							"image(permutation_map(h), W)",
					},
					By(
						s.Domain,
						nativeAtW,
						homs,
						integral_domain.Ring.At(integers),
						At(ConjugateCongruence, integers, h, liftW, p, W)))
				atImage := a.Have(
					"read back in ℂ, with the conjugate taken in G",
					Statement{
						Binders:    "∀x:complex.",
						Hypotheses: []string{"x ∈ nf_integers(K).carrier"},
						Conclusion: "permutation_map(nf_relative_group(F, K).mul(nf_relative_group(F, K).mul(h, f(W)), " +
							"        nf_relative_group(F, K).inv(h)), " +
							"    x) - " +
							"monoid_pow(complex_mul, &1, x, p) ∈ " +
							"image(permutation_map(h), W)",
					},
					By(Normalized, s.Unit, s.Inverse, s.Composition, s.Mul, s.One, s.Sub, transported))
				a.Show(
					"so the conjugate is the one element of G satisfying the congruence at h(W)",
					By(lifting, moved, conjugateInG, atImage))
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			g *Expr[Permutation[Complex]],
			p *Expr[Nat],
			P *Expr[Set[Complex]],
			galois, inGalois, unramified, aboveP Fact,
		) {
			host := a.Have(
				"K is a host, being Galois",
				"nf_host(K)",
				By(galois, number_field_places.NfGaloisDef.At(K)))
			prime := a.Have(
				"an unramified p is prime",
				"nat_prime(p)",
				By(unramified, number_field_places.NfUnramifiedDef.At(K, p)))
			F, Q, rationalBase := a.Unpack2As[FieldOps[Complex], Set[Complex]](
				GroupPremises(host, prime, relative_primes.RationalPrimeFibre.At(K, p)), "F", "Q")
			base := a.Conjuncts(
				rationalBase,
				"F, the rational subfield of K, is a host inside K",
				"F is carried by the rationals of K",
				"Q is a nonzero prime of F",
				"Q is unramified",
				"Q has norm p",
				"the primes of K above p are the primes over Q")
			extension, rationalCarrier, primeQ, unramifiedQ, norm, fibreIsAbove :=
				base[0], base[1], base[2], base[3], base[4], base[5]
			G := a.TermAs[GroupOps[Permutation[Complex]]]("nf_relative_group(F, K)")
			carrier := a.TermAs[Set[Permutation[Complex]]]("nf_relative_group(F, K).carrier")
			fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, K, Q)")
			act := a.TermAs[Fun2[Permutation[Complex], Set[Complex], Set[Complex]]]("«primeAction»")
			conjugation := a.TermAs[Fun2[Permutation[Complex], Permutation[Complex], Permutation[Complex]]](
				"«conjugation»(nf_relative_group(F, K))")
			overP := a.Have(
				"P lies over Q",
				"P ∈ nf_fibre(F, K, Q)",
				By(Normalized, aboveP, fibreIsAbove))
			galoisOverF := a.Have(
				"K is Galois over F",
				"galois_over(K, F.carrier, K.carrier)",
				By(Normalized, galois, rationalCarrier, number_field_places.NfGaloisDef.At(K)))
			setting := GroupPremises(extension, primeQ, galoisOverF, GaloisPrimeSetting.At(F, K, Q))
			s := ReadGaloisSetting(a, setting)
			transitive := a.Have(
				"the Galois group permutes the primes over Q transitively: the orbit of P is all of them",
				"group_orbit(nf_relative_group(F, K), «primeAction», P) = nf_fibre(F, K, Q)",
				By(
					extension,
					primeQ,
					overP,
					galoisOverF,
					GaloisPrimeAction.At(F, K, Q, P),
					group_action.GroupOrbitDef.At(G, act, P)))
			f, lifting := a.UnpackAs[Fun[Set[Complex], Permutation[Complex]]](
				GroupPremises(setting, fibreIsAbove, norm, unramifiedQ, unramified, At(lifts, F, K, Q, p)),
				"f")
			lands := a.Have(
				"every Frobenius element f(W) lies in G",
				"∀W:set(complex). W ∈ nf_fibre(F, K, Q) ⇒ f(W) ∈ nf_relative_group(F, K).carrier",
				By(lifting))
			conjugates := a.Have(
				"moving a prime by h conjugates its Frobenius element by h",
				Statement{
					Binders:    "∀h:permutation(complex). ∀W:set(complex).",
					Hypotheses: []string{"h ∈ nf_relative_group(F, K).carrier", "W ∈ nf_fibre(F, K, Q)"},
					Conclusion: "f(image(permutation_map(h), W)) = " +
						"nf_relative_group(F, K).mul(nf_relative_group(F, K).mul(h, f(W)), nf_relative_group(F, K).inv(h))",
				},
				By(lifting, setting, At(conjugateLifts, F, K, Q, p, f)))
			invariant := a.Have(
				"and keeps its weight",
				Statement{
					Binders:    "∀h:permutation(complex). ∀W:set(complex).",
					Hypotheses: []string{"h ∈ nf_relative_group(F, K).carrier", "W ∈ nf_fibre(F, K, Q)"},
					Conclusion: "nf_weight(K, image(permutation_map(h), W)) = nf_weight(K, W)",
				},
				Derive(func(b *Argument) {
					h := b.FixAs[Permutation[Complex]]("h")
					W := b.FixAs[Set[Complex]]("W")
					given := b.Assume()
					hW := b.TermAs[Set[Complex]]("image(permutation_map(h), W)")
					moved := b.Have(
						"h moves W to a prime over Q",
						"image(permutation_map(h), W) ∈ nf_fibre(F, K, Q)",
						By(s.FibreAction, given, group_action.ActIn.At(G, fibre, act, h, W)))
					b.Show(
						"the conjugate primes W and h(W) share e and f over Q, "+
							"which multiply up the tower to the weight e·f / [K : ℚ]",
						By(
							extension,
							primeQ,
							given,
							moved,
							ConjugatePrimeIndexAndDegree.At(F, K, Q, W, hW, h),
							relative_primes.RelativePrimeSplitting.At(F, K, Q, W),
							relative_primes.RelativePrimeSplitting.At(F, K, Q, hW),
							number_field_places.NfWeightDef.At(K, hW),
							number_field_places.NfWeightDef.At(K, W)))
				}))
			total := a.Have(
				"their weights sum to one",
				"sum(nf_fibre(F, K, Q), nf_weight(K)) = &1",
				By(Normalized, host, prime, fibreIsAbove, PrimeWeightSum.At(K, p)))
			sameGroup := a.Have(
				"G is the Galois group of K",
				"nf_relative_group(F, K) = nf_group(K)",
				By(
					rationalCarrier,
					number_field_places.NfRelativeGroupDef.At(F, K),
					number_field_places.NfGroupDef.At(K)))
			inG := a.Have(
				"so g lies in G",
				"g ∈ nf_relative_group(F, K).carrier",
				By(Normalized, inGalois, sameGroup))
			class := a.Have(
				"and its conjugacy class in G is its class in the Galois group of K",
				"group_orbit(nf_relative_group(F, K), «conjugation»(nf_relative_group(F, K)), g) = "+
					"nf_conjugates(K, g)",
				By(
					sameGroup,
					rationalCarrier,
					group_action.GroupOrbitDef.At(G, conjugation, g),
					number_field_places.NfConjugatesDef.At(K, g)))
			masses := a.Have(
				"so the primes with Frobenius element g carry mass one over "+
					"the class of g if f(P) is conjugate to g, and none otherwise",
				"sum({W:set(complex) | W ∈ nf_fibre(F, K, Q) ∧ f(W) = g}, nf_weight(K)) = "+
					"COND(f(P) ∈ nf_conjugates(K, g), &1 / &card(nf_conjugates(K, g)), &0)",
				By(
					class,
					s.FibreAction,
					s.FiniteFibre,
					overP,
					inG,
					transitive,
					lands,
					conjugates,
					invariant,
					total,
					EquivariantFibreMass.At(G, fibre, act, f, a.TermAs[Fun[Set[Complex], Real]]("nf_weight(K)"), P, g)))
			congruenceAtG := a.Have(
				"g satisfies the congruence at a prime W over Q exactly when f(W) = g",
				Statement{
					Binders:    "∀W:set(complex).",
					Hypotheses: []string{"W ∈ nf_fibre(F, K, Q)"},
					Conclusion: "(∀x:complex. " +
						"    x ∈ nf_integers(K).carrier ⇒ " +
						"    permutation_map(g, x) - monoid_pow(complex_mul, &1, x, p) ∈ W) ⇔ " +
						"f(W) = g",
				},
				By(lifting, inG))
			counted := a.Have(
				"so the primes above p where g satisfies the congruence are those with Frobenius element g",
				"{W:set(complex) | "+
					"    W ∈ nf_above(K, p) ∧ "+
					"    (∀x:complex. "+
					"        x ∈ nf_integers(K).carrier ⇒ "+
					"        permutation_map(g, x) - monoid_pow(complex_mul, &1, x, p) ∈ W)} = "+
					"{W:set(complex) | W ∈ nf_fibre(F, K, Q) ∧ f(W) = g}",
				Derive(func(b *Argument) {
					pointwise := b.Have(
						"a prime lies in the one set exactly when it lies in the other",
						"∀V:set(complex). "+
							"    V ∈ "+
							"    {W:set(complex) | "+
							"        W ∈ nf_above(K, p) ∧ "+
							"        (∀x:complex. "+
							"            x ∈ nf_integers(K).carrier ⇒ "+
							"            permutation_map(g, x) - monoid_pow(complex_mul, &1, x, p) ∈ W)} ⇔ "+
							"    V ∈ {W:set(complex) | W ∈ nf_fibre(F, K, Q) ∧ f(W) = g}",
						Derive(func(c *Argument) {
							V := c.FixAs[Set[Complex]]("V")
							c.Show(
								"read both tests at V",
								BySets(fibreIsAbove, congruenceAtG.At(V)))
						}))
					b.Show(
						"so the two sets are equal",
						BySets(pointwise))
				}))
			defined := a.Have(
				"by definition the Frobenius weight of g at p is the total weight of those primes",
				"nf_frob_weight(K, g, p) = sum({W:set(complex) | W ∈ nf_fibre(F, K, Q) ∧ f(W) = g}, nf_weight(K))",
				By(unramified, counted, number_field_places.NfFrobWeightDef.At(K, g, p)))
			classInG := a.Have(
				"G acts on itself by conjugation, so the class of g lies in G",
				"nf_conjugates(K, g) ⊆ nf_relative_group(F, K).carrier",
				BySets(
					class,
					s.Group,
					group_action.ElementConjugationAction.At(G),
					inG,
					group_action.OrbitSubset.At(G, carrier, conjugation, g)))
			byClass := a.Have(
				"a conjugate of g satisfies the congruence at P exactly when f(P) is a conjugate of g",
				"(∃h:permutation(complex). "+
					"    h ∈ nf_conjugates(K, g) ∧ "+
					"    (∀x:complex. "+
					"        x ∈ nf_integers(K).carrier ⇒ "+
					"        permutation_map(h, x) - monoid_pow(complex_mul, &1, x, p) ∈ P)) ⇔ "+
					"f(P) ∈ nf_conjugates(K, g)",
				Derive(func(b *Argument) {
					b.Iff()
					b.Forward(
						"a conjugate satisfying the congruence at P is the Frobenius element f(P)",
						func(c *Argument, exists Fact) {
							_, conjugate := c.UnpackAs[Permutation[Complex]](exists, "h")
							hInG := c.Have(
								"it lies in G",
								"h ∈ nf_relative_group(F, K).carrier",
								BySets(conjugate, classInG))
							c.Show(
								"so it is f(P)",
								By(overP, lifting, conjugate, hInG))
						})
					b.Backward(
						"f(P) is itself such a conjugate",
						func(c *Argument, conjugate Fact) {
							c.Take(c.TermAs[Permutation[Complex]]("f(P)"))
							c.Show(
								"f(P) satisfies the congruence at P",
								By(overP, lifting, conjugate, lands))
						})
				}))
			a.Show(
				"so the Frobenius weight of g is one over its class "+
					"when f(P) is conjugate to g, and zero otherwise",
				By(defined, masses, byClass))
		})
	}),
})}
