// frobenius_weight.go — the Frobenius weight of a Galois element at an
// unramified rational prime: the total weight of the primes above p at which
// the element satisfies the Frobenius congruence, which is spread evenly
// over the conjugacy class of the Frobenius elements.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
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
		rationals := a.TermAs[Set[Complex]]("rational_image(K)")
		extension := a.Have(
			"K is a finite extension of its rational subfield",
			"field_on(K) ∧ subfield(K, rational_image(K)) ∧ finite_extension(K, rational_image(K), K.carrier)",
			By(host, NfHostDef.At(K), HostRationalExtension.At(K)))
		whole := a.Have(
			"K is a subfield of itself holding the rationals",
			"subfield(K, K.carrier) ∧ rational_image(K) ⊆ K.carrier",
			By(extension, field.CarrierSubfield.At(K), field.SubfieldSubset.At(K, rationals)))
		positive := a.Have(
			"the degree of a finite extension is positive",
			"0 < nf_degree(K)",
			By(
				Normalized,
				extension,
				whole,
				NfDegreeDef.At(K),
				field_extension.ExtensionDegreePositive.At(K, rationals, a.TermAs[Set[Complex]]("K.carrier"))))
		realDegrees := a.Have(
			"the local degrees e·f above p sum to the degree, in the reals as in ℕ",
			"sum(nf_above(K, p), λP:set(complex). real_of_num(nf_e(K, P) * nf_f(K, P))) = "+
				"real_of_num(nf_degree(K))",
			By(
				host,
				prime,
				PrimeDegreeSum.At(K, p),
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
					Simp(Fwd(NfWeightDef)),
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
			{Name: "primeAction", Text: "λh:permutation(complex). λW:set(complex). " +
				"    image(permutation_map(h), W)"},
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
								atSuccessor := c.Have(
									"xⁿ is the power at the successor of n - 1",
									"monoid_pow(R.mul, R.one, x, n) = monoid_pow(R.mul, R.one, x, suc(n - 1))",
									By(Normalized, successor))
								expanded := c.Have(
									"which is x times x^(n - 1)",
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
										atSuccessor,
										expanded,
										lowerInR,
										ring_ideal.IdealMul.At(R, W, lower, x),
										comm_ring.MulCommOn.At(R, x, lower)))
							}))
						difference := b.Have(
							"the congruence puts h(x) - xⁿ in W",
							"R.sub(permutation_map(h, x), monoid_pow(R.mul, R.one, x, n)) ∈ W",
							By(inR, congruence))
						powerInR := b.Have(
							"xⁿ lies in R",
							"monoid_pow(R.mul, R.one, x, n) ∈ R.carrier",
							By(ring, inR, comm_ring.MulMonoidOn, comm_monoid.PowIn))
						b.Show(
							"so h(x) = (h(x) - xⁿ) + xⁿ lies in W",
							By(
								ring,
								ideal,
								difference,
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
				"group_action(nf_relative_group(F, K), nf_fibre(F, K, Q), «primeAction»)",
				"comm_ring_on(nf_integers(K))",
				"nf_integers(K).mul = complex_mul ∧ nf_integers(K).one = &1 ∧ nf_integers(K).sub = complex_sub",
				"∀V:set(complex). V ∈ nf_fibre(F, K, Q) ⇒ maximal_ideal(nf_integers(K), V)",
				"∀j:permutation(complex). " +
					"    j ∈ nf_relative_group(F, K).carrier ⇒ " +
					"    ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(j))",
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
				norm, unramified, action, integerRing, integerOps, maximal, automorphisms, over, inGroup Fact,
			) {
				positive := a.Have(
					"p is prime, so positive",
					"0 < p",
					ByArith(unramified, NfUnramifiedDef.At(K, p), nat_prime.PrimeAtLeastTwo.At(p)))
				moved := a.Have(
					"h moves W to a prime over Q",
					"image(permutation_map(h), W) ∈ nf_fibre(F, K, Q)",
					By(
						action,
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
					By(maximal, over, moved))
				hom := a.Have(
					"h is a ring homomorphism of the integers",
					"ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(h))",
					By(automorphisms, inGroup))
				a.Iff()
				a.Forward(
					"a Frobenius element satisfies the congruence, Q having norm p",
					func(b *Argument, frobenius Fact) {
						b.Show(
							"read the definition of the Frobenius element",
							By(norm, frobenius, NfFrobeniusDef.At(F, K, Q, W, h)))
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
							By(Normalized, integerOps, congruent))
						fixes := b.Have(
							"so h fixes W",
							"image(permutation_map(h), W) = W",
							By(
								integerRing,
								positive,
								bothMaximal,
								hom,
								native,
								At(stabilizes, b.TermAs[RingOps[Complex]]("nf_integers(K)"), h, p, W)))
						decomposition := b.Have(
							"and lies in the decomposition group of W",
							"h ∈ nf_stabilizer(F, K, W)",
							BySets(inGroup, fixes, NfStabilizerDef.At(F, K, W)))
						b.Show(
							"so h is the Frobenius element at W",
							By(Normalized, norm, decomposition, congruent, NfFrobeniusDef.At(F, K, Q, W, h)))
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
				"group_action(nf_relative_group(F, K), nf_fibre(F, K, Q), «primeAction»)",
				"comm_ring_on(nf_integers(K))",
				"nf_integers(K).mul = complex_mul ∧ nf_integers(K).one = &1 ∧ nf_integers(K).sub = complex_sub",
				"∀V:set(complex). V ∈ nf_fibre(F, K, Q) ⇒ maximal_ideal(nf_integers(K), V)",
				"∀j:permutation(complex). " +
					"    j ∈ nf_relative_group(F, K).carrier ⇒ " +
					"    ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(j))",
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
				extension, primeQ, galois, fibreIsAbove, norm, unramifiedQ, unramified, action, integerRing, integerOps,
				maximal, automorphisms Fact,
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
							By(Normalized, fibreIsAbove, unramified, over, NfUnramifiedDef.At(K, p)))
						relative := b.Have(
							"so W is unramified over Q, Q being unramified",
							"nf_rel_e(F, K, Q, W) = 1",
							ByArith(extension, primeQ, unramifiedQ, over, absolute, RelativePrimeSplitting.At(F, K, Q, W)))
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
							BySets(isFrobenius, NfFrobeniusDef.At(F, K, Q, W, frobenius), NfStabilizerDef.At(F, K, W)))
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
									By(
										norm,
										unramified,
										action,
										integerRing,
										integerOps,
										maximal,
										automorphisms,
										over,
										kInG,
										At(criterion, F, K, Q, W, p, k)))
							}))
						b.Show(
							"so h is the one element of G satisfying the congruence",
							By(inG, isFrobenius, exactly))
					}))
				a.Show(
					"choose it at every prime over Q",
					By(unique))
			})
		// A permutation k that is, with its inverse, a ring homomorphism of R
		// carries the congruence of h modulo W to that of k h k⁻¹ modulo
		// k(W): apply k to the congruence at k⁻¹(x).
		transport := ctx.Lemma(Statement{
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
				undone := a.Have(
					"k undoes k⁻¹ at x",
					"permutation_map(k, permutation_map(permutation_inverse(k), x)) = x",
					By(symmetric_group.MapInverseRight.At(k, x)))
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
				atBack := a.Have(
					"the congruence holds at k⁻¹(x)",
					"R.sub(permutation_map(h, permutation_map(permutation_inverse(k), x)), "+
						"    monoid_pow(R.mul, R.one, permutation_map(permutation_inverse(k), x), n)) ∈ "+
						"W",
					By(backInR, congruence))
				moved := a.Have(
					"so k carries the difference into k(W)",
					"permutation_map(k, "+
						"    R.sub(permutation_map(h, permutation_map(permutation_inverse(k), x)), "+
						"        monoid_pow(R.mul, R.one, permutation_map(permutation_inverse(k), x), n))) ∈ "+
						"image(permutation_map(k), W)",
					By(
						atBack,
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
					"and powers, so it takes k⁻¹(x)ⁿ to xⁿ",
					"permutation_map(k, monoid_pow(R.mul, R.one, permutation_map(permutation_inverse(k), x), n)) = "+
						"monoid_pow(R.mul, R.one, x, n)",
					By(backInR, undone, At(ring_homomorphism.RingMapPower.Read(homK), n, back)))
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
				"group_action(nf_relative_group(F, K), nf_fibre(F, K, Q), «primeAction»)",
				"group_on(nf_relative_group(F, K))",
				"nf_relative_group(F, K).one = permutation_identity ∧ " +
					"nf_relative_group(F, K).inv = permutation_inverse ∧ " +
					"nf_relative_group(F, K).mul = permutation_compose",
				"comm_ring_on(nf_integers(K))",
				"nf_integers(K).mul = complex_mul ∧ nf_integers(K).one = &1 ∧ nf_integers(K).sub = complex_sub",
				"∀j:permutation(complex). " +
					"    j ∈ nf_relative_group(F, K).carrier ⇒ " +
					"    ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(j))",
				"∀V:set(complex). " +
					"    V ∈ nf_fibre(F, K, Q) ⇒ " +
					"    f(V) ∈ nf_relative_group(F, K).carrier ∧ " +
					"    (∀k:permutation(complex). " +
					"        k ∈ nf_relative_group(F, K).carrier ⇒ " +
					"        ((∀x:complex. " +
					"                x ∈ nf_integers(K).carrier ⇒ " +
					"                permutation_map(k, x) - monoid_pow(complex_mul, &1, x, p) ∈ V) ⇔ " +
					"            k = f(V)))",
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
				action, isGroup, operations, integerRing, integerOps, automorphisms, lifting, inGroup, over Fact,
			) {
				G := a.TermAs[GroupOps[Permutation[Complex]]]("nf_relative_group(F, K)")
				liftW := a.TermAs[Permutation[Complex]]("f(W)")
				moved := a.Have(
					"h moves W to a prime over Q",
					"image(permutation_map(h), W) ∈ nf_fibre(F, K, Q)",
					By(
						action,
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
						isGroup,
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
					By(isGroup, operations, inGroup, group.InvIn.At(G, h)))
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
					By(Normalized, integerOps, atW))
				homs := a.Have(
					"h, h⁻¹ and f(W) are ring homomorphisms of the integers",
					"ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(h)) ∧ "+
						"ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(permutation_inverse(h))) ∧ "+
						"ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(f(W)))",
					By(automorphisms, inGroup, liftInG, inverseInG))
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
						integerRing,
						nativeAtW,
						homs,
						At(transport, a.TermAs[RingOps[Complex]]("nf_integers(K)"), h, liftW, p, W)))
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
					By(Normalized, operations, integerOps, transported))
				a.Show(
					"so the conjugate is the one element of G satisfying the congruence at h(W)",
					By(lifting, moved, conjugateInG, atImage))
			})
		// Two primes P and W over Q have one weight: by orbit–stabilizer their
		// decomposition groups have one order, which is the relative e·f, and
		// e and f multiply up the tower.
		equalWeights := ctx.Lemma(Statement{
			Binders: "∀F K:field_ops(complex). ∀Q P W:set(complex).",
			Hypotheses: []string{
				"nf_extension(F, K)",
				"nf_prime(F, Q)",
				"galois_over(K, F.carrier, K.carrier)",
				"P ∈ nf_fibre(F, K, Q)",
				"W ∈ nf_fibre(F, K, Q)",
				"group_action(nf_relative_group(F, K), nf_fibre(F, K, Q), «primeAction»)",
				"finite(nf_relative_group(F, K).carrier)",
			},
			Conclusion: "nf_weight(K, P) = nf_weight(K, W)",
		}, func(
			a *Argument,
			F, K *Expr[FieldOps[Complex]],
			Q, P, W *Expr[Set[Complex]],
			extension, primeQ, galois, overP, overW, action, finiteGroup Fact,
		) {
			G := a.TermAs[GroupOps[Permutation[Complex]]]("nf_relative_group(F, K)")
			fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, K, Q)")
			act := a.TermAs[Fun2[Permutation[Complex], Set[Complex], Set[Complex]]]("«primeAction»")
			orders := a.Have(
				"by orbit–stabilizer the decomposition group of a prime over Q has order |G| / |fibre|",
				Statement{
					Binders:    "∀V:set(complex).",
					Hypotheses: []string{"V ∈ nf_fibre(F, K, Q)"},
					Conclusion: "card(nf_relative_group(F, K).carrier) = " +
						"card(nf_fibre(F, K, Q)) * card(nf_stabilizer(F, K, V))",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Complex]]("V")
					over := b.Assume()
					orbit := b.Have(
						"the orbit of V is the primes over Q",
						"group_orbit(nf_relative_group(F, K), «primeAction», V) = nf_fibre(F, K, Q)",
						By(
							extension,
							primeQ,
							galois,
							over,
							GaloisPrimeAction.At(F, K, Q, V),
							group_action.GroupOrbitDef.At(G, act, V)))
					stabilizer := b.Have(
						"the stabilizer of V is its decomposition group",
						"group_stabilizer(nf_relative_group(F, K), «primeAction», V) = nf_stabilizer(F, K, V)",
						Simp(Fwd(NfStabilizerDef), Fwd(group_action.GroupStabilizerDef)),
						Refl())
					b.Show(
						"orbit–stabilizer at V",
						By(action, finiteGroup, over, orbit, stabilizer, group_action.OrbitStabilizer.At(G, fibre, act, V)))
				}))
			finiteFibre := a.Have(
				"finitely many primes lie over Q",
				"finite(nf_fibre(F, K, Q))",
				By(extension, primeQ, overW, RelativePrimeSplitting.At(F, K, Q, W)))
			nonempty := a.Have(
				"and at least one, W",
				"card(nf_fibre(F, K, Q)) ≠ 0",
				By(Normalized, overW, finiteFibre, cardinality.CardEqZero.At(fibre), set_basic.NotInEmpty.At(W)))
			sameOrder := a.Have(
				"so P and W have decomposition groups of one order",
				"card(nf_stabilizer(F, K, P)) = card(nf_stabilizer(F, K, W))",
				By(
					nonempty,
					overP,
					overW,
					orders.At(P),
					orders.At(W),
					nat_arith.MulEqLCancel.At(
						a.TermAs[Nat]("card(nf_fibre(F, K, Q))"),
						a.TermAs[Nat]("card(nf_stabilizer(F, K, P))"),
						a.TermAs[Nat]("card(nf_stabilizer(F, K, W))"))))
			products := a.Have(
				"over Q, e·f at a prime is e(Q) f(Q) times the order of its decomposition group",
				Statement{
					Binders:    "∀V:set(complex).",
					Hypotheses: []string{"V ∈ nf_fibre(F, K, Q)"},
					Conclusion: "nf_e(K, V) * nf_f(K, V) = nf_e(F, Q) * nf_f(F, Q) * card(nf_stabilizer(F, K, V))",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Complex]]("V")
					over := b.Assume()
					tower := b.Have(
						"e and f multiply up the tower",
						"nf_e(K, V) = nf_e(F, Q) * nf_rel_e(F, K, Q, V) ∧ nf_f(K, V) = nf_f(F, Q) * nf_rel_f(F, K, Q, V)",
						By(extension, primeQ, over, RelativePrimeSplitting.At(F, K, Q, V)))
					order := b.Have(
						"the decomposition group of V has order the relative e·f",
						"card(nf_stabilizer(F, K, V)) = nf_rel_e(F, K, Q, V) * nf_rel_f(F, K, Q, V)",
						By(extension, primeQ, galois, over, GaloisPrimeAction.At(F, K, Q, V)))
					b.Show(
						"multiply out",
						ByArith(tower, order))
				}))
			a.Show(
				"so P and W have the weight e·f / [K : ℚ] alike",
				By(
					sameOrder,
					overP,
					overW,
					products.At(P),
					products.At(W),
					NfWeightDef.At(K, P),
					NfWeightDef.At(K, W)))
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
				By(galois, NfGaloisDef.At(K)))
			prime := a.Have(
				"an unramified p is prime",
				"nat_prime(p)",
				By(unramified, NfUnramifiedDef.At(K, p)))
			F, Q, rationalBase := a.Unpack2As[FieldOps[Complex], Set[Complex]](
				GroupPremises(host, prime, RationalPrimeFibre.At(K, p)), "F", "Q")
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
			integers := a.TermAs[RingOps[Complex]]("nf_integers(K)")
			overP := a.Have(
				"P lies over Q",
				"P ∈ nf_fibre(F, K, Q)",
				By(Normalized, aboveP, fibreIsAbove))
			galoisOverF := a.Have(
				"K is Galois over F",
				"galois_over(K, F.carrier, K.carrier)",
				By(Normalized, galois, rationalCarrier, NfGaloisDef.At(K)))
			fieldK := a.Have(
				"K is a number field holding F as a subfield",
				"field_on(K) ∧ number_field(K) ∧ subfield(K, F.carrier)",
				By(Normalized, host, rationalCarrier, HostRationalExtension.At(K), NfHostDef.At(K)))
			groupFacts := a.Conjuncts(
				GroupPremises(fieldK, galoisOverF, RelativeGaloisGroup.At(F, K)),
				"the Galois group G of K over F is a group",
				"it is finite",
				"of order [K : F]",
				"made of the automorphisms of K over F",
				"its unit is the identity",
				"its inverse the inverse permutation",
				"and it composes as maps",
				"with fixed field F")
			isGroup, finiteGroup, overF := groupFacts[0], groupFacts[1], groupFacts[3]
			unit, inverse, composition := groupFacts[4], groupFacts[5], groupFacts[6]
			operations := a.Have(
				"so G is a group of permutations",
				"nf_relative_group(F, K).one = permutation_identity ∧ "+
					"nf_relative_group(F, K).inv = permutation_inverse ∧ "+
					"nf_relative_group(F, K).mul = permutation_compose",
				By(unit, inverse, composition))
			keeps := a.Have(
				"G carries the primes over Q to primes over Q",
				Statement{
					Binders:    "∀h:permutation(complex). ∀W:set(complex).",
					Hypotheses: []string{"h ∈ nf_relative_group(F, K).carrier", "W ∈ nf_fibre(F, K, Q)"},
					Conclusion: "image(permutation_map(h), W) ∈ nf_fibre(F, K, Q)",
				},
				Derive(func(b *Argument) {
					h := b.FixAs[Permutation[Complex]]("h")
					W := b.FixAs[Set[Complex]]("W")
					given := b.Assume()
					b.Show(
						"the primes over Q are the orbit of W",
						By(
							given,
							extension,
							primeQ,
							galoisOverF,
							GaloisPrimeAction.At(F, K, Q, W),
							set_image.FunInImage.At(
								b.TermAs[Fun[Permutation[Complex], Set[Complex]]](
									"λj:permutation(complex). image(permutation_map(j), W)"),
								carrier,
								h)))
				}))
			action := a.Have(
				"so G acts on them",
				"group_action(nf_relative_group(F, K), nf_fibre(F, K, Q), «primeAction»)",
				By(isGroup, unit, composition, keeps, group_action.PermutationActionOnSets.At(G, fibre)))
			transitive := a.Have(
				"transitively: the orbit of P is all of them",
				"group_orbit(nf_relative_group(F, K), «primeAction», P) = nf_fibre(F, K, Q)",
				By(
					extension,
					primeQ,
					overP,
					galoisOverF,
					GaloisPrimeAction.At(F, K, Q, P),
					group_action.GroupOrbitDef.At(G, act, P)))
			rationalIntegers := a.Have(
				"F holds the rational integers of K",
				"integer_image(field_ring(K)) ⊆ F.carrier",
				By(Normalized, fieldK, rationalCarrier, number_field.NumberFieldScalars.At(K)))
			automorphisms := a.Have(
				"each element of G is a ring automorphism of the integers of K",
				Statement{
					Binders:    "∀j:permutation(complex).",
					Hypotheses: []string{"j ∈ nf_relative_group(F, K).carrier"},
					Conclusion: "ring_homomorphism(nf_integers(K), nf_integers(K), permutation_map(j))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Permutation[Complex]]("j")
					inG := b.Assume()
					automorphism := b.Have(
						"j is an automorphism of K over F",
						"j ∈ field_automorphisms(K, F.carrier, K.carrier)",
						By(inG, overF))
					b.Show(
						"which restricts to the integers",
						By(
							fieldK,
							rationalIntegers,
							automorphism,
							AutomorphismOfIntegers.At(K, b.TermAs[Set[Complex]]("F.carrier"), j),
							ring_homomorphism.RingIsomorphismDef.At(
								integers,
								integers,
								b.TermAs[Fun[Complex, Complex]]("permutation_map(j)"))))
				}))
			integerRing := a.Have(
				"the integers of K form a commutative ring",
				"comm_ring_on(nf_integers(K))",
				By(host, IntegersCommRing.At(K)))
			subtraction := a.Have(
				"a restriction of the operations of ℂ subtracts as ℂ does",
				"restrict_field(complex_field_ops, K.carrier).sub = complex_sub",
				Simp(Fwd(complex_field.ComplexFieldOpsDef), Fwd(field.RestrictFieldDef), Fwd(field.FieldSubDef)),
				Basic())
			hostOperations := a.Have(
				"K subtracts, multiplies and has one as ℂ does",
				"K.sub = complex_sub ∧ K.mul = complex_mul ∧ K.one = &1",
				By(Normalized, host, subtraction, NfHostDef.At(K), HostOperations.At(K)))
			restricted := a.Have(
				"restriction to the integers keeps subtraction, multiplication and one",
				"restrict_ring(field_ring(K), nf_integers(K).carrier).sub = K.sub ∧ "+
					"restrict_ring(field_ring(K), nf_integers(K).carrier).mul = K.mul ∧ "+
					"restrict_ring(field_ring(K), nf_integers(K).carrier).one = K.one",
				Simp(
					Fwd(module_record.RestrictRingDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingSubDef),
					Fwd(module_record.RingMulDef),
					Fwd(module_record.RingOneDef)),
				Basic())
			integerOps := a.Have(
				"so the integers of K compute as ℂ does",
				"nf_integers(K).mul = complex_mul ∧ nf_integers(K).one = &1 ∧ nf_integers(K).sub = complex_sub",
				By(host, hostOperations, restricted, IntegersSubring.At(K)))
			maximal := a.Have(
				"the primes over Q are maximal ideals of the integers",
				"∀V:set(complex). V ∈ nf_fibre(F, K, Q) ⇒ maximal_ideal(nf_integers(K), V)",
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Complex]]("V")
					over := b.Assume()
					primeV := b.Have(
						"V is a nonzero prime of K",
						"nf_prime(K, V)",
						BySets(over, NfFibreDef.At(F, K, Q)))
					b.Show(
						"a nonzero prime of the integers is maximal",
						By(host, primeV, NonzeroPrimeMaximal.At(K, V)))
				}))
			f, lifting := a.UnpackAs[Fun[Set[Complex], Permutation[Complex]]](
				GroupPremises(
					extension,
					primeQ,
					galoisOverF,
					fibreIsAbove,
					norm,
					unramifiedQ,
					unramified,
					action,
					integerRing,
					integerOps,
					maximal,
					automorphisms,
					At(lifts, F, K, Q, p)),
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
				By(
					action,
					isGroup,
					operations,
					integerRing,
					integerOps,
					automorphisms,
					lifting,
					At(conjugateLifts, F, K, Q, p, f)))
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
					moved := b.Have(
						"h moves W to a prime over Q",
						"image(permutation_map(h), W) ∈ nf_fibre(F, K, Q)",
						By(action, given, group_action.ActIn.At(G, fibre, act, h, W)))
					b.Show(
						"and the primes over Q have one weight",
						By(
							extension,
							primeQ,
							galoisOverF,
							given,
							moved,
							action,
							finiteGroup,
							At(equalWeights, F, K, Q, b.TermAs[Set[Complex]]("image(permutation_map(h), W)"), W)))
				}))
			finiteFibre := a.Have(
				"finitely many primes lie over Q",
				"finite(nf_fibre(F, K, Q))",
				By(extension, primeQ, overP, RelativePrimeSplitting.At(F, K, Q, P)))
			total := a.Have(
				"their weights sum to one",
				"sum(nf_fibre(F, K, Q), nf_weight(K)) = &1",
				By(Normalized, host, prime, fibreIsAbove, PrimeWeightSum.At(K, p)))
			sameGroup := a.Have(
				"G is the Galois group of K",
				"nf_relative_group(F, K) = nf_group(K)",
				By(rationalCarrier, NfRelativeGroupDef.At(F, K), NfGroupDef.At(K)))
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
					NfConjugatesDef.At(K, g)))
			masses := a.Have(
				"so the primes with Frobenius element g carry mass one over "+
					"the class of g if f(P) is conjugate to g, and none otherwise",
				"sum({W:set(complex) | W ∈ nf_fibre(F, K, Q) ∧ f(W) = g}, nf_weight(K)) = "+
					"COND(f(P) ∈ nf_conjugates(K, g), &1 / &card(nf_conjugates(K, g)), &0)",
				By(
					class,
					action,
					overP,
					inG,
					transitive,
					lands,
					conjugates,
					invariant,
					finiteFibre,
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
				By(unramified, counted, NfFrobWeightDef.At(K, g, p)))
			onItself := a.Have(
				"G acts on itself by conjugation",
				"group_action(nf_relative_group(F, K), "+
					"    nf_relative_group(F, K).carrier, "+
					"    «conjugation»(nf_relative_group(F, K)))",
				By(isGroup, group_action.ElementConjugationAction.At(G)))
			classInG := a.Have(
				"the class of g lies in G",
				"nf_conjugates(K, g) ⊆ nf_relative_group(F, K).carrier",
				BySets(class, onItself, inG, group_action.OrbitSubset.At(G, carrier, conjugation, g)))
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
