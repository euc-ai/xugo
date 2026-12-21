// decomposition_extension.go — an element of the decomposition group of W keeps the order at
// W, and so extends to the completion at W: the limits along a sequence of E and along its
// transform pair into the graph of a ring automorphism of the completion, which fixes the
// image of the lift.

package local_decomposition_group

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// StabilizerPreservesOrder — an automorphism of E over F that maps the prime
// W onto itself keeps the order at W of every nonzero element of E. On a
// nonzero integer the order is read off the powers of W it lies in, which the
// automorphism maps onto themselves; a nonzero element is a quotient of two
// nonzero integers, whose orders subtract.
var StabilizerPreservesOrder = stabilizerPreservesOrderThm{family.Add(registry.ProofEntry{
	Name: "StabilizerPreservesOrder",
	Key:  "prop_8ae9e8495b361f87",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"g ∈ nf_stabilizer(F, E, W)",
			"x ∈ E.carrier",
			"x ≠ E.zero",
		},
		Conclusion: "nf_order(E, W, permutation_map(g, x)) = nf_order(E, W, x)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			primePowerMembershipInvariant := ctx.Lemma(Statement{
				Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex). ∀n:num. ∀x:complex.",
				Hypotheses: []string{
					"nf_host(E)",
					"nf_prime(E, W)",
					"ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
					"image(permutation_map(g), W) = W",
				},
				Conclusion: "permutation_map(g, x) ∈ ideal_pow(nf_integers(E), W, n) ⇔ " +
					"x ∈ ideal_pow(nf_integers(E), W, n)",
			},
				func(
					a *Argument,
					E *Expr[FieldOps[Complex]],
					W *Expr[Set[Complex]],
					g *Expr[Permutation[Complex]],
					n *Expr[Nat],
					x *Expr[Complex],
					host, prime, integerAutomorphism, fixesPrime Fact,
				) {
					gMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
					integerRing := a.Have(
						"The integers of E form a commutative ring",
						"comm_ring_on(nf_integers(E))",
						By(host, number_field_places.IntegersCommRing.At(E)),
					)
					primeIdeal := a.Have(
						"W is an ideal of the integers of E",
						"ring_ideal(nf_integers(E), W)",
						By(host, prime, number_field_places.NonzeroPrimeIdeal.At(E, W)),
					)
					fixedPrimePower := a.Have(
						"g maps W, and hence its n-th power, onto itself",
						"image(permutation_map(g), ideal_pow(nf_integers(E), W, n)) = ideal_pow(nf_integers(E), W, n)",
						By(
							primeIdeal,
							fixesPrime,
							integerAutomorphism,
							ring_homomorphism.IdealPowerImage.Read(integerRing).At(
								a.TermAs[RingOps[Complex]]("nf_integers(E)"),
								gMap,
								W,
								n)),
					)
					permutationInjective := a.Have(
						"g is one-to-one",
						"injective_on(𝕌, permutation_map(g))",
						By(symmetric_group.MapBijective.At(g)),
					)
					a.Show(
						"Invert the automorphism to recover ideal membership",
						BySets(
							fixedPrimePower,
							permutationInjective,
							functions.InjectiveOnDef.At(a.TermAs[Set[Complex]]("𝕌"), gMap)),
					)
				})
			nonnegativeCutsDetermineOrder := ctx.Lemma(Statement{
				Binders: "∀u v:int.",
				Hypotheses: []string{
					"0 ≤ u",
					"0 ≤ v",
					"∀n:num. n ≤ u ⇔ n ≤ v",
				},
				Conclusion: "u = v",
			},
				func(a *Argument, u, v *Expr[Int], uNonneg, vNonneg, sameCuts Fact) {
					equalIntegerLowerBounds := a.Have(
						"u and v have the same nonnegative lower bounds in ℤ",
						"∀i:int. 0 ≤ i ⇒ (i ≤ u ⇔ i ≤ v)",
						By(sameCuts, int_embed.ForallNonneg.At(a.TermAs[Set[Int]]("λi:int. i ≤ u ⇔ i ≤ v"))),
					)
					a.Show(
						"Each of u and v is a lower bound of the other",
						ByArith(uNonneg, vNonneg, At(equalIntegerLowerBounds, u), At(equalIntegerLowerBounds, v)),
					)
				})
			stabilizerOrderOnIntegers := ctx.Lemma(Statement{
				Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex). ∀x:complex.",
				Hypotheses: []string{
					"nf_host(E)",
					"nf_prime(E, W)",
					"ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
					"image(permutation_map(g), W) = W",
					"x ∈ nf_integers(E).carrier",
					"x ≠ E.zero",
				},
				Conclusion: "nf_order(E, W, permutation_map(g, x)) = nf_order(E, W, x)",
			},
				func(
					a *Argument,
					E *Expr[FieldOps[Complex]],
					W *Expr[Set[Complex]],
					g *Expr[Permutation[Complex]],
					x *Expr[Complex],
					host, prime, integerAutomorphism, fixesPrime, xIntegral, nonzero Fact,
				) {
					integersE := a.TermAs[RingOps[Complex]]("nf_integers(E)")
					gMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
					transformed := a.TermAs[Complex]("permutation_map(g, x)")
					integerAction := a.Have(
						"g restricts to a ring homomorphism of the integers of E",
						"ring_homomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
						By(integerAutomorphism, ring_homomorphism.RingIsomorphismDef.At(integersE, integersE, gMap)),
					)
					transformedInteger := a.Have(
						"g(x) is an integer of E",
						"permutation_map(g, x) ∈ nf_integers(E).carrier",
						By(xIntegral, At(ring_homomorphism.MapIn.Read(integerAction), x)),
					)
					fixesZero := a.Have(
						"g fixes zero",
						"permutation_map(g, E.zero) = E.zero",
						By(ring_homomorphism.MapZero.Read(integerAction)),
					)
					permutationInjective := a.Have(
						"g is one-to-one",
						"injective_on(𝕌, permutation_map(g))",
						By(symmetric_group.MapBijective.At(g)),
					)
					transformedNonzero := a.Have(
						"g(x) is not zero",
						"permutation_map(g, x) ≠ E.zero",
						BySets(
							nonzero,
							fixesZero,
							permutationInjective,
							functions.InjectiveOnDef.At(a.TermAs[Set[Complex]]("𝕌"), gMap)),
					)
					nonnegativeOrders := a.Have(
						"The orders of the integers g(x) and x are nonnegative",
						"0 ≤ nf_order(E, W, permutation_map(g, x)) ∧ 0 ≤ nf_order(E, W, x)",
						By(
							prime,
							xIntegral,
							nonzero,
							host,
							transformedInteger,
							transformedNonzero,
							number_field_places.IntegralOrder.At(E, W, transformed),
							number_field_places.IntegralOrder.At(E, W, x)),
					)
					equalIdealThresholds := a.Have(
						"g(x) and x lie in the same powers of W, so their orders have the same lower bounds",
						"∀n:num. n ≤ nf_order(E, W, permutation_map(g, x)) ⇔ n ≤ nf_order(E, W, x)",
						a.ForEach(func(n *Expr[Nat]) Action {
							return By(
								host,
								prime,
								integerAutomorphism,
								fixesPrime,
								xIntegral,
								nonzero,
								transformedInteger,
								transformedNonzero,
								local_fields.PrimePowerByOrder.At(E, W, n, transformed),
								local_fields.PrimePowerByOrder.At(E, W, n, x),
								At(primePowerMembershipInvariant, E, W, g, n, x))
						}),
					)
					a.Show(
						"The same prime-power tests determine the same order",
						By(
							nonnegativeOrders,
							equalIdealThresholds,
							At(
								nonnegativeCutsDetermineOrder,
								a.TermAs[Int]("nf_order(E, W, permutation_map(g, x))"),
								a.TermAs[Int]("nf_order(E, W, x)"))),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					W *Expr[Set[Complex]],
					g *Expr[Permutation[Complex]],
					x *Expr[Complex],
					host, prime, stabilizer, xIn, nonzero Fact,
				) {
					ringE := a.TermAs[RingOps[Complex]]("field_ring(E)")
					gMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
					automorphism := a.Have(
						"g is an automorphism of E over F",
						"g ∈ field_automorphisms(E, F.carrier, E.carrier)",
						BySets(Normalized, stabilizer, number_field_places.NfStabilizerDef.At(F, E, W)),
					)
					fixesPrime := a.Have(
						"g maps W onto itself",
						"image(permutation_map(g), W) = W",
						BySets(stabilizer, number_field_places.NfStabilizerDef.At(F, E, W)),
					)
					integerAutomorphism := a.Have(
						"g restricts to a ring automorphism of the integers of E",
						"ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
						By(
							host,
							automorphism,
							number_field_places.IntegersSubring.At(E),
							galois_primes.AutomorphismRestrictsToIntegers.At(E, a.TermAs[Set[Complex]]("F.carrier"), g)),
					)
					globalField := a.Have(
						"E is a field",
						"field_on(E)",
						By(host, number_field_places.IntegersSubring.At(E)),
					)
					globalRingIsomorphism := a.Have(
						"g is a ring automorphism of E",
						"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
						By(
							automorphism,
							field_automorphism.FieldAutomorphismsAsRingAutomorphisms.Read(globalField).At(
								a.TermAs[Set[Complex]]("F.carrier"))),
					)
					globalRingMap := a.Have(
						"g is a ring homomorphism of E",
						"ring_homomorphism(field_ring(E), field_ring(E), permutation_map(g))",
						By(globalRingIsomorphism, ring_homomorphism.RingIsomorphismDef.At(ringE, ringE, gMap)),
					)
					numerator, denominator, clearedDenominator := a.Obtain2As[Complex, Complex](
						"x·d = a for nonzero integers a and d of E",
						"∃a d:complex. "+
							"    a ∈ nf_integers(E).carrier ∧ "+
							"    d ∈ nf_integers(E).carrier ∧ "+
							"    a ≠ E.zero ∧ "+
							"    d ≠ E.zero ∧ "+
							"    E.mul(x, d) = a",
						By(
							host,
							xIn,
							nonzero,
							number_field_places.ClearDenominator.At(E, x),
							number_field_places.HostOperations.At(E)),
					)
					denominatorInField := a.Have(
						"d lies in E",
						"d ∈ E.carrier",
						BySets(host, clearedDenominator, number_field_places.HostRingOperations.At(E)),
					)
					nonzeroImages := a.Have(
						"g(x) and g(d) are nonzero elements of E",
						"permutation_map(g, x) ∈ E.carrier ∧ "+
							"permutation_map(g, d) ∈ E.carrier ∧ "+
							"permutation_map(g, x) ≠ E.zero ∧ "+
							"permutation_map(g, d) ≠ E.zero",
						By(
							xIn,
							nonzero,
							clearedDenominator,
							denominatorInField,
							field.FieldRingDef,
							globalRingIsomorphism,
							At(ring_homomorphism.MapIn.Read(globalRingMap), x),
							At(ring_homomorphism.MapIn.Read(globalRingMap), denominator),
							At(ring_homomorphism.ZeroIffImageZero.Read(globalRingMap), x),
							At(ring_homomorphism.ZeroIffImageZero.Read(globalRingMap), denominator),
							ring_homomorphism.RingIsomorphismDef.At(ringE, ringE, gMap)),
					)
					transformedNumerator := a.Have(
						"g(x)·g(d) = g(a)",
						"E.mul(permutation_map(g, x), permutation_map(g, d)) = permutation_map(g, a)",
						By(
							xIn,
							clearedDenominator,
							denominatorInField,
							field.FieldRingDef,
							At(ring_homomorphism.MapMul.Read(globalRingMap), x, denominator)),
					)
					numeratorDenominatorOrders := a.Have(
						"g keeps the orders of the integers a and d",
						"nf_order(E, W, permutation_map(g, a)) = nf_order(E, W, a) ∧ "+
							"nf_order(E, W, permutation_map(g, d)) = nf_order(E, W, d)",
						By(
							host,
							prime,
							integerAutomorphism,
							fixesPrime,
							clearedDenominator,
							At(stabilizerOrderOnIntegers, E, W, g, numerator),
							At(stabilizerOrderOnIntegers, E, W, g, denominator)),
					)
					transformedProductOrder := a.Have(
						"The order of g(x)·g(d) is the sum of the orders of g(x) and g(d)",
						"nf_order(E, W, permutation_map(g, x)) + nf_order(E, W, permutation_map(g, d)) = "+
							"nf_order(E, W, permutation_map(g, a))",
						By(
							host,
							nonzeroImages,
							transformedNumerator,
							number_field_places.HostOperations.At(E),
							number_field_places.OrderProduct.At(
								E,
								W,
								a.TermAs[Complex]("permutation_map(g, x)"),
								a.TermAs[Complex]("permutation_map(g, d)"))),
					)
					originalProductOrder := a.Have(
						"The order of x·d is the sum of the orders of x and d",
						"nf_order(E, W, x) + nf_order(E, W, d) = nf_order(E, W, a)",
						By(
							host,
							xIn,
							nonzero,
							clearedDenominator,
							denominatorInField,
							number_field_places.HostOperations.At(E),
							number_field_places.OrderProduct.At(E, W, x, denominator)),
					)
					a.Show(
						"Subtract the common denominator order from the two product orders",
						ByArith(transformedProductOrder, originalProductOrder, numeratorDenominatorOrders),
					)
				})
		}),
})}

// AdicStabilizerExtension extends a global prime stabilizer element to the
// completion, with the same action on embedded global elements. The graph
// pairs the limits of a sequence and its transform. Sequences from the base
// field show that the extension fixes the completed base.
var AdicStabilizerExtension = adicStabilizerExtensionThm{family.Add(registry.ProofEntry{
	Name: "AdicStabilizerExtension",
	Key:  "prop_49c7151e3c75c9a4",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀g:permutation(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"g ∈ nf_stabilizer(F, E, W)",
		},
		Conclusion: "∃h:permutation(complex). " +
			"    h ∈ «Glocal».carrier ∧ " +
			"    (∀x:complex. " +
			"        x ∈ E.carrier ⇒ " +
			"        permutation_map(h, adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x)))",
		Abbrev: Abbrev{
			{Name: "limPairs", Text: "{p:prod(complex, complex) | " +
				"    ∃a:(num → complex). " +
				"        (∀i:num. a(i) ∈ E.carrier) ∧ " +
				"        adic_converges(adic_field(E, W), " +
				"            adic_order(E, W), " +
				"            λi:num. adic_map(E, W, a(i)), " +
				"            fst(p)) ∧ " +
				"        adic_converges(adic_field(E, W), " +
				"            adic_order(E, W), " +
				"            λi:num. adic_map(E, W, permutation_map(g, a(i))), " +
				"            snd(p))}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			stabilizerAutomorphism := proveStabilizerAutomorphism(ctx)
			transformedEmbedding, pairedLimitsGiveIsomorphism := provePairedLimitAction(ctx)
			liftApproximatedByBase := proveLiftedBaseApproximation(ctx)
			return ctx.Theorem(headline,
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W *Expr[Set[Complex]],
					g *Expr[Permutation[Complex]],
					extension, prime, above, stabilizer Fact,
				) {
					hosts := local_field_extension.ExtensionHosts(a, extension, above)
					model := local_field_extension.ChosenModelParts(a, hosts[1], hosts[3], E, W)
					EW := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
					vW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
					baseField := a.TermAs[Set[Complex]]("«baseField»")
					automorphism := a.Conjuncts(
						GroupPremises(extension, stabilizer, At(stabilizerAutomorphism, F, E, W, g)),
						"g is a ring automorphism of E",
						"g fixes F pointwise")
					keepsOrder := a.Have(
						"g keeps the order at W of every nonzero element of E",
						Statement{
							Binders: "∀u:complex.",
							Hypotheses: []string{
								"u ∈ E.carrier",
								"u ≠ E.zero",
							},
							Conclusion: "nf_order(E, W, permutation_map(g, u)) = nf_order(E, W, u)",
						},
						a.ForEach(func(u *Expr[Complex]) Action {
							return By(hosts[1], hosts[3], stabilizer, StabilizerPreservesOrder.At(F, E, W, g, u))
						}),
					)
					transformedEmbedding := a.Have(
						"g followed by the embedding is a ring homomorphism into the completion",
						"ring_homomorphism(field_ring(E), "+
							"    field_ring(adic_field(E, W)), "+
							"    λc:complex. adic_map(E, W, permutation_map(g, c)))",
						By(hosts[1], hosts[3], automorphism[0], At(transformedEmbedding, E, W, g)),
					)
					embeddedInCompletion := a.Have(
						"E embeds into its completion",
						"∀x:complex. x ∈ E.carrier ⇒ adic_map(E, W, x) ∈ adic_field(E, W).carrier",
						By(ring_homomorphism.MapIn.Read(model[2])),
					)
					_, pairedLimitIsomorphism := a.Obtain(
						"The paired limits are the graph of a ring automorphism k of the completion",
						"∃k:(complex → complex). "+
							"    ring_isomorphism(field_ring(adic_field(E, W)), field_ring(adic_field(E, W)), k) ∧ "+
							"    (∀a:(num → complex). ∀y z:complex. "+
							"        (∀i:num. a(i) ∈ E.carrier) ∧ "+
							"        adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, a(i)), y) ∧ "+
							"        adic_converges(adic_field(E, W), "+
							"            adic_order(E, W), "+
							"            λi:num. adic_map(E, W, permutation_map(g, a(i))), "+
							"            z) ⇒ "+
							"        k(y) = z)",
						By(hosts[1], hosts[3], automorphism[0], keepsOrder, At(pairedLimitsGiveIsomorphism, E, W, g)),
					)
					pairedLimit := a.Conjuncts(
						pairedLimitIsomorphism,
						"k is a ring automorphism of the completion",
						"k sends the limit along a sequence of E to the limit along its transform")
					fixesLiftedPoint := a.Have(
						"k fixes the lift of every point of the completion at P",
						"∀y:complex. y ∈ adic_field(F, P).carrier ⇒ k(«lift»(y)) = «lift»(y)",
						Derive(func(d *Argument) {
							y := d.FixAs[Complex]("y")
							lowerPoint := d.Assume()
							lifted := d.TermAs[Complex]("«lift»(y)")
							approximants, lowerApproximations := d.ObtainAs[Fun[Nat, Complex]](
								"The lift of y is the limit of the images of a sequence of F",
								"∃a:(num → complex). "+
									"    (∀i:num. a(i) ∈ F.carrier) ∧ "+
									"    adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, a(i)), «lift»(y))",
								By(extension, prime, above, lowerPoint, At(liftApproximatedByBase, F, E, P, W, y)),
							)
							approximation := d.Conjuncts(
								lowerApproximations,
								"The approximants lie in F",
								"Their images converge to the lift of y")
							termsInUpper := d.Have(
								"The approximants lie in E",
								"∀i:num. a(i) ∈ E.carrier",
								BySets(Normalized, approximation[0], hosts[2]),
							)
							originalAndTransformedSequences := d.Have(
								"g fixes the approximants, so their transform is the same sequence",
								"(λi:num. adic_map(E, W, permutation_map(g, a(i)))) = λi:num. adic_map(E, W, a(i))",
								Funext(),
								Derive(func(b *Argument) {
									i := b.FixAs[Nat]("i")
									b.Show(
										"g fixes a(i), a point of F",
										By(Normalized, At(approximation[0], i), At(automorphism[1], b.TermAs[Complex]("a(i)"))),
									)
								}),
							)
							d.Show(
								"The base sequence gives identical paired limits",
								By(
									termsInUpper,
									approximation[1],
									originalAndTransformedSequences,
									At(pairedLimit[1], approximants, lifted, lifted)),
							)
						}),
					)
					fixesCompletedBase := a.Have(
						"k fixes the completed base field pointwise",
						"∀y:complex. y ∈ «baseField» ⇒ k(y) = y",
						Derive(func(d *Argument) {
							y := d.FixAs[Complex]("y")
							basePoint := d.Assume()
							t, lowerPreimage := d.ObtainAs[Complex](
								"y is the lift of a point t of the completion at P",
								"∃t:complex. y = «lift»(t) ∧ t ∈ adic_field(F, P).carrier",
								By(
									basePoint,
									local_field_extension.AdicBaseDef.At(F, E, P, W),
									set_basic.InImage.At(
										d.TermAs[Fun[Complex, Complex]]("«lift»"),
										d.TermAs[Set[Complex]]("adic_field(F, P).carrier"),
										y)),
							)
							d.Show(
								"k fixes the lift of t",
								By(Normalized, lowerPreimage, At(fixesLiftedPoint, t)),
							)
						}),
					)
					agreesOnGlobalField := a.Have(
						"k agrees with g on the embedded elements of E",
						"∀x:complex. x ∈ E.carrier ⇒ k(adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x))",
						Derive(func(d *Argument) {
							x := d.FixAs[Complex]("x")
							globalPoint := d.Assume()
							embedded := d.TermAs[Complex]("adic_map(E, W, x)")
							transformedEmbedded := d.TermAs[Complex]("adic_map(E, W, permutation_map(g, x))")
							constantEmbeddedLimit := d.Have(
								"The constant sequence at the image of x converges to it",
								"adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, x), adic_map(E, W, x))",
								By(
									globalPoint,
									At(embeddedInCompletion, x),
									model[0],
									field_completion.AdicLimitConstant.At(EW, vW, embedded)),
							)
							transformedPointInField := d.Have(
								"The image of g(x) lies in the completion",
								"adic_map(E, W, permutation_map(g, x)) ∈ adic_field(E, W).carrier",
								By(globalPoint, field.FieldRingDef, At(ring_homomorphism.MapIn.Read(transformedEmbedding), x)),
							)
							constantTransformedLimit := d.Have(
								"The constant sequence at the image of g(x) converges to it",
								"adic_converges(adic_field(E, W), "+
									"    adic_order(E, W), "+
									"    λi:num. adic_map(E, W, permutation_map(g, x)), "+
									"    adic_map(E, W, permutation_map(g, x)))",
								By(
									transformedPointInField,
									model[0],
									field_completion.AdicLimitConstant.At(EW, vW, transformedEmbedded)),
							)
							d.Show(
								"Constant sequences identify the action on global elements",
								By(
									globalPoint,
									constantEmbeddedLimit,
									constantTransformedLimit,
									At(pairedLimit[1], d.TermAs[Fun[Nat, Complex]]("λi:num. x"), embedded, transformedEmbedded)),
							)
						}),
					)
					h, localAutomorphism := a.ObtainAs[Permutation[Complex]](
						"k is an automorphism h of the completion over the completed base",
						"∃h:permutation(complex). "+
							"    h ∈ field_automorphisms(adic_field(E, W), «baseField», adic_field(E, W).carrier) ∧ "+
							"    (∀z:complex. z ∈ adic_field(E, W).carrier ⇒ permutation_map(h, z) = k(z))",
						By(
							pairedLimit[0],
							fixesCompletedBase,
							field_automorphism.FieldAutomorphismsAsRingAutomorphisms.Read(model[0]).At(baseField)),
					)
					a.Take(h)
					localGroupMember := a.Have(
						"h lies in the local Galois group",
						"h ∈ «Glocal».carrier",
						By(
							localAutomorphism,
							local_field_extension.AdicGroupDef.At(F, E, P, W),
							field_automorphism.GaloisGroupCarrier.At(
								EW, baseField, a.TermAs[Set[Complex]]("adic_field(E, W).carrier"))),
					)
					actsOnEmbeddedElements := a.Have(
						"h acts on the embedded elements of E as g does",
						Statement{
							Binders: "∀x:complex.",
							Hypotheses: []string{
								"x ∈ E.carrier",
							},
							Conclusion: "permutation_map(h, adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x))",
						},
						Derive(func(d *Argument) {
							x := d.FixAs[Complex]("x")
							globalPoint := d.Assume()
							d.Show(
								"h agrees with k on the completion, and k with g on embedded elements",
								By(globalPoint, At(embeddedInCompletion, x), localAutomorphism, At(agreesOnGlobalField, x)),
							)
						}),
					)
					a.Show(
						"The local automorphism realizes the prescribed global action",
						By(localGroupMember, actsOnEmbeddedElements),
					)
				})
		}),
})}

// proveStabilizerAutomorphism reads an element g of the stabilizer of W as a
// ring automorphism of E fixing F.
func proveStabilizerAutomorphism(ctx *Script) *GoalStackNode {
	stabilizerAutomorphism := ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"g ∈ nf_stabilizer(F, E, W)",
		},
		Conclusion: "ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g)) ∧ " +
			"(∀x:complex. x ∈ F.carrier ⇒ permutation_map(g, x) = x)",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			extension, stabilizer Fact,
		) {
			numberFieldHost := a.Have(
				"E is a number field in ℂ",
				"nf_host(E)",
				By(extension, number_field_places.NfExtensionDef.At(F, E)),
			)
			globalField := a.Have(
				"E is a field",
				"field_on(E)",
				By(numberFieldHost, number_field_places.IntegersSubring.At(E)),
			)
			globalAutomorphism := a.Have(
				"g is an automorphism of E over F",
				"g ∈ field_automorphisms(E, F.carrier, E.carrier)",
				BySets(Normalized, stabilizer, number_field_places.NfStabilizerDef.At(F, E, W)),
			)
			a.Show(
				"An automorphism of E over F is a ring automorphism of E fixing F",
				By(
					globalAutomorphism,
					field_automorphism.FieldAutomorphismsAsRingAutomorphisms.Read(globalField).At(
						a.TermAs[Set[Complex]]("F.carrier"))),
			)
		})
	return stabilizerAutomorphism
}

// provePairedLimitAction extends a ring automorphism g of E that keeps the
// order at W using the graph of paired limits. Equal adic distances preserve
// the Cauchy condition. It returns g followed by the embedding of E, a ring
// homomorphism into the completion, and the isomorphism the graph defines.
func provePairedLimitAction(
	ctx *Script,
) (*GoalStackNode, *GoalStackNode) {
	transformedEmbedding := ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
		},
		Conclusion: "ring_homomorphism(field_ring(E), " +
			"    field_ring(adic_field(E, W)), " +
			"    λc:complex. adic_map(E, W, permutation_map(g, c)))",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			host, prime, automorphism Fact,
		) {
			model := local_field_extension.ChosenModelParts(a, host, prime, E, W)
			ringE := a.TermAs[RingOps[Complex]]("field_ring(E)")
			gMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
			globalRingMap := a.Have(
				"g is a ring homomorphism of E",
				"ring_homomorphism(field_ring(E), field_ring(E), permutation_map(g))",
				By(automorphism, ring_homomorphism.RingIsomorphismDef.At(ringE, ringE, gMap)),
			)
			a.Show(
				"The action followed by the embedding is a composite of ring homomorphisms",
				By(
					globalRingMap,
					model[2],
					ring_homomorphism.RingHomCompose.At(
						ringE,
						ringE,
						a.TermAs[RingOps[Complex]]("field_ring(adic_field(E, W))"),
						gMap,
						a.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"))),
			)
		})
	automorphismPreservesBalls := ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex). ∀x:complex. ∀n:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
			"∀u:complex. " +
				"    u ∈ E.carrier ∧ u ≠ E.zero ⇒ nf_order(E, W, permutation_map(g, u)) = nf_order(E, W, u)",
			"x ∈ E.carrier",
		},
		Conclusion: "adic_map(E, W, permutation_map(g, x)) ∈ " +
			"adic_ball(adic_field(E, W), adic_order(E, W), n) ⇔ " +
			"adic_map(E, W, x) ∈ adic_ball(adic_field(E, W), adic_order(E, W), n)",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			x *Expr[Complex],
			n *Expr[Nat],
			host, prime, automorphism, keepsOrder, xIn Fact,
		) {
			globalField := a.Have(
				"E is a field",
				"field_on(E)",
				By(host, number_field_places.IntegersSubring.At(E)),
			)
			model := local_field_extension.ChosenModelParts(a, host, prime, E, W)
			ringE := a.TermAs[RingOps[Complex]]("field_ring(E)")
			gMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
			gx := a.TermAs[Complex]("permutation_map(g, x)")
			globalRingMap := a.Have(
				"g is a ring homomorphism of E",
				"ring_homomorphism(field_ring(E), field_ring(E), permutation_map(g))",
				By(automorphism, ring_homomorphism.RingIsomorphismDef.At(ringE, ringE, gMap)),
			)
			injectiveAction := a.Have(
				"g is one-to-one on E",
				"injective_on(E.carrier, permutation_map(g))",
				By(automorphism, field.FieldRingDef, ring_homomorphism.RingIsomorphismDef.At(ringE, ringE, gMap)),
			)
			injectiveEmbedding := a.Have(
				"The embedding of E into its completion is one-to-one",
				"injective_on(E.carrier, adic_map(E, W))",
				By(
					globalField,
					model[0],
					model[2],
					ring_homomorphism.FieldHomomorphismInjective.At(
						E,
						a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						a.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"))),
			)
			actionAndZeroTest := a.Have(
				"g(x) lies in E and is zero exactly when x is",
				"permutation_map(g, x) ∈ E.carrier ∧ (permutation_map(g, x) = E.zero ⇔ x = E.zero)",
				By(
					xIn,
					field.FieldRingDef,
					injectiveAction,
					At(ring_homomorphism.MapIn.Read(globalRingMap), x),
					At(ring_homomorphism.ZeroIffImageZero.Read(globalRingMap), x)),
			)
			imageAndZeroTest := a.Have(
				"The image of x lies in the completion and is zero exactly when x is",
				"adic_map(E, W, x) ∈ adic_field(E, W).carrier ∧ "+
					"(adic_map(E, W, x) = adic_field(E, W).zero ⇔ x = E.zero)",
				By(
					xIn,
					field.FieldRingDef,
					injectiveEmbedding,
					At(ring_homomorphism.MapIn.Read(model[2]), x),
					At(ring_homomorphism.ZeroIffImageZero.Read(model[2]), x)),
			)
			transformedImageAndZeroTest := a.Have(
				"The image of g(x) lies in the completion and is zero exactly when x is",
				"adic_map(E, W, permutation_map(g, x)) ∈ adic_field(E, W).carrier ∧ "+
					"(adic_map(E, W, permutation_map(g, x)) = adic_field(E, W).zero ⇔ x = E.zero)",
				By(
					actionAndZeroTest,
					field.FieldRingDef,
					injectiveEmbedding,
					At(ring_homomorphism.MapIn.Read(model[2]), gx),
					At(ring_homomorphism.ZeroIffImageZero.Read(model[2]), gx)),
			)
			nonzeroOrdersAgree := a.Have(
				"For nonzero x the images of g(x) and x have the same order",
				Statement{
					Hypotheses: []string{
						"x ≠ E.zero",
					},
					Conclusion: "adic_order(E, W, adic_map(E, W, permutation_map(g, x))) = " +
						"adic_order(E, W, adic_map(E, W, x))",
				},
				Derive(func(d *Argument) {
					nonzeroInput := d.Assume()
					d.Show(
						"The embedding keeps orders, and g keeps the order of x",
						By(xIn, nonzeroInput, actionAndZeroTest, At(model[3], x), At(model[3], gx), At(keepsOrder, x)),
					)
				}),
			)
			a.Show(
				"Both images lie in the completion and are zero together; when they are not, their orders agree",
				Simp(Fwd(field_completion.AdicBallDef)),
				By(imageAndZeroTest, transformedImageAndZeroTest, nonzeroOrdersAgree),
			)
		})
	automorphismPreservesDistances := ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀W:set(complex). " +
			"∀g:permutation(complex). " +
			"∀x y:complex. " +
			"∀n:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
			"∀u:complex. " +
				"    u ∈ E.carrier ∧ u ≠ E.zero ⇒ nf_order(E, W, permutation_map(g, u)) = nf_order(E, W, u)",
			"x ∈ E.carrier",
			"y ∈ E.carrier",
		},
		Conclusion: "adic_field(E, W).sub(adic_map(E, W, permutation_map(g, x)), " +
			"    adic_map(E, W, permutation_map(g, y))) ∈ " +
			"adic_ball(adic_field(E, W), adic_order(E, W), n) ⇔ " +
			"adic_field(E, W).sub(adic_map(E, W, x), adic_map(E, W, y)) ∈ " +
			"adic_ball(adic_field(E, W), adic_order(E, W), n)",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			x, y *Expr[Complex],
			n *Expr[Nat],
			host, prime, automorphism, keepsOrder, xIn, yIn Fact,
		) {
			globalField := a.Have(
				"E is a field",
				"field_on(E)",
				By(host, number_field_places.IntegersSubring.At(E)),
			)
			model := local_field_extension.ChosenModelParts(a, host, prime, E, W)
			globalRing := a.Have(
				"E is a commutative ring",
				"comm_ring_on(field_ring(E))",
				By(globalField, field.RingOn.At(E)),
			)
			differenceInField := a.Have(
				"x − y lies in E",
				"E.sub(x, y) ∈ E.carrier",
				By(xIn, yIn, field.FieldRingDef, At(comm_ring.SubIn.Read(globalRing), x, y)),
			)
			transformedEmbedding := a.Have(
				"g followed by the embedding is a ring homomorphism into the completion",
				"ring_homomorphism(field_ring(E), "+
					"    field_ring(adic_field(E, W)), "+
					"    λc:complex. adic_map(E, W, permutation_map(g, c)))",
				By(host, prime, automorphism, At(transformedEmbedding, E, W, g)),
			)
			embeddingOfDifference := a.Have(
				"The embedding carries x − y to the difference of the images",
				"adic_map(E, W, E.sub(x, y)) = adic_field(E, W).sub(adic_map(E, W, x), adic_map(E, W, y))",
				By(xIn, yIn, field.FieldRingDef, At(ring_homomorphism.MapSub.Read(model[2]), x, y)),
			)
			transformedDifference := a.Have(
				"g followed by the embedding carries x − y to the difference of the images",
				"adic_map(E, W, permutation_map(g, E.sub(x, y))) = "+
					"adic_field(E, W).sub(adic_map(E, W, permutation_map(g, x)), "+
					"    adic_map(E, W, permutation_map(g, y)))",
				By(xIn, yIn, field.FieldRingDef, At(ring_homomorphism.MapSub.Read(transformedEmbedding), x, y)),
			)
			a.Show(
				"Apply the pointwise ball comparison to the difference",
				By(
					host,
					prime,
					automorphism,
					keepsOrder,
					differenceInField,
					embeddingOfDifference,
					transformedDifference,
					At(automorphismPreservesBalls, E, W, g, a.TermAs[Complex]("E.sub(x, y)"), n)),
			)
		})
	imagesInCompletion := ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex). ∀a:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
			"∀i:num. a(i) ∈ E.carrier",
		},
		Conclusion: "(∀i:num. adic_map(E, W, a(i)) ∈ adic_field(E, W).carrier) ∧ " +
			"(∀i:num. adic_map(E, W, permutation_map(g, a(i))) ∈ adic_field(E, W).carrier)",
	},
		func(
			argument *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			a *Arrow[Nat, Complex],
			host, prime, automorphism, aIn Fact,
		) {
			model := local_field_extension.ChosenModelParts(argument, host, prime, E, W)
			transformedEmbedding := argument.Have(
				"g followed by the embedding is a ring homomorphism into the completion",
				"ring_homomorphism(field_ring(E), "+
					"    field_ring(adic_field(E, W)), "+
					"    λc:complex. adic_map(E, W, permutation_map(g, c)))",
				By(host, prime, automorphism, At(transformedEmbedding, E, W, g)),
			)
			images := argument.Have(
				"The embedding maps each a(i) into the completion",
				"∀i:num. adic_map(E, W, a(i)) ∈ adic_field(E, W).carrier",
				argument.ForEach(func(i *Expr[Nat]) Action {
					return By(At(aIn, i), field.FieldRingDef, At(ring_homomorphism.MapIn.Read(model[2]), a.Apply(i)))
				}),
			)
			transformedImages := argument.Have(
				"and so does g followed by the embedding",
				"∀i:num. adic_map(E, W, permutation_map(g, a(i))) ∈ adic_field(E, W).carrier",
				argument.ForEach(func(i *Expr[Nat]) Action {
					return By(
						At(aIn, i),
						field.FieldRingDef,
						At(ring_homomorphism.MapIn.Read(transformedEmbedding), a.Apply(i)))
				}),
			)
			argument.Show(
				"Both sequences of images lie in the completion",
				By(images, transformedImages),
			)
		})
	automorphismPreservesCauchy := ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex). ∀a:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
			"∀u:complex. " +
				"    u ∈ E.carrier ∧ u ≠ E.zero ⇒ nf_order(E, W, permutation_map(g, u)) = nf_order(E, W, u)",
			"∀i:num. a(i) ∈ E.carrier",
		},
		Conclusion: "(λi:num. adic_map(E, W, a(i))) ∈ adic_cauchy(adic_field(E, W), adic_order(E, W)) ⇔ " +
			"(λi:num. adic_map(E, W, permutation_map(g, a(i)))) ∈ " +
			"adic_cauchy(adic_field(E, W), adic_order(E, W))",
	},
		func(
			argument *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			a *Arrow[Nat, Complex],
			host, prime, automorphism, keepsOrder, aIn Fact,
		) {
			images := argument.Conjuncts(
				GroupPremises(host, prime, automorphism, aIn, At(imagesInCompletion, E, W, g, a)),
				"The images of the sequence lie in the completion",
				"The images of its transform lie in the completion")
			sameDistances := argument.Have(
				"Two terms of the images and the same two terms of the transformed images lie equally close",
				"∀n i k:num. "+
					"    adic_field(E, W).sub(adic_map(E, W, a(i)), adic_map(E, W, a(k))) ∈ "+
					"    adic_ball(adic_field(E, W), adic_order(E, W), n) ⇔ "+
					"    adic_field(E, W).sub(adic_map(E, W, permutation_map(g, a(i))), "+
					"        adic_map(E, W, permutation_map(g, a(k)))) ∈ "+
					"    adic_ball(adic_field(E, W), adic_order(E, W), n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					i := b.FixAs[Nat]("i")
					k := b.FixAs[Nat]("k")
					b.Show(
						"g keeps the distance between a(i) and a(k)",
						By(
							host,
							prime,
							automorphism,
							keepsOrder,
							At(aIn, i),
							At(aIn, k),
							At(automorphismPreservesDistances, E, W, g, a.Apply(i), a.Apply(k), n)),
					)
				}),
			)
			argument.Show(
				"The admissible tail thresholds therefore coincide",
				Simp(Fwd(field_completion.AdicCauchyDef)),
				By(images[0], images[1], sameDistances),
			)
		})
	automorphismPreservesConvergence := ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex). ∀a:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
			"∀u:complex. " +
				"    u ∈ E.carrier ∧ u ≠ E.zero ⇒ nf_order(E, W, permutation_map(g, u)) = nf_order(E, W, u)",
			"∀i:num. a(i) ∈ E.carrier",
		},
		Conclusion: "(∃y:complex. " +
			"    adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, a(i)), y)) ⇔ " +
			"∃z:complex. " +
			"    adic_converges(adic_field(E, W), " +
			"        adic_order(E, W), " +
			"        λi:num. adic_map(E, W, permutation_map(g, a(i))), " +
			"        z)",
	},
		func(
			argument *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			a *Arrow[Nat, Complex],
			host, prime, automorphism, keepsOrder, aIn Fact,
		) {
			EW := argument.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			vW := argument.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
			model := local_field_extension.ChosenModelParts(argument, host, prime, E, W)
			images := argument.Conjuncts(
				GroupPremises(host, prime, automorphism, aIn, At(imagesInCompletion, E, W, g, a)),
				"The images of the sequence lie in the completion",
				"The images of its transform lie in the completion")
			convergesIffCauchy := argument.Have(
				"In the completion a sequence converges exactly when it is Cauchy",
				Statement{
					Binders: "∀s:(num → complex).",
					Hypotheses: []string{
						"∀i:num. s(i) ∈ adic_field(E, W).carrier",
					},
					Conclusion: "(∃y:complex. adic_converges(adic_field(E, W), adic_order(E, W), s, y)) ⇔ " +
						"s ∈ adic_cauchy(adic_field(E, W), adic_order(E, W))",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[Fun[Nat, Complex]]("s")
					sIn := b.Assume()
					b.Iff()
					b.Forward(
						"A convergent sequence is Cauchy",
						func(c *Argument, converges Fact) {
							y, limit := c.UnpackAs[Complex](converges)
							c.Show(
								"The terms of a convergent sequence come close to each other",
								By(limit, sIn, model[0], model[1], field_completion.AdicConvergentCauchy.At(EW, vW, s, y)),
							)
						})
					b.Backward(
						"A Cauchy sequence converges",
						func(c *Argument, cauchy Fact) {
							c.Show(
								"The completion is complete",
								By(c.Unfolded(cauchy, field_completion.AdicCauchyDef), At(model[5], s)),
							)
						})
				}),
			)
			argument.Show(
				"Each sequence of images converges exactly when it is Cauchy, and they are Cauchy together",
				By(
					host,
					prime,
					automorphism,
					keepsOrder,
					aIn,
					images[0],
					images[1],
					At(automorphismPreservesCauchy, E, W, g, a),
					At(convergesIffCauchy, argument.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, a(i))")),
					At(
						convergesIffCauchy,
						argument.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, permutation_map(g, a(i)))"))),
			)
		})
	zeroLimitIsNull := ctx.Lemma(Statement{
		Binders: "∀M:field_ops(complex). ∀v:(complex → int). ∀a:(num → complex).",
		Hypotheses: []string{
			"field_on(M)",
			"valuation_order(field_ring(M), v)",
			"∀i:num. a(i) ∈ M.carrier",
		},
		Conclusion: "adic_converges(M, v, a, M.zero) ⇔ a ∈ adic_null(M, v)",
	},
		func(
			argument *Argument,
			M *Expr[FieldOps[Complex]],
			v *Arrow[Complex, Int],
			a *Arrow[Nat, Complex],
			isField, valuation, aIn Fact,
		) {
			subtractingZero := argument.Have(
				"Subtracting zero",
				"(λi:num. M.sub(a(i), M.zero)) = a",
				Funext(),
				Derive(func(d *Argument) {
					i := d.FixAs[Nat]("i")
					termInField := d.Have(
						"The chosen term lies in the ambient field",
						"a(i) ∈ M.carrier",
						By(At(aIn, i)),
					)
					d.Do(
						ByArith(Normalized, isField, termInField),
					)
				}),
			)
			zeroInField := argument.Have(
				"Zero in field",
				"M.zero ∈ M.carrier",
				By(
					isField,
					field.RingOn.At(M),
					comm_ring.ZeroIn.At(argument.TermAs[RingOps[Complex]]("field_ring(M)")),
					field.FieldRingDef.At(M),
					module_record.RingZeroDef),
			)
			argument.Show(
				"Subtracting zero leaves precisely the null sequence test",
				By(
					Normalized,
					zeroInField,
					subtractingZero,
					isField,
					valuation,
					aIn,
					field_completion.AdicConvergesNull.At(M, v, a, argument.TermAs[Complex]("M.zero"))),
			)
		})
	automorphismPreservesZeroLimits := ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀W:set(complex). " +
			"∀g:permutation(complex). " +
			"∀a:(num → complex). " +
			"∀z:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
			"∀u:complex. " +
				"    u ∈ E.carrier ∧ u ≠ E.zero ⇒ nf_order(E, W, permutation_map(g, u)) = nf_order(E, W, u)",
			"∀i:num. a(i) ∈ E.carrier",
			"adic_converges(adic_field(E, W), " +
				"    adic_order(E, W), " +
				"    λi:num. adic_map(E, W, a(i)), " +
				"    adic_field(E, W).zero)",
			"adic_converges(adic_field(E, W), " +
				"    adic_order(E, W), " +
				"    λi:num. adic_map(E, W, permutation_map(g, a(i))), " +
				"    z)",
		},
		Conclusion: "z = adic_field(E, W).zero",
	},
		func(
			argument *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			a *Arrow[Nat, Complex],
			z *Expr[Complex],
			host, prime, automorphism, keepsOrder, aIn, convergesToZero, transformedConverges Fact,
		) {
			EW := argument.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			vW := argument.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
			transformedImages := argument.TermAs[Fun[Nat, Complex]](
				"λi:num. adic_map(E, W, permutation_map(g, a(i)))")
			model := local_field_extension.ChosenModelParts(argument, host, prime, E, W)
			images := argument.Conjuncts(
				GroupPremises(host, prime, automorphism, aIn, At(imagesInCompletion, E, W, g, a)),
				"The images of the sequence lie in the completion",
				"The images of its transform lie in the completion")
			originalNull := argument.Have(
				"The images tend to zero",
				"(λi:num. adic_map(E, W, a(i))) ∈ adic_null(adic_field(E, W), adic_order(E, W))",
				By(
					convergesToZero,
					images[0],
					model[0],
					model[1],
					At(
						zeroLimitIsNull,
						EW,
						vW,
						argument.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, a(i))"))),
			)
			originalTendsToZero := argument.Have(
				"For each radius, from some index on the images lie in the ball",
				"∀n:num. ∃m:num. ∀i:num. "+
					"    m ≤ i ⇒ adic_map(E, W, a(i)) ∈ adic_ball(adic_field(E, W), adic_order(E, W), n)",
				BySets(Normalized, originalNull, field_completion.AdicNullDef.At(EW, vW)),
			)
			transformedTendsToZero := argument.Have(
				"For each radius, from the same index on the transformed images lie in the ball",
				"∀n:num. ∃m:num. ∀i:num. "+
					"    m ≤ i ⇒ "+
					"    adic_map(E, W, permutation_map(g, a(i))) ∈ adic_ball(adic_field(E, W), adic_order(E, W), n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					m, lateOriginalTerms := b.ObtainAs[Nat](
						"From some index m on the images lie in the ball of radius n",
						"∃m:num. ∀i:num. m ≤ i ⇒ adic_map(E, W, a(i)) ∈ adic_ball(adic_field(E, W), adic_order(E, W), n)",
						By(At(originalTendsToZero, n)),
					)
					b.Take(m)
					i := b.FixAs[Nat]("i")
					lateTerm := b.Assume()
					b.Show(
						"From the same index m on, g keeps the images in the ball",
						By(
							host,
							prime,
							automorphism,
							keepsOrder,
							At(aIn, i),
							lateTerm,
							At(lateOriginalTerms, i),
							At(automorphismPreservesBalls, E, W, g, a.Apply(i), n)),
					)
				}),
			)
			transformedNull := argument.Have(
				"The transformed images tend to zero",
				"(λi:num. adic_map(E, W, permutation_map(g, a(i)))) ∈ "+
					"adic_null(adic_field(E, W), adic_order(E, W))",
				BySets(Normalized, images[1], transformedTendsToZero, field_completion.AdicNullDef.At(EW, vW)),
			)
			transformedZeroLimit := argument.Have(
				"The transformed images converge to zero",
				"adic_converges(adic_field(E, W), "+
					"    adic_order(E, W), "+
					"    λi:num. adic_map(E, W, permutation_map(g, a(i))), "+
					"    adic_field(E, W).zero)",
				By(transformedNull, images[1], model[0], model[1], At(zeroLimitIsNull, EW, vW, transformedImages)),
			)
			argument.Show(
				"Uniqueness identifies the transformed limit with zero",
				By(
					transformedConverges,
					transformedZeroLimit,
					images[1],
					model[0],
					model[1],
					field_completion.AdicLimitUnique.At(
						EW,
						vW,
						transformedImages,
						z,
						argument.TermAs[Complex]("adic_field(E, W).zero"))),
			)
		})
	pairFromSequence := ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀W:set(complex). " +
			"∀g:permutation(complex). " +
			"∀c:(num → complex). " +
			"∀y z:complex.",
		Hypotheses: []string{
			"∀i:num. c(i) ∈ E.carrier",
			"adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, c(i)), y)",
			"adic_converges(adic_field(E, W), " +
				"    adic_order(E, W), " +
				"    λi:num. adic_map(E, W, permutation_map(g, c(i))), " +
				"    z)",
		},
		Conclusion: "(y, z) ∈ «limPairs»",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			c *Arrow[Nat, Complex],
			y, z *Expr[Complex],
			cIn, imagesConverge, transformsConverge Fact,
		) {
			a.Show(
				"c is a sequence of E whose images converge to y and whose transforms converge to z",
				By(cIn, imagesConverge, transformsConverge, pairs.Fst.At(y, z), pairs.Snd.At(y, z)),
			)
		})
	pairedLimitsOntoFirst := ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex). ∀y:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
			"∀u:complex. " +
				"    u ∈ E.carrier ∧ u ≠ E.zero ⇒ nf_order(E, W, permutation_map(g, u)) = nf_order(E, W, u)",
			"y ∈ adic_field(E, W).carrier",
		},
		Conclusion: "∃z:complex. (y, z) ∈ «limPairs»",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			y *Expr[Complex],
			host, prime, automorphism, keepsOrder, yIn Fact,
		) {
			approximants, approximation := a.ObtainAs[Fun[Nat, Complex]](
				"y is the limit of the images of a sequence of E",
				"∃a:(num → complex). "+
					"    (∀i:num. a(i) ∈ E.carrier) ∧ "+
					"    adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, a(i)), y)",
				By(host, prime, yIn, local_fields.AdicSequentiallyDense.At(E, W, y)),
			)
			z, transformedLimit := a.ObtainAs[Complex](
				"The images of their transforms converge as well, to some z",
				"∃z:complex. "+
					"    adic_converges(adic_field(E, W), "+
					"        adic_order(E, W), "+
					"        λi:num. adic_map(E, W, permutation_map(g, a(i))), "+
					"        z)",
				By(
					host,
					prime,
					automorphism,
					keepsOrder,
					approximation,
					At(automorphismPreservesConvergence, E, W, g, approximants)),
			)
			a.Show(
				"The approximants pair y with z",
				Witness(z),
				By(approximation, transformedLimit, At(pairFromSequence, E, W, g, approximants, y, z)),
			)
		})
	pairedLimitsOntoSecond := ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex). ∀z:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
			"∀u:complex. " +
				"    u ∈ E.carrier ∧ u ≠ E.zero ⇒ nf_order(E, W, permutation_map(g, u)) = nf_order(E, W, u)",
			"z ∈ adic_field(E, W).carrier",
		},
		Conclusion: "∃y:complex. (y, z) ∈ «limPairs»",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			z *Expr[Complex],
			host, prime, automorphism, keepsOrder, zIn Fact,
		) {
			ringE := a.TermAs[RingOps[Complex]]("field_ring(E)")
			globalActionOnto := a.Have(
				"g maps E onto itself",
				"image(permutation_map(g), E.carrier) = E.carrier",
				By(
					automorphism,
					field.FieldRingDef,
					ring_homomorphism.RingIsomorphismDef.At(
						ringE, ringE, a.TermAs[Fun[Complex, Complex]]("permutation_map(g)"))),
			)
			_, secondApproximation := a.Obtain(
				"z is the limit of the images of a sequence b of E",
				"∃b:(num → complex). "+
					"    (∀i:num. b(i) ∈ E.carrier) ∧ "+
					"    adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, b(i)), z)",
				By(host, prime, zIn, local_fields.AdicSequentiallyDense.At(E, W, z)),
			)
			approximation := a.Conjuncts(
				secondApproximation,
				"b lies in E",
				"The images of b converge to z")
			preimages := a.TermAs[Fun[Nat, Complex]]("λi:num. permutation_map(permutation_inverse(g), b(i))")
			preimagesInGlobalField := a.Have(
				"The inverse of g pulls b back into E",
				"∀i:num. permutation_map(permutation_inverse(g), b(i)) ∈ E.carrier",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					c.Show(
						"b(i) lies in E, which is the image of E under g",
						By(
							At(approximation[0], i),
							globalActionOnto,
							symmetric_group.PermutationImageMember.At(
								g,
								c.TermAs[Set[Complex]]("E.carrier"),
								c.TermAs[Complex]("b(i)"))),
					)
				}),
			)
			transformedLimit := a.Have(
				"g undoes its inverse, so the images of the transformed pull-back converge to z",
				"adic_converges(adic_field(E, W), "+
					"    adic_order(E, W), "+
					"    λi:num. adic_map(E, W, permutation_map(g, permutation_map(permutation_inverse(g), b(i)))), "+
					"    z)",
				Simp(Fwd(symmetric_group.MapInverseRight)),
				By(approximation[1]),
			)
			y, originalLimit := a.ObtainAs[Complex](
				"The images of the pull-back converge as well, to some y",
				"∃y:complex. "+
					"    adic_converges(adic_field(E, W), "+
					"        adic_order(E, W), "+
					"        λi:num. adic_map(E, W, permutation_map(permutation_inverse(g), b(i))), "+
					"        y)",
				By(
					host,
					prime,
					automorphism,
					keepsOrder,
					preimagesInGlobalField,
					transformedLimit,
					At(automorphismPreservesConvergence, E, W, g, preimages)),
			)
			a.Show(
				"The pull-back pairs y with z",
				Witness(y),
				By(
					preimagesInGlobalField,
					originalLimit,
					transformedLimit,
					At(pairFromSequence, E, W, g, preimages, y, z)),
			)
		})
	pairedLimitsGiveIsomorphism := ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀g:permutation(complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
			"∀u:complex. " +
				"    u ∈ E.carrier ∧ u ≠ E.zero ⇒ nf_order(E, W, permutation_map(g, u)) = nf_order(E, W, u)",
		},
		Conclusion: "∃h:(complex → complex). " +
			"    ring_isomorphism(field_ring(adic_field(E, W)), field_ring(adic_field(E, W)), h) ∧ " +
			"    (∀a:(num → complex). ∀y z:complex. " +
			"        (∀i:num. a(i) ∈ E.carrier) ∧ " +
			"        adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, a(i)), y) ∧ " +
			"        adic_converges(adic_field(E, W), " +
			"            adic_order(E, W), " +
			"            λi:num. adic_map(E, W, permutation_map(g, a(i))), " +
			"            z) ⇒ " +
			"        h(y) = z)",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			host, prime, automorphism, keepsOrder Fact,
		) {
			EW := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			vW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
			limPairs := a.TermAs[Set[Prod[Complex, Complex]]]("«limPairs»")
			unitW := a.TermAs[Complex]("adic_field(E, W).one")
			first := a.TermAs[Fun[Prod[Complex, Complex], Complex]]("λp:prod(complex, complex). fst(p)")
			second := a.TermAs[Fun[Prod[Complex, Complex], Complex]]("λp:prod(complex, complex). snd(p)")
			globalField := a.Have(
				"E is a field",
				"field_on(E)",
				By(host, number_field_places.IntegersSubring.At(E)),
			)
			model := local_field_extension.ChosenModelParts(a, host, prime, E, W)
			transformedEmbedding := a.Have(
				"g followed by the embedding is a ring homomorphism into the completion",
				"ring_homomorphism(field_ring(E), "+
					"    field_ring(adic_field(E, W)), "+
					"    λc:complex. adic_map(E, W, permutation_map(g, c)))",
				By(host, prime, automorphism, At(transformedEmbedding, E, W, g)),
			)
			pairCoordinatesInField := a.Have(
				"Both coordinates of a related pair lie in the completion",
				Statement{
					Binders: "∀p:prod(complex, complex).",
					Hypotheses: []string{
						"p ∈ «limPairs»",
					},
					Conclusion: "fst(p) ∈ adic_field(E, W).carrier ∧ snd(p) ∈ adic_field(E, W).carrier",
				},
				Derive(func(d *Argument) {
					d.FixAs[Prod[Complex, Complex]]("p")
					relatedPair := d.Assume()
					_, limits := d.Unpack(relatedPair)
					d.Show(
						"Each coordinate is a limit, and limits lie in the completion",
						By(
							limits,
							field_completion.AdicConvergesDef.At(
								EW,
								vW,
								d.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, a(i))"),
								d.TermAs[Complex]("fst(p)")),
							field_completion.AdicConvergesDef.At(
								EW,
								vW,
								d.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, permutation_map(g, a(i)))"),
								d.TermAs[Complex]("snd(p)"))),
					)
				}),
			)
			firstProjectionOnto := a.Have(
				"The first projection of the relation is the whole completion",
				"image(λp:prod(complex, complex). fst(p), «limPairs») = adic_field(E, W).carrier",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(c *Argument) {
					x := c.FixAs[Complex]("x")
					c.Iff()
					c.Forward(
						"A first coordinate of a related pair lies in the completion",
						func(b *Argument, firstProjectionMember Fact) {
							r, firstCoordinate := b.ObtainAs[Prod[Complex, Complex]](
								"x is the first coordinate of a related pair r",
								"∃r:prod(complex, complex). x = fst(r) ∧ r ∈ «limPairs»",
								By(firstProjectionMember, set_basic.InImage.At(first, limPairs, x)),
							)
							b.Show(
								"The coordinates of r lie in the completion",
								By(firstCoordinate, At(pairCoordinatesInField, r)),
							)
						})
					c.Backward(
						"Every point of the completion is a first coordinate",
						func(b *Argument, completedPoint Fact) {
							z, pairedFirstPoint := b.ObtainAs[Complex](
								"x is paired with some z",
								"∃z:complex. (x, z) ∈ «limPairs»",
								By(host, prime, automorphism, keepsOrder, completedPoint, At(pairedLimitsOntoFirst, E, W, g, x)),
							)
							b.Show(
								"x is the first coordinate of (x, z)",
								By(
									pairedFirstPoint,
									set_image.FunInImage.At(first, limPairs, b.TermAs[Prod[Complex, Complex]]("(x, z)")),
									pairs.Fst.At(x, z)),
							)
						})
				}),
			)
			secondProjectionOnto := a.Have(
				"The second projection of the relation is the whole completion",
				"image(λp:prod(complex, complex). snd(p), «limPairs») = adic_field(E, W).carrier",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(c *Argument) {
					x := c.FixAs[Complex]("x")
					c.Iff()
					c.Forward(
						"A second coordinate of a related pair lies in the completion",
						func(b *Argument, secondProjectionMember Fact) {
							r, secondCoordinate := b.ObtainAs[Prod[Complex, Complex]](
								"x is the second coordinate of a related pair r",
								"∃r:prod(complex, complex). x = snd(r) ∧ r ∈ «limPairs»",
								By(secondProjectionMember, set_basic.InImage.At(second, limPairs, x)),
							)
							b.Show(
								"The coordinates of r lie in the completion",
								By(secondCoordinate, At(pairCoordinatesInField, r)),
							)
						})
					c.Backward(
						"Every point of the completion is a second coordinate",
						func(b *Argument, completedPoint Fact) {
							y, pairedSecondPoint := b.ObtainAs[Complex](
								"x is paired with some y",
								"∃y:complex. (y, x) ∈ «limPairs»",
								By(host, prime, automorphism, keepsOrder, completedPoint, At(pairedLimitsOntoSecond, E, W, g, x)),
							)
							b.Show(
								"x is the second coordinate of (y, x)",
								By(
									pairedSecondPoint,
									set_image.FunInImage.At(second, limPairs, b.TermAs[Prod[Complex, Complex]]("(y, x)")),
									pairs.Snd.At(y, x)),
							)
						})
				}),
			)
			globalRing := a.Have(
				"E is a commutative ring",
				"comm_ring_on(field_ring(E))",
				By(globalField, field.RingOn.At(E)),
			)
			globalOne := a.Have(
				"1 lies in E",
				"E.one ∈ E.carrier",
				By(comm_ring.OneIn.Read(globalRing)),
			)
			localRing := a.Have(
				"The completion is a commutative ring",
				"comm_ring_on(field_ring(adic_field(E, W)))",
				By(model[0], field.RingOn.At(EW)),
			)
			localOne := a.Have(
				"1 lies in the completion",
				"adic_field(E, W).one ∈ adic_field(E, W).carrier",
				By(comm_ring.OneIn.Read(localRing)),
			)
			embeddedOne := a.Have(
				"The embedding keeps 1",
				"adic_map(E, W, E.one) = adic_field(E, W).one",
				By(ring_homomorphism.MapOne.Read(model[2])),
			)
			transformedOne := a.Have(
				"g followed by the embedding keeps 1",
				"adic_map(E, W, permutation_map(g, E.one)) = adic_field(E, W).one",
				By(ring_homomorphism.MapOne.Read(transformedEmbedding)),
			)
			unitLimit := a.Have(
				"The constant sequence at 1 converges to 1",
				"adic_converges(adic_field(E, W), "+
					"    adic_order(E, W), "+
					"    λi:num. adic_field(E, W).one, "+
					"    adic_field(E, W).one)",
				By(localOne, model[0], field_completion.AdicLimitConstant.At(EW, vW, unitW)),
			)
			unitPair := a.Have(
				"(1, 1) lies in the relation, along the constant sequence 1 of E",
				"(adic_field(E, W).one, adic_field(E, W).one) ∈ «limPairs»",
				By(
					globalOne,
					embeddedOne,
					transformedOne,
					unitLimit,
					At(pairFromSequence, E, W, g, a.TermAs[Fun[Nat, Complex]]("λi:num. E.one"), unitW, unitW)),
			)
			operationClosure := a.Have(
				"The relation is closed under the ring operations",
				Statement{
					Binders: "∀p q:prod(complex, complex).",
					Hypotheses: []string{
						"p ∈ «limPairs»",
						"q ∈ «limPairs»",
					},
					Conclusion: "(adic_field(E, W).add(fst(p), fst(q)), adic_field(E, W).add(snd(p), snd(q))) ∈ " +
						"«limPairs» ∧ " +
						"(adic_field(E, W).sub(fst(p), fst(q)), adic_field(E, W).sub(snd(p), snd(q))) ∈ «limPairs» ∧ " +
						"(adic_field(E, W).mul(fst(p), fst(q)), adic_field(E, W).mul(snd(p), snd(q))) ∈ «limPairs»",
				},
				Derive(func(d *Argument) {
					d.FixAs[Prod[Complex, Complex]]("p")
					d.FixAs[Prod[Complex, Complex]]("q")
					inputs := d.Conjuncts(
						d.Assume(),
						"p lies in the relation",
						"q lies in the relation")
					s, firstSequence := d.UnpackAs[Fun[Nat, Complex]](inputs[0], "s")
					t, secondSequence := d.UnpackAs[Fun[Nat, Complex]](inputs[1], "t")
					sLimits := d.Conjuncts(
						firstSequence,
						"s lies in E",
						"The images of s converge to fst(p)",
						"The images of its transform converge to snd(p)")
					tLimits := d.Conjuncts(
						secondSequence,
						"t lies in E",
						"The images of t converge to fst(q)",
						"The images of its transform converge to snd(q)")
					firstOperationLimits := d.Have(
						"The images of s + t, s − t and s·t converge to the "+
							"sum, difference and product of the first coordinates",
						"adic_converges(adic_field(E, W), "+
							"    adic_order(E, W), "+
							"    λi:num. adic_map(E, W, E.add(s(i), t(i))), "+
							"    adic_field(E, W).add(fst(p), fst(q))) ∧ "+
							"adic_converges(adic_field(E, W), "+
							"    adic_order(E, W), "+
							"    λi:num. adic_map(E, W, E.sub(s(i), t(i))), "+
							"    adic_field(E, W).sub(fst(p), fst(q))) ∧ "+
							"adic_converges(adic_field(E, W), "+
							"    adic_order(E, W), "+
							"    λi:num. adic_map(E, W, E.mul(s(i), t(i))), "+
							"    adic_field(E, W).mul(fst(p), fst(q)))",
						By(
							model[2],
							model[0],
							model[1],
							sLimits[0],
							tLimits[0],
							sLimits[1],
							tLimits[1],
							local_field_extension.MappedAdicLimits.At(
								E,
								EW,
								vW,
								d.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"),
								s,
								t,
								d.TermAs[Complex]("fst(p)"),
								d.TermAs[Complex]("fst(q)"))),
					)
					secondOperationLimits := d.Have(
						"The transforms converge to the sum, difference and product of the second coordinates",
						"adic_converges(adic_field(E, W), "+
							"    adic_order(E, W), "+
							"    λi:num. adic_map(E, W, permutation_map(g, E.add(s(i), t(i)))), "+
							"    adic_field(E, W).add(snd(p), snd(q))) ∧ "+
							"adic_converges(adic_field(E, W), "+
							"    adic_order(E, W), "+
							"    λi:num. adic_map(E, W, permutation_map(g, E.sub(s(i), t(i)))), "+
							"    adic_field(E, W).sub(snd(p), snd(q))) ∧ "+
							"adic_converges(adic_field(E, W), "+
							"    adic_order(E, W), "+
							"    λi:num. adic_map(E, W, permutation_map(g, E.mul(s(i), t(i)))), "+
							"    adic_field(E, W).mul(snd(p), snd(q)))",
						By(
							transformedEmbedding,
							model[0],
							model[1],
							sLimits[0],
							tLimits[0],
							sLimits[2],
							tLimits[2],
							local_field_extension.MappedAdicLimits.At(
								E,
								EW,
								vW,
								d.TermAs[Fun[Complex, Complex]]("λc:complex. adic_map(E, W, permutation_map(g, c))"),
								s,
								t,
								d.TermAs[Complex]("snd(p)"),
								d.TermAs[Complex]("snd(q)"))),
					)
					sumTermsInField := d.Have(
						"s + t lies in E",
						"∀i:num. E.add(s(i), t(i)) ∈ E.carrier",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Show(
								"E is closed under addition",
								By(
									At(sLimits[0], i),
									At(tLimits[0], i),
									field.FieldRingDef,
									At(comm_ring.AddIn.Read(globalRing), b.TermAs[Complex]("s(i)"), b.TermAs[Complex]("t(i)"))),
							)
						}),
					)
					sumPair := d.Have(
						"The sum of p and q lies in the relation, along s + t",
						"(adic_field(E, W).add(fst(p), fst(q)), adic_field(E, W).add(snd(p), snd(q))) ∈ «limPairs»",
						By(
							sumTermsInField,
							firstOperationLimits,
							secondOperationLimits,
							At(
								pairFromSequence,
								E,
								W,
								g,
								d.TermAs[Fun[Nat, Complex]]("λi:num. E.add(s(i), t(i))"),
								d.TermAs[Complex]("adic_field(E, W).add(fst(p), fst(q))"),
								d.TermAs[Complex]("adic_field(E, W).add(snd(p), snd(q))"))),
					)
					differenceTermsInField := d.Have(
						"s − t lies in E",
						"∀i:num. E.sub(s(i), t(i)) ∈ E.carrier",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Show(
								"E is closed under subtraction",
								By(
									At(sLimits[0], i),
									At(tLimits[0], i),
									field.FieldRingDef,
									At(comm_ring.SubIn.Read(globalRing), b.TermAs[Complex]("s(i)"), b.TermAs[Complex]("t(i)"))),
							)
						}),
					)
					differencePair := d.Have(
						"The difference of p and q lies in the relation, along s − t",
						"(adic_field(E, W).sub(fst(p), fst(q)), adic_field(E, W).sub(snd(p), snd(q))) ∈ «limPairs»",
						By(
							differenceTermsInField,
							firstOperationLimits,
							secondOperationLimits,
							At(
								pairFromSequence,
								E,
								W,
								g,
								d.TermAs[Fun[Nat, Complex]]("λi:num. E.sub(s(i), t(i))"),
								d.TermAs[Complex]("adic_field(E, W).sub(fst(p), fst(q))"),
								d.TermAs[Complex]("adic_field(E, W).sub(snd(p), snd(q))"))),
					)
					productTermsInField := d.Have(
						"s·t lies in E",
						"∀i:num. E.mul(s(i), t(i)) ∈ E.carrier",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Show(
								"E is closed under multiplication",
								By(
									At(sLimits[0], i),
									At(tLimits[0], i),
									field.FieldRingDef,
									At(comm_ring.MulIn.Read(globalRing), b.TermAs[Complex]("s(i)"), b.TermAs[Complex]("t(i)"))),
							)
						}),
					)
					productPair := d.Have(
						"The product of p and q lies in the relation, along s·t",
						"(adic_field(E, W).mul(fst(p), fst(q)), adic_field(E, W).mul(snd(p), snd(q))) ∈ «limPairs»",
						By(
							productTermsInField,
							firstOperationLimits,
							secondOperationLimits,
							At(
								pairFromSequence,
								E,
								W,
								g,
								d.TermAs[Fun[Nat, Complex]]("λi:num. E.mul(s(i), t(i))"),
								d.TermAs[Complex]("adic_field(E, W).mul(fst(p), fst(q))"),
								d.TermAs[Complex]("adic_field(E, W).mul(snd(p), snd(q))"))),
					)
					d.Show(
						"The relation is closed under sums, differences and products",
						By(sumPair, differencePair, productPair),
					)
				}),
			)
			zeroFiber := a.Have(
				"A related pair with first coordinate zero has second coordinate zero",
				Statement{
					Binders: "∀p:prod(complex, complex).",
					Hypotheses: []string{
						"p ∈ «limPairs»",
						"fst(p) = adic_field(E, W).zero",
					},
					Conclusion: "snd(p) = adic_field(E, W).zero",
				},
				Derive(func(d *Argument) {
					d.FixAs[Prod[Complex, Complex]]("p")
					aboveZero := d.Conjuncts(
						d.Assume(),
						"p lies in the relation",
						"Its first coordinate is zero")
					representative, limits := d.UnpackAs[Fun[Nat, Complex]](aboveZero[0])
					d.Show(
						"g keeps a zero limit zero",
						By(
							host,
							prime,
							automorphism,
							keepsOrder,
							limits,
							aboveZero[1],
							At(automorphismPreservesZeroLimits, E, W, g, representative, d.TermAs[Complex]("snd(p)"))),
					)
				}),
			)
			h, graphIsomorphism := a.ObtainAs[Fun[Complex, Complex]](
				"The relation is the graph of a ring automorphism h of the completion",
				"∃h:(complex → complex). "+
					"    ring_isomorphism(field_ring(adic_field(E, W)), field_ring(adic_field(E, W)), h) ∧ "+
					"    (∀p:prod(complex, complex). p ∈ «limPairs» ⇒ h(fst(p)) = snd(p))",
				By(
					model[0],
					firstProjectionOnto,
					secondProjectionOnto,
					unitPair,
					operationClosure,
					zeroFiber,
					separable_trace_norm.RelationGraphIsomorphism.At(EW, EW, limPairs)),
			)
			graph := a.Conjuncts(
				graphIsomorphism,
				"h is a ring automorphism of the completion",
				"h sends the first coordinate of a related pair to the second")
			a.Take(h)
			respectsPairedLimits := a.Have(
				"h sends the limit along a sequence of E to the limit along its transform",
				Statement{
					Binders: "∀a:(num → complex). ∀y z:complex.",
					Hypotheses: []string{
						"∀i:num. a(i) ∈ E.carrier",
						"adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, a(i)), y)",
						"adic_converges(adic_field(E, W), " +
							"    adic_order(E, W), " +
							"    λi:num. adic_map(E, W, permutation_map(g, a(i))), " +
							"    z)",
					},
					Conclusion: "h(y) = z",
				},
				Derive(func(d *Argument) {
					sequence := d.FixAs[Fun[Nat, Complex]]("a")
					y := d.FixAs[Complex]("y")
					z := d.FixAs[Complex]("z")
					limits := d.Assume()
					d.Show(
						"The two limits form a related pair, which h respects",
						By(
							limits,
							At(pairFromSequence, E, W, g, sequence, y, z),
							At(graph[1], d.TermAs[Prod[Complex, Complex]]("(y, z)")),
							pairs.Fst.At(y, z),
							pairs.Snd.At(y, z)),
					)
				}),
			)
			a.Show(
				"The graph isomorphism carries the first limit to the second",
				By(graph[0], respectsPairedLimits),
			)
		})
	return transformedEmbedding, pairedLimitsGiveIsomorphism
}

// proveLiftedBaseApproximation carries approximations in the lower field to
// their images in the upper completion.
func proveLiftedBaseApproximation(ctx *Script) *GoalStackNode {
	liftPreservesBalls := ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex. ∀n:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ adic_ball(adic_field(F, P), adic_order(F, P), n)",
		},
		Conclusion: "«lift»(x) ∈ adic_ball(adic_field(E, W), adic_order(E, W), n)",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			x *Expr[Complex],
			n *Expr[Nat],
			extension, prime, above, inBall Fact,
		) {
			ballConditions := a.Have(
				"x lies in the completion at P and is zero or of order at least n",
				"x ∈ adic_field(F, P).carrier ∧ (x = adic_field(F, P).zero ∨ n ≤ adic_order(F, P, x))",
				inBall.Simp(Fwd(field_completion.AdicBallDef)),
				By(inBall),
			)
			positiveRamification := a.Have(
				"The relative ramification index is positive",
				"0 < «e»",
				By(extension, prime, above, local_field_extension.RelativeRamificationPositive.At(F, E, P, W)),
			)
			scaledBallConditions := a.Have(
				"x is zero or e times its order is at least n",
				"x = adic_field(F, P).zero ∨ n ≤ «e» * adic_order(F, P, x)",
				Derive(func(c *Argument) {
					c.Cases(c.TermAs[Bool]("x = adic_field(F, P).zero"))
					c.When(
						"x is zero",
						func(b *Argument, zeroInput Fact) {
							b.Show(
								"The first alternative holds",
								By(zeroInput),
							)
						})
					c.Otherwise(
						"Positive ramification preserves the order bound",
						func(b *Argument, nonzeroInput Fact) {
							lowerOrderBound := b.Have(
								"The order of x is at least n",
								"n ≤ adic_order(F, P, x)",
								By(ballConditions, nonzeroInput),
							)
							excessNonnegative := b.Have(
								"e·ord(x) = ord(x) + (e − 1)·ord(x), and the second term is a product of nonnegative factors",
								"&0 ≤ (&«e» - 1) * adic_order(F, P, x)",
								ByArith(
									lowerOrderBound,
									positiveRamification,
									int_ring.LessEqMul.At(b.TermAs[Int]("&«e» - 1"), b.TermAs[Int]("adic_order(F, P, x)"))),
							)
							b.Show(
								"e times the order of x is at least n",
								ByArith(lowerOrderBound, excessNonnegative),
							)
						})
				}),
			)
			a.Show(
				"The ideal criterion puts the lift in the upper ball",
				By(
					extension,
					prime,
					above,
					ballConditions,
					scaledBallConditions,
					local_field_extension.AdicLiftIdeal.At(F, E, P, W, n, x),
					local_fields.AdicIdealDef.At(E, W, n)),
			)
		})
	liftPreservesLimits := ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀a:(num → complex). ∀y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. a(i) ∈ adic_field(F, P).carrier",
			"adic_converges(adic_field(F, P), adic_order(F, P), a, y)",
		},
		Conclusion: "adic_converges(adic_field(E, W), adic_order(E, W), λi:num. «lift»(a(i)), «lift»(y))",
	},
		func(
			argument *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			a *Arrow[Nat, Complex],
			y *Expr[Complex],
			extension, prime, above, aIn, converges Fact,
		) {
			liftRingMap := argument.Have(
				"The lift is a ring homomorphism",
				"ring_homomorphism(field_ring(adic_field(F, P)), field_ring(adic_field(E, W)), «lift»)",
				By(extension, prime, above, local_field_extension.AdicLiftChosen.At(F, E, P, W)),
			)
			lowerLimit := argument.Conjuncts(
				argument.Unfolded(converges, field_completion.AdicConvergesDef),
				"y lies in the completion at P",
				"y − a(i) eventually lies in each ball")
			liftedLimitInField := argument.Have(
				"The lift of y lies in the completion at W",
				"«lift»(y) ∈ adic_field(E, W).carrier",
				By(lowerLimit[0], field.FieldRingDef, At(ring_homomorphism.MapIn.Read(liftRingMap), y)),
			)
			upperTail := argument.Have(
				"The lifted differences eventually lie in each ball",
				"∀n:num. ∃m:num. ∀i:num. "+
					"    m ≤ i ⇒ "+
					"    adic_field(E, W).sub(«lift»(y), «lift»(a(i))) ∈ "+
					"    adic_ball(adic_field(E, W), adic_order(E, W), n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					m, lateLowerTerms := b.ObtainAs[Nat](
						"From some index m on y − a(i) lies in the ball of radius n",
						"∃m:num. ∀i:num. "+
							"    m ≤ i ⇒ adic_field(F, P).sub(y, a(i)) ∈ adic_ball(adic_field(F, P), adic_order(F, P), n)",
						By(At(lowerLimit[1], n)),
					)
					b.Take(m)
					i := b.FixAs[Nat]("i")
					lateLiftedTerm := b.Assume()
					liftedDifference := b.Have(
						"The lift carries y − a(i) to the difference of the lifts",
						"«lift»(adic_field(F, P).sub(y, a(i))) = adic_field(E, W).sub(«lift»(y), «lift»(a(i)))",
						By(
							lowerLimit[0],
							At(aIn, i),
							field.FieldRingDef,
							At(ring_homomorphism.MapSub.Read(liftRingMap), y, a.Apply(i))),
					)
					b.Show(
						"From the same index m on, the lift carries y − a(i) into the upper ball",
						By(
							extension,
							prime,
							above,
							liftedDifference,
							At(lateLowerTerms, i),
							lateLiftedTerm,
							At(liftPreservesBalls, F, E, P, W, b.TermAs[Complex]("adic_field(F, P).sub(y, a(i))"), n)),
					)
				}),
			)
			argument.Show(
				"The lifted terms meet the convergence criterion",
				By(
					liftedLimitInField,
					upperTail,
					field_completion.AdicConvergesDef.At(
						argument.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						argument.TermAs[Fun[Complex, Int]]("adic_order(E, W)"),
						argument.TermAs[Fun[Nat, Complex]]("λi:num. «lift»(a(i))"),
						argument.TermAs[Complex]("«lift»(y)"))),
			)
		})
	liftApproximatedByBase := ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"y ∈ adic_field(F, P).carrier",
		},
		Conclusion: "∃a:(num → complex). " +
			"    (∀i:num. a(i) ∈ F.carrier) ∧ " +
			"    adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, a(i)), «lift»(y))",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			y *Expr[Complex],
			extension, prime, above, yIn Fact,
		) {
			hosts := local_field_extension.ExtensionHosts(a, extension, above)
			modelP := local_field_extension.ChosenModelParts(a, hosts[0], prime, F, P)
			approximants, baseApproximation := a.ObtainAs[Fun[Nat, Complex]](
				"y is the limit of the images of a sequence of F",
				"∃a:(num → complex). "+
					"    (∀i:num. a(i) ∈ F.carrier) ∧ "+
					"    adic_converges(adic_field(F, P), adic_order(F, P), λi:num. adic_map(F, P, a(i)), y)",
				By(hosts[0], prime, yIn, local_fields.AdicSequentiallyDense.At(F, P, y)),
			)
			approximation := a.Conjuncts(
				baseApproximation,
				"The approximants lie in F",
				"Their images converge to y")
			lowerImages := a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(F, P, a(i))")
			lowerImagesInField := a.Have(
				"The images of the approximants lie in the completion at P",
				"∀i:num. adic_map(F, P, a(i)) ∈ adic_field(F, P).carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Show(
						"The embedding maps F into its completion",
						By(
							At(approximation[0], i),
							field.FieldRingDef,
							At(ring_homomorphism.MapIn.Read(modelP[2]), b.TermAs[Complex]("a(i)"))),
					)
				}),
			)
			liftedLimit := a.Have(
				"The lifts of their images converge to the lift of y",
				"adic_converges(adic_field(E, W), "+
					"    adic_order(E, W), "+
					"    λi:num. «lift»(adic_map(F, P, a(i))), "+
					"    «lift»(y))",
				By(
					extension,
					prime,
					above,
					lowerImagesInField,
					approximation[1],
					At(liftPreservesLimits, F, E, P, W, lowerImages, y)),
			)
			embeddingsCommute := a.Have(
				"The lift extends the embedding of F into E",
				"∀x:complex. x ∈ F.carrier ⇒ «lift»(adic_map(F, P, x)) = adic_map(E, W, x)",
				By(extension, prime, above, local_field_extension.AdicLiftChosen.At(F, E, P, W)),
			)
			liftedImagesAgree := a.Have(
				"The lifts of the images of the approximants are their images at W",
				"(λi:num. «lift»(adic_map(F, P, a(i)))) = λi:num. adic_map(E, W, a(i))",
				Funext(),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Show(
						"The lift extends the embedding at a(i), a point of F",
						By(At(approximation[0], i), At(embeddingsCommute, b.TermAs[Complex]("a(i)"))),
					)
				}),
			)
			a.Show(
				"The two embeddings agree on the approximating sequence",
				Witness(approximants),
				By(approximation[0], liftedImagesAgree, liftedLimit),
			)
		})
	return liftApproximatedByBase
}
