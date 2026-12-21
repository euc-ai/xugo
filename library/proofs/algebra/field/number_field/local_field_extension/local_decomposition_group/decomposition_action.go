// decomposition_action.go — the decomposition group of W read on the completion at W. An
// element of the local Galois group keeps every adic ideal and is determined by its values on
// E, and DecompositionAction identifies the two groups, inertia and Frobenius read through
// congruences in the valuation ring.

package local_decomposition_group

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/completion_product"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicReductionDifference identifies congruence of integral elements modulo
// a prime with congruence of their images modulo the local maximal ideal.
var AdicReductionDifference = adicReductionDifferenceThm{family.Add(registry.ProofEntry{
	Name: "AdicReductionDifference",
	Key:  "prop_5b637d83e4527138",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"x ∈ nf_integers(E).carrier",
			"y ∈ nf_integers(E).carrier",
		},
		Conclusion: "adic_field(E, W).sub(adic_map(E, W, x), adic_map(E, W, y)) ∈ adic_ideal(E, W, 1) ⇔ " +
			"x - y ∈ W",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			x, y *Expr[Complex],
			host, prime, xIn, yIn Fact,
		) {
			model := local_field_extension.ChosenModelParts(a, host, prime, E, W)
			localSubtraction := a.Have(
				"The local field and its ring have the same subtraction",
				"«C».sub = adic_field(E, W).sub",
				Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingSubDef)),
				Basic(),
			)
			restrictedSubtraction := a.Have(
				"Restriction of the complex field leaves subtraction unchanged",
				"field_ring(restrict_field(complex_field_ops, E.carrier)).sub = complex_sub",
				Simp(
					Fwd(complex_field.ComplexFieldOpsDef),
					Fwd(field.FieldRingDef),
					Fwd(field.RestrictFieldDef),
					Fwd(field.FieldSubDef),
					Fwd(module_record.RingSubDef)),
				Basic(),
			)
			hostSubtraction := a.Have(
				"Subtraction in the host is complex subtraction",
				"field_ring(E).sub = complex_sub",
				By(Normalized, restrictedSubtraction, host, number_field_places.NfHostDef.At(E)),
			)
			integerSubtraction := a.Have(
				"The integer ring inherits subtraction from the host",
				"nf_integers(E).sub = complex_sub",
				Simp(
					Fwd(number_field_places.NfIntegersDef),
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.RingSubDef)),
				By(hostSubtraction),
			)
			integers := a.Have(
				"The integers form a commutative ring",
				"comm_ring_on(nf_integers(E))",
				By(host, number_field_places.IntegersCommRing.At(E)),
			)
			integralDifference := a.Have(
				"The difference of two integers is integral",
				"x - y ∈ nf_integers(E).carrier",
				By(Normalized, integerSubtraction, xIn, yIn, At(comm_ring.SubIn.Read(integers), x, y)),
			)
			inHost := a.Have(
				"Both integers belong to the host field",
				"x ∈ field_ring(E).carrier ∧ y ∈ field_ring(E).carrier",
				BySets(host, xIn, yIn, number_field_places.HostRingOperations.At(E)),
			)
			mappedDifference := a.Have(
				"The completion map carries the difference to the local difference",
				"adic_map(E, W, x - y) = adic_field(E, W).sub(adic_map(E, W, x), adic_map(E, W, y))",
				By(hostSubtraction, localSubtraction, inHost, At(ring_homomorphism.MapSub.Read(model[2]), x, y)),
			)
			firstPower := a.Have(
				"The first power of the prime ideal is the prime ideal",
				"ideal_pow(nf_integers(E), W, 1) = W",
				By(host, prime, number_field_places.PrimeFirstPowers.At(E, W)),
			)
			a.Show(
				"The mapped difference is in the local maximal ideal exactly when the original is in the prime",
				By(
					mappedDifference,
					firstPower,
					integralDifference,
					host,
					prime,
					local_fields.AdicIdealOfIntegers.At(E, W, a.TermAs[Nat]("1"), a.TermAs[Complex]("x - y"))),
			)
		}),
})}

// AdicHomomorphismPreservesIdeals — a ring endomorphism h of the completion
// at W that fixes the lift of every point of the completion at P keeps each
// element in exactly the adic ideals it was in: as a homomorphism of fields h
// is one-to-one, so the order at W read through h is a valuation scaling the
// lifted base as the order at W does, and the order at W is the only such
// valuation.
var AdicHomomorphismPreservesIdeals = adicHomomorphismPreservesIdealsThm{family.Add(registry.ProofEntry{
	Name: "AdicHomomorphismPreservesIdeals",
	Key:  "prop_820768d3010b3e16",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀P W:set(complex). " +
			"∀h:(complex → complex). " +
			"∀z:complex. " +
			"∀n:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"ring_homomorphism(«C», «C», h)",
			"∀t:complex. t ∈ adic_field(F, P).carrier ⇒ h(adic_lift(F, E, P, W, t)) = adic_lift(F, E, P, W, t)",
			"z ∈ adic_field(E, W).carrier",
		},
		Conclusion: "h(z) ∈ adic_ideal(E, W, n) ⇔ z ∈ adic_ideal(E, W, n)",
		Abbrev: Abbrev{
			{Name: "vh", Text: "λx:complex. adic_order(E, W, h(x))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A valuation read through a one-to-one ring homomorphism is again a
		// valuation: the homomorphism keeps products, sums and nonzero elements.
		pullback := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀S:ring_ops(B). ∀f:(A → B). ∀v:(B → int).",
			Hypotheses: []string{
				"ring_homomorphism(R, S, f)",
				"injective_on(R.carrier, f)",
				"valuation_order(S, v)",
			},
			Conclusion: "valuation_order(R, λx:A. v(f(x)))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			S *Expr[RingOps[B]],
			f *Arrow[A, B],
			v *Arrow[B, Int],
			hom, injective, valuation Fact,
		) {
			valuationLaws := a.Unfolded(valuation, valuation_order.ValuationOrderDef)
			laws := a.Have(
				"The pullback satisfies the valuation laws at nonzero arguments",
				Statement{
					Binders:    "∀x y:A.",
					Hypotheses: []string{"x ∈ R.carrier", "y ∈ R.carrier", "x ≠ R.zero", "y ≠ R.zero"},
					Conclusion: "v(f(x * y)) = v(f(x)) + v(f(y)) ∧ " +
						"(x + y ≠ R.zero ⇒ COND(v(f(x)) ≤ v(f(y)), v(f(x)), v(f(y))) ≤ v(f(x + y))) ∧ " +
						"(v(f(x)) ≠ v(f(y)) ⇒ x + y ≠ R.zero ∧ v(f(x + y)) = COND(v(f(x)) ≤ v(f(y)), v(f(x)), v(f(y))))",
				},
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					given := b.Conjuncts(
						b.Assume(),
						"x lies in R",
						"y lies in R",
						"x is not zero",
						"y is not zero")
					images := b.Have(
						"The images belong to the target ring and are nonzero",
						"f(x) ∈ S.carrier ∧ f(y) ∈ S.carrier ∧ f(x) ≠ S.zero ∧ f(y) ≠ S.zero",
						By(
							given[0],
							given[1],
							given[2],
							given[3],
							injective,
							At(ring_homomorphism.MapIn.Read(hom), x),
							At(ring_homomorphism.MapIn.Read(hom), y),
							At(ring_homomorphism.ZeroIffImageZero.Read(hom), x),
							At(ring_homomorphism.ZeroIffImageZero.Read(hom), y)),
					)
					add := b.Have(
						"The embedding preserves the sum",
						"f(R.add(x, y)) = S.add(f(x), f(y))",
						By(given[0], given[1], At(ring_homomorphism.MapAdd.Read(hom), x, y)),
					)
					mul := b.Have(
						"The embedding preserves the product",
						"f(R.mul(x, y)) = S.mul(f(x), f(y))",
						By(given[0], given[1], At(ring_homomorphism.MapMul.Read(hom), x, y)),
					)
					source := b.Have(
						"The source is a commutative ring",
						"comm_ring_on(R)",
						By(ring_homomorphism.Source.Read(hom)))
					sumIn := b.Have(
						"The sum belongs to the source ring",
						"x + y ∈ R.carrier",
						By(given[0], given[1], At(comm_ring.AddIn.Read(source), x, y)),
					)
					sumZero := b.Have(
						"The sum vanishes exactly when its image vanishes",
						"R.add(x, y) = R.zero ⇔ f(R.add(x, y)) = S.zero",
						By(injective, sumIn, At(ring_homomorphism.ZeroIffImageZero.Read(hom), b.TermAs[A]("x + y"))),
					)
					targetLaws := b.Have(
						"The valuation laws apply to the images",
						"v(f(x) * f(y)) = v(f(x)) + v(f(y)) ∧ "+
							"(f(x) + f(y) ≠ S.zero ⇒ COND(v(f(x)) ≤ v(f(y)), v(f(x)), v(f(y))) ≤ v(f(x) + f(y))) ∧ "+
							"(v(f(x)) ≠ v(f(y)) ⇒ "+
							"    f(x) + f(y) ≠ S.zero ∧ v(f(x) + f(y)) = COND(v(f(x)) ≤ v(f(y)), v(f(x)), v(f(y))))",
						By(images, valuationLaws.At(f.Apply(x), f.Apply(y))),
					)
					b.Show(
						"Transfer the valuation laws across the embedding",
						By(add, mul, sumZero, targetLaws))
				}),
			)
			a.Show(
				"The pullback is a valuation order",
				Simp(Fwd(valuation_order.ValuationOrderDef)),
				By(laws))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			h *Arrow[Complex, Complex],
			extension, prime, above, homomorphism, fixesBase Fact,
			z *Expr[Complex],
			n *Expr[Nat],
			zIn Fact,
		) {
			localRing := a.TermAs[RingOps[Complex]]("«C»")
			localField := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			localOrder := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
			pullbackOrder := a.TermAs[Fun[Complex, Int]]("«vh»")
			hosts := local_field_extension.ExtensionHosts(a, extension, above)
			model := local_field_extension.ChosenModelParts(a, hosts[1], hosts[3], E, W)
			underlying := a.Have(
				"The local ring presentation retains the field carrier and zero",
				"«C».carrier = adic_field(E, W).carrier ∧ «C».zero = adic_field(E, W).zero",
				Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef), Fwd(module_record.RingZeroDef)),
				Basic(),
			)
			injective := a.Have(
				"As a homomorphism of fields, h is one-to-one",
				"injective_on(«C».carrier, h)",
				By(
					model[0],
					homomorphism,
					underlying,
					ring_homomorphism.FieldHomomorphismInjective.At(localField, localField, h)),
			)
			pulledBack := a.Have(
				"Pulling back the local order gives a valuation",
				"valuation_order(«C», «vh»)",
				By(homomorphism, injective, model[1], At(pullback, localRing, localRing, h, localOrder)),
			)
			scaling := a.Have(
				"The local valuation rescales the order of units from the base",
				Statement{
					Binders:    "∀t:complex.",
					Hypotheses: []string{"t ∈ field_units(adic_field(F, P)).carrier"},
					Conclusion: "adic_order(E, W, adic_lift(F, E, P, W, t)) = " +
						"&nf_rel_e(F, E, P, W) * adic_order(F, P, t)",
				},
				By(extension, prime, above, local_field_extension.AdicLiftChosen.At(F, E, P, W)),
			)
			pulledBackScaling := a.Have(
				"The pullback has the same scaling on the base",
				Statement{
					Binders:    "∀t:complex.",
					Hypotheses: []string{"t ∈ field_units(adic_field(F, P)).carrier"},
					Conclusion: "adic_order(E, W, h(adic_lift(F, E, P, W, t))) = " +
						"&nf_rel_e(F, E, P, W) * adic_order(F, P, t)",
				},
				Derive(func(b *Argument) {
					t := b.FixAs[Complex]("t")
					unit := b.Assume()
					b.Show(
						"Evaluate at the unchanged image of the base unit",
						By(
							unit,
							fixesBase.At(t),
							scaling.At(t),
							completion_product.InFieldUnits.At(b.TermAs[FieldOps[Complex]]("adic_field(F, P)"), t)),
					)
				}),
			)
			imageIn := a.Have(
				"The image lies in the local field",
				"h(z) ∈ adic_field(E, W).carrier",
				By(zIn, underlying, At(ring_homomorphism.MapIn.Read(homomorphism), z)),
			)
			zero := a.Have(
				"The homomorphism preserves and reflects zero",
				"z = adic_field(E, W).zero ⇔ h(z) = adic_field(E, W).zero",
				By(zIn, underlying, injective, At(ring_homomorphism.ZeroIffImageZero.Read(homomorphism), z)),
			)
			order := a.Have(
				"The local order is preserved on a nonzero element",
				"z ≠ adic_field(E, W).zero ⇒ adic_order(E, W, h(z)) = adic_order(E, W, z)",
				Derive(func(b *Argument) {
					nonzero := b.Assume()
					unit := b.Have(
						"The nonzero element is a local unit",
						"z ∈ field_units(adic_field(E, W)).carrier",
						BySets(nonzero, zIn),
					)
					b.Show(
						"Uniqueness identifies the valuation with its pullback",
						By(
							unit,
							pulledBackScaling,
							pulledBack,
							extension,
							prime,
							above,
							local_field_extension.AdicValuationUnique.At(F, E, P, W, pullbackOrder, z)),
					)
				}),
			)
			a.Show(
				"Zero and the valuation determine membership in each adic ideal",
				By(
					Normalized,
					zero,
					zIn,
					imageIn,
					order,
					completion_product.InAdicIdeal.At(E, W, n, z),
					completion_product.InAdicIdeal.At(E, W, n, h.Apply(z))),
			)
		})
	}),
})}

// AdicGroupRingAutomorphism — an element h of the local Galois group at W
// acts on the completion at W by a ring automorphism fixing the lift of every
// point of the completion at P: h is a field automorphism of the completion
// over the lifted base, and the lifted base is the image of the lift.
var AdicGroupRingAutomorphism = adicGroupRingAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "AdicGroupRingAutomorphism",
	Key:  "prop_836a0ac5ef973f2",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀h:permutation(complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"h ∈ adic_group(F, E, P, W).carrier",
		},
		Conclusion: "ring_isomorphism(field_ring(adic_field(E, W)), " +
			"    field_ring(adic_field(E, W)), " +
			"    permutation_map(h)) ∧ " +
			"(∀t:complex. " +
			"    t ∈ adic_field(F, P).carrier ⇒ " +
			"    permutation_map(h, adic_lift(F, E, P, W, t)) = adic_lift(F, E, P, W, t))",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		h *Expr[Permutation[Complex]],
		host, prime, inLocalGroup Fact,
	) {
		upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
		base := a.TermAs[Set[Complex]]("adic_base(F, E, P, W)")
		top := a.TermAs[Set[Complex]]("adic_field(E, W).carrier")
		model := local_field_extension.ChosenModelParts(a, host, prime, E, W)
		automorphism := a.Have(
			"h is an automorphism of the completion at W over the lifted base",
			"h ∈ field_automorphisms(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier)",
			By(
				inLocalGroup,
				local_field_extension.AdicGroupDef.At(F, E, P, W),
				field_automorphism.GaloisGroupCarrier.At(upper, base, top)))
		action := a.Have(
			"so h acts by a ring automorphism fixing the lifted base",
			"ring_isomorphism(field_ring(adic_field(E, W)), "+
				"    field_ring(adic_field(E, W)), "+
				"    permutation_map(h)) ∧ "+
				"(∀t:complex. t ∈ adic_base(F, E, P, W) ⇒ permutation_map(h, t) = t)",
			By(automorphism, field_automorphism.FieldAutomorphismsAsRingAutomorphisms.Read(model[0]).At(base)))
		a.Show(
			"the lifted base is the image of the lift",
			By(action, local_field_extension.AdicBaseDef.At(F, E, P, W), set_image.FunInImage))
	}),
})}

// adicPowerComparison — for g in the stabilizer of W and the element h of
// the local group at W that agrees with g on E, and for every exponent n:
// g(x) ≡ xⁿ modulo W on the global integers exactly when h(y) ≡ yⁿ modulo
// the maximal ideal on the local integers. Both congruences read as the one
// equation of residues ρ(h(y)) = ρ(y)ⁿ: at an embedded global integer the
// two actions agree, and every local residue is the residue of a global
// integer.
var adicPowerComparison = adicPowerComparisonThm{family.Add(registry.ProofEntry{
	Name: "adicPowerComparison",
	Key:  "prop_25d41757cfb1989d",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀g h:permutation(complex). ∀n:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"g ∈ nf_stabilizer(F, E, W)",
			"h ∈ adic_group(F, E, P, W).carrier",
			"∀x:complex. " +
				"    x ∈ E.carrier ⇒ permutation_map(h, adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x))",
		},
		Conclusion: "(∀x:complex. " +
			"    x ∈ nf_integers(E).carrier ⇒ " +
			"    permutation_map(g, x) - monoid_pow(complex_mul, &1, x, n) ∈ W) ⇔ " +
			"∀y:complex. " +
			"    y ∈ adic_ideal(E, W, 0) ⇒ " +
			"    adic_field(E, W).sub(permutation_map(h, y), " +
			"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, n)) ∈ " +
			"    adic_ideal(E, W, 1)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Two local integers have the same residue exactly when their
		// difference lies in the maximal ideal.
		cosetCongruence := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀x y:complex.",
			Hypotheses: []string{
				"nf_host(E)",
				"nf_prime(E, W)",
				"x ∈ adic_ideal(E, W, 0)",
				"y ∈ adic_ideal(E, W, 0)",
			},
			Conclusion: "«rho»(x) = «rho»(y) ⇔ adic_field(E, W).sub(x, y) ∈ adic_ideal(E, W, 1)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			x, y *Expr[Complex],
			host, prime, xIn, yIn Fact,
		) {
			integers := a.TermAs[RingOps[Complex]]("«O»")
			maximal := a.TermAs[Set[Complex]]("adic_ideal(E, W, 1)")
			residueField := a.Conjuncts(
				a.Have(
					"The local integers form a commutative ring with a maximal ideal",
					"comm_ring_on(«O») ∧ maximal_ideal(«O», adic_ideal(E, W, 1))",
					By(host, prime, local_field_extension.AdicResidueField.At(E, W))),
				"the local integers form a commutative ring",
				"in which the local maximal ideal is maximal")
			residueIdeal := a.Have(
				"The maximal ideal is an ideal of the local integer ring",
				"ring_ideal(«O», adic_ideal(E, W, 1))",
				By(residueField[1], ring_ideal.MaximalIdealIdeal.At(integers, maximal)),
			)
			operations := a.Have(
				"The local integer ring inherits subtraction from the field",
				"«O».carrier = adic_ideal(E, W, 0) ∧ «O».sub = adic_field(E, W).sub",
				Simp(
					Fwd(module_record.RestrictRingDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingCarrierDef),
					Fwd(module_record.RingSubDef)),
				Basic(),
			)
			a.Show(
				"The residue projection identifies exactly the pairs congruent modulo the maximal ideal",
				Simp(Fwd(quotient_ring.IdealQuotientProjectionDef)),
				By(
					residueIdeal,
					operations,
					xIn,
					yIn,
					At(quotient_ring.CosetEqIff.Read(residueField[0]), maximal, x, y)),
			)
		})
		// For a map h of the local integers that respects residues: a test G
		// on the global integers and a test L on the local integers that both
		// read as the residue test ρ(h(·)) = k(ρ(·)) hold everywhere together,
		// since every local residue is the residue of a global integer.
		denseComparison := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). " +
				"∀W:set(complex). " +
				"∀h:(complex → complex). " +
				"∀k:(set(complex) → set(complex)). " +
				"∀G L:(complex → bool).",
			Hypotheses: []string{
				"nf_host(E)",
				"nf_prime(E, W)",
				"∀y z:complex. " +
					"    y ∈ adic_ideal(E, W, 0) ∧ z ∈ adic_ideal(E, W, 0) ∧ «rho»(y) = «rho»(z) ⇒ " +
					"    «rho»(h(y)) = «rho»(h(z))",
				"∀x:complex. " +
					"    x ∈ nf_integers(E).carrier ⇒ " +
					"    (G(x) ⇔ «rho»(h(adic_map(E, W, x))) = k(«rho»(adic_map(E, W, x))))",
				"∀y:complex. y ∈ adic_ideal(E, W, 0) ⇒ («rho»(h(y)) = k(«rho»(y)) ⇔ L(y))",
			},
			Conclusion: "(∀x:complex. x ∈ nf_integers(E).carrier ⇒ G(x)) ⇔ " +
				"∀y:complex. y ∈ adic_ideal(E, W, 0) ⇒ L(y)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			h *Arrow[Complex, Complex],
			k *Arrow[Set[Complex], Set[Complex]],
			G, L *Arrow[Complex, Bool],
			host, prime, respectsResidues, globalTest, localTest Fact,
		) {
			zero := a.TermAs[Nat]("0")
			mappedInteger := a.Have(
				"The embedded global integers are local integers",
				"∀x:complex. x ∈ nf_integers(E).carrier ⇒ adic_map(E, W, x) ∈ adic_ideal(E, W, 0)",
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					xIn := b.Assume()
					b.Show(
						"The zeroth power of the global prime is the whole integer ring",
						By(
							xIn,
							host,
							prime,
							ring_ideal.IdealPowZero.At(b.TermAs[RingOps[Complex]]("nf_integers(E)"), W),
							local_fields.AdicIdealOfIntegers.At(E, W, zero, x)),
					)
				}),
			)
			a.Iff()
			a.Forward(
				"Every local residue is the residue of a global integer, at which G holds",
				func(b *Argument, globalHolds Fact) {
					y := b.FixAs[Complex]("y")
					yIn := b.Assume()
					x, representative := b.ObtainAs[Complex](
						"Choose a global integer representing the residue",
						"∃x:complex. "+
							"    x ∈ nf_integers(E).carrier ∧ adic_field(E, W).sub(y, adic_map(E, W, x)) ∈ adic_ideal(E, W, 1)",
						By(yIn, host, prime, local_fields.AdicIntegersDense.At(E, W, b.TermAs[Nat]("1"), y)),
					)
					image := b.TermAs[Complex]("adic_map(E, W, x)")
					inLocalIntegers := b.Have(
						"Both representatives belong to the local integer ring",
						"y ∈ adic_ideal(E, W, 0) ∧ adic_map(E, W, x) ∈ adic_ideal(E, W, 0)",
						By(yIn, representative, mappedInteger.At(x)),
					)
					equalResidue := b.Have(
						"The two representatives have the same residue",
						"«rho»(y) = «rho»(adic_map(E, W, x))",
						By(host, prime, representative, inLocalIntegers, At(cosetCongruence, E, W, y, image)),
					)
					b.Show(
						"The residue test transfers from the global representative",
						By(
							inLocalIntegers,
							equalResidue,
							representative,
							respectsResidues.At(y, image),
							globalHolds.At(x),
							globalTest.At(x),
							localTest.At(y)),
					)
				})
			a.Backward(
				"An embedded global integer is a local integer, at which L holds",
				func(b *Argument, localHolds Fact) {
					x := b.FixAs[Complex]("x")
					xIn := b.Assume()
					image := b.TermAs[Complex]("adic_map(E, W, x)")
					b.Show(
						"Read the residue test at the embedded integer",
						By(xIn, mappedInteger.At(x), localHolds.At(image), localTest.At(image), globalTest.At(x)),
					)
				})
		})
		// A ring homomorphism of the completion at W fixing the lifted base
		// respects residues: it keeps the local integers and the maximal ideal.
		respectsLocalCongruence := ctx.Lemma(Statement{
			Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀h:(complex → complex). ∀x y:complex.",
			Hypotheses: []string{
				"nf_extension(F, E)",
				"nf_prime(F, P)",
				"W ∈ nf_fibre(F, E, P)",
				"ring_homomorphism(field_ring(adic_field(E, W)), field_ring(adic_field(E, W)), h)",
				"∀t:complex. t ∈ adic_field(F, P).carrier ⇒ h(adic_lift(F, E, P, W, t)) = adic_lift(F, E, P, W, t)",
				"x ∈ adic_ideal(E, W, 0)",
				"y ∈ adic_ideal(E, W, 0)",
				"«rho»(x) = «rho»(y)",
			},
			Conclusion: "«rho»(h(x)) = «rho»(h(y))",
		}, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			h *Arrow[Complex, Complex],
			extension, prime, above, homomorphism, fixesBase Fact,
			x, y *Expr[Complex],
			xIn, yIn, sameResidue Fact,
		) {
			zero, one := a.TermAs[Nat]("0"), a.TermAs[Nat]("1")
			difference := a.TermAs[Complex]("adic_field(E, W).sub(x, y)")
			hosts := local_field_extension.ExtensionHosts(a, extension, above)
			inMaximal := a.Have(
				"The difference of the representatives is in the maximal ideal",
				"adic_field(E, W).sub(x, y) ∈ adic_ideal(E, W, 1)",
				By(hosts[1], hosts[3], xIn, yIn, sameResidue, At(cosetCongruence, E, W, x, y)),
			)
			localElements := a.Have(
				"The representatives and their difference lie in the local field",
				"x ∈ adic_field(E, W).carrier ∧ "+
					"y ∈ adic_field(E, W).carrier ∧ "+
					"adic_field(E, W).sub(x, y) ∈ adic_field(E, W).carrier",
				By(
					xIn,
					yIn,
					inMaximal,
					completion_product.InAdicIdeal.At(E, W, zero, x),
					completion_product.InAdicIdeal.At(E, W, zero, y),
					completion_product.InAdicIdeal.At(E, W, one, difference)),
			)
			imageIdeals := a.Have(
				"The homomorphism keeps each of the three adic memberships",
				"h(x) ∈ adic_ideal(E, W, 0) ∧ "+
					"h(y) ∈ adic_ideal(E, W, 0) ∧ "+
					"h(adic_field(E, W).sub(x, y)) ∈ adic_ideal(E, W, 1)",
				By(
					extension,
					prime,
					above,
					homomorphism,
					fixesBase,
					xIn,
					yIn,
					inMaximal,
					localElements,
					AdicHomomorphismPreservesIdeals.At(F, E, P, W, h, x, zero),
					AdicHomomorphismPreservesIdeals.At(F, E, P, W, h, y, zero),
					AdicHomomorphismPreservesIdeals.At(F, E, P, W, h, difference, one)),
			)
			operations := a.Have(
				"The field carrier and subtraction agree with the ring presentation",
				"field_ring(adic_field(E, W)).carrier = adic_field(E, W).carrier ∧ "+
					"field_ring(adic_field(E, W)).sub = adic_field(E, W).sub",
				Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef), Fwd(module_record.RingSubDef)),
				Basic(),
			)
			mapDifference := a.Have(
				"The homomorphism maps the difference to the difference of the images",
				"h(adic_field(E, W).sub(x, y)) = adic_field(E, W).sub(h(x), h(y))",
				By(localElements, operations, At(ring_homomorphism.MapSub.Read(homomorphism), x, y)),
			)
			a.Show(
				"The images have the same residue",
				By(
					hosts[1],
					hosts[3],
					imageIdeals,
					mapDifference,
					At(cosetCongruence, E, W, h.Apply(x), h.Apply(y))),
			)
		})
		// Reduction to the residue field commutes with powers.
		residuePowers := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀y:complex. ∀n:num.",
			Hypotheses: []string{
				"nf_host(E)",
				"nf_prime(E, W)",
				"y ∈ adic_ideal(E, W, 0)",
			},
			Conclusion: "monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, n) ∈ " +
				"adic_ideal(E, W, 0) ∧ " +
				"«rho»(monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, n)) = " +
				"monoid_pow(«Q».mul, «Q».one, «rho»(y), n)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			y *Expr[Complex],
			n *Expr[Nat],
			host, prime, yIn Fact,
		) {
			integers := a.TermAs[RingOps[Complex]]("«O»")
			maximal := a.TermAs[Set[Complex]]("adic_ideal(E, W, 1)")
			residueField := a.Conjuncts(
				a.Have(
					"The local integers form a commutative ring with a maximal ideal",
					"comm_ring_on(«O») ∧ maximal_ideal(«O», adic_ideal(E, W, 1))",
					By(host, prime, local_field_extension.AdicResidueField.At(E, W))),
				"the local integers form a commutative ring",
				"in which the local maximal ideal is maximal")
			maximalIdeal := a.Have(
				"The local maximal ideal is an ideal in the integer ring",
				"ring_ideal(«O», adic_ideal(E, W, 1))",
				By(residueField[1], ring_ideal.MaximalIdealIdeal.At(integers, maximal)),
			)
			reduction := a.Have(
				"The quotient projection is a ring homomorphism",
				"ring_homomorphism(«O», «Q», «rho»)",
				By(maximalIdeal, At(quotient_ring.ProjectionHomomorphism.Read(residueField[0]), maximal)),
			)
			operations := a.Have(
				"The local integers inherit multiplication and one from the field",
				"«O».carrier = adic_ideal(E, W, 0) ∧ "+
					"«O».mul = adic_field(E, W).mul ∧ "+
					"«O».one = adic_field(E, W).one",
				Simp(
					Fwd(module_record.RestrictRingDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingCarrierDef),
					Fwd(module_record.RingMulDef),
					Fwd(module_record.RingOneDef)),
				Basic(),
			)
			a.Show(
				"Reduction commutes with the local integer powers",
				By(
					yIn,
					operations,
					At(ring.PowIn.Read(comm_ring.RingOn.Read(residueField[0])), y, n),
					At(ring_homomorphism.RingMapPower.Read(reduction), n, y)),
			)
		})
		// The embedding of E into its completion commutes with powers of
		// global integers.
		globalPowers := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀W:set(complex). ∀x:complex. ∀n:num.",
			Hypotheses: []string{
				"nf_host(E)",
				"nf_prime(E, W)",
				"x ∈ nf_integers(E).carrier",
			},
			Conclusion: "monoid_pow(complex_mul, &1, x, n) ∈ nf_integers(E).carrier ∧ " +
				"adic_map(E, W, monoid_pow(complex_mul, &1, x, n)) = " +
				"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, adic_map(E, W, x), n)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			W *Expr[Set[Complex]],
			x *Expr[Complex],
			n *Expr[Nat],
			host, prime, xIn Fact,
		) {
			model := local_field_extension.ChosenModelParts(a, host, prime, E, W)
			integerSubring := a.Have(
				"The integers form a subring of the global field",
				"subring(field_ring(E), nf_integers(E).carrier) ∧ "+
					"nf_integers(E) = restrict_ring(field_ring(E), nf_integers(E).carrier)",
				By(host, number_field_places.IntegersSubring.At(E)),
			)
			integerMap := a.Have(
				"The completion map restricts to the global integer ring",
				"ring_homomorphism(nf_integers(E), field_ring(adic_field(E, W)), adic_map(E, W))",
				By(
					Normalized,
					model[2],
					integerSubring,
					ring_homomorphism.RingHomRestrictSource.At(
						a.TermAs[RingOps[Complex]]("field_ring(E)"),
						a.TermAs[RingOps[Complex]]("field_ring(adic_field(E, W))"),
						a.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"),
						a.TermAs[Set[Complex]]("nf_integers(E).carrier"))),
			)
			integers := a.Have(
				"The global integers form a commutative ring",
				"comm_ring_on(nf_integers(E))",
				By(host, number_field_places.IntegersCommRing.At(E)),
			)
			localOperations := a.Have(
				"The local field and its ring agree on multiplication and one",
				"field_ring(adic_field(E, W)).mul = adic_field(E, W).mul ∧ "+
					"field_ring(adic_field(E, W)).one = adic_field(E, W).one",
				Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingMulDef), Fwd(module_record.RingOneDef)),
				Basic(),
			)
			globalOperations := a.Have(
				"The global integer operations are complex multiplication and one",
				"nf_integers(E).mul = complex_mul ∧ nf_integers(E).one = complex_of_real(&1)",
				By(host, number_field_places.HostComplexArithmetic.At(E)),
			)
			a.Show(
				"The completion embedding preserves integer powers",
				By(
					Normalized,
					xIn,
					localOperations,
					globalOperations,
					At(ring.PowIn.Read(comm_ring.RingOn.Read(integers)), x, n),
					At(ring_homomorphism.RingMapPower.Read(integerMap), n, x)),
			)
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			g, h *Expr[Permutation[Complex]],
			n *Expr[Nat],
			extension, prime, above, stabilizer, inLocalGroup, compatible Fact,
		) {
			localRing := a.TermAs[RingOps[Complex]]("field_ring(adic_field(E, W))")
			hMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(h)")
			zero := a.TermAs[Nat]("0")
			hosts := local_field_extension.ExtensionHosts(a, extension, above)
			automorphism := a.Conjuncts(
				GroupPremises(hosts[1], hosts[3], inLocalGroup, AdicGroupRingAutomorphism.At(F, E, P, W, h)),
				"h is a ring automorphism of the completion at W",
				"fixing the lift of every point of the completion at P")
			homomorphism := a.Have(
				"so h is a ring homomorphism of the completion at W",
				"ring_homomorphism(field_ring(adic_field(E, W)), field_ring(adic_field(E, W)), permutation_map(h))",
				By(automorphism[0], ring_homomorphism.RingIsomorphismDef.At(localRing, localRing, hMap)),
			)
			overF := a.Have(
				"The global stabilizer acts by automorphisms of E over F",
				"g ∈ field_automorphisms(E, F.carrier, E.carrier)",
				BySets(stabilizer, number_field_places.NfStabilizerDef.At(F, E, W)),
			)
			integerAction := a.Have(
				"So it acts on the global integer ring",
				"ring_homomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
				By(
					hosts[1],
					overF,
					number_field_places.IntegersSubring.At(E),
					galois_primes.AutomorphismRestrictsToIntegers.At(E, a.TermAs[Set[Complex]]("F.carrier"), g),
					ring_homomorphism.RingIsomorphismDef),
			)
			respectsResidues := a.Have(
				"The local action respects equality of residues",
				Statement{
					Binders: "∀x y:complex.",
					Hypotheses: []string{
						"x ∈ adic_ideal(E, W, 0)",
						"y ∈ adic_ideal(E, W, 0)",
						"«rho»(x) = «rho»(y)",
					},
					Conclusion: "«rho»(permutation_map(h, x)) = «rho»(permutation_map(h, y))",
				},
				By(
					extension,
					prime,
					above,
					homomorphism,
					automorphism[1],
					At(respectsLocalCongruence, F, E, P, W, hMap)),
			)
			compareGlobal := a.Have(
				"The global power congruence is the residue power test at the embedded integer",
				Statement{
					Binders:    "∀x:complex.",
					Hypotheses: []string{"x ∈ nf_integers(E).carrier"},
					Conclusion: "permutation_map(g, x) - monoid_pow(complex_mul, &1, x, n) ∈ W ⇔ " +
						"«rho»(permutation_map(h, adic_map(E, W, x))) = " +
						"monoid_pow(«Q».mul, «Q».one, «rho»(adic_map(E, W, x)), n)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					xIntegral := b.Assume()
					gx := b.TermAs[Complex]("permutation_map(g, x)")
					xn := b.TermAs[Complex]("monoid_pow(complex_mul, &1, x, n)")
					imageInteger := b.Have(
						"The global action sends an integer to an integer",
						"permutation_map(g, x) ∈ nf_integers(E).carrier",
						By(xIntegral, At(ring_homomorphism.MapIn.Read(integerAction), x)),
					)
					xInField := b.Have(
						"The integer lies in the global field",
						"x ∈ E.carrier",
						BySets(xIntegral, hosts[1], number_field_places.HostRingOperations.At(E)),
					)
					powerImage := b.Have(
						"The global power is integral and embeds as the local power",
						"monoid_pow(complex_mul, &1, x, n) ∈ nf_integers(E).carrier ∧ "+
							"adic_map(E, W, monoid_pow(complex_mul, &1, x, n)) = "+
							"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, adic_map(E, W, x), n)",
						By(xIntegral, hosts[1], hosts[3], At(globalPowers, E, W, x, n)),
					)
					imagesIntegral := b.Have(
						"The three embedded global integers belong to the local integer ring",
						"adic_map(E, W, permutation_map(g, x)) ∈ adic_ideal(E, W, 0) ∧ "+
							"adic_map(E, W, x) ∈ adic_ideal(E, W, 0) ∧ "+
							"adic_map(E, W, monoid_pow(complex_mul, &1, x, n)) ∈ adic_ideal(E, W, 0)",
						By(
							xIntegral,
							imageInteger,
							hosts[1],
							hosts[3],
							powerImage,
							ring_ideal.IdealPowZero.At(b.TermAs[RingOps[Complex]]("nf_integers(E)"), W),
							local_fields.AdicIdealOfIntegers.At(E, W, zero, gx),
							local_fields.AdicIdealOfIntegers.At(E, W, zero, x),
							local_fields.AdicIdealOfIntegers.At(E, W, zero, xn)),
					)
					reducedPower := b.Have(
						"The residue of the embedded global power is the power of the residue",
						"«rho»(adic_map(E, W, monoid_pow(complex_mul, &1, x, n))) = "+
							"monoid_pow(«Q».mul, «Q».one, «rho»(adic_map(E, W, x)), n)",
						By(
							hosts[1],
							hosts[3],
							imagesIntegral,
							powerImage,
							At(residuePowers, E, W, b.TermAs[Complex]("adic_map(E, W, x)"), n)),
					)
					b.Show(
						"Compare the global congruence with the quotient power map",
						By(
							reducedPower,
							xInField,
							imageInteger,
							hosts[1],
							hosts[3],
							powerImage,
							imagesIntegral,
							compatible.At(x),
							AdicReductionDifference.At(E, W, gx, xn),
							At(
								cosetCongruence,
								E,
								W,
								b.TermAs[Complex]("adic_map(E, W, permutation_map(g, x))"),
								b.TermAs[Complex]("adic_map(E, W, monoid_pow(complex_mul, &1, x, n))"))),
					)
				}),
			)
			compareLocal := a.Have(
				"The local power congruence is the residue power test",
				Statement{
					Binders:    "∀y:complex.",
					Hypotheses: []string{"y ∈ adic_ideal(E, W, 0)"},
					Conclusion: "«rho»(permutation_map(h, y)) = monoid_pow(«Q».mul, «Q».one, «rho»(y), n) ⇔ " +
						"adic_field(E, W).sub(permutation_map(h, y), " +
						"    monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, n)) ∈ " +
						"adic_ideal(E, W, 1)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Complex]("y")
					yIntegral := b.Assume()
					yInField := b.Have(
						"The local integer lies in the local field",
						"y ∈ adic_field(E, W).carrier",
						By(yIntegral, completion_product.InAdicIdeal.At(E, W, zero, y)),
					)
					imageInteger := b.Have(
						"The local action sends a local integer to a local integer",
						"permutation_map(h, y) ∈ adic_ideal(E, W, 0)",
						By(
							extension,
							prime,
							above,
							homomorphism,
							automorphism[1],
							yInField,
							yIntegral,
							AdicHomomorphismPreservesIdeals.At(F, E, P, W, hMap, y, zero)),
					)
					localPower := b.Have(
						"The local power is integral and its residue is the power of the residue",
						"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, n) ∈ adic_ideal(E, W, 0) ∧ "+
							"«rho»(monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, n)) = "+
							"monoid_pow(«Q».mul, «Q».one, «rho»(y), n)",
						By(hosts[1], hosts[3], yIntegral, At(residuePowers, E, W, y, n)),
					)
					b.Show(
						"Compare the local congruence with the quotient power map",
						By(
							hosts[1],
							hosts[3],
							imageInteger,
							localPower,
							At(
								cosetCongruence,
								E,
								W,
								b.TermAs[Complex]("permutation_map(h, y)"),
								b.TermAs[Complex]("monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, n)"))),
					)
				}),
			)
			a.Show(
				"Both congruences are the residue power test, and the global integers are dense",
				By(
					hosts[1],
					hosts[3],
					respectsResidues,
					compareGlobal,
					compareLocal,
					At(
						denseComparison,
						E,
						W,
						hMap,
						a.TermAs[Fun[Set[Complex], Set[Complex]]]("λc:set(complex). monoid_pow(«Q».mul, «Q».one, c, n)"),
						a.TermAs[Fun[Complex, Bool]](
							"λx:complex. permutation_map(g, x) - monoid_pow(complex_mul, &1, x, n) ∈ W"),
						a.TermAs[Fun[Complex, Bool]]("λy:complex. "+
							"    adic_field(E, W).sub(permutation_map(h, y), "+
							"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, n)) ∈ "+
							"    adic_ideal(E, W, 1)"))),
			)
		})
	}),
})}

// AdicInertiaComparison — g in the stabilizer of W lies in the inertia
// group exactly when the element h of the local group at W that agrees with
// g on E acts trivially on the residue field: the power comparison at
// exponent one, since a first power is its base.
var AdicInertiaComparison = adicInertiaComparisonThm{family.Add(registry.ProofEntry{
	Name: "AdicInertiaComparison",
	Key:  "prop_64823e5250ac9239",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀g h:permutation(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"g ∈ nf_stabilizer(F, E, W)",
			"h ∈ adic_group(F, E, P, W).carrier",
			"∀x:complex. " +
				"    x ∈ E.carrier ⇒ permutation_map(h, adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x))",
		},
		Conclusion: "g ∈ nf_inertia(F, E, W) ⇔ " +
			"∀y:complex. " +
			"    y ∈ adic_ideal(E, W, 0) ⇒ " +
			"    adic_field(E, W).sub(permutation_map(h, y), y) ∈ adic_ideal(E, W, 1)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		g, h *Expr[Permutation[Complex]],
		extension, prime, above, stabilizer, inLocalGroup, compatible Fact,
	) {
		hosts := local_field_extension.ExtensionHosts(a, extension, above)
		model := local_field_extension.ChosenModelParts(a, hosts[1], hosts[3], E, W)
		globalFirstPower := a.Have(
			"A first power in ℂ is its base",
			"∀x:complex. monoid_pow(complex_mul, &1, x, 1) = x",
			ByArith(),
		)
		inertia := a.Have(
			"Inertia is the congruence g(x) ≡ x¹ on the global integers",
			"g ∈ nf_inertia(F, E, W) ⇔ "+
				"∀x:complex. "+
				"    x ∈ nf_integers(E).carrier ⇒ permutation_map(g, x) - monoid_pow(complex_mul, &1, x, 1) ∈ W",
			Simp(Fwd(globalFirstPower)),
			BySets(stabilizer, number_field_places.NfInertiaDef.At(F, E, W)),
		)
		localFirstPower := a.Have(
			"A first power of a local integer is the integer",
			Statement{
				Binders:    "∀y:complex.",
				Hypotheses: []string{"y ∈ adic_ideal(E, W, 0)"},
				Conclusion: "monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, 1) = y",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Complex]("y")
				yIntegral := b.Assume()
				yInField := b.Have(
					"The local integer lies in the local field",
					"y ∈ adic_field(E, W).carrier",
					By(yIntegral, completion_product.InAdicIdeal.At(E, W, b.TermAs[Nat]("0"), y)),
				)
				b.Show(
					"x¹ = x in the completion at W",
					ByArith(model[0], yInField))
			}),
		)
		localTest := a.Have(
			"So the local congruence at exponent one is h(y) ≡ y",
			"(∀y:complex. "+
				"    y ∈ adic_ideal(E, W, 0) ⇒ "+
				"    adic_field(E, W).sub(permutation_map(h, y), "+
				"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, 1)) ∈ "+
				"    adic_ideal(E, W, 1)) ⇔ "+
				"∀y:complex. "+
				"    y ∈ adic_ideal(E, W, 0) ⇒ "+
				"    adic_field(E, W).sub(permutation_map(h, y), y) ∈ adic_ideal(E, W, 1)",
			By(localFirstPower),
		)
		a.Show(
			"Compare the congruences at exponent one",
			By(
				inertia,
				localTest,
				GroupPremises(
					extension,
					prime,
					above,
					stabilizer,
					inLocalGroup,
					compatible,
					adicPowerComparison.At(F, E, P, W, g, h, a.TermAs[Nat]("1")))),
		)
	}),
})}

// AdicFrobeniusComparison — g in the stabilizer of W is a Frobenius element
// exactly when the element h of the local group at W that agrees with g on E
// raises local integers to the power N(P) modulo the maximal ideal: the
// power comparison at exponent N(P).
var AdicFrobeniusComparison = adicFrobeniusComparisonThm{family.Add(registry.ProofEntry{
	Name: "AdicFrobeniusComparison",
	Key:  "prop_a44360f7854eb8dd",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀g h:permutation(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"g ∈ nf_stabilizer(F, E, W)",
			"h ∈ adic_group(F, E, P, W).carrier",
			"∀x:complex. " +
				"    x ∈ E.carrier ⇒ permutation_map(h, adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x))",
		},
		Conclusion: "nf_frobenius(F, E, P, W, g) ⇔ " +
			"∀y:complex. " +
			"    y ∈ adic_ideal(E, W, 0) ⇒ " +
			"    adic_field(E, W).sub(permutation_map(h, y), " +
			"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, «q»)) ∈ " +
			"    adic_ideal(E, W, 1)",
		Abbrev: Abbrev{{Name: "q", Text: "number_ideal_norm(field_ring(F), P)"}},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		g, h *Expr[Permutation[Complex]],
		extension, prime, above, stabilizer, inLocalGroup, compatible Fact,
	) {
		a.Show(
			"Frobenius is the congruence g(x) ≡ x^N(P) on the global integers, the power comparison at N(P)",
			By(
				stabilizer,
				number_field_places.NfFrobeniusDef.At(F, E, P, W, g),
				GroupPremises(
					extension,
					prime,
					above,
					stabilizer,
					inLocalGroup,
					compatible,
					adicPowerComparison.At(F, E, P, W, g, h, a.TermAs[Nat]("«q»")))),
		)
	}),
})}

// AdicExtensionUnique — two elements of the local Galois group at W that
// agree on the image of E are equal: each is linear over the lifted base, and
// the images of a basis of E over F span the completion at W over it.
var AdicExtensionUnique = adicExtensionUniqueThm{family.Add(registry.ProofEntry{
	Name: "AdicExtensionUnique",
	Key:  "prop_b7fbbf5faf79f728",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀p q:permutation(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"p ∈ adic_group(F, E, P, W).carrier",
			"q ∈ adic_group(F, E, P, W).carrier",
			"∀x:complex. " +
				"    x ∈ E.carrier ⇒ permutation_map(p, adic_map(E, W, x)) = permutation_map(q, adic_map(E, W, x))",
		},
		Conclusion: "p = q",
		Abbrev: Abbrev{
			{Name: "imageBasis", Text: "{adic_map(E, W, b(i)):complex | " +
				"    i:num | " +
				"    i < extension_degree(E, F.carrier, E.carrier)}"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		p, q *Expr[Permutation[Complex]],
		extension, prime, above, pLocal, qLocal, agree Fact,
	) {
		lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
		upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
		lift := a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")
		base := a.TermAs[Set[Complex]]("adic_base(F, E, P, W)")
		top := a.TermAs[Set[Complex]]("adic_field(E, W).carrier")
		scalars := a.TermAs[RingOps[Complex]]("«scalars»")
		regular := a.TermAs[ModuleOps[Complex, Complex]]("«regular»")
		hosts := local_field_extension.ExtensionHosts(a, extension, above)
		model := local_field_extension.ChosenModelParts(a, hosts[1], hosts[3], E, W)
		lowerModel := local_field_extension.ChosenModelParts(a, hosts[0], prime, F, P)
		b, globalBasis := a.ObtainAs[Fun[Nat, Complex]](
			"E has a basis b over F",
			"∃b:(num → complex). "+
				"    indexed_module_basis(restrict_ring(field_ring(E), F.carrier), "+
				"        regular_module(field_ring(E)), "+
				"        extension_degree(E, F.carrier, E.carrier), "+
				"        b)",
			By(extension, completion_product.GlobalExtensionBasis.At(F, E)),
		)
		basisSet := a.TermAs[Set[Complex]]("«imageBasis»")
		basisVectorsInField := a.Have(
			"The basis vectors lie in E",
			"∀i:num. i < extension_degree(E, F.carrier, E.carrier) ⇒ b(i) ∈ E.carrier",
			Derive(func(a *Argument) {
				i := a.FixAs[Nat]("i")
				bounded := a.Assume()
				a.Show(
					"A basis vector lies in the regular module of E, whose carrier is E",
					By(
						bounded,
						globalBasis,
						linear_independence.IndexedBasisInCarrier.At(
							a.TermAs[RingOps[Complex]]("restrict_ring(field_ring(E), F.carrier)"),
							a.TermAs[ModuleOps[Complex, Complex]]("regular_module(field_ring(E))"),
							a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)"),
							b,
							i),
						module_record.RegularModuleDef.At(a.TermAs[RingOps[Complex]]("field_ring(E)")),
						field.FieldRingDef.At(E),
						module_record.ModCarrierDef),
				)
			}),
		)
		baseSubfield := a.Have(
			"The lifted base is a subfield of the completion at W",
			"subfield(adic_field(E, W), adic_base(F, E, P, W))",
			By(
				lowerModel[0],
				model[0],
				extension,
				prime,
				above,
				local_field_extension.AdicLiftChosen.At(F, E, P, W),
				ring_homomorphism.ImageSubfield.At(lower, upper, lift),
				local_field_extension.AdicBaseDef.At(F, E, P, W)),
		)
		wholeSubfield := a.Have(
			"The completion at W is a subfield of itself",
			"subfield(adic_field(E, W), adic_field(E, W).carrier)",
			By(model[0], field.CarrierSubfield.At(upper)),
		)
		baseInside := a.Have(
			"So the lifted base lies in the completion at W",
			"adic_base(F, E, P, W) ⊆ adic_field(E, W).carrier",
			By(baseSubfield, field.SubfieldSubset.At(upper, base)),
		)
		regularCarrier := a.Have(
			"The regular module of the completion at W has its carrier",
			"«regular».carrier = adic_field(E, W).carrier",
			By(
				module_record.RegularModuleDef.At(a.TermAs[RingOps[Complex]]("field_ring(adic_field(E, W))")),
				module_record.ModCarrierDef,
				field.FieldRingDef.At(upper),
				module_record.RingCarrierDef),
		)
		linear := a.Have(
			"Every element of the local group is linear over the lifted base",
			Statement{
				Binders: "∀h:permutation(complex).",
				Hypotheses: []string{
					"h ∈ adic_group(F, E, P, W).carrier",
				},
				Conclusion: "module_homomorphism(«scalars», «regular», «regular», permutation_map(h))",
			},
			Derive(func(a *Argument) {
				h := a.FixAs[Permutation[Complex]]("h")
				inLocalGroup := a.Assume()
				automorphism := a.Have(
					"h is an automorphism of the completion at W over the lifted base",
					"h ∈ field_automorphisms(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier)",
					By(
						inLocalGroup,
						local_field_extension.AdicGroupDef.At(F, E, P, W),
						field_automorphism.GaloisGroupCarrier.At(upper, base, top)),
				)
				a.Show(
					"An automorphism over a subfield is linear over it",
					By(
						baseSubfield,
						wholeSubfield,
						baseInside,
						automorphism,
						regularCarrier,
						module_record.RestrictModuleCarrier.At(regular),
						field_automorphism.AutomorphismLinear.Read(model[0]).At(base, top, h)),
				)
			}),
		)
		agreeOnBasis := a.Have(
			"p and q agree on the embedded basis",
			"∀x:complex. x ∈ «imageBasis» ⇒ permutation_map(p, x) = permutation_map(q, x)",
			Derive(func(a *Argument) {
				a.FixAs[Complex]("x")
				i, embedded := a.UnpackAs[Nat](a.Assume(), "i")
				a.Show(
					"The basis vector lies in E",
					By(embedded, basisVectorsInField.At(i), agree.At(a.TermAs[Complex]("b(i)"))),
				)
			}),
		)
		basisInside := a.Have(
			"The embedded basis lies in the completion at W",
			"«imageBasis» ⊆ «regular».carrier",
			Unfold(set_basic.SubsetDef),
			Derive(func(a *Argument) {
				a.FixAs[Complex]("x")
				i, embedded := a.UnpackAs[Nat](a.Assume(), "i")
				a.Show(
					"E maps into its completion",
					By(
						embedded,
						regularCarrier,
						basisVectorsInField.At(i),
						At(ring_homomorphism.MapIn.Read(model[2]), a.TermAs[Complex]("b(i)"))),
				)
			}),
		)
		actsIdentically := a.Have(
			"So p and q agree on the completion at W, which the embedded basis spans",
			"∀y:complex. y ∈ adic_field(E, W).carrier ⇒ permutation_map(p, y) = permutation_map(q, y)",
			Derive(func(a *Argument) {
				y := a.FixAs[Complex]("y")
				yLocal := a.Assume()
				a.Show(
					"Linear maps that agree on a spanning set agree",
					By(
						yLocal,
						pLocal,
						qLocal,
						linear.At(p),
						linear.At(q),
						basisInside,
						agreeOnBasis,
						extension,
						prime,
						above,
						globalBasis,
						completion_product.GlobalBasisSpansCompletion.At(F, E, P, W, b),
						linear_independence.HomAgreeOnSpan.At(
							scalars,
							regular,
							regular,
							a.TermAs[Fun[Complex, Complex]]("permutation_map(p)"),
							a.TermAs[Fun[Complex, Complex]]("permutation_map(q)"),
							basisSet,
							y)),
				)
			}),
		)
		a.Show(
			"Automorphisms of the completion over the lifted base that agree on it are equal",
			By(
				pLocal,
				qLocal,
				actsIdentically,
				local_field_extension.AdicGroupDef.At(F, E, P, W),
				field_automorphism.GaloisGroupCarrier.At(upper, base, top),
				field_automorphism.FieldAutomorphismsAsRingAutomorphisms.Read(model[0]).At(base)),
		)
	}),
})}

// DecompositionAction identifies the decomposition group with the Galois
// group of the completion. The identification carries inertia and Frobenius
// to their actions on the residue field.
var DecompositionAction = decompositionActionThm{family.Add(registry.ProofEntry{
	Name: "DecompositionAction",
	Key:  "prop_bb4537cd793025fb",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"galois_over(E, F.carrier, E.carrier)",
		},
		Conclusion: "(∃f:(permutation(complex) → permutation(complex)). " +
			"    group_isomorphism(restrict_group(nf_relative_group(F, E), nf_stabilizer(F, E, W)), " +
			"        adic_group(F, E, P, W), " +
			"        f) ∧ " +
			"    (∀g:permutation(complex). ∀x:complex. " +
			"        g ∈ nf_stabilizer(F, E, W) ∧ x ∈ E.carrier ⇒ " +
			"        permutation_map(f(g), adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x)))) ∧ " +
			"(∀g h:permutation(complex). " +
			"    g ∈ nf_stabilizer(F, E, W) ∧ " +
			"    h ∈ adic_group(F, E, P, W).carrier ∧ " +
			"    (∀x:complex. " +
			"        x ∈ E.carrier ⇒ " +
			"        permutation_map(h, adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x))) ⇒ " +
			"    (g ∈ nf_inertia(F, E, W) ⇔ " +
			"        ∀y:complex. " +
			"            y ∈ adic_ideal(E, W, 0) ⇒ " +
			"            adic_field(E, W).sub(permutation_map(h, y), y) ∈ adic_ideal(E, W, 1)) ∧ " +
			"    (nf_frobenius(F, E, P, W, g) ⇔ " +
			"        ∀y:complex. " +
			"            y ∈ adic_ideal(E, W, 0) ⇒ " +
			"            adic_field(E, W).sub(permutation_map(h, y), " +
			"                monoid_pow(adic_field(E, W).mul, " +
			"                    adic_field(E, W).one, " +
			"                    y, " +
			"                    number_ideal_norm(field_ring(F), P))) ∈ " +
			"            adic_ideal(E, W, 1)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The local group is a group of permutations composed as maps, with at
			// most e·f elements, the degree of the completion at W over the lift.
			localGroupOrderBound := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
				Hypotheses: []string{
					"nf_extension(F, E)",
					"nf_prime(F, P)",
					"W ∈ nf_fibre(F, E, P)",
				},
				Conclusion: "group_on(«Glocal») ∧ " +
					"«Glocal».mul = permutation_compose ∧ " +
					"finite(«Glocal».carrier) ∧ " +
					"card(«Glocal».carrier) ≤ «ef»",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W *Expr[Set[Complex]],
					extension, prime, above Fact,
				) {
					lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
					upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
					lift := a.TermAs[Fun[Complex, Complex]]("«lift»")
					base := a.TermAs[Set[Complex]]("«baseField»")
					top := a.TermAs[Set[Complex]]("adic_field(E, W).carrier")
					localDegree := a.Have(
						"The lift makes the completion at W an extension of degree e·f of the completion at P",
						"trace_base_map(adic_field(F, P), adic_field(E, W), «lift») ∧ "+
							"extension_degree(adic_field(E, W), «baseField», adic_field(E, W).carrier) = «ef»",
						By(extension, prime, above, local_field_extension.CompletionDegree.At(F, E, P, W)),
					)
					finiteCompletedExtension := a.Have(
						"Both completions are fields, the lift is a ring homomorphism, and the extension is finite",
						"field_on(adic_field(F, P)) ∧ "+
							"field_on(adic_field(E, W)) ∧ "+
							"ring_homomorphism(field_ring(adic_field(F, P)), field_ring(adic_field(E, W)), «lift») ∧ "+
							"finite_extension(adic_field(E, W), «baseField», adic_field(E, W).carrier)",
						By(
							localDegree,
							separable_trace_norm.TraceBaseMapDef.At(lower, upper, lift),
							local_field_extension.AdicBaseDef.At(F, E, P, W)),
					)
					localGroup := a.Have(
						"The automorphisms of the completion at W over the lifted base form a group",
						"group_on(«Glocal»)",
						By(
							finiteCompletedExtension,
							local_field_extension.AdicGroupDef.At(F, E, P, W),
							field_automorphism.GaloisGroupOn.At(upper, base, top)),
					)
					permutationComposition := a.Have(
						"The local group composes permutations",
						"«Glocal».mul = permutation_compose",
						Simp(Fwd(local_field_extension.AdicGroupDef)),
						Basic(),
					)
					fullCarrierSubfield := a.Have(
						"The completion at W is a subfield of itself",
						"subfield(adic_field(E, W), adic_field(E, W).carrier)",
						By(finiteCompletedExtension, field.CarrierSubfield.At(upper)),
					)
					baseSubfield := a.Have(
						"The image of the lift is a subfield of the completion at W",
						"subfield(adic_field(E, W), «baseField»)",
						By(
							finiteCompletedExtension,
							ring_homomorphism.ImageSubfield.At(lower, upper, lift),
							local_field_extension.AdicBaseDef.At(F, E, P, W)),
					)
					baseInCompletion := a.Have(
						"So the lifted base lies in the completion at W",
						"«baseField» ⊆ adic_field(E, W).carrier",
						By(baseSubfield, field.SubfieldSubset.At(upper, base)),
					)
					automorphismBound := a.Have(
						"A finite extension has at most as many automorphisms as its degree",
						"finite(field_automorphisms(adic_field(E, W), «baseField», adic_field(E, W).carrier)) ∧ "+
							"card(field_automorphisms(adic_field(E, W), «baseField», adic_field(E, W).carrier)) ≤ "+
							"extension_degree(adic_field(E, W), «baseField», adic_field(E, W).carrier)",
						By(
							finiteCompletedExtension,
							baseSubfield,
							fullCarrierSubfield,
							baseInCompletion,
							field_automorphism.AutomorphismsBound.At(upper, base, top)),
					)
					a.Show(
						"So the local group has at most e·f elements",
						By(
							localGroup,
							permutationComposition,
							automorphismBound,
							localDegree,
							local_field_extension.AdicGroupDef.At(F, E, P, W),
							field_automorphism.GaloisGroupCarrier.At(upper, base, top)),
					)
				})
			// Two automorphisms of E over F that agree after the embedding into the
			// completion at W are equal, the embedding being injective.
			globalActionFaithful := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀W:set(complex). ∀p q:permutation(complex).",
				Hypotheses: []string{
					"nf_host(E)",
					"nf_prime(E, W)",
					"p ∈ field_automorphisms(E, F.carrier, E.carrier)",
					"q ∈ field_automorphisms(E, F.carrier, E.carrier)",
					"∀x:complex. " +
						"    x ∈ E.carrier ⇒ adic_map(E, W, permutation_map(p, x)) = adic_map(E, W, permutation_map(q, x))",
				},
				Conclusion: "p = q",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					W *Expr[Set[Complex]],
					p, q *Expr[Permutation[Complex]],
					host, prime, pOverF, qOverF, embeddedAgree Fact,
				) {
					base := a.TermAs[Set[Complex]]("F.carrier")
					global := a.TermAs[Set[Complex]]("E.carrier")
					embed := a.TermAs[Fun[Complex, Complex]]("adic_map(E, W)")
					model := local_field_extension.ChosenModelParts(a, host, prime, E, W)
					globalField := a.Have(
						"E is a field",
						"field_on(E)",
						By(host, prime, local_fields.AdicNumberFieldValuation.At(E, W)),
					)
					embeddingInjective := a.Have(
						"The embedding of E into its completion is injective, as a homomorphism of fields",
						"injective_on(E.carrier, adic_map(E, W))",
						By(
							globalField,
							model[0],
							model[2],
							ring_homomorphism.FieldHomomorphismInjective.At(
								E, a.TermAs[FieldOps[Complex]]("adic_field(E, W)"), embed)),
					)
					globalActionsAgree := a.Have(
						"The automorphisms p and q agree on E",
						"∀x:complex. x ∈ E.carrier ⇒ permutation_map(p, x) = permutation_map(q, x)",
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("x")
							xIn := b.Assume()
							pImage := b.Have(
								"The automorphism p maps x into E",
								"permutation_map(p, x) ∈ E.carrier",
								By(xIn, pOverF, field_automorphism.AutomorphismMapsInto.At(E, base, global, p, x)),
							)
							qImage := b.Have(
								"The automorphism q maps x into E",
								"permutation_map(q, x) ∈ E.carrier",
								By(xIn, qOverF, field_automorphism.AutomorphismMapsInto.At(E, base, global, q, x)),
							)
							b.Show(
								"The images of x under p and q have equal images in the completion, which is injective on E",
								By(
									embeddingInjective,
									pImage,
									qImage,
									xIn,
									embeddedAgree.At(x),
									functions.InjectiveOnDef.At(global, embed)),
							)
						}),
					)
					a.Show(
						"Automorphisms of E over F that agree on E are equal",
						By(
							pOverF,
							qOverF,
							globalActionsAgree,
							field_automorphism.FieldAutomorphismsAsRingAutomorphisms.Read(globalField).At(base)),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W *Expr[Set[Complex]],
					extension, prime, above, galois Fact,
				) {
					a.Do(
						SplitConj(
							Case(
								"Compatible extensions identify the decomposition group with the local Galois group",
								Derive(func(a *Argument) {
									extensions := a.Have(
										"Each element of the decomposition group extends to an "+
											"element of the local group compatible with the embedding of E",
										Statement{
											Binders: "∀g:permutation(complex).",
											Hypotheses: []string{
												"g ∈ nf_stabilizer(F, E, W)",
											},
											Conclusion: "∃h:permutation(complex). " +
												"    h ∈ «Glocal».carrier ∧ " +
												"    (∀x:complex. " +
												"        x ∈ E.carrier ⇒ " +
												"        permutation_map(h, adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x)))",
										},
										Derive(func(a *Argument) {
											g := a.FixAs[Permutation[Complex]]("g")
											inStabilizer := a.Assume()
											a.Show(
												"An automorphism of E stabilizing W extends to the completion at W",
												By(extension, prime, above, inStabilizer, AdicStabilizerExtension.At(F, E, P, W, g)),
											)
										}),
									)
									f, chosen := a.ObtainAs[Fun[Permutation[Complex], Permutation[Complex]]](
										"Choose such an extension f(g) for every g",
										"∃f:(permutation(complex) → permutation(complex)). "+
											"    (∀g:permutation(complex). g ∈ nf_stabilizer(F, E, W) ⇒ f(g) ∈ «Glocal».carrier) ∧ "+
											"    (∀g:permutation(complex). ∀x:complex. "+
											"        g ∈ nf_stabilizer(F, E, W) ∧ x ∈ E.carrier ⇒ "+
											"        permutation_map(f(g), adic_map(E, W, x)) = adic_map(E, W, permutation_map(g, x)))",
										By(extensions),
									)
									choice := a.Conjuncts(
										chosen,
										"Each chosen extension lies in the local group",
										"Each chosen extension is compatible with the embedding of E")
									localImages, compatibility := choice[0], choice[1]
									global := a.TermAs[group.GroupOps[Permutation[Complex]]]("«Gglobal»")
									local := a.TermAs[group.GroupOps[Permutation[Complex]]]("«Glocal»")
									stabilizer := a.TermAs[Set[Permutation[Complex]]]("nf_stabilizer(F, E, W)")
									localCarrier := a.TermAs[Set[Permutation[Complex]]]("«Glocal».carrier")
									image := a.TermAs[Set[Permutation[Complex]]]("image(f, nf_stabilizer(F, E, W))")
									decompositionGroup := a.Have(
										"The decomposition group is a subgroup of the relative group, composing permutations",
										"subgroup(nf_relative_group(F, E), nf_stabilizer(F, E, W)) ∧ "+
											"group_on(«Gglobal») ∧ "+
											"«Gglobal».carrier = nf_stabilizer(F, E, W) ∧ "+
											"«Gglobal».mul = permutation_compose",
										By(
											extension,
											galois,
											completion_product.GlobalExtensionBasis.At(F, E),
											galois_primes.RelativeGaloisGroup.At(F, E),
											galois_primes.DecompositionSubgroup.At(F, E, W)),
									)
									localGroup := a.Have(
										"The local group composes permutations and has at most e·f elements",
										"group_on(«Glocal») ∧ "+
											"«Glocal».mul = permutation_compose ∧ "+
											"finite(«Glocal».carrier) ∧ "+
											"card(«Glocal».carrier) ≤ «ef»",
										By(extension, prime, above, At(localGroupOrderBound, F, E, P, W)),
									)
									globalAutomorphisms := a.Have(
										"Each element of the decomposition group is an automorphism of E over F",
										Statement{
											Binders: "∀p:permutation(complex).",
											Hypotheses: []string{
												"p ∈ nf_stabilizer(F, E, W)",
											},
											Conclusion: "p ∈ field_automorphisms(E, F.carrier, E.carrier)",
										},
										Derive(func(a *Argument) {
											a.FixAs[Permutation[Complex]]("p")
											inStabilizer := a.Assume()
											a.Show(
												"The decomposition group lies in the relative group",
												BySets(Normalized, inStabilizer, number_field_places.NfStabilizerDef.At(F, E, W)),
											)
										}),
									)
									homomorphism := a.Have(
										"The chosen extensions form a homomorphism, the compatible extension of a product being unique",
										"group_homomorphism(«Gglobal», «Glocal», f)",
										Derive(func(a *Argument) {
											preservesProducts := a.Have(
												"The extension of a product is the product of the extensions",
												Statement{
													Binders: "∀p q:permutation(complex).",
													Hypotheses: []string{
														"p ∈ nf_stabilizer(F, E, W)",
														"q ∈ nf_stabilizer(F, E, W)",
													},
													Conclusion: "f(p * q) = f(p) * f(q)",
												},
												Derive(func(a *Argument) {
													p := a.FixAs[Permutation[Complex]]("p")
													q := a.FixAs[Permutation[Complex]]("q")
													inStabilizer := a.Assume()
													product := a.TermAs[Permutation[Complex]]("p * q")
													fp := a.TermAs[Permutation[Complex]]("f(p)")
													fq := a.TermAs[Permutation[Complex]]("f(q)")
													productInStabilizer := a.Have(
														"The product p * q lies in the decomposition group",
														"p * q ∈ nf_stabilizer(F, E, W)",
														By(inStabilizer, decompositionGroup, group.MulIn.At(global, p, q)),
													)
													extensionOfProduct := a.Have(
														"Its extension lies in the local group",
														"f(p * q) ∈ «Glocal».carrier",
														By(productInStabilizer, localImages.At(product)),
													)
													productOfExtensions := a.Have(
														"So does the product of the extensions of p and q",
														"f(p) * f(q) ∈ «Glocal».carrier",
														By(inStabilizer, localImages.At(p), localImages.At(q), localGroup, group.MulIn.At(local, fp, fq)),
													)
													bothCompatible := a.Have(
														"Both agree on the image of E, where each acts as p * q",
														Statement{
															Binders: "∀x:complex.",
															Hypotheses: []string{
																"x ∈ E.carrier",
															},
															Conclusion: "permutation_map(f(p * q), adic_map(E, W, x)) = " +
																"permutation_map(f(p) * f(q), adic_map(E, W, x))",
														},
														Derive(func(a *Argument) {
															x := a.FixAs[Complex]("x")
															xIn := a.Assume()
															qImage := a.Have(
																"The automorphism q maps x into E",
																"permutation_map(q, x) ∈ E.carrier",
																By(
																	xIn,
																	inStabilizer,
																	globalAutomorphisms.At(q),
																	field_automorphism.AutomorphismMapsInto.At(
																		E,
																		a.TermAs[Set[Complex]]("F.carrier"),
																		a.TermAs[Set[Complex]]("E.carrier"),
																		q,
																		x)),
															)
															productActs := a.Have(
																"The extension of p * q acts on the image of x as p * q acts on x",
																"permutation_map(f(p * q), adic_map(E, W, x)) = "+
																	"adic_map(E, W, permutation_map(p, permutation_map(q, x)))",
																By(productInStabilizer, xIn, compatibility.At(product, x), symmetric_group.MapCompose.At(p, q, x)),
															)
															extensionsAct := a.Have(
																"The product of the extensions acts on it in the same way, one factor after the other",
																"permutation_map(f(p) * f(q), adic_map(E, W, x)) = "+
																	"adic_map(E, W, permutation_map(p, permutation_map(q, x)))",
																By(
																	inStabilizer,
																	xIn,
																	qImage,
																	compatibility.At(q, x),
																	compatibility.At(p, a.TermAs[Complex]("permutation_map(q, x)")),
																	symmetric_group.MapCompose.At(fp, fq, a.TermAs[Complex]("adic_map(E, W, x)"))),
															)
															a.Show(
																"Both local permutations induce the same composed global action",
																By(productActs, extensionsAct),
															)
														}),
													)
													a.Show(
														"Elements of the local group that agree on the image of E are equal",
														By(
															extension,
															prime,
															above,
															extensionOfProduct,
															productOfExtensions,
															bothCompatible,
															AdicExtensionUnique.At(
																F,
																E,
																P,
																W,
																a.TermAs[Permutation[Complex]]("f(p * q)"),
																a.TermAs[Permutation[Complex]]("f(p) * f(q)"))),
													)
												}),
											)
											a.Show(
												"A map into the local group preserving products is a homomorphism",
												By(
													decompositionGroup,
													localGroup,
													localImages,
													preservesProducts,
													group_homomorphism.GroupHomomorphism.At(global, local, f)),
											)
										}),
									)
									injective := a.Have(
										"The homomorphism is injective, the decomposition group acting faithfully on E",
										"injective_on(nf_stabilizer(F, E, W), f)",
										Simp(Fwd(functions.InjectiveOnDef)),
										Derive(func(a *Argument) {
											p := a.FixAs[Permutation[Complex]]("p")
											q := a.FixAs[Permutation[Complex]]("q")
											sameExtension := a.Assume()
											hosts := local_field_extension.ExtensionHosts(a, extension, above)
											sameEmbeddedActions := a.Have(
												"Equal extensions make p and q agree on E after the embedding",
												Statement{
													Binders: "∀u:complex.",
													Hypotheses: []string{
														"u ∈ E.carrier",
													},
													Conclusion: "adic_map(E, W, permutation_map(p, u)) = adic_map(E, W, permutation_map(q, u))",
												},
												Derive(func(a *Argument) {
													u := a.FixAs[Complex]("u")
													uIn := a.Assume()
													a.Show(
														"Both sides are the common extension applied to the image of u",
														By(uIn, sameExtension, compatibility.At(p, u), compatibility.At(q, u)),
													)
												}),
											)
											a.Show(
												"Automorphisms of E that agree after the embedding are equal",
												By(
													hosts[1],
													hosts[3],
													sameExtension,
													globalAutomorphisms.At(p),
													globalAutomorphisms.At(q),
													sameEmbeddedActions,
													At(globalActionFaithful, F, E, W, p, q)),
											)
										}),
									)
									onto := a.Have(
										"The homomorphism is onto, its image having e·f elements and the local group at most that many",
										"image(f, nf_stabilizer(F, E, W)) = «Glocal».carrier",
										Derive(func(a *Argument) {
											decompositionOrder := a.Have(
												"The decomposition group has e·f elements",
												"card(nf_stabilizer(F, E, W)) = «ef»",
												By(extension, prime, above, galois, galois_primes.GaloisPrimeAction.At(F, E, P, W)),
											)
											imageInLocalGroup := a.Have(
												"The image lies in the local group",
												"image(f, nf_stabilizer(F, E, W)) ⊆ «Glocal».carrier",
												By(localImages, set_image.ImageSubsetIff.At(f, stabilizer, localCarrier)),
											)
											finiteImage := a.Have(
												"So the image is finite",
												"finite(image(f, nf_stabilizer(F, E, W)))",
												By(imageInLocalGroup, localGroup, finite_set.FiniteSubset.At(image, localCarrier)),
											)
											finiteStabilizer := a.Have(
												"And so is the decomposition group, f being injective",
												"finite(nf_stabilizer(F, E, W))",
												By(injective, finiteImage, finite_set.FiniteImageInjEq.At(f, stabilizer)),
											)
											imageOrder := a.Have(
												"The image has as many elements as the decomposition group, e·f",
												"card(image(f, nf_stabilizer(F, E, W))) = «ef»",
												By(decompositionOrder, finiteStabilizer, injective, cardinality.CardImageInj.At(f, stabilizer)),
											)
											a.Show(
												"A subset of a finite set with at least as many elements is the whole set",
												By(imageInLocalGroup, localGroup, imageOrder, cardinality.CardSubsetLe.At(image, localCarrier)),
											)
										}),
									)
									a.Take(f)
									a.Show(
										"So f is a bijective homomorphism, compatible with the embedding of E",
										By(
											decompositionGroup,
											homomorphism,
											injective,
											onto,
											compatibility,
											group_homomorphism.GroupIsomorphismDef.At(global, local, f)),
									)
								}),
							),
							Case(
								"Inertia and Frobenius compare through the compatible actions",
								Derive(func(a *Argument) {
									g := a.FixAs[Permutation[Complex]]("g")
									h := a.FixAs[Permutation[Complex]]("h")
									compatibleActions := a.Assume()
									a.Show(
										"Inertia and Frobenius are each read off the residue field of the completion at W",
										By(
											compatibleActions,
											extension,
											prime,
											above,
											AdicInertiaComparison.At(F, E, P, W, g, h),
											AdicFrobeniusComparison.At(F, E, P, W, g, h)),
									)
								}),
							),
						),
					)
				})
		}),
})}
