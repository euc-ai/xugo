// completion_lift.go — the completion of F at P inside the completion of E
// at a prime W of E above P. The order of an element of F at W is e(W/P)
// times its order at P, so a sequence of F converging at P has images
// converging at W; sending each point of the completion at P to that limit
// is a ring homomorphism extending F → E and multiplying orders by e(W/P),
// and the chosen lift is such a map.

package local_field_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// ChosenModelParts reads the chosen completion of K at P as the six conditions of
// an adic model.
func ChosenModelParts(
	a *Argument,
	host, prime Fact,
	K *Expr[FieldOps[Complex]],
	P *Expr[Set[Complex]],
) []Fact {
	return a.Conjuncts(
		a.Unfolded(
			GroupPremises(host, prime, local_fields.AdicModelChosen.At(K, P)), local_fields.AdicModelDef),
		"the completion is a field",
		"its order is a valuation",
		"K maps into it by a ring homomorphism",
		"the map keeps the order of K",
		"K is dense in it",
		"it is complete")
}

// ExtensionHosts reads an extension F ⊆ E of number fields in ℂ with a
// prime W of E above P as its four facts: F and E are number fields in ℂ,
// F lies in E, and W is a nonzero prime of E.
func ExtensionHosts(a *Argument, extension, above Fact) []Fact {
	return a.Conjuncts(
		a.Have(
			"F and E are number fields in ℂ, F inside E, and W a nonzero prime of E",
			"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier ∧ nf_prime(E, W)",
			BySets(extension, above, number_field_places.NfExtensionDef, number_field_places.NfFibreDef)),
		"F is a number field in ℂ",
		"E is a number field in ℂ",
		"F lies in E",
		"W is a nonzero prime of E")
}

// chosenLift reads the chosen lift of the completion of F at P into the completion of E at W,
// for an extension F ⊆ E of number fields in ℂ and a prime W of E above P, as its three
// properties: it is a ring homomorphism, it extends F → E, and it multiplies orders by e(W/P).
func chosenLift(a *Argument, extension, prime, above Fact) []Fact {
	return a.Conjuncts(
		GroupPremises(
			extension,
			prime,
			above,
			AdicLiftChosen.At(
				a.TermAs[FieldOps[Complex]]("F"),
				a.TermAs[FieldOps[Complex]]("E"),
				a.TermAs[Set[Complex]]("P"),
				a.TermAs[Set[Complex]]("W"))),
		"the lift is a ring homomorphism",
		"it extends F → E",
		"it multiplies orders by e")
}

// residueBasisParts reads that u₀, …, u_{f−1} lift a basis of the residue field at W over the
// one at P as its three conditions: the uᵢ lie in 𝒪_W, every element of 𝒪_W is a combination
// of them modulo 𝔪_W, and such a combination lies in 𝔪_W only with coefficients in 𝔪_P.
func residueBasisParts(a *Argument, residueBasis Fact) []Fact {
	return a.Conjuncts(
		a.Unfolded(residueBasis, AdicResidueBasisDef),
		"the uᵢ lie in 𝒪_W",
		"every element of 𝒪_W is a combination of them modulo 𝔪_W",
		"such a combination lies in 𝔪_W only with coefficients in 𝔪_P")
}

// RelativeRamificationPositive — the relative ramification index of a prime
// W of E above P is positive: e(W) = e(P)·e(W/P), and e(W) is positive.
var RelativeRamificationPositive = relativeRamificationPositiveThm{family.Add(registry.ProofEntry{
	Name: "RelativeRamificationPositive",
	Key:  "prop_7c8fe91eecce1704",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "0 < nf_rel_e(F, E, P, W)",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			extension, prime, above Fact,
		) {
			upper := a.Have(
				"E is a number field in ℂ, and W a nonzero prime of it",
				"nf_host(E) ∧ nf_prime(E, W)",
				BySets(extension, above, number_field_places.NfExtensionDef, number_field_places.NfFibreDef))
			basis, integral := a.UnpackAs[Fun[Nat, Complex]](
				GroupPremises(upper, number_field_places.HostIntegralBasis.At(E)), "b")
			absolute := a.Have(
				"e(W) is positive, as for every prime of E",
				"0 < nf_e(E, W)",
				By(upper, integral, number_field_places.Places.At(E, basis)))
			a.Show(
				"e(W) = e(P)·e(W/P), so e(W/P) is not zero",
				ByArith(absolute, extension, prime, above, relative_primes.RelativePrimeSplitting.At(F, E, P, W)))
		}),
})}

// AdicMapIdeal — an element x of K maps into the n-th ideal of the
// completion at P exactly when x is zero or of order at least n at P: the
// embedding is one-to-one and keeps the order.
var AdicMapIdeal = adicMapIdealThm{family.Add(registry.ProofEntry{
	Name: "AdicMapIdeal",
	Key:  "prop_cda04e73d82049af",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x:complex. ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ K.carrier",
		},
		Conclusion: "adic_map(K, P, x) ∈ adic_ideal(K, P, n) ⇔ x = K.zero ∨ &n ≤ nf_order(K, P, x)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x *Expr[Complex],
			n *Expr[Nat],
			host, prime, xIn Fact,
		) {
			model := ChosenModelParts(a, host, prime, K, P)
			fieldK := a.Have(
				"K is a field",
				"field_on(K)",
				By(host, prime, local_fields.AdicNumberFieldValuation.At(K, P)))
			image := a.Have(
				"the image of x lies in the completion, and is zero exactly when x is",
				"adic_map(K, P, x) ∈ adic_field(K, P).carrier ∧ "+
					"(x = K.zero ⇔ adic_map(K, P, x) = adic_field(K, P).zero)",
				By(
					fieldK,
					model[0],
					xIn,
					At(ring_homomorphism.MapIn.Read(model[2]), x),
					At(ring_homomorphism.ZeroIffImageZero.Read(model[2]), x),
					ring_homomorphism.FieldHomomorphismInjective,
					field.FieldRingDef))
			a.Cases(a.TermAs[Bool]("x = K.zero"))
			a.When(
				"x is zero, and so is its image",
				func(b *Argument, zero Fact) {
					b.Show(
						"both sides hold",
						Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
						By(zero, image))
				})
			a.Otherwise(
				"x is not zero, and its image has the order of x",
				func(b *Argument, nonzero Fact) {
					b.Show(
						"both sides compare n with the order of x",
						Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
						By(nonzero, image, model[3].At(x), xIn))
				})
		}),
})}

// AdicMapOrder — a nonzero element x of K has a nonzero image in the
// completion at P, of the order of x: the embedding is one-to-one and keeps
// the order.
var AdicMapOrder = adicMapOrderThm{family.Add(registry.ProofEntry{
	Name: "AdicMapOrder",
	Key:  "prop_6058c6a83e0a85e8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ K.carrier",
			"x ≠ K.zero",
		},
		Conclusion: "adic_map(K, P, x) ≠ adic_field(K, P).zero ∧ " +
			"adic_order(K, P, adic_map(K, P, x)) = nf_order(K, P, x)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x *Expr[Complex],
			host, prime, xIn, nonzero Fact,
		) {
			model := ChosenModelParts(a, host, prime, K, P)
			fieldK := a.Have(
				"K is a field",
				"field_on(K)",
				By(host, prime, local_fields.AdicNumberFieldValuation.At(K, P)))
			a.Show(
				"the embedding of a field is one-to-one, and it keeps the order",
				By(
					fieldK,
					model[0],
					xIn,
					nonzero,
					model[3].At(x),
					At(ring_homomorphism.ZeroIffImageZero.Read(model[2]), x),
					ring_homomorphism.FieldHomomorphismInjective,
					field.FieldRingDef))
		}),
})}

// AdicLiftBall — for a prime W of E above P, an element x of F whose image in
// the completion at P lies in the n-th ideal has its image in the
// completion at W in the n-th ideal: the order of x at W is e(W/P) ≥ 1
// times its order at P.
var AdicLiftBall = adicLiftBallThm{family.Add(registry.ProofEntry{
	Name: "AdicLiftBall",
	Key:  "prop_cc495897222dea69",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex. ∀n:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ F.carrier",
			"adic_map(F, P, x) ∈ adic_ideal(F, P, n)",
		},
		Conclusion: "adic_map(E, W, x) ∈ adic_ideal(E, W, n)",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			x *Expr[Complex],
			n *Expr[Nat],
			extension, prime, above, xIn, small Fact,
		) {
			hosts := ExtensionHosts(a, extension, above)
			xInE := a.Have(
				"x lies in E",
				"x ∈ E.carrier",
				BySets(hosts[2], xIn))
			atP := a.Have(
				"x is zero or of order at least n at P",
				"x = F.zero ∨ &n ≤ nf_order(F, P, x)",
				By(hosts[0], prime, xIn, small, AdicMapIdeal.At(F, P, x, n)))
			zeros := a.Have(
				"both fields have the zero of ℂ",
				"F.zero = &0 ∧ E.zero = &0",
				By(
					hosts[0],
					hosts[1],
					number_field_places.HostOperations.At(F),
					number_field_places.HostOperations.At(E)))
			ramification := a.Have(
				"e(W/P) is positive",
				"0 < nf_rel_e(F, E, P, W)",
				By(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
			atW := a.Have(
				"x is zero or of order at least n at W",
				"x = E.zero ∨ &n ≤ nf_order(E, W, x)",
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("x = &0"))
					b.When(
						"x is zero",
						func(c *Argument, zero Fact) {
							c.Show(
								"in F and in E alike",
								By(Normalized, zero, zeros))
						})
					b.Otherwise(
						"x is not zero",
						func(c *Argument, nonzero Fact) {
							relative := c.Have(
								"its order at W is e(W/P) times its order at P",
								"nf_order(E, W, x) = &nf_rel_e(F, E, P, W) * nf_order(F, P, x)",
								By(nonzero, extension, prime, above, xIn, relative_primes.RelativePrimeSplitting.At(F, E, P, W)))
							bound := c.Have(
								"its order at P is at least n",
								"&n ≤ nf_order(F, P, x)",
								By(Normalized, nonzero, zeros, atP))
							c.Show(
								"n ≤ v_P(x) ≤ e(W/P)·v_P(x), as e(W/P) ≥ 1 and v_P(x) ≥ 0",
								ByArith(
									relative,
									bound,
									ramification,
									int_ring.LessEqMul.At(
										c.TermAs[Int]("int_of_num(nf_rel_e(F, E, P, W)) - int_of_num(1)"),
										c.TermAs[Int]("nf_order(F, P, x)"))))
						})
				}))
			a.Show(
				"so its image at W lies in the n-th ideal",
				By(hosts[1], hosts[3], xInE, atW, AdicMapIdeal.At(E, W, x, n)))
		}),
})}

// AdicLiftBallDifference — the same for differences: when the images of x
// and y in the completion at P differ by an element of the n-th ideal, so
// do their images in the completion at W, both being the images of x − y,
// which F and E compute alike.
var AdicLiftBallDifference = adicLiftBallDifferenceThm{family.Add(registry.ProofEntry{
	Name: "AdicLiftBallDifference",
	Key:  "prop_b2eaf55041f37e6a",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x y:complex. ∀n:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ F.carrier",
			"y ∈ F.carrier",
			"adic_field(F, P).sub(adic_map(F, P, x), adic_map(F, P, y)) ∈ adic_ideal(F, P, n)",
		},
		Conclusion: "adic_field(E, W).sub(adic_map(E, W, x), adic_map(E, W, y)) ∈ adic_ideal(E, W, n)",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			x, y *Expr[Complex],
			n *Expr[Nat],
			extension, prime, above, xIn, yIn, small Fact,
		) {
			hosts := ExtensionHosts(a, extension, above)
			modelP := ChosenModelParts(a, hosts[0], prime, F, P)
			modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
			inE := a.Have(
				"x and y lie in E",
				"x ∈ E.carrier ∧ y ∈ E.carrier",
				BySets(hosts[2], xIn, yIn))
			fieldF := a.Have(
				"F is a field",
				"field_on(F)",
				By(hosts[0], prime, local_fields.AdicNumberFieldValuation.At(F, P)))
			difference := a.Have(
				"x − y lies in F",
				"F.sub(x, y) ∈ F.carrier",
				By(xIn, yIn, comm_ring.SubIn.Read(field.RingOn.Read(fieldF))))
			atP := a.Have(
				"the image of x − y at P is the difference of the images",
				"adic_map(F, P, F.sub(x, y)) = adic_field(F, P).sub(adic_map(F, P, x), adic_map(F, P, y))",
				By(xIn, yIn, field.FieldRingDef, ring_homomorphism.MapSub.Read(modelP[2])))
			atW := a.Have(
				"so the image of x − y at W lies in the n-th ideal",
				"adic_map(E, W, F.sub(x, y)) ∈ adic_ideal(E, W, n)",
				By(
					extension,
					prime,
					above,
					difference,
					atP,
					small,
					AdicLiftBall.At(F, E, P, W, a.TermAs[Complex]("F.sub(x, y)"), n)))
			restrictions := a.Have(
				"F and E are ℂ's field restricted to their carriers",
				"F = restrict_field(complex_field_ops, F.carrier) ∧ "+
					"E = restrict_field(complex_field_ops, E.carrier)",
				By(hosts[0], hosts[1], number_field_places.NfHostDef))
			sub := a.Have(
				"F and E subtract alike",
				"F.sub = E.sub",
				By(
					restrictions,
					At(
						field.FieldOpsData.Ext,
						F,
						a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, F.carrier)")),
					At(
						field.FieldOpsData.Ext,
						E,
						a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, E.carrier)")),
					field.RestrictFieldDef))
			sameDifference := a.Have(
				"x − y is the same in F and in E",
				"F.sub(x, y) = E.sub(x, y)",
				By(Normalized, sub))
			imageW := a.Have(
				"the image of x − y at W is the difference of the images",
				"adic_map(E, W, E.sub(x, y)) = adic_field(E, W).sub(adic_map(E, W, x), adic_map(E, W, y))",
				By(inE, field.FieldRingDef, At(ring_homomorphism.MapSub.Read(modelW[2]), x, y)))
			a.Show(
				"so that difference lies in the n-th ideal at W",
				By(atW, sameDifference, imageW))
		}),
})}

// AdicLiftLimit — every point y of the completion at P is the limit of a
// sequence x of F whose images in the completion at W converge too: take x
// converging to y at P; its images at P are Cauchy, so its images at W are,
// and the completion at W is complete.
var AdicLiftLimit = adicLiftLimitThm{family.Add(registry.ProofEntry{
	Name: "AdicLiftLimit",
	Key:  "prop_4759e62b16443305",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"y ∈ adic_field(F, P).carrier",
		},
		Conclusion: "∃x:(num → complex). ∃z:complex. " +
			"    (∀i:num. x(i) ∈ F.carrier) ∧ " +
			"    z ∈ adic_field(E, W).carrier ∧ " +
			"    (λi:num. adic_field(F, P).sub(adic_map(F, P, x(i)), y)) ∈ " +
			"    adic_null(adic_field(F, P), adic_order(F, P)) ∧ " +
			"    (λi:num. adic_field(E, W).sub(adic_map(E, W, x(i)), z)) ∈ " +
			"    adic_null(adic_field(E, W), adic_order(E, W))",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			y *Expr[Complex],
			extension, prime, above, yIn Fact,
		) {
			hosts := ExtensionHosts(a, extension, above)
			modelP := ChosenModelParts(a, hosts[0], prime, F, P)
			modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
			vP := a.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
			x, approx := a.ObtainAs[Fun[Nat, Complex]](
				"F approximates y by a sequence x converging to it at P",
				"∃x:(num → complex). "+
					"    (∀i:num. x(i) ∈ F.carrier) ∧ "+
					"    adic_converges(adic_field(F, P), adic_order(F, P), λi:num. adic_map(F, P, x(i)), y)",
				By(hosts[0], prime, yIn, local_fields.AdicSequentiallyDense.At(F, P, y)))
			inF := a.Have(
				"the x(i) lie in F",
				"∀i:num. x(i) ∈ F.carrier",
				By(approx))
			imagesP := a.Have(
				"their images lie in the completion at P",
				"∀i:num. adic_map(F, P, x(i)) ∈ adic_field(F, P).carrier",
				By(inF, field.FieldRingDef, ring_homomorphism.MapIn.Read(modelP[2])))
			inE := a.Have(
				"so do they in E",
				"∀i:num. x(i) ∈ E.carrier",
				BySets(hosts[2], inF))
			imagesW := a.Have(
				"and their images lie in the completion at W",
				"∀i:num. adic_map(E, W, x(i)) ∈ adic_field(E, W).carrier",
				By(inE, field.FieldRingDef, ring_homomorphism.MapIn.Read(modelW[2])))
			atP := a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(F, P, x(i))")
			convergesP := a.Have(
				"the images of the x(i) less y are null at P",
				"(λi:num. adic_field(F, P).sub(adic_map(F, P, x(i)), y)) ∈ "+
					"adic_null(adic_field(F, P), adic_order(F, P))",
				By(approx, imagesP, modelP[1], field_completion.AdicConvergesNull.Read(modelP[0]).At(vP, atP, y)))
			cauchyP := a.Conjuncts(
				a.Unfolded(
					a.Have(
						"so their images at P form a Cauchy sequence",
						"(λi:num. adic_map(F, P, x(i))) ∈ adic_cauchy(adic_field(F, P), adic_order(F, P))",
						By(
							approx,
							imagesP,
							modelP[1],
							field_completion.AdicConvergentCauchy.Read(modelP[0]).At(vP, atP, y))),
					field_completion.AdicCauchyDef),
				"the images lie in the completion at P",
				"the images are eventually within each ball of each other")
			cauchy := a.Have(
				"their images at W form a Cauchy sequence",
				"∀n:num. ∃m:num. ∀i j:num. "+
					"    m ≤ i ∧ m ≤ j ⇒ "+
					"    adic_field(E, W).sub(adic_map(E, W, x(i)), adic_map(E, W, x(j))) ∈ "+
					"    adic_ball(adic_field(E, W), adic_order(E, W), n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					m, nearP := b.UnpackAs[Nat](cauchyP[1].At(n), "m")
					b.Take(m)
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					late := b.Assume()
					b.Show(
						"x(i) − x(j) lies in the n-th ideal at P, so its image does at W",
						By(
							extension,
							prime,
							above,
							inF.At(i),
							inF.At(j),
							late,
							nearP.At(i, j),
							local_fields.AdicIdealDef,
							AdicLiftBallDifference.At(F, E, P, W, b.TermAs[Complex]("x(i)"), b.TermAs[Complex]("x(j)"), n)))
				}))
			images := a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, x(i))")
			z, limit := a.ObtainAs[Complex](
				"the completion at W is complete: the images converge to some z",
				"∃z:complex. adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, x(i)), z)",
				By(imagesW, cauchy, modelW[5].At(images)))
			ends := a.Conjuncts(
				a.Have(
					"z lies in the completion at W, and the images less z are null",
					"z ∈ adic_field(E, W).carrier ∧ "+
						"(λi:num. adic_field(E, W).sub(adic_map(E, W, x(i)), z)) ∈ "+
						"adic_null(adic_field(E, W), adic_order(E, W))",
					By(
						limit,
						modelW[1],
						imagesW,
						field_completion.AdicConvergesNull.Read(modelW[0]).At(
							a.TermAs[Fun[Complex, Int]]("adic_order(E, W)"), images, z))),
				"z lies in the completion at W",
				"the images of the x(i) at W converge to z")
			a.Take(x)
			a.Take(z)
			a.Show(
				"the sequence x and the limit z",
				By(inF, ends[0], convergesP, ends[1]))
		}),
})}

// AdicLiftLimitUnique — two sequences of F converging to one point y of the
// completion at P have images converging to one point at W: their
// differences converge to 0 at P, so their images' differences converge to
// 0 at W, and the second limit is a limit of the first sequence too.
var AdicLiftLimitUnique = adicLiftLimitUniqueThm{family.Add(registry.ProofEntry{
	Name: "AdicLiftLimitUnique",
	Key:  "prop_571cf6715d6bbc0f",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x₁ x₂:(num → complex). ∀y z₁ z₂:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. x₁(i) ∈ F.carrier",
			"∀i:num. x₂(i) ∈ F.carrier",
			"y ∈ adic_field(F, P).carrier",
			"z₁ ∈ adic_field(E, W).carrier",
			"z₂ ∈ adic_field(E, W).carrier",
			"(λi:num. adic_field(F, P).sub(adic_map(F, P, x₁(i)), y)) ∈ " +
				"adic_null(adic_field(F, P), adic_order(F, P))",
			"(λi:num. adic_field(F, P).sub(adic_map(F, P, x₂(i)), y)) ∈ " +
				"adic_null(adic_field(F, P), adic_order(F, P))",
			"(λi:num. adic_field(E, W).sub(adic_map(E, W, x₁(i)), z₁)) ∈ " +
				"adic_null(adic_field(E, W), adic_order(E, W))",
			"(λi:num. adic_field(E, W).sub(adic_map(E, W, x₂(i)), z₂)) ∈ " +
				"adic_null(adic_field(E, W), adic_order(E, W))",
		},
		Conclusion: "z₁ = z₂",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			x1, x2 *Arrow[Nat, Complex],
			y, z1, z2 *Expr[Complex],
			h Fact,
		) {
			parts := a.Conjuncts(
				h,
				"E is an extension of F",
				"P is a nonzero prime of F",
				"W lies over P",
				"x₁ lies in F",
				"x₂ lies in F",
				"y lies in the completion at P",
				"z₁ lies in the completion at W",
				"z₂ lies in the completion at W",
				"the images of x₁ converge to y",
				"the images of x₂ converge to y",
				"the images of x₁ at W converge to z₁",
				"the images of x₂ at W converge to z₂")
			hosts := ExtensionHosts(a, parts[0], parts[2])
			modelP := ChosenModelParts(a, hosts[0], parts[1], F, P)
			modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
			FP := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			vP := a.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
			EW := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			vW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
			inE := a.Have(
				"x₁ and x₂ lie in E",
				"∀i:num. x₁(i) ∈ E.carrier ∧ x₂(i) ∈ E.carrier",
				BySets(hosts[2], parts[3], parts[4]))
			imagesP := a.Have(
				"their images lie in the completion at P",
				"∀i:num. "+
					"    adic_map(F, P, x₁(i)) ∈ adic_field(F, P).carrier ∧ "+
					"    adic_map(F, P, x₂(i)) ∈ adic_field(F, P).carrier",
				By(parts[3], parts[4], field.FieldRingDef, ring_homomorphism.MapIn.Read(modelP[2])))
			imagesW := a.Have(
				"and in the completion at W",
				"∀i:num. "+
					"    adic_map(E, W, x₁(i)) ∈ adic_field(E, W).carrier ∧ "+
					"    adic_map(E, W, x₂(i)) ∈ adic_field(E, W).carrier",
				By(inE, field.FieldRingDef, ring_homomorphism.MapIn.Read(modelW[2])))
			toY1 := field_completion.NullParts(a, parts[8])
			toY2 := field_completion.NullParts(a, parts[9])
			toZ2 := field_completion.NullParts(a, parts[11])
			terms := a.Have(
				"the differences of the images of x₁ at W from z₂ lie in the completion at W",
				"∀i:num. adic_field(E, W).sub(adic_map(E, W, x₁(i)), z₂) ∈ adic_field(E, W).carrier",
				By(imagesW, parts[7], comm_ring.SubIn.Read(field.RingOn.Read(modelW[0]))))
			near := a.Have(
				"past the three moduli at n, they lie in the n-th ball",
				"∀n:num. ∃m:num. ∀i:num. "+
					"    m ≤ i ⇒ "+
					"    adic_field(E, W).sub(adic_map(E, W, x₁(i)), z₂) ∈ "+
					"    adic_ball(adic_field(E, W), adic_order(E, W), n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					_, nearY1 := b.UnpackAs[Nat](toY1[1].At(n), "m₁")
					_, nearY2 := b.UnpackAs[Nat](toY2[1].At(n), "m₂")
					_, nearZ2 := b.UnpackAs[Nat](toZ2[1].At(n), "m₃")
					b.Take(b.TermAs[Nat]("m₁ + m₂ + m₃"))
					i := b.FixAs[Nat]("i")
					late := b.Assume()
					past := b.Have(
						"i is past m₁, m₂ and m₃",
						"m₁ ≤ i ∧ m₂ ≤ i ∧ m₃ ≤ i",
						ByArith(late))
					regroupP := b.Have(
						"x₁(i) − x₂(i) is (x₁(i) − y) − (x₂(i) − y) at P",
						"adic_field(F, P).sub(adic_map(F, P, x₁(i)), adic_map(F, P, x₂(i))) = "+
							"adic_field(F, P).sub(adic_field(F, P).sub(adic_map(F, P, x₁(i)), y), "+
							"    adic_field(F, P).sub(adic_map(F, P, x₂(i)), y))",
						ByArith(modelP[0], imagesP.At(i), parts[5]))
					atP := b.Have(
						"so it lies in the n-th ideal at P",
						"adic_field(F, P).sub(adic_map(F, P, x₁(i)), adic_map(F, P, x₂(i))) ∈ adic_ideal(F, P, n)",
						By(
							regroupP,
							modelP[0],
							modelP[1],
							past,
							nearY1.At(i),
							nearY2.At(i),
							local_fields.AdicIdealDef,
							field_completion.AdicBallClosed.At(
								FP,
								vP,
								n,
								b.TermAs[Complex]("adic_field(F, P).sub(adic_map(F, P, x₁(i)), y)"),
								b.TermAs[Complex]("adic_field(F, P).sub(adic_map(F, P, x₂(i)), y)"))))
					atW := b.Have(
						"and the difference of the images at W in the n-th ball at W",
						"adic_field(E, W).sub(adic_map(E, W, x₁(i)), adic_map(E, W, x₂(i))) ∈ "+
							"adic_ball(adic_field(E, W), adic_order(E, W), n)",
						By(
							parts[0],
							parts[1],
							parts[2],
							parts[3].At(i),
							parts[4].At(i),
							atP,
							local_fields.AdicIdealDef,
							AdicLiftBallDifference.At(F, E, P, W, x1.Apply(i), x2.Apply(i), n)))
					regroupW := b.Have(
						"x₁(i) − z₂ is (x₁(i) − x₂(i)) + (x₂(i) − z₂) at W",
						"adic_field(E, W).sub(adic_map(E, W, x₁(i)), z₂) = "+
							"adic_field(E, W).add(adic_field(E, W).sub(adic_map(E, W, x₁(i)), adic_map(E, W, x₂(i))), "+
							"    adic_field(E, W).sub(adic_map(E, W, x₂(i)), z₂))",
						ByArith(modelW[0], imagesW.At(i), parts[7]))
					b.Show(
						"the ball holds the sum of two of its points",
						By(
							regroupW,
							modelW[0],
							modelW[1],
							past,
							atW,
							nearZ2.At(i),
							field_completion.AdicBallClosed.At(
								EW,
								vW,
								n,
								b.TermAs[Complex]("adic_field(E, W).sub(adic_map(E, W, x₁(i)), adic_map(E, W, x₂(i)))"),
								b.TermAs[Complex]("adic_field(E, W).sub(adic_map(E, W, x₂(i)), z₂)"))))
				}))
			toZ2Also := a.Have(
				"so the images of x₁ at W converge to z₂ as well",
				"(λi:num. adic_field(E, W).sub(adic_map(E, W, x₁(i)), z₂)) ∈ "+
					"adic_null(adic_field(E, W), adic_order(E, W))",
				Simp(Fwd(field_completion.AdicNullDef)),
				By(terms, near))
			a.Show(
				"and a sequence has one limit",
				By(
					modelW[0],
					modelW[1],
					imagesW,
					parts[6],
					parts[7],
					parts[10],
					toZ2Also,
					At(
						field_completion.AdicConvergesNull,
						EW,
						vW,
						a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, x₁(i))"),
						z1),
					At(
						field_completion.AdicConvergesNull,
						EW,
						vW,
						a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, x₁(i))"),
						z2),
					field_completion.AdicLimitUnique.At(
						EW, vW, a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, x₁(i))"), z1, z2)))
		}),
})}

// MappedAdicLimits — sums, differences and products pass to the limit through a ring
// homomorphism u into a field M with a valuation: when the images under u of two sequences a
// and b converge to y and z, the images of their termwise sums, differences and products
// converge to y + z, y − z and yz. u carries each termwise operation to the operation on the
// images, and the limit of a sum, difference or product is the sum, difference or product of
// the limits.
var MappedAdicLimits = mappedAdicLimitsThm{family.Add(registry.ProofEntry{
	Name: "MappedAdicLimits",
	Key:  "prop_e8324c423a3da951",
	Build: family.Theorem(Statement{
		Binders: "∀E M:field_ops(complex). " +
			"∀v:(complex → int). " +
			"∀u:(complex → complex). " +
			"∀a b:(num → complex). " +
			"∀y z:complex.",
		Hypotheses: []string{
			"field_on(M)",
			"valuation_order(field_ring(M), v)",
			"ring_homomorphism(field_ring(E), field_ring(M), u)",
			"∀i:num. a(i) ∈ E.carrier",
			"∀i:num. b(i) ∈ E.carrier",
			"adic_converges(M, v, λi:num. u(a(i)), y)",
			"adic_converges(M, v, λi:num. u(b(i)), z)",
		},
		Conclusion: "adic_converges(M, v, λi:num. u(E.add(a(i), b(i))), M.add(y, z)) ∧ " +
			"adic_converges(M, v, λi:num. u(E.sub(a(i), b(i))), M.sub(y, z)) ∧ " +
			"adic_converges(M, v, λi:num. u(E.mul(a(i), b(i))), M.mul(y, z))",
	},
		func(
			argument *Argument,
			E, M *Expr[FieldOps[Complex]],
			v *Arrow[Complex, Int],
			u *Arrow[Complex, Complex],
			a, b *Arrow[Nat, Complex],
			y, z *Expr[Complex],
			isField, valuation, homomorphism, aIn, bIn, aConverges, bConverges Fact,
		) {
			firstImages := argument.TermAs[Fun[Nat, Complex]]("λi:num. u(a(i))")
			secondImages := argument.TermAs[Fun[Nat, Complex]]("λi:num. u(b(i))")
			firstImageInField := argument.Have(
				"the images of a lie in M",
				"∀i:num. u(a(i)) ∈ M.carrier",
				argument.ForEach(func(i *Expr[Nat]) Action {
					return By(
						At(aIn, i),
						field.FieldRingDef,
						At(ring_homomorphism.MapIn.Read(homomorphism), a.Apply(i)))
				}),
			)
			secondImageInField := argument.Have(
				"and so do the images of b",
				"∀i:num. u(b(i)) ∈ M.carrier",
				argument.ForEach(func(i *Expr[Nat]) Action {
					return By(
						At(bIn, i),
						field.FieldRingDef,
						At(ring_homomorphism.MapIn.Read(homomorphism), b.Apply(i)))
				}),
			)
			mapPointwiseSum := argument.Have(
				"u carries the termwise sums to the sums of the images",
				"(λi:num. u(E.add(a(i), b(i)))) = λi:num. M.add(u(a(i)), u(b(i)))",
				Funext(),
				argument.ForEach(func(i *Expr[Nat]) Action {
					return By(
						At(aIn, i),
						At(bIn, i),
						field.FieldRingDef,
						At(ring_homomorphism.MapAdd.Read(homomorphism), a.Apply(i), b.Apply(i)))
				}),
			)
			sumLimit := argument.Have(
				"which converge to y + z",
				"adic_converges(M, v, λi:num. M.add(u(a(i)), u(b(i))), M.add(y, z))",
				By(
					isField,
					valuation,
					aConverges,
					bConverges,
					firstImageInField,
					secondImageInField,
					field_completion.AdicLimitSum.At(M, v, firstImages, secondImages, y, z)),
			)
			mapPointwiseDifference := argument.Have(
				"u carries the termwise differences to the differences of the images",
				"(λi:num. u(E.sub(a(i), b(i)))) = λi:num. M.sub(u(a(i)), u(b(i)))",
				Funext(),
				argument.ForEach(func(i *Expr[Nat]) Action {
					return By(
						At(aIn, i),
						At(bIn, i),
						field.FieldRingDef,
						At(ring_homomorphism.MapSub.Read(homomorphism), a.Apply(i), b.Apply(i)))
				}),
			)
			differenceLimit := argument.Have(
				"which converge to y − z",
				"adic_converges(M, v, λi:num. M.sub(u(a(i)), u(b(i))), M.sub(y, z))",
				By(
					isField,
					valuation,
					aConverges,
					bConverges,
					firstImageInField,
					secondImageInField,
					field_completion.AdicLimitDifference.At(M, v, firstImages, secondImages, y, z)),
			)
			mapPointwiseProduct := argument.Have(
				"u carries the termwise products to the products of the images",
				"(λi:num. u(E.mul(a(i), b(i)))) = λi:num. M.mul(u(a(i)), u(b(i)))",
				Funext(),
				argument.ForEach(func(i *Expr[Nat]) Action {
					return By(
						At(aIn, i),
						At(bIn, i),
						field.FieldRingDef,
						At(ring_homomorphism.MapMul.Read(homomorphism), a.Apply(i), b.Apply(i)))
				}),
			)
			productLimit := argument.Have(
				"which converge to yz",
				"adic_converges(M, v, λi:num. M.mul(u(a(i)), u(b(i))), M.mul(y, z))",
				By(
					isField,
					valuation,
					aConverges,
					bConverges,
					firstImageInField,
					secondImageInField,
					field_completion.AdicLimitProduct.At(M, v, firstImages, secondImages, y, z)),
			)
			argument.Show(
				"so the images of the termwise sums, differences and products converge to y + z, y − z and yz",
				By(
					mapPointwiseSum,
					mapPointwiseProduct,
					mapPointwiseDifference,
					sumLimit,
					productLimit,
					differenceLimit),
			)
		}),
})}

// AdicLiftExists — the completion at P maps into the completion at W by a
// ring homomorphism that extends F → E and multiplies orders by e(W/P):
// send y to the limit at W of the images of any sequence of F converging to
// y. The limit exists and does not depend on the sequence, and sums,
// products and orders pass to the limits.
var AdicLiftExists = adicLiftExistsThm{family.Add(registry.ProofEntry{
	Name: "AdicLiftExists",
	Key:  "prop_16a74700b5063c55",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "∃u:(complex → complex). " +
			"    ring_homomorphism(field_ring(adic_field(F, P)), field_ring(adic_field(E, W)), u) ∧ " +
			"    (∀x:complex. x ∈ F.carrier ⇒ u(adic_map(F, P, x)) = adic_map(E, W, x)) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ field_units(adic_field(F, P)).carrier ⇒ " +
			"        adic_order(E, W, u(x)) = &nf_rel_e(F, E, P, W) * adic_order(F, P, x))",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			extension, prime, above Fact,
		) {
			hosts := ExtensionHosts(a, extension, above)
			modelP := ChosenModelParts(a, hosts[0], prime, F, P)
			modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
			FP := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			vP := a.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
			EW := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			vW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
			ringF := field.RingOn.Read(a.Have(
				"F is a field",
				"field_on(F)",
				By(hosts[0], prime, local_fields.AdicNumberFieldValuation.At(F, P))))
			ringP := field.RingOn.Read(modelP[0])
			ringW := field.RingOn.Read(modelW[0])
			operations := a.Conjuncts(
				a.Have(
					"F and E compute with ℂ's sum, product and one",
					"F.add = E.add ∧ F.mul = E.mul ∧ F.one = E.one ∧ F.zero = &0 ∧ E.zero = &0",
					By(
						Normalized,
						hosts[0],
						hosts[1],
						number_field_places.HostOperations.At(F),
						number_field_places.HostOperations.At(E))),
				"F and E add alike",
				"F and E multiply alike",
				"F and E have one 1",
				"F has the zero of ℂ",
				"E has the zero of ℂ")
			limits := a.Have(
				"each y of the completion at P has a limit at W along a sequence of F converging to y",
				Statement{
					Binders: "∀y:complex.",
					Hypotheses: []string{
						"y ∈ adic_field(F, P).carrier",
					},
					Conclusion: "∃z:complex. " +
						"    z ∈ adic_field(E, W).carrier ∧ " +
						"    (∃x:(num → complex). " +
						"        (∀i:num. x(i) ∈ F.carrier) ∧ " +
						"        (λi:num. adic_field(F, P).sub(adic_map(F, P, x(i)), y)) ∈ " +
						"        adic_null(adic_field(F, P), adic_order(F, P)) ∧ " +
						"        (λi:num. adic_field(E, W).sub(adic_map(E, W, x(i)), z)) ∈ " +
						"        adic_null(adic_field(E, W), adic_order(E, W)))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Complex]("y")
					yIn := b.Assume()
					_, z, both := b.Unpack2As[Fun[Nat, Complex], Complex](
						GroupPremises(extension, prime, above, yIn, AdicLiftLimit.At(F, E, P, W, y)), "x", "z")
					b.Take(z)
					b.Show(
						"z, along x",
						By(both))
				}))
			u, lift := a.ObtainAs[Fun[Complex, Complex]](
				"choose such a limit u(y) for each y",
				"∃u:(complex → complex). ∀y:complex. "+
					"    y ∈ adic_field(F, P).carrier ⇒ "+
					"    u(y) ∈ adic_field(E, W).carrier ∧ "+
					"    (∃x:(num → complex). "+
					"        (∀i:num. x(i) ∈ F.carrier) ∧ "+
					"        (λi:num. adic_field(F, P).sub(adic_map(F, P, x(i)), y)) ∈ "+
					"        adic_null(adic_field(F, P), adic_order(F, P)) ∧ "+
					"        (λi:num. adic_field(E, W).sub(adic_map(E, W, x(i)), u(y))) ∈ "+
					"        adic_null(adic_field(E, W), adic_order(E, W)))",
				By(limits))
			same := a.Have(
				"u(y) is the limit at W along every sequence of F whose images converge to y at P",
				Statement{
					Binders: "∀y z:complex. ∀x:(num → complex).",
					Hypotheses: []string{
						"∀i:num. x(i) ∈ F.carrier",
						"adic_converges(adic_field(F, P), adic_order(F, P), λi:num. adic_map(F, P, x(i)), y)",
						"adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, x(i)), z)",
					},
					Conclusion: "u(y) = z",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Complex]("y")
					z := b.FixAs[Complex]("z")
					x := b.FixAs[Fun[Nat, Complex]]("x")
					given := b.Conjuncts(
						b.Assume(),
						"x lies in F",
						"the images of x converge to y",
						"the images of x at W converge to z")
					inE := b.Have(
						"x lies in E",
						"∀i:num. x(i) ∈ E.carrier",
						BySets(hosts[2], given[0]))
					imagesP := b.Have(
						"its images lie in the completion at P",
						"∀i:num. adic_map(F, P, x(i)) ∈ adic_field(F, P).carrier",
						By(given[0], field.FieldRingDef, ring_homomorphism.MapIn.Read(modelP[2])))
					imagesW := b.Have(
						"and in the completion at W",
						"∀i:num. adic_map(E, W, x(i)) ∈ adic_field(E, W).carrier",
						By(inE, field.FieldRingDef, ring_homomorphism.MapIn.Read(modelW[2])))
					atP := b.Conjuncts(
						b.Have(
							"so y lies in the completion at P, and the images of x less y are null",
							"y ∈ adic_field(F, P).carrier ∧ "+
								"(λi:num. adic_field(F, P).sub(adic_map(F, P, x(i)), y)) ∈ "+
								"adic_null(adic_field(F, P), adic_order(F, P))",
							By(
								modelP[0],
								modelP[1],
								imagesP,
								given[1],
								field_completion.AdicConvergesNull.At(
									FP,
									vP,
									b.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(F, P, x(i))"),
									y))),
						"y lies in the completion at P",
						"the images of x less y are null")
					atW := b.Conjuncts(
						b.Have(
							"and z lies in the completion at W, and the images of x at W less z are null",
							"z ∈ adic_field(E, W).carrier ∧ "+
								"(λi:num. adic_field(E, W).sub(adic_map(E, W, x(i)), z)) ∈ "+
								"adic_null(adic_field(E, W), adic_order(E, W))",
							By(
								modelW[0],
								modelW[1],
								imagesW,
								given[2],
								field_completion.AdicConvergesNull.At(
									EW,
									vW,
									b.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, x(i))"),
									z))),
						"z lies in the completion at W",
						"the images of x at W less z are null")
					chosen := b.Conjuncts(
						GroupPremises(atP[0], lift.At(y)),
						"u(y) lies in the completion at W",
						"u(y) is a limit along some sequence")
					s, along := b.UnpackAs[Fun[Nat, Complex]](chosen[1], "s")
					b.Show(
						"two sequences converging to y have one limit at W",
						By(
							extension,
							prime,
							above,
							atP[0],
							atW[0],
							given[0],
							atP[1],
							atW[1],
							chosen[0],
							along,
							AdicLiftLimitUnique.At(F, E, P, W, s, x, y, b.TermAs[Complex]("u(y)"), z)))
				}))
			image := a.Have(
				"u maps the completion at P into the completion at W",
				"∀y:complex. y ∈ adic_field(F, P).carrier ⇒ u(y) ∈ adic_field(E, W).carrier",
				By(lift))
			extends := a.Have(
				"u extends the embedding of F into E",
				"∀x:complex. x ∈ F.carrier ⇒ u(adic_map(F, P, x)) = adic_map(E, W, x)",
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					xIn := b.Assume()
					xInE := b.Have(
						"x lies in E",
						"x ∈ E.carrier",
						BySets(hosts[2], xIn))
					atP := b.Have(
						"its image at P lies in the completion",
						"adic_map(F, P, x) ∈ adic_field(F, P).carrier",
						By(xIn, field.FieldRingDef, At(ring_homomorphism.MapIn.Read(modelP[2]), x)))
					atW := b.Have(
						"its image at W lies in the completion",
						"adic_map(E, W, x) ∈ adic_field(E, W).carrier",
						By(xInE, field.FieldRingDef, At(ring_homomorphism.MapIn.Read(modelW[2]), x)))
					b.Show(
						"along the constant sequence x",
						By(
							xIn,
							atP,
							atW,
							modelP[0],
							modelW[0],
							field_completion.AdicLimitConstant.At(FP, vP, b.TermAs[Complex]("adic_map(F, P, x)")),
							field_completion.AdicLimitConstant.At(EW, vW, b.TermAs[Complex]("adic_map(E, W, x)")),
							same.At(
								b.TermAs[Complex]("adic_map(F, P, x)"),
								b.TermAs[Complex]("adic_map(E, W, x)"),
								b.TermAs[Fun[Nat, Complex]]("λi:num. x"))))
				}))
			one := a.Have(
				"u keeps 1",
				"u(adic_field(F, P).one) = adic_field(E, W).one",
				Derive(func(b *Argument) {
					oneF := b.Have(
						"1 lies in F",
						"F.one ∈ F.carrier",
						By(comm_ring.OneIn.Read(ringF)))
					mapsP := b.Have(
						"the image of 1 at P is 1",
						"adic_map(F, P, F.one) = adic_field(F, P).one",
						By(ring_homomorphism.MapOne.Read(modelP[2])))
					mapsW := b.Have(
						"the image of 1 at W is 1",
						"adic_map(E, W, F.one) = adic_field(E, W).one",
						By(Normalized, operations[2], ring_homomorphism.MapOne.Read(modelW[2])))
					b.Show(
						"the image of 1 under u is the image of 1 at W",
						By(Normalized, oneF, mapsP, mapsW, extends.At(b.TermAs[Complex]("F.one"))))
				}))
			respectsOperations := a.Have(
				"u keeps sums and products",
				Statement{
					Binders: "∀y₁ y₂:complex.",
					Hypotheses: []string{
						"y₁ ∈ adic_field(F, P).carrier",
						"y₂ ∈ adic_field(F, P).carrier",
					},
					Conclusion: "u(adic_field(F, P).add(y₁, y₂)) = adic_field(E, W).add(u(y₁), u(y₂)) ∧ " +
						"u(adic_field(F, P).mul(y₁, y₂)) = adic_field(E, W).mul(u(y₁), u(y₂))",
				},
				Derive(func(b *Argument) {
					y1 := b.FixAs[Complex]("y₁")
					y2 := b.FixAs[Complex]("y₂")
					ins := b.Conjuncts(
						b.Assume(),
						"y₁ lies in the completion at P",
						"y₂ lies in the completion at P")
					first := b.Conjuncts(
						GroupPremises(ins[0], lift.At(y1)),
						"u(y₁) lies in the completion at W",
						"u(y₁) is a limit")
					second := b.Conjuncts(
						GroupPremises(ins[1], lift.At(y2)),
						"u(y₂) lies in the completion at W",
						"u(y₂) is a limit")
					x1, along1 := b.UnpackAs[Fun[Nat, Complex]](first[1], "x₁")
					x2, along2 := b.UnpackAs[Fun[Nat, Complex]](second[1], "x₂")
					p1 := b.Conjuncts(
						along1,
						"x₁ lies in F",
						"the images of x₁ converge to y₁",
						"the images of x₁ at W converge to u(y₁)")
					p2 := b.Conjuncts(
						along2,
						"x₂ lies in F",
						"the images of x₂ converge to y₂",
						"the images of x₂ at W converge to u(y₂)")
					inE := b.Have(
						"x₁ and x₂ lie in E",
						"∀i:num. x₁(i) ∈ E.carrier ∧ x₂(i) ∈ E.carrier",
						BySets(hosts[2], p1[0], p2[0]))
					imagesP := b.Have(
						"their images lie in the completion at P",
						"∀i:num. "+
							"    adic_map(F, P, x₁(i)) ∈ adic_field(F, P).carrier ∧ "+
							"    adic_map(F, P, x₂(i)) ∈ adic_field(F, P).carrier",
						By(p1[0], p2[0], field.FieldRingDef, ring_homomorphism.MapIn.Read(modelP[2])))
					imagesW := b.Have(
						"and in the completion at W",
						"∀i:num. "+
							"    adic_map(E, W, x₁(i)) ∈ adic_field(E, W).carrier ∧ "+
							"    adic_map(E, W, x₂(i)) ∈ adic_field(E, W).carrier",
						By(inE, field.FieldRingDef, ring_homomorphism.MapIn.Read(modelW[2])))
					imageP1 := b.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(F, P, x₁(i))")
					imageP2 := b.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(F, P, x₂(i))")
					imageW1 := b.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, x₁(i))")
					imageW2 := b.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, x₂(i))")
					uy1 := b.TermAs[Complex]("u(y₁)")
					uy2 := b.TermAs[Complex]("u(y₂)")
					limitsP := b.Have(
						"so the images of x₁ and x₂ converge to y₁ and y₂",
						"adic_converges(adic_field(F, P), adic_order(F, P), λi:num. adic_map(F, P, x₁(i)), y₁) ∧ "+
							"adic_converges(adic_field(F, P), adic_order(F, P), λi:num. adic_map(F, P, x₂(i)), y₂)",
						By(
							modelP[0],
							modelP[1],
							imagesP,
							ins[0],
							ins[1],
							p1[1],
							p2[1],
							field_completion.AdicConvergesNull.At(FP, vP, imageP1, y1),
							field_completion.AdicConvergesNull.At(FP, vP, imageP2, y2)))
					limitsW := b.Have(
						"and their images at W to u(y₁) and u(y₂)",
						"adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, x₁(i)), u(y₁)) ∧ "+
							"adic_converges(adic_field(E, W), adic_order(E, W), λi:num. adic_map(E, W, x₂(i)), u(y₂))",
						By(
							modelW[0],
							modelW[1],
							imagesW,
							first[0],
							second[0],
							p1[2],
							p2[2],
							field_completion.AdicConvergesNull.At(EW, vW, imageW1, uy1),
							field_completion.AdicConvergesNull.At(EW, vW, imageW2, uy2)))
					atP := b.Have(
						"the images of the termwise sums and products converge to y₁ + y₂ and y₁y₂",
						"adic_converges(adic_field(F, P), "+
							"    adic_order(F, P), "+
							"    λi:num. adic_map(F, P, F.add(x₁(i), x₂(i))), "+
							"    adic_field(F, P).add(y₁, y₂)) ∧ "+
							"adic_converges(adic_field(F, P), "+
							"    adic_order(F, P), "+
							"    λi:num. adic_map(F, P, F.mul(x₁(i), x₂(i))), "+
							"    adic_field(F, P).mul(y₁, y₂))",
						By(
							modelP[0],
							modelP[1],
							modelP[2],
							p1[0],
							p2[0],
							limitsP,
							MappedAdicLimits.At(F, FP, vP, b.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"), x1, x2, y1, y2)))
					atW := b.Have(
						"and their images at W to u(y₁) + u(y₂) and u(y₁)u(y₂)",
						"adic_converges(adic_field(E, W), "+
							"    adic_order(E, W), "+
							"    λi:num. adic_map(E, W, E.add(x₁(i), x₂(i))), "+
							"    adic_field(E, W).add(u(y₁), u(y₂))) ∧ "+
							"adic_converges(adic_field(E, W), "+
							"    adic_order(E, W), "+
							"    λi:num. adic_map(E, W, E.mul(x₁(i), x₂(i))), "+
							"    adic_field(E, W).mul(u(y₁), u(y₂)))",
						By(
							modelW[0],
							modelW[1],
							modelW[2],
							inE,
							limitsW,
							MappedAdicLimits.At(
								E, EW, vW, b.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"), x1, x2, uy1, uy2)))
					inF := b.Have(
						"the termwise sums and products lie in F",
						"∀i:num. F.add(x₁(i), x₂(i)) ∈ F.carrier ∧ F.mul(x₁(i), x₂(i)) ∈ F.carrier",
						By(p1[0], p2[0], comm_ring.AddIn.Read(ringF), comm_ring.MulIn.Read(ringF), field.FieldRingDef))
					sum := b.Have(
						"so u(y₁ + y₂) is the limit at W along x₁ + x₂, F adding as E does",
						"u(adic_field(F, P).add(y₁, y₂)) = adic_field(E, W).add(u(y₁), u(y₂))",
						By(
							inF,
							atP,
							atW,
							operations[0],
							same.At(
								b.TermAs[Complex]("adic_field(F, P).add(y₁, y₂)"),
								b.TermAs[Complex]("adic_field(E, W).add(u(y₁), u(y₂))"),
								b.TermAs[Fun[Nat, Complex]]("λi:num. F.add(x₁(i), x₂(i))"))))
					b.Show(
						"and u(y₁y₂) the limit along x₁x₂, F multiplying as E does",
						By(
							sum,
							inF,
							atP,
							atW,
							operations[1],
							same.At(
								b.TermAs[Complex]("adic_field(F, P).mul(y₁, y₂)"),
								b.TermAs[Complex]("adic_field(E, W).mul(u(y₁), u(y₂))"),
								b.TermAs[Fun[Nat, Complex]]("λi:num. F.mul(x₁(i), x₂(i))"))))
				}))
			orders := a.Have(
				"u multiplies orders by e(W/P)",
				Statement{
					Binders: "∀y:complex.",
					Hypotheses: []string{
						"y ∈ field_units(adic_field(F, P)).carrier",
					},
					Conclusion: "adic_order(E, W, u(y)) = &nf_rel_e(F, E, P, W) * adic_order(F, P, y)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Complex]("y")
					unit := b.Conjuncts(
						b.Have(
							"y is a nonzero point of the completion at P",
							"y ∈ adic_field(F, P).carrier ∧ y ≠ adic_field(F, P).zero",
							BySets(b.Assume())),
						"y lies in the completion at P",
						"y is not zero")
					chosen := b.Conjuncts(
						GroupPremises(unit[0], lift.At(y)),
						"u(y) lies in the completion at W",
						"u(y) is a limit")
					_, along := b.UnpackAs[Fun[Nat, Complex]](chosen[1], "x")
					p := b.Conjuncts(
						along,
						"x lies in F",
						"the images of x converge to y",
						"the images of x at W converge to u(y)")
					inE := b.Have(
						"x lies in E",
						"∀i:num. x(i) ∈ E.carrier",
						BySets(hosts[2], p[0]))
					imagesP := b.Have(
						"its images lie in the completion at P",
						"∀i:num. adic_map(F, P, x(i)) ∈ adic_field(F, P).carrier",
						By(p[0], field.FieldRingDef, ring_homomorphism.MapIn.Read(modelP[2])))
					imagesW := b.Have(
						"and in the completion at W",
						"∀i:num. adic_map(E, W, x(i)) ∈ adic_field(E, W).carrier",
						By(inE, field.FieldRingDef, ring_homomorphism.MapIn.Read(modelW[2])))
					constant := b.Have(
						"the constant sequence y is nonzero, of the order of y",
						"∃m:num. ∀i:num. m ≤ i ⇒ y ≠ adic_field(F, P).zero ∧ adic_order(F, P, y) = adic_order(F, P, y)",
						Derive(func(c *Argument) {
							c.Take(c.TermAs[Nat]("0"))
							c.Show(
								"at every index",
								By(unit[1]))
						}))
					_, eventual := b.ObtainAs[Nat](
						"so the images of x are nonzero, of the order of y, from some index m on",
						"∃m:num. ∀i:num. "+
							"    m ≤ i ⇒ "+
							"    adic_map(F, P, x(i)) ≠ adic_field(F, P).zero ∧ "+
							"    adic_order(F, P, adic_map(F, P, x(i))) = adic_order(F, P, y)",
						By(
							modelP[0],
							modelP[1],
							unit[0],
							imagesP,
							p[1],
							constant,
							field_completion.AdicEventualOrderDef,
							field_completion.AdicNullDifferenceOrder.At(FP,
								vP,
								b.TermAs[Fun[Nat, Complex]]("λi:num. y"),
								b.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(F, P, x(i))"),
								b.TermAs[Int]("adic_order(F, P, y)"))))
					atW := b.Have(
						"from there on their images at W are nonzero, of e(W/P) times the order of y",
						"∃m:num. ∀i:num. "+
							"    m ≤ i ⇒ "+
							"    adic_map(E, W, x(i)) ≠ adic_field(E, W).zero ∧ "+
							"    adic_order(E, W, adic_map(E, W, x(i))) = &nf_rel_e(F, E, P, W) * adic_order(F, P, y)",
						Derive(func(c *Argument) {
							c.Take(c.TermAs[Nat]("m"))
							i := c.FixAs[Nat]("i")
							late := c.Assume()
							xi := c.TermAs[Complex]("x(i)")
							nonzero := c.Have(
								"x(i) is not zero, its image at P not being zero",
								"x(i) ≠ &0",
								By(
									late,
									eventual.At(i),
									operations[3],
									field.FieldRingDef,
									ring_homomorphism.MapZero.Read(modelP[2])))
							orderP := c.Have(
								"so its order at P is the order of y",
								"nf_order(F, P, x(i)) = adic_order(F, P, y)",
								By(
									late,
									eventual.At(i),
									nonzero,
									operations[3],
									p[0].At(i),
									hosts[0],
									prime,
									AdicMapOrder.At(F, P, xi)))
							orderE := c.Have(
								"and its order at W is e(W/P) times that",
								"nf_order(E, W, x(i)) = &nf_rel_e(F, E, P, W) * adic_order(F, P, y)",
								By(
									Normalized,
									orderP,
									nonzero,
									extension,
									prime,
									above,
									p[0].At(i),
									relative_primes.RelativePrimeSplitting.At(F, E, P, W)))
							c.Show(
								"which is the order of its image at W",
								By(
									Normalized,
									orderE,
									nonzero,
									operations[4],
									inE.At(i),
									hosts[1],
									hosts[3],
									AdicMapOrder.At(E, W, xi)))
						}))
					b.Show(
						"the limit u(y) of those images has their order",
						By(
							modelW[0],
							modelW[1],
							imagesW,
							chosen[0],
							p[2],
							atW,
							At(
								field_completion.AdicConvergesNull,
								EW,
								vW,
								b.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, x(i))"),
								b.TermAs[Complex]("u(y)")),
							field_completion.AdicEventualOrderDef,
							field_completion.AdicLimitOrder.At(EW,
								vW,
								b.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, x(i))"),
								b.TermAs[Complex]("u(y)"),
								b.TermAs[Int]("&nf_rel_e(F, E, P, W) * adic_order(F, P, y)"))))
				}))
			homomorphism := a.Have(
				"u is a ring homomorphism",
				"ring_homomorphism(field_ring(adic_field(F, P)), field_ring(adic_field(E, W)), u)",
				Simp(Fwd(ring_homomorphism.RingHomomorphism)),
				By(ringP, ringW, image, respectsOperations, one, field.FieldRingDef))
			a.Take(u)
			a.Show(
				"u is the map",
				By(homomorphism, extends, orders))
		}),
})}

// AdicLiftChosen — the chosen lift is such a map: a ring homomorphism from
// the completion at P to the completion at W extending F → E and
// multiplying orders by e(W/P).
var AdicLiftChosen = adicLiftChosenThm{family.Add(registry.ProofEntry{
	Name: "AdicLiftChosen",
	Key:  "prop_65b935aa15176094",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "ring_homomorphism(field_ring(adic_field(F, P)), " +
			"    field_ring(adic_field(E, W)), " +
			"    adic_lift(F, E, P, W)) ∧ " +
			"(∀x:complex. x ∈ F.carrier ⇒ adic_lift(F, E, P, W, adic_map(F, P, x)) = adic_map(E, W, x)) ∧ " +
			"(∀x:complex. " +
			"    x ∈ field_units(adic_field(F, P)).carrier ⇒ " +
			"    adic_order(E, W, adic_lift(F, E, P, W, x)) = &nf_rel_e(F, E, P, W) * adic_order(F, P, x))",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			extension, prime, above Fact,
		) {
			a.Show(
				"such a map exists, and the lift is chosen among them",
				By(
					HilbertDenoted,
					extension,
					prime,
					above,
					AdicLiftExists.At(F, E, P, W),
					AdicLiftDef.At(F, E, P, W)))
		}),
})}

// AdicLiftUnit — the lift of a unit of the completion at P is a nonzero
// element of the completion at W whose order is e(W/P) times the unit's: the
// lift is a homomorphism of fields, so one to one, and it multiplies orders
// by e(W/P).
var AdicLiftUnit = adicLiftUnitThm{family.Add(registry.ProofEntry{
	Name: "AdicLiftUnit",
	Key:  "prop_6decea2194b57e12",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ field_units(adic_field(F, P)).carrier",
		},
		Conclusion: "«lift»(x) ∈ adic_field(E, W).carrier ∧ " +
			"«lift»(x) ≠ adic_field(E, W).zero ∧ " +
			"adic_order(E, W, «lift»(x)) = &«e» * adic_order(F, P, x)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		x *Expr[Complex],
		unit Fact,
	) {
		hosts := ExtensionHosts(a, extension, above)
		modelP := ChosenModelParts(a, hosts[0], prime, F, P)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		lift := chosenLift(a, extension, prime, above)
		xIn := a.Conjuncts(
			a.Have(
				"x lies in the completion at P and is not 0",
				"x ∈ adic_field(F, P).carrier ∧ x ≠ adic_field(F, P).zero",
				BySets(unit)),
			"x lies in the completion at P",
			"x is not 0")
		xm := a.MemberOf[on.Any](x, xIn[0])
		a.Show(
			"the lift is a homomorphism of fields, so one to one, and it multiplies orders by e",
			SplitConjAll(
				Case(
					"a homomorphism maps the completion at P into the completion at W",
					By(ring_homomorphism.MapIn.Read(lift[0]).At(xm), field.FieldRingDef)),
				Case(
					"a homomorphism of fields is one to one, so the lift of x ≠ 0 is not 0",
					By(
						xIn[1],
						modelP[0],
						modelW[0],
						ring_homomorphism.ZeroIffImageZero.Read(lift[0]).At(xm),
						ring_homomorphism.FieldHomomorphismInjective.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()).At(
							a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
							a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
							a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
						field.FieldRingDef)),
				Case(
					"the lift multiplies the order of a unit by e",
					By(unit, lift[2].At(x)))))
	}),
})}
