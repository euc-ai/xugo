// integer_automorphisms.go — an automorphism of a number field restricts to
// an automorphism of its ring of integers.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// AutomorphismRestrictsToIntegers — every automorphism g of a number field E
// over a set K restricts to a ring automorphism of the integers of E: g is a
// ring automorphism of E, and an isomorphism of number fields carries the
// integers onto the integers.
var AutomorphismRestrictsToIntegers = automorphismRestrictsToIntegersThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismRestrictsToIntegers",
	Key:  "prop_15957d53a095a3bf",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(A). ∀K:set(A). ∀g:permutation(A).",
		Hypotheses: []string{
			"number_field(E)",
			"g ∈ field_automorphisms(E, K, E.carrier)",
		},
		Conclusion: "ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
	}, func(
		a *Argument,
		E *Expr[FieldOps[A]],
		K *Expr[Set[A]],
		g *Expr[Permutation[A]],
		numberField, automorphism Fact,
	) {
		isField := a.Have(
			"a number field is a field",
			"field_on(E)",
			By(numberField, number_field.NumberFieldDef))
		onField := a.Have(
			"g is a ring automorphism of E",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
			By(automorphism, field_automorphism.FieldAutomorphismsAsRingAutomorphisms.Read(isField).At(K)))
		a.Show(
			"an isomorphism of number fields restricts to the integers",
			By(numberField, onField, IntegerRingTransport.At(E, E, a.TermAs[Fun[A, A]]("permutation_map(g)"))))
	}),
})}

// AutomorphismOfIntegers — an automorphism g of a number field E fixing a
// set K that holds the rational integers is a ring automorphism of E fixing
// K, and it restricts to a ring automorphism of the integers of E. It fixes
// the rational integers, and an element of E is integral over them exactly
// when its image is.
var AutomorphismOfIntegers = automorphismOfIntegersThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismOfIntegers",
	Key:  "prop_8c9ca1b3424ee83a",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀K:set(complex). ∀g:permutation(complex).",
		Hypotheses: []string{
			"field_on(E)",
			"number_field(E)",
			"integer_image(field_ring(E)) ⊆ K",
			"g ∈ field_automorphisms(E, K, E.carrier)",
		},
		Conclusion: "ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g)) ∧ " +
			"ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g)) ∧ " +
			"(∀x:complex. x ∈ K ⇒ permutation_map(g, x) = x)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A ring automorphism u of E mapping the rational integers onto
		// themselves maps the integers of E onto themselves: x is integral
		// over the rational integers exactly when u(x) is.
		onIntegers := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀u:(complex → complex).",
			Hypotheses: []string{
				"field_on(E)",
				"number_field(E)",
				"ring_isomorphism(field_ring(E), field_ring(E), u)",
				"image(u, integer_image(field_ring(E))) = integer_image(field_ring(E))",
			},
			Conclusion: "ring_isomorphism(nf_integers(E), nf_integers(E), u)",
		},
			func(
				a *Argument,
				E *Expr[FieldOps[Complex]],
				u *Arrow[Complex, Complex],
				isField, numberField, isomorphism, keepsRationalIntegers Fact,
			) {
				ring := a.TermAs[RingOps[Complex]]("field_ring(E)")
				carrier := a.TermAs[Set[Complex]]("field_ring(E).carrier")
				integral := a.TermAs[Set[Complex]]("ring_of_integers(field_ring(E))")
				rationalIntegers := a.TermAs[Set[Complex]]("integer_image(field_ring(E))")
				bijection := a.Conjuncts(
					a.Unfolded(isomorphism, ring_homomorphism.RingIsomorphismDef),
					"u is a ring homomorphism of E",
					"u is one to one on E",
					"u maps E onto itself")
				hom := bijection[0]
				sameCarrier := a.Have(
					"the field ring of E has the carrier of E",
					"field_ring(E).carrier = E.carrier",
					By(field.FieldRingDef.At(E), module_record.RingCarrierDef))
				closure := a.Have(
					"the integers of E form a subring holding the rational integers",
					"subring(field_ring(E), ring_of_integers(field_ring(E))) ∧ "+
						"integer_image(field_ring(E)) ⊆ ring_of_integers(field_ring(E))",
					By(isField, numberField, integral_closure.IntegralClosureSubring.At(E)))
				integersInE := a.Have(
					"the integers lie in E",
					"ring_of_integers(field_ring(E)) ⊆ field_ring(E).carrier",
					By(closure, comm_ring.SubringSubset.At(ring, integral)))
				rationalInE := a.Have(
					"so do the rational integers",
					"integer_image(field_ring(E)) ⊆ E.carrier",
					BySets(closure, integersInE))
				integralIff := a.Have(
					"an element of E is integral exactly when its image is",
					Statement{
						Binders:    "∀x:complex.",
						Hypotheses: []string{"x ∈ field_ring(E).carrier"},
						Conclusion: "x ∈ ring_of_integers(field_ring(E)) ⇔ u(x) ∈ ring_of_integers(field_ring(E))",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[Complex]("x")
						inRing := b.Assume()
						xInE := b.Have(
							"x lies in E",
							"x ∈ E.carrier",
							By(inRing, sameCarrier))
						imageInE := b.Have(
							"so does u(x)",
							"u(x) ∈ field_ring(E).carrier",
							By(inRing, At(ring_homomorphism.MapIn.Read(hom), x)))
						transported := b.Have(
							"u carries integrality over the rational integers both ways",
							"integral_over(restrict_ring(field_ring(E), integer_image(field_ring(E))), x) ⇔ "+
								"integral_over(restrict_ring(field_ring(E), integer_image(field_ring(E))), u(x))",
							By(
								isField,
								xInE,
								rationalInE,
								hom,
								keepsRationalIntegers,
								algebraic_closure.FieldEmbeddingIntegral.At(E, E, u, rationalIntegers, x),
								algebraic_closure.FieldEmbeddingReflectsIntegral.At(E, E, u, rationalIntegers, x)))
						b.Show(
							"the integers of E are its elements integral over the rational integers",
							BySets(inRing, imageInE, transported, integral_closure.RingOfIntegersDef.At(ring)))
					}))
				onto := a.Have(
					"u maps the integers of E onto themselves",
					"image(u, ring_of_integers(field_ring(E))) = ring_of_integers(field_ring(E))",
					By(
						bijection[1],
						bijection[2],
						integralIff,
						integersInE,
						set_image.BijectionRestricts.At(u, carrier, integral, carrier, integral)))
				a.Show(
					"so u restricts to a ring automorphism of the integers of E",
					By(
						Normalized,
						isomorphism,
						onto,
						closure,
						ring_homomorphism.IsomorphismRestrict.At(ring, ring, u, integral),
						NfIntegersDef.At(E)))
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			K *Expr[Set[Complex]],
			g *Expr[Permutation[Complex]],
			isField, numberField, rationalInK, automorphism Fact,
		) {
			upper := a.TermAs[Set[Complex]]("E.carrier")
			rationalIntegers := a.TermAs[Set[Complex]]("integer_image(field_ring(E))")
			gMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
			fixesK := a.Have(
				"g fixes K",
				"∀x:complex. x ∈ K ⇒ permutation_map(g, x) = x",
				BySets(automorphism, field_automorphism.FieldAutomorphismsDef.At(E, K, upper)))
			whole := a.Have(
				"E is a subfield of itself",
				"subfield(E, E.carrier)",
				By(isField, field.CarrierSubfield.At(E)))
			restrictedToItself := a.Have(
				"E restricted to its own carrier is E",
				"restrict_field(E, E.carrier) = E",
				Simp(
					Fwd(field.FieldOpsData.Ext),
					Fwd(field.RestrictFieldDef),
					Fwd(field.FieldCarrierDef),
					Fwd(field.FieldAddDef),
					Fwd(field.FieldZeroDef),
					Fwd(field.FieldNegDef),
					Fwd(field.FieldMulDef),
					Fwd(field.FieldOneDef),
					Fwd(field.FieldSubDef),
					Fwd(field.FieldInvDef),
					Fwd(field.FieldDivDef)),
				Basic())
			onField := a.Have(
				"g is a ring automorphism of E",
				"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
				By(
					Normalized,
					isField,
					whole,
					automorphism,
					restrictedToItself,
					field_automorphism.AutomorphismRingIsomorphism.At(E, K, upper, g)))
			fixesRationalIntegers := a.Have(
				"the rational integers lie in K, so g fixes them",
				"∀x:complex. x ∈ integer_image(field_ring(E)) ⇒ permutation_map(g, x) = x",
				BySets(rationalInK, fixesK))
			keepsRationalIntegers := a.Have(
				"so g maps the rational integers onto themselves",
				"image(permutation_map(g), integer_image(field_ring(E))) = integer_image(field_ring(E))",
				By(
					Normalized,
					fixesRationalIntegers,
					set_image.ImageCongruence.At(
						gMap, a.TermAs[Fun[Complex, Complex]]("λx:complex. x"), rationalIntegers),
					set_image.ImageIdentity.At(rationalIntegers)))
			a.Show(
				"g restricts to a ring automorphism of the integers of E",
				By(onField, isField, numberField, keepsRationalIntegers, fixesK, At(onIntegers, E, gMap)))
		})
	}),
})}
