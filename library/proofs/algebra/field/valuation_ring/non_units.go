// non_units.go — the units of a subring of a field, and the non-units of a
// valuation ring, which form a prime ideal of it.

package valuation_ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/registry"
)

// SubringUnitInverse — a member of a subring of a field is a unit of the subring exactly when it is not zero and its inverse in the field lies in the subring: an inverse in the subring is the inverse in the field.
var SubringUnitInverse = subringUnitInverseThm{family.Add(registry.ProofEntry{
	Name: "SubringUnitInverse",
	Key:  "prop_fe927ecb3051325e",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀V:set(A). ∀x:A.",
		Hypotheses: []string{
			"subring(field_ring(F), V)",
			"x ∈ V",
		},
		Conclusion: "ring_unit(restrict_ring(field_ring(F), V), x) ⇔ x ≠ F.zero ∧ F.inv(x) ∈ V",
	}, func(a *Argument, F field.FieldFact[on.F], V *Expr[Set[A]], x *Expr[A], sub, member Fact) {
		inField := a.Have(
			"x lies in the field",
			"x ∈ F.carrier",
			BySets(member, comm_ring.SubringSubset.Read(sub)))
		a.Iff()
		a.Forward(
			"an inverse of x in V is its inverse in the field, and makes x nonzero",
			func(b *Argument, unit Fact) {
				parts := b.Conjuncts(
					b.Have(
						"x has an inverse in V",
						"x ∈ V ∧ (∃y:A. y ∈ V ∧ x * y = F.one)",
						By(unit, ring_ideal.RingUnitDef, module_record.RestrictRingDef)),
					"x lies in V",
					"and so does an inverse y of it")
				y, inverse := b.UnpackAs[A](parts[1], "y")
				yIn := b.Have(
					"y lies in the field",
					"y ∈ F.carrier",
					BySets(inverse, comm_ring.SubringSubset.Read(sub)))
				b.Show(
					"y is the inverse of x in the field, and x times y is one",
					ByArith(F, inField, yIn, inverse, field.InvRightUniqueOn.Read(F).AsFact().At(x, y)))
			})
		a.Backward(
			"the inverse of x in the field lies in V",
			func(b *Argument, inverse Fact) {
				b.Show(
					"and is an inverse of x there",
					Simp(Fwd(ring_ideal.RingUnitDef), Fwd(module_record.RestrictRingDef)),
					BySets(member, inverse, inField, field.MulRightInverseOn.Read(F).AsFact().At(x)))
			})
	}),
})}

// ValuationNonUnitsPrime — the non-units of a valuation ring of a field form a prime ideal of it: a product of units is a unit, an element with a multiple that is a unit is a unit, and of two elements x and y of V whose sum is a unit one is a unit, since one of x/y and y/x lies in V, and x + y = (x/y + 1)·y.
var ValuationNonUnitsPrime = valuationNonUnitsPrimeThm{family.Add(registry.ProofEntry{
	Name: "ValuationNonUnitsPrime",
	Key:  "prop_9d8c56e2222e4a2b",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀V:set(A).",
		Hypotheses: []string{
			"subring(field_ring(F), V)",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ x ∈ V ∨ F.inv(x) ∈ V",
		},
		Conclusion: "prime_ideal(«ringV», {x:A | x ∈ V ∧ ¬ring_unit(«ringV», x)})",
		Abbrev: Abbrev{
			// V as a ring.
			{Name: "ringV", Text: "restrict_ring(field_ring(F), V)"},
		},
	}, func(a *Argument, F field.FieldFact[on.F], V *Expr[Set[A]], sub, valuation Fact) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
		ring := a.Have(
			"V is a commutative ring",
			"comm_ring_on(«ringV»)",
			By(sub, comm_ring.SubringRingOn.Read(field.RingOn.Read(F))))
		inField := a.Have(
			"V lies in the field",
			"V ⊆ F.carrier",
			By(comm_ring.SubringSubset.Read(sub)))
		units := a.Have(
			"a unit of V is a member of V with an inverse in V",
			"∀x:A. ring_unit(«ringV», x) ⇔ x ∈ V ∧ (∃w:A. w ∈ V ∧ x * w = F.one)",
			By(ring_ideal.RingUnitDef, module_record.RestrictRingDef))
		zero := a.Have(
			"zero is not a unit, its multiples being zero",
			"¬ring_unit(«ringV», F.zero)",
			BySets(
				units,
				inField,
				comm_ring.MulLeftZeroOn.Read(field.RingOn.Read(F)),
				field.OneNotZeroOn.Read(F)))
		multiple := a.Have(
			"an element of V with a multiple that is a unit is a unit",
			"∀r x:A. r ∈ V ∧ x ∈ V ∧ ring_unit(«ringV», r * x) ⇒ ring_unit(«ringV», x)",
			Derive(func(b *Argument) {
				r := b.FixAs[A]("r")
				x := b.FixAs[A]("x")
				given := b.Conjuncts(
					b.Assume(),
					"r lies in V",
					"x lies in V",
					"r x is a unit")
				w, inverse := b.ObtainAs[A](
					"an inverse w of r x in V",
					"∃w:A. w ∈ V ∧ r * x * w = F.one",
					By(given[2], units.At(b.TermAs[A]("r * x"))))
				members := b.Have(
					"r, x and w lie in the field",
					"r ∈ F.carrier ∧ x ∈ F.carrier ∧ w ∈ F.carrier",
					BySets(given[0], given[1], inverse, inField))
				product := b.Have(
					"x times r w is one",
					"x * (r * w) = F.one",
					ByArith(F, members, inverse))
				b.Show(
					"so r w, a member of V, is an inverse of x",
					By(
						units.At(x),
						given[1],
						product,
						sub,
						given[0],
						inverse,
						comm_ring.SubringMul.At(fieldRing, V, r, w)))
			}))
		sum := a.Have(
			"of two elements of V whose sum is a unit, one is a unit",
			"∀x y:A. x ∈ V ∧ y ∈ V ∧ ring_unit(«ringV», x + y) ⇒ ring_unit(«ringV», x) ∨ ring_unit(«ringV», y)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				y := b.FixAs[A]("y")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in V",
					"y lies in V",
					"x + y is a unit")
				_, inverse := b.ObtainAs[A](
					"an inverse w of x + y in V",
					"∃w:A. w ∈ V ∧ (x + y) * w = F.one",
					By(given[2], units.At(b.TermAs[A]("x + y"))))
				members := b.Have(
					"x, y and w lie in the field",
					"x ∈ F.carrier ∧ y ∈ F.carrier ∧ w ∈ F.carrier",
					BySets(given[0], given[1], inverse, inField))
				b.Cases(b.Term("y = F.zero"))
				b.When(
					"y is zero: w is an inverse of x",
					func(c *Argument, yZero Fact) {
						product := c.Have(
							"x times w is one",
							"x * w = F.one",
							ByArith(F, members, inverse, yZero))
						c.Show(
							"x is a unit",
							By(units.At(x), given[0], product, inverse))
					})
				b.Otherwise(
					"y is not zero: one of x/y and y/x lies in V",
					func(c *Argument, yNonzero Fact) {
						c.Cases(c.Term("x * F.inv(y) ∈ V"))
						c.When(
							"x/y lies in V: (x/y + 1) w is an inverse of y",
							func(d *Argument, ratio Fact) {
								inV := d.Have(
									"(x/y + 1) w lies in V",
									"(x * F.inv(y) + F.one) * w ∈ V",
									By(
										sub,
										ratio,
										inverse,
										comm_ring.SubringOne.At(fieldRing, V),
										At(comm_ring.SubringAdd, fieldRing, V),
										At(comm_ring.SubringMul, fieldRing, V)))
								product := d.Have(
									"y times it is (x + y) w, which is one",
									"y * ((x * F.inv(y) + F.one) * w) = F.one",
									ByArith(F, members, inverse, yNonzero))
								d.Show(
									"y is a unit",
									By(units.At(y), given[1], inV, product))
							})
						c.Otherwise(
							"x/y does not lie in V: y/x does, and (y/x + 1) w is an inverse of x",
							func(d *Argument, ratio Fact) {
								yInverse := d.Have(
									"the inverse of y lies in the field",
									"F.inv(y) ∈ F.carrier",
									By(members, field.InvIn.Read(F).AsFact().At(y)))
								xNonzero := d.Have(
									"x is not zero, for x/y, which is not in V, is not zero",
									"x ≠ F.zero",
									By(
										Normalized,
										ratio,
										sub,
										yInverse,
										comm_ring.SubringZero.At(fieldRing, V),
										comm_ring.MulLeftZeroOn.Read(field.RingOn.Read(F)).AsFact().At(
											d.TermAs[A]("F.inv(y)"))))
								ratioInverse := d.Have(
									"so the inverse of x/y lies in V",
									"F.inv(x * F.inv(y)) ∈ V",
									By(
										ratio,
										members,
										yInverse,
										sub,
										comm_ring.SubringZero.At(fieldRing, V),
										comm_ring.MulIn.Read(field.RingOn.Read(F)).AsFact().At(x, d.TermAs[A]("F.inv(y)")),
										valuation.At(d.TermAs[A]("x * F.inv(y)"))))
								reciprocal := d.Have(
									"and it is y/x",
									"F.inv(x * F.inv(y)) = y * F.inv(x)",
									By(
										members,
										yInverse,
										field.InvIn.Read(F).AsFact().At(x),
										field.InvMulOn.Read(F).AsFact().At(x, d.TermAs[A]("F.inv(y)")),
										field.InvInvOn.Read(F).AsFact().At(y),
										comm_ring.MulCommOn.Read(field.RingOn.Read(F)).AsFact().At(
											d.TermAs[A]("F.inv(x)"),
											y)))
								inV := d.Have(
									"(y/x + 1) w lies in V",
									"(y * F.inv(x) + F.one) * w ∈ V",
									By(
										sub,
										ratioInverse,
										reciprocal,
										inverse,
										comm_ring.SubringOne.At(fieldRing, V),
										At(comm_ring.SubringAdd, fieldRing, V),
										At(comm_ring.SubringMul, fieldRing, V)))
								product := d.Have(
									"x times it is (x + y) w, which is one",
									"x * ((y * F.inv(x) + F.one) * w) = F.one",
									ByArith(F, members, inverse, xNonzero))
								d.Show(
									"x is a unit",
									By(units.At(x), given[0], inV, product))
							})
					})
			}))
		a.Show(
			"the non-units are a proper ideal of V that holds a factor of each product it holds",
			Simp(Fwd(ring_ideal.PrimeIdealDef), Fwd(ring_ideal.RingIdealDef)),
			SplitConjAll(
				Case(
					"they lie in V",
					BySets()),
				Case(
					"zero is a non-unit",
					BySets(zero, sub, comm_ring.SubringZero.At(fieldRing, V))),
				Case(
					"a sum of non-units is a non-unit",
					BySets(sum, sub, At(comm_ring.SubringAdd, fieldRing, V))),
				Case(
					"a multiple of a non-unit is a non-unit",
					BySets(multiple, sub, At(comm_ring.SubringMul, fieldRing, V))),
				Case(
					"one is a unit",
					BySets(ring, ring_ideal.OneUnit.Read(ring))),
				Case(
					"a product of units is a unit",
					BySets(ring, sub, ring_ideal.RingUnitMul.Read(ring)))))
	}),
})}

// ValuationCentrePrime — the members of a subring C of a field that a ring homomorphism into a valuation ring V of the field sends to non-units of V form a prime ideal of C: the homomorphism is one into V, and the preimage of the prime ideal of non-units is prime.
var ValuationCentrePrime = valuationCentrePrimeThm{family.Add(registry.ProofEntry{
	Name: "ValuationCentrePrime",
	Key:  "prop_86f4321167ad9488",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀V C:set(A). ∀y:(A → A).",
		Hypotheses: []string{
			"subring(field_ring(F), V)",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ x ∈ V ∨ F.inv(x) ∈ V",
			"ring_homomorphism(restrict_ring(field_ring(F), C), field_ring(F), y)",
			"image(y, C) ⊆ V",
		},
		Conclusion: "prime_ideal(restrict_ring(field_ring(F), C), preimage_on(C, y, «nonUnits»))",
		Abbrev: Abbrev{
			// The non-units of V.
			{Name: "nonUnits", Text: "{x:A | x ∈ V ∧ ¬ring_unit(restrict_ring(field_ring(F), V), x)}"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		V, C *Expr[Set[A]],
		y *Arrow[A, A],
		sub, valuation, hom, values Fact,
	) {
		into := a.Have(
			"y is a ring homomorphism from C into V",
			"ring_homomorphism(restrict_ring(field_ring(F), C), restrict_ring(field_ring(F), V), y)",
			By(
				hom,
				sub,
				a.Have(
					"y sends each member of C into V",
					"∀x:A. x ∈ C ⇒ y(x) ∈ V",
					BySets(values)),
				ring_homomorphism.RingHomCorestrict.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), C)"),
					a.TermAs[RingOps[A]]("field_ring(F)"),
					y,
					V)))
		a.Show(
			"the preimage of the prime ideal of non-units of V",
			By(
				into,
				Read(ValuationNonUnitsPrime, F).At(V),
				sub,
				valuation,
				ring_homomorphism.Source.Read(into),
				ring_homomorphism.Target.Read(into),
				At(
					ring_homomorphism.PreimagePrime,
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), C)"),
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), V)"),
					y,
					a.TermAs[Set[A]]("«nonUnits»"))))
	}),
})}

// ValuationNonunitsIdeal — The members of a valuation ring that are not units form an ideal of it: a prime ideal (ValuationNonUnitsPrime) is an ideal.
var ValuationNonunitsIdeal = valuationNonunitsIdealThm{family.Add(registry.ProofEntry{
	Name: "ValuationNonunitsIdeal",
	Key:  "prop_2b6ee148361b222f",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀V:set(A).",
		Hypotheses: []string{
			"subring(field_ring(F), V)",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ x ∈ V ∨ F.inv(x) ∈ V",
		},
		Conclusion: "ring_ideal(restrict_ring(field_ring(F), V), " +
			"    {x:A | x ∈ V ∧ ¬ring_unit(restrict_ring(field_ring(F), V), x)})",
	}, func(a *Argument, F field.FieldFact[on.F], V *Expr[Set[A]], sub, valuation Fact) {
		a.Show(
			"the non-units are a prime ideal of V, so an ideal",
			By(sub, valuation, ValuationNonUnitsPrime.Read(F).At(V), ring_ideal.PrimeIdealIdeal))
	}),
})}
