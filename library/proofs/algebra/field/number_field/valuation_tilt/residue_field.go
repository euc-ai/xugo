package valuation_tilt

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AlgebraicValuationResidueField — the non-units of a valuation ring O of the
// algebraic numbers above p form a maximal ideal, and the residue field k is
// algebraically closed, of characteristic p, and locally finite. An element
// of O outside place_ideal(O) has its inverse in O, so an ideal above
// place_ideal(O) holding such an element holds 1. A polynomial over k of
// positive degree, made monic, lifts to a monic polynomial over O; its root
// among the algebraic numbers is integral over O, hence in O, and its residue
// is a root. p lies in O with no inverse there, so p is zero in k. A finite
// set of residues lifts into one host number field K; the residues of O ∩ K
// are those of the integers of K, since an element of the localization is
// congruent to an integer modulo the prime under O, so they form a subfield
// of k that is finite with the residue field of K at that prime.
var AlgebraicValuationResidueField = algebraicValuationResidueFieldThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationResidueField",
	Key:  "prop_6e8719fd35de5d30",
	Reading: "The non-units of a valuation ring of the algebraic numbers above p " +
		"form a maximal ideal, and the residue field is an algebraically closed field " +
		"of characteristic p every finite subset of which lies in a finite subfield.",
	Build: family.Sections(Statement{
		Binders: "∀p:num. ∀O:set(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "maximal_ideal(restrict_ring(complex_ring, O), place_ideal(O)) ∧ " +
			"algebraically_closed_field_on(«k») ∧ " +
			"ring_prime_characteristic(field_ring(«k»), p) ∧ " +
			"locally_finite_field(«k»)",
		Abbrev: Abbrev{
			{Name: "k", Text: "ideal_quotient_field(restrict_ring(complex_ring, O), place_ideal(O))"},
			{Name: "π", Text: "ideal_quotient_projection(restrict_ring(complex_ring, O), place_ideal(O))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// What the definition of a valuation ring O of the algebraic numbers
			// above p gives the sections below, read once.
			valuationRing := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex).",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
				},
				Conclusion: "nat_prime(p) ∧ " +
					"complex_inv(complex_of_real(&p)) ∉ O ∧ " +
					"comm_ring_on(restrict_ring(complex_ring, O)) ∧ " +
					"prime_ideal(restrict_ring(complex_ring, O), place_ideal(O)) ∧ " +
					"O ⊆ algebraic_numbers ∧ " +
					"integrally_closed_in(restrict_ring(complex_ring, O), algebraic_numbers) ∧ " +
					"(∀K:field_ops(complex). nf_host(K) ⇒ nf_integers(K).carrier ⊆ O)",
			},
				func(a *Argument, p *Expr[Nat], O *Expr[Set[Complex]], valuation Fact) {
					clauses := readValuationRingDef(a, valuation)
					integers := a.Have(
						"O contains the integers of every number field",
						"∀K:field_ops(complex). nf_host(K) ⇒ nf_integers(K).carrier ⊆ O",
						a.ForEach(func(K *Expr[FieldOps[Complex]]) Action {
							return By(clauses.subring, clauses.total, AlgebraicValuationIntegers.At(O, K))
						}))
					a.Show(
						"p is a prime and no unit of O, a ring whose non-units form a prime "+
							"ideal, inside the algebraic numbers and integrally closed in them",
						By(
							clauses.prime,
							clauses.nonUnit,
							GroupPremises(clauses.subring, clauses.total, PlaceIdealPrime.At(O)),
							GroupPremises(clauses.subring, clauses.total, At(AlgebraicValuationIntegrallyClosed, O)),
							integers))
				})
			maximal := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex).",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
				},
				Conclusion: "maximal_ideal(restrict_ring(complex_ring, O), place_ideal(O))",
			},
				func(a *Argument, p *Expr[Nat], O *Expr[Set[Complex]], valuation Fact) {
					valuationO := readValuationRing(a, GroupPremises(valuation, At(valuationRing, p, O)))
					ringO := a.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)")
					enlarged := a.Have(
						"an ideal of O above place_ideal(O) is place_ideal(O) or holds 1",
						Statement{
							Binders: "∀J:set(complex).",
							Hypotheses: []string{
								"ring_ideal(restrict_ring(complex_ring, O), J)",
								"place_ideal(O) ⊆ J",
							},
							Conclusion: "J = place_ideal(O) ∨ complex_of_real(&1) ∈ J",
						},
						Derive(func(b *Argument) {
							J := b.FixAs[Set[Complex]]("J")
							above := b.Assume()
							unit := b.Have(
								"an element of J outside place_ideal(O) brings 1 into J",
								"∀x:complex. x ∈ J ∧ x ∉ place_ideal(O) ⇒ complex_of_real(&1) ∈ J",
								Derive(func(c *Argument) {
									x := c.FixAs[Complex]("x")
									outside := c.Assume()
									inverse := c.Have(
										"x lies in O, is not zero, and its inverse lies in O",
										"x ∈ O ∧ x ≠ complex_of_real(&0) ∧ complex_inv(x) ∈ O",
										BySets(above, outside, ring_ideal.IdealSubset, PlaceIdealDef, module_record.RestrictRingDef))
									c.Show(
										"1 = x⁻¹ · x lies in the ideal J",
										By(
											c.Have(
												"x⁻¹ · x = 1",
												"complex_inv(x) * x = complex_of_real(&1)",
												ByArith(inverse)),
											above,
											outside,
											inverse,
											ring_ideal.IdealMul.At(ringO, J, c.TermAs[Complex]("complex_inv(x)"), x),
											module_record.RestrictRingDef))
								}))
							b.Show(
								"so J is place_ideal(O) unless it holds 1",
								BySets(unit, above))
						}))
					a.Show(
						"place_ideal(O) is a proper ideal, and an ideal above it is itself or all of O",
						By(enlarged, valuationO.primeIdeal, ring_ideal.PrimeIdealDef, ring_ideal.MaximalIdealDef))
				})
			residues := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex).",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
				},
				Conclusion: "comm_ring_on(restrict_ring(complex_ring, O)) ∧ " +
					"field_on(«k») ∧ " +
					"ring_homomorphism(restrict_ring(complex_ring, O), field_ring(«k»), «π») ∧ " +
					"image(«π», O) = «k».carrier ∧ " +
					"(∀x:complex. x ∈ O ⇒ («π»(x) = «k».zero ⇔ x ∈ place_ideal(O)))",
			},
				func(a *Argument, p *Expr[Nat], O *Expr[Set[Complex]], valuation Fact) {
					valuationO := readValuationRing(a, GroupPremises(valuation, At(valuationRing, p, O)))
					ringO := a.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)")
					m := a.TermAs[Set[Complex]]("place_ideal(O)")
					ideal := a.Have(
						"place_ideal(O) is an ideal of O",
						"ring_ideal(restrict_ring(complex_ring, O), place_ideal(O))",
						By(valuationO.primeIdeal, ring_ideal.PrimeIdealIdeal))
					projection := a.Conjuncts(
						GroupPremises(valuationO.ring, ideal, quotient_ring.IdealQuotientProjection.At(ringO, m)),
						"the projection to the quotient is a ring homomorphism",
						"onto the quotient",
						"with kernel place_ideal(O)")
					kernel := a.Have(
						"an element of O has residue zero exactly when it lies in place_ideal(O)",
						"∀x:complex. x ∈ O ⇒ («π»(x) = «k».zero ⇔ x ∈ place_ideal(O))",
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("x")
							inO := b.Assume()
							b.Show(
								"the coset of x is the ideal exactly when x lies in it",
								By(
									valuationO.ring,
									ideal,
									inO,
									quotient_ring.IdealQuotientProjectionDef.At(ringO, m, x),
									quotient_ring.CosetEqIdealIff.At(ringO, m, x),
									quotient_ring.IdealQuotientFieldDef,
									module_record.RestrictRingDef))
						}))
					a.Show(
						"O is a ring whose quotient by the maximal ideal "+
							"place_ideal(O) is a field, reached from O by the projection",
						By(
							kernel,
							projection[0],
							projection[1],
							GroupPremises(
								valuationO.ring, valuation, At(maximal, p, O), quotient_ring.QuotientFieldOn.At(ringO, m)),
							quotient_ring.IdealQuotientFieldRing,
							quotient_ring.IdealQuotientFieldDef,
							quotient_ring.IdealQuotientRingDef,
							module_record.RestrictRingDef))
				})
			closed := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex).",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
				},
				Conclusion: "algebraically_closed_field_on(«k»)",
			},
				func(a *Argument, p *Expr[Nat], O *Expr[Set[Complex]], valuation Fact) {
					valuationO := readValuationRing(a, GroupPremises(valuation, At(valuationRing, p, O)))
					res := readResidueMap(a, GroupPremises(valuation, At(residues, p, O)))
					algebraicNumbers := a.TermAs[FieldOps[Complex]](
						"restrict_field(complex_field_ops, algebraic_numbers)")
					roots := a.Have(
						"every polynomial over k of positive degree has a root in k",
						Statement{
							Binders: "∀q:(num → set(complex)).",
							Hypotheses: []string{
								"polynomial_over(«k».zero, «k».carrier, q)",
								"0 < polynomial_degree(«k».zero, q)",
							},
							Conclusion: "∃x:set(complex). " +
								"    x ∈ «k».carrier ∧ polynomial_eval(«k».add, «k».zero, «k».mul, «k».one, q, x) = «k».zero",
						},
						Derive(func(b *Argument) {
							q := b.FixAs[Fun[Nat, Set[Complex]]]("q")
							given := b.Conjuncts(
								b.Assume(),
								"q is a polynomial over k",
								"of positive degree")
							nonzero := b.Have(
								"q is not the zero polynomial, whose degree is 0",
								"q ≠ vec_zero(«k».zero)",
								By(
									Normalized,
									given[1],
									polynomial.DegreeVecZero.At(b.TermAs[Set[Complex]]("«k».zero")),
									nat_order.LessThanIrrefl))
							monic := b.Conjuncts(
								GroupPremises(given[0], nonzero, polynomial.MonicMultiple.Read(res.field).At(q)),
								"q divided by its leading coefficient c is a polynomial over k",
								"which is monic",
								"of the degree of q")
							h, lift := b.ObtainAs[Fun[Nat, Complex]](
								"the monic c⁻¹ q lifts to a monic polynomial h over O of the same degree",
								"∃h:(num → complex). "+
									"    polynomial_over(complex_of_real(&0), O, h) ∧ "+
									"    polynomial_monic(complex_of_real(&0), complex_of_real(&1), h) ∧ "+
									"    polynomial_degree(complex_of_real(&0), h) = polynomial_degree(«k».zero, q) ∧ "+
									"    (λi:num. «π»(h(i))) = vec_scalar_mul(«k».mul, «k».inv(q(polynomial_degree(«k».zero, q))), q)",
								By(
									res.ring,
									res.hom,
									res.onto,
									monic[0],
									monic[1],
									monic[2],
									b.Have(
										"one is not zero in k",
										"field_ring(«k»).one ≠ field_ring(«k»).zero",
										By(res.field, field.FieldOn, field.FieldRingDef)),
									At(
										polynomial_evaluation.MonicLiftAlongHom,
										b.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)"),
										b.TermAs[module_record.RingOps[Set[Complex]]]("field_ring(«k»)"),
										b.TermAs[Fun[Complex, Set[Complex]]]("«π»"),
										b.TermAs[Fun[Nat, Set[Complex]]](
											"vec_scalar_mul(«k».mul, «k».inv(q(polynomial_degree(«k».zero, q))), q)")),
									field.FieldRingDef,
									module_record.RestrictRingDef))
							liftParts := b.Conjuncts(
								lift,
								"h is a polynomial over O",
								"h is monic",
								"of the degree of q",
								"whose residues are the coefficients of c⁻¹ q")
							rho, root := b.ObtainAs[Complex](
								"h has a root ρ among the algebraic numbers, which form an algebraically closed field",
								"∃ρ:complex. ρ ∈ algebraic_numbers ∧ polynomial_eval(complex_add, &0, complex_mul, &1, h, ρ) = &0",
								By(
									AlgebraicNumbersAlgebraicallyClosed,
									given[1],
									liftParts[2],
									valuationO.algebraic,
									liftParts[0],
									algebraic_closure.AlgebraicallyClosedDef.At(algebraicNumbers),
									polynomial.PolynomialOverMono.At(
										b.TermAs[Complex]("complex_of_real(&0)"),
										O,
										b.TermAs[Set[Complex]]("algebraic_numbers"),
										h),
									field.RestrictFieldDef,
									complex_field.ComplexFieldOpsDef))
							rootParts := b.Conjuncts(
								root,
								"ρ is an algebraic number",
								"a root of h")
							inO := b.Have(
								"ρ is integral over O, which is integrally closed, so ρ lies in O",
								"ρ ∈ O",
								By(
									Normalized,
									given[1],
									liftParts[2],
									valuationO.integrallyClosed,
									root,
									liftParts[1],
									liftParts[0],
									integral_element.IntegrallyClosedDef,
									integral_element.IntegralOverDef.At(
										b.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)"), rho),
									module_record.RestrictRingDef))
							scaledRoot := b.Have(
								"so the residue of ρ is a root of c⁻¹ q: the residue map carries h(ρ) = 0 to it",
								"polynomial_eval(«k».add, "+
									"    «k».zero, "+
									"    «k».mul, "+
									"    «k».one, "+
									"    vec_scalar_mul(«k».mul, «k».inv(q(polynomial_degree(«k».zero, q))), q), "+
									"    «π»(ρ)) = "+
									"«k».zero",
								By(
									liftParts[3],
									inO,
									rootParts[1],
									liftParts[0],
									polynomial_evaluation.EvalAlongHomomorphism.At(
										b.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)"),
										b.TermAs[module_record.RingOps[Set[Complex]]]("field_ring(«k»)"),
										b.TermAs[Fun[Complex, Set[Complex]]]("«π»"),
										h,
										rho),
									ring_homomorphism.MapZero.Read(res.hom),
									field.FieldRingDef,
									module_record.RestrictRingDef))
							lead := b.Have(
								"the leading coefficient of q is a nonzero element of k",
								"q(polynomial_degree(«k».zero, q)) ∈ «k».carrier ∧ q(polynomial_degree(«k».zero, q)) ≠ «k».zero",
								By(
									nonzero,
									given[0],
									polynomial.LeadingCoefficientNonzero.At(
										b.TermAs[Set[Complex]]("«k».zero"), b.TermAs[Set[Set[Complex]]]("«k».carrier"), q)))
							residue := b.Have(
								"the residue of ρ lies in k",
								"«π»(ρ) ∈ «k».carrier",
								By(res.onto, inO, set_basic.InImage))
							b.Take(b.TermAs[Set[Complex]]("«π»(ρ)"))
							b.Show(
								"c⁻¹ q(ρ̄) = c⁻¹ · q(ρ̄) vanishes and c⁻¹ ≠ 0, so ρ̄ is a root of q",
								ByArith(
									res.field,
									scaledRoot,
									residue,
									lead,
									given[0],
									field.RingOn.Read(res.field),
									polynomial_evaluation.EvalScalar.At(
										b.TermAs[module_record.RingOps[Set[Complex]]]("field_ring(«k»)"),
										b.TermAs[Set[Complex]]("«k».inv(q(polynomial_degree(«k».zero, q)))"),
										b.TermAs[Set[Complex]]("«π»(ρ)"),
										q),
									field.InvIn.Read(res.field),
									polynomial_evaluation.EvalIn.At(
										b.TermAs[module_record.RingOps[Set[Complex]]]("field_ring(«k»)"),
										q,
										b.TermAs[Set[Complex]]("«π»(ρ)")),
									field.FieldRingDef))
						}))
					a.Show(
						"k is a field in which every polynomial of positive degree has a root",
						By(res.field, roots, algebraic_closure.AlgebraicallyClosedFieldOn))
				})
			characteristic := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex).",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
				},
				Conclusion: "ring_prime_characteristic(field_ring(«k»), p)",
			},
				func(a *Argument, p *Expr[Nat], O *Expr[Set[Complex]], valuation Fact) {
					valuationO := readValuationRing(a, GroupPremises(valuation, At(valuationRing, p, O)))
					res := readResidueMap(a, GroupPremises(valuation, At(residues, p, O)))
					one := a.TermAs[Complex]("complex_of_real(&1)")
					pInO := a.Have(
						"p, a sum of p ones, lies in O",
						"complex_of_real(&p) ∈ O",
						By(
							At(comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(res.ring)), one, p),
							comm_ring.OneIn.Read(res.ring),
							complex_field.AddPowOne.At(p),
							module_record.RestrictRingDef))
					pInIdeal := a.Have(
						"p lies in place_ideal(O): it is in O and its inverse is not",
						"complex_of_real(&p) ∈ place_ideal(O)",
						BySets(pInO, valuationO.notUnitP, PlaceIdealDef))
					a.Show(
						"the residue map carries p, which lies in place_ideal(O), to p · 1 in k, which is therefore zero",
						By(
							valuationO.prime,
							pInO,
							pInIdeal,
							res.kernel.At(a.TermAs[Complex]("complex_of_real(&p)")),
							ring_homomorphism.RingMapNumeral.At(
								a.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)"),
								a.TermAs[module_record.RingOps[Set[Complex]]]("field_ring(«k»)"),
								a.TermAs[Fun[Complex, Set[Complex]]]("«π»"),
								p),
							res.hom,
							complex_field.AddPowOne.At(p),
							ring.PrimeCharacteristicDef,
							field.FieldRingDef,
							module_record.RestrictRingDef))
				})
			nearInteger := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex). ∀K:field_ops(complex). ∀x:complex.",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
					"nf_host(K)",
					"x ∈ O ∩ K.carrier",
				},
				Conclusion: "∃y:complex. y ∈ nf_integers(K).carrier ∧ «π»(x) = «π»(y)",
			},
				func(
					a *Argument,
					p *Expr[Nat],
					O *Expr[Set[Complex]],
					K *Expr[FieldOps[Complex]],
					x *Expr[Complex],
					valuation, host, inside Fact,
				) {
					valuationO := readValuationRing(a, GroupPremises(valuation, At(valuationRing, p, O)))
					trace := a.Conjuncts(
						GroupPremises(valuation, host, AlgebraicValuationRestriction.At(p, O, K)),
						"P, the trace of place_ideal(O) on the integers of K, is a prime of K above p",
						"O meets K in the localization at that prime",
						"the value of O on K")
					P := a.TermAs[Set[Complex]]("place_prime(O, K)")
					primeP := a.Have(
						"the trace P of place_ideal(O) is a prime of K",
						"nf_prime(K, place_prime(O, K))",
						BySets(trace[0], number_field_places.NfAboveDef.At(K, p)))
					maximalP := a.Have(
						"so P is a maximal ideal of the integers of K",
						"maximal_ideal(nf_integers(K), place_prime(O, K))",
						By(host, primeP, number_field_places.NonzeroPrimeMaximal.At(K, P)))
					a0, denominator := a.UnpackAs[Complex](
						a.Have(
							"x has an integral multiple x·a with a an integer of K outside P",
							"∃a:complex. a ∈ nf_integers(K).carrier ∧ a ∉ place_prime(O, K) ∧ x * a ∈ nf_integers(K).carrier",
							BySets(trace[1], inside, number_field_places.NfLocalizedDef.At(K, K, P))),
						"a")
					aParts := a.Conjuncts(
						denominator,
						"a is an integer of K",
						"outside P",
						"x·a is an integer of K")
					v, inverse := a.UnpackAs[Complex](
						a.Have(
							"a, outside the maximal ideal P, is invertible modulo P",
							"∃v:complex. v ∈ nf_integers(K).carrier ∧ v * a - complex_of_real(&1) ∈ place_prime(O, K)",
							By(
								Normalized,
								host,
								maximalP,
								aParts[0],
								aParts[1],
								ring_ideal.MaximalUnitModulo.At(a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)"), P, a0),
								number_field_places.IntegersCommRing.At(K),
								number_field_places.HostOperations.At(K),
								number_field_places.HostRestriction.At(K))),
						"v")
					vParts := a.Conjuncts(
						inverse,
						"v is an integer of K",
						"v·a is 1 modulo P")
					integersO := a.Have(
						"the integers of K lie in O",
						"nf_integers(K).carrier ⊆ O",
						By(host, valuationO.integers.At(K)))
					difference := a.Have(
						"x − x·a·v = −x · (v·a − 1) lies in place_ideal(O), an ideal of O holding v·a − 1",
						"x - x * a * v ∈ place_ideal(O)",
						BySets(
							a.Have(
								"x − x·a·v = −x · (v·a − 1)",
								"x - x * a * v = -x * (v * a - complex_of_real(&1))",
								ByArith()),
							valuationO.primeIdeal,
							inside,
							vParts[1],
							At(PlacePrimeDef, O, K),
							ring_ideal.IdealMul.At(
								a.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)"),
								a.TermAs[Set[Complex]]("place_ideal(O)"),
								a.TermAs[Complex]("-x"),
								a.TermAs[Complex]("v * a - complex_of_real(&1)")),
							comm_ring.NegIn.At(a.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)"), x),
							valuationO.ring,
							ring_ideal.PrimeIdealIdeal,
							module_record.RestrictRingDef,
							complex_field.ComplexRingDef))
					y := a.TermAs[Complex]("x * a * v")
					integral := a.Have(
						"x·a·v is an integer of K",
						"x * a * v ∈ nf_integers(K).carrier",
						By(
							Normalized,
							host,
							vParts[0],
							aParts[2],
							comm_ring.MulIn.At(
								a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)"), a.TermAs[Complex]("x * a"), v),
							number_field_places.IntegersCommRing.At(K),
							number_field_places.IntegerRingProjections.At(K),
							number_field_places.HostOperations.At(K)))
					a.Take(y)
					a.Show(
						"x and x·a·v differ by an element of place_ideal(O), so they have one residue",
						BySets(
							valuationO.ring,
							valuationO.primeIdeal,
							inside,
							integral,
							difference,
							integersO,
							quotient_ring.CosetEqIff.At(
								a.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)"),
								a.TermAs[Set[Complex]]("place_ideal(O)"),
								x,
								y),
							quotient_ring.IdealQuotientProjectionDef,
							ring_ideal.PrimeIdealIdeal,
							module_record.RestrictRingDef,
							complex_field.ComplexRingDef))
				})
			hostResidues := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex). ∀K:field_ops(complex).",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
					"nf_host(K)",
				},
				Conclusion: "subfield(«k», image(«π», O ∩ K.carrier)) ∧ finite(image(«π», O ∩ K.carrier))",
			},
				func(
					a *Argument,
					p *Expr[Nat],
					O *Expr[Set[Complex]],
					K *Expr[FieldOps[Complex]],
					valuation, host Fact,
				) {
					valuationO := readValuationRing(a, GroupPremises(valuation, At(valuationRing, p, O)))
					res := readResidueMap(a, GroupPremises(valuation, At(residues, p, O)))
					trace := a.Conjuncts(
						GroupPremises(valuation, host, AlgebraicValuationRestriction.At(p, O, K)),
						"P, the trace of place_ideal(O) on the integers of K, is a prime of K above p",
						"O meets K in the localization at that prime",
						"the value of O on K")
					P := a.TermAs[Set[Complex]]("place_prime(O, K)")
					cutOut := At(PlacePrimeDef, O, K)
					integersK := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
					local := a.TermAs[Set[Complex]]("O ∩ K.carrier")
					ringO := a.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)")
					fieldK := a.TermAs[module_record.RingOps[Set[Complex]]]("field_ring(«k»)")
					residue := a.TermAs[Fun[Complex, Set[Complex]]]("«π»")
					primeP := a.Have(
						"the trace P of place_ideal(O) is a prime of K",
						"nf_prime(K, place_prime(O, K))",
						BySets(trace[0], number_field_places.NfAboveDef.At(K, p)))
					integersO := a.Have(
						"the integers of K lie in O",
						"nf_integers(K).carrier ⊆ O",
						By(host, valuationO.integers.At(K)))
					integersHom := a.Have(
						"on the integers of K the residue map is a ring homomorphism",
						"ring_homomorphism(nf_integers(K), field_ring(«k»), «π»)",
						By(
							Normalized,
							host,
							res.hom,
							a.Have(
								"the integers of K form a subring of O",
								"subring(restrict_ring(complex_ring, O), nf_integers(K).carrier)",
								By(
									host,
									integersO,
									comm_ring.SubringRingOn.Read(res.ring).At(integersK),
									module_record.RestrictRingTwice.At(
										a.TermAs[module_record.RingOps[Complex]]("complex_ring"), O, integersK),
									number_field_places.HostRestriction.At(K),
									number_field_places.IntegersCommRing.At(K),
									module_record.RestrictRingDef)),
							ring_homomorphism.RingHomRestrictSource.At(ringO, fieldK, residue, integersK),
							module_record.RestrictRingTwice.At(
								a.TermAs[module_record.RingOps[Complex]]("complex_ring"), O, integersK),
							number_field_places.HostRestriction.At(K)))
					finiteIntegers := a.Have(
						"the residues of the integers of K are finitely many: their kernel there is P, of finite index",
						"finite(image(«π», nf_integers(K).carrier))",
						By(
							host,
							a.Have(
								"an integer of K has residue zero exactly when it lies in P",
								"∀x:complex. x ∈ nf_integers(K).carrier ⇒ («π»(x) = field_ring(«k»).zero ⇔ x ∈ place_prime(O, K))",
								BySets(res.kernel, integersO, cutOut, field.FieldRingDef)),
							primeP,
							a.Have(
								"P lies in the integers of K",
								"place_prime(O, K) ⊆ nf_integers(K).carrier",
								BySets(cutOut)),
							integersHom,
							quotient_ring.ImageCountByKernel.At(
								a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)"), fieldK, residue, P),
							number_field_places.ResidueField.At(K, P),
							quotient_ring.IdealQuotientFieldDef))
					localSubring := a.Have(
						"O ∩ K, the localization of the integers of K at P, is a subring of O",
						"subring(restrict_ring(complex_ring, O), O ∩ K.carrier)",
						BySets(
							res.ring,
							a.Have(
								"it is a subring of ℂ",
								"subring(complex_ring, O ∩ K.carrier)",
								By(
									Normalized,
									host,
									trace[1],
									primeP,
									a.Have(
										"K lies in ℂ",
										"K.carrier ⊆ complex_ring.carrier",
										BySets()),
									relative_primes.LocalizationSubring.At(K, P),
									number_field_places.HostRestriction.At(K),
									comm_ring.SubringOfRestrict.At(
										a.TermAs[module_record.RingOps[Complex]]("complex_ring"),
										a.TermAs[Set[Complex]]("K.carrier"),
										local))),
							comm_ring.SubringRingOn.Read(res.ring).At(local),
							comm_ring.SubringRingOn.Read(complex_field.CommRingOn).At(local),
							module_record.RestrictRingTwice.At(
								a.TermAs[module_record.RingOps[Complex]]("complex_ring"), O, local),
							module_record.RestrictRingDef))
					imageSubring := a.Have(
						"so its residues form a subring of k",
						"subring(field_ring(«k»), image(«π», O ∩ K.carrier))",
						By(localSubring, res.hom, ring_homomorphism.SubringImage.At(ringO, fieldK, residue, local)))
					inverses := a.Have(
						"the residue of an element x of O ∩ K has its inverse among these residues",
						"∀x:complex. x ∈ O ∩ K.carrier ⇒ «k».inv(«π»(x)) ∈ image(«π», O ∩ K.carrier)",
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("x")
							inside := b.Assume()
							b.Cases(b.TermAs[Bool]("x ∈ place_ideal(O)"))
							b.When(
								"x lies in place_ideal(O): its residue is zero, whose inverse in k is zero",
								func(c *Argument, inIdeal Fact) {
									c.Show(
										"zero is the residue of zero",
										By(
											res.field,
											c.Have(
												"the residue of x is zero",
												"«π»(x) = «k».zero",
												By(res.kernel.At(x), inIdeal, inside, set_basic.InInter)),
											imageSubring,
											field.FieldOn.At(c.TermAs[FieldOps[Set[Complex]]]("«k»")),
											comm_ring.SubringDef.At(fieldK, c.TermAs[Set[Set[Complex]]]("image(«π», O ∩ K.carrier)")),
											field.FieldRingDef.At(c.TermAs[FieldOps[Set[Complex]]]("«k»"))))
								})
							b.Otherwise(
								"x lies outside place_ideal(O): x⁻¹ lies in O ∩ K, and its residue is the inverse of that of x",
								func(c *Argument, outside Fact) {
									unit := c.Have(
										"x is a nonzero element of O ∩ K whose inverse lies in O",
										"x ∈ O ∧ x ∈ K.carrier ∧ x ≠ complex_of_real(&0) ∧ complex_inv(x) ∈ O",
										BySets(outside, inside, PlaceIdealDef))
									invK := c.Have(
										"x⁻¹ lies in the field K",
										"complex_inv(x) ∈ K.carrier",
										By(
											Normalized,
											host,
											unit,
											number_field_places.IntegersSubring.At(K),
											field.InvIn.At(K, x),
											number_field_places.HostRestriction.At(K)))
									product := c.Have(
										"the residues of x⁻¹ and x multiply to 1",
										"«k».mul(«π»(complex_inv(x)), «π»(x)) = «k».one",
										By(
											c.Have(
												"x⁻¹ · x = 1",
												"complex_inv(x) * x = complex_of_real(&1)",
												ByArith(unit)),
											unit,
											ring_homomorphism.MapMul.At(ringO, fieldK, residue, c.TermAs[Complex]("complex_inv(x)"), x),
											ring_homomorphism.MapOne.At(ringO, fieldK, residue),
											res.hom,
											field.FieldRingDef,
											module_record.RestrictRingDef,
											complex_field.ComplexRingDef))
									c.Show(
										"so the inverse of the residue of x is the residue of x⁻¹, which lies in O ∩ K",
										BySets(
											product,
											invK,
											unit,
											res.field,
											field.InvLeftUniqueOn.At(
												c.TermAs[FieldOps[Set[Complex]]]("«k»"),
												c.TermAs[Set[Complex]]("«π»(complex_inv(x))"),
												c.TermAs[Set[Complex]]("«π»(x)")),
											ring_homomorphism.MapIn.At(ringO, fieldK, residue, c.TermAs[Complex]("complex_inv(x)")),
											ring_homomorphism.MapIn.At(ringO, fieldK, residue, x),
											res.hom,
											field.FieldRingDef,
											module_record.RestrictRingDef,
											set_basic.InImage))
								})
						}))
					subfield := a.Have(
						"the residues of O ∩ K form a subring of k closed under inverses: a subfield",
						"subfield(«k», image(«π», O ∩ K.carrier))",
						By(
							a.Have(
								"inverses of residues of O ∩ K are residues of O ∩ K",
								"∀y:set(complex). y ∈ image(«π», O ∩ K.carrier) ⇒ «k».inv(y) ∈ image(«π», O ∩ K.carrier)",
								Derive(func(b *Argument) {
									y := b.FixAs[Set[Complex]]("y")
									residueY := b.Assume()
									x, isResidue := b.ObtainAs[Complex](
										"y is the residue of some x in O ∩ K",
										"∃x:complex. y = «π»(x) ∧ x ∈ O ∩ K.carrier",
										By(residueY, set_basic.InImage.At(residue, local, y)))
									b.Show(
										"so its inverse is a residue of O ∩ K",
										By(isResidue, inverses.At(x)))
								})),
							imageSubring,
							field.SubfieldDef.At(
								a.TermAs[FieldOps[Set[Complex]]]("«k»"),
								a.TermAs[Set[Set[Complex]]]("image(«π», O ∩ K.carrier)")),
							comm_ring.SubringDef.At(fieldK, a.TermAs[Set[Set[Complex]]]("image(«π», O ∩ K.carrier)")),
							field.FieldRingDef.At(a.TermAs[FieldOps[Set[Complex]]]("«k»"))))
					near := a.Have(
						"every element of O ∩ K has the residue of an integer of K",
						"∀x:complex. x ∈ O ∩ K.carrier ⇒ ∃y:complex. y ∈ nf_integers(K).carrier ∧ «π»(x) = «π»(y)",
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("x")
							inside := b.Assume()
							b.Show(
								"x is congruent to an integer of K modulo place_ideal(O)",
								By(valuation, host, inside, At(nearInteger, p, O, K, x)))
						}))
					within := a.Have(
						"so the residues of O ∩ K are residues of integers of K",
						"image(«π», O ∩ K.carrier) ⊆ image(«π», nf_integers(K).carrier)",
						BySets(near))
					a.Show(
						"so they form a finite subfield of k",
						By(
							finiteIntegers,
							subfield,
							within,
							finite_set.FiniteSubset.At(
								a.TermAs[Set[Set[Complex]]]("image(«π», O ∩ K.carrier)"),
								a.TermAs[Set[Set[Complex]]]("image(«π», nf_integers(K).carrier)"))))
				})
			locallyFinite := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex).",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
				},
				Conclusion: "locally_finite_field(«k»)",
			},
				func(a *Argument, p *Expr[Nat], O *Expr[Set[Complex]], valuation Fact) {
					valuationO := readValuationRing(a, GroupPremises(valuation, At(valuationRing, p, O)))
					res := readResidueMap(a, GroupPremises(valuation, At(residues, p, O)))
					finitely := a.Have(
						"every finite set S of residues lies in a finite subfield of k",
						Statement{
							Binders: "∀S:set(set(complex)).",
							Hypotheses: []string{
								"finite(S)",
								"S ⊆ «k».carrier",
							},
							Conclusion: "∃E:set(set(complex)). subfield(«k», E) ∧ finite(E) ∧ S ⊆ E",
						},
						Derive(func(b *Argument) {
							S := b.FixAs[Set[Set[Complex]]]("S")
							given := b.Conjuncts(
								b.Assume(),
								"S is finite",
								"S consists of residues")
							lifts := b.Have(
								"every residue in S is the residue of an element of O",
								"∀s:set(complex). s ∈ S ⇒ ∃c:complex. c ∈ O ∧ «π»(c) = s",
								Derive(func(c *Argument) {
									s := c.FixAs[Set[Complex]]("s")
									inS := c.Assume()
									c.Show(
										"s is a residue, and every residue is that of an element of O",
										By(
											res.onto,
											inS,
											given[1],
											set_basic.InImage.At(c.TermAs[Fun[Complex, Set[Complex]]]("«π»"), O, s),
											set_basic.SubsetDef))
								}))
							g, chosen := b.ObtainAs[Fun[Set[Complex], Complex]](
								"choose a lift g(s) in O of each residue s in S",
								"∃g:(set(complex) → complex). ∀s:set(complex). s ∈ S ⇒ g(s) ∈ O ∧ «π»(g(s)) = s",
								By(lifts))
							K, host := b.ObtainAs[FieldOps[Complex]](
								"the finitely many lifts, algebraic numbers, lie in one Galois number field K",
								"∃K:field_ops(complex). nf_galois(K) ∧ image(g, S) ⊆ K.carrier",
								By(
									b.Have(
										"the lifts are algebraic numbers",
										"image(g, S) ⊆ algebraic_numbers",
										BySets(chosen, valuationO.algebraic)),
									given[0],
									AlgebraicNumbersGaloisHost,
									finite_set.FiniteImage.At(g, S)))
							hostParts := b.Conjuncts(
								host,
								"K is a Galois number field",
								"holding the lifts")
							b.Take(b.TermAs[Set[Set[Complex]]]("image(«π», O ∩ K.carrier)"))
							b.Show(
								"the residues of O ∩ K form a finite subfield of k holding S",
								By(
									valuation,
									b.Have(
										"K is a host number field",
										"nf_host(K)",
										By(hostParts[0], number_field_places.NfGaloisDef.At(K))),
									b.Have(
										"each s in S is the residue of its lift, which lies in O ∩ K",
										"S ⊆ image(«π», O ∩ K.carrier)",
										Unfold(set_basic.SubsetDef),
										Derive(func(c *Argument) {
											s := c.FixAs[Set[Complex]]("s")
											inS := c.Assume()
											c.Show(
												"g(s) lies in O and in K, and its residue is s",
												By(
													chosen.At(s),
													inS,
													c.Have(
														"g(s) lies in K",
														"g(s) ∈ K.carrier",
														BySets(inS, hostParts[1])),
													set_basic.InInter,
													set_basic.InImage.At(
														c.TermAs[Fun[Complex, Set[Complex]]]("«π»"),
														c.TermAs[Set[Complex]]("O ∩ K.carrier"),
														s)))
										})),
									At(hostResidues, p, O, K)))
						}))
					a.Show(
						"k is a field each finite subset of which lies in a finite subfield",
						By(
							res.field,
							finitely,
							finite_field.LocallyFiniteFieldDef.At(a.TermAs[FieldOps[Set[Complex]]]("«k»"))))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				p *Expr[Nat],
				O *Expr[Set[Complex]],
				valuation Fact,
			) {
				a.Show(
					"place_ideal(O) is maximal, and k is algebraically closed, of characteristic p and locally finite",
					By(
						valuation,
						At(maximal, p, O),
						At(closed, p, O),
						At(characteristic, p, O),
						At(locallyFinite, p, O)))
			})
		}),
})}

// valuationRingParts is what the valuationRing section of
// AlgebraicValuationResidueField reads off a valuation ring O above p.
type valuationRingParts struct {
	prime, notUnitP, ring, primeIdeal, algebraic, integrallyClosed, integers Fact
}

// readValuationRing reads the valuationRing section's conclusion as its parts.
func readValuationRing(a *Argument, facts Fact) valuationRingParts {
	parts := a.Conjuncts(
		facts,
		"p is prime",
		"p is not a unit of O",
		"O is a ring under the operations of ℂ",
		"place_ideal(O) is a prime ideal of O",
		"O lies in the algebraic numbers",
		"O is integrally closed in them",
		"O contains the integers of every number field")
	return valuationRingParts{
		prime:            parts[0],
		notUnitP:         parts[1],
		ring:             parts[2],
		primeIdeal:       parts[3],
		algebraic:        parts[4],
		integrallyClosed: parts[5],
		integers:         parts[6],
	}
}

// residueMapParts is the residues section of AlgebraicValuationResidueField
// read apart: the ring O, the residue field k and the residue map onto it.
type residueMapParts struct {
	ring, field, hom, onto, kernel Fact
}

// readResidueMap reads the residues section's conclusion as its parts.
func readResidueMap(a *Argument, facts Fact) residueMapParts {
	parts := a.Conjuncts(
		facts,
		"O is a ring under the operations of ℂ",
		"k is a field",
		"the residue map is a ring homomorphism onto k",
		"every residue is the residue of an element of O",
		"the residue of an element of O is zero exactly when it lies in place_ideal(O)")
	return residueMapParts{
		ring:   parts[0],
		field:  parts[1],
		hom:    parts[2],
		onto:   parts[3],
		kernel: parts[4],
	}
}
