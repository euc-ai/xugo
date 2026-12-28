package galois_primes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// UnramifiedFrobenius — at a prime W above a prime p unramified in a number
// field E Galois over the rationals, exactly one element g of the Galois
// group G satisfies g(x) ≡ x^p modulo W on the integers; its order is the
// residue degree f, its powers below f are the stabilizer of W, and its
// conjugate by h is the element of the prime h(W). Over the rational
// subfield, g is a Frobenius element of W; on the residues gᵏ acts as
// z ↦ z^(pᵏ), and the residue field has p^f elements.
var UnramifiedFrobenius = unramifiedFrobeniusThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedFrobenius",
	Key:  "prop_80517489b691b9d5",
	Reading: "At a prime W above an unramified p in a number field Galois over the " +
		"rationals there is exactly one element g of the Galois group with g(x) ≡ x^p modulo W " +
		"on the integers. It generates the stabilizer of W, a cyclic group whose order is the " +
		"residue degree, and the element attached to the prime h(W) is the conjugate h g h⁻¹.",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀p:num. ∀W:set(complex).",
		Hypotheses: []string{
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"W ∈ nf_above(E, p)",
		},
		Conclusion: "∃g:permutation(complex). " +
			"    g ∈ nf_group(E).carrier ∧ " +
			"    «frobenius»(g, W) ∧ " +
			"    (∀h:permutation(complex). h ∈ nf_group(E).carrier ∧ «frobenius»(h, W) ⇒ h = g) ∧ " +
			"    {h:permutation(complex) | h ∈ nf_group(E).carrier ∧ image(permutation_map(h), W) = W} = " +
			"    {monoid_pow(nf_group(E).mul, nf_group(E).one, g, k) | k:num | k < nf_f(E, W)} ∧ " +
			"    (∀k:num. " +
			"        monoid_pow(nf_group(E).mul, nf_group(E).one, g, k) = nf_group(E).one ⇔ " +
			"        nf_f(E, W) ∣ k) ∧ " +
			"    (∀h:permutation(complex). " +
			"        h ∈ nf_group(E).carrier ⇒ " +
			"        «frobenius»(nf_group(E).mul(nf_group(E).mul(h, g), nf_group(E).inv(h)), " +
			"            image(permutation_map(h), W)))",
		Abbrev: Abbrev{
			{Name: "frobenius", Text: "λσ:permutation(complex). λV:set(complex). ∀x:complex. " +
				"    x ∈ nf_integers(E).carrier ⇒ permutation_map(σ, x) - monoid_pow(complex_mul, &1, x, p) ∈ V"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The residue field at W has p^f elements, which the power maps
		// z ↦ z^(p^d) fixing every residue detect.
		residues := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀p:num. ∀W:set(complex).",
			Hypotheses: []string{
				"nf_host(E)",
				"nat_prime(p)",
				"W ∈ nf_above(E, p)",
			},
			Conclusion: "(∀x:complex. x ∈ nf_integers(E).carrier ⇒ «fixed»(nf_f(E, W), x)) ∧ " +
				"(∀d:num. 0 < d ∧ (∀x:complex. x ∈ nf_integers(E).carrier ⇒ «fixed»(d, x)) ⇒ nf_f(E, W) ≤ d)",
			Abbrev: Abbrev{
				{Name: "fixed", Text: "λn:num. λx:complex. " +
					"    monoid_pow(ideal_quotient_field(nf_integers(E), W).mul, " +
					"        ideal_quotient_field(nf_integers(E), W).one, " +
					"        ideal_quotient_projection(nf_integers(E), W, x), " +
					"        p ^ n) = " +
					"    ideal_quotient_projection(nf_integers(E), W, x)"},
			},
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			p *Expr[Nat],
			W *Expr[Set[Complex]],
			host, prime, above Fact,
		) {
			integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
			quotient := a.TermAs[module_record.RingOps[Set[Complex]]]("ideal_quotient_ring(nf_integers(E), W)")
			reduce := a.TermAs[Fun[Complex, Set[Complex]]]("ideal_quotient_projection(nf_integers(E), W)")
			primeW := a.Have(
				"W is a prime of E",
				"nf_prime(E, W)",
				BySets(above, number_field_places.NfAboveDef.At(E, p)))
			field := a.Conjuncts(
				GroupPremises(host, primeW, number_field_places.ResidueField.At(E, W)),
				"the residues at W form a field",
				"a finite one",
				"whose size is the norm of W")
			size := a.Have(
				"of p^f elements, p being the prime under W",
				"card(ideal_quotient_field(nf_integers(E), W).carrier) = p ^ nf_f(E, W)",
				By(host, prime, above, primeW, field[2], number_field_places.ResidueDegree.At(E, W)))
			twoLe := a.Have(
				"p is at least 2",
				"2 ≤ p",
				By(prime, nat_prime.PrimeAtLeastTwo.At(p)))
			ring := a.Have(
				"the integers of E form a commutative ring",
				"comm_ring_on(nf_integers(E))",
				By(host, number_field_places.IntegersCommRing.At(E)))
			ideal := a.Have(
				"in which W is an ideal",
				"ring_ideal(nf_integers(E), W)",
				By(host, primeW, number_field_places.NonzeroPrimeIdeal.At(E, W)))
			reduction := a.Conjuncts(
				GroupPremises(ideal, quotient_ring.IdealQuotientProjection.Read(ring).At(W)),
				"reduction modulo W is a ring homomorphism",
				"onto the residues",
				"with kernel W")
			fermat := a.Have(
				"every residue is fixed by the p^f-th power map, the residue field having p^f elements",
				"∀x:complex. x ∈ nf_integers(E).carrier ⇒ «fixed»(nf_f(E, W), x)",
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					xIn := b.Assume()
					residue := b.TermAs[Set[Complex]]("ideal_quotient_projection(nf_integers(E), W, x)")
					b.Show(
						"a finite field is fixed by the power map at its size",
						By(
							field[1],
							size,
							xIn,
							reduction[0],
							ring_homomorphism.MapIn.At(integers, quotient, reduce, x),
							finite_field.FiniteFieldFixedByFrobenius.Read(field[0]).AsFact().At(residue)))
				}))
			least := a.Have(
				"a p^d-th power map with d > 0 fixing every residue has d ≥ f",
				"∀d:num. 0 < d ∧ (∀x:complex. x ∈ nf_integers(E).carrier ⇒ «fixed»(d, x)) ⇒ nf_f(E, W) ≤ d",
				Derive(func(b *Argument) {
					d := b.FixAs[Nat]("d")
					given := b.Conjuncts(
						b.Assume(),
						"d is positive",
						"the p^d-th power map fixes every residue")
					roots := b.Have(
						"so every residue is a root of X^(p^d) - X",
						Statement{
							Binders:    "∀z:set(complex).",
							Hypotheses: []string{"z ∈ ideal_quotient_field(nf_integers(E), W).carrier"},
							Conclusion: "z ∈ finite_constants(field_ring(ideal_quotient_field(nf_integers(E), W)), p, d)",
						},
						Derive(func(c *Argument) {
							z := c.FixAs[Set[Complex]]("z")
							zIn := c.Assume()
							y, lifted := c.ObtainAs[Complex](
								"z is the residue of an integer y",
								"∃y:complex. y ∈ nf_integers(E).carrier ∧ z = ideal_quotient_projection(nf_integers(E), W, y)",
								By(
									reduction[1],
									zIn,
									set_basic.InImage.At(
										reduce,
										c.TermAs[Set[Complex]]("nf_integers(E).carrier"),
										z)))
							lift := c.Conjuncts(
								lifted,
								"y is an integer",
								"z is its residue")
							c.Show(
								"which the p^d-th power map fixes",
								Simp(Fwd(finite_field.FiniteConstantsDef)),
								By(lift[0], lift[1], zIn, given[1].At(y)))
						}))
					inside := b.Have(
						"the residue field lies among those roots",
						"ideal_quotient_field(nf_integers(E), W).carrier ⊆ "+
							"finite_constants(field_ring(ideal_quotient_field(nf_integers(E), W)), p, d)",
						BySets(roots))
					large := b.Have(
						"p^d exceeds 1",
						"1 < p ^ d",
						ByArith(given[0], twoLe, nat_order.LessThanPow.At(p, b.TermAs[Nat]("0"), d)))
					bound := b.Conjuncts(
						GroupPremises(large, finite_field.FiniteConstantsBound.Read(field[0]).At(p, d)),
						"there are finitely many roots",
						"at most p^d of them")
					constants := b.TermAs[Set[Set[Complex]]](
						"finite_constants(field_ring(ideal_quotient_field(nf_integers(E), W)), p, d)")
					count := b.Have(
						"so the residue field has at most p^d elements",
						"card(ideal_quotient_field(nf_integers(E), W).carrier) ≤ "+
							"card(finite_constants(field_ring(ideal_quotient_field(nf_integers(E), W)), p, d))",
						By(
							bound[0],
							inside,
							cardinality.CardSubset.At(
								b.TermAs[Set[Set[Complex]]]("ideal_quotient_field(nf_integers(E), W).carrier"),
								constants)))
					b.Show(
						"so p^f ≤ p^d, and f ≤ d as p > 1",
						ByArith(size, count, bound[1], twoLe, nat_order.LessThanPow.At(p, d, b.TermAs[Nat]("nf_f(E, W)"))))
				}))
			a.Show(
				"the residue field has p^f elements, which gives both",
				By(fermat, least))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			p *Expr[Nat],
			W *Expr[Set[Complex]],
			galois, unramified, above Fact,
		) {
			integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
			quotient := a.TermAs[module_record.RingOps[Set[Complex]]]("ideal_quotient_ring(nf_integers(E), W)")
			reduce := a.TermAs[Fun[Complex, Set[Complex]]]("ideal_quotient_projection(nf_integers(E), W)")
			G := a.TermAs[group.GroupOps[symmetric_group.Permutation[Complex]]]("nf_group(E)")
			f := a.TermAs[Nat]("nf_f(E, W)")
			overQ := a.Conjuncts(
				a.Unfolded(galois, number_field_places.NfGaloisDef),
				"E is a number field inside ℂ",
				"Galois over the rationals")
			unramifiedP := a.Conjuncts(
				a.Unfolded(unramified, number_field_places.NfUnramifiedDef),
				"p is prime",
				"every prime of E above p has ramification index one")
			F, P0, rational := a.Unpack2As[FieldOps[Complex], Set[Complex]](
				GroupPremises(overQ[0], unramifiedP[0], relative_primes.RationalPrimeFibre.At(E, p)),
				"F",
				"P₀")
			base := a.Conjuncts(
				rational,
				"E extends F",
				"F is the field of rationals",
				"P₀ is a prime of F",
				"with ramification index one",
				"of norm p",
				"the primes of E above P₀ are those above p")
			chosen := a.Have(
				"W lies above P₀",
				"W ∈ nf_fibre(F, E, P₀)",
				By(Normalized, above, base[5]))
			galoisF := a.Have(
				"E is Galois over F",
				"galois_over(E, F.carrier, E.carrier)",
				By(Normalized, overQ[1], base[1]))
			unramifiedW := a.Have(
				"W has relative ramification index one over P₀",
				"nf_rel_e(F, E, P₀, W) = 1",
				ByArith(above, unramifiedP[1].At(W), base[3], number_field_places.NfRelEDef.At(F, E, P0, W)))
			s := ReadGaloisSetting(
				a,
				GroupPremises(base[0], base[2], galoisF, GaloisPrimeSetting.At(F, E, P0)))
			sameGroup := a.Have(
				"the Galois group of E is its group over F",
				"nf_group(E) = nf_relative_group(F, E)",
				By(base[1], number_field_places.NfGroupDef.At(E), number_field_places.NfRelativeGroupDef.At(F, E)))
			groupE := a.Have(
				"which is a group",
				"group_on(nf_group(E))",
				By(Normalized, sameGroup, s.Group))
			operations := a.Have(
				"whose unit is the identity, whose inverse is the inverse permutation, and which composes as maps",
				"nf_group(E).one = permutation_identity ∧ "+
					"nf_group(E).inv = permutation_inverse ∧ "+
					"nf_group(E).mul = permutation_compose",
				By(sameGroup, s.Unit, s.Inverse, s.Composition))
			ring := a.Have(
				"the integers of E form a commutative ring",
				"comm_ring_on(nf_integers(E))",
				By(s.Domain, integral_domain.Ring.At(integers)))
			ideal := a.Have(
				"in which W is an ideal, a maximal one",
				"ring_ideal(nf_integers(E), W)",
				By(chosen, s.FibrePrimes, ring_ideal.MaximalIdealIdeal.At(integers, W)))
			reduction := a.Have(
				"reduction modulo W is a ring homomorphism",
				"ring_homomorphism(nf_integers(E), "+
					"    ideal_quotient_ring(nf_integers(E), W), "+
					"    ideal_quotient_projection(nf_integers(E), W))",
				By(ideal, quotient_ring.ProjectionHomomorphism.Read(ring).At(W)))
			residueMonoid := a.Have(
				"the residues at W multiply as a commutative monoid",
				"comm_monoid_on(ideal_quotient_field(nf_integers(E), W).carrier, "+
					"    ideal_quotient_field(nf_integers(E), W).mul, "+
					"    ideal_quotient_field(nf_integers(E), W).one)",
				By(ideal, quotient_ring.QuotientRingOn.Read(ring).At(W), comm_ring.MulMonoidOn))
			homomorphisms := a.Have(
				"every element of G is a ring homomorphism of the integers",
				Statement{
					Binders:    "∀σ:permutation(complex).",
					Hypotheses: []string{"σ ∈ nf_group(E).carrier"},
					Conclusion: "ring_homomorphism(nf_integers(E), nf_integers(E), permutation_map(σ))",
				},
				By(sameGroup, base[1], s.Automorphisms, ring_homomorphism.RingIsomorphismDef))

			action := a.Conjuncts(
				GroupPremises(base[0], base[2], chosen, galoisF, GaloisPrimeAction.At(F, E, P0, W)),
				"G permutes the primes over P₀ transitively",
				"the decomposition group of W has order e·f",
				"its inertia group has order e",
				"W has a Frobenius element",
				"residue automorphisms lift to the decomposition group")
			g, isFrobenius := a.ObtainAs[symmetric_group.Permutation[Complex]](
				"let g be a Frobenius element of W",
				"∃g:permutation(complex). nf_frobenius(F, E, P₀, W, g)",
				By(Normalized, action[3]))
			frobenius := a.Conjuncts(
				a.Unfolded(isFrobenius, number_field_places.NfFrobeniusDef),
				"g lies in the decomposition group of W",
				"g raises the integers to the power N(P₀) modulo W")
			decomposition := a.Have(
				"so g lies in G and fixes W",
				"g ∈ nf_group(E).carrier ∧ image(permutation_map(g), W) = W",
				BySets(frobenius[0], base[1], number_field_places.NfStabilizerDef.At(F, E, W)))
			congruence := a.Have(
				"and, P₀ having norm p, g(x) ≡ x^p modulo W on the integers",
				"«frobenius»(g, W)",
				By(Normalized, frobenius[1], base[4]))

			pthPower := a.Have(
				"an element of G satisfying the congruence raises residues at W to the p-th power",
				Statement{
					Binders: "∀σ:permutation(complex). ∀y:complex.",
					Hypotheses: []string{
						"σ ∈ nf_group(E).carrier",
						"«frobenius»(σ, W)",
						"y ∈ nf_integers(E).carrier",
					},
					Conclusion: "ideal_quotient_projection(nf_integers(E), W, permutation_map(σ, y)) = " +
						"monoid_pow(ideal_quotient_field(nf_integers(E), W).mul, " +
						"    ideal_quotient_field(nf_integers(E), W).one, " +
						"    ideal_quotient_projection(nf_integers(E), W, y), " +
						"    p)",
				},
				Derive(func(b *Argument) {
					b.FixAs[symmetric_group.Permutation[Complex]]("σ")
					y := b.FixAs[Complex]("y")
					given := b.Conjuncts(
						b.Assume(),
						"σ lies in G",
						"σ satisfies the congruence",
						"y is an integer")
					σMap := b.TermAs[Fun[Complex, Complex]]("permutation_map(σ)")
					image := b.Have(
						"σ(y) is an integer",
						"permutation_map(σ, y) ∈ nf_integers(E).carrier",
						By(given[0], given[2], homomorphisms, ring_homomorphism.MapIn.At(integers, integers, σMap, y)))
					power := b.Have(
						"and so is y^p",
						"monoid_pow(complex_mul, &1, y, p) ∈ nf_integers(E).carrier",
						By(ring, given[2], s.One, s.Mul, comm_ring.MulMonoidOn, comm_monoid.PowIn))
					b.Show(
						"σ(y) and y^p agree modulo W, and reduction keeps powers",
						CalcEq(
							Leg(
								b.TermAs[Set[Complex]](
									"ideal_quotient_projection(nf_integers(E), W, monoid_pow(complex_mul, &1, y, p))"),
								"σ(y) - y^p lies in W",
								Simp(Fwd(quotient_ring.IdealQuotientProjectionDef)),
								By(
									given[1].At(y),
									given[2],
									ring,
									ideal,
									s.Sub,
									image,
									power,
									quotient_ring.CosetEqIff.Read(ring).AsFact().At(
										W,
										b.TermAs[Complex]("permutation_map(σ, y)"),
										b.TermAs[Complex]("monoid_pow(complex_mul, &1, y, p)")))),
							FinalLeg(
								"reduction is a ring homomorphism",
								By(s.One, s.Mul, given[2], At(ring_homomorphism.RingMapPower.Read(reduction), p, y)))))
				}))

			order := a.Have(
				"g has order f: gᵏ acts on the residues as z ↦ z^(pᵏ), and the residue field has p^f elements",
				"group_element_order(nf_group(E), g) = nf_f(E, W)",
				Derive(func(b *Argument) {
					powers := b.Have(
						"gᵏ raises residues at W to the power pᵏ",
						Statement{
							Binders:    "∀k:num. ∀y:complex.",
							Hypotheses: []string{"y ∈ nf_integers(E).carrier"},
							Conclusion: "ideal_quotient_projection(nf_integers(E), " +
								"    W, " +
								"    permutation_map(monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), y)) = " +
								"monoid_pow(ideal_quotient_field(nf_integers(E), W).mul, " +
								"    ideal_quotient_field(nf_integers(E), W).one, " +
								"    ideal_quotient_projection(nf_integers(E), W, y), " +
								"    p ^ k)",
						},
						Derive(func(c *Argument) {
							c.Induct("k")
							c.Base(
								"g⁰ is the identity and p⁰ = 1",
								func(d *Argument) {
									y := d.FixAs[Complex]("y")
									yIn := d.Assume()
									residue := d.TermAs[Set[Complex]]("ideal_quotient_projection(nf_integers(E), W, y)")
									d.Show(
										"the identity fixes y, and the first power of a residue is itself",
										By(
											Normalized,
											yIn,
											operations,
											reduction,
											comm_monoid.MonoidPowDef,
											symmetric_group.MapIdentity.At(y),
											nat_arith.NatPow,
											ring_homomorphism.MapIn.At(integers, quotient, reduce, y),
											comm_monoid.PowOneOn.Read(residueMonoid).AsFact().At(residue)))
								})
							c.Step(
								"gᵏ⁺¹ is g after gᵏ, and g raises residues to the p-th power",
								func(d *Argument, ih Fact) {
									y := d.FixAs[Complex]("y")
									yIn := d.Assume()
									σ := d.TermAs[symmetric_group.Permutation[Complex]](
										"monoid_pow(nf_group(E).mul, nf_group(E).one, g, k)")
									σMap := d.TermAs[Fun[Complex, Complex]](
										"permutation_map(monoid_pow(nf_group(E).mul, nf_group(E).one, g, k))")
									σy := d.TermAs[Complex]("permutation_map(monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), y)")
									residue := d.TermAs[Set[Complex]]("ideal_quotient_projection(nf_integers(E), W, y)")
									inG := d.Have(
										"gᵏ lies in G",
										"monoid_pow(nf_group(E).mul, nf_group(E).one, g, k) ∈ nf_group(E).carrier",
										By(decomposition, group.PowIn.Read(groupE).AsFact().At(g, d.TermAs[Nat]("k"))))
									image := d.Have(
										"so gᵏ(y) is an integer",
										"permutation_map(monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), y) ∈ nf_integers(E).carrier",
										By(inG, yIn, homomorphisms, ring_homomorphism.MapIn.At(integers, integers, σMap, y)))
									exponent := d.Have(
										"pᵏ · p = pᵏ⁺¹",
										"p ^ k * p = p ^ suc(k)",
										ByArith(nat_arith.NatPow))
									d.Show(
										"apply g to gᵏ(y)",
										CalcEq(
											Leg(
												d.TermAs[Set[Complex]]("ideal_quotient_projection(nf_integers(E), "+
													"    W, "+
													"    permutation_map(g, permutation_map(monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), y)))"),
												"gᵏ⁺¹ is g after gᵏ",
												By(operations, comm_monoid.MonoidPowDef, symmetric_group.MapCompose.At(g, σ, y))),
											Leg(
												d.TermAs[Set[Complex]]("monoid_pow(ideal_quotient_field(nf_integers(E), W).mul, "+
													"    ideal_quotient_field(nf_integers(E), W).one, "+
													"    ideal_quotient_projection(nf_integers(E), "+
													"        W, "+
													"        permutation_map(monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), y)), "+
													"    p)"),
												"g raises the residue of gᵏ(y) to the p-th power",
												By(decomposition, congruence, image, pthPower.At(g, σy))),
											Leg(
												d.TermAs[Set[Complex]]("monoid_pow(ideal_quotient_field(nf_integers(E), W).mul, "+
													"    ideal_quotient_field(nf_integers(E), W).one, "+
													"    monoid_pow(ideal_quotient_field(nf_integers(E), W).mul, "+
													"        ideal_quotient_field(nf_integers(E), W).one, "+
													"        ideal_quotient_projection(nf_integers(E), W, y), "+
													"        p ^ k), "+
													"    p)"),
												"by induction gᵏ raises residues to the power pᵏ",
												By(yIn, ih.At(y))),
											Leg(
												d.TermAs[Set[Complex]]("monoid_pow(ideal_quotient_field(nf_integers(E), W).mul, "+
													"    ideal_quotient_field(nf_integers(E), W).one, "+
													"    ideal_quotient_projection(nf_integers(E), W, y), "+
													"    p ^ k * p)"),
												"powers of powers multiply their exponents",
												By(
													yIn,
													reduction,
													ring_homomorphism.MapIn.At(integers, quotient, reduce, y),
													comm_monoid.PowPowOn.Read(residueMonoid).AsFact().At(residue, d.TermAs[Nat]("p ^ k"), p))),
											FinalLeg(
												"and pᵏ · p = pᵏ⁺¹",
												By(Normalized, exponent))))
								})
						}))

					orderOne := b.Have(
						"gᵏ = 1 exactly when the power map z ↦ z^(pᵏ) fixes every residue at W",
						"∀k:num. "+
							"    monoid_pow(nf_group(E).mul, nf_group(E).one, g, k) = nf_group(E).one ⇔ "+
							"    (∀y:complex. "+
							"        y ∈ nf_integers(E).carrier ⇒ "+
							"        monoid_pow(ideal_quotient_field(nf_integers(E), W).mul, "+
							"            ideal_quotient_field(nf_integers(E), W).one, "+
							"            ideal_quotient_projection(nf_integers(E), W, y), "+
							"            p ^ k) = "+
							"        ideal_quotient_projection(nf_integers(E), W, y))",
						Derive(func(c *Argument) {
							k := c.FixAs[Nat]("k")
							σ := c.TermAs[symmetric_group.Permutation[Complex]](
								"monoid_pow(nf_group(E).mul, nf_group(E).one, g, k)")
							one := c.TermAs[symmetric_group.Permutation[Complex]]("nf_group(E).one")
							σMap := c.TermAs[Fun[Complex, Complex]](
								"permutation_map(monoid_pow(nf_group(E).mul, nf_group(E).one, g, k))")
							c.Iff()
							c.Forward(
								"if gᵏ = 1, gᵏ fixes every integer",
								func(d *Argument, trivial Fact) {
									y := d.FixAs[Complex]("y")
									yIn := d.Assume()
									d.Show(
										"so the residue of y is its own pᵏ-th power",
										By(yIn, trivial, operations, powers.At(k, y), symmetric_group.MapIdentity.At(y)))
								})
							c.Backward(
								"if every residue is fixed, gᵏ agrees with 1 modulo W",
								func(d *Argument, fixed Fact) {
									inG := d.Have(
										"gᵏ lies in G",
										"monoid_pow(nf_group(E).mul, nf_group(E).one, g, k) ∈ nf_group(E).carrier",
										By(decomposition, group.PowIn.Read(groupE).AsFact().At(g, k)))
									oneIn := d.Have(
										"and so does 1",
										"nf_group(E).one ∈ nf_group(E).carrier",
										By(group.OneIn.Read(groupE)))
									agree := d.Have(
										"gᵏ agrees with 1 modulo W on the integers",
										Statement{
											Binders:    "∀x:complex.",
											Hypotheses: []string{"x ∈ nf_integers(E).carrier"},
											Conclusion: "permutation_map(monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), x) - " +
												"permutation_map(nf_group(E).one, x) ∈ " +
												"W",
										},
										Derive(func(e *Argument) {
											x := e.FixAs[Complex]("x")
											xIn := e.Assume()
											σx := e.TermAs[Complex]("permutation_map(monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), x)")
											image := e.Have(
												"gᵏ(x) is an integer",
												"permutation_map(monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), x) ∈ nf_integers(E).carrier",
												By(inG, xIn, homomorphisms, ring_homomorphism.MapIn.At(integers, integers, σMap, x)))
											same := e.Have(
												"gᵏ(x) and x have the same residue",
												"ideal_quotient_projection(nf_integers(E), "+
													"    W, "+
													"    permutation_map(monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), x)) = "+
													"ideal_quotient_projection(nf_integers(E), W, x)",
												By(xIn, powers.At(k, x), fixed.At(x)))
											e.Show(
												"so their difference lies in W, 1 being the identity",
												By(
													e.Simplified(same, Fwd(quotient_ring.IdealQuotientProjectionDef)),
													xIn,
													image,
													ring,
													ideal,
													s.Sub,
													operations,
													symmetric_group.MapIdentity.At(x),
													quotient_ring.CosetEqIff.Read(ring).AsFact().At(W, σx, x)))
										}))
									d.Show(
										"so gᵏ = 1, an element of G being fixed by its residues",
										By(galois, unramified, above, inG, oneIn, agree, At(UnramifiedCongruentEqual, E, p, W, σ, one)))
								})
						}))

					fixedByPowers := b.Conjuncts(
						GroupPremises(overQ[0], unramifiedP[0], above, At(residues, E, p, W)),
						"every residue at W is fixed by the p^f-th power map",
						"a p^d-th power map with d > 0 fixing every residue has d ≥ f")
					primeW := b.Have(
						"W is a prime of E",
						"nf_prime(E, W)",
						BySets(above, number_field_places.NfAboveDef.At(E, p)))
					positive := b.Have(
						"the residue degree is positive",
						"0 < nf_f(E, W)",
						By(overQ[0], primeW, number_field_places.ResidueDegree.At(E, W)))
					gToF := b.Have(
						"so g to the power f is 1",
						"monoid_pow(nf_group(E).mul, nf_group(E).one, g, nf_f(E, W)) = nf_group(E).one",
						By(fixedByPowers[0], orderOne.At(f)))
					least := b.Conjuncts(
						GroupPremises(positive, gToF, cyclic_group.OrderLeast.At(G, g, f)),
						"g has positive order",
						"g to its order is 1",
						"its order is at most f")
					ord := b.TermAs[Nat]("group_element_order(nf_group(E), g)")
					ordFixes := b.Have(
						"so the power map at p to the order of g fixes every residue",
						Statement{
							Binders:    "∀y:complex.",
							Hypotheses: []string{"y ∈ nf_integers(E).carrier"},
							Conclusion: "monoid_pow(ideal_quotient_field(nf_integers(E), W).mul, " +
								"    ideal_quotient_field(nf_integers(E), W).one, " +
								"    ideal_quotient_projection(nf_integers(E), W, y), " +
								"    p ^ group_element_order(nf_group(E), g)) = " +
								"ideal_quotient_projection(nf_integers(E), W, y)",
						},
						By(least[1], orderOne.At(ord)))
					atLeast := b.Have(
						"and the order of g is at least f",
						"nf_f(E, W) ≤ group_element_order(nf_group(E), g)",
						By(least[0], ordFixes, fixedByPowers[1].At(ord)))
					b.Show(
						"so g has order f",
						ByArith(least[2], atLeast))
				}))
			a.Take(g)
			a.Do(SplitConjAll(
				Case(
					"g lies in G",
					By(decomposition)),
				Case(
					"and satisfies the congruence",
					By(congruence)),
				Case(
					"an element of G satisfying the congruence is g",
					Derive(func(b *Argument) {
						h := b.FixAs[symmetric_group.Permutation[Complex]]("h")
						given := b.Conjuncts(
							b.Assume(),
							"h lies in G",
							"h satisfies the congruence")
						hMap := b.TermAs[Fun[Complex, Complex]]("permutation_map(h)")
						gMap := b.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
						agree := b.Have(
							"h and g agree modulo W on the integers",
							"∀x:complex. x ∈ nf_integers(E).carrier ⇒ permutation_map(h, x) - permutation_map(g, x) ∈ W",
							Derive(func(c *Argument) {
								x := c.FixAs[Complex]("x")
								xIn := c.Assume()
								images := c.Have(
									"h(x) and g(x) are integers",
									"permutation_map(h, x) ∈ nf_integers(E).carrier ∧ permutation_map(g, x) ∈ nf_integers(E).carrier",
									By(
										given[0],
										decomposition,
										xIn,
										homomorphisms,
										ring_homomorphism.MapIn.At(integers, integers, hMap, x),
										ring_homomorphism.MapIn.At(integers, integers, gMap, x)))
								same := c.Have(
									"both have the residue of x^p",
									"ideal_quotient_projection(nf_integers(E), W, permutation_map(h, x)) = "+
										"ideal_quotient_projection(nf_integers(E), W, permutation_map(g, x))",
									By(given[0], given[1], decomposition, congruence, xIn, pthPower.At(h, x), pthPower.At(g, x)))
								c.Show(
									"so their difference lies in W",
									By(
										c.Simplified(same, Fwd(quotient_ring.IdealQuotientProjectionDef)),
										images,
										ring,
										ideal,
										s.Sub,
										quotient_ring.CosetEqIff.Read(ring).AsFact().At(
											W,
											c.TermAs[Complex]("permutation_map(h, x)"),
											c.TermAs[Complex]("permutation_map(g, x)"))))
							}))
						b.Show(
							"at the unramified prime W an element of G is fixed by its residues",
							By(
								galois,
								unramified,
								above,
								given[0],
								decomposition,
								agree,
								At(UnramifiedCongruentEqual, E, p, W, h, g)))
					})),
				Case(
					"the f powers of g below f, distinct as f is its order, fill the stabilizer of W, of order e·f = f",
					Derive(func(b *Argument) {
						stabilizer := b.TermAs[Set[symmetric_group.Permutation[Complex]]]("nf_stabilizer(F, E, W)")
						subgroup := b.Have(
							"the decomposition group of W is a group of permutations",
							"subgroup(permutation_group, nf_stabilizer(F, E, W))",
							By(
								Normalized,
								s.Group,
								DecompositionSubgroup.At(F, E, W),
								number_field_places.NfRelativeGroupDef.At(F, E),
								field_automorphism.GaloisGroupSubgroup.At(
									E,
									b.TermAs[Set[Complex]]("F.carrier"),
									b.TermAs[Set[Complex]]("E.carrier"),
									stabilizer)))
						powersIn := b.Have(
							"which holds every power of g",
							"∀k:num. monoid_pow(nf_group(E).mul, nf_group(E).one, g, k) ∈ nf_stabilizer(F, E, W)",
							Derive(func(c *Argument) {
								k := c.FixAs[Nat]("k")
								c.Show(
									"a group of permutations holds the powers of its members",
									By(
										Normalized,
										frobenius[0],
										subgroup,
										number_field_places.NfGroupDef.At(E),
										field_automorphism.GaloisGroupPower.At(
											E,
											b.TermAs[Set[Complex]]("rational_image(E)"),
											b.TermAs[Set[Complex]]("E.carrier"),
											g,
											k),
										symmetric_group.PermutationPowerIn.At(stabilizer, g, k)))
							}))
						below := b.TermAs[Set[Nat]]("{k:num | k < nf_f(E, W)}")
						powerMap := b.TermAs[Fun[Nat, symmetric_group.Permutation[Complex]]](
							"λk:num. monoid_pow(nf_group(E).mul, nf_group(E).one, g, k)")
						inside := b.Have(
							"the powers of g below f lie in the decomposition group",
							"image(λk:num. monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), {k:num | k < nf_f(E, W)}) ⊆ "+
								"nf_stabilizer(F, E, W)",
							BySets(powersIn))
						distinct := b.Have(
							"and are distinct, f being the order of g",
							"card(image(λk:num. monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), "+
								"        {k:num | k < nf_f(E, W)})) = "+
								"nf_f(E, W)",
							By(
								decomposition,
								order,
								cyclic_group.PowersBelowOrderInjective.Read(groupE).AsFact().At(g),
								num_segment.FiniteBelowStrict.At(f),
								num_segment.CardBelowStrict.At(f),
								cardinality.CardImageInj.At(powerMap, below)))
						contraction := b.Conjuncts(
							GroupPremises(base[0], base[2], chosen, relative_primes.PrimeAboveContraction.At(F, E, P0, W)),
							"W is a prime of E",
							"containing P₀",
							"whose members in F are P₀")
						hostF := b.Have(
							"F is a number field",
							"nf_host(F)",
							By(base[0], relative_primes.ExtensionSubfield.At(F, E)))
						pAboveP0 := b.Have(
							"p lies in W and is an integer of F, so P₀ lies above p",
							"P₀ ∈ nf_above(F, p)",
							BySets(
								above,
								base[2],
								contraction[2],
								hostF,
								number_field_places.NfAboveDef.At(E, p),
								number_field_places.NfAboveDef.At(F, p),
								number_field_places.NaturalScalarInIntegers.At(F, p)))
						degreeP0 := b.Conjuncts(
							GroupPremises(hostF, base[2], number_field_places.ResidueDegree.At(F, P0)),
							"the prime under P₀ is prime",
							"P₀ lies above it",
							"and above no other prime",
							"P₀ has positive residue degree",
							"its norm is a power of the prime under it")
						pUnder := b.Have(
							"so p is the prime under P₀",
							"p = nf_below(F, P₀)",
							By(unramifiedP[0], pAboveP0, degreeP0[2]))
						twoLe := b.Have(
							"p is at least 2",
							"2 ≤ p",
							By(unramifiedP[0], nat_prime.PrimeAtLeastTwo.At(p)))
						degreeOne := b.Have(
							"P₀ has norm p = p^f(P₀), so f(P₀) = 1",
							"nf_f(F, P₀) = 1",
							ByArith(
								base[4],
								pUnder,
								degreeP0[3],
								degreeP0[4],
								twoLe,
								nat_arith.NatPow,
								nat_order.LessThanPow.At(p, b.TermAs[Nat]("1"), b.TermAs[Nat]("nf_f(F, P₀)"))))
						relative := b.Have(
							"so the residue degree of W over P₀ is f",
							"nf_rel_f(F, E, P₀, W) = nf_f(E, W)",
							ByArith(
								degreeOne,
								GroupPremises(base[0], base[2], chosen, relative_primes.ResidueExtension.At(F, E, P0, W))))
						counted := b.Have(
							"the decomposition group has order e·f = f",
							"card(nf_stabilizer(F, E, W)) = nf_f(E, W)",
							ByArith(action[1], unramifiedW, relative))
						inGroup := b.Have(
							"the decomposition group lies in G",
							"nf_stabilizer(F, E, W) ⊆ nf_relative_group(F, E).carrier",
							BySets(number_field_places.NfStabilizerDef.At(F, E, W)))
						finite := b.Have(
							"and so is finite",
							"finite(nf_stabilizer(F, E, W))",
							By(
								s.FiniteGroup,
								inGroup,
								finite_set.FiniteSubset.At(
									stabilizer,
									b.TermAs[Set[symmetric_group.Permutation[Complex]]]("nf_relative_group(F, E).carrier"))))
						filled := b.Have(
							"so the f powers of g below f fill it",
							"image(λk:num. monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), {k:num | k < nf_f(E, W)}) = "+
								"nf_stabilizer(F, E, W)",
							By(
								finite,
								inside,
								distinct,
								counted,
								cardinality.CardSubsetEq.At(
									b.TermAs[Set[symmetric_group.Permutation[Complex]]](
										"image(λk:num. monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), {k:num | k < nf_f(E, W)})"),
									stabilizer)))
						stabilizes := b.Have(
							"the elements of G fixing W are the decomposition group of W",
							"{h:permutation(complex) | h ∈ nf_group(E).carrier ∧ image(permutation_map(h), W) = W} = "+
								"nf_stabilizer(F, E, W)",
							By(b.Simplified(number_field_places.NfStabilizerDef.At(F, E, W), Fwd(base[1]))))
						listed := b.Have(
							"the powers of g below f, listed",
							"{monoid_pow(nf_group(E).mul, nf_group(E).one, g, k) | k:num | k < nf_f(E, W)} = "+
								"image(λk:num. monoid_pow(nf_group(E).mul, nf_group(E).one, g, k), {k:num | k < nf_f(E, W)})",
							BySets())
						b.Show(
							"so the stabilizer of W in G is the set of powers of g below f",
							By(stabilizes, listed, filled))
					})),
				Case(
					"gᵏ = 1 exactly when f divides k",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						b.Show(
							"the powers of g equal to 1 are those at multiples of its order",
							By(Normalized, decomposition, order, cyclic_group.OrderDividesIff.Read(groupE).AsFact().At(g, k)))
					})),
				Case(
					"h g h⁻¹ satisfies the congruence modulo h(W)",
					Derive(func(b *Argument) {
						h := b.FixAs[symmetric_group.Permutation[Complex]]("h")
						hIn := b.Assume()
						inverseIn := b.Have(
							"h⁻¹ lies in G",
							"permutation_inverse(h) ∈ nf_group(E).carrier",
							By(hIn, operations, group.InvIn.Read(groupE).AsFact().At(h)))
						homs := b.Have(
							"h, h⁻¹ and g are ring homomorphisms of the integers",
							"ring_homomorphism(nf_integers(E), nf_integers(E), permutation_map(h)) ∧ "+
								"ring_homomorphism(nf_integers(E), nf_integers(E), permutation_map(permutation_inverse(h))) ∧ "+
								"ring_homomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
							By(hIn, inverseIn, decomposition, homomorphisms))
						native := b.Have(
							"the congruence of g read in the operations of the integers",
							Statement{
								Binders:    "∀y:complex.",
								Hypotheses: []string{"y ∈ nf_integers(E).carrier"},
								Conclusion: "nf_integers(E).sub(permutation_map(g, y), " +
									"    monoid_pow(nf_integers(E).mul, nf_integers(E).one, y, p)) ∈ " +
									"W",
							},
							By(Normalized, s.One, s.Mul, s.Sub, congruence))
						transported := b.Have(
							"so h g h⁻¹ satisfies it modulo h(W)",
							Statement{
								Binders:    "∀x:complex.",
								Hypotheses: []string{"x ∈ nf_integers(E).carrier"},
								Conclusion: "nf_integers(E).sub(permutation_map(h * g * permutation_inverse(h), x), " +
									"    monoid_pow(nf_integers(E).mul, nf_integers(E).one, x, p)) ∈ " +
									"image(permutation_map(h), W)",
							},
							By(ring, native, homs, At(ConjugateCongruence, integers, h, g, p, W)))
						b.Show(
							"read back in ℂ, with the conjugate taken in G",
							By(operations, s.One, s.Mul, s.Sub, transported))
					})),
			))
		})
	}),
})}
