package idele_class

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

type idele = Prod[Fun[Set[Complex], Complex], Fun[Fun[Complex, Complex], Complex]]

// FiniteHecke — a character of the idèle group of finite level, trivial on the
// principal idèles, is ramified at only finitely many primes; its conductor has
// finite support, is at each prime the least depth and vanishes exactly where χ
// is unramified, its ray subgroup lies in the kernel of χ, and χ factors through
// that ray quotient: the finite level in the kernel bounds the least depths,
// trimming an idèle's finitely many exceptional components puts the conductor's
// level, and with the principal idèles its ray, in the kernel, and χ descends
// along the coset projection.
var FiniteHecke = finiteHeckeThm{family.Add(registry.ProofEntry{
	Name: "FiniteHecke",
	Key:  "prop_b0ee5c2ce26e500c",
	Reading: "A character of the idèle group of finite level, trivial on the principal idèles, " +
		"is ramified at only finitely many primes. Its conductor has finite support, is the least " +
		"depth at each prime and vanishes exactly at the unramified primes; its ray subgroup lies " +
		"in the kernel, and the character factors through the ray quotient. A finite-order Hecke " +
		"character in the chapter's sense (finite_hecke) is one such; its finite image is not needed.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"group_character(idele_group(K), χ)",
			"idele_principal(K) ⊆ «kernel»",
			"∃T:(set(complex) → num). finite(fun_support(0, T)) ∧ idele_level(K, T) ⊆ «kernel»",
		},
		Conclusion: "finite(«ramified») ∧ " +
			"finite(fun_support(0, hecke_conductor(K, χ))) ∧ " +
			"(∀P:set(complex). " +
			"    nf_prime(K, P) ⇒ " +
			"    hecke_depth(K, χ, P, hecke_conductor(K, χ, P)) ∧ " +
			"    (∀n:num. hecke_depth(K, χ, P, n) ⇒ hecke_conductor(K, χ, P) ≤ n) ∧ " +
			"    (hecke_conductor(K, χ, P) = 0 ⇔ hecke_unramified(K, χ, P))) ∧ " +
			"«ray» ⊆ «kernel» ∧ " +
			"(∃f:(set(prod(set(complex) → complex, (complex → complex) → complex)) → complex). " +
			"    group_character(«quotient», f) ∧ " +
			"    (∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"        x ∈ idele_carrier(K) ⇒ χ(x) = f(left_coset(idele_group(K).mul, x, «ray»))))",
		Abbrev: Abbrev{
			{Name: "ray", Text: "idele_ray(K, hecke_conductor(K, χ))"},
			{Name: "kernel", Text: "group_kernel(complex_of_real(&1), idele_carrier(K), χ)"},
			{Name: "ramified", Text: "{P:set(complex) | nf_prime(K, P) ∧ ¬hecke_unramified(K, χ, P)}"},
			{Name: "quotient", Text: "quotient_group(idele_group(K), «ray»)"},
			{Name: "projection", Text: "coset_map(idele_group(K).mul, «ray»)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			leastDepth := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). " +
					"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
					"∀P:set(complex). " +
					"∀m:num.",
				Hypotheses: []string{"nf_prime(K, P)", "hecke_depth(K, χ, P, m)"},
				Conclusion: "hecke_depth(K, χ, P, hecke_conductor(K, χ, P)) ∧ " +
					"(∀n:num. hecke_depth(K, χ, P, n) ⇒ hecke_conductor(K, χ, P) ≤ n)",
			}, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				χ *Arrow[idele, Complex],
				P *Expr[Set[Complex]],
				m *Expr[Nat],
				prime, depthAtM Fact,
			) {
				admissible := a.TermAs[Set[Nat]]("λn:num. hecke_depth(K, χ, P, n)")
				exists := a.Have(
					"the set of depths is nonempty",
					"∃n:num. hecke_depth(K, χ, P, n)",
					Derive(func(b *Argument) {
						b.Take(m)
						b.Show(
							"the given depth belongs to the set",
							By(depthAtM))
					}))
				j, chosen := a.ObtainAs[Nat](
					"choose the least depth",
					"∃j:num. hecke_depth(K, χ, P, j) ∧ (∀n:num. n < j ⇒ ¬hecke_depth(K, χ, P, n))",
					By(exists, nat_order.WellOrdering.At(admissible)),
					Named("j"))
				chosenParts := a.Conjuncts(
					chosen,
					"j is a depth",
					"smaller numbers are excluded")
				lower := a.Have(
					"every depth lies above j",
					"∀n:num. hecke_depth(K, χ, P, n) ⇒ j ≤ n",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						depth := b.Assume()
						b.Show(
							"n cannot be below the least depth",
							ByArith(depth, At(chosenParts[1], n)))
					}))
				conductor := a.Have(
					"the conductor is this least depth",
					"hecke_conductor(K, χ, P) = j",
					By(
						Normalized,
						prime,
						chosenParts[0],
						lower,
						HeckeConductorDef.At(K, χ, P),
						nat_order.LeastChoice.At(admissible, j)))
				a.Show(
					"read the least-depth property at the conductor",
					By(Normalized, conductor, chosenParts[0], lower))
			})
			unitCongruence := ctx.Lemma(Statement{
				Binders:    "∀K:field_ops(complex). ∀P:set(complex). ∀x:complex.",
				Hypotheses: []string{"nf_host(K)", "nf_prime(K, P)", "x ∈ adic_units(K, P)"},
				Conclusion: "adic_field(K, P).sub(x, adic_field(K, P).one) ∈ adic_ideal(K, P, 0)",
				Abbrev: Abbrev{
					{Name: "integers", Text: "adic_ball(adic_field(K, P), adic_order(K, P), 0)"},
					{Name: "integerRing", Text: "restrict_ring(field_ring(adic_field(K, P)), «integers»)"},
				},
			}, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				P *Expr[Set[Complex]],
				x *Expr[Complex],
				host, prime, unit Fact,
			) {
				completion := a.TermAs[FieldOps[Complex]]("adic_field(K, P)")
				order := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
				integers := a.TermAs[Set[Complex]]("«integers»")
				r := a.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(K, P))")
				integersRestrict := module_record.RestrictRingDef.At(r, integers)
				fieldRing := field.FieldRingDef.At(completion)
				zero := a.TermAs[Nat]("0")
				model := GroupPremises(host, prime, adicCompletionModel.At(K, P))
				subring := a.Have(
					"the order-zero ball is a subring",
					"subring(field_ring(adic_field(K, P)), «integers»)",
					By(model, field_completion.AdicBallSubring.At(completion, order)))
				val := a.Have(
					"a local unit has order zero in the field",
					"x ∈ adic_field(K, P).carrier ∧ adic_order(K, P, x) = 0",
					BySets(unit, local_fields.AdicUnitsDef.At(K, P)))
				nonnegative := a.Have(
					"its order is nonnegative",
					"x ∈ adic_field(K, P).carrier ∧ 0 ≤ adic_order(K, P, x)",
					ByArith(val))
				integer := a.Have(
					"the unit lies in the valuation ring",
					"x ∈ «integerRing».carrier",
					BySets(
						Normalized,
						nonnegative,
						integersRestrict,
						field_completion.AdicBallDef.At(completion, order, zero)))
				ring := a.Have(
					"the restriction is a commutative ring",
					"comm_ring_on(«integerRing»)",
					By(model, subring, field.RingOn, comm_ring.SubringRingOn))
				one := a.TermAs[Complex]("«integerRing».one")
				difference := a.Have(
					"subtracting one stays in the valuation ring",
					"«integerRing».sub(x, «integerRing».one) ∈ «integerRing».carrier",
					By(ring, integer, Read(comm_ring.OneIn, ring), At(Read(comm_ring.SubIn, ring), x, one)))
				a.Show(
					"the order-zero ideal is the valuation ring",
					By(
						difference,
						integersRestrict,
						fieldRing,
						local_fields.AdicIdealDef.At(K, P, zero),
						module_record.RingCarrierDef,
						module_record.RingOneDef,
						module_record.RingSubDef))
			})
			zeroDepth := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). " +
					"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
					"∀P:set(complex).",
				Hypotheses: []string{"nf_host(K)", "nf_prime(K, P)"},
				Conclusion: "hecke_depth(K, χ, P, 0) ⇔ hecke_unramified(K, χ, P)",
			}, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				χ *Arrow[idele, Complex],
				P *Expr[Set[Complex]],
				host, prime Fact,
			) {
				a.Do(Simp(Fwd(HeckeDepthDef), Fwd(HeckeUnramifiedDef)))
				a.Iff()
				a.Forward(
					"at depth zero every local unit satisfies the congruence",
					func(b *Argument, depth Fact) {
						x := b.FixAs[Complex]("x")
						unit := b.Assume()
						b.Show(
							"the character is one on this local unit",
							By(host, prime, unit, At(depth, x), At(unitCongruence, K, P, x)))
					})
				a.Backward(
					"unramifiedness applies to any local unit satisfying the congruence",
					func(b *Argument, unramified Fact) {
						x := b.FixAs[Complex]("x")
						unit := b.Assume()
						b.Show(
							"the given point is a unit",
							By(unit, At(unramified, x)))
					})
			})
			localOne := ctx.Lemma(Statement{
				Binders:    "∀K:field_ops(complex). ∀P:set(complex).",
				Hypotheses: []string{"nf_host(K)", "nf_prime(K, P)"},
				Conclusion: "adic_field(K, P).one ∈ adic_units(K, P) ∧ " +
					"(∀n:num. adic_field(K, P).sub(adic_field(K, P).one, adic_field(K, P).one) ∈ adic_ideal(K, P, n))",
			}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
				completion := a.TermAs[FieldOps[Complex]]("adic_field(K, P)")
				order := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
				fieldRing := field.FieldRingDef.At(completion)
				model := GroupPremises(host, prime, adicCompletionModel.At(K, P))
				fieldOn := a.Have(
					"the completion is a field",
					"field_on(adic_field(K, P))",
					By(model))
				ring := field.RingOn.Read(fieldOn)
				ringOne := a.TermAs[Complex]("field_ring(adic_field(K, P)).one")
				a.Do(SplitConj(
					Case(
						"the local identity is a unit of the valuation ring",
						Derive(func(b *Argument) {
							unit := b.Have(
								"the local identity is nonzero and in the field",
								"adic_field(K, P).one ∈ field_units(adic_field(K, P)).carrier",
								BySets(
									Normalized,
									comm_ring.OneIn.Read(ring),
									field.OneNotZeroOn.Read(fieldOn),
									field.FieldUnitsDef.At(completion),
									fieldRing,
									module_record.RingCarrierDef,
									module_record.RingOneDef,
									group.GroupCarrierDef))
							unitOrder := b.Have(
								"the identity has order zero",
								"adic_order(K, P, adic_field(K, P).one) = 0",
								By(model, valuation_order.InverseOrder.At(completion, order)))
							b.Show(
								"read membership in the valuation units",
								BySets(unitOrder, unit, local_fields.AdicUnitsDef.At(K, P)))
						})),
					Case(
						"one is congruent to itself at every depth",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							difference := b.Have(
								"one minus itself is zero",
								"adic_field(K, P).sub(adic_field(K, P).one, adic_field(K, P).one) = adic_field(K, P).zero",
								By(
									comm_ring.OneIn.Read(ring),
									At(comm_ring.SubEqZeroIffOn.Read(ring), ringOne, ringOne),
									fieldRing,
									module_record.RingOneDef))
							b.Show(
								"zero lies in each local ideal",
								BySets(
									Normalized,
									difference,
									comm_ring.ZeroIn.Read(ring),
									local_fields.AdicIdealDef.At(K, P, n),
									field_completion.AdicBallDef.At(completion, order, n)))
						})),
				))
			})
			localPlaceLevel := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀T:(set(complex) → num). ∀x:complex.",
				Hypotheses: []string{
					"nf_host(K)", "nf_prime(K, P)", "x ∈ adic_units(K, P)",
					"adic_field(K, P).sub(x, adic_field(K, P).one) ∈ adic_ideal(K, P, T(P))",
				},
				Conclusion: "idele_place(K, P, x) ∈ idele_level(K, T)",
			}, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				P *Expr[Set[Complex]],
				T *Arrow[Set[Complex], Nat],
				x *Expr[Complex],
				host, prime, unit, congruence Fact,
			) {
				coords := a.Have(
					"the supported idèle has its given component at P and the identity elsewhere",
					"(∀Q:set(complex). "+
						"    fst(idele_place(K, P, x), Q) = "+
						"    COND(P = Q, x, COND(nf_prime(K, Q), adic_map(K, Q, &1), &0))) ∧ "+
						"(∀u:(complex → complex). snd(idele_place(K, P, x), u) = COND(u ∈ nf_embeddings(K), u(&1), &0))",
					Simp(
						Fwd(IdelePlaceDef),
						Fwd(IdeleGroupDef),
						Fwd(group.GroupOneDef),
						Fwd(IdeleDiagonalDef),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd)),
					Basic())
				coord := a.Conjuncts(
					coords,
					"finite coordinates",
					"archimedean coordinates")
				levels := a.Have(
					"each finite coordinate satisfies the corresponding unit and level conditions",
					Statement{
						Binders:    "∀Q:set(complex).",
						Hypotheses: []string{"nf_prime(K, Q)"},
						Conclusion: "fst(idele_place(K, P, x), Q) ∈ adic_units(K, Q) ∧ " +
							"adic_field(K, Q).sub(fst(idele_place(K, P, x), Q), adic_field(K, Q).one) ∈ adic_ideal(K, Q, T(Q))",
					},
					Derive(func(b *Argument) {
						Q := b.FixAs[Set[Complex]]("Q")
						primeQ := b.Assume()
						b.Cases(b.TermAs[Bool]("P = Q"))
						b.When(
							"at the selected prime",
							func(c *Argument, same Fact) {
								c.Show(
									"use the given local unit and its congruence",
									By(Normalized, same, unit, congruence, At(coord[0], Q)))
							})
						b.Otherwise(
							"at a different prime",
							func(c *Argument, distinct Fact) {
								identity := c.Conjuncts(
									GroupPremises(host, primeQ, At(localOne, K, Q)),
									"the local identity is a local unit",
									"it is congruent to itself at every depth")
								c.Show(
									"use the identity at Q",
									By(
										Normalized,
										host,
										primeQ,
										distinct,
										adicCompletionModel.At(K, Q),
										identity[0],
										At(identity[1], c.TermAs[Nat]("T(Q)")),
										At(coord[0], Q)))
							})
					}))
				offPrimes := a.Have(
					"coordinates off the finite primes are zero",
					"∀Q:set(complex). ¬nf_prime(K, Q) ⇒ fst(idele_place(K, P, x), Q) = &0",
					Derive(func(b *Argument) {
						Q := b.FixAs[Set[Complex]]("Q")
						notPrime := b.Assume()
						b.Show(
							"Q differs from P and its default coordinate is zero",
							By(prime, notPrime, At(coord[0], Q)))
					}))
				arch := a.Have(
					"the infinite coordinate is one at embeddings and zero off them",
					"∀u:(complex → complex). "+
						"    (u ∈ nf_embeddings(K) ⇒ snd(idele_place(K, P, x), u) = &1) ∧ "+
						"    (u ∉ nf_embeddings(K) ⇒ snd(idele_place(K, P, x), u) = &0)",
					Derive(func(b *Argument) {
						u := b.FixAs[Fun[Complex, Complex]]("u")
						b.Show(
							"embeddings preserve one",
							By(Normalized, host, At(coord[1], u), number_field_places.EmbeddingMultiplicativeLaws.At(K, u)))
					}))
				archCarrier := a.Have(
					"the infinite coordinates are nonzero and respect conjugation",
					Statement{
						Binders:    "∀u:(complex → complex).",
						Hypotheses: []string{"u ∈ nf_embeddings(K)"},
						Conclusion: "snd(idele_place(K, P, x), u) ≠ &0 ∧ " +
							"snd(idele_place(K, P, x), λa:complex. conj(u(a))) = conj(snd(idele_place(K, P, x), u))",
					},
					Derive(func(b *Argument) {
						u := b.FixAs[Fun[Complex, Complex]]("u")
						embedded := b.Assume()
						conjugate := b.TermAs[Fun[Complex, Complex]]("λa:complex. conj(u(a))")
						nonzero := b.Have(
							"one is a nonzero complex number",
							"complex_of_real(&1) ≠ complex_of_real(&0)",
							ByArith())
						b.Show(
							"both conjugate coordinates equal one",
							By(
								host,
								embedded,
								nonzero,
								At(arch, u),
								At(arch, conjugate),
								number_field_places.ConjugateEmbedding.At(K, u),
								complex_field.ConjOfReal.At(b.TermAs[Real]("&1"))))
					}))
				fieldUnits := a.Have(
					"every finite coordinate belongs to the field units",
					Statement{
						Binders:    "∀Q:set(complex).",
						Hypotheses: []string{"nf_prime(K, Q)"},
						Conclusion: "fst(idele_place(K, P, x), Q) ∈ field_units(adic_field(K, Q)).carrier",
					},
					Derive(func(b *Argument) {
						Q := b.FixAs[Set[Complex]]("Q")
						primeQ := b.Assume()
						b.Show(
							"valuation units lie in the field units",
							BySets(primeQ, At(levels, Q), local_fields.AdicUnitsDef.At(K, Q)))
					}))
				nonunits := a.Have(
					"there are no exceptional finite coordinates",
					"{Q:set(complex) | nf_prime(K, Q) ∧ fst(idele_place(K, P, x), Q) ∉ adic_units(K, Q)} = ∅",
					BySets(levels))
				finite := a.Have(
					"the set of exceptional coordinates is finite",
					"finite({Q:set(complex) | nf_prime(K, Q) ∧ fst(idele_place(K, P, x), Q) ∉ adic_units(K, Q)})",
					By(nonunits, finite_set.FiniteRules.Inst[Set[Complex]]()))
				carrier := a.Have(
					"the supported tuple is an idèle",
					"idele_place(K, P, x) ∈ idele_carrier(K)",
					Simp(Fwd(IdeleCarrierDef)),
					BySets(Normalized, fieldUnits, offPrimes, finite, archCarrier, arch))
				positive := a.Have(
					"the real coordinates are positive",
					"∀u:(complex → complex). u ∈ nf_real_places(K) ⇒ &0 < re(snd(idele_place(K, P, x), u))",
					Derive(func(b *Argument) {
						u := b.FixAs[Fun[Complex, Complex]]("u")
						realPlace := b.Assume()
						embedded := b.Have(
							"a real place gives an embedding",
							"u ∈ nf_embeddings(K)",
							BySets(
								host,
								realPlace,
								number_field_lattice.NfRealPlacesDef.At(K),
								number_field_lattice.ArchPlaces.At(K)))
						b.Show(
							"the real part of the identity is positive",
							ByArith(embedded, At(arch, u), complex_field.PartsOfReal.At(b.TermAs[Real]("&1"))))
					}))
				a.Show(
					"combine the finite and infinite level conditions",
					Simp(Fwd(IdeleLevelDef)),
					BySets(Normalized, carrier, levels, positive))
			})
			depthAtLevel := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). " +
					"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
					"∀T:(set(complex) → num). " +
					"∀P:set(complex).",
				Hypotheses: []string{
					"nf_host(K)", "nf_prime(K, P)",
					"idele_level(K, T) ⊆ group_kernel(&1, idele_carrier(K), χ)",
				},
				Conclusion: "hecke_depth(K, χ, P, T(P))",
			}, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				χ *Arrow[idele, Complex],
				T *Arrow[Set[Complex], Nat],
				P *Expr[Set[Complex]],
				host, prime, level Fact,
			) {
				a.Do(Simp(Fwd(HeckeDepthDef)))
				x := a.FixAs[Complex]("x")
				congruence := a.Assume()
				place := a.TermAs[idele]("idele_place(K, P, x)")
				placed := a.Have(
					"the supported idèle satisfies the full level",
					"idele_place(K, P, x) ∈ idele_level(K, T)",
					By(host, prime, congruence, At(localPlaceLevel, K, P, T, x)))
				a.Show(
					"the level lies in the character kernel",
					By(
						level,
						placed,
						set_basic.SubsetDef,
						group_homomorphism.InKernel.At(
							a.TermAs[Complex]("&1"), a.TermAs[Set[idele]]("idele_carrier(K)"), χ, place)))
			})
			conductorData := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). " +
					"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
					"∀T:(set(complex) → num).",
				Hypotheses: []string{
					"nf_host(K)", "finite(fun_support(0, T))",
					"idele_level(K, T) ⊆ group_kernel(&1, idele_carrier(K), χ)",
				},
				Conclusion: "finite(fun_support(0, hecke_conductor(K, χ))) ∧ " +
					"(∀P:set(complex). hecke_conductor(K, χ, P) ≤ T(P)) ∧ " +
					"(∀P:set(complex). " +
					"    nf_prime(K, P) ⇒ " +
					"    hecke_depth(K, χ, P, hecke_conductor(K, χ, P)) ∧ " +
					"    (∀n:num. hecke_depth(K, χ, P, n) ⇒ hecke_conductor(K, χ, P) ≤ n) ∧ " +
					"    (hecke_conductor(K, χ, P) = 0 ⇔ hecke_unramified(K, χ, P)))",
			}, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				χ *Arrow[idele, Complex],
				T *Arrow[Set[Complex], Nat],
				host, finiteSupport, level Fact,
			) {
				primes := a.Have(
					"at each prime the conductor is a least depth and vanishes exactly when unramified",
					Statement{
						Binders:    "∀P:set(complex).",
						Hypotheses: []string{"nf_prime(K, P)"},
						Conclusion: "hecke_depth(K, χ, P, hecke_conductor(K, χ, P)) ∧ " +
							"(∀n:num. hecke_depth(K, χ, P, n) ⇒ hecke_conductor(K, χ, P) ≤ n) ∧ " +
							"(hecke_conductor(K, χ, P) = 0 ⇔ hecke_unramified(K, χ, P))",
					},
					Derive(func(b *Argument) {
						P := b.FixAs[Set[Complex]]("P")
						prime := b.Assume()
						Tat := b.TermAs[Nat]("T(P)")
						allowed := b.Have(
							"the given level is a depth",
							"hecke_depth(K, χ, P, T(P))",
							By(host, prime, level, At(depthAtLevel, K, χ, T, P)))
						least := b.Conjuncts(
							GroupPremises(prime, allowed, At(leastDepth, K, χ, P, Tat)),
							"the conductor is a depth",
							"it lies below every depth")
						b.Show(
							"the conductor is the least depth, so it is zero exactly when depth zero, unramifiedness, holds",
							ByArith(
								Normalized,
								host,
								prime,
								least[0],
								least[1],
								At(least[1], b.TermAs[Nat]("0")),
								At(zeroDepth, K, χ, P)))
					}))
				less := a.Have(
					"the conductor is pointwise bounded by the given level",
					"∀P:set(complex). hecke_conductor(K, χ, P) ≤ T(P)",
					Derive(func(b *Argument) {
						P := b.FixAs[Set[Complex]]("P")
						b.Cases(b.TermAs[Bool]("nf_prime(K, P)"))
						b.When(
							"at a prime",
							func(c *Argument, prime Fact) {
								c.Show(
									"the given depth lies above the minimum",
									By(host, prime, level, At(primes, P), At(depthAtLevel, K, χ, T, P)))
							})
						b.Otherwise(
							"off the primes",
							func(c *Argument, notPrime Fact) {
								c.Show(
									"the conductor is zero by definition",
									ByArith(notPrime, HeckeConductorDef.At(K, χ, P)))
							})
					}))
				subset := a.Have(
					"the conductor's support lies inside the given support",
					"fun_support(0, hecke_conductor(K, χ)) ⊆ fun_support(0, T)",
					Simp(Fwd(set_basic.SubsetDef), Fwd(functions.InFunSupport)),
					Derive(func(b *Argument) {
						P := b.FixAs[Set[Complex]]("P")
						b.Show(
							"where the conductor is positive so is the given level",
							ByArith(At(less, P)))
					}))
				a.Show(
					"the conductor inherits finite support and has the asserted local depths",
					By(
						finiteSupport,
						primes,
						less,
						subset,
						finite_set.FiniteSubset.At(
							a.TermAs[Set[Set[Complex]]]("fun_support(0, hecke_conductor(K, χ))"),
							a.TermAs[Set[Set[Complex]]]("fun_support(0, T)"))))
			})
			replacePrimes := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). " +
					"∀S:set(set(complex)). " +
					"∀T U:(set(complex) → num). " +
					"∀x:prod(set(complex) → complex, (complex → complex) → complex).",
				Hypotheses: []string{
					"nf_host(K)", "x ∈ idele_level(K, T)",
					"∀P:set(complex). P ∈ S ⇒ nf_prime(K, P)",
					"∀P:set(complex). nf_prime(K, P) ∧ P ∉ S ⇒ U(P) = T(P)",
				},
				Conclusion: "«trimmed» ∈ idele_level(K, U)",
				Abbrev: Abbrev{
					{Name: "trimmed", Text: "(λP:set(complex). COND(P ∈ S, adic_field(K, P).one, fst(x, P)), snd(x))"},
				},
			}, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				S *Expr[Set[Set[Complex]]],
				T, U *Arrow[Set[Complex], Nat],
				x *Expr[idele],
				host, inLevel, replacedPrimes, agree Fact,
			) {
				level := a.Conjuncts(
					a.Unfolded(inLevel, IdeleLevelDef),
					"x belongs to the idèle carrier",
					"x satisfies the finite conditions",
					"x satisfies the real signs")
				carrier := a.Conjuncts(
					a.Unfolded(level[0], IdeleCarrierDef),
					"the finite coordinates lie in the right carriers",
					"only finitely many coordinates are nonunits",
					"the infinite coordinates satisfy the idèle conditions")
				_, trimmed := a.LetAs[idele]("y", "«trimmed»")
				arch := a.Have(
					"the infinite coordinates are unchanged",
					"snd(y) = snd(x)",
					By(trimmed, pairs.Snd))
				finite := a.Have(
					"each finite prime satisfies the new level condition",
					Statement{
						Binders:    "∀P:set(complex).",
						Hypotheses: []string{"nf_prime(K, P)"},
						Conclusion: "fst(y, P) ∈ adic_units(K, P) ∧ " +
							"adic_field(K, P).sub(fst(y, P), adic_field(K, P).one) ∈ adic_ideal(K, P, U(P))",
					},
					Derive(func(b *Argument) {
						P := b.FixAs[Set[Complex]]("P")
						prime := b.Assume()
						b.Cases(b.TermAs[Bool]("P ∈ S"))
						b.When(
							"at a replaced prime",
							func(c *Argument, replaced Fact) {
								local := c.Have(
									"the local identity satisfies the new level",
									"adic_field(K, P).one ∈ adic_units(K, P) ∧ "+
										"adic_field(K, P).sub(adic_field(K, P).one, adic_field(K, P).one) ∈ adic_ideal(K, P, U(P))",
									By(host, prime, At(localOne, K, P)))
								c.Show(
									"the replacement is the local identity",
									By(replaced, trimmed, local, pairs.Fst))
							})
						b.Otherwise(
							"at a retained prime",
							func(c *Argument, retained Fact) {
								c.Show(
									"the coordinate and the required depth both agree",
									By(trimmed, prime, retained, At(level[1], P), At(agree, P), pairs.Fst))
							})
					}))
				units := a.Have(
					"the retained and replaced finite coordinates are field units",
					"∀P:set(complex). nf_prime(K, P) ⇒ fst(y, P) ∈ field_units(adic_field(K, P)).carrier",
					Derive(func(b *Argument) {
						P := b.FixAs[Set[Complex]]("P")
						prime := b.Assume()
						b.Show(
							"valuation units lie in the field units",
							BySets(prime, At(finite, P), local_fields.AdicUnitsDef.At(K, P)))
					}))
				offPrimes := a.Have(
					"coordinates off the primes remain zero",
					"∀P:set(complex). ¬nf_prime(K, P) ⇒ fst(y, P) = &0",
					Derive(func(b *Argument) {
						P := b.FixAs[Set[Complex]]("P")
						notPrime := b.Assume()
						b.Show(
							"such a coordinate is retained and was zero",
							By(notPrime, trimmed, At(replacedPrimes, P), At(carrier[0], P), pairs.Fst))
					}))
				exceptional := a.Have(
					"every finite component is a valuation unit",
					"{P:set(complex) | nf_prime(K, P) ∧ fst(y, P) ∉ adic_units(K, P)} = ∅",
					BySets(finite))
				finiteExceptional := a.Have(
					"the exception set is finite",
					"finite({P:set(complex) | nf_prime(K, P) ∧ fst(y, P) ∉ adic_units(K, P)})",
					By(exceptional, finite_set.FiniteRules.Inst[Set[Complex]]()))
				archCarrier := a.Have(
					"the infinite components satisfy the idèle conditions",
					"∀u:(complex → complex). "+
						"    (u ∈ nf_embeddings(K) ⇒ "+
						"        snd(y, u) ≠ &0 ∧ snd(y, λa:complex. conj(u(a))) = conj(snd(y, u))) ∧ "+
						"    (u ∉ nf_embeddings(K) ⇒ snd(y, u) = &0)",
					By(Normalized, arch, carrier[2]))
				inCarrier := a.Have(
					"the new tuple is an idèle",
					"y ∈ idele_carrier(K)",
					Simp(Fwd(IdeleCarrierDef)),
					BySets(Normalized, units, offPrimes, finiteExceptional, archCarrier))
				positive := a.Have(
					"the real signs are unchanged",
					"∀u:(complex → complex). u ∈ nf_real_places(K) ⇒ &0 < re(snd(y, u))",
					By(Normalized, arch, level[2]))
				a.Show(
					"the replacement puts the idèle in the target level",
					Simp(Fwd(IdeleLevelDef)),
					BySets(Normalized, inCarrier, finite, positive))
			})
			restorePrime := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). " +
					"∀S:set(set(complex)). " +
					"∀P:set(complex). " +
					"∀x:prod(set(complex) → complex, (complex → complex) → complex).",
				Hypotheses: []string{
					"nf_host(K)", "P ∉ S", "x ∈ idele_carrier(K)",
					"∀Q:set(complex). Q ∈ S ⇒ nf_prime(K, Q)",
				},
				Conclusion: "idele_group(K).mul(idele_place(K, P, fst(x, P)), «replace»(insert(P, S))) = " +
					"«replace»(S)",
				Abbrev: Abbrev{{Name: "replace", Text: "λA:set(set(complex)). " +
					"    (λQ:set(complex). COND(Q ∈ A, adic_field(K, Q).one, fst(x, Q)), snd(x))"}},
			}, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				S *Expr[Set[Set[Complex]]],
				P *Expr[Set[Complex]],
				x *Expr[idele],
				host, fresh, idele, replacedPrimes Fact,
			) {
				xData := a.Conjuncts(
					a.Unfolded(idele, IdeleCarrierDef),
					"the finite components",
					"the nonunit exception set",
					"the infinite components")
				a.Do(Simp(
					Fwd(IdelePlaceDef),
					Fwd(IdeleGroupDef),
					Fwd(IdeleDiagonalDef),
					Fwd(group.GroupMulDef),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Fwd(pairs.PairEq)))
				a.Do(SplitConj(
					Case(
						"restore the finite component at P",
						Derive(func(b *Argument) {
							b.Do(Funext())
							Q := b.FixAs[Set[Complex]]("Q")
							b.Cases(b.TermAs[Bool]("nf_prime(K, Q)"))
							b.When(
								"Q is a finite prime",
								func(c *Argument, primeQ Fact) {
									fieldAtQ := c.TermAs[FieldOps[Complex]]("adic_field(K, Q)")
									fieldRing := field.FieldRingDef.At(fieldAtQ)
									ringOne := c.TermAs[Complex]("field_ring(adic_field(K, Q)).one")
									xQ := c.TermAs[Complex]("fst(x, Q)")
									fieldOn := c.Have(
										"the completion is a field",
										"field_on(adic_field(K, Q))",
										By(host, primeQ, adicCompletionModel.At(K, Q)))
									monoid := comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))
									inField := c.Have(
										"the component of x belongs to the local field",
										"fst(x, Q) ∈ adic_field(K, Q).carrier",
										BySets(Normalized, primeQ, At(xData[0], Q)))
									identity := c.Have(
										"the local identity acts trivially",
										"adic_field(K, Q).mul(adic_field(K, Q).one, fst(x, Q)) = fst(x, Q) ∧ "+
											"adic_field(K, Q).mul(fst(x, Q), adic_field(K, Q).one) = fst(x, Q) ∧ "+
											"adic_field(K, Q).mul(adic_field(K, Q).one, adic_field(K, Q).one) = adic_field(K, Q).one",
										By(
											inField,
											comm_ring.OneIn.Read(field.RingOn.Read(fieldOn)),
											At(comm_monoid.LeftIdentityOn.Read(monoid), xQ),
											At(comm_monoid.RightIdentityOn.Read(monoid), xQ),
											At(comm_monoid.LeftIdentityOn.Read(monoid), ringOne),
											fieldRing,
											module_record.RingCarrierDef))
									lifted := c.Have(
										"the diagonal coordinate at Q is the local identity",
										"adic_map(K, Q, &1) = adic_field(K, Q).one",
										By(host, primeQ, adicCompletionModel.At(K, Q)))
									membership := set_basic.InInsert.At(S, P, Q)
									c.Cases(c.TermAs[Bool]("P = Q"))
									c.When(
										"Q is the restored prime",
										func(d *Argument, same Fact) {
											away := d.Have(
												"the restored prime was outside the old replacement set",
												"Q ∉ S",
												By(Normalized, same, fresh))
											selected := d.Have(
												"the restored prime is in the enlarged replacement set",
												"Q ∈ insert(Q, S)",
												By(set_basic.InInsert.At(S, Q, Q)))
											d.Show(
												"the left factor restores the component of x",
												By(Normalized, primeQ, same, away, selected, identity))
										})
									c.Otherwise(
										"Q is a different prime",
										func(d *Argument, different Fact) {
											sameMembers := d.Have(
												"the two primes have different membership predicates",
												"¬(∀z:complex. P(z) ⇔ Q(z))",
												By(different, set_basic.Extension.At(P, Q)))
											d.Cases(d.TermAs[Bool]("Q ∈ S"))
											d.When(
												"Q was already replaced",
												func(e *Argument, member Fact) {
													inserted := e.Have(
														"Q remains in the replacement set",
														"Q ∈ insert(P, S)",
														By(member, membership))
													e.Show(
														"the component remains the identity",
														By(Normalized, primeQ, sameMembers, lifted, member, inserted, identity))
												})
											d.Otherwise(
												"Q is retained",
												func(e *Argument, notMember Fact) {
													retained := e.Have(
														"Q stays outside the replacement set",
														"Q ∉ insert(P, S)",
														By(Normalized, different, notMember, membership))
													e.Show(
														"multiplication by the identity preserves the component",
														By(Normalized, primeQ, sameMembers, lifted, notMember, retained, identity))
												})
										})
								})
							b.Otherwise(
								"Q is outside the finite primes",
								func(c *Argument, notPrime Fact) {
									c.Show(
										"the product and retained component both vanish",
										By(Normalized, notPrime, At(replacedPrimes, Q), At(xData[0], Q)))
								})
						})),
					Case(
						"the infinite components are unchanged",
						Derive(func(b *Argument) {
							b.Do(Funext())
							u := b.FixAs[Fun[Complex, Complex]]("u")
							b.Cases(b.TermAs[Bool]("u ∈ nf_embeddings(K)"))
							b.When(
								"u is an embedding",
								func(c *Argument, embedded Fact) {
									c.Show(
										"the supported factor has infinite component one",
										By(
											Normalized,
											host,
											embedded,
											number_field_places.EmbeddingMultiplicativeLaws.At(K, u),
											comm_monoid.LeftIdentity.Read(complex_field.MulMonoid).At(c.TermAs[Complex]("snd(x, u)"))))
								})
							b.Otherwise(
								"u is outside the embeddings",
								func(c *Argument, off Fact) {
									c.Show(
										"the component defaults to zero",
										By(off, At(xData[2], u)))
								})
						})),
				))
			})
			characterOnReplacedPrimes := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). " +
					"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
					"∀D:(set(complex) → num). " +
					"∀z:prod(set(complex) → complex, (complex → complex) → complex). " +
					"∀S:set(set(complex)).",
				Hypotheses: []string{
					"nf_host(K)", "group_character(idele_group(K), χ)", "z ∈ idele_level(K, D)",
					"finite(S)", "∀P:set(complex). P ∈ S ⇒ nf_prime(K, P) ∧ hecke_depth(K, χ, P, D(P))",
				},
				Conclusion: "χ(«replace»(S)) = χ(z)",
				Abbrev: Abbrev{{Name: "replace", Text: "λA:set(set(complex)). " +
					"    (λQ:set(complex). COND(Q ∈ A, adic_field(K, Q).one, fst(z, Q)), snd(z))"}},
			}, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				χ *Arrow[idele, Complex],
				D *Arrow[Set[Complex], Nat],
				z *Expr[idele],
				S *Expr[Set[Set[Complex]]],
				host, character, inLevel, finiteS, primeDepths Fact,
			) {
				level := a.Conjuncts(
					a.Unfolded(inLevel, IdeleLevelDef),
					"z is in the idèle carrier",
					"z satisfies the local congruences",
					"z satisfies the real signs")
				a.Do(ByInduction(
					finite_set.FiniteInductFreshOn.At(
						a.TermAs[Set[Set[Set[Complex]]]]("λA:set(set(complex)). χ(«replace»(A)) = χ(z)"),
						a.TermAs[Set[Set[Complex]]]("λP:set(complex). nf_prime(K, P) ∧ hecke_depth(K, χ, P, D(P))"),
						S),
					finiteS,
					primeDepths,
					Case(
						"there is no replacement at the empty set",
						By(set_basic.NotInEmpty, pairs.PairEta)),
					Case(
						"replacing one more prime preserves the character value",
						Derive(func(b *Argument) {
							P := b.FixAs[Set[Complex]]("P")
							A := b.FixAs[Set[Set[Complex]]]("A")
							step := b.Conjuncts(
								b.Assume(),
								"replacing the primes of A preserves χ",
								"P is not in A",
								"A is finite",
								"P is a finite prime",
								"P meets its depth condition",
								"the primes of A meet theirs")
							oldPrimes := b.Have(
								"A consists of primes",
								"∀Q:set(complex). Q ∈ A ⇒ nf_prime(K, Q)",
								By(step[5]))
							newPrimes := b.Have(
								"so does A with P inserted",
								"∀Q:set(complex). Q ∈ insert(P, A) ⇒ nf_prime(K, Q)",
								By(Normalized, step[3], oldPrimes, set_basic.InInsert))
							oldCoord := b.TermAs[Complex]("fst(z, P)")
							local := b.Have(
								"the component at P satisfies the local level",
								"fst(z, P) ∈ adic_units(K, P) ∧ "+
									"adic_field(K, P).sub(fst(z, P), adic_field(K, P).one) ∈ adic_ideal(K, P, D(P))",
								By(step[3], At(level[1], P)))
							place := b.TermAs[idele]("idele_place(K, P, fst(z, P))")
							placeLevel := b.Have(
								"the supported factor belongs to the level",
								"idele_place(K, P, fst(z, P)) ∈ idele_level(K, D)",
								By(host, step[3], local, At(localPlaceLevel, K, P, D, oldCoord)))
							moreLevel := b.Have(
								"the enlarged replacement stays in the level",
								"«replace»(insert(P, A)) ∈ idele_level(K, D)",
								By(
									host,
									inLevel,
									newPrimes,
									At(replacePrimes, K, b.TermAs[Set[Set[Complex]]]("insert(P, A)"), D, D, z)))
							charValue := b.Have(
								"the local factor lies in the character kernel",
								"χ(idele_place(K, P, fst(z, P))) = &1",
								By(step[4], local, HeckeDepthDef.At(K, χ, P, b.TermAs[Nat]("D(P)"))))
							replaced := b.TermAs[idele]("«replace»(insert(P, A))")
							product := b.Have(
								"multiplying restores exactly P",
								"idele_group(K).mul(idele_place(K, P, fst(z, P)), «replace»(insert(P, A))) = «replace»(A)",
								By(host, step[1], level[0], oldPrimes, At(restorePrime, K, A, P, z)))
							G := b.TermAs[group.GroupOps[idele]]("idele_group(K)")
							inGroup := b.Have(
								"both factors lie in the group carrier",
								"idele_place(K, P, fst(z, P)) ∈ idele_group(K).carrier ∧ "+
									"«replace»(insert(P, A)) ∈ idele_group(K).carrier",
								BySets(Normalized, placeLevel, moreLevel, IdeleLevelDef.At(K, D)))
							charProduct := b.Have(
								"the character takes the product to the product of the values",
								"χ(idele_group(K).mul(idele_place(K, P, fst(z, P)), «replace»(insert(P, A)))) = "+
									"χ(idele_place(K, P, fst(z, P))) * χ(«replace»(insert(P, A)))",
								By(
									character,
									inGroup,
									group_character.GroupCharacterDef.At(G, χ),
									group_character.CharacterMul.At(G, χ, place, replaced)))
							b.Show(
								"removing a factor of value one preserves χ",
								ByArith(Normalized, charProduct, product, charValue, step[0]))
						})),
				))
			})
			minimumLevelInKernel := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). " +
					"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
					"∀T D:(set(complex) → num).",
				Hypotheses: []string{
					"nf_host(K)", "group_character(idele_group(K), χ)", "finite(fun_support(0, T))",
					"idele_level(K, T) ⊆ «kernel»",
					"∀P:set(complex). nf_prime(K, P) ⇒ D(P) ≤ T(P) ∧ hecke_depth(K, χ, P, D(P))",
				},
				Conclusion: "idele_level(K, D) ⊆ «kernel»",
				Abbrev: Abbrev{
					{Name: "changed", Text: "{P:set(complex) | nf_prime(K, P) ∧ T(P) ≠ 0}"},
					{Name: "replace", Text: "λx:prod(set(complex) → complex, (complex → complex) → complex). " +
						"    (λQ:set(complex). COND(Q ∈ «changed», adic_field(K, Q).one, fst(x, Q)), snd(x))"},
				},
			}, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				χ *Arrow[idele, Complex],
				T, D *Arrow[Set[Complex], Nat],
				host, character, finiteSupport, levelInKernel, dominated Fact,
			) {
				changed := a.TermAs[Set[Set[Complex]]]("«changed»")
				support := a.TermAs[Set[Set[Complex]]]("fun_support(0, T)")
				subset := a.Have(
					"the changed primes belong to the support of T",
					"«changed» ⊆ fun_support(0, T)",
					BySets())
				finite := a.Have(
					"only finitely many primes will be changed",
					"finite(«changed»)",
					By(finiteSupport, subset, finite_set.FiniteSubset.At(changed, support)))
				depths := a.Have(
					"every changed prime has the required depth",
					"∀P:set(complex). P ∈ «changed» ⇒ nf_prime(K, P) ∧ hecke_depth(K, χ, P, D(P))",
					BySets(dominated))
				unchanged := a.Have(
					"at every other prime the two levels coincide",
					"∀P:set(complex). nf_prime(K, P) ∧ P ∉ «changed» ⇒ T(P) = D(P)",
					Derive(func(b *Argument) {
						P := b.FixAs[Set[Complex]]("P")
						off := b.Assume()
						zero := b.Have(
							"the old depth vanishes there",
							"T(P) = 0",
							BySets(off))
						b.Show(
							"the new depth is bounded between zero and the old depth",
							ByArith(off, zero, At(dominated, P)))
					}))
				a.Do(Unfold(set_basic.SubsetDef))
				x := a.FixAs[idele]("x")
				inLevel := a.Assume()
				replacement := a.TermAs[idele]("«replace»(x)")
				newLevel := a.Have(
					"replace the changed components to reach the given level",
					"«replace»(x) ∈ idele_level(K, T)",
					By(host, inLevel, depths, unchanged, At(replacePrimes, K, changed, D, T, x)))
				newValue := a.Have(
					"the replacement preserves the character",
					"χ(«replace»(x)) = χ(x)",
					By(host, character, inLevel, finite, depths, At(characterOnReplacedPrimes, K, χ, D, x, changed)))
				newKernel := a.Have(
					"the replacement lies in the kernel",
					"«replace»(x) ∈ «kernel»",
					By(newLevel, levelInKernel, set_basic.SubsetDef))
				carrier := a.TermAs[Set[idele]]("idele_carrier(K)")
				one := a.TermAs[Complex]("&1")
				inCarrier := a.Have(
					"the original tuple lies in the idèle carrier",
					"x ∈ idele_carrier(K)",
					BySets(inLevel, IdeleLevelDef.At(K, D)))
				a.Show(
					"the original idèle has the same kernel value",
					By(
						Normalized,
						newKernel,
						newValue,
						inCarrier,
						group_homomorphism.InKernel.At(one, carrier, χ, replacement),
						group_homomorphism.InKernel.At(one, carrier, χ, x)))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				χ *Arrow[idele, Complex],
				host, character, principalInKernel, finiteLevel Fact,
			) {
				G := a.TermAs[group.GroupOps[idele]]("idele_group(K)")
				D := a.TermAs[Fun[Set[Complex], Nat]]("hecke_conductor(K, χ)")
				ray := a.TermAs[Set[idele]]("«ray»")
				kernel := a.TermAs[Set[idele]]("«kernel»")
				T, given := a.UnpackAs[Fun[Set[Complex], Nat]](finiteLevel, "T")
				properties := a.Conjuncts(
					GroupPremises(host, given, At(conductorData, K, χ, T)),
					"the conductor has finite support",
					"it is bounded by T",
					"at each prime it is the least depth and vanishes exactly when unramified")
				ramifiedWithin := a.Have(
					"each ramified prime lies in the conductor's support",
					"«ramified» ⊆ fun_support(0, hecke_conductor(K, χ))",
					BySets(properties[2]))
				ramifiedFinite := a.Have(
					"the ramified primes form a finite set",
					"finite(«ramified»)",
					By(
						properties[0],
						ramifiedWithin,
						finite_set.FiniteSubset.At(
							a.TermAs[Set[Set[Complex]]]("«ramified»"),
							a.TermAs[Set[Set[Complex]]]("fun_support(0, hecke_conductor(K, χ))"))))
				localKernel := a.Have(
					"the conductor level lies in the kernel",
					"idele_level(K, hecke_conductor(K, χ)) ⊆ «kernel»",
					By(host, character, given, properties[1], properties[2], At(minimumLevelInKernel, K, χ, T, D)))
				hom := a.Have(
					"χ is a homomorphism into the complex units",
					"group_homomorphism(idele_group(K), field_units(complex_field_ops), χ)",
					By(character, group_character.GroupCharacterDef.At(G, χ)))
				groupOn := a.Have(
					"the idèles form a group",
					"group_on(idele_group(K))",
					By(group_homomorphism.Source.Read(hom)))
				carriers := a.Have(
					"the idèle carrier and complex unit identity have their specified values",
					"idele_group(K).carrier = idele_carrier(K) ∧ field_units(complex_field_ops).one = &1",
					By(
						IdeleGroupDef.At(K),
						group.GroupCarrierDef,
						field.FieldUnitsDef,
						complex_field.ComplexFieldOpsDef,
						group.GroupOneDef,
						field.FieldOneDef))
				kernelGroup := a.Have(
					"the character kernel is a subgroup",
					"subgroup(idele_group(K), «kernel»)",
					By(carriers, group_homomorphism.KernelSubgroup.Read(hom)))
				rayKernel := a.Have(
					"the ray subgroup lies in the character kernel",
					"«ray» ⊆ «kernel»",
					Unfold(set_basic.SubsetDef),
					Derive(func(b *Argument) {
						x := b.FixAs[idele]("x")
						inRay := b.Assume()
						principal := b.TermAs[Set[idele]]("idele_principal(K)")
						local := b.TermAs[Set[idele]]("idele_level(K, hecke_conductor(K, χ))")
						v, w, factors := b.Obtain2As[idele, idele](
							"split the ray idèle into a principal idèle and a level idèle",
							"∃v w:prod(set(complex) → complex, (complex → complex) → complex). "+
								"    v ∈ idele_principal(K) ∧ "+
								"    w ∈ idele_level(K, hecke_conductor(K, χ)) ∧ "+
								"    x = idele_group(K).mul(v, w)",
							By(
								inRay,
								IdeleRayDef.At(K, D),
								quotient_group.InSetMul.At(
									b.TermAs[Fun2[idele, idele, idele]]("idele_group(K).mul"), principal, local, x)),
							Named("v", "w"))
						inKernel := b.Have(
							"both factors lie in the character kernel",
							"v ∈ «kernel» ∧ w ∈ «kernel»",
							By(factors, principalInKernel, localKernel, set_basic.SubsetDef))
						b.Show(
							"the kernel is closed under their product",
							By(Normalized, factors, inKernel, group.SubgroupMul.At(G, kernel, v, w), kernelGroup))
					}))
				rayGroup := a.Have(
					"the ray subgroup is a subgroup",
					"subgroup(idele_group(K), «ray»)",
					By(host, properties[0], RayClass.At(K, D)))
				normal := a.Have(
					"the ray subgroup of the abelian idèle group is normal",
					"normal_subgroup(idele_group(K), «ray»)",
					By(host, rayGroup, IdeleGroupAbelian.At(K), abelian_group.SubgroupNormal.At(G, ray)))
				Q := a.TermAs[group.GroupOps[Set[idele]]]("«quotient»")
				projection := a.TermAs[Fun[idele, Set[idele]]]("«projection»")
				projectionLaw := a.Have(
					"the coset projection is an onto homomorphism",
					"group_homomorphism(idele_group(K), «quotient», «projection») ∧ "+
						"image(«projection», idele_group(K).carrier) = «quotient».carrier",
					By(groupOn, normal, quotient_group.QuotientProjectionOn.At(G, ray)))
				projectionKernel := a.Have(
					"its kernel is the ray subgroup",
					"group_kernel(«quotient».one, idele_group(K).carrier, «projection») = «ray»",
					By(
						groupOn,
						rayGroup,
						quotient_group.ProjectionKernelOn.At(G, ray),
						quotient_group.QuotientGroupDef.At(G, ray),
						group.GroupOneDef))
				kernels := a.Have(
					"the projection's kernel is contained in the kernel of χ",
					"group_kernel(«quotient».one, idele_group(K).carrier, «projection») ⊆ "+
						"group_kernel(&1, idele_group(K).carrier, χ)",
					By(rayKernel, projectionKernel, carriers))
				f, induced := a.ObtainAs[Fun[Set[idele], Complex]](
					"descend the character along the projection",
					"∃f:(set(prod(set(complex) → complex, (complex → complex) → complex)) → complex). "+
						"    group_character(«quotient», f) ∧ "+
						"    (∀x:prod(set(complex) → complex, (complex → complex) → complex). "+
						"        x ∈ idele_group(K).carrier ⇒ χ(x) = f(«projection»(x)))",
					By(character, projectionLaw, kernels, group_character.CharacterDescends.At(G, Q, projection, χ)),
					Named("f"))
				descended := a.Conjuncts(
					induced,
					"the quotient function is a character",
					"it recovers χ along the projection")
				recovers := a.Have(
					"the quotient character recovers χ on each coset",
					Statement{
						Binders:    "∀x:prod(set(complex) → complex, (complex → complex) → complex).",
						Hypotheses: []string{"x ∈ idele_carrier(K)"},
						Conclusion: "χ(x) = f(left_coset(idele_group(K).mul, x, «ray»))",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[idele]("x")
						member := b.Assume()
						b.Show(
							"read the projection as the left coset",
							By(
								member,
								carriers,
								At(descended[1], x),
								group.CosetMapDef.At(a.TermAs[Fun2[idele, idele, idele]]("idele_group(K).mul"), ray)))
					}))
				a.Do(SplitConjAll(
					Case(
						"the ramified primes are finite",
						By(ramifiedFinite)),
					Case(
						"the conductor has finite support",
						By(properties[0])),
					Case(
						"at each prime the conductor is the least depth and vanishes exactly when unramified",
						By(properties[2])),
					Case(
						"the conductor's ray subgroup lies in the character kernel",
						By(rayKernel)),
					Case(
						"the character factors through the conductor ray quotient",
						Derive(func(b *Argument) {
							b.Take(f)
							b.Show(
								"the descended character agrees with χ on representatives",
								By(descended[0], recovers))
						})),
				))
			})
		}),
})}
